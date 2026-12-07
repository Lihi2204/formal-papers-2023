module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Jingcheng Lu and Eitan Tadmor, "Revisting high-resolution schemes with van Albada slope limiter",
arXiv:2304.00437 (v2), https://arxiv.org/abs/2304.00437. Original paper copyright (c) 2023 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import PaperLib.NumericalAnalysis.FiniteVolume.CentralUpwind
public import PaperLib.NumericalAnalysis.FiniteVolume.RiemannSolver

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Central Finite-Volume Schemes: Staggered Conservation, Nessyahu–Tadmor, and Central-Upwind Fluxes

Formalization of the fully discrete and semi-discrete second-order central finite-volume schemes
reviewed in Section 2 and analyzed in Section 3.2 of Lu and Tadmor (arXiv:2304.00437v2):

1. **Staggered cell averages and conservation law integration**: exact staggered cell average
   `staggeredCellAverage`, integral conservation identity `staggeredCellAverage_conservation`
   over a staggered space–time control volume $[x_j, x_{j+1}] \times [t_0, t_1]$ for classical
   solutions of $\partial_t u + \partial_x (f \circ u) = 0$, non-degenerate advection witness
   `staggeredCellAverage_conservation_advection_witness`, and exact staggered cell integration of
   a piecewise-linear MUSCL reconstruction `staggered_integral_piecewiseLinear`.
2. **Staggered Lax–Friedrichs and Nessyahu–Tadmor (NT) schemes**: vector-valued staggered
   Lax–Friedrichs step `lxFStaggeredStep`, midpoint predictor `ntMidpoint`, Nessyahu–Tadmor step
   `ntStep` with exact reduction `ntStep_zero_slopes` to Lax–Friedrichs, conservative staggered
   form `ntConservativeStep`, modified numerical flux `ntModifiedFlux`, and their equivalence
   `ntStep_eq_ntConservativeStep`.
3. **General TVD sufficient condition for staggered conservative central schemes**: forward
   difference decomposition `ntConservativeStep_sub_pred`, bounded-TV preservation
   `hasBoundedDiscreteTV_ntConservativeStep`, TVD inequality
   `discreteTotalVariation_ntConservativeStep_le`, the quotient-guarded CFL form
   `discreteTotalVariation_ntConservativeStep_le_of_div`, and direct `ntStep` versions
   (`hasBoundedDiscreteTV_ntStep`, `discreteTotalVariation_ntStep_le`,
   `discreteTotalVariation_ntStep_le_of_div`), and vector-valued flux slopes
   (`ntJacobianFluxSlope`, `piMinmodFluxSlope`).
4. **Semi-discrete central-upwind (KNP) and Rusanov numerical fluxes**: vector-valued
   `centralUpwindFlux` defined via `hllStarFlux`, interface-dependent semi-discrete flux
   `centralSemiDiscreteFlux` and right-hand side `centralSemiDiscreteRHS`, KNP hyperbolic eigenvalue
   wave-speed estimators `knpWaveSpeedPos` and `knpWaveSpeedNeg`, consistency
   `centralUpwindFlux_consistent`, sonic-boundary limits (`centralUpwindFlux_zero_left`,
   `centralUpwindFlux_zero_right`), connection `centralUpwindFlux_pi_eq_cuFlux` to `cuFlux`, scalar
   algebraic form `centralUpwindFlux_real_eq`, symmetric reduction
   `centralUpwindFlux_symm_eq_rusanovFlux` to `rusanovFlux`, partial derivatives
   (`hasDerivAt_centralUpwindFlux_left`, `hasDerivAt_centralUpwindFlux_right`), derivative bounds
   (`centralUpwindFlux_deriv_left_mem_Icc`, `centralUpwindFlux_deriv_right_mem_Icc`), monotonicity
   and Lipschitz estimates for both central-upwind and Rusanov fluxes.

## Main declarations

- `Papers.arxiv_2304_00437`:
  - Staggered averages & conservation: `staggeredCellAverage`, `staggeredCellAverage_def`,
    `staggeredCellAverage_const`, `staggeredCellAverage_conservation`,
    `staggeredCellAverage_conservation_advection_witness`, `staggered_integral_piecewiseLinear`.
  - LxF & NT schemes: `lxFStaggeredStep`, `lxFStaggeredStep_def`, `lxFStaggeredStep_apply`,
    `lxFStaggeredStep_const`, `ntMidpoint`, `ntMidpoint_def`, `ntMidpoint_apply`, `ntStep`,
    `ntStep_def`, `ntStep_apply`, `ntStep_const`, `ntStep_zero_slopes`, `ntConservativeStep`,
    `ntConservativeStep_def`, `ntConservativeStep_apply`, `ntModifiedFlux`, `ntModifiedFlux_def`,
    `ntModifiedFlux_apply`, `ntStep_eq_ntConservativeStep`, `ntJacobianFluxSlope`,
    `ntJacobianFluxSlope_def`, `ntJacobianFluxSlope_zero_slopes`, `ntJacobianFluxSlope_real_eq`,
    `piMinmodFluxSlope`, `piMinmodFluxSlope_def`, `piMinmodFluxSlope_apply`,
    `piMinmodFluxSlope_const`.
  - Lemma 3.2 TVD bounds: `ntConservativeStep_sub_pred`,
    `hasBoundedDiscreteTV_ntConservativeStep`, `discreteTotalVariation_ntConservativeStep_le`,
    `discreteTotalVariation_ntConservativeStep_le_of_div`, `hasBoundedDiscreteTV_ntStep`,
    `discreteTotalVariation_ntStep_le`, `discreteTotalVariation_ntStep_le_of_div`.
  - Central-upwind & Rusanov fluxes: `centralUpwindFlux`, `centralUpwindFlux_def`,
    `centralUpwindFlux_consistent`, `centralUpwindFlux_zero_left`, `centralUpwindFlux_zero_right`,
    `centralSemiDiscreteFlux`, `centralSemiDiscreteFlux_def`, `centralSemiDiscreteRHS`,
    `centralSemiDiscreteRHS_def`, `centralUpwindFlux_symm_eq_laxFriedrichsFlux`,
    `centralSemiDiscreteFlux_symm_eq_laxFriedrichsFlux`,
    `centralSemiDiscreteFlux_symm_eq_rusanovFlux`, `centralSemiDiscreteFlux_const_speeds`,
    `knpWaveSpeedPos`, `knpWaveSpeedPos_def`, `knpWaveSpeedNeg`, `knpWaveSpeedNeg_def`,
    `knpWaveSpeedPos_nonneg`, `knpWaveSpeedNeg_nonpos`, `knpWaveSpeedNeg_le_knpWaveSpeedPos`,
    `knpWaveSpeedPos_le`, `le_knpWaveSpeedNeg`, `knpWaveSpeedPos_mono`, `knpWaveSpeedNeg_mono`,
    `le_knpWaveSpeedPos_of_monotone`, `knpWaveSpeedNeg_le_of_monotone`,
    `knpWaveSpeedNeg_lt_knpWaveSpeedPos_of_ne_zero`, `centralUpwindFlux_pi_eq_cuFlux`,
    `centralUpwindFlux_real_eq`, `centralUpwindFlux_symm_eq_rusanovFlux`,
    `hasDerivAt_centralUpwindFlux_left`, `hasDerivAt_centralUpwindFlux_right`,
    `centralUpwindFlux_deriv_left_mem_Icc`, `centralUpwindFlux_deriv_right_mem_Icc`,
    `centralUpwindFlux_monotone_left`, `centralUpwindFlux_antitone_right`,
    `abs_centralUpwindFlux_sub_left_le`, `abs_centralUpwindFlux_sub_right_le`,
    `hasDerivAt_rusanovFlux_left`, `hasDerivAt_rusanovFlux_right`, `rusanovFlux_monotone_left`,
    `rusanovFlux_antitone_right`, `abs_rusanovFlux_sub_left_le`, `abs_rusanovFlux_sub_right_le`.

## Source correspondence

Corresponds to `Lu+Tadmor-VA_limiter-r.tex` (arXiv:2304.00437v2):
- Section 2: `lxFStaggeredStep`,
  `lxFStaggeredStep_const`, `ntStep_zero_slopes`, `staggeredCellAverage`,
  `staggeredCellAverage_const`, `staggeredCellAverage_conservation`,
  `staggeredCellAverage_conservation_advection_witness`.
- Section 2.1: `staggered_integral_piecewiseLinear`, `ntMidpoint`, `ntStep`,
  `ntStep_const`, `ntJacobianFluxSlope`, `piMinmodFluxSlope`.
- Section 2.2:
  `centralUpwindFlux`, `centralSemiDiscreteFlux`, `centralSemiDiscreteRHS`, `knpWaveSpeedPos`,
  `knpWaveSpeedNeg`, `le_knpWaveSpeedPos_of_monotone`, `knpWaveSpeedNeg_le_of_monotone`,
  `knpWaveSpeedNeg_lt_knpWaveSpeedPos_of_ne_zero`, `centralUpwindFlux_consistent`,
  `centralUpwindFlux_zero_left`, `centralUpwindFlux_zero_right`,
  `centralUpwindFlux_symm_eq_laxFriedrichsFlux`,
  `centralSemiDiscreteFlux_symm_eq_laxFriedrichsFlux`, `centralUpwindFlux_pi_eq_cuFlux`,
  `centralUpwindFlux_real_eq`, `centralUpwindFlux_symm_eq_rusanovFlux`.
- Section 3.2.1: `ntConservativeStep`,
  `ntModifiedFlux`, `ntStep_eq_ntConservativeStep`, `ntConservativeStep_sub_pred`,
  `hasBoundedDiscreteTV_ntConservativeStep`, `discreteTotalVariation_ntConservativeStep_le`,
  `discreteTotalVariation_ntConservativeStep_le_of_div`, `hasBoundedDiscreteTV_ntStep`,
  `discreteTotalVariation_ntStep_le`, `discreteTotalVariation_ntStep_le_of_div`.
- Section 3.2.2:
  `hasDerivAt_centralUpwindFlux_left`, `hasDerivAt_centralUpwindFlux_right`,
  `centralUpwindFlux_deriv_left_mem_Icc`, `centralUpwindFlux_deriv_right_mem_Icc`,
  `centralUpwindFlux_monotone_left`, `centralUpwindFlux_antitone_right`,
  `abs_centralUpwindFlux_sub_left_le`, `abs_centralUpwindFlux_sub_right_le`,
  `hasDerivAt_rusanovFlux_left`, `hasDerivAt_rusanovFlux_right`, `rusanovFlux_monotone_left`,
  `rusanovFlux_antitone_right`, `abs_rusanovFlux_sub_left_le`, `abs_rusanovFlux_sub_right_le`.

## Source notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2304_00437

open NumericalAnalysis.FiniteVolume

/-! ### 1. Staggered Cell Averages and Conservation Law Integration -/

section StaggeredCellAverage

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Staggered cell average $\bar{u}_{j+1/2} = \frac{1}{\Delta x}\int_{x_j}^{x_{j+1}} u(x)\,dx$
over the staggered interval $[x_j, x_{j+1}]$ of uniform mesh width `dx`. -/
noncomputable def staggeredCellAverage (dx : ℝ) (u : ℝ → E) (j : ℤ) : E :=
  dx⁻¹ • ∫ x in cellCenter dx j..cellCenter dx (j + 1), u x

/-- Definitional unfolding of `staggeredCellAverage`. -/
theorem staggeredCellAverage_def (dx : ℝ) (u : ℝ → E) (j : ℤ) :
    staggeredCellAverage dx u j =
      dx⁻¹ • ∫ x in cellCenter dx j..cellCenter dx (j + 1), u x := rfl

/-- For nonzero mesh width $\Delta x \ne 0$ and a complete normed space $E$, the staggered cell
average of a constant function equals that constant. -/
theorem staggeredCellAverage_const [CompleteSpace E] {dx : ℝ} (hdx : dx ≠ 0) (c : E) (j : ℤ) :
    staggeredCellAverage dx (fun _ ↦ c) j = c := by
  rw [staggeredCellAverage_def, intervalIntegral.integral_const, cellCenter_def, cellCenter_def,
    Int.cast_add, Int.cast_one]
  have hsub : ((j : ℝ) + 1) * dx - (j : ℝ) * dx = dx := by ring
  rw [hsub, smul_smul, inv_mul_cancel₀ hdx, one_smul]

/-- Integral conservation law over the staggered space–time control volume
$[x_j, x_{j+1}] \times [t_0, t_1]$: for a mesh width `dx`, a flux $f : E \to E$, and a classical
solution $u(x, t)$ of $\partial_t u + \partial_x (f \circ u) = 0$ with continuous partial
derivatives $u_t$ and $(f \circ u)_x$ on the closed rectangle, the change in the staggered cell
average from $t_0$ to $t_1$ equals the negative time-averaged boundary flux difference. -/
theorem staggeredCellAverage_conservation [CompleteSpace E] {dx t₀ t₁ : ℝ}
    (j : ℤ) {f : E → E} {u ut fx : ℝ → ℝ → E}
    (hut_cont : ContinuousOn (Function.uncurry ut)
      (Set.uIcc (cellCenter dx j) (cellCenter dx (j + 1)) ×ˢ Set.uIcc t₀ t₁))
    (hfx_cont : ContinuousOn (Function.uncurry fx)
      (Set.uIcc (cellCenter dx j) (cellCenter dx (j + 1)) ×ˢ Set.uIcc t₀ t₁))
    (hut : ∀ x ∈ Set.uIcc (cellCenter dx j) (cellCenter dx (j + 1)),
      ∀ t ∈ Set.uIcc t₀ t₁, HasDerivAt (fun s ↦ u x s) (ut x t) t)
    (hfx : ∀ t ∈ Set.uIcc t₀ t₁,
      ∀ x ∈ Set.uIcc (cellCenter dx j) (cellCenter dx (j + 1)),
        HasDerivAt (fun y ↦ f (u y t)) (fx x t) x)
    (hpde : ∀ x ∈ Set.uIcc (cellCenter dx j) (cellCenter dx (j + 1)),
      ∀ t ∈ Set.uIcc t₀ t₁, ut x t + fx x t = 0)
    (hu₀ : IntervalIntegrable (fun x ↦ u x t₀) MeasureTheory.volume
      (cellCenter dx j) (cellCenter dx (j + 1)))
    (hu₁ : IntervalIntegrable (fun x ↦ u x t₁) MeasureTheory.volume
      (cellCenter dx j) (cellCenter dx (j + 1))) :
    staggeredCellAverage dx (fun x ↦ u x t₁) j - staggeredCellAverage dx (fun x ↦ u x t₀) j =
      -dx⁻¹ • ∫ t in t₀..t₁, (f (u (cellCenter dx (j + 1)) t) - f (u (cellCenter dx j) t)) := by
  let a := cellCenter dx j
  let b := cellCenter dx (j + 1)
  have hsub_uIcc : Set.uIoc a b ×ˢ Set.uIoc t₀ t₁ ⊆ Set.uIcc a b ×ˢ Set.uIcc t₀ t₁ :=
    Set.prod_mono Set.uIoc_subset_uIcc Set.uIoc_subset_uIcc
  have hcompact : IsCompact (Set.uIcc a b ×ˢ Set.uIcc t₀ t₁) :=
    isCompact_uIcc.prod isCompact_uIcc
  have hut_int :
      MeasureTheory.IntegrableOn (Function.uncurry ut) (Set.uIoc a b ×ˢ Set.uIoc t₀ t₁) :=
    (hut_cont.integrableOn_compact hcompact).mono_set hsub_uIcc
  have hut_t : ∀ x ∈ Set.uIcc a b,
      IntervalIntegrable (fun t ↦ ut x t) MeasureTheory.volume t₀ t₁ :=
    fun x hx ↦ (hut_cont.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun t ht ↦ Set.mk_mem_prod hx ht)).intervalIntegrable
  have hfx_x : ∀ t ∈ Set.uIcc t₀ t₁,
      IntervalIntegrable (fun x ↦ fx x t) MeasureTheory.volume a b :=
    fun t ht ↦ (hfx_cont.comp (continuous_id.prodMk continuous_const).continuousOn
      (fun x hx ↦ Set.mk_mem_prod hx ht)).intervalIntegrable
  have hftc_t : ∀ x ∈ Set.uIcc a b,
      ∫ t in t₀..t₁, ut x t = u x t₁ - u x t₀ := fun x hx ↦
    intervalIntegral.integral_eq_sub_of_hasDerivAt (hut x hx) (hut_t x hx)
  have hftc_x : ∀ t ∈ Set.uIcc t₀ t₁,
      ∫ x in a..b, ut x t = -(f (u b t) - f (u a t)) := fun t ht ↦ by
    have hneg : ∀ x ∈ Set.uIcc a b, ut x t = -fx x t := fun x hx ↦
      eq_neg_of_add_eq_zero_left (hpde x hx t ht)
    rw [intervalIntegral.integral_congr hneg, intervalIntegral.integral_neg,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (hfx t ht) (hfx_x t ht)]
  have hEq : ∫ x in a..b, (u x t₁ - u x t₀) =
      -∫ t in t₀..t₁, (f (u b t) - f (u a t)) := by
    calc ∫ x in a..b, (u x t₁ - u x t₀)
      _ = ∫ x in a..b, ∫ t in t₀..t₁, ut x t :=
          (intervalIntegral.integral_congr hftc_t).symm
      _ = ∫ t in t₀..t₁, ∫ x in a..b, ut x t :=
          MeasureTheory.intervalIntegral_intervalIntegral_swap hut_int
      _ = ∫ t in t₀..t₁, -(f (u b t) - f (u a t)) :=
          intervalIntegral.integral_congr hftc_x
      _ = -∫ t in t₀..t₁, (f (u b t) - f (u a t)) :=
          intervalIntegral.integral_neg
  rw [staggeredCellAverage_def, staggeredCellAverage_def, ← smul_sub,
    ← intervalIntegral.integral_sub hu₁ hu₀, hEq, smul_neg, neg_smul]

/-- Non-degenerate intended-domain witness for `staggeredCellAverage_conservation`: on the linear
advection solution $u(x, t) = x - t$ with flux $f(w) = w$ over $[x_0, x_1] \times [0, 1] =
[0, 1] \times [0, 1]$ (`dx = 1`, `j = 0`), all seven hypotheses of
`staggeredCellAverage_conservation` hold and both sides equal $-1$. -/
theorem staggeredCellAverage_conservation_advection_witness :
    staggeredCellAverage (1 : ℝ) (fun x : ℝ ↦ x - 1) 0 -
        staggeredCellAverage (1 : ℝ) (fun x : ℝ ↦ x - 0) 0 =
      -(1 : ℝ)⁻¹ • ∫ t in (0 : ℝ)..1,
        (((cellCenter 1 (0 + 1) - t) - (cellCenter 1 0 - t))) ∧
      staggeredCellAverage (1 : ℝ) (fun x : ℝ ↦ x - 1) 0 -
        staggeredCellAverage (1 : ℝ) (fun x : ℝ ↦ x - 0) 0 = -1 := by
  have hcons :=
    staggeredCellAverage_conservation (0 : ℤ) (dx := 1) (t₀ := 0) (t₁ := 1)
      (f := fun w : ℝ ↦ w) (u := fun x t : ℝ ↦ x - t)
      (ut := fun _ _ : ℝ ↦ (-1 : ℝ)) (fx := fun _ _ : ℝ ↦ (1 : ℝ))
      continuousOn_const continuousOn_const
      (fun x _ t _ ↦ by simpa [Pi.sub_def] using (hasDerivAt_const t x).sub (hasDerivAt_id t))
      (fun t _ x _ ↦ by simpa using (hasDerivAt_id x).sub_const t)
      (fun _ _ _ _ ↦ by norm_num)
      ((by fun_prop : Continuous fun x : ℝ ↦ x - (0 : ℝ)).intervalIntegrable _ _)
      ((by fun_prop : Continuous fun x : ℝ ↦ x - (1 : ℝ)).intervalIntegrable _ _)
  refine ⟨hcons, ?_⟩
  rw [hcons, cellCenter_def, cellCenter_def]
  simp only [Int.cast_add, Int.cast_one, Int.cast_zero, zero_mul, sub_zero, one_mul,
    sub_sub_sub_cancel_right, intervalIntegral.integral_const, smul_eq_mul]
  norm_num

/-- Exact staggered cell average of a piecewise-linear MUSCL reconstruction over $[x_j, x_{j+1}]$,
split at the cell interface $x_{j+1/2}$:
$\frac{1}{\Delta x}\bigl(\int_{x_j}^{x_{j+1/2}} p_j(x)\,dx +
\int_{x_{j+1/2}}^{x_{j+1}} p_{j+1}(x)\,dx\bigr) =
\frac{1}{2}(u_j + u_{j+1}) + \frac{1}{8}(u'_j - u'_{j+1})$. -/
theorem staggered_integral_piecewiseLinear [CompleteSpace E] {dx : ℝ} (hdx : dx ≠ 0)
    (u u' : ℤ → E) (j : ℤ) :
    dx⁻¹ •
        ((∫ x in cellCenter dx j..cellRightEdge dx j,
            (u j + ((x - cellCenter dx j) / dx) • u' j)) +
          ∫ x in cellRightEdge dx j..cellCenter dx (j + 1),
            (u (j + 1) + ((x - cellCenter dx (j + 1)) / dx) • u' (j + 1))) =
      (1 / 2 : ℝ) • (u j + u (j + 1)) + (1 / 8 : ℝ) • (u' j - u' (j + 1)) := by
  have hlin_int : ∀ a b c : ℝ,
      ∫ x in a..b, (x - c) / dx = ((b - c) ^ 2 - (a - c) ^ 2) / (2 * dx) := fun a b c ↦ by
    have hderiv : ∀ x ∈ Set.uIcc a b,
        HasDerivAt (fun y : ℝ ↦ (y - c) ^ 2 / (2 * dx)) ((x - c) / dx) x := fun x _ ↦ by
      have h1 : HasDerivAt (fun y : ℝ ↦ (y - c) * (y - c)) (1 * (x - c) + (x - c) * 1) x :=
        ((hasDerivAt_id x).sub_const c).mul ((hasDerivAt_id x).sub_const c)
      have h2 : HasDerivAt (fun y : ℝ ↦ (y - c) ^ 2) (2 * (x - c)) x := by
        simpa [sq, two_mul] using h1
      convert h2.div_const (2 * dx) using 1
      field_simp [hdx]
    have hint : IntervalIntegrable (fun x : ℝ ↦ (x - c) / dx) MeasureTheory.volume a b :=
      (by fun_prop : Continuous fun x : ℝ ↦ (x - c) / dx).intervalIntegrable a b
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    ring
  have hpiece : ∀ a b c : ℝ, ∀ v w : E,
      ∫ x in a..b, (v + ((x - c) / dx) • w) =
        (b - a) • v + (((b - c) ^ 2 - (a - c) ^ 2) / (2 * dx)) • w := fun a b c v w ↦ by
    rw [intervalIntegral.integral_add (continuous_const.intervalIntegrable a b)
        ((by fun_prop : Continuous fun x : ℝ ↦ ((x - c) / dx) • w).intervalIntegrable a b),
      intervalIntegral.integral_const, intervalIntegral.integral_smul_const, hlin_int]
  rw [hpiece, hpiece, cellCenter_def, cellCenter_def, cellRightEdge_def,
    Int.cast_add, Int.cast_one]
  have h1 : ((j : ℝ) + 1 / 2) * dx - (j : ℝ) * dx = (1 / 2 : ℝ) * dx := by ring
  have h2 : ((j : ℝ) + 1) * dx - ((j : ℝ) + 1 / 2) * dx = (1 / 2 : ℝ) * dx := by ring
  have h3 : ((((j : ℝ) + 1 / 2) * dx - (j : ℝ) * dx) ^ 2 -
      ((j : ℝ) * dx - (j : ℝ) * dx) ^ 2) / (2 * dx) = (1 / 8 : ℝ) * dx := by
    field_simp [hdx]; ring
  have h4 : ((((j : ℝ) + 1) * dx - ((j : ℝ) + 1) * dx) ^ 2 -
      (((j : ℝ) + 1 / 2) * dx - ((j : ℝ) + 1) * dx) ^ 2) / (2 * dx) = -(1 / 8 : ℝ) * dx := by
    field_simp [hdx]; ring
  rw [h3, h4, h1, h2, smul_add, smul_add, smul_add, smul_smul, smul_smul, smul_smul, smul_smul,
    show dx⁻¹ * ((1 / 2 : ℝ) * dx) = 1 / 2 by field_simp [hdx],
    show dx⁻¹ * ((1 / 8 : ℝ) * dx) = 1 / 8 by field_simp [hdx],
    show dx⁻¹ * (-(1 / 8 : ℝ) * dx) = -(1 / 8) by field_simp [hdx]]
  module

end StaggeredCellAverage

/-! ### 2. Staggered Lax–Friedrichs and Nessyahu–Tadmor (NT) Schemes -/

section FullyDiscreteCentral

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- First-order staggered Lax–Friedrichs (LxF) update with physical flux `f` and mesh ratio
`lam = Δt / Δx`:
$\bar{u}_{j+1/2}^{n+1} = \frac{1}{2}(\bar{u}_j^n + \bar{u}_{j+1}^n) -
\lambda (f(u_{j+1}^n) - f(u_j^n))$. -/
noncomputable def lxFStaggeredStep (f : E → E) (lam : ℝ) (u : ℤ → E) (j : ℤ) : E :=
  (1 / 2 : ℝ) • (u j + u (j + 1)) - lam • (f (u (j + 1)) - f (u j))

/-- Definitional unfolding of `lxFStaggeredStep`. -/
theorem lxFStaggeredStep_def (f : E → E) (lam : ℝ) (u : ℤ → E) :
    lxFStaggeredStep f lam u =
      fun j ↦ (1 / 2 : ℝ) • (u j + u (j + 1)) - lam • (f (u (j + 1)) - f (u j)) := rfl

/-- Pointwise evaluation of `lxFStaggeredStep` at staggered cell index `j : ℤ`. -/
@[simp, grind =]
theorem lxFStaggeredStep_apply (f : E → E) (lam : ℝ) (u : ℤ → E) (j : ℤ) :
    lxFStaggeredStep f lam u j =
      (1 / 2 : ℝ) • (u j + u (j + 1)) - lam • (f (u (j + 1)) - f (u j)) := rfl

/-- A spatially constant state is preserved by `lxFStaggeredStep`. -/
theorem lxFStaggeredStep_const (f : E → E) (lam : ℝ) (c : E) (j : ℤ) :
    lxFStaggeredStep f lam (fun _ ↦ c) j = c := by
  rw [lxFStaggeredStep_apply, sub_self, smul_zero, sub_zero]
  module

/-- Midpoint predictor state $u_j^{n+1/2} = \bar{u}_j^n - \frac{\lambda}{2} f'_j$ of the
Nessyahu–Tadmor scheme. -/
noncomputable def ntMidpoint (lam : ℝ) (u f' : ℤ → E) (j : ℤ) : E :=
  u j - (lam / 2) • f' j

/-- Definitional unfolding of `ntMidpoint`. -/
theorem ntMidpoint_def (lam : ℝ) (u f' : ℤ → E) :
    ntMidpoint lam u f' = fun j ↦ u j - (lam / 2) • f' j := rfl

/-- Pointwise evaluation of `ntMidpoint` at cell index `j : ℤ`. -/
@[simp, grind =]
theorem ntMidpoint_apply (lam : ℝ) (u f' : ℤ → E) (j : ℤ) :
    ntMidpoint lam u f' j = u j - (lam / 2) • f' j := rfl

/-- Second-order staggered Nessyahu–Tadmor (NT) update with physical flux `f`, mesh ratio `lam`,
cell averages `u`, numerical state slopes `u'`, and numerical flux slopes `f'`:
$\bar{u}_{j+1/2}^{n+1} = \frac{1}{2}(\bar{u}_j^n + \bar{u}_{j+1}^n) +
\frac{1}{8}(u'_j - u'_{j+1}) - \lambda(f(u_{j+1}^{n+1/2}) - f(u_j^{n+1/2}))$. -/
noncomputable def ntStep (f : E → E) (lam : ℝ) (u u' f' : ℤ → E) (j : ℤ) : E :=
  (1 / 2 : ℝ) • (u j + u (j + 1)) + (1 / 8 : ℝ) • (u' j - u' (j + 1)) -
    lam • (f (ntMidpoint lam u f' (j + 1)) - f (ntMidpoint lam u f' j))

/-- Definitional unfolding of `ntStep`. -/
theorem ntStep_def (f : E → E) (lam : ℝ) (u u' f' : ℤ → E) :
    ntStep f lam u u' f' = fun j ↦
      (1 / 2 : ℝ) • (u j + u (j + 1)) + (1 / 8 : ℝ) • (u' j - u' (j + 1)) -
        lam • (f (ntMidpoint lam u f' (j + 1)) - f (ntMidpoint lam u f' j)) := rfl

/-- Pointwise evaluation of `ntStep` at staggered cell index `j : ℤ`. -/
@[simp, grind =]
theorem ntStep_apply (f : E → E) (lam : ℝ) (u u' f' : ℤ → E) (j : ℤ) :
    ntStep f lam u u' f' j =
      (1 / 2 : ℝ) • (u j + u (j + 1)) + (1 / 8 : ℝ) • (u' j - u' (j + 1)) -
        lam • (f (ntMidpoint lam u f' (j + 1)) - f (ntMidpoint lam u f' j)) := rfl

/-- A spatially constant state with zero slopes is preserved by `ntStep`. -/
theorem ntStep_const (f : E → E) (lam : ℝ) (c : E) (j : ℤ) :
    ntStep f lam (fun _ ↦ c) 0 0 j = c := by
  simp only [ntStep_apply, ntMidpoint_apply, Pi.zero_apply, sub_self, smul_zero, add_zero, sub_zero]
  module

/-- When both numerical slopes vanish (`u' = 0`, `f' = 0`), the Nessyahu–Tadmor scheme reduces
identically to the first-order staggered Lax–Friedrichs scheme `lxFStaggeredStep`. -/
theorem ntStep_zero_slopes (f : E → E) (lam : ℝ) (u : ℤ → E) :
    ntStep f lam u 0 0 = lxFStaggeredStep f lam u := by
  funext j
  simp [ntStep_apply, lxFStaggeredStep_apply, ntMidpoint_apply]

/-- Conservative staggered central scheme update
$\bar{u}_{j+1/2}^{n+1} = \frac{1}{2}(\bar{u}_j^n + \bar{u}_{j+1}^n) -
\lambda (g_{j+1} - g_j)$ with numerical flux sequence `g`. -/
noncomputable def ntConservativeStep (lam : ℝ) (u g : ℤ → E) (j : ℤ) : E :=
  (1 / 2 : ℝ) • (u j + u (j + 1)) - lam • (g (j + 1) - g j)

/-- Definitional unfolding of `ntConservativeStep`. -/
theorem ntConservativeStep_def (lam : ℝ) (u g : ℤ → E) :
    ntConservativeStep lam u g =
      fun j ↦ (1 / 2 : ℝ) • (u j + u (j + 1)) - lam • (g (j + 1) - g j) := rfl

/-- Pointwise evaluation of `ntConservativeStep` at staggered cell index `j : ℤ`. -/
@[simp, grind =]
theorem ntConservativeStep_apply (lam : ℝ) (u g : ℤ → E) (j : ℤ) :
    ntConservativeStep lam u g j =
      (1 / 2 : ℝ) • (u j + u (j + 1)) - lam • (g (j + 1) - g j) := rfl

/-- Modified numerical flux $g_j = f(u_j^{n+1/2}) + \frac{1}{8\lambda} u'_j$ casting the
Nessyahu–Tadmor scheme into staggered conservative form. -/
noncomputable def ntModifiedFlux (f : E → E) (lam : ℝ) (u u' f' : ℤ → E) (j : ℤ) : E :=
  f (ntMidpoint lam u f' j) + (1 / (8 * lam)) • u' j

/-- Definitional unfolding of `ntModifiedFlux`. -/
theorem ntModifiedFlux_def (f : E → E) (lam : ℝ) (u u' f' : ℤ → E) :
    ntModifiedFlux f lam u u' f' =
      fun j ↦ f (ntMidpoint lam u f' j) + (1 / (8 * lam)) • u' j := rfl

/-- Pointwise evaluation of `ntModifiedFlux` at cell index `j : ℤ`. -/
@[simp, grind =]
theorem ntModifiedFlux_apply (f : E → E) (lam : ℝ) (u u' f' : ℤ → E) (j : ℤ) :
    ntModifiedFlux f lam u u' f' j =
      f (ntMidpoint lam u f' j) + (1 / (8 * lam)) • u' j := rfl

/-- For nonzero mesh ratio $\lambda \ne 0$, the Nessyahu–Tadmor scheme `ntStep` coincides
identically with the conservative staggered form `ntConservativeStep` using the modified numerical
flux `ntModifiedFlux`. -/
theorem ntStep_eq_ntConservativeStep {lam : ℝ} (hlam : lam ≠ 0) (f : E → E) (u u' f' : ℤ → E) :
    ntStep f lam u u' f' = ntConservativeStep lam u (ntModifiedFlux f lam u u' f') := by
  funext j
  rw [ntStep_apply, ntConservativeStep_apply, ntModifiedFlux_apply, ntModifiedFlux_apply]
  have hcoeff : lam * (1 / (8 * lam)) = 1 / 8 := by field_simp [hlam]
  have hsub :
      (f (ntMidpoint lam u f' (j + 1)) + (1 / (8 * lam)) • u' (j + 1)) -
        (f (ntMidpoint lam u f' j) + (1 / (8 * lam)) • u' j) =
      (f (ntMidpoint lam u f' (j + 1)) - f (ntMidpoint lam u f' j)) +
        (1 / (8 * lam)) • (u' (j + 1) - u' j) := by
    module
  rw [hsub, smul_add lam, smul_smul, hcoeff]
  module

end FullyDiscreteCentral

section VectorFluxSlopes

/-- Vector-valued exact flux-Jacobian numerical slope `\label{eq:f slope jacob}`:
$\mathbf{f}'_j = D\mathbf{f}(\bar{\mathbf{u}}_j)\,\mathbf{u}'_j$. -/
noncomputable def ntJacobianFluxSlope {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → E) (u u' : ℤ → E) (j : ℤ) : E :=
  fderiv ℝ f (u j) (u' j)

/-- Definitional unfolding of `ntJacobianFluxSlope`. -/
theorem ntJacobianFluxSlope_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → E) (u u' : ℤ → E) (j : ℤ) :
    ntJacobianFluxSlope f u u' j = fderiv ℝ f (u j) (u' j) := rfl

/-- When the state slopes vanish (`u' = 0`), the Jacobian flux slope `ntJacobianFluxSlope`
vanishes identically. -/
@[simp]
theorem ntJacobianFluxSlope_zero_slopes {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → E) (u : ℤ → E) :
    ntJacobianFluxSlope f u 0 = 0 := by
  funext j
  simp [ntJacobianFluxSlope_def]

/-- In the scalar case `E = ℝ` with `HasDerivAt f (a (u j)) (u j)`, `ntJacobianFluxSlope`
coincides with `a (u j) * u' j`. -/
theorem ntJacobianFluxSlope_real_eq {f a : ℝ → ℝ} {u u' : ℤ → ℝ} {j : ℤ}
    (hf : HasDerivAt f (a (u j)) (u j)) :
    ntJacobianFluxSlope f u u' j = a (u j) * u' j := by
  rw [ntJacobianFluxSlope_def, hf.hasFDerivAt.fderiv]
  simp [mul_comm]

/-- Jacobian-free componentwise minmod numerical flux slope `\label{eq:f slope jacob-free}` on
`Fin k → ℝ`:
$\mathbf{f}'_j = \mathrm{minmod}(\Delta \mathbf{f}_{j-1/2}, \Delta \mathbf{f}_{j+1/2})$. -/
noncomputable def piMinmodFluxSlope {k : ℕ} (f : (Fin k → ℝ) → (Fin k → ℝ))
    (u : ℤ → Fin k → ℝ) (j : ℤ) : Fin k → ℝ :=
  piMinmod (f (u j) - f (u (j - 1))) (f (u (j + 1)) - f (u j))

/-- Definitional unfolding of `piMinmodFluxSlope`. -/
theorem piMinmodFluxSlope_def {k : ℕ} (f : (Fin k → ℝ) → (Fin k → ℝ))
    (u : ℤ → Fin k → ℝ) (j : ℤ) :
    piMinmodFluxSlope f u j =
      piMinmod (f (u j) - f (u (j - 1))) (f (u (j + 1)) - f (u j)) := rfl

/-- Componentwise evaluation of `piMinmodFluxSlope`. -/
@[simp, grind =]
theorem piMinmodFluxSlope_apply {k : ℕ} (f : (Fin k → ℝ) → (Fin k → ℝ))
    (u : ℤ → Fin k → ℝ) (j : ℤ) (i : Fin k) :
    piMinmodFluxSlope f u j i =
      minmod (f (u j) i - f (u (j - 1)) i) (f (u (j + 1)) i - f (u j) i) := rfl

/-- A spatially constant state has zero `piMinmodFluxSlope`. -/
@[simp]
theorem piMinmodFluxSlope_const {k : ℕ} (f : (Fin k → ℝ) → (Fin k → ℝ))
    (c : Fin k → ℝ) (j : ℤ) :
    piMinmodFluxSlope f (fun _ ↦ c) j = 0 := by
  simp [piMinmodFluxSlope_def]

end VectorFluxSlopes

/-! ### 3. General TVD Condition for Staggered Conservative Schemes -/

section StaggeredTVD

private lemma abs_sub_add_abs_add_eq_two_mul_abs {x e : ℝ} (h : |e| ≤ |x|) :
    |x - e| + |x + e| = 2 * |x| := by
  rcases le_or_gt 0 x with hx | hx
  · rw [abs_of_nonneg hx] at h ⊢
    rcases abs_le.mp h with ⟨h1, h2⟩
    rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
    ring
  · rw [abs_of_neg hx] at h ⊢
    rcases abs_le.mp h with ⟨h1, h2⟩
    rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
    ring

/-- Adjacent staggered-cell difference identity for `ntConservativeStep` on `ℤ → ℝ`:
$\bar{u}_{j+1/2}^{n+1} - \bar{u}_{j-1/2}^{n+1} =
(\frac{1}{2}\Delta u_{j+1/2} - \lambda \Delta g_{j+1/2}) +
(\frac{1}{2}\Delta u_{j-1/2} + \lambda \Delta g_{j-1/2})$. -/
theorem ntConservativeStep_sub_pred (lam : ℝ) (u g : ℤ → ℝ) (j : ℤ) :
    ntConservativeStep lam u g j - ntConservativeStep lam u g (j - 1) =
      ((1 / 2 : ℝ) * (u (j + 1) - u j) - lam * (g (j + 1) - g j)) +
        ((1 / 2 : ℝ) * (u j - u (j - 1)) + lam * (g j - g (j - 1))) := by
  rw [ntConservativeStep_apply, ntConservativeStep_apply]
  simp only [smul_eq_mul, sub_add_cancel]
  ring

private lemma ntConservativeStep_tvd_aux {lam : ℝ} {u g : ℤ → ℝ} (hu : HasBoundedDiscreteTV u)
    (hcfl : ∀ j : ℤ, |lam * (g (j + 1) - g j)| ≤ (1 / 2 : ℝ) * |u (j + 1) - u j|) :
    HasBoundedDiscreteTV (ntConservativeStep lam u g) ∧
      discreteTotalVariation (ntConservativeStep lam u g) ≤ discreteTotalVariation u := by
  let a : ℤ → ℝ := fun j ↦ |(1 / 2 : ℝ) * (u (j + 1) - u j) - lam * (g (j + 1) - g j)|
  let b : ℤ → ℝ := fun j ↦ |(1 / 2 : ℝ) * (u (j + 1) - u j) + lam * (g (j + 1) - g j)|
  have hab_eq : ∀ j : ℤ, a j + b j = |u (j + 1) - u j| := fun j ↦ by
    have hbound : |lam * (g (j + 1) - g j)| ≤ |(1 / 2 : ℝ) * (u (j + 1) - u j)| := by
      rw [abs_mul (1 / 2 : ℝ), abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      exact hcfl j
    have hsum := abs_sub_add_abs_add_eq_two_mul_abs hbound
    rw [abs_mul (1 / 2 : ℝ), abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)] at hsum
    dsimp only [a, b]
    linarith
  have ha_sum : Summable a :=
    hu.of_nonneg_of_le (fun _ ↦ abs_nonneg _) fun j ↦ by
      linarith [hab_eq j, abs_nonneg ((1 / 2 : ℝ) * (u (j + 1) - u j) + lam * (g (j + 1) - g j))]
  have hb_sum : Summable b :=
    hu.of_nonneg_of_le (fun _ ↦ abs_nonneg _) fun j ↦ by
      linarith [hab_eq j, abs_nonneg ((1 / 2 : ℝ) * (u (j + 1) - u j) - lam * (g (j + 1) - g j))]
  have ha_shift : Summable (fun j : ℤ ↦ a (j + 1)) :=
    (Equiv.addRight (1 : ℤ)).summable_iff.mpr ha_sum
  have hmaj_sum : Summable (fun j : ℤ ↦ a (j + 1) + b j) := ha_shift.add hb_sum
  have hpt : ∀ j : ℤ,
      |ntConservativeStep lam u g (j + 1) - ntConservativeStep lam u g j| ≤ a (j + 1) + b j :=
    fun j ↦ by
      have hdiff := ntConservativeStep_sub_pred lam u g (j + 1)
      simp only [add_sub_cancel_right] at hdiff
      rw [hdiff]
      exact abs_add_le _ _
  have htv_bdd : HasBoundedDiscreteTV (ntConservativeStep lam u g) :=
    hmaj_sum.of_nonneg_of_le (fun _ ↦ abs_nonneg _) hpt
  have ha_tsum : (∑' j : ℤ, a (j + 1)) = ∑' j : ℤ, a j :=
    (Equiv.addRight (1 : ℤ)).tsum_eq a
  refine ⟨htv_bdd, ?_⟩
  rw [discreteTotalVariation_def, discreteTotalVariation_def]
  refine (Summable.tsum_le_tsum hpt htv_bdd hmaj_sum).trans_eq ?_
  rw [Summable.tsum_add ha_shift hb_sum, ha_tsum, ← Summable.tsum_add ha_sum hb_sum]
  exact tsum_congr hab_eq

/-- Bounded discrete total variation is preserved by `ntConservativeStep` under the generalized
CFL condition $|\lambda (g_{j+1} - g_j)| \le \frac{1}{2} |u_{j+1} - u_j|$. -/
theorem hasBoundedDiscreteTV_ntConservativeStep {lam : ℝ} {u g : ℤ → ℝ}
    (hu : HasBoundedDiscreteTV u)
    (hcfl : ∀ j : ℤ, |lam * (g (j + 1) - g j)| ≤ (1 / 2 : ℝ) * |u (j + 1) - u j|) :
    HasBoundedDiscreteTV (ntConservativeStep lam u g) :=
  (ntConservativeStep_tvd_aux hu hcfl).1

/-- Total-variation diminishing (TVD) stability of the staggered conservative scheme
`ntConservativeStep` under the generalized CFL condition
$|\lambda (g_{j+1} - g_j)| \le \frac{1}{2} |u_{j+1} - u_j|$. -/
theorem discreteTotalVariation_ntConservativeStep_le {lam : ℝ} {u g : ℤ → ℝ}
    (hu : HasBoundedDiscreteTV u)
    (hcfl : ∀ j : ℤ, |lam * (g (j + 1) - g j)| ≤ (1 / 2 : ℝ) * |u (j + 1) - u j|) :
    discreteTotalVariation (ntConservativeStep lam u g) ≤ discreteTotalVariation u :=
  (ntConservativeStep_tvd_aux hu hcfl).2

/-- Quotient-form TVD stability of `ntConservativeStep` for $\lambda \ge 0$: if
$\Delta g_{j+1/2} = 0$ whenever $\Delta u_{j+1/2} = 0$ and
$\lambda |\Delta g_{j+1/2} / \Delta u_{j+1/2}| \le \frac{1}{2}$ whenever $\Delta u_{j+1/2} \ne 0$,
then `ntConservativeStep lam u g` is TVD. -/
theorem discreteTotalVariation_ntConservativeStep_le_of_div {lam : ℝ} {u g : ℤ → ℝ}
    (hlam : 0 ≤ lam) (hu : HasBoundedDiscreteTV u)
    (hzero : ∀ j : ℤ, u (j + 1) - u j = 0 → g (j + 1) - g j = 0)
    (hcfl : ∀ j : ℤ, u (j + 1) - u j ≠ 0 →
      lam * |(g (j + 1) - g j) / (u (j + 1) - u j)| ≤ 1 / 2) :
    discreteTotalVariation (ntConservativeStep lam u g) ≤ discreteTotalVariation u := by
  refine discreteTotalVariation_ntConservativeStep_le hu fun j ↦ ?_
  by_cases hdu : u (j + 1) - u j = 0
  · rw [hdu, hzero j hdu, mul_zero, abs_zero, mul_zero]
  · have hpos : 0 < |u (j + 1) - u j| := abs_pos.mpr hdu
    have hmul := mul_le_mul_of_nonneg_right (hcfl j hdu) hpos.le
    rw [abs_div, mul_assoc, div_mul_cancel₀ _ hpos.ne'] at hmul
    rwa [abs_mul, abs_of_nonneg hlam]

/-- Bounded-TV preservation for the Nessyahu–Tadmor step `ntStep`: for $\lambda > 0$, if the
modified numerical flux $g = \mathrm{ntModifiedFlux}\,f\,\lambda\,u\,u'\,f'$ satisfies
$|\lambda (g_{j+1} - g_j)| \le \frac{1}{2}|u_{j+1} - u_j|$ for all $j \in \mathbb{Z}$,
then `ntStep f lam u u' f'` has bounded discrete total variation. -/
theorem hasBoundedDiscreteTV_ntStep {f : ℝ → ℝ} {lam : ℝ} {u u' f' : ℤ → ℝ}
    (hlam : 0 < lam) (hu : HasBoundedDiscreteTV u)
    (hcfl : ∀ j : ℤ,
      |lam * (ntModifiedFlux f lam u u' f' (j + 1) - ntModifiedFlux f lam u u' f' j)| ≤
        (1 / 2 : ℝ) * |u (j + 1) - u j|) :
    HasBoundedDiscreteTV (ntStep f lam u u' f') := by
  rw [ntStep_eq_ntConservativeStep hlam.ne']
  exact hasBoundedDiscreteTV_ntConservativeStep hu hcfl

/-- Total-variation diminishing (TVD) stability for `ntStep`: for $\lambda > 0$,
if the modified numerical flux $g = \mathrm{ntModifiedFlux}\,f\,\lambda\,u\,u'\,f'$ satisfies
$|\lambda (g_{j+1} - g_j)| \le \frac{1}{2}|u_{j+1} - u_j|$ for all $j \in \mathbb{Z}$, then the
Nessyahu–Tadmor update `ntStep f lam u u' f'` is TVD. -/
theorem discreteTotalVariation_ntStep_le {f : ℝ → ℝ} {lam : ℝ} {u u' f' : ℤ → ℝ}
    (hlam : 0 < lam) (hu : HasBoundedDiscreteTV u)
    (hcfl : ∀ j : ℤ,
      |lam * (ntModifiedFlux f lam u u' f' (j + 1) - ntModifiedFlux f lam u u' f' j)| ≤
        (1 / 2 : ℝ) * |u (j + 1) - u j|) :
    discreteTotalVariation (ntStep f lam u u' f') ≤ discreteTotalVariation u := by
  rw [ntStep_eq_ntConservativeStep hlam.ne']
  exact discreteTotalVariation_ntConservativeStep_le hu hcfl

/-- Quotient-form TVD stability for `ntStep` with $\lambda > 0$: if the modified numerical flux
$g = \mathrm{ntModifiedFlux}\,f\,\lambda\,u\,u'\,f'$ satisfies $\Delta g_{j+1/2} = 0$
whenever $\Delta u_{j+1/2} = 0$ and $\lambda |\Delta g_{j+1/2} / \Delta u_{j+1/2}| \le \frac{1}{2}$
whenever $\Delta u_{j+1/2} \ne 0$, then `ntStep f lam u u' f'` is TVD. -/
theorem discreteTotalVariation_ntStep_le_of_div {f : ℝ → ℝ} {lam : ℝ} {u u' f' : ℤ → ℝ}
    (hlam : 0 < lam) (hu : HasBoundedDiscreteTV u)
    (hzero : ∀ j : ℤ, u (j + 1) - u j = 0 →
      ntModifiedFlux f lam u u' f' (j + 1) - ntModifiedFlux f lam u u' f' j = 0)
    (hcfl : ∀ j : ℤ, u (j + 1) - u j ≠ 0 →
      lam * |(ntModifiedFlux f lam u u' f' (j + 1) - ntModifiedFlux f lam u u' f' j) /
        (u (j + 1) - u j)| ≤ 1 / 2) :
    discreteTotalVariation (ntStep f lam u u' f') ≤ discreteTotalVariation u := by
  rw [ntStep_eq_ntConservativeStep hlam.ne']
  exact discreteTotalVariation_ntConservativeStep_le_of_div hlam.le hu hzero hcfl

end StaggeredTVD

/-! ### 4. Semi-Discrete Central-Upwind (KNP) and Rusanov Numerical Fluxes -/

section SemiDiscreteFluxes

section VectorFlux

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Semi-discrete central-upwind (KNP / HLL) numerical flux
$F(u_L, u_R) = \frac{a^+ f(u_L) - a^- f(u_R)}{a^+ - a^-} +
\frac{a^+ a^-}{a^+ - a^-}(u_R - u_L)$, defined directly via `hllStarFlux`. -/
noncomputable def centralUpwindFlux (f : E → E) (aNeg aPos : ℝ) (uL uR : E) : E :=
  hllStarFlux aNeg aPos uL uR (f uL) (f uR)

/-- Definitional unfolding of `centralUpwindFlux`. -/
theorem centralUpwindFlux_def (f : E → E) (aNeg aPos : ℝ) (uL uR : E) :
    centralUpwindFlux f aNeg aPos uL uR = hllStarFlux aNeg aPos uL uR (f uL) (f uR) := rfl

/-- Consistency of the semi-discrete central-upwind numerical flux: for $a^- \ne a^+$,
$F(u, u) = f(u)$. -/
theorem centralUpwindFlux_consistent {aNeg aPos : ℝ} (h : aNeg ≠ aPos) (f : E → E) (u : E) :
    centralUpwindFlux f aNeg aPos u u = f u :=
  hllStarFlux_self h u (f u)

/-- Left sonic-boundary limit of `centralUpwindFlux`: when $a^- = 0$ and $a^+ \ne 0$,
$F(u_L, u_R) = f(u_L)$. -/
theorem centralUpwindFlux_zero_left {aPos : ℝ} (haPos : aPos ≠ 0) (f : E → E) (uL uR : E) :
    centralUpwindFlux f 0 aPos uL uR = f uL :=
  hllStarFlux_zero_left haPos uL uR (f uL) (f uR)

/-- Right sonic-boundary limit of `centralUpwindFlux`: when $a^+ = 0$ and $a^- \ne 0$,
$F(u_L, u_R) = f(u_R)$. -/
theorem centralUpwindFlux_zero_right {aNeg : ℝ} (haNeg : aNeg ≠ 0) (f : E → E) (uL uR : E) :
    centralUpwindFlux f aNeg 0 uL uR = f uR :=
  hllStarFlux_zero_right haNeg uL uR (f uL) (f uR)

/-- Interface-dependent semi-discrete central-upwind numerical flux `\label{eq:semi-discrete flux}`
at interface $j + 1/2$ with interface wave-speed bounds $a^-_{j+1/2}$, $a^+_{j+1/2}$ and
reconstructed interface states $u^-_{j+1/2}$, $u^+_{j+1/2}$. -/
noncomputable def centralSemiDiscreteFlux (f : E → E) (aNeg aPos : ℤ → ℝ)
    (uL uR : ℤ → E) (j : ℤ) : E :=
  centralUpwindFlux f (aNeg j) (aPos j) (uL j) (uR j)

/-- Definitional unfolding of `centralSemiDiscreteFlux`. -/
theorem centralSemiDiscreteFlux_def (f : E → E) (aNeg aPos : ℤ → ℝ)
    (uL uR : ℤ → E) (j : ℤ) :
    centralSemiDiscreteFlux f aNeg aPos uL uR j =
      centralUpwindFlux f (aNeg j) (aPos j) (uL j) (uR j) := rfl

/-- Semi-discrete central scheme right-hand side `\label{eq:semi-discrete central scheme}` /
`\label{eq:semi-discrete ode}`:
$\frac{d}{dt}\bar{\mathbf{u}}_j(t) = -\frac{1}{\Delta x}\bigl(\mathbf{F}_{j+1/2} -
\mathbf{F}_{j-1/2}\bigr)$. -/
noncomputable def centralSemiDiscreteRHS (f : E → E) (dx : ℝ) (aNeg aPos : ℤ → ℝ)
    (uL uR : ℤ → E) (j : ℤ) : E :=
  -(1 / dx) •
    (centralSemiDiscreteFlux f aNeg aPos uL uR j -
      centralSemiDiscreteFlux f aNeg aPos uL uR (j - 1))

/-- Definitional unfolding of `centralSemiDiscreteRHS`. -/
theorem centralSemiDiscreteRHS_def (f : E → E) (dx : ℝ) (aNeg aPos : ℤ → ℝ)
    (uL uR : ℤ → E) (j : ℤ) :
    centralSemiDiscreteRHS f dx aNeg aPos uL uR j =
      -(1 / dx) •
        (centralSemiDiscreteFlux f aNeg aPos uL uR j -
          centralSemiDiscreteFlux f aNeg aPos uL uR (j - 1)) := rfl

/-- Reduction of `centralSemiDiscreteFlux` to constant interface wave speeds `a⁻` and `a⁺`. -/
theorem centralSemiDiscreteFlux_const_speeds (f : E → E) (aNeg aPos : ℝ)
    (uL uR : ℤ → E) (j : ℤ) :
    centralSemiDiscreteFlux f (fun _ ↦ aNeg) (fun _ ↦ aPos) uL uR j =
      centralUpwindFlux f aNeg aPos (uL j) (uR j) := rfl

/-- Vector-valued symmetric reduction of `centralUpwindFlux` to `laxFriedrichsFlux`: for
$a^- = -a$, $a^+ = a$ with $a \ne 0$, the semi-discrete central-upwind numerical flux reduces to
the Rusanov / local Lax–Friedrichs numerical flux. -/
theorem centralUpwindFlux_symm_eq_laxFriedrichsFlux {a : ℝ} (ha : a ≠ 0) (f : E → E)
    (uL uR : E) :
    centralUpwindFlux f (-a) a uL uR = laxFriedrichsFlux f a uL uR := by
  rw [centralUpwindFlux_def, hllStarFlux_symm ha, laxFriedrichsFlux_def]
  module

/-- Vector-valued symmetric reduction of the interface-dependent `centralSemiDiscreteFlux` to
`laxFriedrichsFlux` when $a^-_j = -a_j$, $a^+_j = a_j$, and $a_j \ne 0$. -/
theorem centralSemiDiscreteFlux_symm_eq_laxFriedrichsFlux {a : ℤ → ℝ} {j : ℤ} (ha : a j ≠ 0)
    (f : E → E) (uL uR : ℤ → E) :
    centralSemiDiscreteFlux f (fun k ↦ -a k) a uL uR j =
      laxFriedrichsFlux f (a j) (uL j) (uR j) := by
  rw [centralSemiDiscreteFlux_def, centralUpwindFlux_symm_eq_laxFriedrichsFlux ha]

end VectorFlux

/-- Reduction of the scalar interface-dependent `centralSemiDiscreteFlux` to `rusanovFlux` when
$a^-_j = -a_j$, $a^+_j = a_j$, and $a_j \ne 0$. -/
theorem centralSemiDiscreteFlux_symm_eq_rusanovFlux {a : ℤ → ℝ} {j : ℤ} (ha : a j ≠ 0)
    (f : ℝ → ℝ) (uL uR : ℤ → ℝ) :
    centralSemiDiscreteFlux f (fun k ↦ -a k) a uL uR j =
      rusanovFlux f (a j) (uL j) (uR j) := by
  rw [centralSemiDiscreteFlux_def, centralUpwindFlux_def, hllStarFlux_symm ha, rusanovFlux_def]
  simp only [smul_eq_mul]

section KNPWaveSpeeds

/-- KNP upper hyperbolic eigenvalue wave-speed estimator `\label{eq:hyper wave speeds}`:
$a^+_{j+1/2} = \max\{\lambda_N(A(u^-_{j+1/2})), \lambda_N(A(u^+_{j+1/2})), 0\}$. -/
noncomputable def knpWaveSpeedPos {N : ℕ} [NeZero N] (eigL eigR : Fin N → ℝ) : ℝ :=
  max (max (eigL ⟨N - 1, Nat.sub_lt (NeZero.pos N) zero_lt_one⟩)
    (eigR ⟨N - 1, Nat.sub_lt (NeZero.pos N) zero_lt_one⟩)) 0

/-- Definitional unfolding of `knpWaveSpeedPos`. -/
theorem knpWaveSpeedPos_def {N : ℕ} [NeZero N] (eigL eigR : Fin N → ℝ) :
    knpWaveSpeedPos eigL eigR =
      max (max (eigL ⟨N - 1, Nat.sub_lt (NeZero.pos N) zero_lt_one⟩)
        (eigR ⟨N - 1, Nat.sub_lt (NeZero.pos N) zero_lt_one⟩)) 0 := rfl

/-- KNP lower hyperbolic eigenvalue wave-speed estimator `\label{eq:hyper wave speeds}`:
$a^-_{j+1/2} = \min\{\lambda_1(A(u^-_{j+1/2})), \lambda_1(A(u^+_{j+1/2})), 0\}$. -/
noncomputable def knpWaveSpeedNeg {N : ℕ} [NeZero N] (eigL eigR : Fin N → ℝ) : ℝ :=
  min (min (eigL 0) (eigR 0)) 0

/-- Definitional unfolding of `knpWaveSpeedNeg`. -/
theorem knpWaveSpeedNeg_def {N : ℕ} [NeZero N] (eigL eigR : Fin N → ℝ) :
    knpWaveSpeedNeg eigL eigR = min (min (eigL 0) (eigR 0)) 0 := rfl

/-- Nonnegativity of `knpWaveSpeedPos`: $0 \le a^+_{j+1/2}$. -/
theorem knpWaveSpeedPos_nonneg {N : ℕ} [NeZero N] (eigL eigR : Fin N → ℝ) :
    0 ≤ knpWaveSpeedPos eigL eigR :=
  le_max_right _ _

/-- Nonpositivity of `knpWaveSpeedNeg`: $a^-_{j+1/2} \le 0$. -/
theorem knpWaveSpeedNeg_nonpos {N : ℕ} [NeZero N] (eigL eigR : Fin N → ℝ) :
    knpWaveSpeedNeg eigL eigR ≤ 0 :=
  min_le_right _ _

/-- Ordering between the KNP lower and upper wave speeds: $a^-_{j+1/2} \le a^+_{j+1/2}$. -/
theorem knpWaveSpeedNeg_le_knpWaveSpeedPos {N : ℕ} [NeZero N] (eigL eigR : Fin N → ℝ) :
    knpWaveSpeedNeg eigL eigR ≤ knpWaveSpeedPos eigL eigR :=
  (knpWaveSpeedNeg_nonpos eigL eigR).trans (knpWaveSpeedPos_nonneg eigL eigR)

/-- Comparison bound for `knpWaveSpeedPos`: any nonnegative upper bound on the largest left and
right eigenvalues dominates `knpWaveSpeedPos`. -/
theorem knpWaveSpeedPos_le {N : ℕ} [NeZero N] {eigL eigR : Fin N → ℝ} {aPos : ℝ}
    (haPos : 0 ≤ aPos)
    (hL : eigL ⟨N - 1, Nat.sub_lt (NeZero.pos N) zero_lt_one⟩ ≤ aPos)
    (hR : eigR ⟨N - 1, Nat.sub_lt (NeZero.pos N) zero_lt_one⟩ ≤ aPos) :
    knpWaveSpeedPos eigL eigR ≤ aPos :=
  max_le (max_le hL hR) haPos

/-- Comparison bound for `knpWaveSpeedNeg`: any nonpositive lower bound on the smallest left and
right eigenvalues lies below `knpWaveSpeedNeg`. -/
theorem le_knpWaveSpeedNeg {N : ℕ} [NeZero N] {eigL eigR : Fin N → ℝ} {aNeg : ℝ}
    (haNeg : aNeg ≤ 0) (hL : aNeg ≤ eigL 0) (hR : aNeg ≤ eigR 0) :
    aNeg ≤ knpWaveSpeedNeg eigL eigR :=
  le_min (le_min hL hR) haNeg

/-- Monotonicity of `knpWaveSpeedPos` with respect to pointwise ordering of the largest left and
right eigenvalues. -/
theorem knpWaveSpeedPos_mono {N : ℕ} [NeZero N] {eigL₁ eigR₁ eigL₂ eigR₂ : Fin N → ℝ}
    (hL : eigL₁ ⟨N - 1, Nat.sub_lt (NeZero.pos N) zero_lt_one⟩ ≤
      eigL₂ ⟨N - 1, Nat.sub_lt (NeZero.pos N) zero_lt_one⟩)
    (hR : eigR₁ ⟨N - 1, Nat.sub_lt (NeZero.pos N) zero_lt_one⟩ ≤
      eigR₂ ⟨N - 1, Nat.sub_lt (NeZero.pos N) zero_lt_one⟩) :
    knpWaveSpeedPos eigL₁ eigR₁ ≤ knpWaveSpeedPos eigL₂ eigR₂ :=
  max_le_max (max_le_max hL hR) le_rfl

/-- Monotonicity of `knpWaveSpeedNeg` with respect to pointwise ordering of the smallest left and
right eigenvalues. -/
theorem knpWaveSpeedNeg_mono {N : ℕ} [NeZero N] {eigL₁ eigR₁ eigL₂ eigR₂ : Fin N → ℝ}
    (hL : eigL₁ 0 ≤ eigL₂ 0) (hR : eigR₁ 0 ≤ eigR₂ 0) :
    knpWaveSpeedNeg eigL₁ eigR₁ ≤ knpWaveSpeedNeg eigL₂ eigR₂ :=
  min_le_min (min_le_min hL hR) le_rfl

/-- When the left and right eigenvalue lists are ordered nondecreasingly, every eigenvalue at any
index `i` is bounded above by `knpWaveSpeedPos`. -/
theorem le_knpWaveSpeedPos_of_monotone {N : ℕ} [NeZero N] {eigL eigR : Fin N → ℝ}
    (hL : Monotone eigL) (hR : Monotone eigR) (i : Fin N) :
    eigL i ≤ knpWaveSpeedPos eigL eigR ∧ eigR i ≤ knpWaveSpeedPos eigL eigR := by
  let iMax : Fin N := ⟨N - 1, Nat.sub_lt (NeZero.pos N) zero_lt_one⟩
  have hi : i ≤ iMax := Nat.le_sub_one_of_lt i.isLt
  have hLmax : eigL iMax ≤ knpWaveSpeedPos eigL eigR :=
    (le_max_left _ _).trans (le_max_left _ _)
  have hRmax : eigR iMax ≤ knpWaveSpeedPos eigL eigR :=
    (le_max_right _ _).trans (le_max_left _ _)
  exact ⟨(hL hi).trans hLmax, (hR hi).trans hRmax⟩

/-- When the left and right eigenvalue lists are ordered nondecreasingly, `knpWaveSpeedNeg` is
bounded above by every eigenvalue at any index `i`. -/
theorem knpWaveSpeedNeg_le_of_monotone {N : ℕ} [NeZero N] {eigL eigR : Fin N → ℝ}
    (hL : Monotone eigL) (hR : Monotone eigR) (i : Fin N) :
    knpWaveSpeedNeg eigL eigR ≤ eigL i ∧ knpWaveSpeedNeg eigL eigR ≤ eigR i := by
  have hi : (0 : Fin N) ≤ i := Fin.zero_le i
  have hLmin : knpWaveSpeedNeg eigL eigR ≤ eigL 0 :=
    (min_le_left _ _).trans (min_le_left _ _)
  have hRmin : knpWaveSpeedNeg eigL eigR ≤ eigR 0 :=
    (min_le_left _ _).trans (min_le_right _ _)
  exact ⟨hLmin.trans (hL hi), hRmin.trans (hR hi)⟩

/-- Strict separation `a⁻ < a⁺` for monotone hyperbolic spectra whenever at least one left or
right eigenvalue is nonzero. -/
theorem knpWaveSpeedNeg_lt_knpWaveSpeedPos_of_ne_zero {N : ℕ} [NeZero N] {eigL eigR : Fin N → ℝ}
    (hL : Monotone eigL) (hR : Monotone eigR)
    (hne : (∃ i, eigL i ≠ 0) ∨ (∃ i, eigR i ≠ 0)) :
    knpWaveSpeedNeg eigL eigR < knpWaveSpeedPos eigL eigR := by
  rcases hne with ⟨i, hi⟩ | ⟨i, hi⟩
  · rcases lt_or_gt_of_ne hi with hlt | hgt
    · exact ((knpWaveSpeedNeg_le_of_monotone hL hR i).1.trans_lt hlt).trans_le
        (knpWaveSpeedPos_nonneg eigL eigR)
    · exact (knpWaveSpeedNeg_nonpos eigL eigR).trans_lt
        (hgt.trans_le (le_knpWaveSpeedPos_of_monotone hL hR i).1)
  · rcases lt_or_gt_of_ne hi with hlt | hgt
    · exact ((knpWaveSpeedNeg_le_of_monotone hL hR i).2.trans_lt hlt).trans_le
        (knpWaveSpeedPos_nonneg eigL eigR)
    · exact (knpWaveSpeedNeg_nonpos eigL eigR).trans_lt
        (hgt.trans_le (le_knpWaveSpeedPos_of_monotone hL hR i).2)

end KNPWaveSpeeds

/-- Comparison of the KNP central-upwind flux `centralUpwindFlux` with the Kurganov–Lin
central-upwind flux `cuFlux` on `Fin m → ℝ` when $a^- \ne a^+$: `centralUpwindFlux` coincides
with `cuFlux` plus the limited anti-diffusion correction. -/
theorem centralUpwindFlux_pi_eq_cuFlux {m : ℕ} {aNeg aPos : ℝ} (h : aNeg ≠ aPos)
    (f : (Fin m → ℝ) → (Fin m → ℝ)) (uL uR : Fin m → ℝ) :
    centralUpwindFlux f aNeg aPos uL uR =
      cuFlux aNeg aPos uL uR (f uL) (f uR) +
        ((aPos * aNeg) / (aPos - aNeg)) •
          cuAntiDiffusion aNeg aPos uL uR (f uL) (f uR) := by
  rw [centralUpwindFlux_def, cuFlux_eq_hllStarFlux_sub h, sub_add_cancel]

/-- Explicit scalar formula for the semi-discrete central-upwind numerical flux:
$F(u, v) = \frac{a^+ f(u) - a^- f(v)}{a^+ - a^-} + \frac{a^+ a^-}{a^+ - a^-}(v - u)$. -/
theorem centralUpwindFlux_real_eq (f : ℝ → ℝ) (aNeg aPos u v : ℝ) :
    centralUpwindFlux f aNeg aPos u v =
      (aPos * f u - aNeg * f v) / (aPos - aNeg) + (aPos * aNeg) / (aPos - aNeg) * (v - u) := by
  rw [centralUpwindFlux_def, hllStarFlux_def]
  simp only [smul_eq_mul]
  ring

/-- For symmetric wave-speed bounds $a^- = -a$, $a^+ = a$ with $a \ne 0$, the scalar
central-upwind numerical flux reduces identically to the Rusanov flux `rusanovFlux`. -/
theorem centralUpwindFlux_symm_eq_rusanovFlux {a : ℝ} (ha : a ≠ 0) (f : ℝ → ℝ) (u v : ℝ) :
    centralUpwindFlux f (-a) a u v = rusanovFlux f a u v := by
  rw [centralUpwindFlux_def, hllStarFlux_symm ha, rusanovFlux_def]
  simp only [smul_eq_mul]

/-- Partial derivative of the scalar central-upwind numerical flux with respect to its left
argument $u$:
$\partial_u F(u, v) = \frac{a^+ (f'(u) - a^-)}{a^+ - a^-}$ whenever $a^- \ne a^+$. -/
theorem hasDerivAt_centralUpwindFlux_left {f : ℝ → ℝ} {aNeg aPos u v f' : ℝ} (h : aNeg ≠ aPos)
    (hf : HasDerivAt f f' u) :
    HasDerivAt (fun w ↦ centralUpwindFlux f aNeg aPos w v)
      (aPos * (f' - aNeg) / (aPos - aNeg)) u := by
  have hfn : (fun w ↦ centralUpwindFlux f aNeg aPos w v) =
      fun w ↦ (aPos * f w - aNeg * f v) / (aPos - aNeg) +
        (aPos * aNeg) / (aPos - aNeg) * (v - w) := by
    funext w
    exact centralUpwindFlux_real_eq f aNeg aPos w v
  rw [hfn]
  have h1 : HasDerivAt (fun w ↦ (aPos * f w - aNeg * f v) / (aPos - aNeg))
      ((aPos * f') / (aPos - aNeg)) u := by
    simpa using ((hf.const_mul aPos).sub_const (aNeg * f v)).div_const (aPos - aNeg)
  have h2 : HasDerivAt (fun w ↦ (aPos * aNeg) / (aPos - aNeg) * (v - w))
      ((aPos * aNeg) / (aPos - aNeg) * (-1)) u := by
    simpa using ((hasDerivAt_const u v).sub (hasDerivAt_id u)).const_mul
      ((aPos * aNeg) / (aPos - aNeg))
  convert h1.add h2 using 1
  have hne : aPos - aNeg ≠ 0 := sub_ne_zero.mpr h.symm
  field_simp [hne]
  ring

/-- Partial derivative of the scalar central-upwind numerical flux with respect to its right
argument $v$:
$\partial_v F(u, v) = \frac{a^- (a^+ - f'(v))}{a^+ - a^-}$ whenever $a^- \ne a^+$. -/
theorem hasDerivAt_centralUpwindFlux_right {f : ℝ → ℝ} {aNeg aPos u v f' : ℝ} (h : aNeg ≠ aPos)
    (hf : HasDerivAt f f' v) :
    HasDerivAt (fun w ↦ centralUpwindFlux f aNeg aPos u w)
      (aNeg * (aPos - f') / (aPos - aNeg)) v := by
  have hfn : (fun w ↦ centralUpwindFlux f aNeg aPos u w) =
      fun w ↦ (aPos * f u - aNeg * f w) / (aPos - aNeg) +
        (aPos * aNeg) / (aPos - aNeg) * (w - u) := by
    funext w
    exact centralUpwindFlux_real_eq f aNeg aPos u w
  rw [hfn]
  have h1 : HasDerivAt (fun w ↦ (aPos * f u - aNeg * f w) / (aPos - aNeg))
      ((-(aNeg * f')) / (aPos - aNeg)) v := by
    simpa using ((hasDerivAt_const v (aPos * f u)).sub (hf.const_mul aNeg)).div_const (aPos - aNeg)
  have h2 : HasDerivAt (fun w ↦ (aPos * aNeg) / (aPos - aNeg) * (w - u))
      ((aPos * aNeg) / (aPos - aNeg) * 1) v := by
    simpa using ((hasDerivAt_id v).sub_const u).const_mul ((aPos * aNeg) / (aPos - aNeg))
  convert h1.add h2 using 1
  have hne : aPos - aNeg ≠ 0 := sub_ne_zero.mpr h.symm
  field_simp [hne]
  ring

/-- Range bound on the left partial derivative of the central-upwind flux: when $0 \le a^+$,
$a^- < a^+$, and $a^- \le f' \le a^+$, we have
$0 \le \frac{a^+ (f' - a^-)}{a^+ - a^-} \le a^+$. -/
theorem centralUpwindFlux_deriv_left_mem_Icc {aNeg aPos f' : ℝ}
    (haPos : 0 ≤ aPos) (hlt : aNeg < aPos) (hfL : aNeg ≤ f') (hfR : f' ≤ aPos) :
    0 ≤ aPos * (f' - aNeg) / (aPos - aNeg) ∧ aPos * (f' - aNeg) / (aPos - aNeg) ≤ aPos := by
  have hden : 0 < aPos - aNeg := sub_pos.mpr hlt
  refine ⟨div_nonneg (mul_nonneg haPos (sub_nonneg.mpr hfL)) hden.le, ?_⟩
  rw [div_le_iff₀ hden]
  exact mul_le_mul_of_nonneg_left (sub_le_sub_right hfR aNeg) haPos

/-- Range bound on the right partial derivative of the central-upwind flux: when $a^- \le 0$,
$a^- < a^+$, and $a^- \le f' \le a^+$, we have
$a^- \le \frac{a^- (a^+ - f')}{a^+ - a^-} \le 0$. -/
theorem centralUpwindFlux_deriv_right_mem_Icc {aNeg aPos f' : ℝ}
    (haNeg : aNeg ≤ 0) (hlt : aNeg < aPos) (hfL : aNeg ≤ f') (hfR : f' ≤ aPos) :
    aNeg ≤ aNeg * (aPos - f') / (aPos - aNeg) ∧ aNeg * (aPos - f') / (aPos - aNeg) ≤ 0 := by
  have hden : 0 < aPos - aNeg := sub_pos.mpr hlt
  refine ⟨?_, div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg haNeg
    (sub_nonneg.mpr hfR)) hden.le⟩
  rw [le_div_iff₀ hden]
  nlinarith

/-- Monotonicity of the scalar central-upwind numerical flux in its left argument $u$ when
$0 \le a^+$, $a^- < a^+$, and $a^- \le f'(x) \le a^+$ everywhere. -/
theorem centralUpwindFlux_monotone_left {f df : ℝ → ℝ} {aNeg aPos : ℝ}
    (haPos : 0 ≤ aPos) (hlt : aNeg < aPos)
    (hf : ∀ x, HasDerivAt f (df x) x) (hbound : ∀ x, aNeg ≤ df x ∧ df x ≤ aPos) (v : ℝ) :
    Monotone (fun u ↦ centralUpwindFlux f aNeg aPos u v) :=
  monotone_of_hasDerivAt_nonneg
    (fun u ↦ hasDerivAt_centralUpwindFlux_left hlt.ne (hf u))
    (fun u ↦ (centralUpwindFlux_deriv_left_mem_Icc haPos hlt (hbound u).1 (hbound u).2).1)

/-- Antitonicity of the scalar central-upwind numerical flux in its right argument $v$ when
$a^- \le 0$, $a^- < a^+$, and $a^- \le f'(x) \le a^+$ everywhere. -/
theorem centralUpwindFlux_antitone_right {f df : ℝ → ℝ} {aNeg aPos : ℝ}
    (haNeg : aNeg ≤ 0) (hlt : aNeg < aPos)
    (hf : ∀ x, HasDerivAt f (df x) x) (hbound : ∀ x, aNeg ≤ df x ∧ df x ≤ aPos) (u : ℝ) :
    Antitone (fun v ↦ centralUpwindFlux f aNeg aPos u v) :=
  antitone_of_hasDerivAt_nonpos
    (fun v ↦ hasDerivAt_centralUpwindFlux_right hlt.ne (hf v))
    (fun v ↦ (centralUpwindFlux_deriv_right_mem_Icc haNeg hlt (hbound v).1 (hbound v).2).2)

private lemma lipschitz_of_hasDerivAt_abs_le {g dg : ℝ → ℝ} {L : ℝ}
    (hg : ∀ x, HasDerivAt g (dg x) x) (hbound : ∀ x, |dg x| ≤ L) (x₁ x₂ : ℝ) :
    |g x₁ - g x₂| ≤ L * |x₁ - x₂| := by
  simpa only [Real.norm_eq_abs] using
    Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun x _ ↦ (hg x).hasDerivWithinAt)
      (fun x _ ↦ by simpa only [Real.norm_eq_abs] using hbound x)
      convex_univ (Set.mem_univ x₂) (Set.mem_univ x₁)

/-- Lipschitz bound in the left argument of the scalar central-upwind numerical flux:
$|F(u_1, v) - F(u_2, v)| \le a^+ |u_1 - u_2|$ when $0 \le a^+$, $a^- < a^+$, and
$a^- \le f'(x) \le a^+$ everywhere. -/
theorem abs_centralUpwindFlux_sub_left_le {f df : ℝ → ℝ} {aNeg aPos : ℝ}
    (haPos : 0 ≤ aPos) (hlt : aNeg < aPos)
    (hf : ∀ x, HasDerivAt f (df x) x) (hbound : ∀ x, aNeg ≤ df x ∧ df x ≤ aPos)
    (u₁ u₂ v : ℝ) :
    |centralUpwindFlux f aNeg aPos u₁ v - centralUpwindFlux f aNeg aPos u₂ v| ≤
      aPos * |u₁ - u₂| :=
  lipschitz_of_hasDerivAt_abs_le (fun x ↦ hasDerivAt_centralUpwindFlux_left hlt.ne (hf x))
    (fun x ↦ by
      have hm := centralUpwindFlux_deriv_left_mem_Icc haPos hlt (hbound x).1 (hbound x).2
      rw [abs_of_nonneg hm.1]; exact hm.2) u₁ u₂

/-- Lipschitz bound in the right argument of the scalar central-upwind numerical flux:
$|F(u, v_1) - F(u, v_2)| \le (-a^-) |v_1 - v_2|$ when $a^- \le 0$, $a^- < a^+$, and
$a^- \le f'(x) \le a^+$ everywhere. -/
theorem abs_centralUpwindFlux_sub_right_le {f df : ℝ → ℝ} {aNeg aPos : ℝ}
    (haNeg : aNeg ≤ 0) (hlt : aNeg < aPos)
    (hf : ∀ x, HasDerivAt f (df x) x) (hbound : ∀ x, aNeg ≤ df x ∧ df x ≤ aPos)
    (u v₁ v₂ : ℝ) :
    |centralUpwindFlux f aNeg aPos u v₁ - centralUpwindFlux f aNeg aPos u v₂| ≤
      (-aNeg) * |v₁ - v₂| :=
  lipschitz_of_hasDerivAt_abs_le (fun x ↦ hasDerivAt_centralUpwindFlux_right hlt.ne (hf x))
    (fun x ↦ by
      have hm := centralUpwindFlux_deriv_right_mem_Icc haNeg hlt (hbound x).1 (hbound x).2
      rw [abs_of_nonpos hm.2]; linarith [hm.1]) v₁ v₂

/-- Partial derivative of the Rusanov flux with respect to its left argument $u$:
$\partial_u F^{\mathrm{Rus}}(u, v) = \frac{1}{2}(f'(u) + a)$. -/
theorem hasDerivAt_rusanovFlux_left {f : ℝ → ℝ} {a u v f' : ℝ} (hf : HasDerivAt f f' u) :
    HasDerivAt (fun w ↦ rusanovFlux f a w v) ((1 / 2 : ℝ) * (f' + a)) u := by
  have hfn : (fun w ↦ rusanovFlux f a w v) =
      fun w ↦ (1 / 2 : ℝ) * (f w + f v) - (a / 2) * (v - w) := by
    funext w; exact rusanovFlux_def f a w v
  rw [hfn]
  have h1 : HasDerivAt (fun w ↦ (1 / 2 : ℝ) * (f w + f v)) ((1 / 2 : ℝ) * f') u := by
    simpa using (hf.add_const (f v)).const_mul (1 / 2 : ℝ)
  have h2 : HasDerivAt (fun w ↦ (a / 2) * (v - w)) ((a / 2) * (-1)) u := by
    simpa using ((hasDerivAt_const u v).sub (hasDerivAt_id u)).const_mul (a / 2)
  convert h1.sub h2 using 1
  ring

/-- Partial derivative of the Rusanov flux with respect to its right argument $v$:
$\partial_v F^{\mathrm{Rus}}(u, v) = \frac{1}{2}(f'(v) - a)$. -/
theorem hasDerivAt_rusanovFlux_right {f : ℝ → ℝ} {a u v f' : ℝ} (hf : HasDerivAt f f' v) :
    HasDerivAt (fun w ↦ rusanovFlux f a u w) ((1 / 2 : ℝ) * (f' - a)) v := by
  have hfn : (fun w ↦ rusanovFlux f a u w) =
      fun w ↦ (1 / 2 : ℝ) * (f u + f w) - (a / 2) * (w - u) := by
    funext w; exact rusanovFlux_def f a u w
  rw [hfn]
  have h1 : HasDerivAt (fun w ↦ (1 / 2 : ℝ) * (f u + f w)) ((1 / 2 : ℝ) * f') v := by
    simpa using (hf.const_add (f u)).const_mul (1 / 2 : ℝ)
  have h2 : HasDerivAt (fun w ↦ (a / 2) * (w - u)) ((a / 2) * 1) v := by
    simpa using ((hasDerivAt_id v).sub_const u).const_mul (a / 2)
  convert h1.sub h2 using 1
  ring

/-- Monotonicity of the Rusanov flux in its left argument $u$ whenever $|f'(x)| \le a$
everywhere. -/
theorem rusanovFlux_monotone_left {f df : ℝ → ℝ} {a : ℝ}
    (hf : ∀ x, HasDerivAt f (df x) x) (hbound : ∀ x, |df x| ≤ a) (v : ℝ) :
    Monotone (fun u ↦ rusanovFlux f a u v) :=
  monotone_of_hasDerivAt_nonneg
    (fun u ↦ hasDerivAt_rusanovFlux_left (hf u))
    (fun u ↦ show (0 : ℝ) ≤ (1 / 2 : ℝ) * (df u + a) by linarith [(abs_le.mp (hbound u)).1])

/-- Antitonicity of the Rusanov flux in its right argument $v$ whenever $|f'(x)| \le a$
everywhere. -/
theorem rusanovFlux_antitone_right {f df : ℝ → ℝ} {a : ℝ}
    (hf : ∀ x, HasDerivAt f (df x) x) (hbound : ∀ x, |df x| ≤ a) (u : ℝ) :
    Antitone (fun v ↦ rusanovFlux f a u v) :=
  antitone_of_hasDerivAt_nonpos
    (fun v ↦ hasDerivAt_rusanovFlux_right (hf v))
    (fun v ↦ show (1 / 2 : ℝ) * (df v - a) ≤ 0 by linarith [(abs_le.mp (hbound v)).2])

/-- Lipschitz bound in the left argument of the Rusanov flux:
$|F^{\mathrm{Rus}}(u_1, v) - F^{\mathrm{Rus}}(u_2, v)| \le a |u_1 - u_2|$ whenever
$|f'(x)| \le a$ everywhere. -/
theorem abs_rusanovFlux_sub_left_le {f df : ℝ → ℝ} {a : ℝ}
    (hf : ∀ x, HasDerivAt f (df x) x) (hbound : ∀ x, |df x| ≤ a)
    (u₁ u₂ v : ℝ) :
    |rusanovFlux f a u₁ v - rusanovFlux f a u₂ v| ≤ a * |u₁ - u₂| :=
  lipschitz_of_hasDerivAt_abs_le (fun x ↦ hasDerivAt_rusanovFlux_left (hf x))
    (fun x ↦ by
      rcases abs_le.mp (hbound x) with ⟨h1, h2⟩
      rw [abs_of_nonneg (by linarith)]; linarith) u₁ u₂

/-- Lipschitz bound in the right argument of the Rusanov flux:
$|F^{\mathrm{Rus}}(u, v_1) - F^{\mathrm{Rus}}(u, v_2)| \le a |v_1 - v_2|$ whenever
$|f'(x)| \le a$ everywhere. -/
theorem abs_rusanovFlux_sub_right_le {f df : ℝ → ℝ} {a : ℝ}
    (hf : ∀ x, HasDerivAt f (df x) x) (hbound : ∀ x, |df x| ≤ a)
    (u v₁ v₂ : ℝ) :
    |rusanovFlux f a u v₁ - rusanovFlux f a u v₂| ≤ a * |v₁ - v₂| :=
  lipschitz_of_hasDerivAt_abs_le (fun x ↦ hasDerivAt_rusanovFlux_right (hf x))
    (fun x ↦ by
      rcases abs_le.mp (hbound x) with ⟨h1, h2⟩
      rw [abs_of_nonpos (by linarith)]; linarith) v₁ v₂

end SemiDiscreteFluxes

end Papers.arxiv_2304_00437
