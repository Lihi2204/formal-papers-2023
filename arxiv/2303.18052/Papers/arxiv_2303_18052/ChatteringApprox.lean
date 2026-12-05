module
/- Source paper attribution (adapted work):
   Title: Sliding Mode Observer for Set-valued Lur'e Systems and Chattering Removing
   Authors: Samir Adly, Ba Khiet Le — arXiv:2303.18052 (v2), https://arxiv.org/abs/2303.18052
   Copyright © 2023 Samir Adly, Ba Khiet Le. Licensed under Creative Commons Attribution 4.0
   International (CC BY 4.0): https://creativecommons.org/licenses/by/4.0/
   Legal code & disclaimer of warranties (Sec. 5):
   https://creativecommons.org/licenses/by/4.0/legalcode — provided without warranties.
   Modifications: AI-generated Lean 4 formalization adapted from the source preprint.
   Non-endorsement: Neither the authors nor licensors endorse this adaptation. -/

public import PaperLib.Analysis.ODE.UnitBallSignum

import PaperLib.Analysis.ODE.Caratheodory
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import TauCeti.Analysis.InnerProductSpace.NormPow
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Guiding-Function Chattering-Removal Approximation and 1D/3D Sliding Mode Dynamics

Continuous guiding-function approximation of the isotropic set-valued signum operator, classical
sigmoid benchmarks, and exact versus chattering-removed one- and three-dimensional sliding mode
convergence for Samir Adly and Ba Khiet Le, *Sliding Mode Observer for Set-valued Lur'e Systems
and Chattering Removing* (`arXiv:2303.18052v2`), Section 5 and Section 6 (Example 1):

1. **Classical sigmoid benchmarks (`rationalSigmoid`, `sqrtSigmoid`)**: algebraic and
   continuity properties of $x / (|x| + \varepsilon)$ and $x / \sqrt{x^2 + \varepsilon}$ for
   $\varepsilon > 0$, strict sub-unit bounds $|s_\varepsilon(x)| < 1$ everywhere on $\mathbb{R}$,
   and a nonzero constant-disturbance equilibrium witness showing that fixed-$\varepsilon$ rational
   sigmoid feedback leaves a positive steady-state offset under constant matched disturbance.
2. **Time-dependent guiding-function approximation (`guidingSgn`, `expGuidingFun`)**:
   normed-space definition of $\mathrm{Sign}_\delta(t, x)$, agreement with `ODE.unitBallSgn` and
   unit norm for $\|x\| \ge \delta(t) > 0$, global unit-ball bound $\|\mathrm{Sign}_\delta(t, x)\|
   \le 1$, oddness, linear-isometry equivariance, Hilbert inner-product nonnegativity and
   dissipation bound $\|x\| - \delta(t) \le \langle \mathrm{Sign}_\delta(t, x), x \rangle$, joint
   continuity on $\{(t, x) \mid 0 < \delta(t)\}$, Fréchet differentiability at the switching origin
   $x = 0$ with derivative $(M N + \delta(t)^{-1}) \, \mathrm{id}_E$, one-sided derivatives and
   corner non-differentiability at the boundary $x = \delta(t)$ on $\mathbb{R}$, and exponential
   guiding functions $\delta(t) = \exp(-k_1 t - k_2)$.
3. **One-dimensional exact vs. chattering-removed sliding mode dynamics (Section 6, Example 1)**:
   finite-time convergence to $0$ by time $t_0 + |x(t_0)| / (L - \mu_0)$ for the exact differential
   inclusion $\dot{x}(t) \in \mu(t, x(t)) - L \, \mathrm{Sign}(x(t))$ when $|\mu(t, z)| \le \mu_0 <
   L$, finite-time entry into and forward invariance of $[-r, r]$ together with asymptotic
   convergence $x(t) \to 0$ and global $C^1$ existence for the chattering-removed ODE
   $\dot{x}(t) = \mu(t, x(t)) - L \, \mathrm{guidingSgn}(\delta, M, N, t, x(t))$ as
   $\delta(t) \to 0$, and concrete specializations to Example 1 ($\mu(t, x) = 3 \sin x$, $L = 4$,
   $x(0) = 1 / 10$, $\delta(t) = e^{-0.5 t}$, $M = 1$, $N = 3$).

## Main declarations

- Classical sigmoid benchmarks (`Papers.«arxiv-2303.18052»` namespace): `rationalSigmoid`,
  `abs_rationalSigmoid_lt_one`, `exists_nonzero_equilibrium_rationalSigmoid_ode`,
  `sqrtSigmoid`, `abs_sqrtSigmoid_lt_one`, `exists_nonzero_equilibrium_sqrtSigmoid_ode`.
- Guiding-function approximation (`Papers.«arxiv-2303.18052»` namespace): `guidingSgn`,
  `guidingSgn_def`, `guidingSgn_of_le`, `guidingSgn_of_gt`, `guidingSgn_of_pos_lt_norm`,
  `guidingSgn_of_norm_eq_delta`, `singleton_guidingSgn_eq_unitBallSgn`,
  `norm_guidingSgn_eq_one`, `norm_guidingSgn_le_one`, `guidingSgn_neg`,
  `guidingSgn_linearIsometryEquiv`, `inner_guidingSgn_nonneg`,
  `norm_sub_delta_le_inner_guidingSgn`, `continuousOn_guidingSgn`,
  `continuous_guidingSgn`, `hasFDerivAt_guidingSgn_zero`,
  `hasDerivWithinAt_guidingSgn_real_Iic_delta`,
  `hasDerivWithinAt_guidingSgn_real_Ici_delta`,
  `not_differentiableAt_guidingSgn_real_delta`,
  `differentiableAt_guidingSgn_of_lt`, `differentiableAt_guidingSgn_of_gt`,
  `not_differentiableAt_guidingSgn_time`, `expGuidingFun`, `expGuidingFun_pos`,
  `continuous_expGuidingFun`, `strictAnti_expGuidingFun`,
  `tendsto_expGuidingFun_atTop_zero`.
- Exact and chattering-removed 1D and Hilbert-space sliding mode dynamics
  (`Papers.«arxiv-2303.18052»` namespace): `abs_le_sub_of_scalar_sliding_inclusion`,
  `eq_zero_of_scalar_sliding_inclusion`, `exists_scalar_sliding_inclusion_sol_and_eq_zero`,
  `exists_example1_exact_sliding_sol`, `abs_le_of_scalar_guidingSgn_ode_of_delta_le`,
  `tendsto_zero_of_scalar_guidingSgn_ode`,
  `exists_hasDerivAt_and_tendsto_zero_of_scalar_guidingSgn_ode`,
  `exists_example1_guidingSgn_ode_sol`, `tendsto_zero_of_hilbert_guidingSgn_ode`,
  `tendsto_zero_example1_dim3_guidingSgn_ode`.

## Source correspondence

- `arXiv:2303.18052v2` (`Adly_Le_R1.tex`):
  - Section 5, classical sigmoid approximations (lines 778–786, 807): `rationalSigmoid`,
    `abs_rationalSigmoid_lt_one`, `exists_nonzero_equilibrium_rationalSigmoid_ode`,
    `sqrtSigmoid`, `abs_sqrtSigmoid_lt_one`, `exists_nonzero_equilibrium_sqrtSigmoid_ode`.
  - Section 5, Eq. (25) and structural properties (lines 795–807):
    `guidingSgn`, `singleton_guidingSgn_eq_unitBallSgn`, `norm_guidingSgn_eq_one`,
    `norm_guidingSgn_le_one`, `inner_guidingSgn_nonneg`,
    `norm_sub_delta_le_inner_guidingSgn`, `continuousOn_guidingSgn`,
    `continuous_guidingSgn`, `hasFDerivAt_guidingSgn_zero`,
    `not_differentiableAt_guidingSgn_real_delta`, `differentiableAt_guidingSgn_of_lt`,
    `differentiableAt_guidingSgn_of_gt`, `not_differentiableAt_guidingSgn_time`,
    `expGuidingFun`, `strictAnti_expGuidingFun`, `tendsto_expGuidingFun_atTop_zero`.
  - Section 6, Example 1 (lines 812–851): `eq_zero_of_scalar_sliding_inclusion`,
    `exists_example1_exact_sliding_sol`, `tendsto_zero_of_scalar_guidingSgn_ode`,
    `exists_hasDerivAt_and_tendsto_zero_of_scalar_guidingSgn_ode`,
    `exists_example1_guidingSgn_ode_sol`, `tendsto_zero_of_hilbert_guidingSgn_ode`,
    `tendsto_zero_example1_dim3_guidingSgn_ode`.

## Formalization notes

Minor expositional and typographical notes in `arXiv:2303.18052v2` reflected in the formalization:
- In Section 5 (line 786), the prose following the classical sigmoid formulas $x / (|x| + \epsilon)$
  and $x / \sqrt{x^2 + \epsilon}$ writes "for some small fixed $\delta > 0$"; `rationalSigmoid`
  and `sqrtSigmoid` parameterize the smoothing constant as `ε > 0`.
- In Section 5, Eq. (25) (line 807) accurately notes that $\mathrm{Sign}_\delta(t, x)$ is jointly
  continuous in $(t, x)$ (`continuousOn_guidingSgn`), while lines 314 and 795 informally refer to it
  as a "smooth approximation"/"smooth approximate". It is Fréchet differentiable at $x = 0$
  (`hasFDerivAt_guidingSgn_zero`) and away from $\|x\| = \delta(t)$, with a radial derivative jump
  on the sphere $\|x\| = \delta(t) > 0$ (`not_differentiableAt_guidingSgn_real_delta`); joint
  continuity suffices for global $C^1$ ODE trajectories.
-/

@[expose] public section

open Filter Function intervalIntegral MeasureTheory Metric Set ODE
open scoped InnerProductSpace Topology

namespace Papers.arxiv_2303_18052

/-! ### 1. Classical Sigmoid Benchmarks and Residual-Offset Witness -/

section ClassicalSigmoids

/-- Classical rational sigmoid approximation `x / (|x| + ε)` of the scalar signum function. -/
noncomputable def rationalSigmoid (ε x : ℝ) : ℝ := x / (|x| + ε)

/-- Definitional unfolding of `rationalSigmoid`. -/
theorem rationalSigmoid_def (ε x : ℝ) : rationalSigmoid ε x = x / (|x| + ε) := rfl

@[simp, grind =]
theorem rationalSigmoid_zero (ε : ℝ) : rationalSigmoid ε 0 = 0 := by simp [rationalSigmoid_def]

@[simp, grind =]
theorem rationalSigmoid_neg (ε x : ℝ) : rationalSigmoid ε (-x) = -rationalSigmoid ε x := by
  rw [rationalSigmoid_def, rationalSigmoid_def, abs_neg, neg_div]

/-- For `0 < ε`, `rationalSigmoid ε` is continuous on `ℝ`. -/
theorem continuous_rationalSigmoid {ε : ℝ} (hε : 0 < ε) : Continuous (rationalSigmoid ε) :=
  continuous_id.div (continuous_abs.add continuous_const) fun x ↦ by linarith [abs_nonneg x]

/-- For `0 < ε`, `|rationalSigmoid ε x| < 1` strictly for every `x : ℝ`. -/
theorem abs_rationalSigmoid_lt_one {ε : ℝ} (hε : 0 < ε) (x : ℝ) :
    |rationalSigmoid ε x| < 1 := by
  have hden : 0 < |x| + ε := by linarith [abs_nonneg x]
  rw [rationalSigmoid_def, abs_div, abs_of_pos hden, div_lt_one hden]
  linarith

/-- Under any constant disturbance `0 < μ₀ < L` and smoothing parameter `0 < ε`, the scalar ODE
`ẋ(t) = μ₀ - L * rationalSigmoid ε (x(t))` admits the positive constant equilibrium solution
`x(t) = ε * μ₀ / (L - μ₀)` that does not converge to `0` as `t → +∞`. -/
theorem exists_nonzero_equilibrium_rationalSigmoid_ode {ε μ₀ L : ℝ}
    (hε : 0 < ε) (hμ₀ : 0 < μ₀) (hL : μ₀ < L) :
    let xstar : ℝ := ε * μ₀ / (L - μ₀)
    0 < xstar ∧
      (∀ t : ℝ, HasDerivAt (fun _ : ℝ ↦ xstar) (μ₀ - L * rationalSigmoid ε xstar) t) ∧
      ¬ Tendsto (fun _ : ℝ ↦ xstar) atTop (𝓝 0) := by
  dsimp only
  set xstar : ℝ := ε * μ₀ / (L - μ₀)
  have hsub : 0 < L - μ₀ := sub_pos.mpr hL
  have hLpos : 0 < L := hμ₀.trans hL
  have hxpos : 0 < xstar := div_pos (mul_pos hε hμ₀) hsub
  have hrhs : μ₀ - L * rationalSigmoid ε xstar = 0 := by
    rw [rationalSigmoid_def, abs_of_pos hxpos]
    dsimp only [xstar]; field_simp [hsub.ne', hε.ne', hLpos.ne']; ring
  refine ⟨hxpos, fun t ↦ ?_, fun hlim ↦ hxpos.ne (tendsto_nhds_unique hlim tendsto_const_nhds)⟩
  rw [hrhs]; exact hasDerivAt_const t xstar

/-- Classical square-root algebraic sigmoid approximation `x / √(x ^ 2 + ε)` of the scalar signum
function. -/
noncomputable def sqrtSigmoid (ε x : ℝ) : ℝ := x / Real.sqrt (x ^ 2 + ε)

/-- Definitional unfolding of `sqrtSigmoid`. -/
theorem sqrtSigmoid_def (ε x : ℝ) : sqrtSigmoid ε x = x / Real.sqrt (x ^ 2 + ε) := rfl

@[simp, grind =]
theorem sqrtSigmoid_zero (ε : ℝ) : sqrtSigmoid ε 0 = 0 := by simp [sqrtSigmoid_def]

@[simp, grind =]
theorem sqrtSigmoid_neg (ε x : ℝ) : sqrtSigmoid ε (-x) = -sqrtSigmoid ε x := by
  rw [sqrtSigmoid_def, sqrtSigmoid_def, neg_sq, neg_div]

/-- For `0 < ε`, `sqrtSigmoid ε` is continuous on `ℝ`. -/
theorem continuous_sqrtSigmoid {ε : ℝ} (hε : 0 < ε) : Continuous (sqrtSigmoid ε) :=
  continuous_id.div ((continuous_id.pow 2).add continuous_const).sqrt fun x ↦
    (Real.sqrt_pos.mpr (by nlinarith [sq_nonneg x])).ne'

/-- For `0 < ε`, `|sqrtSigmoid ε x| < 1` strictly for every `x : ℝ`. -/
theorem abs_sqrtSigmoid_lt_one {ε : ℝ} (hε : 0 < ε) (x : ℝ) :
    |sqrtSigmoid ε x| < 1 := by
  have hden : 0 < Real.sqrt (x ^ 2 + ε) := Real.sqrt_pos.mpr (by nlinarith [sq_nonneg x])
  rw [sqrtSigmoid_def, abs_div, abs_of_pos hden, div_lt_one hden, ← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_lt_sqrt (sq_nonneg x) (by linarith)

/-- Under any constant disturbance `0 < μ₀ < L` and smoothing parameter `0 < ε`, the scalar ODE
`ẋ(t) = μ₀ - L * sqrtSigmoid ε (x(t))` admits the positive constant equilibrium solution
`x(t) = Real.sqrt ε * μ₀ / Real.sqrt (L ^ 2 - μ₀ ^ 2)` that does not converge to `0` as
`t → +∞`. -/
theorem exists_nonzero_equilibrium_sqrtSigmoid_ode {ε μ₀ L : ℝ}
    (hε : 0 < ε) (hμ₀ : 0 < μ₀) (hL : μ₀ < L) :
    let xstar : ℝ := Real.sqrt ε * μ₀ / Real.sqrt (L ^ 2 - μ₀ ^ 2)
    0 < xstar ∧
      (∀ t : ℝ, HasDerivAt (fun _ : ℝ ↦ xstar) (μ₀ - L * sqrtSigmoid ε xstar) t) ∧
      ¬ Tendsto (fun _ : ℝ ↦ xstar) atTop (𝓝 0) := by
  dsimp only
  set xstar : ℝ := Real.sqrt ε * μ₀ / Real.sqrt (L ^ 2 - μ₀ ^ 2)
  have hLpos : 0 < L := hμ₀.trans hL
  have hdiff : 0 < L ^ 2 - μ₀ ^ 2 := by nlinarith
  have hden_pos : 0 < Real.sqrt (L ^ 2 - μ₀ ^ 2) := Real.sqrt_pos.mpr hdiff
  have hxpos : 0 < xstar := div_pos (mul_pos (Real.sqrt_pos.mpr hε) hμ₀) hden_pos
  have hsq_add : xstar ^ 2 + ε = ε * L ^ 2 / (L ^ 2 - μ₀ ^ 2) := by
    dsimp only [xstar]
    rw [div_pow, mul_pow, Real.sq_sqrt hε.le, Real.sq_sqrt hdiff.le]
    field_simp [hdiff.ne']
    ring
  have hsqrt_den : Real.sqrt (xstar ^ 2 + ε) = Real.sqrt ε * L / Real.sqrt (L ^ 2 - μ₀ ^ 2) := by
    rw [hsq_add, Real.sqrt_div (by positivity), Real.sqrt_mul hε.le, Real.sqrt_sq hLpos.le]
  have hrhs : μ₀ - L * sqrtSigmoid ε xstar = 0 := by
    rw [sqrtSigmoid_def, hsqrt_den]
    dsimp only [xstar]
    field_simp [hden_pos.ne', (Real.sqrt_pos.mpr hε).ne', hLpos.ne']
    ring
  refine ⟨hxpos, fun t ↦ ?_, fun hlim ↦ hxpos.ne (tendsto_nhds_unique hlim tendsto_const_nhds)⟩
  rw [hrhs]
  exact hasDerivAt_const t xstar

end ClassicalSigmoids

/-! ### 2. Time-Dependent Guiding-Function Approximation `guidingSgn` -/

private noncomputable def guidingRadialCoef (d M N r : ℝ) : ℝ :=
  1 - (1 - r / d) / (1 + M * r) ^ N

private lemma guidingRadialCoef_bounds {d M N r : ℝ}
    (hd : 0 < d) (hM : 0 ≤ M) (hN : 0 ≤ N) (hr0 : 0 ≤ r) (hrd : r ≤ d) :
    0 ≤ guidingRadialCoef d M N r ∧ guidingRadialCoef d M N r ≤ 1 := by
  have hrpow_ge : 1 ≤ (1 + M * r) ^ N := Real.one_le_rpow (by linarith [mul_nonneg hM hr0]) hN
  have hnum_nn : 0 ≤ 1 - r / d := sub_nonneg.mpr ((div_le_one hd).mpr hrd)
  have hquot_nn : 0 ≤ (1 - r / d) / (1 + M * r) ^ N :=
    div_nonneg hnum_nn (zero_lt_one.trans_le hrpow_ge).le
  have hquot_le : (1 - r / d) / (1 + M * r) ^ N ≤ 1 :=
    (div_le_self hnum_nn hrpow_ge).trans (by linarith [div_nonneg hr0 hd.le])
  exact ⟨by dsimp only [guidingRadialCoef]; linarith, by dsimp only [guidingRadialCoef]; linarith⟩

section GuidingSgnNormed

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Continuous time-dependent guiding-function approximation of the isotropic set-valued signum on a
real normed space `E`: `0` at `x = 0`, `(1 - (1 - ‖x‖ / δ t) / (1 + M * ‖x‖) ^ N) • (‖x‖⁻¹ • x)` for
`0 < ‖x‖ ≤ δ t`, and `‖x‖⁻¹ • x` for `‖x‖ > δ t`. -/
noncomputable def guidingSgn (δ : ℝ → ℝ) (M N : ℝ) (t : ℝ) (x : E) : E := by
  classical exact
    if x = 0 then 0
    else if ‖x‖ ≤ δ t then
      ‖x‖⁻¹ • x - ((1 - ‖x‖ / δ t) / (1 + M * ‖x‖) ^ N) • (‖x‖⁻¹ • x)
    else ‖x‖⁻¹ • x

/-- Definitional unfolding of `guidingSgn`. -/
theorem guidingSgn_def (δ : ℝ → ℝ) (M N : ℝ) (t : ℝ) (x : E) [Decidable (x = 0)] :
    guidingSgn δ M N t x =
      if x = 0 then 0
      else if ‖x‖ ≤ δ t then
        ‖x‖⁻¹ • x - ((1 - ‖x‖ / δ t) / (1 + M * ‖x‖) ^ N) • (‖x‖⁻¹ • x)
      else ‖x‖⁻¹ • x := by
  unfold guidingSgn; exact ite_congr rfl (fun _ ↦ rfl) (fun _ ↦ rfl)

@[simp, grind =]
theorem guidingSgn_zero (δ : ℝ → ℝ) (M N t : ℝ) : guidingSgn δ M N t (0 : E) = 0 := by
  classical simp [guidingSgn_def]

/-- Evaluation of `guidingSgn` inside the guiding layer `0 < ‖x‖ ≤ δ t`. -/
theorem guidingSgn_of_le {δ : ℝ → ℝ} {M N t : ℝ} {x : E} (hx : x ≠ 0) (hle : ‖x‖ ≤ δ t) :
    guidingSgn δ M N t x =
      ‖x‖⁻¹ • x - ((1 - ‖x‖ / δ t) / (1 + M * ‖x‖) ^ N) • (‖x‖⁻¹ • x) := by
  classical rw [guidingSgn_def, ite_eq_right hx, ite_eq_left hle]

/-- Evaluation of `guidingSgn` outside the guiding layer `‖x‖ > δ t` when `x ≠ 0`. -/
theorem guidingSgn_of_gt {δ : ℝ → ℝ} {M N t : ℝ} {x : E} (hx : x ≠ 0) (hgt : δ t < ‖x‖) :
    guidingSgn δ M N t x = ‖x‖⁻¹ • x := by
  classical rw [guidingSgn_def, ite_eq_right hx, ite_eq_right (not_le_of_gt hgt)]

/-- When `0 ≤ δ t < ‖x‖`, `guidingSgn δ M N t x` reduces to `‖x‖⁻¹ • x`. -/
theorem guidingSgn_of_pos_lt_norm {δ : ℝ → ℝ} {M N t : ℝ} {x : E}
    (hδ : 0 ≤ δ t) (hgt : δ t < ‖x‖) : guidingSgn δ M N t x = ‖x‖⁻¹ • x :=
  guidingSgn_of_gt (norm_pos_iff.mp (hδ.trans_lt hgt)) hgt

/-- On the boundary sphere `‖x‖ = δ t` (`0 < δ t`), `guidingSgn δ M N t x = ‖x‖⁻¹ • x`. -/
theorem guidingSgn_of_norm_eq_delta {δ : ℝ → ℝ} {M N t : ℝ} {x : E}
    (hδ : 0 < δ t) (heq : ‖x‖ = δ t) : guidingSgn δ M N t x = ‖x‖⁻¹ • x := by
  rw [guidingSgn_of_le (norm_pos_iff.mp (heq ▸ hδ)) heq.le, heq, div_self hδ.ne', sub_self,
    zero_div, zero_smul, sub_zero]

/-- Whenever `0 < δ t ≤ ‖x‖`, `guidingSgn δ M N t x = ‖x‖⁻¹ • x`. -/
theorem guidingSgn_of_delta_le_norm {δ : ℝ → ℝ} {M N t : ℝ} {x : E}
    (hδ : 0 < δ t) (hx : δ t ≤ ‖x‖) : guidingSgn δ M N t x = ‖x‖⁻¹ • x :=
  hx.eq_or_lt.elim (fun h ↦ guidingSgn_of_norm_eq_delta hδ h.symm) (guidingSgn_of_pos_lt_norm hδ.le)

/-- Outside and on the guiding-layer boundary `0 < δ t ≤ ‖x‖`, `{guidingSgn δ M N t x}`
coincides identically with `ODE.unitBallSgn x`. -/
theorem singleton_guidingSgn_eq_unitBallSgn {δ : ℝ → ℝ} {M N t : ℝ} {x : E}
    (hδ : 0 < δ t) (hx : δ t ≤ ‖x‖) : {guidingSgn δ M N t x} = unitBallSgn x := by
  rw [guidingSgn_of_delta_le_norm hδ hx, unitBallSgn_of_ne_zero (norm_pos_iff.mp (hδ.trans_le hx))]

/-- Whenever `0 < δ t ≤ ‖x‖`, `guidingSgn δ M N t x` is a selection of `ODE.unitBallSgn x`. -/
theorem guidingSgn_mem_unitBallSgn_of_delta_le_norm {δ : ℝ → ℝ} {M N t : ℝ} {x : E}
    (hδ : 0 < δ t) (hx : δ t ≤ ‖x‖) : guidingSgn δ M N t x ∈ unitBallSgn x := by
  rw [← singleton_guidingSgn_eq_unitBallSgn hδ hx]; exact mem_singleton _

/-- Whenever `0 < δ t ≤ ‖x‖`, `guidingSgn δ M N t x` has exact unit norm `1`. -/
theorem norm_guidingSgn_eq_one {δ : ℝ → ℝ} {M N t : ℝ} {x : E}
    (hδ : 0 < δ t) (hx : δ t ≤ ‖x‖) : ‖guidingSgn δ M N t x‖ = 1 :=
  norm_eq_one_of_mem_unitBallSgn_of_ne_zero (norm_pos_iff.mp (hδ.trans_le hx))
    (guidingSgn_mem_unitBallSgn_of_delta_le_norm hδ hx)

private lemma guidingSgn_eq_radialCoef_smul {δ : ℝ → ℝ} {M N t : ℝ} {x : E}
    (hx : x ≠ 0) (hle : ‖x‖ ≤ δ t) :
    guidingSgn δ M N t x = guidingRadialCoef (δ t) M N ‖x‖ • (‖x‖⁻¹ • x) := by
  rw [guidingSgn_of_le hx hle, guidingRadialCoef, sub_smul, one_smul]

private lemma guidingSgn_eq_min_radialCoef_smul {δ : ℝ → ℝ} {M N t : ℝ} {x : E}
    (hδ : 0 < δ t) (hM : 0 ≤ M) (hx : x ≠ 0) :
    guidingSgn δ M N t x = (min 1 (guidingRadialCoef (δ t) M N ‖x‖)) • (‖x‖⁻¹ • x) := by
  have hpos : 0 < (1 + M * ‖x‖) ^ N :=
    Real.rpow_pos_of_pos (by linarith [mul_nonneg hM (norm_nonneg x)]) N
  rcases le_or_gt ‖x‖ (δ t) with hle | hgt
  · have hnn : 0 ≤ (1 - ‖x‖ / δ t) / (1 + M * ‖x‖) ^ N :=
      div_nonneg (sub_nonneg.mpr ((div_le_one hδ).mpr hle)) hpos.le
    rw [min_eq_right (by dsimp only [guidingRadialCoef]; linarith)]
    exact guidingSgn_eq_radialCoef_smul hx hle
  · have hneg : (1 - ‖x‖ / δ t) / (1 + M * ‖x‖) ^ N < 0 :=
      div_neg_of_neg_of_pos (sub_neg.mpr ((one_lt_div hδ).mpr hgt)) hpos
    rw [min_eq_left (by dsimp only [guidingRadialCoef]; linarith), one_smul]
    exact guidingSgn_of_gt hx hgt

/-- Global unit-ball norm bound: for `0 < δ t`, `0 ≤ M`, and `0 ≤ N`,
`‖guidingSgn δ M N t x‖ ≤ 1` for every `x : E`. -/
theorem norm_guidingSgn_le_one {δ : ℝ → ℝ} {M N t : ℝ} (hδ : 0 < δ t) (hM : 0 ≤ M) (hN : 0 ≤ N)
    (x : E) :
    ‖guidingSgn δ M N t x‖ ≤ 1 := by
  by_cases hx : x = 0
  · subst hx; simp
  · rcases le_or_gt ‖x‖ (δ t) with hle | hgt
    · obtain ⟨h0, h1⟩ := guidingRadialCoef_bounds hδ hM hN (norm_nonneg x) hle
      have hunit : ‖‖x‖⁻¹ • x‖ = 1 := by
        rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
          inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]
      rw [guidingSgn_eq_radialCoef_smul hx hle, norm_smul, Real.norm_of_nonneg h0, hunit, mul_one]
      exact h1
    · exact (norm_guidingSgn_eq_one hδ hgt.le).le

/-- Oddness of `guidingSgn` in the state variable. -/
@[simp, grind =]
theorem guidingSgn_neg (δ : ℝ → ℝ) (M N t : ℝ) (x : E) :
    guidingSgn δ M N t (-x) = -guidingSgn δ M N t x := by
  by_cases hx : x = 0
  · subst hx; simp
  · have hnx : -x ≠ 0 := neg_ne_zero.mpr hx
    rcases le_or_gt ‖x‖ (δ t) with hle | hgt
    · rw [guidingSgn_of_le hnx (by simpa only [norm_neg] using hle), guidingSgn_of_le hx hle,
        norm_neg, smul_neg, smul_neg]
      abel
    · rw [guidingSgn_of_gt hnx (by simpa only [norm_neg] using hgt), guidingSgn_of_gt hx hgt,
        norm_neg, smul_neg]

/-- Equivariance of `guidingSgn` under any real linear isometric equivalence `e : E ≃ₗᵢ[ℝ] F`.
-/
theorem guidingSgn_linearIsometryEquiv {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (e : E ≃ₗᵢ[ℝ] F) (δ : ℝ → ℝ) (M N t : ℝ) (x : E) :
    guidingSgn δ M N t (e x) = e (guidingSgn δ M N t x) := by
  by_cases hx : x = 0
  · subst hx; simp
  · have hex : e x ≠ 0 := (map_ne_zero_iff e e.injective).mpr hx
    rcases le_or_gt ‖x‖ (δ t) with hle | hgt
    · rw [guidingSgn_of_le hex (by simpa only [e.norm_map] using hle), guidingSgn_of_le hx hle,
        e.norm_map, map_sub, map_smul, map_smul, map_smul]
    · rw [guidingSgn_of_gt hex (by simpa only [e.norm_map] using hgt), guidingSgn_of_gt hx hgt,
        e.norm_map, map_smul]

end GuidingSgnNormed

section GuidingSgnReal

/-- On `ℝ`, whenever `0 ≤ δ t < |x|`, `guidingSgn δ M N t x = ODE.scalarSgn x`. -/
theorem guidingSgn_real_of_pos_lt_abs {δ : ℝ → ℝ} {M N t x : ℝ}
    (hδ : 0 ≤ δ t) (hx : δ t < |x|) :
    guidingSgn (E := ℝ) δ M N t x = scalarSgn x := by
  have hgt : δ t < ‖x‖ := by rwa [Real.norm_eq_abs]
  rw [guidingSgn_of_pos_lt_norm hδ hgt, Real.norm_eq_abs, smul_eq_mul]
  rcases lt_trichotomy x 0 with hneg | rfl | hpos
  · rw [abs_of_neg hneg, scalarSgn_of_neg hneg]; field_simp [hneg.ne]
  · simp at hx; linarith
  · rw [abs_of_pos hpos, scalarSgn_of_pos hpos, inv_mul_cancel₀ hpos.ne']

/-- On `ℝ`, whenever `0 < δ t ≤ |x|`, `guidingSgn δ M N t x = ODE.scalarSgn x`. -/
theorem guidingSgn_real_of_delta_le_abs {δ : ℝ → ℝ} {M N t x : ℝ}
    (hδ : 0 < δ t) (hx : δ t ≤ |x|) :
    guidingSgn (E := ℝ) δ M N t x = scalarSgn x := by
  have hle : δ t ≤ ‖x‖ := by rwa [Real.norm_eq_abs]
  rw [guidingSgn_of_delta_le_norm hδ hle, Real.norm_eq_abs, smul_eq_mul]
  rcases lt_trichotomy x 0 with hneg | rfl | hpos
  · rw [abs_of_neg hneg, scalarSgn_of_neg hneg]; field_simp [hneg.ne]
  · simp at hx; linarith
  · rw [abs_of_pos hpos, scalarSgn_of_pos hpos, inv_mul_cancel₀ hpos.ne']

end GuidingSgnReal

section GuidingSgnInner

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Inner-product radial alignment: for `0 < δ t`, `0 ≤ M`, and `0 ≤ N`,
`0 ≤ ⟪guidingSgn δ M N t x, x⟫_ℝ` for every `x : E`. -/
theorem inner_guidingSgn_nonneg {δ : ℝ → ℝ} {M N t : ℝ} (hδ : 0 < δ t) (hM : 0 ≤ M) (hN : 0 ≤ N)
    (x : E) :
    0 ≤ inner ℝ (guidingSgn δ M N t x) x := by
  by_cases hx : x = 0
  · subst hx; simp
  · have hunit_inner : inner ℝ (‖x‖⁻¹ • x) x = ‖x‖ := by
      rw [real_inner_smul_left, real_inner_self_eq_norm_sq, sq, ← mul_assoc,
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx), one_mul]
    rcases le_or_gt ‖x‖ (δ t) with hle | hgt
    · obtain ⟨h0, _⟩ := guidingRadialCoef_bounds hδ hM hN (norm_nonneg x) hle
      rw [guidingSgn_eq_radialCoef_smul hx hle, real_inner_smul_left, hunit_inner]
      exact mul_nonneg h0 (norm_nonneg x)
    · rw [guidingSgn_of_gt hx hgt, hunit_inner]; exact norm_nonneg x

/-- Guiding-layer radial dissipation lower bound: for `0 < δ t`, `0 ≤ M`, and `0 ≤ N`,
`‖x‖ - δ t ≤ ⟪guidingSgn δ M N t x, x⟫_ℝ` for every `x : E`. -/
theorem norm_sub_delta_le_inner_guidingSgn {δ : ℝ → ℝ} {M N t : ℝ}
    (hδ : 0 < δ t) (hM : 0 ≤ M) (hN : 0 ≤ N) (x : E) :
    ‖x‖ - δ t ≤ inner ℝ (guidingSgn δ M N t x) x := by
  rcases le_or_gt ‖x‖ (δ t) with hle | hgt
  · exact (sub_nonpos.mpr hle).trans (inner_guidingSgn_nonneg hδ hM hN x)
  · rw [real_inner_comm,
      inner_of_mem_unitBallSgn (guidingSgn_mem_unitBallSgn_of_delta_le_norm hδ hgt.le)]
    linarith

end GuidingSgnInner

section GuidingSgnRegularity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Joint continuity of `(t, x) ↦ guidingSgn δ M N t x` on the positive guiding-radius domain
`{p : ℝ × E | 0 < δ p.1}` whenever `δ` is continuous on `{t | 0 < δ t}` and `0 ≤ M`. -/
theorem continuousOn_guidingSgn {δ : ℝ → ℝ} {M : ℝ}
    (hδ : ContinuousOn δ {t | 0 < δ t}) (hM : 0 ≤ M) (N : ℝ) :
    ContinuousOn (fun p : ℝ × E ↦ guidingSgn δ M N p.1 p.2) {p : ℝ × E | 0 < δ p.1} := by
  set U : Set (ℝ × E) := {p : ℝ × E | 0 < δ p.1}
  set φ : ℝ × E → ℝ := fun p ↦ min 1 (guidingRadialCoef (δ p.1) M N ‖p.2‖)
  have hδ_comp : ContinuousOn (fun p : ℝ × E ↦ δ p.1) U :=
    hδ.comp continuous_fst.continuousOn fun _ hp ↦ hp
  have hbase_cont : Continuous (fun p : ℝ × E ↦ (1 + M * ‖p.2‖) ^ N) :=
    (continuous_const.add (continuous_const.mul (continuous_norm.comp continuous_snd))).rpow_const
      fun p ↦ Or.inl (by
        dsimp only [Pi.add_apply, Pi.mul_apply, Function.comp_apply]
        linarith [mul_nonneg hM (norm_nonneg p.2)])
  have hφ_cont : ContinuousOn φ U := by
    refine continuous_min.comp_continuousOn (continuousOn_const.prodMk (continuousOn_const.sub ?_))
    refine (continuousOn_const.sub ?_).div hbase_cont.continuousOn fun p _ ↦
      (Real.rpow_pos_of_pos (by linarith [mul_nonneg hM (norm_nonneg p.2)]) N).ne'
    exact (continuous_norm.comp continuous_snd).continuousOn.div hδ_comp fun _ hp ↦ hp.ne'
  intro p₀ hp₀
  by_cases hx₀ : p₀.2 = 0
  · have hφ0 : φ p₀ = 0 := by simp [φ, guidingRadialCoef, hx₀]
    have hnorm_le : ∀ p ∈ U, ‖guidingSgn δ M N p.1 p.2‖ ≤ |φ p| := fun p hp ↦ by
      by_cases hx : p.2 = 0
      · simp [hx]
      · have hunit : ‖‖p.2‖⁻¹ • p.2‖ = 1 := by
          rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
            inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]
        rw [guidingSgn_eq_min_radialCoef_smul hp hM hx, norm_smul, Real.norm_eq_abs, hunit,
          mul_one]
    rw [ContinuousWithinAt, hx₀, guidingSgn_zero]
    refine tendsto_zero_iff_norm_tendsto_zero.mpr <|
      squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _)
        ((eventually_mem_nhdsWithin).mono hnorm_le) ?_
    have hlim : Tendsto (fun p ↦ |φ p|) (𝓝[U] p₀) (𝓝 |φ p₀|) := (hφ_cont p₀ hp₀).abs
    simpa only [hφ0, abs_zero] using hlim
  · have hunit_cont : ContinuousAt (fun p : ℝ × E ↦ ‖p.2‖⁻¹ • p.2) p₀ :=
      ((continuous_norm.comp continuous_snd).continuousAt.inv₀
        (norm_ne_zero_iff.mpr hx₀)).smul continuous_snd.continuousAt
    have hsmul : ContinuousWithinAt (fun p : ℝ × E ↦ φ p • (‖p.2‖⁻¹ • p.2)) U p₀ :=
      (hφ_cont p₀ hp₀).smul hunit_cont.continuousWithinAt
    have hev : (fun p : ℝ × E ↦ guidingSgn δ M N p.1 p.2) =ᶠ[𝓝[U] p₀]
        (fun p : ℝ × E ↦ φ p • (‖p.2‖⁻¹ • p.2)) := by
      have hne_mem : {p : ℝ × E | p.2 ≠ 0} ∈ 𝓝 p₀ :=
        (isOpen_ne.preimage continuous_snd).mem_nhds hx₀
      filter_upwards [eventually_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds hne_mem] with p hp hne
      exact guidingSgn_eq_min_radialCoef_smul hp hM hne
    exact hsmul.congr_of_eventuallyEq hev (guidingSgn_eq_min_radialCoef_smul hp₀ hM hx₀)

/-- Global joint continuity of `(t, x) ↦ guidingSgn δ M N t x` when `δ` is continuous and
strictly positive everywhere on `ℝ` and `0 ≤ M`. -/
theorem continuous_guidingSgn {δ : ℝ → ℝ} {M : ℝ}
    (hδ_cont : Continuous δ) (hδ_pos : ∀ t, 0 < δ t) (hM : 0 ≤ M) (N : ℝ) :
    Continuous (fun p : ℝ × E ↦ guidingSgn δ M N p.1 p.2) := by
  have huniv : {p : ℝ × E | 0 < δ p.1} = Set.univ := eq_univ_of_forall fun p ↦ hδ_pos p.1
  rw [← continuousOn_univ, ← huniv]
  exact continuousOn_guidingSgn hδ_cont.continuousOn hM N

/-- Fréchet differentiability of `guidingSgn δ M N t` at the switching origin `0 : E` for
`0 < δ t`, with Fréchet derivative `(M * N + (δ t)⁻¹) • ContinuousLinearMap.id ℝ E`. -/
theorem hasFDerivAt_guidingSgn_zero {δ : ℝ → ℝ} {M N t : ℝ} (hδ : 0 < δ t) :
    HasFDerivAt (guidingSgn δ M N t) ((M * N + (δ t)⁻¹) • ContinuousLinearMap.id ℝ E) (0 : E) := by
  let c : ℝ → ℝ := guidingRadialCoef (δ t) M N
  have hc0 : c 0 = 0 := by simp [c, guidingRadialCoef]
  have hc_deriv : HasDerivAt c (M * N + (δ t)⁻¹) 0 := by
    have hnum : HasDerivAt (fun r : ℝ ↦ 1 - r / δ t) (-(δ t)⁻¹) 0 :=
      ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub
        ((hasDerivAt_id (0 : ℝ)).div_const (δ t))).congr_deriv (by ring)
    have hlin : HasDerivAt (fun r : ℝ ↦ 1 + M * r) M 0 :=
      (((hasDerivAt_id (0 : ℝ)).const_mul M).const_add 1).congr_deriv (by ring)
    have hden : HasDerivAt (fun r : ℝ ↦ (1 + M * r) ^ N) (M * N) 0 :=
      (hlin.rpow_const (p := N) (Or.inl (by norm_num))).congr_deriv (by simp)
    have hquot : HasDerivAt (fun r : ℝ ↦ (1 - r / δ t) / (1 + M * r) ^ N)
        (-(M * N + (δ t)⁻¹)) 0 :=
      (hnum.div hden (by norm_num)).congr_deriv (by simp; ring)
    exact ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub hquot).congr_deriv (by ring)
  let ψ : ℝ → ℝ := fun r ↦ if r = 0 then 0 else |c r / r - (M * N + (δ t)⁻¹)|
  have hslope : Tendsto ψ (𝓝 0) (𝓝 0) := by
    rw [Metric.tendsto_nhds_nhds]
    intro ε hε
    have hlim := Metric.tendsto_nhdsWithin_nhds.mp
      (hasDerivAt_iff_tendsto_slope_zero.mp hc_deriv)
    obtain ⟨r₀, hr₀, hball⟩ := hlim ε hε
    refine ⟨r₀, hr₀, fun r hr ↦ ?_⟩
    by_cases hr_zero : r = 0
    · simp [ψ, hr_zero, hε]
    · simp only [ψ, hr_zero, ↓reduceIte, Real.dist_eq, sub_zero, abs_abs]
      simpa [hc0, div_eq_inv_mul, smul_eq_mul, Real.dist_eq] using hball hr_zero (by simpa using hr)
  have hnorm0 : Tendsto (fun x : E ↦ ‖x‖) (𝓝 0) (𝓝 0) := by
    simpa only [norm_zero] using continuous_norm.tendsto (0 : E)
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  refine Asymptotics.isLittleO_iff.mpr fun ε hε ↦ ?_
  filter_upwards [(hslope.comp hnorm0).eventually (gt_mem_nhds hε),
    Metric.ball_mem_nhds (0 : E) hδ] with x hxψ hxball
  simp only [zero_add, guidingSgn_zero, sub_zero, smul_apply, ContinuousLinearMap.id_apply]
  by_cases hx : x = 0
  · subst hx; simp
  · have hnx : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
    have hle : ‖x‖ ≤ δ t := (mem_ball_zero_iff.mp hxball).le
    have hsmul : guidingSgn δ M N t x - (M * N + (δ t)⁻¹) • x =
        (c ‖x‖ / ‖x‖ - (M * N + (δ t)⁻¹)) • x := by
      rw [guidingSgn_eq_radialCoef_smul hx hle, smul_smul, div_eq_mul_inv, sub_smul]
    rw [hsmul, norm_smul, Real.norm_eq_abs, ← (ite_eq_right hnx : ψ ‖x‖ = _)]
    exact mul_le_mul_of_nonneg_right hxψ.le (norm_nonneg x)

end GuidingSgnRegularity

section GuidingSgnCorner

/-- Left derivative of `guidingSgn (E := ℝ) δ M N t` at the positive boundary `x = δ t` when
`0 ≤ M`, equal to `(δ t * (1 + M * δ t) ^ N)⁻¹`. -/
theorem hasDerivWithinAt_guidingSgn_real_Iic_delta {δ : ℝ → ℝ} {M N t : ℝ}
    (hδ : 0 < δ t) (hM : 0 ≤ M) :
    HasDerivWithinAt (guidingSgn (E := ℝ) δ M N t)
      ((δ t * (1 + M * δ t) ^ N)⁻¹) (Set.Iic (δ t)) (δ t) := by
  let g : ℝ → ℝ := guidingRadialCoef (δ t) M N
  have h1Md : 0 < 1 + M * δ t := by linarith [mul_nonneg hM hδ.le]
  have hrpow_pos : 0 < (1 + M * δ t) ^ N := Real.rpow_pos_of_pos h1Md N
  have hnum : HasDerivAt (fun x : ℝ ↦ 1 - x / δ t) (-(δ t)⁻¹) (δ t) :=
    ((hasDerivAt_const (δ t) (1 : ℝ)).sub
      ((hasDerivAt_id (δ t)).div_const (δ t))).congr_deriv (by ring)
  have hlin : HasDerivAt (fun x : ℝ ↦ 1 + M * x) M (δ t) :=
    (((hasDerivAt_id (δ t)).const_mul M).const_add 1).congr_deriv (by ring)
  have hden : HasDerivAt (fun x : ℝ ↦ (1 + M * x) ^ N)
      (M * N * (1 + M * δ t) ^ (N - 1)) (δ t) :=
    hlin.rpow_const (p := N) (Or.inl h1Md.ne')
  have hg_deriv : HasDerivAt g ((δ t * (1 + M * δ t) ^ N)⁻¹) (δ t) := by
    refine ((hasDerivAt_const (δ t) (1 : ℝ)).sub (hnum.div hden hrpow_pos.ne')).congr_deriv ?_
    rw [div_self hδ.ne', sub_self, zero_mul, sub_zero, zero_sub]
    field_simp [hδ.ne', hrpow_pos.ne']
  have hg_at_d : guidingSgn (E := ℝ) δ M N t (δ t) = g (δ t) := by
    rw [guidingSgn_of_norm_eq_delta hδ (by simp [abs_of_pos hδ]), Real.norm_of_nonneg hδ.le,
      smul_eq_mul, inv_mul_cancel₀ hδ.ne']
    simp [g, guidingRadialCoef, div_self hδ.ne']
  have hev : g =ᶠ[𝓝[≤] (δ t)] guidingSgn (E := ℝ) δ M N t := by
    filter_upwards [eventually_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hδ)] with x hxle hxpos
    have hnorm : ‖x‖ = x := Real.norm_of_nonneg (mem_Ioi.mp hxpos).le
    rw [guidingSgn_eq_radialCoef_smul (mem_Ioi.mp hxpos).ne' (hnorm.symm ▸ hxle), hnorm,
      smul_eq_mul, smul_eq_mul, inv_mul_cancel₀ (mem_Ioi.mp hxpos).ne', mul_one]
  exact hg_deriv.hasDerivWithinAt.congr_of_eventuallyEq hev.symm hg_at_d

/-- Right derivative of `guidingSgn (E := ℝ) δ M N t` at the positive boundary `x = δ t`,
equal to `0`. -/
theorem hasDerivWithinAt_guidingSgn_real_Ici_delta {δ : ℝ → ℝ} {M N t : ℝ} (hδ : 0 < δ t) :
    HasDerivWithinAt (guidingSgn (E := ℝ) δ M N t) 0 (Set.Ici (δ t)) (δ t) := by
  have heq_on : ∀ x ∈ Set.Ici (δ t), guidingSgn (E := ℝ) δ M N t x = 1 := fun x hx ↦ by
    have hpos : 0 < x := hδ.trans_le hx
    rw [guidingSgn_real_of_delta_le_abs hδ (by rwa [abs_of_pos hpos]), scalarSgn_of_pos hpos]
  exact (hasDerivWithinAt_const (δ t) (Set.Ici (δ t)) (1 : ℝ)).congr heq_on (heq_on (δ t) le_rfl)

/-- Boundary-corner sharpness on `ℝ`: for `0 < δ t` and `0 ≤ M`, `guidingSgn (E := ℝ) δ M N t`
is not differentiable at `x = δ t` because its left derivative `(δ t * (1 + M * δ t) ^ N)⁻¹ > 0`
strictly exceeds its right derivative `0`. -/
theorem not_differentiableAt_guidingSgn_real_delta {δ : ℝ → ℝ} {M N t : ℝ}
    (hδ : 0 < δ t) (hM : 0 ≤ M) :
    ¬ DifferentiableAt ℝ (guidingSgn (E := ℝ) δ M N t) (δ t) := by
  intro hd
  have h1 := (hasDerivWithinAt_guidingSgn_real_Iic_delta (N := N) hδ hM).derivWithin
    (uniqueDiffWithinAt_Iic (δ t))
  have h1' := hd.hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Iic (δ t))
  have h2 := (hasDerivWithinAt_guidingSgn_real_Ici_delta (M := M) (N := N) hδ).derivWithin
    (uniqueDiffWithinAt_Ici (δ t))
  have h2' := hd.hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ici (δ t))
  have hpos : 0 < (δ t * (1 + M * δ t) ^ N)⁻¹ :=
    inv_pos.mpr (mul_pos hδ (Real.rpow_pos_of_pos (by linarith [mul_nonneg hM hδ.le]) N))
  linarith

end GuidingSgnCorner

section GuidingSgnInnerDifferentiability

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- On any real inner product space `E`, `guidingSgn δ M N t` is Fréchet differentiable at every
interior layer point `x : E` with `0 < ‖x‖ ∧ ‖x‖ < δ t` when `0 < δ t` and `0 ≤ M`. -/
theorem differentiableAt_guidingSgn_of_lt {δ : ℝ → ℝ} {M N t : ℝ} {x : E}
    (_hδ : 0 < δ t) (hM : 0 ≤ M) (hx : 0 < ‖x‖ ∧ ‖x‖ < δ t) :
    DifferentiableAt ℝ (guidingSgn δ M N t) x := by
  have hx_ne : x ≠ 0 := norm_ne_zero_iff.mp hx.1.ne'
  have hnorm : DifferentiableAt ℝ (fun y : E ↦ ‖y‖) x :=
    (TauCeti.hasFDerivAt_norm_of_ne hx_ne).differentiableAt
  have h1Mr : 0 < 1 + M * ‖x‖ := by linarith [mul_nonneg hM hx.1.le]
  have hpow : DifferentiableAt ℝ (fun r : ℝ ↦ (1 + M * r) ^ N) ‖x‖ :=
    ((differentiableAt_id.const_mul M).const_add 1).rpow_const (Or.inl h1Mr.ne')
  have hcoef : DifferentiableAt ℝ (guidingRadialCoef (δ t) M N) ‖x‖ :=
    (differentiableAt_const _).sub
      (((differentiableAt_const _).sub (differentiableAt_id.div_const (δ t))).div hpow
        (Real.rpow_pos_of_pos h1Mr N).ne')
  have hrad : DifferentiableAt ℝ
      (fun y : E ↦ guidingRadialCoef (δ t) M N ‖y‖ • (‖y‖⁻¹ • y)) x :=
    (hcoef.comp x hnorm).smul ((hnorm.inv hx.1.ne').smul differentiableAt_id)
  have hopen : IsOpen {y : E | 0 < ‖y‖ ∧ ‖y‖ < δ t} :=
    (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  have hev : guidingSgn δ M N t =ᶠ[𝓝 x]
      (fun y : E ↦ guidingRadialCoef (δ t) M N ‖y‖ • (‖y‖⁻¹ • y)) := by
    filter_upwards [hopen.mem_nhds hx] with y hy
    exact guidingSgn_eq_radialCoef_smul (norm_ne_zero_iff.mp hy.1.ne') hy.2.le
  exact hrad.congr_of_eventuallyEq hev

/-- On any real inner product space `E`, `guidingSgn δ M N t` is Fréchet differentiable at every
outer point `x : E` with `max 0 (δ t) < ‖x‖`. -/
theorem differentiableAt_guidingSgn_of_gt {δ : ℝ → ℝ} {M N t : ℝ} {x : E}
    (hgt : max 0 (δ t) < ‖x‖) :
    DifferentiableAt ℝ (guidingSgn δ M N t) x := by
  have hx0 : 0 < ‖x‖ := (le_max_left 0 (δ t)).trans_lt hgt
  have hx_ne : x ≠ 0 := norm_ne_zero_iff.mp hx0.ne'
  have hunit : DifferentiableAt ℝ (fun y : E ↦ ‖y‖⁻¹ • y) x :=
    ((TauCeti.hasFDerivAt_norm_of_ne hx_ne).differentiableAt.inv hx0.ne').smul differentiableAt_id
  have hopen : IsOpen {y : E | max 0 (δ t) < ‖y‖} := isOpen_lt continuous_const continuous_norm
  have hev : guidingSgn δ M N t =ᶠ[𝓝 x] (fun y : E ↦ ‖y‖⁻¹ • y) := by
    filter_upwards [hopen.mem_nhds hgt] with y hy
    have hy0 : 0 < ‖y‖ := (le_max_left 0 (δ t)).trans_lt hy
    have hyd : δ t < ‖y‖ := (le_max_right 0 (δ t)).trans_lt hy
    exact guidingSgn_of_gt (norm_ne_zero_iff.mp hy0.ne') hyd
  exact hunit.congr_of_eventuallyEq hev

/-- Boundary-corner non-differentiability in time `t`: if `HasDerivAt δ d t` with `d ≠ 0`,
`0 < δ t`, `0 ≤ M`, and `‖x‖ = δ t`, then `s ↦ guidingSgn δ M N s x` is not differentiable at `t`.
-/
theorem not_differentiableAt_guidingSgn_time {δ : ℝ → ℝ} {d M N t : ℝ} {x : E}
    (hδ_deriv : HasDerivAt δ d t) (hd : d ≠ 0) (hδ : 0 < δ t) (hM : 0 ≤ M)
    (heq : ‖x‖ = δ t) :
    ¬ DifferentiableAt ℝ (fun s ↦ guidingSgn δ M N s x) t := by
  intro hdiff
  have hx_ne : x ≠ 0 := norm_ne_zero_iff.mp (heq ▸ hδ).ne'
  let K : ℝ := (1 + M * δ t) ^ N
  have hK : 0 < K := Real.rpow_pos_of_pos (by linarith [mul_nonneg hM hδ.le]) N
  let φ : ℝ → ℝ := fun s ↦ inner ℝ x (guidingSgn δ M N s x)
  have hφ_diff : DifferentiableAt ℝ φ t := (innerSL ℝ x).differentiableAt.comp t hdiff
  have hinner_unit : inner ℝ x (‖x‖⁻¹ • x) = δ t := by
    rw [real_inner_smul_right, real_inner_self_eq_norm_sq, sq, ← mul_assoc,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx_ne), one_mul, heq]
  have hφ_t : φ t = δ t := by
    dsimp only [φ]; rw [guidingSgn_of_norm_eq_delta hδ heq, hinner_unit]
  let g₁ : ℝ → ℝ := fun s ↦ δ t * (1 - (1 - δ t / δ s) / K)
  have hφ_g₁_t : φ t = g₁ t := by
    dsimp only [g₁]; rw [div_self hδ.ne', sub_self, zero_div, sub_zero, mul_one, hφ_t]
  have hg₁_deriv : HasDerivAt g₁ (-d / K) t := by
    have hdiv : HasDerivAt (fun s ↦ δ t / δ s) (-(δ t * d) / (δ t) ^ 2) t := by
      simpa only [zero_mul, zero_sub] using (hasDerivAt_const t (δ t)).fun_div hδ_deriv hδ.ne'
    have hnum : HasDerivAt (fun s ↦ 1 - δ t / δ s) (0 - (-(δ t * d) / (δ t) ^ 2)) t :=
      (hasDerivAt_const t (1 : ℝ)).sub hdiv
    have hsub : HasDerivAt (fun s ↦ 1 - (1 - δ t / δ s) / K)
        (0 - (0 - (-(δ t * d) / (δ t) ^ 2)) / K) t :=
      (hasDerivAt_const t (1 : ℝ)).sub (hnum.div_const K)
    refine (hsub.const_mul (δ t)).congr_deriv ?_
    field_simp [hδ.ne', hK.ne']
    ring
  have hδ_pos_nhds : ∀ᶠ s in 𝓝 t, 0 < δ s := hδ_deriv.continuousAt.eventually (Ioi_mem_nhds hδ)
  have hφ_g₁ : ∀ s, δ t ≤ δ s → φ s = g₁ s := fun s hs_ge ↦ by
    dsimp only [φ, g₁]
    rw [guidingSgn_eq_radialCoef_smul hx_ne (heq.trans_le hs_ge), real_inner_smul_right,
      hinner_unit, guidingRadialCoef, heq, mul_comm]
  have hφ_c : ∀ s, 0 < δ s → δ s ≤ δ t → φ s = δ t := fun s hs_pos hs_le ↦ by
    dsimp only [φ]
    rw [guidingSgn_of_delta_le_norm hs_pos (hs_le.trans_eq heq.symm), hinner_unit]
  have hslope : Tendsto (fun s ↦ (s - t)⁻¹ * (δ s - δ t)) (𝓝[≠] t) (𝓝 d) :=
    (hasDerivAt_iff_tendsto_slope.mp hδ_deriv).congr fun s ↦ by
      rw [slope_def_field, div_eq_inv_mul]
  have hIoi_ne : 𝓝[>] t ≤ 𝓝[≠] t := nhdsWithin_mono t fun _ hs ↦ ne_of_gt hs
  have hIio_ne : 𝓝[<] t ≤ 𝓝[≠] t := nhdsWithin_mono t fun _ hs ↦ ne_of_lt hs
  have hcontra : ∀ {S₁ S₂ : Set ℝ}, UniqueDiffWithinAt ℝ S₁ t → UniqueDiffWithinAt ℝ S₂ t →
      (∀ᶠ s in 𝓝[S₁] t, δ t < δ s) → (∀ᶠ s in 𝓝[S₂] t, δ s < δ t) → False := by
    intro S₁ S₂ hU₁ hU₂ hgt hlt
    have hd₁ : HasDerivWithinAt φ (-d / K) S₁ t :=
      hg₁_deriv.hasDerivWithinAt.congr_of_eventuallyEq
        (hgt.mono fun s hs ↦ hφ_g₁ s hs.le) hφ_g₁_t
    have hd₂ : HasDerivWithinAt φ 0 S₂ t := by
      refine (hasDerivWithinAt_const t S₂ (δ t)).congr_of_eventuallyEq ?_ hφ_t
      filter_upwards [nhdsWithin_le_nhds hδ_pos_nhds, hlt] with s hp hl
      exact hφ_c s hp hl.le
    have e1 := (hd₁.derivWithin hU₁).symm.trans
      (hφ_diff.hasDerivAt.hasDerivWithinAt.derivWithin hU₁)
    have e2 := (hd₂.derivWithin hU₂).symm.trans
      (hφ_diff.hasDerivAt.hasDerivWithinAt.derivWithin hU₂)
    have hdiv0 : -d / K = 0 := e1.trans e2.symm
    exact hd (neg_eq_zero.mp ((div_eq_zero_iff.mp hdiv0).resolve_right hK.ne'))
  rcases lt_or_gt_of_ne hd with hd_neg | hd_pos
  · refine hcontra (uniqueDiffWithinAt_Iio t) (uniqueDiffWithinAt_Ioi t) ?_ ?_
    · filter_upwards [(hslope.mono_left hIio_ne).eventually (Iio_mem_nhds hd_neg),
        self_mem_nhdsWithin] with s hs hlt
      have hinv : (s - t)⁻¹ < 0 := inv_lt_zero.mpr (sub_neg.mpr (mem_Iio.mp hlt))
      have hpos : 0 < δ s - δ t := by nlinarith
      linarith
    · filter_upwards [(hslope.mono_left hIoi_ne).eventually (Iio_mem_nhds hd_neg),
        self_mem_nhdsWithin] with s hs hgt
      have hneg : δ s - δ t < 0 := by nlinarith [inv_pos.mpr (sub_pos.mpr (mem_Ioi.mp hgt))]
      linarith
  · refine hcontra (uniqueDiffWithinAt_Ioi t) (uniqueDiffWithinAt_Iio t) ?_ ?_
    · filter_upwards [(hslope.mono_left hIoi_ne).eventually (Ioi_mem_nhds hd_pos),
        self_mem_nhdsWithin] with s hs hgt
      have hpos : 0 < δ s - δ t := by nlinarith [inv_pos.mpr (sub_pos.mpr (mem_Ioi.mp hgt))]
      linarith
    · filter_upwards [(hslope.mono_left hIio_ne).eventually (Ioi_mem_nhds hd_pos),
        self_mem_nhdsWithin] with s hs hlt
      have hinv : (s - t)⁻¹ < 0 := inv_lt_zero.mpr (sub_neg.mpr (mem_Iio.mp hlt))
      have hneg : δ s - δ t < 0 := by nlinarith
      linarith

end GuidingSgnInnerDifferentiability

section ExpGuidingFun

/-- Exponential guiding function `δ(t) = exp(-k₁ * t - k₂)`. -/
noncomputable def expGuidingFun (k₁ k₂ t : ℝ) : ℝ := Real.exp (-k₁ * t - k₂)

/-- Definitional unfolding of `expGuidingFun`. -/
theorem expGuidingFun_def (k₁ k₂ t : ℝ) : expGuidingFun k₁ k₂ t = Real.exp (-k₁ * t - k₂) := rfl

/-- `expGuidingFun k₁ k₂ t` is strictly positive for all parameters `k₁, k₂, t : ℝ`. -/
theorem expGuidingFun_pos (k₁ k₂ t : ℝ) : 0 < expGuidingFun k₁ k₂ t := Real.exp_pos _

/-- `expGuidingFun k₁ k₂` is continuous on `ℝ`. -/
theorem continuous_expGuidingFun (k₁ k₂ : ℝ) : Continuous (expGuidingFun k₁ k₂) :=
  Real.continuous_exp.comp ((continuous_const.mul continuous_id).sub continuous_const)

/-- For `0 < k₁`, `expGuidingFun k₁ k₂` is strictly decreasing on `ℝ`. -/
theorem strictAnti_expGuidingFun {k₁ : ℝ} (hk₁ : 0 < k₁) (k₂ : ℝ) :
    StrictAnti (expGuidingFun k₁ k₂) := fun _ _ hst ↦ Real.exp_lt_exp.mpr (by nlinarith)

/-- For `0 < k₁`, `expGuidingFun k₁ k₂ t → 0` as `t → +∞`. -/
theorem tendsto_expGuidingFun_atTop_zero {k₁ : ℝ} (hk₁ : 0 < k₁) (k₂ : ℝ) :
    Tendsto (expGuidingFun k₁ k₂) atTop (𝓝 0) :=
  (Real.tendsto_exp_atBot.comp (tendsto_atBot_add_const_right atTop (-k₂)
    (Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hk₁) tendsto_id))).congr fun t ↦ by
      simp [expGuidingFun_def, sub_eq_add_neg]

end ExpGuidingFun

/-! ### 3. Exact vs. Chattering-Removed 1D Sliding Mode Dynamics and Example 1 -/

section ScalarSlidingMode

private lemma inner_scalar_sliding_le {μ : ℝ → ℝ → ℝ} {L μ₀ t₀ t z v : ℝ}
    (ht : t₀ ≤ t) (hμ : ∀ s ≥ t₀, ∀ w, |μ s w| ≤ μ₀)
    (hv : v ∈ {w : ℝ | ∃ η ∈ unitBallSgn z, w = μ t z - L * η}) :
    inner ℝ z v ≤ -(L - μ₀) * ‖z‖ := by
  obtain ⟨η, hη, rfl⟩ := hv
  have h1 : inner ℝ z (μ t z - L * η) = inner ℝ z (μ t z) - L * inner ℝ z η := by
    change inner ℝ z (μ t z - L • η) = inner ℝ z (μ t z) - L * inner ℝ z η
    rw [inner_sub_right, real_inner_smul_right]
  have hcs : inner ℝ z (μ t z) ≤ μ₀ * ‖z‖ := (real_inner_le_norm z (μ t z)).trans <| by
    rw [Real.norm_eq_abs (μ t z), mul_comm]
    exact mul_le_mul_of_nonneg_right (hμ t ht z) (norm_nonneg z)
  rw [h1, inner_of_mem_unitBallSgn hη]
  linarith

/-- Linear decay envelope for any global solution of the 1D exact sliding mode differential
inclusion `ẋ(t) ∈ μ(t, x(t)) - L * unitBallSgn(x(t))` under `|μ(t, z)| ≤ μ₀ < L`. -/
theorem abs_le_sub_of_scalar_sliding_inclusion {μ : ℝ → ℝ → ℝ} {L μ₀ t₀ : ℝ} {x : ℝ → ℝ}
    (hμ : ∀ t ≥ t₀, ∀ z, |μ t z| ≤ μ₀) (hL : μ₀ < L)
    (hx : IsNonautDiffInclusionSolFrom
      (fun t z ↦ {v | ∃ η ∈ unitBallSgn z, v = μ t z - L * η}) t₀ x)
    {t : ℝ} (ht : t₀ ≤ t) :
    |x t| ≤ max 0 (|x t₀| - (L - μ₀) * (t - t₀)) := by
  simpa only [Real.norm_eq_abs] using
    norm_le_sub_of_isNonautDiffInclusionSolFrom_inner_le_neg_mul_norm (sub_pos.mpr hL).le hx
      (fun s hs z v hv ↦ inner_scalar_sliding_le hs hμ hv) ht

/-- Exact finite-time convergence to `0` for any global solution of the 1D sliding mode differential
inclusion `ẋ(t) ∈ μ(t, x(t)) - L * unitBallSgn(x(t))`: when `|μ(t, z)| ≤ μ₀ < L`, `x t = 0` for all
`t ≥ t₀ + |x t₀| / (L - μ₀)`. -/
theorem eq_zero_of_scalar_sliding_inclusion {μ : ℝ → ℝ → ℝ} {L μ₀ t₀ : ℝ} {x : ℝ → ℝ}
    (hμ : ∀ t ≥ t₀, ∀ z, |μ t z| ≤ μ₀) (hL : μ₀ < L)
    (hx : IsNonautDiffInclusionSolFrom
      (fun t z ↦ {v | ∃ η ∈ unitBallSgn z, v = μ t z - L * η}) t₀ x) :
    ∀ t ≥ t₀ + |x t₀| / (L - μ₀), x t = 0 := fun _ ht ↦
  eq_zero_of_isNonautDiffInclusionSolFrom_inner_le_neg_mul_norm (sub_pos.mpr hL) hx
    (fun s hs z v hv ↦ inner_scalar_sliding_le hs hμ hv)
    (by simpa only [Real.norm_eq_abs] using ht)

/-- Global Filippov existence and finite-time vanishing for the 1D sliding mode differential
inclusion `ẋ(t) ∈ μ(t, x(t)) - L * unitBallSgn(x(t))` with jointly continuous bounded perturbation
`|μ(t, z)| ≤ μ₀ < L`. -/
theorem exists_scalar_sliding_inclusion_sol_and_eq_zero {μ : ℝ → ℝ → ℝ} {L μ₀ t₀ : ℝ}
    (hμ_cont : Continuous (fun p : ℝ × ℝ ↦ μ p.1 p.2))
    (hμ_bdd : ∀ t ≥ t₀, ∀ z, |μ t z| ≤ μ₀) (hL : μ₀ < L) (x₀ : ℝ) :
    ∃ x : ℝ → ℝ, x t₀ = x₀ ∧
      IsNonautDiffInclusionSolFrom
        (fun t z ↦ {v | ∃ η ∈ unitBallSgn z, v = μ t z - L * η}) t₀ x ∧
      (∀ t ≥ t₀, |x t| ≤ max 0 (|x₀| - (L - μ₀) * (t - t₀))) ∧
      ∀ t ≥ t₀ + |x₀| / (L - μ₀), x t = 0 := by
  have hL_pos : 0 < L := ((abs_nonneg (μ t₀ 0)).trans (hμ_bdd t₀ le_rfl 0)).trans_lt hL
  let F : ℝ → ℝ → Set ℝ := fun t z ↦ {v | ∃ η ∈ unitBallSgn z, v = μ t z - L * η}
  obtain ⟨x, hx0, hx_sol⟩ := exists_isNonautDiffInclusionSolFrom_of_linear_growth
    (F := F) (t₀ := t₀)
    (fun t _ z ↦ by
      obtain ⟨η, hη⟩ := nonempty_unitBallSgn z; exact ⟨μ t z - L * η, η, hη, rfl⟩)
    (fun t _ z ↦ by
      rintro _ ⟨η₁, h₁, rfl⟩ _ ⟨η₂, h₂, rfl⟩ a b ha hb hab
      refine ⟨a • η₁ + b • η₂, convex_unitBallSgn z h₁ h₂ ha hb hab, ?_⟩
      simp only [smul_eq_mul]
      calc a * (μ t z - L * η₁) + b * (μ t z - L * η₂)
          = (a + b) * μ t z - L * (a * η₁ + b * η₂) := by ring
        _ = μ t z - L * (a * η₁ + b * η₂) := by rw [hab, one_mul])
    (fun T _ ↦ by
      let Ψ : (ℝ × ℝ) × ℝ → ℝ × ℝ := fun p ↦ (p.1.2, (μ p.1.1 p.1.2 - p.2) / L)
      have hΨ_cont : Continuous Ψ :=
        (continuous_snd.comp continuous_fst).prodMk
          (((hμ_cont.comp continuous_fst).sub continuous_snd).div_const L)
      have heq : {p : (ℝ × ℝ) × ℝ | p.1.1 ∈ Set.Icc t₀ T ∧ p.2 ∈ F p.1.1 p.1.2} =
          ((fun p : (ℝ × ℝ) × ℝ ↦ p.1.1) ⁻¹' Set.Icc t₀ T) ∩
            Ψ ⁻¹' {q : ℝ × ℝ | q.2 ∈ unitBallSgn q.1} := by
        ext p; simp only [F, Ψ, mem_ofPred_eq, mem_inter_iff, mem_preimage]
        refine and_congr_right fun _ ↦ ⟨?_, fun h ↦ ⟨(μ p.1.1 p.1.2 - p.2) / L, h, ?_⟩⟩
        · rintro ⟨η, hη, hpeq⟩
          have hsimp : (μ p.1.1 p.1.2 - p.2) / L = η := by
            rw [hpeq]; field_simp [hL_pos.ne']; ring
          rwa [hsimp]
        · field_simp [hL_pos.ne']; ring
      rw [heq]
      exact (isClosed_Icc.preimage (continuous_fst.comp continuous_fst)).inter
        (hasClosedGraphSetValued_unitBallSgn.preimage hΨ_cont))
    (fun T _ ↦ ⟨μ₀ + L, by linarith [(abs_nonneg (μ t₀ 0)).trans (hμ_bdd t₀ le_rfl 0)], 0, le_rfl,
      fun t ht z v ⟨η, hη, hv⟩ ↦ by
        subst hv
        have hη_le : |η| ≤ 1 := by
          simpa only [Real.norm_eq_abs] using norm_le_one_of_mem_unitBallSgn hη
        rw [Real.norm_eq_abs, zero_mul, add_zero]
        calc |μ t z - L * η| ≤ |μ t z| + |L * η| := abs_sub _ _
          _ = |μ t z| + L * |η| := by rw [abs_mul, abs_of_pos hL_pos]
          _ ≤ μ₀ + L * 1 :=
              add_le_add (hμ_bdd t ht.1 z) (mul_le_mul_of_nonneg_left hη_le hL_pos.le)
          _ = μ₀ + L := by ring⟩)
    x₀
  refine ⟨x, hx0, hx_sol, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · simpa only [hx0] using abs_le_sub_of_scalar_sliding_inclusion hμ_bdd hL hx_sol ht
  · rw [← hx0] at ht
    exact eq_zero_of_scalar_sliding_inclusion hμ_bdd hL hx_sol t ht

/-- For the scalar sliding mode inclusion `ẋ(t) ∈ 3 sin(x(t)) - 4 Sign(x(t))` with
initial value `x(0) = 1 / 10`, there exists a global Filippov solution `x` on `[0, ∞)` satisfying
`|x(t)| ≤ max 0 (1 / 10 - t)` for all `t ≥ 0` and vanishing identically for all `t ≥ 1 / 10`. -/
theorem exists_example1_exact_sliding_sol :
    ∃ x : ℝ → ℝ, x 0 = 1 / 10 ∧
      IsNonautDiffInclusionSolFrom
        (fun _ z ↦ {v | ∃ η ∈ unitBallSgn z, v = 3 * Real.sin z - 4 * η}) 0 x ∧
      (∀ t ≥ 0, |x t| ≤ max 0 (1 / 10 - t)) ∧
      ∀ t ≥ 1 / 10, x t = 0 := by
  have hcont : Continuous (fun p : ℝ × ℝ ↦ 3 * Real.sin p.2) :=
    continuous_const.mul (Real.continuous_sin.comp continuous_snd)
  have hbdd : ∀ t ≥ (0 : ℝ), ∀ z : ℝ, |3 * Real.sin z| ≤ 3 := fun _ _ z ↦ by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)]; nlinarith [Real.abs_sin_le_one z]
  obtain ⟨x, hx0, hx_sol, hdecay, hzero⟩ :=
    exists_scalar_sliding_inclusion_sol_and_eq_zero (t₀ := 0) (L := 4) (μ₀ := 3)
      hcont hbdd (by norm_num) (1 / 10)
  refine ⟨x, hx0, hx_sol, fun t ht ↦ ?_, fun t ht ↦ hzero t (by norm_num; linarith)⟩
  simpa only [sub_zero, show (4 : ℝ) - 3 = 1 by norm_num, one_mul,
    abs_of_pos (by norm_num : (0 : ℝ) < 1 / 10)] using hdecay t ht

/-! #### Chattering-Removed `guidingSgn` 1D ODE -/

private noncomputable def deadzoneSq (r z : ℝ) : ℝ := (max 0 (|z| - r)) ^ 2

private noncomputable def deadzoneSqDeriv (r z : ℝ) : ℝ := 2 * (max 0 (z - r) - max 0 (-z - r))

private lemma deadzoneSq_eq_sum_pos_neg {r : ℝ} (hr : 0 < r) (z : ℝ) :
    deadzoneSq r z = (max 0 (z - r)) ^ 2 + (max 0 (-z - r)) ^ 2 := by
  dsimp only [deadzoneSq]
  rcases lt_trichotomy z (-r) with hlt | heq | hgt
  · rw [abs_of_neg (by linarith), max_eq_left (by linarith : z - r ≤ 0),
      max_eq_right (by linarith : 0 ≤ -z - r)]; ring
  · rw [heq, abs_of_neg (by linarith), neg_neg, sub_self, max_self,
      max_eq_left (by linarith : -r - r ≤ 0)]; ring
  · rcases le_or_gt z r with hle | hgt2
    · rw [max_eq_left (sub_nonpos.mpr (abs_le.mpr ⟨hgt.le, hle⟩)),
        max_eq_left (by linarith : z - r ≤ 0), max_eq_left (by linarith : -z - r ≤ 0)]; ring
    · rw [abs_of_pos (hr.trans hgt2), max_eq_right (by linarith : 0 ≤ z - r),
        max_eq_left (by linarith : -z - r ≤ 0)]; ring

private lemma hasDerivAt_max_zero_sq (a z : ℝ) :
    HasDerivAt (fun w : ℝ ↦ (max 0 (w - a)) ^ 2) (2 * max 0 (z - a)) z := by
  rcases lt_trichotomy z a with hlt | rfl | hgt
  · rw [max_eq_left (by linarith : z - a ≤ 0), mul_zero]
    exact (hasDerivAt_const z (0 : ℝ)).congr_of_eventuallyEq
      (mem_of_superset (Iio_mem_nhds hlt) fun w hw ↦ by
        change (max 0 (w - a)) ^ 2 = 0; rw [max_eq_left (by linarith [mem_Iio.mp hw])]; ring)
  · rw [sub_self, max_self, mul_zero, hasDerivAt_iff_tendsto_slope_zero]
    have habs0 : Tendsto (fun h : ℝ ↦ |h|) (𝓝[≠] 0) (𝓝 0) := by
      simpa using (continuous_abs.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
    refine squeeze_zero_norm (fun h ↦ ?_) habs0
    rw [Real.norm_eq_abs, smul_eq_mul, abs_mul, abs_inv]
    by_cases hh0 : h = 0
    · subst hh0; simp
    · have hmax : max 0 (z + h - z) ≤ |h| := max_le (abs_nonneg h) (by simpa using le_abs_self h)
      have hsq : |(max 0 (z + h - z)) ^ 2 - (max 0 (z - z)) ^ 2| ≤ |h| ^ 2 := by
        simp only [sub_self, max_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
          sub_zero, abs_pow]
        rw [abs_of_nonneg (le_max_left _ _)]
        exact pow_le_pow_left₀ (le_max_left _ _) hmax 2
      calc |h|⁻¹ * |(max 0 (z + h - z)) ^ 2 - (max 0 (z - z)) ^ 2|
          ≤ |h|⁻¹ * |h| ^ 2 := mul_le_mul_of_nonneg_left hsq (by positivity)
        _ = |h| := by rw [sq, ← mul_assoc, inv_mul_cancel₀ (abs_ne_zero.mpr hh0), one_mul]
  · rw [max_eq_right (by linarith : 0 ≤ z - a)]
    have h1 : HasDerivAt (fun w : ℝ ↦ w - a) 1 z :=
      ((hasDerivAt_id z).sub_const a).congr_deriv (by ring)
    exact ((h1.pow 2).congr_deriv (by ring)).congr_of_eventuallyEq
      (mem_of_superset (Ioi_mem_nhds hgt) fun w hw ↦ by
        change (max 0 (w - a)) ^ 2 = (w - a) ^ 2
        rw [max_eq_right (by linarith [mem_Ioi.mp hw])])

private lemma hasDerivAt_deadzoneSq {r : ℝ} (hr : 0 < r) (z : ℝ) :
    HasDerivAt (deadzoneSq r) (deadzoneSqDeriv r z) z := by
  rw [funext (deadzoneSq_eq_sum_pos_neg hr)]
  exact ((hasDerivAt_max_zero_sq r z).add
    ((hasDerivAt_max_zero_sq r (-z)).comp z (hasDerivAt_neg z))).congr_deriv
    (by dsimp only [deadzoneSqDeriv]; ring)

private lemma contDiff_deadzoneSq {r : ℝ} (hr : 0 < r) : ContDiff ℝ 1 (deadzoneSq r) := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun z ↦ (hasDerivAt_deadzoneSq hr z).differentiableAt, ?_⟩
  rw [funext fun z ↦ (hasDerivAt_deadzoneSq hr z).deriv]
  exact continuous_const.mul
    ((continuous_const.max (continuous_id.sub continuous_const)).sub
      (continuous_const.max (continuous_neg.sub continuous_const)))

/-- Finite-time boundary-layer reaching and forward invariance for the 1D `guidingSgn` ODE:
if `0 ≤ δ t` and `δ t < r` (`0 < r`) for all `t ≥ t₁`, and `|μ t z| ≤ μ₀ < L` for all `t ≥ t₁`,
then any global solution `x` from `t₁` satisfies `|x t| ≤ r` for all
`t ≥ t₁ + max 0 (|x t₁| - r) / (L - μ₀)`. -/
theorem abs_le_of_scalar_guidingSgn_ode_of_delta_le {δ : ℝ → ℝ} {μ : ℝ → ℝ → ℝ}
    {M N L μ₀ t₁ r : ℝ} {x : ℝ → ℝ}
    (hr : 0 < r) (hδ : ∀ t ≥ t₁, 0 ≤ δ t ∧ δ t < r)
    (hμ : ∀ t ≥ t₁, ∀ z, |μ t z| ≤ μ₀) (hL : μ₀ < L)
    (hx : IsNonautDiffInclusionSolFrom (fun t z ↦ {μ t z - L * guidingSgn δ M N t z}) t₁ x)
    {t : ℝ} (ht : t₁ + max 0 (|x t₁| - r) / (L - μ₀) ≤ t) :
    |x t| ≤ r := by
  let W : ℝ → ℝ := fun s ↦ deadzoneSq r (x s)
  have hΦ_cd : ContDiff ℝ 1 (deadzoneSq r) := contDiff_deadzoneSq hr
  have hW_nn : ∀ s ≥ t₁, 0 ≤ W s := fun s _ ↦ sq_nonneg _
  have hW_ac_and_deriv : (∀ T > t₁, IsAbsolutelyContinuousOn W t₁ T) ∧
      ∀ T > t₁, ∀ᵐ s ∂(volume.restrict (Set.Icc t₁ T)),
        deriv W s ≤ -(2 * (L - μ₀)) * Real.sqrt (W s) := by
    refine ⟨fun T hT ↦ ?_, fun T hT ↦ ?_⟩
    · obtain ⟨v, hv, hrep, _⟩ := hx.2 T hT
      have hx_aci := (absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
        hT.le ((intervalIntegrable_iff_integrableOn_Icc_of_le hT.le).mp hv)).mpr hrep
      have hW_aci : AbsolutelyContinuousOnInterval W t₁ T :=
        hx_aci.1.comp_of_contDiffAt (φ := deadzoneSq r) fun _ _ ↦ hΦ_cd.contDiffAt
      refine ⟨deriv W, hW_aci.intervalIntegrable_deriv, fun s hs ↦ ?_⟩
      have hsub : Set.uIcc t₁ s ⊆ Set.uIcc t₁ T :=
        Set.uIcc_subset_uIcc left_mem_uIcc (by rwa [uIcc_of_le hT.le])
      linarith [(hW_aci.mono hsub).integral_deriv_eq_sub]
    · obtain ⟨v, hv, hrep, hae_mem⟩ := hx.2 T hT
      filter_upwards [IsAbsolutelyContinuousOn.ae_hasDerivAt hT.le hv hrep, hae_mem,
        ae_restrict_mem measurableSet_Icc] with s hds hmem hsmem
      rw [mem_singleton_iff] at hmem
      have hcomp : HasDerivAt W (deadzoneSqDeriv r (x s) * v s) s :=
        (hasDerivAt_deadzoneSq hr (x s)).comp s hds
      rw [hcomp.deriv, hmem]; dsimp only [W, deadzoneSq]
      rw [Real.sqrt_sq (le_max_left 0 (|x s| - r))]
      obtain ⟨hδ0, hδr⟩ := hδ s hsmem.1
      have hμs : |μ s (x s)| ≤ μ₀ := hμ s hsmem.1 (x s)
      rcases le_or_gt |x s| r with habs | hgt_abs
      · obtain ⟨h1, h2⟩ := abs_le.mp habs
        rw [max_eq_left (sub_nonpos.mpr habs)]; dsimp only [deadzoneSqDeriv]
        rw [max_eq_left (by linarith : x s - r ≤ 0), max_eq_left (by linarith : -x s - r ≤ 0)]
        ring_nf; exact le_rfl
      · rcases lt_or_gt_of_ne (abs_pos.mp (hr.trans hgt_abs)) with hneg | hpos
        · rw [guidingSgn_real_of_pos_lt_abs hδ0 (hδr.trans hgt_abs), scalarSgn_of_neg hneg,
            abs_of_neg hneg]
          rw [abs_of_neg hneg] at hgt_abs; dsimp only [deadzoneSqDeriv]
          rw [max_eq_left (by linarith : x s - r ≤ 0), max_eq_right (by linarith : 0 ≤ -x s - r)]
          nlinarith [neg_le_of_abs_le hμs]
        · rw [guidingSgn_real_of_pos_lt_abs hδ0 (hδr.trans hgt_abs), scalarSgn_of_pos hpos,
            abs_of_pos hpos]
          rw [abs_of_pos hpos] at hgt_abs; dsimp only [deadzoneSqDeriv]
          rw [max_eq_right (by linarith : 0 ≤ x s - r), max_eq_left (by linarith : -x s - r ≤ 0)]
          nlinarith [le_of_abs_le hμs]
  have htime : t₁ + 2 * Real.sqrt (W t₁) / (2 * (L - μ₀)) ≤ t := by
    dsimp only [W, deadzoneSq]
    rwa [Real.sqrt_sq (le_max_left 0 (|x t₁| - r)),
      mul_div_mul_left _ _ (two_ne_zero : (2 : ℝ) ≠ 0)]
  have hWt0 : W t = 0 :=
    eq_zero_of_ge_settling_time (by linarith) hW_nn hW_ac_and_deriv.1 hW_ac_and_deriv.2 htime
  have hmax0 : max 0 (|x t| - r) = 0 := sq_eq_zero_iff.mp hWt0
  linarith [le_max_right 0 (|x t| - r)]

/-- **Asymptotic convergence of the chattering-removed 1D `guidingSgn` ODE:** if `0 ≤ δ t` for
all `t ≥ t₀`, `δ t → 0` as `t → +∞`, and `|μ t z| ≤ μ₀ < L` for all `t ≥ t₀`, then every global
solution `x` on `[t₀, ∞)` of `ẋ(t) = μ(t, x(t)) - L * guidingSgn(δ, M, N, t, x(t))` converges to `0`
as `t → +∞`. -/
theorem tendsto_zero_of_scalar_guidingSgn_ode {δ : ℝ → ℝ} {μ : ℝ → ℝ → ℝ}
    {M N L μ₀ t₀ : ℝ} {x : ℝ → ℝ}
    (hδ_nonneg : ∀ t ≥ t₀, 0 ≤ δ t) (hδ_lim : Tendsto δ atTop (𝓝 0))
    (hμ : ∀ t ≥ t₀, ∀ z, |μ t z| ≤ μ₀) (hL : μ₀ < L)
    (hx : IsNonautDiffInclusionSolFrom (fun t z ↦ {μ t z - L * guidingSgn δ M N t z}) t₀ x) :
    Tendsto x atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  let r : ℝ := ε / 2
  have hr : 0 < r := half_pos hε
  obtain ⟨T₀, hT₀⟩ := eventually_atTop.mp (hδ_lim.eventually (gt_mem_nhds hr))
  let t₁ : ℝ := max t₀ T₀
  have ht₀_le : t₀ ≤ t₁ := le_max_left _ _
  have hx_from_t₁ : IsNonautDiffInclusionSolFrom
      (fun t z ↦ {μ t z - L * guidingSgn δ M N t z}) t₁ x :=
    ⟨hx.1.mono (Set.Ici_subset_Ici.mpr ht₀_le),
      fun T hT ↦ (hx.2 T (ht₀_le.trans_lt hT)).mono ht₀_le hT.le le_rfl⟩
  refine ⟨t₁ + max 0 (|x t₁| - r) / (L - μ₀), fun t ht ↦ ?_⟩
  have habs : |x t| ≤ r :=
    abs_le_of_scalar_guidingSgn_ode_of_delta_le hr
      (fun s hs ↦ ⟨hδ_nonneg s (ht₀_le.trans hs), hT₀ s ((le_max_right t₀ T₀).trans hs)⟩)
      (fun s hs z ↦ hμ s (ht₀_le.trans hs) z) hL hx_from_t₁ ht
  rw [Real.dist_eq, sub_zero]
  exact habs.trans_lt (half_lt_self hε)

/-- **Global classical $C^1$ existence and asymptotic convergence for the 1D `guidingSgn` ODE:**
when `0 ≤ M`, `0 ≤ N`, `δ` is continuous and strictly positive with `δ(t) → 0` as `t → +∞`, and `μ`
is jointly continuous with `|μ(t, z)| ≤ μ₀ < L` on `[t₀, ∞)`, every initial state `x₀ : ℝ` admits a
global trajectory `x : ℝ → ℝ` with `x t₀ = x₀` that solves the integral inclusion on `[t₀, ∞)`, is
everywhere differentiable on `[t₀, ∞)` with classical derivative
`μ t (x t) - L * guidingSgn δ M N t (x t)` bounded in magnitude by `μ₀ + L`, and satisfies
`x(t) → 0` as `t → +∞`. -/
theorem exists_hasDerivAt_and_tendsto_zero_of_scalar_guidingSgn_ode
    {δ : ℝ → ℝ} {μ : ℝ → ℝ → ℝ} {M N L μ₀ t₀ : ℝ}
    (hM : 0 ≤ M) (hN : 0 ≤ N) (hδ_cont : Continuous δ) (hδ_pos : ∀ t, 0 < δ t)
    (hδ_lim : Tendsto δ atTop (𝓝 0))
    (hμ_cont : Continuous (fun p : ℝ × ℝ ↦ μ p.1 p.2))
    (hμ_bdd : ∀ t ≥ t₀, ∀ z, |μ t z| ≤ μ₀) (hL : μ₀ < L) (x₀ : ℝ) :
    ∃ x : ℝ → ℝ, x t₀ = x₀ ∧
      IsNonautDiffInclusionSolFrom (fun t z ↦ {μ t z - L * guidingSgn δ M N t z}) t₀ x ∧
      (∀ t ≥ t₀, HasDerivAt x (μ t (x t) - L * guidingSgn δ M N t (x t)) t) ∧
      (∀ t ≥ t₀, |deriv x t| ≤ μ₀ + L) ∧
      Tendsto x atTop (𝓝 0) := by
  have hμ₀_nn : 0 ≤ μ₀ := (abs_nonneg (μ t₀ 0)).trans (hμ_bdd t₀ le_rfl 0)
  have hL_pos : 0 < L := hμ₀_nn.trans_lt hL
  let g : ℝ → ℝ → ℝ := fun t z ↦ μ t z - L * guidingSgn δ M N t z
  have hg_cont : Continuous (fun p : ℝ × ℝ ↦ g p.1 p.2) :=
    hμ_cont.sub (continuous_const.mul (continuous_guidingSgn hδ_cont hδ_pos hM N))
  have hg_bdd : ∀ t ≥ t₀, ∀ z, |g t z| ≤ μ₀ + L := fun t ht z ↦ by
    have hgn : |guidingSgn (E := ℝ) δ M N t z| ≤ 1 := by
      simpa only [Real.norm_eq_abs] using norm_guidingSgn_le_one (hδ_pos t) hM hN z
    calc |μ t z - L * guidingSgn δ M N t z|
        ≤ |μ t z| + |L * guidingSgn δ M N t z| := abs_sub _ _
      _ = |μ t z| + L * |guidingSgn δ M N t z| := by rw [abs_mul, abs_of_pos hL_pos]
      _ ≤ μ₀ + L * 1 := add_le_add (hμ_bdd t ht z) (mul_le_mul_of_nonneg_left hgn hL_pos.le)
      _ = μ₀ + L := by ring
  obtain ⟨γ, hγ0, hγ_sol⟩ := exists_isNonautDiffInclusionSolFrom_of_linear_growth
    (F := fun t z ↦ {g t z}) (t₀ := t₀) (fun t _ z ↦ singleton_nonempty (g t z))
    (fun t _ z ↦ convex_singleton (g t z))
    (fun T _ ↦ by
      have heq : {p : (ℝ × ℝ) × ℝ | p.1.1 ∈ Set.Icc t₀ T ∧ p.2 ∈ ({g p.1.1 p.1.2} : Set ℝ)} =
          ((fun p : (ℝ × ℝ) × ℝ ↦ p.1.1) ⁻¹' Set.Icc t₀ T) ∩
            {p : (ℝ × ℝ) × ℝ | p.2 = g p.1.1 p.1.2} := by ext p; simp
      rw [heq]; exact (isClosed_Icc.preimage (continuous_fst.comp continuous_fst)).inter
        (isClosed_eq continuous_snd (hg_cont.comp continuous_fst)))
    (fun _ _ ↦ ⟨μ₀ + L, by positivity, 0, le_rfl, fun t ht z v hv ↦ by
      rw [mem_singleton_iff] at hv; subst hv
      simpa only [Real.norm_eq_abs, zero_mul, add_zero] using hg_bdd t ht.1 z⟩) x₀
  let γ_ext : ℝ → ℝ := fun s ↦ if s ≤ t₀ then x₀ else γ s
  have hγ_ext_ge : ∀ s ≥ t₀, γ_ext s = γ s := fun s hs ↦
    hs.eq_or_lt.elim (fun h ↦ by simp [γ_ext, ← h, hγ0]) (fun hlt ↦ ite_eq_right (not_le_of_gt hlt))
  have hγ_ext_cont : Continuous γ_ext := by
    rw [← continuousOn_univ, show (Set.univ : Set ℝ) = Set.Iic t₀ ∪ Set.Ici t₀ by ext s; simp]
    exact ContinuousOn.union_of_isClosed (continuousOn_const.congr fun s hs ↦ ite_eq_left hs)
      (hγ_sol.1.congr fun s hs ↦ hγ_ext_ge s hs) isClosed_Iic isClosed_Ici
  let w : ℝ → ℝ := fun s ↦ g s (γ_ext s)
  have hw_cont : Continuous w := hg_cont.comp (continuous_id.prodMk hγ_ext_cont)
  let x : ℝ → ℝ := fun u ↦ x₀ + ∫ s in t₀..u, w s
  have hx_eq_γ : ∀ u ≥ t₀, x u = γ u := fun u hu ↦ by
    rcases hu.eq_or_lt with rfl | hlt
    · simp [x, hγ0]
    · obtain ⟨v, _, hrep, hae⟩ := hγ_sol.2 u hlt
      have hint : ∫ s in t₀..u, v s = ∫ s in t₀..u, w s := by
        refine intervalIntegral.integral_congr_ae ?_
        filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hae] with s hs hsmem
        rw [uIoc_of_le hlt.le] at hsmem
        rw [mem_singleton_iff.mp (hs ⟨hsmem.1.le, hsmem.2⟩)]; dsimp only [w]
        rw [hγ_ext_ge s hsmem.1.le]
      rw [hrep u ⟨hlt.le, le_rfl⟩, hγ0, hint]
  have hx_sol : IsNonautDiffInclusionSolFrom (fun t z ↦ {g t z}) t₀ x := by
    refine ⟨hγ_sol.1.congr fun u hu ↦ hx_eq_γ u hu, fun T hT ↦ ?_⟩
    obtain ⟨v, hv, hrep, hae⟩ := hγ_sol.2 T hT
    refine ⟨v, hv, fun u hu ↦ by rw [hx_eq_γ u hu.1, hx_eq_γ t₀ le_rfl]; exact hrep u hu, ?_⟩
    filter_upwards [hae, ae_restrict_mem measurableSet_Icc] with u hu humem
    rwa [hx_eq_γ u humem.1]
  have hx_deriv : ∀ t ≥ t₀, HasDerivAt x (g t (x t)) t := fun t ht ↦ by
    have h1 := (integral_hasDerivAt_right (hw_cont.intervalIntegrable t₀ t)
      (hw_cont.stronglyMeasurableAtFilter volume (𝓝 t)) hw_cont.continuousAt).const_add x₀
    have hw_eq : w t = g t (x t) := by dsimp only [w]; rw [hγ_ext_ge t ht, hx_eq_γ t ht]
    rwa [hw_eq] at h1
  refine ⟨x, by simp [x], hx_sol, hx_deriv, fun t ht ↦ ?_,
    tendsto_zero_of_scalar_guidingSgn_ode (fun t _ ↦ (hδ_pos t).le) hδ_lim hμ_bdd hL hx_sol⟩
  rw [(hx_deriv t ht).deriv]; exact hg_bdd t ht (x t)

/-- For the chattering-free `guidingSgn` ordinary differential equation
`ẋ(t) = 3 sin(x(t)) - 4 guidingSgn(t ↦ exp(-0.5 * t), 1, 3, t, x(t))` with initial value
`x(0) = 1 / 10`, there exists a global $C^1$ trajectory `x : ℝ → ℝ` on `[0, ∞)` with `x 0 = 1 / 10`,
satisfying `HasDerivAt x (3 * sin(x t) - 4 * guidingSgn ... t (x t)) t` and `|deriv x t| ≤ 7` for
every `t ≥ 0` (including on `Set.Ioi 0`), and converging asymptotically to `0` as `t → +∞`. -/
theorem exists_example1_guidingSgn_ode_sol :
    let δ : ℝ → ℝ := fun t ↦ Real.exp (-0.5 * t)
    ∃ x : ℝ → ℝ, x 0 = 1 / 10 ∧
      IsNonautDiffInclusionSolFrom
        (fun t z ↦ {3 * Real.sin z - 4 * guidingSgn δ 1 3 t z}) 0 x ∧
      (∀ t ≥ 0, HasDerivAt x (3 * Real.sin (x t) - 4 * guidingSgn δ 1 3 t (x t)) t) ∧
      (∀ t ≥ 0, |deriv x t| ≤ 7) ∧
      Tendsto x atTop (𝓝 0) := by
  dsimp only
  set δ : ℝ → ℝ := fun t ↦ Real.exp (-0.5 * t)
  have hδ_eq : δ = expGuidingFun 0.5 0 := by ext t; simp [δ, expGuidingFun_def]
  have hδ_cont : Continuous δ := hδ_eq ▸ continuous_expGuidingFun 0.5 0
  have hδ_pos : ∀ t, 0 < δ t := fun t ↦ hδ_eq ▸ expGuidingFun_pos 0.5 0 t
  have hδ_lim : Tendsto δ atTop (𝓝 0) :=
    hδ_eq ▸ tendsto_expGuidingFun_atTop_zero (by norm_num : (0 : ℝ) < 0.5) 0
  have hμ_cont : Continuous (fun p : ℝ × ℝ ↦ 3 * Real.sin p.2) :=
    continuous_const.mul (Real.continuous_sin.comp continuous_snd)
  have hμ_bdd : ∀ t ≥ (0 : ℝ), ∀ z : ℝ, |3 * Real.sin z| ≤ 3 := fun _ _ z ↦ by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)]; nlinarith [Real.abs_sin_le_one z]
  obtain ⟨x, hx0, hx_sol, hx_deriv, hx_bdd, hx_lim⟩ :=
    exists_hasDerivAt_and_tendsto_zero_of_scalar_guidingSgn_ode
      (δ := δ) (μ := fun _ z ↦ 3 * Real.sin z) (M := 1) (N := 3) (L := 4) (μ₀ := 3) (t₀ := 0)
      zero_le_one (by norm_num) hδ_cont hδ_pos hδ_lim hμ_cont hμ_bdd (by norm_num) (1 / 10)
  exact ⟨x, hx0, hx_sol, hx_deriv, fun t ht ↦ (hx_bdd t ht).trans_eq (by norm_num), hx_lim⟩

end ScalarSlidingMode

section HilbertGuidingSgnODE

private noncomputable def hilbertDeadzoneSq {E : Type*} [NormedAddCommGroup E]
    (r : ℝ) (z : E) : ℝ := (max 0 (‖z‖ - r)) ^ 2

private noncomputable def hilbertDeadzoneGrad {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (r : ℝ) (z : E) : E :=
  if r < ‖z‖ then (2 * (‖z‖ - r) / ‖z‖) • z else 0

private lemma hasFDerivAt_hilbertDeadzoneSq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {r : ℝ} (hr : 0 < r) (z : E) :
    HasFDerivAt (hilbertDeadzoneSq r) (innerSL ℝ (hilbertDeadzoneGrad r z)) z := by
  rcases lt_trichotomy ‖z‖ r with hlt | heq | hgt
  · rw [hilbertDeadzoneGrad, ite_eq_right (not_lt.mpr hlt.le), map_zero]
    refine (hasFDerivAt_const (0 : ℝ) z).congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hlt] with w hw
    dsimp only [hilbertDeadzoneSq]
    rw [max_eq_left (sub_nonpos.mpr hw.le)]; norm_num
  · have hval : hilbertDeadzoneSq r z = 0 := by
      dsimp only [hilbertDeadzoneSq]; rw [heq, sub_self, max_self]; norm_num
    rw [hilbertDeadzoneGrad, ite_eq_right (not_lt.mpr heq.le), map_zero,
      hasFDerivAt_iff_isLittleO_nhds_zero]
    refine Asymptotics.isLittleO_iff.mpr fun ε hε ↦ ?_
    filter_upwards [Metric.ball_mem_nhds (0 : E) hε] with h hh
    rw [hval, sub_zero, zero_apply, sub_zero, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have hmax : max 0 (‖z + h‖ - r) ≤ ‖h‖ := by
      refine max_le (norm_nonneg h) ?_
      rw [← heq]
      exact (le_abs_self _).trans (by simpa using abs_norm_sub_norm_le (z + h) z)
    calc (max 0 (‖z + h‖ - r)) ^ 2 ≤ ‖h‖ ^ 2 := pow_le_pow_left₀ (le_max_left _ _) hmax 2
      _ = ‖h‖ * ‖h‖ := sq ‖h‖
      _ ≤ ε * ‖h‖ := mul_le_mul_of_nonneg_right (mem_ball_zero_iff.mp hh).le (norm_nonneg h)
  · have hgrad : hilbertDeadzoneGrad r z = (2 * (‖z‖ - r) / ‖z‖) • z := ite_eq_left hgt
    have hz_pos : 0 < ‖z‖ := hr.trans hgt
    have hnorm : HasFDerivAt (fun w : E ↦ ‖w‖) (‖z‖⁻¹ • innerSL ℝ z) z :=
      TauCeti.hasFDerivAt_norm_of_ne (norm_ne_zero_iff.mp hz_pos.ne')
    have hsq : HasFDerivAt (fun w : E ↦ (‖w‖ - r) ^ 2)
        (innerSL ℝ (hilbertDeadzoneGrad r z)) z := by
      refine ((hnorm.sub_const r).pow 2).congr_fderiv ?_
      rw [hgrad]; ext v
      simp only [Nat.reduceSub, pow_one, smul_apply, innerSL_apply_apply,
        real_inner_smul_left, smul_eq_mul]
      ring
    refine hsq.congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hgt] with w hw
    dsimp only [hilbertDeadzoneSq]
    rw [max_eq_right (sub_nonneg.mpr hw.le)]

private lemma continuous_hilbertDeadzoneGrad {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {r : ℝ} (hr : 0 < r) :
    Continuous (hilbertDeadzoneGrad (E := E) r) := by
  let g : E → E := fun z ↦ (2 * max 0 (‖z‖ - r) / ‖z‖) • z
  have hg_cont : ContinuousOn g {z : E | 0 < ‖z‖} :=
    ((continuous_const.mul (continuous_const.max
      (continuous_norm.sub continuous_const))).continuousOn.div continuous_norm.continuousOn
      fun _ hz ↦ (Set.mem_ofPred_eq.mp hz).ne').smul continuous_id.continuousOn
  have hg_eq : ∀ z, 0 < ‖z‖ → hilbertDeadzoneGrad r z = g z := fun z _ ↦ by
    dsimp only [hilbertDeadzoneGrad, g]
    split_ifs with hgt
    · rw [max_eq_right (sub_nonneg.mpr hgt.le)]
    · rw [max_eq_left (sub_nonpos.mpr (not_lt.mp hgt)), mul_zero, zero_div, zero_smul]
  have huniv : {z : E | ‖z‖ < r} ∪ {z : E | 0 < ‖z‖} = Set.univ := by
    ext z; simp only [mem_union, Set.mem_ofPred_eq, mem_univ, iff_true]
    rcases eq_or_lt_of_le (norm_nonneg z) with h0 | hpos
    · left; linarith [hr]
    · exact Or.inr hpos
  rw [← continuousOn_univ, ← huniv]
  exact ContinuousOn.union_of_isOpen
    (continuousOn_const.congr fun z hz ↦ ite_eq_right (not_lt.mpr (Set.mem_ofPred_eq.mp hz).le))
    (hg_cont.congr hg_eq) (isOpen_lt continuous_norm continuous_const)
    (isOpen_lt continuous_const continuous_norm)

private lemma contDiff_hilbertDeadzoneSq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {r : ℝ} (hr : 0 < r) :
    ContDiff ℝ 1 (hilbertDeadzoneSq (E := E) r) := by
  rw [contDiff_one_iff_fderiv]
  refine ⟨fun z ↦ (hasFDerivAt_hilbertDeadzoneSq hr z).differentiableAt, ?_⟩
  rw [show fderiv ℝ (hilbertDeadzoneSq (E := E) r) =
      fun z ↦ innerSL ℝ (hilbertDeadzoneGrad r z) from
    funext fun z ↦ (hasFDerivAt_hilbertDeadzoneSq hr z).fderiv]
  exact (innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ).continuous.comp (continuous_hilbertDeadzoneGrad hr)

private lemma norm_le_of_hilbert_guidingSgn_ode_of_delta_le
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {δ : ℝ → ℝ} {μ : ℝ → E → E} {M N L μ₀ t₁ r : ℝ} {x : ℝ → E}
    (hr : 0 < r) (hδ : ∀ s ≥ t₁, 0 ≤ δ s ∧ δ s ≤ r)
    (hμ : ∀ s ≥ t₁, ∀ z, ‖μ s z‖ ≤ μ₀) (hL : μ₀ < L)
    (hx : IsNonautDiffInclusionSolFrom (fun t z ↦ {μ t z - L • guidingSgn δ M N t z}) t₁ x)
    {t : ℝ} (ht : t₁ + max 0 (‖x t₁‖ - r) / (L - μ₀) ≤ t) :
    ‖x t‖ ≤ r := by
  let W : ℝ → ℝ := fun s ↦ hilbertDeadzoneSq r (x s)
  have hΦ_cd : ContDiff ℝ 1 (hilbertDeadzoneSq (E := E) r) := contDiff_hilbertDeadzoneSq hr
  have hW_nn : ∀ s ≥ t₁, 0 ≤ W s := fun s _ ↦ sq_nonneg _
  have hW_ac_and_deriv : (∀ T > t₁, IsAbsolutelyContinuousOn W t₁ T) ∧
      ∀ T > t₁, ∀ᵐ s ∂(volume.restrict (Set.Icc t₁ T)),
        deriv W s ≤ -(2 * (L - μ₀)) * Real.sqrt (W s) := by
    refine ⟨fun T hT ↦ ?_, fun T hT ↦ ?_⟩
    · obtain ⟨v, hv, hrep, _⟩ := hx.2 T hT
      have hx_aci := (absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
        hT.le ((intervalIntegrable_iff_integrableOn_Icc_of_le hT.le).mp hv)).mpr hrep
      have hW_aci : AbsolutelyContinuousOnInterval W t₁ T :=
        hx_aci.1.comp_of_contDiffAt (φ := hilbertDeadzoneSq r) fun _ _ ↦ hΦ_cd.contDiffAt
      refine ⟨deriv W, hW_aci.intervalIntegrable_deriv, fun s hs ↦ ?_⟩
      have hsub : Set.uIcc t₁ s ⊆ Set.uIcc t₁ T :=
        Set.uIcc_subset_uIcc left_mem_uIcc (by rwa [uIcc_of_le hT.le])
      linarith [(hW_aci.mono hsub).integral_deriv_eq_sub]
    · obtain ⟨v, hv, hrep, hae_mem⟩ := hx.2 T hT
      filter_upwards [IsAbsolutelyContinuousOn.ae_hasDerivAt hT.le hv hrep, hae_mem,
        ae_restrict_mem measurableSet_Icc] with s hds hmem hsmem
      rw [mem_singleton_iff] at hmem
      have hcomp : HasDerivAt W (inner ℝ (hilbertDeadzoneGrad r (x s)) (v s)) s :=
        (hasFDerivAt_hilbertDeadzoneSq hr (x s)).comp_hasDerivAt s hds
      rw [hcomp.deriv, hmem]; dsimp only [W, hilbertDeadzoneSq, hilbertDeadzoneGrad]
      rw [Real.sqrt_sq (le_max_left 0 (‖x s‖ - r))]
      rcases le_or_gt ‖x s‖ r with hle | hgt
      · rw [ite_eq_right (not_lt.mpr hle), max_eq_left (sub_nonpos.mpr hle),
          inner_zero_left, mul_zero]
      · rw [ite_eq_left hgt, max_eq_right (sub_nonneg.mpr hgt.le)]
        obtain ⟨hδ0, hδr⟩ := hδ s hsmem.1
        have hnx_pos : 0 < ‖x s‖ := hr.trans hgt
        have hnx_ne : ‖x s‖ ≠ 0 := hnx_pos.ne'
        rw [guidingSgn_of_pos_lt_norm hδ0 (hδr.trans_lt hgt), real_inner_smul_left,
          inner_sub_right, real_inner_smul_right, real_inner_smul_right,
          real_inner_self_eq_norm_sq, sq, ← mul_assoc ‖x s‖⁻¹, inv_mul_cancel₀ hnx_ne, one_mul]
        have hcs : inner ℝ (x s) (μ s (x s)) ≤ ‖x s‖ * μ₀ :=
          (real_inner_le_norm (x s) (μ s (x s))).trans
            (mul_le_mul_of_nonneg_left (hμ s hsmem.1 (x s)) (norm_nonneg _))
        have hcoef_pos : 0 < 2 * (‖x s‖ - r) / ‖x s‖ := div_pos (by linarith) hnx_pos
        have hinner_le : inner ℝ (x s) (μ s (x s)) - L * ‖x s‖ ≤ -(L - μ₀) * ‖x s‖ := by linarith
        have hmul := mul_le_mul_of_nonneg_left hinner_le hcoef_pos.le
        have hsimp : (2 * (‖x s‖ - r) / ‖x s‖) * (-(L - μ₀) * ‖x s‖) =
            -(2 * (L - μ₀)) * (‖x s‖ - r) := by
          field_simp [hnx_ne]
        linarith
  have htime : t₁ + 2 * Real.sqrt (W t₁) / (2 * (L - μ₀)) ≤ t := by
    dsimp only [W, hilbertDeadzoneSq]
    rwa [Real.sqrt_sq (le_max_left 0 (‖x t₁‖ - r)),
      mul_div_mul_left _ _ (two_ne_zero : (2 : ℝ) ≠ 0)]
  have hWt0 : W t = 0 :=
    eq_zero_of_ge_settling_time (by linarith) hW_nn hW_ac_and_deriv.1 hW_ac_and_deriv.2 htime
  have hmax0 : max 0 (‖x t‖ - r) = 0 := sq_eq_zero_iff.mp hWt0
  linarith [le_max_right 0 (‖x t‖ - r)]

/-- **Asymptotic convergence of the chattering-removed Hilbert-space `guidingSgn` ODE:** on any
complete real inner product space `E`, if `0 ≤ δ t` for all `t ≥ t₀`, `δ t → 0` as `t → +∞`, and
`‖μ t z‖ ≤ μ₀ < L` for all `t ≥ t₀`, then every global solution `x : ℝ → E` on `[t₀, ∞)` of
`ẋ(t) = μ(t, x(t)) - L • guidingSgn(δ, M, N, t, x(t))` converges to `0` as `t → +∞`. -/
theorem tendsto_zero_of_hilbert_guidingSgn_ode
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {δ : ℝ → ℝ} {μ : ℝ → E → E} {M N L μ₀ t₀ : ℝ} {x : ℝ → E}
    (hδ_nonneg : ∀ t ≥ t₀, 0 ≤ δ t) (hδ_lim : Tendsto δ atTop (𝓝 0))
    (hμ : ∀ t ≥ t₀, ∀ z, ‖μ t z‖ ≤ μ₀) (hL : μ₀ < L)
    (hx : IsNonautDiffInclusionSolFrom (fun t z ↦ {μ t z - L • guidingSgn δ M N t z}) t₀ x) :
    Tendsto x atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  let r : ℝ := ε / 2
  have hr : 0 < r := half_pos hε
  obtain ⟨T₀, hT₀⟩ := eventually_atTop.mp (hδ_lim.eventually (gt_mem_nhds hr))
  let t₁ : ℝ := max t₀ T₀
  have ht₀_le : t₀ ≤ t₁ := le_max_left _ _
  have hx_from_t₁ : IsNonautDiffInclusionSolFrom
      (fun t z ↦ {μ t z - L • guidingSgn δ M N t z}) t₁ x :=
    ⟨hx.1.mono (Set.Ici_subset_Ici.mpr ht₀_le),
      fun T hT ↦ (hx.2 T (ht₀_le.trans_lt hT)).mono ht₀_le hT.le le_rfl⟩
  refine ⟨t₁ + max 0 (‖x t₁‖ - r) / (L - μ₀), fun t ht ↦ ?_⟩
  have hnorm : ‖x t‖ ≤ r :=
    norm_le_of_hilbert_guidingSgn_ode_of_delta_le hr
      (fun s hs ↦ ⟨hδ_nonneg s (ht₀_le.trans hs), (hT₀ s ((le_max_right t₀ T₀).trans hs)).le⟩)
      (fun s hs z ↦ hμ s (ht₀_le.trans hs) z) hL hx_from_t₁ ht
  rw [dist_zero_right]
  exact hnorm.trans_lt (half_lt_self hε)

/-- **Three-dimensional Example 1 (`arXiv:2303.18052v2`, Section 6, Example 1):** for
`μ(t) = (3, 2, -1)ᵀ cos t`, `L = 40`, and any vanishing nonnegative guiding function `δ(t) → 0`,
every global trajectory on `[0, ∞)` of `ẋ(t) = μ(t) - 40 • guidingSgn(δ, 1, 3, t, x(t))` in
`EuclideanSpace ℝ (Fin 3)` converges to `0` as `t → +∞`. -/
theorem tendsto_zero_example1_dim3_guidingSgn_ode {δ : ℝ → ℝ}
    {x : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hδ_nonneg : ∀ t ≥ (0 : ℝ), 0 ≤ δ t) (hδ_lim : Tendsto δ atTop (𝓝 0))
    (hx : IsNonautDiffInclusionSolFrom
      (fun t z ↦ {WithLp.toLp 2 ![3 * Real.cos t, 2 * Real.cos t, -Real.cos t] -
        (40 : ℝ) • guidingSgn δ 1 3 t z}) 0 x) :
    Tendsto x atTop (𝓝 0) := by
  have hμ : ∀ t ≥ (0 : ℝ), ∀ _z : EuclideanSpace ℝ (Fin 3),
      ‖(WithLp.toLp 2 ![3 * Real.cos t, 2 * Real.cos t, -Real.cos t] :
        EuclideanSpace ℝ (Fin 3))‖ ≤ 4 := fun t _ _ ↦ by
    have hsq : ‖(WithLp.toLp 2 ![3 * Real.cos t, 2 * Real.cos t, -Real.cos t] :
        EuclideanSpace ℝ (Fin 3))‖ ^ 2 ≤ 4 ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, Real.norm_eq_abs, sq_abs]
      have hcos : (Real.cos t) ^ 2 ≤ 1 := by
        nlinarith [Real.abs_cos_le_one t, abs_nonneg (Real.cos t), sq_abs (Real.cos t)]
      nlinarith
    nlinarith [norm_nonneg (WithLp.toLp 2 ![3 * Real.cos t, 2 * Real.cos t, -Real.cos t] :
      EuclideanSpace ℝ (Fin 3))]
  exact tendsto_zero_of_hilbert_guidingSgn_ode hδ_nonneg hδ_lim hμ (by norm_num) hx

end HilbertGuidingSgnODE

end Papers.arxiv_2303_18052
