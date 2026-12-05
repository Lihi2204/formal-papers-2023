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

public import PaperLib.Analysis.PDE.CharacteristicTransport
public import Papers.arxiv_2304_09418.TransportDuality

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Topology.Order.DenselyOrdered

/-!
# Discontinuous Traveling Wave Benchmark, Multi-Stage Time-Slicing, and Dual Gauge Jumps

This module formalizes the discontinuous traveling wave benchmark, multi-stage time-slicing
concatenation semigroup for one-dimensional linear transport, ten-stage benchmark specialization,
and stage-interface dual gauge discontinuity under dual-to-primal (DtP) consistency in Lean under
standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2304.09418».discontinuousWaveIC`,
  `Papers.«arxiv-2304.09418».discontinuousWaveInflow`,
  `Papers.«arxiv-2304.09418».discontinuousWaveExact`,
  `Papers.«arxiv-2304.09418».discontinuousWaveExact_eq_linearTransportSol`,
  `Papers.«arxiv-2304.09418».discontinuousWaveExact_pde_left`,
  `Papers.«arxiv-2304.09418».discontinuousWaveExact_pde_right`,
  `Papers.«arxiv-2304.09418».isPrimalTransportSolution_discontinuousWaveExact_left`:
  piecewise constant initial profile $u_0(x)$ jumping from $2$ to $4$ at $x = 1/5$, inflow trace
  $u_l(t) = 2$, exact traveling step solution $u(x, t)$, global identity with canonical
  `TauCeti.PDE.linearTransportSol`, persistent characteristic jump, and classical transport PDE
  away from $x = 1/5 + t/4$.
- `Papers.«arxiv-2304.09418».discontinuousWaveDual`,
  `Papers.«arxiv-2304.09418».transportDtP_discontinuousWaveDual_of_ne`,
  `Papers.«arxiv-2304.09418».transportDtP_discontinuousWaveDual_top_left`,
  `Papers.«arxiv-2304.09418».transportDtP_discontinuousWaveDual_top_right`,
  `Papers.«arxiv-2304.09418».transportDtP_discontinuousWaveDual_right_left`,
  `Papers.«arxiv-2304.09418».transportDtP_discontinuousWaveDual_right_right`,
  `Papers.«arxiv-2304.09418».continuousAt_uncurry_discontinuousWaveDual`,
  `Papers.«arxiv-2304.09418».discontinuousWaveDual_shock_jump`:
  backward-characteristic dual field with homogeneous terminal/outflow conditions, DtP recovery on
  all four smooth open subregions, continuity away from the forward shock, and explicit jump
  $-(T - t) \cdot 2$ across $x = 1/5 + t/4$ when $T < 36/5$.
- `Papers.«arxiv-2304.09418».stageStartTime`, `Papers.«arxiv-2304.09418».totalSlicedTime`,
  `Papers.«arxiv-2304.09418».stageTransportInit`, `Papers.«arxiv-2304.09418».stageTransportSol`,
  `Papers.«arxiv-2304.09418».stageTransportSol_interface_of_pos`,
  `Papers.«arxiv-2304.09418».stageTransportSol_eq_global`,
  `Papers.«arxiv-2304.09418».tenStage_discontinuousWave_eq_exact`:
  variable-step multi-stage time-slicing semigroup on `TauCeti.PDE.linearTransportSol`, primal
  interface continuity, global concatenation identity, and ten-stage benchmark ($T_e^{(s)} = 1/2$,
  $T = 5$).
- `Papers.«arxiv-2304.09418».characteristicDualTransport_stage_gauge_jump`,
  `Papers.«arxiv-2304.09418».discontinuousWaveStageDual`,
  `Papers.«arxiv-2304.09418».transportDtP_discontinuousWaveStageDual_of_ne`,
  `Papers.«arxiv-2304.09418».stageInterface_dual_gauge_jump`:
  general and concrete stage-interface dual gauge jump $\lambda^{(s)}(x, 0) \ne
  \lambda^{(s-1)}(x, T_e^{(s-1)})$ coexisting with exact DtP primal consistency across stages.

## Source correspondence

- Section 3 (lines 250–253): backward-characteristic dual fields carrying discontinuities across
  characteristics when primal data is discontinuous.
- Section 5 preamble (lines 375–377): multi-stage time-slicing with extended stage horizons
  $T^{(s)} > T_e^{(s)}$ and retention up to $T_e^{(s)}$.
- Subsection 5.2.1 (`\label{eq:wave_p1_exact}`, lines 734–840): discontinuous traveling wave
  benchmark ($c = 1/4$, $L = 2$), ten-stage time-slicing ($T^{(s)} = 11/20$, $T_e^{(s)} = 1/2$,
  $T = 5$), and stage-interface dual gauge jump under many-to-one DtP equivalence.

## Formalization notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2304_09418

open Filter Topology

private lemma differentiableAt_zero_fn (x : ℝ) : DifferentiableAt ℝ (0 : ℝ → ℝ) x := by
  rw [Pi.zero_def]; exact differentiableAt_const 0

/-! ### Discontinuous Traveling Wave & Backward-Characteristic Dual -/

/-- Piecewise constant initial profile $u_0(x) = 2$ for $x < 1/5$ and $u_0(x) = 4$ for
$x \ge 1/5$ on $[0, 2]$ with wave speed $c = 1/4$. -/
def discontinuousWaveIC (x : ℝ) : ℝ := if x < 1 / 5 then 2 else 4

/-- Definitional unfolding of `discontinuousWaveIC`. -/
theorem discontinuousWaveIC_def (x : ℝ) :
    discontinuousWaveIC x = if x < 1 / 5 then 2 else 4 := by rfl

/-- Left branch of `discontinuousWaveIC`: $u_0(x) = 2$ for $x < 1/5$. -/
@[grind =]
theorem discontinuousWaveIC_of_lt {x : ℝ} (hx : x < 1 / 5) : discontinuousWaveIC x = 2 := by
  rw [discontinuousWaveIC_def, ite_eq_left_iff.mpr fun h ↦ absurd hx h]

/-- Right closed branch of `discontinuousWaveIC`: $u_0(x) = 4$ for $1/5 \le x$. -/
@[grind =]
theorem discontinuousWaveIC_of_ge {x : ℝ} (hx : 1 / 5 ≤ x) : discontinuousWaveIC x = 4 := by
  rw [discontinuousWaveIC_def, ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hx)]

/-- Right strict branch of `discontinuousWaveIC`: $u_0(x) = 4$ for $1/5 < x$. -/
theorem discontinuousWaveIC_of_gt {x : ℝ} (hx : 1 / 5 < x) : discontinuousWaveIC x = 4 :=
  discontinuousWaveIC_of_ge hx.le

/-- Away from the jump point $x = 1/5$, `discontinuousWaveIC` has zero derivative. -/
theorem hasDerivAt_discontinuousWaveIC {x : ℝ} (hx : x ≠ 1 / 5) :
    HasDerivAt discontinuousWaveIC 0 x := by
  rcases lt_or_gt_of_ne hx with hlt | hgt
  · refine (hasDerivAt_const x (2 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_lt continuous_id continuous_const).mem_nhds hlt] with y hy
      using discontinuousWaveIC_of_lt hy
  · refine (hasDerivAt_const x (4 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_lt continuous_const continuous_id).mem_nhds hgt] with y hy
      using discontinuousWaveIC_of_gt hy

/-- Differentiability of `discontinuousWaveIC` at every point $x \ne 1/5$. -/
theorem differentiableAt_discontinuousWaveIC {x : ℝ} (hx : x ≠ 1 / 5) :
    DifferentiableAt ℝ discontinuousWaveIC x :=
  (hasDerivAt_discontinuousWaveIC hx).differentiableAt

/-- Left-hand limit $\lim_{x \to (1/5)^-} u_0(x) = 2$ at $x = 1/5$. -/
theorem tendsto_discontinuousWaveIC_left :
    Tendsto discontinuousWaveIC (𝓝[<] (1 / 5)) (𝓝 2) :=
  tendsto_const_nhds.congr' <| by
    filter_upwards [self_mem_nhdsWithin] with x hx using (discontinuousWaveIC_of_lt hx).symm

/-- Right-hand limit $\lim_{x \to (1/5)^+} u_0(x) = 4$ at $x = 1/5$. -/
theorem tendsto_discontinuousWaveIC_right :
    Tendsto discontinuousWaveIC (𝓝[>] (1 / 5)) (𝓝 4) :=
  tendsto_const_nhds.congr' <| by
    filter_upwards [self_mem_nhdsWithin] with x hx using (discontinuousWaveIC_of_gt hx).symm

/-- Symmetric jump $u_0(1/5 + \delta) - u_0(1/5 - \delta) = 2$ across $x = 1/5$ for $\delta > 0$. -/
theorem discontinuousWaveIC_jump {δ : ℝ} (hδ : 0 < δ) :
    discontinuousWaveIC (1 / 5 + δ) - discontinuousWaveIC (1 / 5 - δ) = 2 := by
  rw [discontinuousWaveIC_of_gt (by linarith), discontinuousWaveIC_of_lt (by linarith)]; norm_num

/-- `discontinuousWaveIC` is discontinuous at $x = 1/5$. -/
theorem not_continuousAt_discontinuousWaveIC :
    ¬ ContinuousAt discontinuousWaveIC (1 / 5) := fun hc ↦ by
  have hl := tendsto_nhds_unique tendsto_discontinuousWaveIC_left (hc.mono_left nhdsWithin_le_nhds)
  have hr := tendsto_nhds_unique tendsto_discontinuousWaveIC_right (hc.mono_left nhdsWithin_le_nhds)
  linarith

/-- Constant left inflow boundary datum $u_l(t) = 2$ at $x = 0$. -/
def discontinuousWaveInflow : ℝ → ℝ := fun _ ↦ 2

/-- Definitional unfolding of `discontinuousWaveInflow`. -/
theorem discontinuousWaveInflow_def : discontinuousWaveInflow = fun _ ↦ 2 := by rfl

/-- Pointwise evaluation of `discontinuousWaveInflow`. -/
@[simp, grind =]
theorem discontinuousWaveInflow_apply (t : ℝ) : discontinuousWaveInflow t = 2 := by rfl

/-- Exact discontinuous traveling wave solution $u(x, t) = 2$ for $x < 1/5 + t/4$ and
$u(x, t) = 4$ for $x \ge 1/5 + t/4$. -/
def discontinuousWaveExact (x t : ℝ) : ℝ := if x < 1 / 5 + (1 / 4) * t then 2 else 4

/-- Definitional unfolding of `discontinuousWaveExact`. -/
theorem discontinuousWaveExact_def (x t : ℝ) :
    discontinuousWaveExact x t = if x < 1 / 5 + (1 / 4) * t then 2 else 4 := by rfl

/-- Value of `discontinuousWaveExact` strictly to the left of $x = 1/5 + t/4$. -/
@[grind =]
theorem discontinuousWaveExact_of_lt {x t : ℝ} (h : x < 1 / 5 + (1 / 4) * t) :
    discontinuousWaveExact x t = 2 := by
  rw [discontinuousWaveExact_def, ite_eq_left_iff.mpr fun h' ↦ absurd h h']

/-- Value of `discontinuousWaveExact` on and to the right of $x = 1/5 + t/4$. -/
@[grind =]
theorem discontinuousWaveExact_of_ge {x t : ℝ} (h : 1 / 5 + (1 / 4) * t ≤ x) :
    discontinuousWaveExact x t = 4 := by
  rw [discontinuousWaveExact_def, ite_eq_right_iff.mpr fun h' ↦ absurd h' (not_lt.mpr h)]

/-- Value of `discontinuousWaveExact` strictly to the right of $x = 1/5 + t/4$. -/
theorem discontinuousWaveExact_of_gt {x t : ℝ} (h : 1 / 5 + (1 / 4) * t < x) :
    discontinuousWaveExact x t = 4 :=
  discontinuousWaveExact_of_ge h.le

/-- Traveling-wave shift identity $u(x, t) = u_0(x - t/4)$ for all $(x, t) \in \mathbb{R}^2$. -/
theorem discontinuousWaveExact_eq_ic_sub (x t : ℝ) :
    discontinuousWaveExact x t = discontinuousWaveIC (x - (1 / 4) * t) := by
  by_cases h : x < 1 / 5 + (1 / 4) * t
  · rw [discontinuousWaveExact_of_lt h, discontinuousWaveIC_of_lt (by linarith)]
  · rw [discontinuousWaveExact_of_ge (not_lt.mp h),
      discontinuousWaveIC_of_ge (by linarith [not_lt.mp h])]

/-- Initial trace $u(x, 0) = u_0(x)$ of `discontinuousWaveExact` at $t = 0$. -/
@[simp, grind =]
theorem discontinuousWaveExact_zero (x : ℝ) :
    discontinuousWaveExact x 0 = discontinuousWaveIC x := by
  rw [discontinuousWaveExact_eq_ic_sub, mul_zero, sub_zero]

/-- Inflow boundary trace $u(0, t) = u_l(t) = 2$ at $x = 0$ for every $t \ge 0$. -/
theorem discontinuousWaveExact_inflow {t : ℝ} (ht : 0 ≤ t) :
    discontinuousWaveExact 0 t = discontinuousWaveInflow t := by
  rw [discontinuousWaveExact_of_lt (by linarith), discontinuousWaveInflow_apply]

/-- Spatial left limit $\lim_{x \to (1/5 + t/4)^-} u(x, t) = 2$ across the characteristic shock. -/
theorem tendsto_discontinuousWaveExact_left (t : ℝ) :
    Tendsto (fun x ↦ discontinuousWaveExact x t) (𝓝[<] (1 / 5 + (1 / 4) * t)) (𝓝 2) :=
  tendsto_const_nhds.congr' <| by
    filter_upwards [self_mem_nhdsWithin] with x hx using (discontinuousWaveExact_of_lt hx).symm

/-- Spatial right limit $\lim_{x \to (1/5 + t/4)^+} u(x, t) = 4$ across the characteristic shock. -/
theorem tendsto_discontinuousWaveExact_right (t : ℝ) :
    Tendsto (fun x ↦ discontinuousWaveExact x t) (𝓝[>] (1 / 5 + (1 / 4) * t)) (𝓝 4) :=
  tendsto_const_nhds.congr' <| by
    filter_upwards [self_mem_nhdsWithin] with x hx using (discontinuousWaveExact_of_gt hx).symm

/-- Persistent spatial jump $u(1/5 + t/4 + \delta, t) - u(1/5 + t/4 - \delta, t) = 2$ across
$x = 1/5 + t/4$ for all $t \in \mathbb{R}$ and $\delta > 0$. -/
theorem discontinuousWaveExact_jump (t : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    discontinuousWaveExact (1 / 5 + (1 / 4) * t + δ) t -
      discontinuousWaveExact (1 / 5 + (1 / 4) * t - δ) t = 2 := by
  rw [discontinuousWaveExact_of_gt (by linarith), discontinuousWaveExact_of_lt (by linarith)]
  norm_num

/-- Global canonical-carrier bridge: `discontinuousWaveExact x t` coincides everywhere on
$\mathbb{R} \times \mathbb{R}$ with `TauCeti.PDE.linearTransportSol` for $(a, b, c) = (0, 2, 1/4)$,
initial datum `discontinuousWaveIC`, and inflow datum `discontinuousWaveInflow`. -/
theorem discontinuousWaveExact_eq_linearTransportSol (x t : ℝ) :
    discontinuousWaveExact x t =
      TauCeti.PDE.linearTransportSol 0 2 (1 / 4)
        discontinuousWaveIC discontinuousWaveInflow (t, x) := by
  have hc : (0 : ℝ) < 1 / 4 := by norm_num
  by_cases hx : 0 + (1 / 4 : ℝ) * t ≤ x
  · rw [TauCeti.PDE.linearTransportSol_init_pos hc hx, discontinuousWaveExact_eq_ic_sub]
  · rw [TauCeti.PDE.linearTransportSol_inflow_pos hc (not_le.mp hx),
      discontinuousWaveInflow_apply, discontinuousWaveExact_of_lt (by linarith)]

/-- Classical transport PDE satisfaction strictly to the left of the characteristic shock
($x < 1/5 + t/4$): $\partial_t u = 0$, $\partial_x u = 0$, and
$\partial_t u + \frac{1}{4} \partial_x u = 0$. -/
theorem discontinuousWaveExact_pde_left {x t : ℝ} (h : x < 1 / 5 + (1 / 4) * t) :
    partialT discontinuousWaveExact x t = 0 ∧
      partialX discontinuousWaveExact x t = 0 ∧
      partialT discontinuousWaveExact x t + (1 / 4) * partialX discontinuousWaveExact x t = 0 := by
  have hev_t : (fun t' ↦ discontinuousWaveExact x t') =ᶠ[𝓝 t] fun _ ↦ (2 : ℝ) := by
    have hopen : IsOpen {t' : ℝ | x < 1 / 5 + (1 / 4) * t'} :=
      isOpen_lt continuous_const (continuous_const.add (continuous_const.mul continuous_id))
    filter_upwards [hopen.mem_nhds h] with t' ht' using discontinuousWaveExact_of_lt ht'
  have hev_x : (fun x' ↦ discontinuousWaveExact x' t) =ᶠ[𝓝 x] fun _ ↦ (2 : ℝ) := by
    filter_upwards [(isOpen_lt continuous_id continuous_const).mem_nhds h] with x' hx'
      using discontinuousWaveExact_of_lt hx'
  have hdt := partialT_eq_of_hasDerivAt ((hasDerivAt_const t (2 : ℝ)).congr_of_eventuallyEq hev_t)
  have hdx := partialX_eq_of_hasDerivAt ((hasDerivAt_const x (2 : ℝ)).congr_of_eventuallyEq hev_x)
  exact ⟨hdt, hdx, by rw [hdt, hdx]; ring⟩

/-- Classical transport PDE satisfaction strictly to the right of the characteristic shock
($1/5 + t/4 < x$): $\partial_t u = 0$, $\partial_x u = 0$, and
$\partial_t u + \frac{1}{4} \partial_x u = 0$. -/
theorem discontinuousWaveExact_pde_right {x t : ℝ} (h : 1 / 5 + (1 / 4) * t < x) :
    partialT discontinuousWaveExact x t = 0 ∧
      partialX discontinuousWaveExact x t = 0 ∧
      partialT discontinuousWaveExact x t + (1 / 4) * partialX discontinuousWaveExact x t = 0 := by
  have hev_t : (fun t' ↦ discontinuousWaveExact x t') =ᶠ[𝓝 t] fun _ ↦ (4 : ℝ) := by
    have hopen : IsOpen {t' : ℝ | 1 / 5 + (1 / 4) * t' < x} :=
      isOpen_lt (continuous_const.add (continuous_const.mul continuous_id)) continuous_const
    filter_upwards [hopen.mem_nhds h] with t' ht' using discontinuousWaveExact_of_gt ht'
  have hev_x : (fun x' ↦ discontinuousWaveExact x' t) =ᶠ[𝓝 x] fun _ ↦ (4 : ℝ) := by
    filter_upwards [(isOpen_lt continuous_const continuous_id).mem_nhds h] with x' hx'
      using discontinuousWaveExact_of_gt hx'
  have hdt := partialT_eq_of_hasDerivAt ((hasDerivAt_const t (4 : ℝ)).congr_of_eventuallyEq hev_t)
  have hdx := partialX_eq_of_hasDerivAt ((hasDerivAt_const x (4 : ℝ)).congr_of_eventuallyEq hev_x)
  exact ⟨hdt, hdx, by rw [hdt, hdx]; ring⟩

/-- On the pre-shock spatial slab $(0, 1/5) \times (0, T)$, `discontinuousWaveExact` satisfies
`IsPrimalTransportSolution (1 / 4) (1 / 5) T` for every $T \in \mathbb{R}$. -/
theorem isPrimalTransportSolution_discontinuousWaveExact_left (T : ℝ) :
    IsPrimalTransportSolution (1 / 4) (1 / 5) T discontinuousWaveExact := by
  rw [isPrimalTransportSolution_iff]
  intro x hx t ht
  exact (discontinuousWaveExact_pde_left (by linarith [hx.2, ht.1])).2.2

/-- Explicit backward-characteristic dual field $\lambda(x, t)$ on $[0, 2] \times [0, T]$ for the
discontinuous wave with homogeneous terminal and outflow Dirichlet data
$\lambda_T = \lambda_r = 0$. -/
def discontinuousWaveDual (T x t : ℝ) : ℝ :=
  characteristicDualTransport (1 / 4) 2 T discontinuousWaveIC 0 0 x t

/-- Definitional unfolding of `discontinuousWaveDual` as a space-time field. -/
theorem discontinuousWaveDual_def (T : ℝ) :
    discontinuousWaveDual T = characteristicDualTransport (1 / 4) 2 T discontinuousWaveIC 0 0 := by
  rfl

/-- Pointwise evaluation of `discontinuousWaveDual`. -/
@[grind =]
theorem discontinuousWaveDual_apply (T x t : ℝ) :
    discontinuousWaveDual T x t =
      characteristicDualTransport (1 / 4) 2 T discontinuousWaveIC 0 0 x t := by rfl

/-- Homogeneous terminal trace $\lambda(x, T) = 0$ of `discontinuousWaveDual` for $x \le 2$. -/
theorem discontinuousWaveDual_terminal (T : ℝ) {x : ℝ} (hx : x ≤ 2) :
    discontinuousWaveDual T x T = 0 := by
  rw [discontinuousWaveDual_apply, characteristicDualTransport_terminal _ _ _ _ _ _ hx,
    Pi.zero_apply]

/-- Homogeneous outflow trace $\lambda(2, t) = 0$ of `discontinuousWaveDual` for $t \le T$. -/
theorem discontinuousWaveDual_outflow (T : ℝ) {t : ℝ} (ht : t ≤ T) :
    discontinuousWaveDual T 2 t = 0 := by
  rw [discontinuousWaveDual_apply,
    characteristicDualTransport_outflow (L := 2) (T := T) (by norm_num : (0 : ℝ) < 1 / 4)
      (by simp) ht, Pi.zero_apply]

/-- Evaluation of `discontinuousWaveDual` in the terminal-characteristic zone
$x + \frac{1}{4}(T - t) \le 2$: $\lambda(x, t) = -(T - t) u(x, t)$. -/
theorem discontinuousWaveDual_of_le {T x t : ℝ} (h : x + (1 / 4) * (T - t) ≤ 2) :
    discontinuousWaveDual T x t = -(T - t) * discontinuousWaveExact x t := by
  rw [discontinuousWaveDual_apply, characteristicDualTransport_def,
    ite_eq_left_iff.mpr fun h' ↦ absurd h h', Pi.zero_apply, zero_sub, neg_mul,
    discontinuousWaveExact_eq_ic_sub]

/-- Evaluation of `discontinuousWaveDual` in the outflow-characteristic zone
$2 < x + \frac{1}{4}(T - t)$: $\lambda(x, t) = -4 (2 - x) u(x, t)$. -/
theorem discontinuousWaveDual_of_gt {T x t : ℝ} (h : 2 < x + (1 / 4) * (T - t)) :
    discontinuousWaveDual T x t = -4 * (2 - x) * discontinuousWaveExact x t := by
  rw [discontinuousWaveDual_apply, characteristicDualTransport_def,
    ite_eq_right_iff.mpr fun h' ↦ absurd h' (not_le.mpr h), Pi.zero_apply, zero_sub,
    discontinuousWaveExact_eq_ic_sub]
  ring

/-- DtP recovery for `discontinuousWaveDual` in the open terminal-characteristic zone
$x + \frac{1}{4}(T - t) < 2$ away from $x - t/4 = 1/5$. -/
theorem transportDtP_discontinuousWaveDual_top {T x t : ℝ}
    (hshock : x - (1 / 4) * t ≠ 1 / 5) (htop : x + (1 / 4) * (T - t) < 2) :
    transportDtP (1 / 4) (discontinuousWaveDual T) x t = discontinuousWaveExact x t := by
  rw [discontinuousWaveDual_def, transportDtP_characteristicDualTransport_top htop
    (differentiableAt_discontinuousWaveIC hshock) (differentiableAt_zero_fn _),
    discontinuousWaveExact_eq_ic_sub]

/-- DtP recovery for `discontinuousWaveDual` in the open outflow-characteristic zone
$2 < x + \frac{1}{4}(T - t)$ away from $x - t/4 = 1/5$. -/
theorem transportDtP_discontinuousWaveDual_right {T x t : ℝ}
    (hshock : x - (1 / 4) * t ≠ 1 / 5) (hright : 2 < x + (1 / 4) * (T - t)) :
    transportDtP (1 / 4) (discontinuousWaveDual T) x t = discontinuousWaveExact x t := by
  rw [discontinuousWaveDual_def,
    transportDtP_characteristicDualTransport_right (by norm_num : (1 / 4 : ℝ) ≠ 0) hright
      (differentiableAt_discontinuousWaveIC hshock) (differentiableAt_zero_fn _),
    discontinuousWaveExact_eq_ic_sub]

/-- Unified DtP recovery for `discontinuousWaveDual` away from the forward shock $x - t/4 = 1/5$
and backward corner characteristic $x + \frac{1}{4}(T - t) = 2$. -/
theorem transportDtP_discontinuousWaveDual_of_ne {T x t : ℝ}
    (hshock : x - (1 / 4) * t ≠ 1 / 5) (hcorner : x + (1 / 4) * (T - t) ≠ 2) :
    transportDtP (1 / 4) (discontinuousWaveDual T) x t = discontinuousWaveExact x t := by
  rcases lt_or_gt_of_ne hcorner with htop | hright
  · exact transportDtP_discontinuousWaveDual_top hshock htop
  · exact transportDtP_discontinuousWaveDual_right hshock hright

/-- Subregion 1 DtP recovery (terminal zone, left of shock): `transportDtP` recovers $u = 2$. -/
theorem transportDtP_discontinuousWaveDual_top_left {T x t : ℝ}
    (hshock : x < 1 / 5 + (1 / 4) * t) (htop : x + (1 / 4) * (T - t) < 2) :
    transportDtP (1 / 4) (discontinuousWaveDual T) x t = discontinuousWaveExact x t ∧
      discontinuousWaveExact x t = 2 :=
  ⟨transportDtP_discontinuousWaveDual_top (by linarith) htop, discontinuousWaveExact_of_lt hshock⟩

/-- Subregion 2 DtP recovery (terminal zone, right of shock): `transportDtP` recovers $u = 4$. -/
theorem transportDtP_discontinuousWaveDual_top_right {T x t : ℝ}
    (hshock : 1 / 5 + (1 / 4) * t < x) (htop : x + (1 / 4) * (T - t) < 2) :
    transportDtP (1 / 4) (discontinuousWaveDual T) x t = discontinuousWaveExact x t ∧
      discontinuousWaveExact x t = 4 :=
  ⟨transportDtP_discontinuousWaveDual_top (by linarith) htop, discontinuousWaveExact_of_gt hshock⟩

/-- Subregion 3 DtP recovery (outflow zone, left of shock): `transportDtP` recovers $u = 2$. -/
theorem transportDtP_discontinuousWaveDual_right_left {T x t : ℝ}
    (hshock : x < 1 / 5 + (1 / 4) * t) (hright : 2 < x + (1 / 4) * (T - t)) :
    transportDtP (1 / 4) (discontinuousWaveDual T) x t = discontinuousWaveExact x t ∧
      discontinuousWaveExact x t = 2 :=
  ⟨transportDtP_discontinuousWaveDual_right (by linarith) hright,
    discontinuousWaveExact_of_lt hshock⟩

/-- Subregion 4 DtP recovery (outflow zone, right of shock): `transportDtP` recovers $u = 4$. -/
theorem transportDtP_discontinuousWaveDual_right_right {T x t : ℝ}
    (hshock : 1 / 5 + (1 / 4) * t < x) (hright : 2 < x + (1 / 4) * (T - t)) :
    transportDtP (1 / 4) (discontinuousWaveDual T) x t = discontinuousWaveExact x t ∧
      discontinuousWaveExact x t = 4 :=
  ⟨transportDtP_discontinuousWaveDual_right (by linarith) hright,
    discontinuousWaveExact_of_gt hshock⟩

/-- Joint space-time continuity of `Function.uncurry (discontinuousWaveDual T)` at every point
$(x, t)$ with $x - t/4 \ne 1/5$ (including across $x + \frac{1}{4}(T - t) = 2$). -/
theorem continuousAt_uncurry_discontinuousWaveDual {T x t : ℝ} (hne : x - (1 / 4) * t ≠ 1 / 5) :
    ContinuousAt (Function.uncurry (discontinuousWaveDual T)) (x, t) := by
  have hc : (1 / 4 : ℝ) ≠ 0 := by norm_num
  have h0cont : Continuous (0 : ℝ → ℝ) := by rw [Pi.zero_def]; exact continuous_const
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hglob : Continuous (Function.uncurry
        (characteristicDualTransport (1 / 4) 2 T (fun _ ↦ (2 : ℝ)) 0 0)) :=
      continuous_uncurry_characteristicDualTransport hc continuous_const h0cont h0cont (by simp)
    refine hglob.continuousAt.congr ?_
    have hopen : IsOpen {p : ℝ × ℝ | p.1 - (1 / 4) * p.2 < 1 / 5} :=
      isOpen_lt (continuous_fst.sub (continuous_const.mul continuous_snd)) continuous_const
    filter_upwards [hopen.mem_nhds hlt] with ⟨x', t'⟩ hp
    simp only [Function.uncurry_apply_pair, discontinuousWaveDual_apply,
      characteristicDualTransport_def, discontinuousWaveIC_of_lt hp]
  · have hglob : Continuous (Function.uncurry
        (characteristicDualTransport (1 / 4) 2 T (fun _ ↦ (4 : ℝ)) 0 0)) :=
      continuous_uncurry_characteristicDualTransport hc continuous_const h0cont h0cont (by simp)
    refine hglob.continuousAt.congr ?_
    have hopen : IsOpen {p : ℝ × ℝ | 1 / 5 < p.1 - (1 / 4) * p.2} :=
      isOpen_lt continuous_const (continuous_fst.sub (continuous_const.mul continuous_snd))
    filter_upwards [hopen.mem_nhds hgt] with ⟨x', t'⟩ hp
    simp only [Function.uncurry_apply_pair, discontinuousWaveDual_apply,
      characteristicDualTransport_def, discontinuousWaveIC_of_gt hp]

/-- Left spatial limit $\lim_{x \to (1/5 + t/4)^-} \lambda(x, t) = -(T - t) \cdot 2$ of
`discontinuousWaveDual` across the forward shock when $T < 36/5$. -/
theorem tendsto_discontinuousWaveDual_shock_left {T : ℝ} (hT : T < 36 / 5) (t : ℝ) :
    Tendsto (fun x ↦ discontinuousWaveDual T x t)
      (𝓝[<] (1 / 5 + (1 / 4) * t)) (𝓝 (-(T - t) * 2)) :=
  tendsto_const_nhds.congr' <| by
    filter_upwards [self_mem_nhdsWithin] with x (hx : x < 1 / 5 + (1 / 4) * t)
    rw [discontinuousWaveDual_of_le (by linarith), discontinuousWaveExact_of_lt hx]

/-- Right spatial limit $\lim_{x \to (1/5 + t/4)^+} \lambda(x, t) = -(T - t) \cdot 4$ of
`discontinuousWaveDual` across the forward shock when $T < 36/5$. -/
theorem tendsto_discontinuousWaveDual_shock_right {T : ℝ} (hT : T < 36 / 5) (t : ℝ) :
    Tendsto (fun x ↦ discontinuousWaveDual T x t)
      (𝓝[>] (1 / 5 + (1 / 4) * t)) (𝓝 (-(T - t) * 4)) := by
  refine tendsto_const_nhds.congr' ?_
  have hmem : (1 / 5 + (1 / 4) * t) + (1 / 4) * (T - t) < 2 := by linarith
  have htop_mem : {x : ℝ | x + (1 / 4) * (T - t) < 2} ∈ 𝓝[>] (1 / 5 + (1 / 4) * t) :=
    nhdsWithin_le_nhds ((isOpen_lt (continuous_id.add continuous_const) continuous_const).mem_nhds
      hmem)
  filter_upwards [self_mem_nhdsWithin, htop_mem] with x
    (hx : 1 / 5 + (1 / 4) * t < x) (htop : x + (1 / 4) * (T - t) < 2)
  rw [discontinuousWaveDual_of_le htop.le, discontinuousWaveExact_of_gt hx]

/-- Explicit jump discontinuity of `discontinuousWaveDual` across $x = 1/5 + t/4$ when $T < 36/5$
and $t < T$: the dual field jumps by $-(T - t) \cdot 2 \ne 0$ and fails to be continuous at
$(1/5 + t/4, t)$. -/
theorem discontinuousWaveDual_shock_jump {T t : ℝ} (hT : T < 36 / 5) (ht : t < T) :
    0 < 2 - (1 / 5 + (1 / 4) * T) ∧
      (∀ {δ : ℝ}, 0 < δ → δ ≤ 2 - (1 / 5 + (1 / 4) * T) →
        discontinuousWaveDual T (1 / 5 + (1 / 4) * t + δ) t -
          discontinuousWaveDual T (1 / 5 + (1 / 4) * t - δ) t = -(T - t) * 2) ∧
      -(T - t) * 2 ≠ 0 ∧
      ¬ ContinuousAt (fun x ↦ discontinuousWaveDual T x t) (1 / 5 + (1 / 4) * t) ∧
      ¬ ContinuousAt (Function.uncurry (discontinuousWaveDual T)) (1 / 5 + (1 / 4) * t, t) := by
  have hnc_x : ¬ ContinuousAt (fun x ↦ discontinuousWaveDual T x t) (1 / 5 + (1 / 4) * t) :=
    fun hc ↦ by
      have hl := tendsto_nhds_unique (tendsto_discontinuousWaveDual_shock_left hT t)
        (hc.mono_left nhdsWithin_le_nhds)
      have hr := tendsto_nhds_unique (tendsto_discontinuousWaveDual_shock_right hT t)
        (hc.mono_left nhdsWithin_le_nhds)
      linarith
  refine ⟨by linarith, fun {δ} hδ0 hδle ↦ ?_, by linarith, hnc_x, fun hc ↦ hnc_x ?_⟩
  · rw [discontinuousWaveDual_of_le (by linarith), discontinuousWaveDual_of_le (by linarith),
      discontinuousWaveExact_of_gt (by linarith), discontinuousWaveExact_of_lt (by linarith)]
    ring
  · have hg : ContinuousAt (fun x : ℝ ↦ (x, t)) (1 / 5 + (1 / 4) * t) :=
      (continuous_id.prodMk continuous_const).continuousAt
    exact ContinuousAt.comp (g := Function.uncurry (discontinuousWaveDual T))
      (f := fun x : ℝ ↦ (x, t)) hc hg

/-! ### Multi-Stage Time-Slicing Semigroup & Ten-Stage Benchmark -/

/-- Cumulative start time $\sum_{i = 0}^{s - 1} T_e^{(i)}$ of stage $s \in \mathbb{N}$ under
retained stage durations $T_e : \mathbb{N} \to \mathbb{R}$. -/
def stageStartTime (Te : ℕ → ℝ) (s : ℕ) : ℝ := ∑ i ∈ Finset.range s, Te i

/-- Definitional unfolding of `stageStartTime`. -/
theorem stageStartTime_def (Te : ℕ → ℝ) (s : ℕ) :
    stageStartTime Te s = ∑ i ∈ Finset.range s, Te i := by rfl

/-- Stage `0` starts at global time $0$. -/
@[simp, grind =]
theorem stageStartTime_zero (Te : ℕ → ℝ) : stageStartTime Te 0 = 0 := by simp [stageStartTime_def]

/-- Stage `s + 1` starts at `stageStartTime Te s + Te s`. -/
@[simp, grind =]
theorem stageStartTime_succ (Te : ℕ → ℝ) (s : ℕ) :
    stageStartTime Te (s + 1) = stageStartTime Te s + Te s := by
  rw [stageStartTime_def, Finset.sum_range_succ, ← stageStartTime_def]

/-- Closed-form start time `s * dt` for uniform stage duration `Te = fun _ ↦ dt`. -/
theorem stageStartTime_const (dt : ℝ) (s : ℕ) :
    stageStartTime (fun _ ↦ dt) s = (s : ℝ) * dt := by simp [stageStartTime_def]

/-- Nonnegativity of `stageStartTime Te s` when all retained stage durations are nonnegative. -/
theorem stageStartTime_nonneg {Te : ℕ → ℝ} (hTe : ∀ i, 0 ≤ Te i) (s : ℕ) :
    0 ≤ stageStartTime Te s :=
  Finset.sum_nonneg fun i _ ↦ hTe i

/-- Total simulated horizon $T = \sum_{i = 0}^{m - 1} T_e^{(i)}$ across $m$ retained stages. -/
def totalSlicedTime (m : ℕ) (Te : ℕ → ℝ) : ℝ := stageStartTime Te m

/-- Definitional unfolding of `totalSlicedTime`. -/
theorem totalSlicedTime_def (m : ℕ) (Te : ℕ → ℝ) :
    totalSlicedTime m Te = stageStartTime Te m := by rfl

/-- Total horizon `m * dt` for `m` stages of uniform retained length `dt`. -/
theorem totalSlicedTime_const (m : ℕ) (dt : ℝ) :
    totalSlicedTime m (fun _ ↦ dt) = (m : ℝ) * dt := by
  rw [totalSlicedTime_def, stageStartTime_const]

/-- Recursive stage initial condition $u^{(s)}(\cdot, 0)$: stage `0` uses $u_0$, and stage `s + 1`
evaluates stage `s`'s primal transport solution at the retained horizon $T_e^{(s)}$. -/
def stageTransportInit (a b c : ℝ) (u₀ u_l : ℝ → ℝ) (Te : ℕ → ℝ) : ℕ → ℝ → ℝ
  | 0 => u₀
  | s + 1 => fun x ↦
      TauCeti.PDE.linearTransportSol a b c (stageTransportInit a b c u₀ u_l Te s)
        (fun τ ↦ u_l (stageStartTime Te s + τ)) (Te s, x)

/-- Initial condition of stage `0` is the global initial datum `u₀`. -/
@[simp, grind =]
theorem stageTransportInit_zero (a b c : ℝ) (u₀ u_l : ℝ → ℝ) (Te : ℕ → ℝ) (x : ℝ) :
    stageTransportInit a b c u₀ u_l Te 0 x = u₀ x := by rfl

/-- Initial condition of stage `s + 1` is the stage-`s` solution evaluated at `Te s`. -/
@[simp, grind =]
theorem stageTransportInit_succ (a b c : ℝ) (u₀ u_l : ℝ → ℝ) (Te : ℕ → ℝ) (s : ℕ) (x : ℝ) :
    stageTransportInit a b c u₀ u_l Te (s + 1) x =
      TauCeti.PDE.linearTransportSol a b c (stageTransportInit a b c u₀ u_l Te s)
        (fun τ ↦ u_l (stageStartTime Te s + τ)) (Te s, x) := by rfl

/-- Stage-`s` primal linear transport solution $u^{(s)}(x, t)$ driven by `stageTransportInit` and
time-shifted inflow datum $\tau \mapsto u_l(\sum_{i < s} T_e^{(i)} + \tau)$, independent of any
discarded buffer $(T_e^{(s)}, T^{(s)}]$. -/
def stageTransportSol (a b c : ℝ) (u₀ u_l : ℝ → ℝ) (Te : ℕ → ℝ) (s : ℕ) (x t : ℝ) : ℝ :=
  TauCeti.PDE.linearTransportSol a b c (stageTransportInit a b c u₀ u_l Te s)
    (fun τ ↦ u_l (stageStartTime Te s + τ)) (t, x)

/-- Definitional unfolding of `stageTransportSol`. -/
theorem stageTransportSol_def (a b c : ℝ) (u₀ u_l : ℝ → ℝ) (Te : ℕ → ℝ) (s : ℕ) (x t : ℝ) :
    stageTransportSol a b c u₀ u_l Te s x t =
      TauCeti.PDE.linearTransportSol a b c (stageTransportInit a b c u₀ u_l Te s)
        (fun τ ↦ u_l (stageStartTime Te s + τ)) (t, x) := by rfl

/-- Stage-interface primal continuity for positive wave speed $c > 0$: for every $x \ge a$,
$u^{(s + 1)}(x, 0) = u^{(s)}(x, T_e^{(s)})$. -/
theorem stageTransportSol_interface_of_pos {a b c : ℝ} (hc : 0 < c) (u₀ u_l : ℝ → ℝ)
    (Te : ℕ → ℝ) (s : ℕ) {x : ℝ} (hx : a ≤ x) :
    stageTransportSol a b c u₀ u_l Te (s + 1) x 0 =
      stageTransportSol a b c u₀ u_l Te s x (Te s) := by
  rw [stageTransportSol_def, TauCeti.PDE.linearTransportSol_init_pos hc (by linarith),
    mul_zero, sub_zero, stageTransportInit_succ, ← stageTransportSol_def]

/-- Stage-interface primal continuity on $x \in [a, b]$ for arbitrary wave speed $c \in \mathbb{R}$:
$u^{(s + 1)}(x, 0) = u^{(s)}(x, T_e^{(s)})$. -/
theorem stageTransportSol_interface (a b c : ℝ) (u₀ u_l : ℝ → ℝ) (Te : ℕ → ℝ) (s : ℕ)
    {x : ℝ} (hx : x ∈ Set.Icc a b) :
    stageTransportSol a b c u₀ u_l Te (s + 1) x 0 =
      stageTransportSol a b c u₀ u_l Te s x (Te s) := by
  rw [stageTransportSol_def, TauCeti.PDE.linearTransportSol_time_zero hx,
    stageTransportInit_succ, ← stageTransportSol_def]

/-- Single-step semigroup composition for `TauCeti.PDE.linearTransportSol` when $c > 0$ and
$T_1 \ge 0$: advancing from an intermediate profile agreeing with time-$T_1$ transport on
$[a, \infty)$ under shifted inflow $u_l(T_1 + \cdot)$ reproduces the global solution at
$T_1 + t$. -/
theorem linearTransportSol_semigroup {a b c T₁ : ℝ} (hc : 0 < c) (hT₁ : 0 ≤ T₁)
    {u₀ u_l U : ℝ → ℝ}
    (hU : ∀ y, a ≤ y → U y = TauCeti.PDE.linearTransportSol a b c u₀ u_l (T₁, y))
    (t x : ℝ) :
    TauCeti.PDE.linearTransportSol a b c U (fun τ ↦ u_l (T₁ + τ)) (t, x) =
      TauCeti.PDE.linearTransportSol a b c u₀ u_l (T₁ + t, x) := by
  by_cases hxt : a + c * t ≤ x
  · rw [TauCeti.PDE.linearTransportSol_init_pos hc hxt, hU (x - c * t) (by linarith)]
    by_cases hsum : a + c * (T₁ + t) ≤ x
    · rw [TauCeti.PDE.linearTransportSol_init_pos hc (by linarith),
        TauCeti.PDE.linearTransportSol_init_pos hc hsum]
      exact congr_arg u₀ (by ring)
    · rw [TauCeti.PDE.linearTransportSol_inflow_pos hc (by linarith [not_le.mp hsum]),
        TauCeti.PDE.linearTransportSol_inflow_pos hc (not_le.mp hsum)]
      refine congr_arg u_l ?_
      field_simp [hc.ne']
      ring
  · have hlt : x < a + c * t := not_le.mp hxt
    rw [TauCeti.PDE.linearTransportSol_inflow_pos hc hlt,
      TauCeti.PDE.linearTransportSol_inflow_pos hc (by linarith [mul_nonneg hc.le hT₁])]
    exact congr_arg u_l (by ring)

/-- Exact identification of the stage-`s` initial profile `stageTransportInit` on $x \ge a$ with
the global transport solution at `stageStartTime Te s`. -/
theorem stageTransportInit_eq_global {a b c : ℝ} (hc : 0 < c) (u₀ u_l : ℝ → ℝ) {Te : ℕ → ℝ}
    (hTe : ∀ i, 0 ≤ Te i) (s : ℕ) {x : ℝ} (hx : a ≤ x) :
    stageTransportInit a b c u₀ u_l Te s x =
      TauCeti.PDE.linearTransportSol a b c u₀ u_l (stageStartTime Te s, x) := by
  induction s generalizing x with
  | zero =>
    rw [stageTransportInit_zero, stageStartTime_zero,
      TauCeti.PDE.linearTransportSol_init_pos hc (by linarith), mul_zero, sub_zero]
  | succ s ih =>
    rw [stageTransportInit_succ, stageStartTime_succ]
    exact linearTransportSol_semigroup hc (stageStartTime_nonneg hTe s) (fun y hy ↦ ih hy) (Te s) x

/-- Exact multi-stage time-slicing concatenation theorem: for $c > 0$ and nonnegative retained
stage durations `Te`, every stage solution `stageTransportSol` coincides with the global
`TauCeti.PDE.linearTransportSol` evaluated at elapsed global time `stageStartTime Te s + t`. -/
theorem stageTransportSol_eq_global {a b c : ℝ} (hc : 0 < c) (u₀ u_l : ℝ → ℝ) {Te : ℕ → ℝ}
    (hTe : ∀ i, 0 ≤ Te i) (s : ℕ) (x t : ℝ) :
    stageTransportSol a b c u₀ u_l Te s x t =
      TauCeti.PDE.linearTransportSol a b c u₀ u_l (stageStartTime Te s + t, x) :=
  linearTransportSol_semigroup hc (stageStartTime_nonneg hTe s)
    (fun _ hy ↦ stageTransportInit_eq_global hc u₀ u_l hTe s hy) t x

/-- Ten-stage discontinuous-wave benchmark theorem ($N^* = 10$, $T_e^{(s)} = 1/2$, $T = 5$,
$c = 1/4$, $L = 2$): total retained time equals $5$, every stage reproduces
`discontinuousWaveExact x (s * (1/2) + t)`, and throughout all $10$ stages the shock remains
inside $[1/5, 29/20] \subset (0, 2)$. -/
theorem tenStage_discontinuousWave_eq_exact :
    totalSlicedTime 10 (fun _ ↦ (1 / 2 : ℝ)) = 5 ∧
      (∀ s : ℕ, ∀ x t : ℝ,
        stageTransportSol 0 2 (1 / 4) discontinuousWaveIC discontinuousWaveInflow
          (fun _ ↦ (1 / 2 : ℝ)) s x t =
          discontinuousWaveExact x ((s : ℝ) * (1 / 2) + t)) ∧
      (∀ (s : ℕ), s < 10 → ∀ t ∈ Set.Icc (0 : ℝ) (1 / 2),
        (s : ℝ) * (1 / 2) + t ∈ Set.Icc (0 : ℝ) 5 ∧
          1 / 5 + (1 / 4) * ((s : ℝ) * (1 / 2) + t) ∈ Set.Icc (1 / 5 : ℝ) (29 / 20)) := by
  refine ⟨by rw [totalSlicedTime_const]; norm_num, fun s x t ↦ ?_, fun s hs t ht ↦ ?_⟩
  · rw [stageTransportSol_eq_global (by norm_num : (0 : ℝ) < 1 / 4) _ _ (fun _ ↦ by norm_num),
      stageStartTime_const, ← discontinuousWaveExact_eq_linearTransportSol]
  · have hs_le : (s : ℝ) ≤ 9 := by exact_mod_cast Nat.le_of_lt_succ hs
    have hs_nn : (0 : ℝ) ≤ s := Nat.cast_nonneg s
    rcases ht with ⟨ht0, ht1⟩
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

/-! ### Stage-Interface Dual Gauge Jump Under DtP Consistency -/

/-- General stage-interface dual gauge jump theorem: when consecutive stages solve the
backward-characteristic dual problem on $[0, T_s]$ ($0 < T_e < T_s$) with homogeneous
terminal/outflow conditions $\lambda_T = \lambda_r = 0$, both stage duals recover the common primal
interface value $w(x_0 - c T_e)$ via `transportDtP`, yet the dual fields jump by
$-T_e w(x_0 - c T_e) \ne 0$ across the stage interface when $w(x_0 - c T_e) \ne 0$. -/
theorem characteristicDualTransport_stage_gauge_jump {c L Ts Te x₀ : ℝ} {w : ℝ → ℝ}
    (hc : 0 < c) (hTe : 0 < Te) (hTs : Te < Ts) (hreg : x₀ + c * Ts < L)
    (hw_diff : DifferentiableAt ℝ w (x₀ - c * Te)) (hw_ne : w (x₀ - c * Te) ≠ 0) :
    transportDtP c (characteristicDualTransport c L Ts w 0 0) x₀ Te = w (x₀ - c * Te) ∧
      transportDtP c (characteristicDualTransport c L Ts (fun y ↦ w (y - c * Te)) 0 0) x₀ 0 =
        w (x₀ - c * Te) ∧
      characteristicDualTransport c L Ts (fun y ↦ w (y - c * Te)) 0 0 x₀ 0 -
        characteristicDualTransport c L Ts w 0 0 x₀ Te = -Te * w (x₀ - c * Te) ∧
      characteristicDualTransport c L Ts w 0 0 x₀ Te ≠ 0 ∧
      characteristicDualTransport c L Ts (fun y ↦ w (y - c * Te)) 0 0 x₀ 0 ≠ 0 ∧
      characteristicDualTransport c L Ts (fun y ↦ w (y - c * Te)) 0 0 x₀ 0 ≠
        characteristicDualTransport c L Ts w 0 0 x₀ Te := by
  have hreg_prev : x₀ + c * (Ts - Te) < L := by nlinarith
  have hreg_curr : x₀ + c * (Ts - 0) < L := by simpa using hreg
  have hdtp_prev : transportDtP c (characteristicDualTransport c L Ts w 0 0) x₀ Te =
      w (x₀ - c * Te) :=
    transportDtP_characteristicDualTransport_top hreg_prev hw_diff (differentiableAt_zero_fn _)
  have hw_shift_diff : DifferentiableAt ℝ (fun y ↦ w (y - c * Te)) (x₀ - c * 0) :=
    DifferentiableAt.comp (x₀ - c * 0) (by simpa using hw_diff)
      (differentiableAt_id.sub (differentiableAt_const (c * Te)))
  have hdtp_curr :
      transportDtP c (characteristicDualTransport c L Ts (fun y ↦ w (y - c * Te)) 0 0) x₀ 0 =
        w (x₀ - c * Te) := by
    have h := transportDtP_characteristicDualTransport_top (lamR := (0 : ℝ → ℝ)) hreg_curr
      hw_shift_diff (differentiableAt_zero_fn _)
    simpa only [mul_zero, sub_zero] using h
  have hval_prev : characteristicDualTransport c L Ts w 0 0 x₀ Te =
      -(Ts - Te) * w (x₀ - c * Te) := by
    rw [characteristicDualTransport_def, ite_eq_left_iff.mpr fun h ↦ absurd hreg_prev.le h,
      Pi.zero_apply, zero_sub, neg_mul]
  have hval_curr : characteristicDualTransport c L Ts (fun y ↦ w (y - c * Te)) 0 0 x₀ 0 =
      -Ts * w (x₀ - c * Te) := by
    rw [characteristicDualTransport_def, ite_eq_left_iff.mpr fun h ↦ absurd hreg_curr.le h,
      Pi.zero_apply]
    simp [neg_mul]
  have hdiff : characteristicDualTransport c L Ts (fun y ↦ w (y - c * Te)) 0 0 x₀ 0 -
      characteristicDualTransport c L Ts w 0 0 x₀ Te = -Te * w (x₀ - c * Te) := by
    rw [hval_curr, hval_prev]; ring
  refine ⟨hdtp_prev, hdtp_curr, hdiff, ?_, ?_, fun heq ↦
    mul_ne_zero (neg_ne_zero.mpr hTe.ne') hw_ne (by linarith [hdiff, heq])⟩
  · rw [hval_prev]; exact mul_ne_zero (by linarith) hw_ne
  · rw [hval_curr]; exact mul_ne_zero (by linarith) hw_ne

/-- Explicit backward-characteristic dual field $\lambda^{(s)}(x, t)$ on $[0, 2] \times [0, T_s]$
for stage $s \in \mathbb{N}$ of the time-sliced discontinuous wave with
$\lambda_T^{(s)} = \lambda_r^{(s)} = 0$. -/
def discontinuousWaveStageDual (Ts : ℝ) (Te : ℕ → ℝ) (s : ℕ) (x t : ℝ) : ℝ :=
  characteristicDualTransport (1 / 4) 2 Ts
    (fun y ↦ discontinuousWaveExact y (stageStartTime Te s)) 0 0 x t

/-- Definitional unfolding of `discontinuousWaveStageDual` as a space-time field. -/
theorem discontinuousWaveStageDual_def (Ts : ℝ) (Te : ℕ → ℝ) (s : ℕ) :
    discontinuousWaveStageDual Ts Te s =
      characteristicDualTransport (1 / 4) 2 Ts
        (fun y ↦ discontinuousWaveExact y (stageStartTime Te s)) 0 0 := by rfl

/-- At stage `0`, `discontinuousWaveStageDual` reduces to `discontinuousWaveDual`. -/
@[simp, grind =]
theorem discontinuousWaveStageDual_zero (Ts : ℝ) (Te : ℕ → ℝ) (x t : ℝ) :
    discontinuousWaveStageDual Ts Te 0 x t = discontinuousWaveDual Ts x t := by
  simp [discontinuousWaveStageDual_def, discontinuousWaveDual_def]

/-- Stagewise DtP consistency across all stages $s \in \mathbb{N}$: away from the stage shock
$x - \frac{1}{4}(\sum_{i < s} T_e^{(i)} + t) = 1/5$ and corner characteristic
$x + \frac{1}{4}(T_s - t) = 2$, `transportDtP` applied to `discontinuousWaveStageDual` recovers
`stageTransportSol`. -/
theorem transportDtP_discontinuousWaveStageDual_of_ne {Ts : ℝ} {Te : ℕ → ℝ}
    (hTe : ∀ i, 0 ≤ Te i) (s : ℕ) {x t : ℝ}
    (hshock : x - (1 / 4) * (stageStartTime Te s + t) ≠ 1 / 5)
    (hcorner : x + (1 / 4) * (Ts - t) ≠ 2) :
    transportDtP (1 / 4) (discontinuousWaveStageDual Ts Te s) x t =
      stageTransportSol 0 2 (1 / 4) discontinuousWaveIC discontinuousWaveInflow Te s x t := by
  have hw_eq : (fun y ↦ discontinuousWaveExact y (stageStartTime Te s)) =
      fun y ↦ discontinuousWaveIC (y - (1 / 4) * stageStartTime Te s) := by
    ext y; exact discontinuousWaveExact_eq_ic_sub y _
  have hw_diff : DifferentiableAt ℝ (fun y ↦ discontinuousWaveExact y (stageStartTime Te s))
      (x - (1 / 4) * t) := by
    rw [hw_eq]
    refine DifferentiableAt.comp (x - (1 / 4) * t) (differentiableAt_discontinuousWaveIC ?_)
      (differentiableAt_id.sub (differentiableAt_const _))
    intro heq; exact hshock (by linarith)
  have hval : discontinuousWaveExact (x - (1 / 4) * t) (stageStartTime Te s) =
      stageTransportSol 0 2 (1 / 4) discontinuousWaveIC discontinuousWaveInflow Te s x t := by
    rw [stageTransportSol_eq_global (by norm_num) _ _ hTe,
      ← discontinuousWaveExact_eq_linearTransportSol, discontinuousWaveExact_eq_ic_sub,
      discontinuousWaveExact_eq_ic_sub]
    exact congr_arg discontinuousWaveIC (by ring)
  rw [discontinuousWaveStageDual_def]
  rcases lt_or_gt_of_ne hcorner with htop | hright
  · rw [transportDtP_characteristicDualTransport_top htop hw_diff (differentiableAt_zero_fn _),
      hval]
  · rw [transportDtP_characteristicDualTransport_right (by norm_num) hright hw_diff
      (differentiableAt_zero_fn _), hval]

/-- Concrete stage-interface dual gauge jump for $c = 1/4$, $L = 2$, $T^{(s)} = 11/20$, and
$T_e^{(s)} = 1/2$ between stages `0` and `1` at $x = 0$: the primal field is continuous
($u^{(1)}(0, 0) = u^{(0)}(0, 1/2) = 2$) and recovered by `transportDtP` in both stages, while
$\lambda^{(0)}(0, 1/2) = -1/10$ jumps to $\lambda^{(1)}(0, 0) = -11/10 \ne -1/10$. -/
theorem stageInterface_dual_gauge_jump :
    stageTransportSol 0 2 (1 / 4) discontinuousWaveIC discontinuousWaveInflow
        (fun _ ↦ (1 / 2 : ℝ)) 1 0 0 =
      stageTransportSol 0 2 (1 / 4) discontinuousWaveIC discontinuousWaveInflow
        (fun _ ↦ (1 / 2 : ℝ)) 0 0 (1 / 2) ∧
    stageTransportSol 0 2 (1 / 4) discontinuousWaveIC discontinuousWaveInflow
        (fun _ ↦ (1 / 2 : ℝ)) 0 0 (1 / 2) = 2 ∧
    transportDtP (1 / 4) (discontinuousWaveDual (11 / 20)) 0 (1 / 2) = 2 ∧
    transportDtP (1 / 4) (characteristicDualTransport (1 / 4) 2 (11 / 20)
        (fun y ↦ discontinuousWaveExact y (1 / 2)) 0 0) 0 0 = 2 ∧
    discontinuousWaveDual (11 / 20) 0 (1 / 2) = -1 / 10 ∧
    characteristicDualTransport (1 / 4) 2 (11 / 20)
        (fun y ↦ discontinuousWaveExact y (1 / 2)) 0 0 0 0 = -11 / 10 ∧
    characteristicDualTransport (1 / 4) 2 (11 / 20)
        (fun y ↦ discontinuousWaveExact y (1 / 2)) 0 0 0 0 ≠
      discontinuousWaveDual (11 / 20) 0 (1 / 2) := by
  have hprimal_cont := stageTransportSol_interface_of_pos (a := 0) (b := 2) (c := 1 / 4)
    (by norm_num) discontinuousWaveIC discontinuousWaveInflow (fun _ ↦ (1 / 2 : ℝ)) 0 le_rfl
  have hprimal_val :
      stageTransportSol 0 2 (1 / 4) discontinuousWaveIC discontinuousWaveInflow
          (fun _ ↦ (1 / 2 : ℝ)) 0 0 (1 / 2) = 2 := by
    rw [tenStage_discontinuousWave_eq_exact.2.1 0 0 (1 / 2),
      discontinuousWaveExact_of_lt (by norm_num)]
  have hshift_eq : (fun y ↦ discontinuousWaveExact y (1 / 2)) =
      fun y ↦ discontinuousWaveIC (y - (1 / 4) * (1 / 2)) := by
    ext y; exact discontinuousWaveExact_eq_ic_sub y (1 / 2)
  have hfoot_val : discontinuousWaveIC ((0 : ℝ) - (1 / 4) * (1 / 2)) = 2 :=
    discontinuousWaveIC_of_lt (by norm_num)
  have hgen := characteristicDualTransport_stage_gauge_jump
    (c := 1 / 4) (L := 2) (Ts := 11 / 20) (Te := 1 / 2) (x₀ := 0) (w := discontinuousWaveIC)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (differentiableAt_discontinuousWaveIC (by norm_num)) (by rw [hfoot_val]; norm_num)
  have hlam0 : discontinuousWaveDual (11 / 20) 0 (1 / 2) = -1 / 10 := by
    rw [discontinuousWaveDual_of_le (by norm_num), discontinuousWaveExact_of_lt (by norm_num)]
    norm_num
  have hlam1 : characteristicDualTransport (1 / 4) 2 (11 / 20)
      (fun y ↦ discontinuousWaveExact y (1 / 2)) 0 0 0 0 = -11 / 10 := by
    rw [characteristicDualTransport_def,
      ite_eq_left_iff.mpr fun h ↦ absurd (by norm_num : (0 : ℝ) + 1 / 4 * (11 / 20 - 0) ≤ 2) h,
      Pi.zero_apply, discontinuousWaveExact_of_lt (by norm_num)]
    norm_num
  refine ⟨hprimal_cont, hprimal_val, ?_, ?_, hlam0, hlam1, ?_⟩
  · rw [discontinuousWaveDual_def, hgen.1, hfoot_val]
  · rw [hshift_eq, hgen.2.1, hfoot_val]
  · rw [hshift_eq]; exact hgen.2.2.2.2.2

end Papers.arxiv_2304_09418
