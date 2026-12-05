module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Jongrae Kim, "Dynamic System Stability Verification Using Numerical Simulator", arXiv:2311.11372
(v1), https://arxiv.org/abs/2311.11372. Original paper copyright (c) 2023 Jongrae Kim, licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# One-Step Numerical Integrators and Affine Discontinuity Bounds

Formalization of Section 2 (one-step schemes and local norm bounds) of Jongrae Kim,
*"Dynamic System Stability Verification Using Numerical Simulator"* (`arXiv:2311.11372v1`).

## Main declarations

- **One-step integrators (`eq:euler_integral`, `eq:rk_integral`)**:
  - `Papers.arxiv_2311_11372.eulerStep`, `Papers.arxiv_2311_11372.eulerTransition`
  - `Papers.arxiv_2311_11372.rk4Stage1`, `Papers.arxiv_2311_11372.rk4Stage2`,
    `Papers.arxiv_2311_11372.rk4Stage3`, `Papers.arxiv_2311_11372.rk4Stage4`,
    `Papers.arxiv_2311_11372.rk4Step`, `Papers.arxiv_2311_11372.rk4Transition`,
    `Papers.arxiv_2311_11372.RK4StagesIn`
- **Non-Lipschitz ODE non-uniqueness (`Example 1`)**:
  - `Papers.arxiv_2311_11372.realSgn`, `Papers.arxiv_2311_11372.cubeRootField`,
    `Papers.arxiv_2311_11372.zeroSol`, `Papers.arxiv_2311_11372.nontrivialCubeRootSol`,
    `Papers.arxiv_2311_11372.hasDerivAt_zeroSol`,
    `Papers.arxiv_2311_11372.hasDerivAt_nontrivialCubeRootSol`,
    `Papers.arxiv_2311_11372.not_lipschitzOn_cubeRootField`,
    `Papers.arxiv_2311_11372.iterate_eulerStep_cubeRootField_zero`,
    `Papers.arxiv_2311_11372.iterate_rk4Step_cubeRootField_zero`
- **One-step Lipschitz and affine discontinuity bounds (`Theorem 1`, `Theorem 2`, `Remark 1`)**:
  - `Papers.arxiv_2311_11372.IsAffinelyBoundedOn`, `Papers.arxiv_2311_11372.IsAffinelyBounded`,
    `Papers.arxiv_2311_11372.rk4Amplification`, `Papers.arxiv_2311_11372.rk4LipschitzFactor`
  - `Papers.arxiv_2311_11372.norm_eulerStep_sub_le_on`,
    `Papers.arxiv_2311_11372.norm_eulerStep_sub_le`,
    `Papers.arxiv_2311_11372.norm_rk4Step_sub_le_on`,
    `Papers.arxiv_2311_11372.norm_rk4Step_sub_le_ball`,
    `Papers.arxiv_2311_11372.norm_rk4Step_sub_le`
  - `Papers.arxiv_2311_11372.norm_eulerStep_sub_le_of_lipschitz_on`,
    `Papers.arxiv_2311_11372.norm_eulerStep_sub_le_of_lipschitz`,
    `Papers.arxiv_2311_11372.norm_rk4Step_sub_le_of_lipschitz_on`,
    `Papers.arxiv_2311_11372.norm_rk4Step_sub_le_of_lipschitz`
  - `Papers.arxiv_2311_11372.eulerStep_zero_dt`, `Papers.arxiv_2311_11372.rk4Step_zero_dt`,
    `Papers.arxiv_2311_11372.one_le_rk4LipschitzFactor`
- **Discontinuous cubic benchmark (`Example 2`)**:
  - `Papers.arxiv_2311_11372.sgnCubicField`,
    `Papers.arxiv_2311_11372.sgnCubicField_isAffinelyBoundedOn`,
    `Papers.arxiv_2311_11372.one_add_mul_rk4Amplification_sgnCubic_bounds`,
    `Papers.arxiv_2311_11372.four_mul_rk4Amplification_sgnCubic_bounds`

## Source correspondence

Anchored to `conv_Lyp_archiev.tex` (`arXiv:2311.11372v1`):
- `eq:euler_integral`, `eq:rk_integral`: `eulerStep`, `rk4Step`
- Example 1 (lines 140–147): `cubeRootField`, `zeroSol`, `nontrivialCubeRootSol`
- `\label{theorem:lipschitz_euler_rk}` (Theorem 1, lines 151–183):
  `norm_eulerStep_sub_le_of_lipschitz_on`, `norm_rk4Step_sub_le_of_lipschitz_on`
- Remark 1 (lines 187–195): `eulerStep_zero_dt`, `rk4Step_zero_dt`, `one_le_rk4LipschitzFactor`
- `\label{theorem:bound_euler_rk}` (Theorem 2, lines 207–304):
  `norm_eulerStep_sub_le_on`, `norm_rk4Step_sub_le_on`, `norm_rk4Step_sub_le_ball`,
  `norm_rk4Step_sub_le`
- `\label{example:sgn_cubic}` (Example 2, lines 307–335):
  `sgnCubicField`, `sgnCubicField_isAffinelyBoundedOn`, and rational enclosures

## Formalization Notes

None in the results formalized in this module. (Routine formalization hypotheses made
explicit: forward step non-negativity `0 ≤ Δt` and stage-point membership `RK4StagesIn` when
restricting to a proper open ball `Metric.ball 0 r`; in Example 2, `1.0075` and `0.040` are
decimal roundings of `1 + (3 / 4) * rk4Amplification (3 / 4) (1 / 100)` and
`4 * rk4Amplification (3 / 4) (1 / 100)`.)
-/

@[expose] public section

namespace Papers.arxiv_2311_11372

/-! ### Explicit Euler and 4-Stage Runge–Kutta Integrators -/

section IntegratorDefs

variable {E : Type*}

/-- First stage increment `k₁(x) = f x` of the classical 4-stage Runge–Kutta method. -/
def rk4Stage1 (f : E → E) (x : E) : E := f x

/-- Definitional unfolding of `rk4Stage1`. -/
lemma rk4Stage1_def (f : E → E) : rk4Stage1 f = f := rfl

/-- Evaluation formula for `rk4Stage1`. -/
@[simp, grind =] lemma rk4Stage1_apply (f : E → E) (x : E) : rk4Stage1 f x = f x := rfl

section Module

variable [AddCommGroup E] [Module ℝ E]

/-- Explicit Euler one-step integrator `Φ_Euler(Δt, x) = x + Δt • f x`. -/
def eulerStep (f : E → E) (Δt : ℝ) (x : E) : E := x + Δt • f x

/-- Definitional unfolding of `eulerStep`. -/
lemma eulerStep_def (f : E → E) (Δt : ℝ) : eulerStep f Δt = fun x ↦ x + Δt • f x := rfl

/-- Evaluation formula for `eulerStep`. -/
@[simp, grind =] lemma eulerStep_apply (f : E → E) (Δt : ℝ) (x : E) :
    eulerStep f Δt x = x + Δt • f x := rfl

/-- Time-indexed explicit Euler state transition `Φ_Euler[t₁, t₀, x] = x + (t₁ - t₀) • f x`. -/
def eulerTransition (f : E → E) (t₁ t₀ : ℝ) (x : E) : E := eulerStep f (t₁ - t₀) x

/-- Definitional unfolding of `eulerTransition`. -/
lemma eulerTransition_def (f : E → E) (t₁ t₀ : ℝ) :
    eulerTransition f t₁ t₀ = eulerStep f (t₁ - t₀) := rfl

/-- Evaluation of `eulerTransition` over `[t, t + Δt]`. -/
@[simp, grind =] lemma eulerTransition_add_step (f : E → E) (t Δt : ℝ) (x : E) :
    eulerTransition f (t + Δt) t x = eulerStep f Δt x := by
  simp [eulerTransition]

/-- Second stage increment `k₂(Δt, x) = f (x + (Δt / 2) • k₁)` of the classical 4-stage
Runge–Kutta method. -/
noncomputable def rk4Stage2 (f : E → E) (Δt : ℝ) (x : E) : E :=
  f (x + (Δt / 2) • rk4Stage1 f x)

/-- Definitional unfolding of `rk4Stage2`. -/
lemma rk4Stage2_def (f : E → E) (Δt : ℝ) (x : E) :
    rk4Stage2 f Δt x = f (x + (Δt / 2) • rk4Stage1 f x) := rfl

/-- Evaluation formula for `rk4Stage2`. -/
@[simp, grind =] lemma rk4Stage2_apply (f : E → E) (Δt : ℝ) (x : E) :
    rk4Stage2 f Δt x = f (x + (Δt / 2) • f x) := rfl

/-- Third stage increment `k₃(Δt, x) = f (x + (Δt / 2) • k₂)` of the classical 4-stage
Runge–Kutta method. -/
noncomputable def rk4Stage3 (f : E → E) (Δt : ℝ) (x : E) : E :=
  f (x + (Δt / 2) • rk4Stage2 f Δt x)

/-- Definitional unfolding of `rk4Stage3`. -/
lemma rk4Stage3_def (f : E → E) (Δt : ℝ) (x : E) :
    rk4Stage3 f Δt x = f (x + (Δt / 2) • rk4Stage2 f Δt x) := rfl

/-- Fourth stage increment `k₄(Δt, x) = f (x + Δt • k₃)` of the classical 4-stage
Runge–Kutta method. -/
noncomputable def rk4Stage4 (f : E → E) (Δt : ℝ) (x : E) : E :=
  f (x + Δt • rk4Stage3 f Δt x)

/-- Definitional unfolding of `rk4Stage4`. -/
lemma rk4Stage4_def (f : E → E) (Δt : ℝ) (x : E) :
    rk4Stage4 f Δt x = f (x + Δt • rk4Stage3 f Δt x) := rfl

/-- Classical 4-stage Runge–Kutta one-step integrator
`Φ_RK(Δt, x) = x + (Δt / 6) • (k₁ + 2 • k₂ + 2 • k₃ + k₄)`. -/
noncomputable def rk4Step (f : E → E) (Δt : ℝ) (x : E) : E :=
  x + (Δt / 6) • (rk4Stage1 f x + (2 : ℝ) • rk4Stage2 f Δt x +
    (2 : ℝ) • rk4Stage3 f Δt x + rk4Stage4 f Δt x)

/-- Definitional unfolding of `rk4Step`. -/
lemma rk4Step_def (f : E → E) (Δt : ℝ) (x : E) :
    rk4Step f Δt x = x + (Δt / 6) • (rk4Stage1 f x + (2 : ℝ) • rk4Stage2 f Δt x +
      (2 : ℝ) • rk4Stage3 f Δt x + rk4Stage4 f Δt x) := rfl

/-- Time-indexed classical 4-stage Runge–Kutta transition `Φ_RK[t₁, t₀, x]`. -/
noncomputable def rk4Transition (f : E → E) (t₁ t₀ : ℝ) (x : E) : E :=
  rk4Step f (t₁ - t₀) x

/-- Definitional unfolding of `rk4Transition`. -/
lemma rk4Transition_def (f : E → E) (t₁ t₀ : ℝ) :
    rk4Transition f t₁ t₀ = rk4Step f (t₁ - t₀) := rfl

/-- Evaluation of `rk4Transition` over `[t, t + Δt]`. -/
@[simp, grind =] lemma rk4Transition_add_step (f : E → E) (t Δt : ℝ) (x : E) :
    rk4Transition f (t + Δt) t x = rk4Step f Δt x := by
  simp [rk4Transition]

/-- Predicate asserting that `x` and all three intermediate RK4 stage points lie in `D`. -/
def RK4StagesIn (f : E → E) (Δt : ℝ) (D : Set E) (x : E) : Prop :=
  x ∈ D ∧ x + (Δt / 2) • rk4Stage1 f x ∈ D ∧
    x + (Δt / 2) • rk4Stage2 f Δt x ∈ D ∧ x + Δt • rk4Stage3 f Δt x ∈ D

/-- Definitional unfolding of `RK4StagesIn`. -/
lemma rk4StagesIn_def (f : E → E) (Δt : ℝ) (D : Set E) (x : E) :
    RK4StagesIn f Δt D x =
      (x ∈ D ∧ x + (Δt / 2) • rk4Stage1 f x ∈ D ∧
        x + (Δt / 2) • rk4Stage2 f Δt x ∈ D ∧ x + Δt • rk4Stage3 f Δt x ∈ D) := rfl

/-- On `Set.univ`, `RK4StagesIn` holds unconditionally. -/
@[simp, grind =] lemma rk4StagesIn_univ (f : E → E) (Δt : ℝ) (x : E) :
    RK4StagesIn f Δt Set.univ x ↔ True := by
  simp [RK4StagesIn]

end Module

end IntegratorDefs

/-! ### Example 1: Non-Lipschitz System `dx/dt = x^(1/3)` -/

section Example1

/-- Real sign function `sgn(x) ∈ {-1, 0, 1}` used in discontinuous vector fields (`Example 2`). -/
noncomputable def realSgn (x : ℝ) : ℝ :=
  if 0 < x then 1 else if x < 0 then -1 else 0

/-- Definitional unfolding of `realSgn`. -/
lemma realSgn_def (x : ℝ) : realSgn x = if 0 < x then 1 else if x < 0 then -1 else 0 := rfl

/-- `realSgn 0 = 0`. -/
@[simp, grind =] lemma realSgn_zero : realSgn 0 = 0 := by
  simp [realSgn]

/-- For `0 < x`, `realSgn x = 1`. -/
lemma realSgn_of_pos {x : ℝ} (hx : 0 < x) : realSgn x = 1 := by
  simp [realSgn, hx]

/-- For `x < 0`, `realSgn x = -1`. -/
lemma realSgn_of_neg {x : ℝ} (hx : x < 0) : realSgn x = -1 := by
  simp [realSgn, hx, not_lt.mpr hx.le]

/-- Odd real cube-root vector field `f(x) = sgn(x) * |x|^(1/3)`, extending `x^(1/3)` from `[0, ∞)`
to all of `ℝ`. -/
noncomputable def cubeRootField (x : ℝ) : ℝ :=
  realSgn x * |x| ^ ((1 : ℝ) / 3)

/-- Definitional unfolding of `cubeRootField`. -/
lemma cubeRootField_def (x : ℝ) :
    cubeRootField x = realSgn x * |x| ^ ((1 : ℝ) / 3) := rfl

/-- On `[0, ∞)`, `cubeRootField x` agrees with `x ^ (1 / 3)`. -/
lemma cubeRootField_eq_rpow_of_nonneg {x : ℝ} (hx : 0 ≤ x) :
    cubeRootField x = x ^ ((1 : ℝ) / 3) := by
  rcases hx.eq_or_lt with rfl | hpos
  · simp [cubeRootField]
  · rw [cubeRootField, realSgn_of_pos hpos, one_mul, abs_of_pos hpos]

/-- `cubeRootField 0 = 0`. -/
@[simp, grind =] lemma cubeRootField_zero : cubeRootField 0 = 0 := by
  simp [cubeRootField]

/-- Trivial equilibrium solution `x₁(t) = 0` of `dx/dt = cubeRootField x`. -/
def zeroSol : ℝ → ℝ := fun _ ↦ 0

/-- Definitional unfolding of `zeroSol`. -/
lemma zeroSol_def : zeroSol = fun _ ↦ 0 := rfl

/-- `zeroSol` vanishes identically. -/
@[simp, grind =] lemma zeroSol_apply (t : ℝ) : zeroSol t = 0 := rfl

/-- Nontrivial solution `x₂(t) = (2 * max t 0 / 3)^(3/2)` of `dx/dt = cubeRootField x` starting
at `x₂(0) = 0`. -/
noncomputable def nontrivialCubeRootSol (t : ℝ) : ℝ :=
  (2 * max t 0 / 3) ^ ((3 : ℝ) / 2)

/-- Definitional unfolding of `nontrivialCubeRootSol`. -/
lemma nontrivialCubeRootSol_def (t : ℝ) :
    nontrivialCubeRootSol t = (2 * max t 0 / 3) ^ ((3 : ℝ) / 2) := rfl

/-- At `t = 0`, `nontrivialCubeRootSol 0 = 0`. -/
@[simp, grind =] lemma nontrivialCubeRootSol_zero : nontrivialCubeRootSol 0 = 0 := by
  simp [nontrivialCubeRootSol, Real.zero_rpow (by norm_num : (3 : ℝ) / 2 ≠ 0)]

/-- For `t > 0`, `nontrivialCubeRootSol t > 0` (hence differs from `zeroSol t = 0`). -/
theorem nontrivialCubeRootSol_pos {t : ℝ} (ht : 0 < t) : 0 < nontrivialCubeRootSol t := by
  rw [nontrivialCubeRootSol_def, max_eq_left ht.le]
  exact Real.rpow_pos_of_pos (by positivity) _

/-- `zeroSol` solves `dx/dt = cubeRootField (x t)` everywhere on `ℝ`. -/
theorem hasDerivAt_zeroSol (t : ℝ) : HasDerivAt zeroSol (cubeRootField (zeroSol t)) t := by
  simpa [zeroSol_def] using hasDerivAt_const t (0 : ℝ)

private lemma hasDerivAt_nontrivialCubeRootSol_pos {t : ℝ} (ht : 0 < t) :
    HasDerivAt nontrivialCubeRootSol (cubeRootField (nontrivialCubeRootSol t)) t := by
  have hg : HasDerivAt (fun s : ℝ ↦ 2 * s / 3) (2 / 3) t := by
    simpa using ((hasDerivAt_id t).const_mul (2 : ℝ)).div_const (3 : ℝ)
  have hpos : 0 < 2 * t / 3 := by positivity
  have hrpow : HasDerivAt (fun s : ℝ ↦ (2 * s / 3) ^ ((3 : ℝ) / 2))
      ((2 / 3) * ((3 : ℝ) / 2) * (2 * t / 3) ^ (((3 : ℝ) / 2) - 1)) t :=
    HasDerivAt.rpow_const (p := (3 : ℝ) / 2) hg (Or.inl hpos.ne')
  have heq : ∀ᶠ s in nhds t, nontrivialCubeRootSol s = (2 * s / 3) ^ ((3 : ℝ) / 2) := by
    filter_upwards [eventually_gt_nhds ht] with s hs
    rw [nontrivialCubeRootSol_def, max_eq_left hs.le]
  have hderiv := hrpow.congr_of_eventuallyEq heq
  have hval : (2 / 3) * ((3 : ℝ) / 2) * (2 * t / 3) ^ (((3 : ℝ) / 2) - 1) =
      cubeRootField (nontrivialCubeRootSol t) := by
    have hnn : 0 ≤ nontrivialCubeRootSol t := (nontrivialCubeRootSol_pos ht).le
    rw [cubeRootField_eq_rpow_of_nonneg hnn, nontrivialCubeRootSol_def, max_eq_left ht.le,
      ← Real.rpow_mul hpos.le]
    norm_num
  rwa [hval] at hderiv

private lemma hasDerivAt_nontrivialCubeRootSol_neg {t : ℝ} (ht : t < 0) :
    HasDerivAt nontrivialCubeRootSol (cubeRootField (nontrivialCubeRootSol t)) t := by
  have heq : ∀ᶠ s in nhds t, nontrivialCubeRootSol s = (0 : ℝ) := by
    filter_upwards [eventually_lt_nhds ht] with s hs
    rw [nontrivialCubeRootSol_def, max_eq_right hs.le]
    simp [Real.zero_rpow (by norm_num : (3 : ℝ) / 2 ≠ 0)]
  have h0 : nontrivialCubeRootSol t = 0 := by
    rw [nontrivialCubeRootSol_def, max_eq_right ht.le]
    simp [Real.zero_rpow (by norm_num : (3 : ℝ) / 2 ≠ 0)]
  simpa [h0] using (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq heq

private lemma hasDerivAt_nontrivialCubeRootSol_zero :
    HasDerivAt nontrivialCubeRootSol (cubeRootField (nontrivialCubeRootSol 0)) 0 := by
  rw [nontrivialCubeRootSol_zero, cubeRootField_zero, hasDerivAt_iff_tendsto]
  simp only [nontrivialCubeRootSol_zero, sub_zero, smul_zero]
  have hbound : ∀ s : ℝ, ‖s‖⁻¹ * ‖nontrivialCubeRootSol s‖ ≤
      ((2 : ℝ) / 3) ^ ((3 : ℝ) / 2) * |s| ^ ((1 : ℝ) / 2) := by
    intro s
    rcases le_or_gt s 0 with hs | hs
    · have h0 : nontrivialCubeRootSol s = 0 := by
        rw [nontrivialCubeRootSol_def, max_eq_right hs]
        simp [Real.zero_rpow (by norm_num : (3 : ℝ) / 2 ≠ 0)]
      rw [h0, norm_zero, mul_zero]
      positivity
    · rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hs, nontrivialCubeRootSol_def,
        max_eq_left hs.le, abs_of_pos (Real.rpow_pos_of_pos (by positivity) _)]
      have hsplit : (2 * s / 3) ^ ((3 : ℝ) / 2) =
          ((2 : ℝ) / 3) ^ ((3 : ℝ) / 2) * s ^ ((3 : ℝ) / 2) := by
        rw [show 2 * s / 3 = ((2 : ℝ) / 3) * s by ring,
          Real.mul_rpow (by positivity) hs.le]
      have hpow : s⁻¹ * s ^ ((3 : ℝ) / 2) = s ^ ((1 : ℝ) / 2) := by
        conv_lhs => rw [← Real.rpow_neg_one s]
        rw [← Real.rpow_add hs]
        norm_num
      exact le_of_eq (calc
        s⁻¹ * (2 * s / 3) ^ ((3 : ℝ) / 2)
            = s⁻¹ * (((2 : ℝ) / 3) ^ ((3 : ℝ) / 2) * s ^ ((3 : ℝ) / 2)) := by rw [hsplit]
        _ = ((2 : ℝ) / 3) ^ ((3 : ℝ) / 2) * (s⁻¹ * s ^ ((3 : ℝ) / 2)) := by ring
        _ = ((2 : ℝ) / 3) ^ ((3 : ℝ) / 2) * s ^ ((1 : ℝ) / 2) := by rw [hpow])
  have hlim : Filter.Tendsto (fun s : ℝ ↦ ((2 : ℝ) / 3) ^ ((3 : ℝ) / 2) * |s| ^ ((1 : ℝ) / 2))
      (nhds 0) (nhds 0) := by
    have hcont : Continuous (fun s : ℝ ↦ ((2 : ℝ) / 3) ^ ((3 : ℝ) / 2) * |s| ^ ((1 : ℝ) / 2)) :=
      continuous_const.mul (continuous_abs.rpow_const fun _ ↦ Or.inr (by norm_num))
    simpa [Real.zero_rpow (by norm_num : (1 : ℝ) / 2 ≠ 0)] using hcont.tendsto 0
  exact squeeze_zero (fun s ↦ by positivity) hbound hlim

/-- `nontrivialCubeRootSol` solves `dx/dt = cubeRootField (x t)` everywhere on `ℝ`. -/
theorem hasDerivAt_nontrivialCubeRootSol (t : ℝ) :
    HasDerivAt nontrivialCubeRootSol (cubeRootField (nontrivialCubeRootSol t)) t := by
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · exact hasDerivAt_nontrivialCubeRootSol_neg ht
  · exact hasDerivAt_nontrivialCubeRootSol_zero
  · exact hasDerivAt_nontrivialCubeRootSol_pos ht

/-- `cubeRootField` fails to be Lipschitz on `Metric.ball 0 r` for every `r > 0`. -/
theorem not_lipschitzOn_cubeRootField {r L : ℝ} (hr : 0 < r) :
    ¬ (∀ x ∈ Metric.ball (0 : ℝ) r, ∀ y ∈ Metric.ball (0 : ℝ) r,
      ‖cubeRootField x - cubeRootField y‖ ≤ L * ‖x - y‖) := by
  intro hlip
  let L₀ : ℝ := max L 1
  have hL₀_pos : 0 < L₀ := lt_of_lt_of_le zero_lt_one (le_max_right L 1)
  let x : ℝ := min (r / 2) (1 / (2 * L₀) ^ ((3 : ℝ) / 2))
  have hx_pos : 0 < x := lt_min (by positivity) (by positivity)
  have hx_lt_r : x < r := (min_le_left _ _).trans_lt (by linarith)
  have hx_mem : x ∈ Metric.ball (0 : ℝ) r := by
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_pos hx_pos]
    exact hx_lt_r
  have h0_mem : (0 : ℝ) ∈ Metric.ball (0 : ℝ) r := Metric.mem_ball_self hr
  have hbound := hlip x hx_mem 0 h0_mem
  rw [cubeRootField_zero, sub_zero, sub_zero, cubeRootField_eq_rpow_of_nonneg hx_pos.le,
    Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hx_pos _),
    abs_of_pos hx_pos] at hbound
  have hx_le : x ≤ 1 / (2 * L₀) ^ ((3 : ℝ) / 2) := min_le_right _ _
  have hrpow_le : x ^ ((2 : ℝ) / 3) ≤ 1 / (2 * L₀) := by
    calc
      x ^ ((2 : ℝ) / 3) ≤ (1 / (2 * L₀) ^ ((3 : ℝ) / 2)) ^ ((2 : ℝ) / 3) :=
        Real.rpow_le_rpow hx_pos.le hx_le (by norm_num)
      _ = 1 ^ ((2 : ℝ) / 3) / ((2 * L₀) ^ ((3 : ℝ) / 2)) ^ ((2 : ℝ) / 3) :=
        Real.div_rpow zero_le_one (by positivity) _
      _ = 1 / (2 * L₀) := by
        rw [Real.one_rpow, ← Real.rpow_mul (by positivity)]
        norm_num
  have hsplit : x = x ^ ((1 : ℝ) / 3) * x ^ ((2 : ℝ) / 3) := by
    rw [← Real.rpow_add hx_pos]
    norm_num
  have hlt : L * x < x ^ ((1 : ℝ) / 3) := by
    calc
      L * x ≤ L₀ * x := mul_le_mul_of_nonneg_right (le_max_left L 1) hx_pos.le
      _ = L₀ * (x ^ ((1 : ℝ) / 3) * x ^ ((2 : ℝ) / 3)) := by rw [← hsplit]
      _ = x ^ ((1 : ℝ) / 3) * (L₀ * x ^ ((2 : ℝ) / 3)) := by ring
      _ ≤ x ^ ((1 : ℝ) / 3) * (L₀ * (1 / (2 * L₀))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hrpow_le hL₀_pos.le)
          (Real.rpow_nonneg hx_pos.le _)
      _ = (1 / 2) * x ^ ((1 : ℝ) / 3) := by
        have hne : L₀ ≠ 0 := hL₀_pos.ne'
        field_simp
      _ < x ^ ((1 : ℝ) / 3) := by
        have hpos3 : 0 < x ^ ((1 : ℝ) / 3) := Real.rpow_pos_of_pos hx_pos _
        linarith
  linarith

/-- Starting from `0`, every `N`-step Euler iterate of `cubeRootField` remains `0`. -/
theorem iterate_eulerStep_cubeRootField_zero (Δt : ℝ) (N : ℕ) :
    (eulerStep cubeRootField Δt)^[N] 0 = 0 := by
  induction N with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, eulerStep_apply, cubeRootField_zero, smul_zero, add_zero]

/-- Starting from `0`, every `N`-step RK4 iterate of `cubeRootField` remains `0`. -/
theorem iterate_rk4Step_cubeRootField_zero (Δt : ℝ) (N : ℕ) :
    (rk4Step cubeRootField Δt)^[N] 0 = 0 := by
  induction N with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, rk4Step_def, rk4Stage4_def, rk4Stage3_def,
      rk4Stage2_def, rk4Stage1_def]
    simp only [cubeRootField_zero, smul_zero, add_zero]

end Example1

/-! ### Theorems 1 & 2 and Remark 1: One-Step Bounds for Euler and RK4 -/

section OneStepBounds

/-- Affine Lipschitz-plus-discontinuity bound on a subset `D`:
`‖f x - f y‖ ≤ L * ‖x - y‖ + M` for all `x, y ∈ D`. -/
def IsAffinelyBoundedOn {E : Type*} [SeminormedAddCommGroup E]
    (f : E → E) (D : Set E) (L M : ℝ) : Prop :=
  ∀ x ∈ D, ∀ y ∈ D, ‖f x - f y‖ ≤ L * ‖x - y‖ + M

/-- Definitional unfolding of `IsAffinelyBoundedOn`. -/
lemma isAffinelyBoundedOn_def {E : Type*} [SeminormedAddCommGroup E]
    (f : E → E) (D : Set E) (L M : ℝ) :
    IsAffinelyBoundedOn f D L M = ∀ x ∈ D, ∀ y ∈ D, ‖f x - f y‖ ≤ L * ‖x - y‖ + M := rfl

/-- Characterization of `IsAffinelyBoundedOn`. -/
@[simp, grind =] lemma isAffinelyBoundedOn_iff {E : Type*} [SeminormedAddCommGroup E]
    {f : E → E} {D : Set E} {L M : ℝ} :
    IsAffinelyBoundedOn f D L M ↔ ∀ x ∈ D, ∀ y ∈ D, ‖f x - f y‖ ≤ L * ‖x - y‖ + M := Iff.rfl

/-- Global affine Lipschitz-plus-discontinuity bound on `E`:
`‖f x - f y‖ ≤ L * ‖x - y‖ + M` for all `x, y : E`. -/
def IsAffinelyBounded {E : Type*} [SeminormedAddCommGroup E]
    (f : E → E) (L M : ℝ) : Prop :=
  IsAffinelyBoundedOn f Set.univ L M

/-- Definitional unfolding of `IsAffinelyBounded`. -/
lemma isAffinelyBounded_def {E : Type*} [SeminormedAddCommGroup E]
    (f : E → E) (L M : ℝ) :
    IsAffinelyBounded f L M = IsAffinelyBoundedOn f Set.univ L M := rfl

/-- Pointwise characterization of `IsAffinelyBounded`. -/
@[simp, grind =] lemma isAffinelyBounded_iff {E : Type*} [SeminormedAddCommGroup E]
    {f : E → E} {L M : ℝ} :
    IsAffinelyBounded f L M ↔ ∀ x y : E, ‖f x - f y‖ ≤ L * ‖x - y‖ + M := by
  simp [IsAffinelyBounded, IsAffinelyBoundedOn]

/-- Step-size amplification factor
`α = Δt * (1 + L * Δt / 2 + (L * Δt) ^ 2 / 6 + (L * Δt) ^ 3 / 24)`. -/
noncomputable def rk4Amplification (L Δt : ℝ) : ℝ :=
  Δt * (1 + L * Δt / 2 + (L * Δt) ^ 2 / 6 + (L * Δt) ^ 3 / 24)

/-- Definitional unfolding of `rk4Amplification`. -/
lemma rk4Amplification_def (L Δt : ℝ) :
    rk4Amplification L Δt = Δt * (1 + L * Δt / 2 + (L * Δt) ^ 2 / 6 + (L * Δt) ^ 3 / 24) := rfl

/-- Fourth-order truncated exponential Lipschitz factor
`1 + L * Δt + (L * Δt) ^ 2 / 2 + (L * Δt) ^ 3 / 6 + (L * Δt) ^ 4 / 24`. -/
noncomputable def rk4LipschitzFactor (L Δt : ℝ) : ℝ :=
  1 + L * Δt + (L * Δt) ^ 2 / 2 + (L * Δt) ^ 3 / 6 + (L * Δt) ^ 4 / 24

/-- Definitional unfolding of `rk4LipschitzFactor`. -/
lemma rk4LipschitzFactor_def (L Δt : ℝ) :
    rk4LipschitzFactor L Δt =
      1 + L * Δt + (L * Δt) ^ 2 / 2 + (L * Δt) ^ 3 / 6 + (L * Δt) ^ 4 / 24 := rfl

/-- Algebraic identity `1 + L * α = rk4LipschitzFactor L Δt`. -/
theorem one_add_mul_rk4Amplification (L Δt : ℝ) :
    1 + L * rk4Amplification L Δt = rk4LipschitzFactor L Δt := by
  rw [rk4Amplification_def, rk4LipschitzFactor_def]
  ring

/-- Non-negativity of `rk4Amplification` for `0 ≤ L` and `0 ≤ Δt`. -/
theorem rk4Amplification_nonneg {L Δt : ℝ} (hL : 0 ≤ L) (hΔt : 0 ≤ Δt) :
    0 ≤ rk4Amplification L Δt := by
  rw [rk4Amplification_def]
  positivity

/-- Lower bound `1 ≤ rk4LipschitzFactor L Δt` for `0 ≤ L` and `0 ≤ Δt` (`Remark 1`). -/
theorem one_le_rk4LipschitzFactor {L Δt : ℝ} (hL : 0 ≤ L) (hΔt : 0 ≤ Δt) :
    1 ≤ rk4LipschitzFactor L Δt := by
  rw [← one_add_mul_rk4Amplification]
  linarith [mul_nonneg hL (rk4Amplification_nonneg hL hΔt)]

/-- At `Δt = 0`, `rk4Amplification L 0 = 0` (`Remark 1`). -/
@[simp, grind =] lemma rk4Amplification_zero_dt (L : ℝ) : rk4Amplification L 0 = 0 := by
  simp [rk4Amplification_def]

/-- At `Δt = 0`, `rk4LipschitzFactor L 0 = 1` (`Remark 1`). -/
@[simp, grind =] lemma rk4LipschitzFactor_zero_dt (L : ℝ) : rk4LipschitzFactor L 0 = 1 := by
  simp [rk4LipschitzFactor_def]

section Normed

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- At `Δt = 0`, `eulerStep f 0` is the identity map (`Remark 1`). -/
theorem eulerStep_zero_dt (f : E → E) (x : E) : eulerStep f 0 x = x := by
  simp [eulerStep]

/-- At `Δt = 0`, `rk4Step f 0` is the identity map (`Remark 1`). -/
@[simp, grind =] lemma rk4Step_zero_dt (f : E → E) (x : E) : rk4Step f 0 x = x := by
  simp [rk4Step_def]

/-- Sufficient interior-ball condition ensuring all four RK4 stages remain in `Metric.ball 0 r`
when `‖f z‖ ≤ B` on `Metric.ball 0 r`. -/
theorem rk4StagesIn_ball_of_norm_le {f : E → E} {r B Δt : ℝ} {x : E}
    (hΔt : 0 ≤ Δt) (hB : 0 ≤ B)
    (hfB : ∀ z ∈ Metric.ball (0 : E) r, ‖f z‖ ≤ B)
    (hx : ‖x‖ + Δt * B < r) :
    RK4StagesIn f Δt (Metric.ball (0 : E) r) x := by
  have hx0 : x ∈ Metric.ball (0 : E) r := by
    rw [Metric.mem_ball, dist_zero_right]
    linarith [mul_nonneg hΔt hB]
  have hk1 : ‖rk4Stage1 f x‖ ≤ B := hfB x hx0
  have hx1 : x + (Δt / 2) • rk4Stage1 f x ∈ Metric.ball (0 : E) r := by
    rw [Metric.mem_ball, dist_zero_right]
    calc
      ‖x + (Δt / 2) • rk4Stage1 f x‖
          ≤ ‖x‖ + ‖(Δt / 2) • rk4Stage1 f x‖ := norm_add_le _ _
      _ = ‖x‖ + (Δt / 2) * ‖rk4Stage1 f x‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      _ ≤ ‖x‖ + (Δt / 2) * B := by gcongr
      _ ≤ ‖x‖ + Δt * B := by nlinarith
      _ < r := hx
  have hk2 : ‖rk4Stage2 f Δt x‖ ≤ B := hfB _ hx1
  have hx2 : x + (Δt / 2) • rk4Stage2 f Δt x ∈ Metric.ball (0 : E) r := by
    rw [Metric.mem_ball, dist_zero_right]
    calc
      ‖x + (Δt / 2) • rk4Stage2 f Δt x‖
          ≤ ‖x‖ + ‖(Δt / 2) • rk4Stage2 f Δt x‖ := norm_add_le _ _
      _ = ‖x‖ + (Δt / 2) * ‖rk4Stage2 f Δt x‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      _ ≤ ‖x‖ + (Δt / 2) * B := by gcongr
      _ ≤ ‖x‖ + Δt * B := by nlinarith
      _ < r := hx
  have hk3 : ‖rk4Stage3 f Δt x‖ ≤ B := hfB _ hx2
  have hx3 : x + Δt • rk4Stage3 f Δt x ∈ Metric.ball (0 : E) r := by
    rw [Metric.mem_ball, dist_zero_right]
    calc
      ‖x + Δt • rk4Stage3 f Δt x‖
          ≤ ‖x‖ + ‖Δt • rk4Stage3 f Δt x‖ := norm_add_le _ _
      _ = ‖x‖ + Δt * ‖rk4Stage3 f Δt x‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hΔt]
      _ ≤ ‖x‖ + Δt * B := by gcongr
      _ < r := hx
  exact ⟨hx0, hx1, hx2, hx3⟩

/-- **Theorem 2 (Euler bound on `D`, `eq:phi_el_bound`)**: if `‖f x - f y‖ ≤ L * ‖x - y‖ + M` on `D`
and `0 ≤ Δt`, then `‖Φ_Euler(Δt, x) - Φ_Euler(Δt, y)‖ ≤ (1 + L * Δt) * ‖x - y‖ + Δt * M`. -/
theorem norm_eulerStep_sub_le_on {f : E → E} {D : Set E} {L M Δt : ℝ} {x y : E}
    (hΔt : 0 ≤ Δt) (hf : IsAffinelyBoundedOn f D L M) (hx : x ∈ D) (hy : y ∈ D) :
    ‖eulerStep f Δt x - eulerStep f Δt y‖ ≤ (1 + L * Δt) * ‖x - y‖ + Δt * M := by
  have hsplit : eulerStep f Δt x - eulerStep f Δt y = (x - y) + Δt • (f x - f y) := by
    rw [eulerStep_apply, eulerStep_apply, smul_sub]
    abel
  rw [hsplit]
  calc
    ‖(x - y) + Δt • (f x - f y)‖
        ≤ ‖x - y‖ + ‖Δt • (f x - f y)‖ := norm_add_le _ _
    _ = ‖x - y‖ + Δt * ‖f x - f y‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hΔt]
    _ ≤ ‖x - y‖ + Δt * (L * ‖x - y‖ + M) := by
      have hxy := hf x hx y hy
      gcongr
    _ = (1 + L * Δt) * ‖x - y‖ + Δt * M := by ring

/-- **Theorem 2 (Global Euler bound)**: global version of `norm_eulerStep_sub_le_on`. -/
theorem norm_eulerStep_sub_le {f : E → E} {L M Δt : ℝ}
    (hΔt : 0 ≤ Δt) (hf : IsAffinelyBounded f L M) (x y : E) :
    ‖eulerStep f Δt x - eulerStep f Δt y‖ ≤ (1 + L * Δt) * ‖x - y‖ + Δt * M :=
  norm_eulerStep_sub_le_on hΔt hf (Set.mem_univ x) (Set.mem_univ y)

private lemma norm_stage_shift_sub_le {f : E → E} {D : Set E} {L M c : ℝ}
    {x y ux uy : E} (hc : 0 ≤ c) (hL : 0 ≤ L)
    (hf : IsAffinelyBoundedOn f D L M) (hux : x + c • ux ∈ D) (huy : y + c • uy ∈ D) :
    ‖f (x + c • ux) - f (y + c • uy)‖ ≤ L * (‖x - y‖ + c * ‖ux - uy‖) + M := by
  have hshift : (x + c • ux) - (y + c • uy) = (x - y) + c • (ux - uy) := by
    rw [smul_sub]
    abel
  have hdist : ‖(x + c • ux) - (y + c • uy)‖ ≤ ‖x - y‖ + c * ‖ux - uy‖ := by
    rw [hshift]
    calc
      ‖(x - y) + c • (ux - uy)‖
          ≤ ‖x - y‖ + ‖c • (ux - uy)‖ := norm_add_le _ _
      _ = ‖x - y‖ + c * ‖ux - uy‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hc]
  calc
    ‖f (x + c • ux) - f (y + c • uy)‖
        ≤ L * ‖(x + c • ux) - (y + c • uy)‖ + M := hf _ hux _ huy
    _ ≤ L * (‖x - y‖ + c * ‖ux - uy‖) + M := by gcongr

/-- **Theorem 2 (RK4 bound on `D`, `eq:phi_rk_bound`)**: if `0 ≤ L`, `0 ≤ Δt`,
`‖f u - f v‖ ≤ L * ‖u - v‖ + M` on `D`, and all intermediate RK4 stages of `x` and `y` lie in `D`,
then `‖Φ_RK(Δt, x) - Φ_RK(Δt, y)‖ ≤ (1 + L * α) * ‖x - y‖ + α * M`
with `α = rk4Amplification L Δt`. -/
theorem norm_rk4Step_sub_le_on {f : E → E} {D : Set E} {L M Δt : ℝ} {x y : E}
    (hL : 0 ≤ L) (hΔt : 0 ≤ Δt) (hf : IsAffinelyBoundedOn f D L M)
    (hx : RK4StagesIn f Δt D x) (hy : RK4StagesIn f Δt D y) :
    ‖rk4Step f Δt x - rk4Step f Δt y‖ ≤
      (1 + L * rk4Amplification L Δt) * ‖x - y‖ + rk4Amplification L Δt * M := by
  set d := ‖x - y‖
  set dk₁ := ‖rk4Stage1 f x - rk4Stage1 f y‖
  set dk₂ := ‖rk4Stage2 f Δt x - rk4Stage2 f Δt y‖
  set dk₃ := ‖rk4Stage3 f Δt x - rk4Stage3 f Δt y‖
  set dk₄ := ‖rk4Stage4 f Δt x - rk4Stage4 f Δt y‖
  have h1 : dk₁ ≤ L * d + M := hf x hx.1 y hy.1
  have h2 : dk₂ ≤ L * (1 + L * Δt / 2) * d + (1 + L * Δt / 2) * M := by
    have hraw : dk₂ ≤ L * (d + Δt / 2 * dk₁) + M :=
      norm_stage_shift_sub_le (by positivity : 0 ≤ Δt / 2) hL hf hx.2.1 hy.2.1
    calc
      dk₂ ≤ L * (d + Δt / 2 * dk₁) + M := hraw
      _ ≤ L * (d + Δt / 2 * (L * d + M)) + M := by gcongr
      _ = L * (1 + L * Δt / 2) * d + (1 + L * Δt / 2) * M := by ring
  have h3 : dk₃ ≤ L * (1 + L * Δt / 2 + L ^ 2 * Δt ^ 2 / 4) * d +
      (1 + L * Δt / 2 + L ^ 2 * Δt ^ 2 / 4) * M := by
    have hraw : dk₃ ≤ L * (d + Δt / 2 * dk₂) + M :=
      norm_stage_shift_sub_le (by positivity : 0 ≤ Δt / 2) hL hf hx.2.2.1 hy.2.2.1
    calc
      dk₃ ≤ L * (d + Δt / 2 * dk₂) + M := hraw
      _ ≤ L * (d + Δt / 2 * (L * (1 + L * Δt / 2) * d + (1 + L * Δt / 2) * M)) + M := by
        gcongr
      _ = L * (1 + L * Δt / 2 + L ^ 2 * Δt ^ 2 / 4) * d +
          (1 + L * Δt / 2 + L ^ 2 * Δt ^ 2 / 4) * M := by ring
  have h4 : dk₄ ≤ L * (1 + L * Δt + L ^ 2 * Δt ^ 2 / 2 + L ^ 3 * Δt ^ 3 / 4) * d +
      (1 + L * Δt + L ^ 2 * Δt ^ 2 / 2 + L ^ 3 * Δt ^ 3 / 4) * M := by
    have hraw : dk₄ ≤ L * (d + Δt * dk₃) + M :=
      norm_stage_shift_sub_le hΔt hL hf hx.2.2.2 hy.2.2.2
    calc
      dk₄ ≤ L * (d + Δt * dk₃) + M := hraw
      _ ≤ L * (d + Δt * (L * (1 + L * Δt / 2 + L ^ 2 * Δt ^ 2 / 4) * d +
          (1 + L * Δt / 2 + L ^ 2 * Δt ^ 2 / 4) * M)) + M := by gcongr
      _ = L * (1 + L * Δt + L ^ 2 * Δt ^ 2 / 2 + L ^ 3 * Δt ^ 3 / 4) * d +
          (1 + L * Δt + L ^ 2 * Δt ^ 2 / 2 + L ^ 3 * Δt ^ 3 / 4) * M := by ring
  set S : E := (rk4Stage1 f x - rk4Stage1 f y) +
      (2 : ℝ) • (rk4Stage2 f Δt x - rk4Stage2 f Δt y) +
      (2 : ℝ) • (rk4Stage3 f Δt x - rk4Stage3 f Δt y) +
      (rk4Stage4 f Δt x - rk4Stage4 f Δt y)
  have hsplit : rk4Step f Δt x - rk4Step f Δt y = (x - y) + (Δt / 6) • S := by
    rw [rk4Step_def, rk4Step_def]
    dsimp only [S]
    module
  have hsum : ‖S‖ ≤ dk₁ + 2 * dk₂ + 2 * dk₃ + dk₄ := by
    dsimp only [S]
    have htri1 := norm_add_le ((rk4Stage1 f x - rk4Stage1 f y) +
        (2 : ℝ) • (rk4Stage2 f Δt x - rk4Stage2 f Δt y) +
        (2 : ℝ) • (rk4Stage3 f Δt x - rk4Stage3 f Δt y))
      (rk4Stage4 f Δt x - rk4Stage4 f Δt y)
    have htri2 := norm_add_le ((rk4Stage1 f x - rk4Stage1 f y) +
        (2 : ℝ) • (rk4Stage2 f Δt x - rk4Stage2 f Δt y))
      ((2 : ℝ) • (rk4Stage3 f Δt x - rk4Stage3 f Δt y))
    have htri3 := norm_add_le (rk4Stage1 f x - rk4Stage1 f y)
      ((2 : ℝ) • (rk4Stage2 f Δt x - rk4Stage2 f Δt y))
    have h2n : ‖(2 : ℝ) • (rk4Stage2 f Δt x - rk4Stage2 f Δt y)‖ = 2 * dk₂ := by
      simp [dk₂, norm_smul]
    have h3n : ‖(2 : ℝ) • (rk4Stage3 f Δt x - rk4Stage3 f Δt y)‖ = 2 * dk₃ := by
      simp [dk₃, norm_smul]
    dsimp only [dk₁, dk₄]
    linarith
  have hstep : ‖rk4Step f Δt x - rk4Step f Δt y‖ ≤
      d + (Δt / 6) * (dk₁ + 2 * dk₂ + 2 * dk₃ + dk₄) := by
    rw [hsplit]
    calc
      ‖(x - y) + (Δt / 6) • S‖ ≤ d + ‖(Δt / 6) • S‖ := norm_add_le _ _
      _ = d + (Δt / 6) * ‖S‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      _ ≤ d + (Δt / 6) * (dk₁ + 2 * dk₂ + 2 * dk₃ + dk₄) := by gcongr
  have hcomb : d + (Δt / 6) * (dk₁ + 2 * dk₂ + 2 * dk₃ + dk₄) ≤
      (1 + L * rk4Amplification L Δt) * d + rk4Amplification L Δt * M := by
    rw [rk4Amplification_def]
    nlinarith
  exact hstep.trans hcomb

/-- **Theorem 2 (RK4 bound on open ball `Metric.ball 0 r`)**: if `‖f z‖ ≤ B` and
`‖f u - f v‖ ≤ L * ‖u - v‖ + M` on `Metric.ball 0 r`, then the RK4 bound holds for all `x, y`
with `‖x‖ + Δt * B < r` and `‖y‖ + Δt * B < r`. -/
theorem norm_rk4Step_sub_le_ball {f : E → E} {r B L M Δt : ℝ} {x y : E}
    (hL : 0 ≤ L) (hΔt : 0 ≤ Δt) (hB : 0 ≤ B)
    (hfB : ∀ z ∈ Metric.ball (0 : E) r, ‖f z‖ ≤ B)
    (hf : IsAffinelyBoundedOn f (Metric.ball (0 : E) r) L M)
    (hx : ‖x‖ + Δt * B < r) (hy : ‖y‖ + Δt * B < r) :
    ‖rk4Step f Δt x - rk4Step f Δt y‖ ≤
      (1 + L * rk4Amplification L Δt) * ‖x - y‖ + rk4Amplification L Δt * M :=
  norm_rk4Step_sub_le_on hL hΔt hf
    (rk4StagesIn_ball_of_norm_le hΔt hB hfB hx)
    (rk4StagesIn_ball_of_norm_le hΔt hB hfB hy)

/-- **Theorem 2 (Global RK4 bound)**: global version of `norm_rk4Step_sub_le_on`. -/
theorem norm_rk4Step_sub_le {f : E → E} {L M Δt : ℝ}
    (hL : 0 ≤ L) (hΔt : 0 ≤ Δt) (hf : IsAffinelyBounded f L M) (x y : E) :
    ‖rk4Step f Δt x - rk4Step f Δt y‖ ≤
      (1 + L * rk4Amplification L Δt) * ‖x - y‖ + rk4Amplification L Δt * M :=
  norm_rk4Step_sub_le_on hL hΔt hf
    ((rk4StagesIn_univ f Δt x).2 trivial)
    ((rk4StagesIn_univ f Δt y).2 trivial)

/-- **Theorem 1 (Euler Lipschitz condition on `D`)**: when `‖f x - f y‖ ≤ L * ‖x - y‖` on `D`,
`‖Φ_Euler(Δt, x) - Φ_Euler(Δt, y)‖ ≤ (1 + L * Δt) * ‖x - y‖`. -/
theorem norm_eulerStep_sub_le_of_lipschitz_on {f : E → E} {D : Set E} {L Δt : ℝ} {x y : E}
    (hΔt : 0 ≤ Δt) (hf : ∀ u ∈ D, ∀ v ∈ D, ‖f u - f v‖ ≤ L * ‖u - v‖)
    (hx : x ∈ D) (hy : y ∈ D) :
    ‖eulerStep f Δt x - eulerStep f Δt y‖ ≤ (1 + L * Δt) * ‖x - y‖ := by
  have haff : IsAffinelyBoundedOn f D L 0 := fun u hu v hv ↦ by simpa using hf u hu v hv
  simpa using norm_eulerStep_sub_le_on hΔt haff hx hy

/-- **Theorem 1 (Global Euler Lipschitz condition)**: global version of
`norm_eulerStep_sub_le_of_lipschitz_on`. -/
theorem norm_eulerStep_sub_le_of_lipschitz {f : E → E} {L Δt : ℝ}
    (hΔt : 0 ≤ Δt) (hf : ∀ u v : E, ‖f u - f v‖ ≤ L * ‖u - v‖) (x y : E) :
    ‖eulerStep f Δt x - eulerStep f Δt y‖ ≤ (1 + L * Δt) * ‖x - y‖ :=
  norm_eulerStep_sub_le_of_lipschitz_on hΔt (fun u _ v _ ↦ hf u v) (Set.mem_univ x) (Set.mem_univ y)

/-- **Theorem 1 (RK4 Lipschitz condition on `D`)**: when `‖f u - f v‖ ≤ L * ‖u - v‖` on `D`
and the RK4 stage points of `x` and `y` lie in `D`,
`‖Φ_RK(Δt, x) - Φ_RK(Δt, y)‖ ≤ rk4LipschitzFactor L Δt * ‖x - y‖`. -/
theorem norm_rk4Step_sub_le_of_lipschitz_on {f : E → E} {D : Set E} {L Δt : ℝ} {x y : E}
    (hL : 0 ≤ L) (hΔt : 0 ≤ Δt) (hf : ∀ u ∈ D, ∀ v ∈ D, ‖f u - f v‖ ≤ L * ‖u - v‖)
    (hx : RK4StagesIn f Δt D x) (hy : RK4StagesIn f Δt D y) :
    ‖rk4Step f Δt x - rk4Step f Δt y‖ ≤ rk4LipschitzFactor L Δt * ‖x - y‖ := by
  have haff : IsAffinelyBoundedOn f D L 0 := fun u hu v hv ↦ by simpa using hf u hu v hv
  have h := norm_rk4Step_sub_le_on hL hΔt haff hx hy
  rwa [mul_zero, add_zero, one_add_mul_rk4Amplification] at h

/-- **Theorem 1 (Global RK4 Lipschitz condition)**: global version of
`norm_rk4Step_sub_le_of_lipschitz_on`. -/
theorem norm_rk4Step_sub_le_of_lipschitz {f : E → E} {L Δt : ℝ}
    (hL : 0 ≤ L) (hΔt : 0 ≤ Δt) (hf : ∀ u v : E, ‖f u - f v‖ ≤ L * ‖u - v‖) (x y : E) :
    ‖rk4Step f Δt x - rk4Step f Δt y‖ ≤ rk4LipschitzFactor L Δt * ‖x - y‖ :=
  norm_rk4Step_sub_le_of_lipschitz_on hL hΔt (fun u _ v _ ↦ hf u v)
    ((rk4StagesIn_univ f Δt x).2 trivial)
    ((rk4StagesIn_univ f Δt y).2 trivial)

end Normed

end OneStepBounds

/-! ### Example 2: Discontinuous Cubic System `dx/dt = -2 sgn(x) + x^3 / 3` -/

section Example2

/-- Discontinuous benchmark vector field `f(x) = -2 sgn(x) + x^3 / 3` (`Example 2`). -/
noncomputable def sgnCubicField (x : ℝ) : ℝ :=
  -2 * realSgn x + x ^ 3 / 3

/-- Definitional unfolding of `sgnCubicField`. -/
lemma sgnCubicField_def (x : ℝ) : sgnCubicField x = -2 * realSgn x + x ^ 3 / 3 := rfl

private lemma cube_bounds_of_pos_lt {z : ℝ} (hz0 : 0 < z) (hz : z < 3 / 2) :
    0 < z ^ 3 ∧ z ^ 3 < 27 / 8 := by
  have hz2 : z ^ 2 < 9 / 4 := by nlinarith
  exact ⟨by positivity, by nlinarith⟩

private lemma cube_bounds_of_neg_gt {z : ℝ} (hz0 : z < 0) (hz : -(3 / 2) < z) :
    -(27 / 8) < z ^ 3 ∧ z ^ 3 < 0 := by
  have hpos := cube_bounds_of_pos_lt (neg_pos.mpr hz0) (by linarith)
  have hneg : (-z) ^ 3 = -z ^ 3 := by ring
  rw [hneg] at hpos
  exact ⟨by linarith, by linarith⟩

private lemma abs_sgnCubicField_le_of_abs_lt {x : ℝ} (hx : |x| < 3 / 2) :
    |sgnCubicField x| ≤ 25 / 8 := by
  have hsgn : |realSgn x| ≤ 1 := by
    simp only [realSgn_def]
    split_ifs <;> norm_num
  have hpow : |x| ^ 3 ≤ 27 / 8 := by
    have h0 : 0 ≤ |x| := abs_nonneg x
    have h2 : |x| ^ 2 ≤ 9 / 4 := by nlinarith
    nlinarith
  rw [sgnCubicField_def]
  calc
    |-2 * realSgn x + x ^ 3 / 3|
        ≤ |-2 * realSgn x| + |x ^ 3 / 3| := abs_add_le _ _
    _ = 2 * |realSgn x| + |x| ^ 3 / 3 := by
      rw [abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_div, abs_pow,
        abs_of_pos (by norm_num : (0 : ℝ) < 3)]
    _ ≤ 2 * 1 + (27 / 8) / 3 := by gcongr
    _ = 25 / 8 := by norm_num

private lemma abs_sgnCubicField_sub_le_four {x y : ℝ} (hx : |x| < 3 / 2) (hy : |y| < 3 / 2) :
    |sgnCubicField x - sgnCubicField y| ≤ 4 := by
  have hx_lt : -(3 / 2) < x ∧ x < 3 / 2 := abs_lt.mp hx
  have hy_lt : -(3 / 2) < y ∧ y < 3 / 2 := abs_lt.mp hy
  have h0_val : sgnCubicField 0 = 0 := by simp [sgnCubicField_def]
  rcases lt_trichotomy x 0 with hx_neg | rfl | hx_pos <;>
    rcases lt_trichotomy y 0 with hy_neg | rfl | hy_pos
  · have hx3 := cube_bounds_of_neg_gt hx_neg hx_lt.1
    have hy3 := cube_bounds_of_neg_gt hy_neg hy_lt.1
    rw [sgnCubicField_def, sgnCubicField_def, realSgn_of_neg hx_neg, realSgn_of_neg hy_neg, abs_le]
    constructor <;> linarith
  · rw [h0_val, sub_zero]
    exact (abs_sgnCubicField_le_of_abs_lt hx).trans (by norm_num)
  · have hx3 := cube_bounds_of_neg_gt hx_neg hx_lt.1
    have hy3 := cube_bounds_of_pos_lt hy_pos hy_lt.2
    rw [sgnCubicField_def, sgnCubicField_def, realSgn_of_neg hx_neg, realSgn_of_pos hy_pos, abs_le]
    constructor <;> linarith
  · rw [h0_val, zero_sub, abs_neg]
    exact (abs_sgnCubicField_le_of_abs_lt hy).trans (by norm_num)
  · simp
  · rw [h0_val, zero_sub, abs_neg]
    exact (abs_sgnCubicField_le_of_abs_lt hy).trans (by norm_num)
  · have hx3 := cube_bounds_of_pos_lt hx_pos hx_lt.2
    have hy3 := cube_bounds_of_neg_gt hy_neg hy_lt.1
    rw [sgnCubicField_def, sgnCubicField_def, realSgn_of_pos hx_pos, realSgn_of_neg hy_neg, abs_le]
    constructor <;> linarith
  · rw [h0_val, sub_zero]
    exact (abs_sgnCubicField_le_of_abs_lt hx).trans (by norm_num)
  · have hx3 := cube_bounds_of_pos_lt hx_pos hx_lt.2
    have hy3 := cube_bounds_of_pos_lt hy_pos hy_lt.2
    rw [sgnCubicField_def, sgnCubicField_def, realSgn_of_pos hx_pos, realSgn_of_pos hy_pos, abs_le]
    constructor <;> linarith

/-- **Example 2 (`\label{example:sgn_cubic}`)**: on `Metric.ball 0 (3 / 2)`, `sgnCubicField`
satisfies `‖f x - f y‖ ≤ (3 / 4) * ‖x - y‖ + 4` (`L = 3 / 4`, `M = 4`). -/
theorem sgnCubicField_isAffinelyBoundedOn :
    IsAffinelyBoundedOn sgnCubicField (Metric.ball (0 : ℝ) (3 / 2)) (3 / 4) 4 := by
  intro x hx y hy
  rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hx hy
  rw [Real.norm_eq_abs, Real.norm_eq_abs]
  linarith [abs_sgnCubicField_sub_le_four hx hy, abs_nonneg (x - y)]

/-- Exact rational value of `rk4Amplification (3 / 4) (1 / 100)` (`Example 2`). -/
theorem rk4Amplification_sgnCubic_dt001 :
    rk4Amplification (3 / 4) (1 / 100) = 513924809 / 51200000000 := by
  rw [rk4Amplification_def]
  norm_num

/-- Tight rational enclosure `1.0075 < 1 + L * α < 1.0076` for `L = 3 / 4`, `Δt = 0.01`
(`Example 2`). -/
theorem one_add_mul_rk4Amplification_sgnCubic_bounds :
    10075 / 10000 < 1 + (3 / 4) * rk4Amplification (3 / 4) (1 / 100) ∧
      1 + (3 / 4) * rk4Amplification (3 / 4) (1 / 100) < 10076 / 10000 := by
  rw [rk4Amplification_sgnCubic_dt001]
  constructor <;> norm_num

/-- Tight rational enclosure `0.040 < α * M < 0.0402` for `L = 3 / 4`, `M = 4`, `Δt = 0.01`
(`Example 2`). -/
theorem four_mul_rk4Amplification_sgnCubic_bounds :
    40 / 1000 < 4 * rk4Amplification (3 / 4) (1 / 100) ∧
      4 * rk4Amplification (3 / 4) (1 / 100) < 402 / 10000 := by
  rw [rk4Amplification_sgnCubic_dt001]
  constructor <;> norm_num

/-- Tight rational enclosure for `α` at `Δt = 0.001` (`Example 2`, line 333). -/
theorem rk4Amplification_sgnCubic_dt0001_bounds :
    1 / 1000 < rk4Amplification (3 / 4) (1 / 1000) ∧
      rk4Amplification (3 / 4) (1 / 1000) < 1001 / 1000000 := by
  rw [rk4Amplification_def]
  constructor <;> norm_num

/-- Tight rational enclosure `0.606 < α < 0.607` for `α` at `Δt = 0.5` (`Example 2`, line 333). -/
theorem rk4Amplification_sgnCubic_dt05_bounds :
    606 / 1000 < rk4Amplification (3 / 4) (1 / 2) ∧
      rk4Amplification (3 / 4) (1 / 2) < 607 / 1000 := by
  rw [rk4Amplification_def]
  constructor <;> norm_num

end Example2

end Papers.arxiv_2311_11372
