module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bingyin Zhang, Hongfei Fu, "An efficient
   two-grid fourth-order compact difference scheme with variable-step BDF2 method for the
   semilinear parabolic equation", arXiv:2310.09599, https://arxiv.org/abs/2310.09599, DOI:
   https://doi.org/10.1051/m2an/2024008. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2310_09599.TwoGridScheme
public import Papers.arxiv_2310_09599.PeriodicScheme

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic

/-!
# Joint Non-Vacuity Witness for the Dirichlet and Periodic Two-Grid Schemes (`arXiv:2310.09599`)

This module constructs a single explicit, non-degenerate, nonlinear, space- and time-varying
Allen–Cahn parabolic problem on `[0, 1]^2 \times [0, 10^{-3}]` with cubic reaction
`f(w) = w - w^3`, exact solution
`u(x, y, s) = 10^{-9} \sin(s) \sin(2\pi x) \sin(2\pi y)`,
strictly nonuniform variable-step time mesh `\tau_1 = 1/3000`, `\tau_2 = 2/3000` (`N = 2`,
step ratio `r_2 = 2 < 4.8645`), coarse grid `4 \times 4`, and fine grid `8 \times 8`, and
verifies simultaneously all joint hypotheses of both main theorems:

- `allenCahn_nonvacuity_dirichlet`: invokes `thm_conver_fine_wellposed` for the Dirichlet
  two-grid compact BDF2 scheme.
- `allenCahn_nonvacuity_periodic`: invokes `thmp_conver_non` on the exact same Allen–Cahn
  witness for the periodic two-grid compact BDF2 scheme.

All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2310_09599

open NumericalAnalysis NumericalAnalysis.VariableBDF2

/-! ### 1. Explicit Allen–Cahn Witness Definitions -/

section WitnessDefs

/-- Small amplitude `\varepsilon = 10^{-9}` for the Allen–Cahn witness solution. -/
noncomputable def allenCahnAmp : ℝ := 1 / 1000000000

/-- Definitional equation for `allenCahnAmp`. -/
theorem allenCahnAmp_def : allenCahnAmp = (1 / 1000000000 : ℝ) := by
  unfold allenCahnAmp; rfl

/-- Exact Allen–Cahn witness solution
`u(x, y, s) = 10^{-9} \sin(s) \sin(2\pi x) \sin(2\pi y)` on `[0, 1]^2 \times [0, 10^{-3}]`,
satisfying both homogeneous Dirichlet and `1`-periodic spatial boundary conditions. -/
noncomputable def allenCahnSol (x y s : ℝ) : ℝ :=
  allenCahnAmp * Real.sin s * Real.sin (2 * Real.pi * x) * Real.sin (2 * Real.pi * y)

/-- Unapplied definitional equation for `allenCahnSol`. -/
theorem allenCahnSol_def :
    allenCahnSol = fun x y s ↦
      allenCahnAmp * Real.sin s * Real.sin (2 * Real.pi * x) * Real.sin (2 * Real.pi * y) := by
  unfold allenCahnSol; rfl

/-- Pointwise evaluation of `allenCahnSol`. -/
@[simp, grind =] theorem allenCahnSol_apply (x y s : ℝ) :
    allenCahnSol x y s =
      allenCahnAmp * Real.sin s * Real.sin (2 * Real.pi * x) * Real.sin (2 * Real.pi * y) := by
  unfold allenCahnSol; rfl

/-- Allen–Cahn cubic reaction nonlinearity `f(w) = w - w^3`. -/
def allenCahnF (w : ℝ) : ℝ := w - w ^ 3

/-- Unapplied definitional equation for `allenCahnF`. -/
theorem allenCahnF_def : allenCahnF = fun w ↦ w - w ^ 3 := by
  unfold allenCahnF; rfl

/-- Pointwise evaluation of `allenCahnF`. -/
@[simp, grind =] theorem allenCahnF_apply (w : ℝ) : allenCahnF w = w - w ^ 3 := by
  unfold allenCahnF; rfl

/-- Manufactured forcing term `g = u_t - \Delta u - f(u)` for the Allen–Cahn witness. -/
noncomputable def allenCahnG (x y s : ℝ) : ℝ :=
  allenCahnAmp * Real.cos s * Real.sin (2 * Real.pi * x) * Real.sin (2 * Real.pi * y) +
    8 * Real.pi ^ 2 * allenCahnSol x y s - allenCahnF (allenCahnSol x y s)

/-- Unapplied definitional equation for `allenCahnG`. -/
theorem allenCahnG_def :
    allenCahnG = fun x y s ↦
      allenCahnAmp * Real.cos s * Real.sin (2 * Real.pi * x) * Real.sin (2 * Real.pi * y) +
        8 * Real.pi ^ 2 * allenCahnSol x y s - allenCahnF (allenCahnSol x y s) := by
  unfold allenCahnG; rfl

/-- Pointwise evaluation of `allenCahnG`. -/
@[simp, grind =] theorem allenCahnG_apply (x y s : ℝ) :
    allenCahnG x y s =
      allenCahnAmp * Real.cos s * Real.sin (2 * Real.pi * x) * Real.sin (2 * Real.pi * y) +
        8 * Real.pi ^ 2 * allenCahnSol x y s - allenCahnF (allenCahnSol x y s) := by
  unfold allenCahnG; rfl

/-- Strictly nonuniform 2-step temporal step sizes `\tau_1 = 1/3000`, `\tau_2 = 2/3000`. -/
noncomputable def allenCahnTau (k : ℕ) : ℝ := if k = 1 then 1 / 3000 else 2 / 3000

/-- Unapplied definitional equation for `allenCahnTau`. -/
theorem allenCahnTau_def :
    allenCahnTau = fun k ↦ if k = 1 then (1 / 3000 : ℝ) else 2 / 3000 := by
  unfold allenCahnTau; rfl

/-- Pointwise evaluation of `allenCahnTau`. -/
@[simp, grind =] theorem allenCahnTau_apply (k : ℕ) :
    allenCahnTau k = if k = 1 then (1 / 3000 : ℝ) else 2 / 3000 := by
  unfold allenCahnTau; rfl

/-- Strictly nonuniform 2-step temporal grid nodes `t_0 = 0`, `t_1 = 1/3000`, `t_2 = 1/1000`. -/
noncomputable def allenCahnTime (k : ℕ) : ℝ :=
  if k = 0 then 0 else if k = 1 then 1 / 3000 else 1 / 1000

/-- Unapplied definitional equation for `allenCahnTime`. -/
theorem allenCahnTime_def :
    allenCahnTime = fun k ↦
      if k = 0 then (0 : ℝ) else if k = 1 then 1 / 3000 else 1 / 1000 := by
  unfold allenCahnTime; rfl

/-- Pointwise evaluation of `allenCahnTime`. -/
@[simp, grind =] theorem allenCahnTime_apply (k : ℕ) :
    allenCahnTime k =
      if k = 0 then (0 : ℝ) else if k = 1 then 1 / 3000 else 1 / 1000 := by
  unfold allenCahnTime; rfl

end WitnessDefs

/-! ### 2. Analytic and Numerical Verification Helpers -/

section Helpers

private lemma deriv_const_mul_sin (C a : ℝ) :
    deriv (fun z : ℝ ↦ C * Real.sin (a * z)) = fun z ↦ (C * a) * Real.cos (a * z) := by
  funext z
  have h1 : HasDerivAt (fun w : ℝ ↦ a * w) a z := by
    simpa using (hasDerivAt_id z).const_mul a
  have h2 : HasDerivAt (fun w : ℝ ↦ C * Real.sin (a * w)) (C * (Real.cos (a * z) * a)) z :=
    (Real.hasDerivAt_sin (a * z)).comp z h1 |>.const_mul C
  rw [h2.deriv]; ring

private lemma deriv_const_mul_cos (C a : ℝ) :
    deriv (fun z : ℝ ↦ C * Real.cos (a * z)) = fun z ↦ (-(C * a)) * Real.sin (a * z) := by
  funext z
  have h1 : HasDerivAt (fun w : ℝ ↦ a * w) a z := by
    simpa using (hasDerivAt_id z).const_mul a
  have h2 : HasDerivAt (fun w : ℝ ↦ C * Real.cos (a * w)) (C * (-Real.sin (a * z) * a)) z :=
    (Real.hasDerivAt_cos (a * z)).comp z h1 |>.const_mul C
  rw [h2.deriv]; ring

private lemma iteratedDeriv_two_const_mul_sin (C a x : ℝ) :
    iteratedDeriv 2 (fun z : ℝ ↦ C * Real.sin (a * z)) x = -(C * a ^ 2) * Real.sin (a * x) := by
  rw [iteratedDeriv_succ, iteratedDeriv_one, deriv_const_mul_sin, deriv_const_mul_cos]
  ring

private lemma iteratedDeriv_three_const_mul_sin (C a x : ℝ) :
    iteratedDeriv 3 (fun z : ℝ ↦ C * Real.sin (a * z)) x = -(C * a ^ 3) * Real.cos (a * x) := by
  rw [iteratedDeriv_succ]
  have h2 : iteratedDeriv 2 (fun z : ℝ ↦ C * Real.sin (a * z)) =
      fun z ↦ (-(C * a ^ 2)) * Real.sin (a * z) := by
    funext z; exact iteratedDeriv_two_const_mul_sin C a z
  rw [h2, deriv_const_mul_sin]; ring

private lemma iteratedDeriv_four_const_mul_sin (C a x : ℝ) :
    iteratedDeriv 4 (fun z : ℝ ↦ C * Real.sin (a * z)) x = (C * a ^ 4) * Real.sin (a * x) := by
  rw [iteratedDeriv_succ]
  have h3 : iteratedDeriv 3 (fun z : ℝ ↦ C * Real.sin (a * z)) =
      fun z ↦ (-(C * a ^ 3)) * Real.cos (a * z) := by
    funext z; exact iteratedDeriv_three_const_mul_sin C a z
  rw [h3, deriv_const_mul_cos]; ring

private lemma iteratedDeriv_six_const_mul_sin (C a x : ℝ) :
    iteratedDeriv 6 (fun z : ℝ ↦ C * Real.sin (a * z)) x = -(C * a ^ 6) * Real.sin (a * x) := by
  have h4 : iteratedDeriv 4 (fun z : ℝ ↦ C * Real.sin (a * z)) =
      fun z ↦ (C * a ^ 4) * Real.sin (a * z) := by
    funext z; exact iteratedDeriv_four_const_mul_sin C a z
  have h5 : iteratedDeriv 5 (fun z : ℝ ↦ C * Real.sin (a * z)) =
      fun z ↦ (C * a ^ 5) * Real.cos (a * z) := by
    funext z
    rw [iteratedDeriv_succ, h4, deriv_const_mul_sin]; ring
  rw [iteratedDeriv_succ, h5, deriv_const_mul_cos]; ring

private lemma contDiffAt_const_mul_sin (n : ℕ) (C a x : ℝ) :
    ContDiffAt ℝ n (fun z : ℝ ↦ C * Real.sin (a * z)) x := by
  have hlin : ContDiff ℝ (n : WithTop ℕ∞) (fun z : ℝ ↦ a * z) :=
    contDiff_const.mul contDiff_id
  have hsin : ContDiff ℝ (n : WithTop ℕ∞) Real.sin := Real.contDiff_sin.of_le le_top
  exact (contDiff_const.mul (hsin.comp hlin)).contDiffAt

private lemma two_mul_pi_le_seven : 2 * Real.pi ≤ 7 := by
  linarith [Real.pi_lt_d2]

private lemma sqrt_three_lt_two : Real.sqrt 3 < 2 := by
  rw [Real.sqrt_lt' (by norm_num : (0 : ℝ) < 2)]
  norm_num

private lemma allenCahnTime_mesh :
    IsTimeMesh allenCahnTime allenCahnTau 2 (1 / 1000) := by
  rw [isTimeMesh_iff]
  refine ⟨by simp, by simp, fun k hk ↦ ?_⟩
  have hkIcc := Finset.mem_Icc.mp hk
  have hk_cases : k = 1 ∨ k = 2 := by omega
  rcases hk_cases with rfl | rfl <;> norm_num

private lemma allenCahnTau_maxStep : maxStep allenCahnTau 2 = 1 / 1500 := by
  rw [maxStep_of_pos allenCahnTau (by norm_num)]
  have hIcc : Finset.Icc 1 2 = ({1, 2} : Finset ℕ) := by decide
  simp only [hIcc, allenCahnTau_apply]
  norm_num

private lemma allenCahnTau_stepRatioBound : StepRatioBound allenCahnTau 2 := by
  rw [stepRatioBound_iff]
  intro k hk
  have hkIcc := Finset.mem_Icc.mp hk
  have hk2 : k = 2 := by omega
  subst hk2
  rw [stepRatio_of_two_le allenCahnTau (by norm_num)]
  simp only [allenCahnTau_apply]
  norm_num

private lemma allenCahnF_deriv (w : ℝ) : deriv allenCahnF w = 1 - 3 * w ^ 2 := by
  have h1 : HasDerivAt (fun z : ℝ ↦ z - z ^ 3) (1 - 3 * w ^ 2) w := by
    have hp : HasDerivAt (fun z : ℝ ↦ z ^ 3) ((3 : ℕ) * w ^ (3 - 1)) w := hasDerivAt_pow 3 w
    have hsub := (hasDerivAt_id' w).sub hp
    convert hsub using 1
  rw [allenCahnF_def, h1.deriv]

private lemma allenCahnF_iteratedDeriv_two (w : ℝ) :
    iteratedDeriv 2 allenCahnF w = -(6 * w) := by
  rw [iteratedDeriv_succ, iteratedDeriv_one]
  have hderiv : deriv allenCahnF = fun z ↦ 1 - 3 * z ^ 2 := funext allenCahnF_deriv
  rw [hderiv]
  have h2 : HasDerivAt (fun z : ℝ ↦ 1 - 3 * z ^ 2) (-(6 * w)) w := by
    have hp : HasDerivAt (fun z : ℝ ↦ z ^ 2) ((2 : ℕ) * w ^ (2 - 1)) w := hasDerivAt_pow 2 w
    have hsub := (hasDerivAt_const w (1 : ℝ)).sub (hp.const_mul 3)
    convert hsub using 1
    ring
  exact h2.deriv

private lemma allenCahnF_localC2Bound :
    HasLocalC2Bound allenCahnF (-(1 / 4)) (1 / 4) (1 / 4) 5 := by
  rw [hasLocalC2Bound_iff]
  refine ⟨fun w _ ↦ ?_, fun w hw ↦ ?_⟩
  · rw [allenCahnF_def]
    exact (contDiff_id.sub (contDiff_id.pow 3)).contDiffAt
  · simp only [Set.mem_Icc] at hw
    have hw_abs : |w| ≤ 1 / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
    have hw_sq : w ^ 2 ≤ 1 / 4 := by
      have h : |w| ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hw_abs 2
      rw [sq_abs] at h; linarith
    have hf_le : |allenCahnF w| ≤ 5 / 8 := by
      rw [allenCahnF_apply]
      calc |w - w ^ 3| ≤ |w| + |w ^ 3| := abs_sub _ _
        _ = |w| + |w| ^ 3 := by rw [abs_pow]
        _ ≤ 1 / 2 + (1 / 2) ^ 3 :=
            add_le_add hw_abs (pow_le_pow_left₀ (abs_nonneg _) hw_abs 3)
        _ = 5 / 8 := by norm_num
    have hd1_le : |deriv allenCahnF w| ≤ 1 := by
      rw [allenCahnF_deriv]
      exact abs_le.mpr ⟨by nlinarith [sq_nonneg w], by nlinarith [sq_nonneg w]⟩
    have hd2_le : |iteratedDeriv 2 allenCahnF w| ≤ 3 := by
      rw [allenCahnF_iteratedDeriv_two, abs_neg, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 6)]
      linarith
    linarith

private lemma allenCahnSol_abs_le (x y s : ℝ) : |allenCahnSol x y s| ≤ allenCahnAmp := by
  rw [allenCahnSol_apply, abs_mul, abs_mul, abs_mul,
    abs_of_nonneg (by rw [allenCahnAmp_def]; norm_num : (0 : ℝ) ≤ allenCahnAmp)]
  have h1 : |Real.sin s| ≤ 1 := Real.abs_sin_le_one s
  have h2 : |Real.sin (2 * Real.pi * x)| ≤ 1 := Real.abs_sin_le_one _
  have h3 : |Real.sin (2 * Real.pi * y)| ≤ 1 := Real.abs_sin_le_one _
  have hnn : 0 ≤ allenCahnAmp := by rw [allenCahnAmp_def]; norm_num
  have h12 : allenCahnAmp * |Real.sin s| ≤ allenCahnAmp := by nlinarith
  have h123 : allenCahnAmp * |Real.sin s| * |Real.sin (2 * Real.pi * x)| ≤ allenCahnAmp := by
    nlinarith [abs_nonneg (Real.sin (2 * Real.pi * x))]
  nlinarith [abs_nonneg (Real.sin (2 * Real.pi * y))]

private lemma allenCahnSol_time_slice (x y : ℝ) :
    (fun s ↦ allenCahnSol x y s) =
      fun s ↦ (allenCahnAmp * Real.sin (2 * Real.pi * x) * Real.sin (2 * Real.pi * y)) *
        Real.sin (1 * s) := by
  funext s; simp only [allenCahnSol_apply, one_mul]; ring

private lemma allenCahnSol_x_slice (y s : ℝ) :
    (fun z ↦ allenCahnSol z y s) =
      fun z ↦ (allenCahnAmp * Real.sin s * Real.sin (2 * Real.pi * y)) *
        Real.sin (2 * Real.pi * z) := by
  funext z; simp only [allenCahnSol_apply]; ring

private lemma allenCahnSol_y_slice (x s : ℝ) :
    (fun z ↦ allenCahnSol x z s) =
      fun z ↦ (allenCahnAmp * Real.sin s * Real.sin (2 * Real.pi * x)) *
        Real.sin (2 * Real.pi * z) := by
  funext z; simp only [allenCahnSol_apply]

private lemma abs_amp_sin_sin_le (a b : ℝ) :
    |allenCahnAmp * Real.sin a * Real.sin b| ≤ allenCahnAmp := by
  rw [abs_mul, abs_mul,
    abs_of_nonneg (by rw [allenCahnAmp_def]; norm_num : (0 : ℝ) ≤ allenCahnAmp)]
  have hnn : 0 ≤ allenCahnAmp := by rw [allenCahnAmp_def]; norm_num
  have h1 : |Real.sin a| ≤ 1 := Real.abs_sin_le_one a
  have h2 : |Real.sin b| ≤ 1 := Real.abs_sin_le_one b
  have h12 : allenCahnAmp * |Real.sin a| ≤ allenCahnAmp := by nlinarith
  nlinarith [abs_nonneg (Real.sin b)]

private lemma allenCahnSol_regular :
    IsRegularSolution 1 allenCahnF allenCahnG allenCahnSol 1 1 (1 / 1000)
      (-(1 / 4)) (1 / 4) allenCahnAmp allenCahnAmp (117649 * allenCahnAmp) := by
  rw [isRegularSolution_iff]
  have hamp_nn : 0 ≤ allenCahnAmp := by rw [allenCahnAmp_def]; norm_num
  have hpi_nn : 0 ≤ 2 * Real.pi := by positivity
  refine ⟨fun x _ y _ s _ ↦ ?_, fun x _ y _ s _ ↦ ?_,
    fun x _ y _ s _ ↦ ?_, fun x _ y _ s _ ↦ ?_⟩
  · -- PDE identity: u_t - (u_xx + u_yy) = f(u) + g
    rw [allenCahnSol_time_slice x y, allenCahnSol_x_slice y s, allenCahnSol_y_slice x s,
      deriv_const_mul_sin, iteratedDeriv_two_const_mul_sin, iteratedDeriv_two_const_mul_sin,
      allenCahnG_apply, allenCahnSol_apply]
    simp only [one_mul]
    ring
  · -- Range bound u(x, y, s) ∈ [-1/4, 1/4]
    have h := allenCahnSol_abs_le x y s
    rw [allenCahnAmp_def] at h
    exact abs_le.mp (h.trans (by norm_num))
  · -- Time regularity C^3 and bounds on u_tt, u_ttt
    rw [allenCahnSol_time_slice x y]
    refine ⟨contDiffAt_const_mul_sin 3 _ 1 s, ?_, ?_⟩
    · rw [iteratedDeriv_two_const_mul_sin, abs_mul, abs_neg, one_pow, mul_one, one_mul]
      calc |allenCahnAmp * Real.sin (2 * Real.pi * x) * Real.sin (2 * Real.pi * y)| *
              |Real.sin s|
          ≤ allenCahnAmp * 1 := mul_le_mul (abs_amp_sin_sin_le _ _)
              (Real.abs_sin_le_one s) (abs_nonneg _) hamp_nn
        _ = allenCahnAmp := mul_one _
    · rw [iteratedDeriv_three_const_mul_sin, abs_mul, abs_neg, one_pow, mul_one, one_mul]
      calc |allenCahnAmp * Real.sin (2 * Real.pi * x) * Real.sin (2 * Real.pi * y)| *
              |Real.cos s|
          ≤ allenCahnAmp * 1 := mul_le_mul (abs_amp_sin_sin_le _ _)
              (Real.abs_cos_le_one s) (abs_nonneg _) hamp_nn
        _ = allenCahnAmp := mul_one _
  · -- Spatial regularity C^6 and bounds on u_{6x}, u_{6y}
    rw [allenCahnSol_x_slice y s, allenCahnSol_y_slice x s]
    have hpow6 : (2 * Real.pi) ^ 6 ≤ 117649 := by
      calc (2 * Real.pi) ^ 6 ≤ (7 : ℝ) ^ 6 := pow_le_pow_left₀ hpi_nn two_mul_pi_le_seven 6
        _ = 117649 := by norm_num
    refine ⟨contDiffAt_const_mul_sin 6 _ (2 * Real.pi) x,
      contDiffAt_const_mul_sin 6 _ (2 * Real.pi) y, ?_, ?_⟩
    · rw [iteratedDeriv_six_const_mul_sin, abs_mul, abs_neg, abs_mul,
        abs_of_nonneg (pow_nonneg hpi_nn 6)]
      calc |allenCahnAmp * Real.sin s * Real.sin (2 * Real.pi * y)| * (2 * Real.pi) ^ 6 *
              |Real.sin (2 * Real.pi * x)|
          ≤ (allenCahnAmp * 117649) * 1 := by
            refine mul_le_mul ?_ (Real.abs_sin_le_one _) (abs_nonneg _) (by positivity)
            exact mul_le_mul (abs_amp_sin_sin_le _ _) hpow6 (pow_nonneg hpi_nn 6) hamp_nn
        _ = 117649 * allenCahnAmp := by ring
    · rw [iteratedDeriv_six_const_mul_sin, abs_mul, abs_neg, abs_mul,
        abs_of_nonneg (pow_nonneg hpi_nn 6)]
      calc |allenCahnAmp * Real.sin s * Real.sin (2 * Real.pi * x)| * (2 * Real.pi) ^ 6 *
              |Real.sin (2 * Real.pi * y)|
          ≤ (allenCahnAmp * 117649) * 1 := by
            refine mul_le_mul ?_ (Real.abs_sin_le_one _) (abs_nonneg _) (by positivity)
            exact mul_le_mul (abs_amp_sin_sin_le _ _) hpow6 (pow_nonneg hpi_nn 6) hamp_nn
        _ = 117649 * allenCahnAmp := by ring

private lemma allenCahnSol_periodic_regular :
    IsPeriodicRegularSolution 1 allenCahnF allenCahnG allenCahnSol 1 1 (1 / 1000)
      (-(1 / 4)) (1 / 4) allenCahnAmp allenCahnAmp (117649 * allenCahnAmp) := by
  rw [isPeriodicRegularSolution_iff]
  refine ⟨allenCahnSol_regular, fun x y s ↦ ?_, fun x y s ↦ ?_⟩
  · simp only [allenCahnSol_apply]
    have h : 2 * Real.pi * (x + 1) = 2 * Real.pi * x + 2 * Real.pi := by ring
    rw [h, Real.sin_add_two_pi]
  · simp only [allenCahnSol_apply]
    have h : 2 * Real.pi * (y + 1) = 2 * Real.pi * y + 2 * Real.pi := by ring
    rw [h, Real.sin_add_two_pi]

private lemma allenCahnSol_deriv4_bound (x y s : ℝ) :
    ContDiffAt ℝ 4 (fun z ↦ allenCahnSol z y s) x ∧
      ContDiffAt ℝ 4 (fun z ↦ allenCahnSol x z s) y ∧
      |iteratedDeriv 4 (fun z ↦ allenCahnSol z y s) x| ≤ 2401 * allenCahnAmp ∧
      |iteratedDeriv 4 (fun z ↦ allenCahnSol x z s) y| ≤ 2401 * allenCahnAmp := by
  have hamp_nn : 0 ≤ allenCahnAmp := by rw [allenCahnAmp_def]; norm_num
  have hpi_nn : 0 ≤ 2 * Real.pi := by positivity
  have hpow4 : (2 * Real.pi) ^ 4 ≤ 2401 := by
    calc (2 * Real.pi) ^ 4 ≤ (7 : ℝ) ^ 4 := pow_le_pow_left₀ hpi_nn two_mul_pi_le_seven 4
      _ = 2401 := by norm_num
  rw [allenCahnSol_x_slice y s, allenCahnSol_y_slice x s]
  refine ⟨contDiffAt_const_mul_sin 4 _ (2 * Real.pi) x,
    contDiffAt_const_mul_sin 4 _ (2 * Real.pi) y, ?_, ?_⟩
  · rw [iteratedDeriv_four_const_mul_sin, abs_mul, abs_mul,
      abs_of_nonneg (pow_nonneg hpi_nn 4)]
    calc |allenCahnAmp * Real.sin s * Real.sin (2 * Real.pi * y)| * (2 * Real.pi) ^ 4 *
            |Real.sin (2 * Real.pi * x)|
        ≤ (allenCahnAmp * 2401) * 1 := by
          refine mul_le_mul ?_ (Real.abs_sin_le_one _) (abs_nonneg _) (by positivity)
          exact mul_le_mul (abs_amp_sin_sin_le _ _) hpow4 (pow_nonneg hpi_nn 4) hamp_nn
      _ = 2401 * allenCahnAmp := by ring
  · rw [iteratedDeriv_four_const_mul_sin, abs_mul, abs_mul,
      abs_of_nonneg (pow_nonneg hpi_nn 4)]
    calc |allenCahnAmp * Real.sin s * Real.sin (2 * Real.pi * x)| * (2 * Real.pi) ^ 4 *
            |Real.sin (2 * Real.pi * y)|
        ≤ (allenCahnAmp * 2401) * 1 := by
          refine mul_le_mul ?_ (Real.abs_sin_le_one _) (abs_nonneg _) (by positivity)
          exact mul_le_mul (abs_amp_sin_sin_le _ _) hpow4 (pow_nonneg hpi_nn 4) hamp_nn
      _ = 2401 * allenCahnAmp := by ring

private lemma exp_bound_witness :
    Real.exp (4 * Real.sqrt 3 * 5 * (1 / 1000 : ℝ)) ≤ 3 := by
  have h1 : 4 * Real.sqrt 3 * 5 * (1 / 1000 : ℝ) ≤ 1 := by linarith [sqrt_three_lt_two]
  calc Real.exp (4 * Real.sqrt 3 * 5 * (1 / 1000 : ℝ))
      ≤ Real.exp 1 := Real.exp_le_exp.mpr h1
    _ ≤ 3 := by linarith [Real.exp_one_lt_d9]

private lemma lagrangeConstC4_le_five : lagrangeConstC4 ≤ 5 := by
  rw [lagrangeConstC4_def]
  have h : (54 + 2 * Real.sqrt 3) / 27 ≤ (54 + 4) / 27 := by linarith [sqrt_three_lt_two]
  have hnn : 0 ≤ (54 + 2 * Real.sqrt 3) / 27 := by positivity
  calc ((54 + 2 * Real.sqrt 3) / 27) ^ 2 ≤ ((54 + 4) / 27) ^ 2 :=
        pow_le_pow_left₀ hnn h 2
    _ ≤ 5 := by norm_num

private lemma constC8_witness_eq :
    dirichletConstC8 1 1 (1 / 1000) 1 5 allenCahnAmp allenCahnAmp (117649 * allenCahnAmp) =
      periodicConstC8 1 1 (1 / 1000) 1 5 allenCahnAmp allenCahnAmp (117649 * allenCahnAmp) := by
  rw [dirichletConstC8_def, dirichletConstC8Of_apply, periodicConstC8_apply]

private lemma constC8_witness_le :
    dirichletConstC8 1 1 (1 / 1000) 1 5 allenCahnAmp allenCahnAmp (117649 * allenCahnAmp) ≤
      252 * allenCahnAmp := by
  rw [dirichletConstC8_def, dirichletConstC8Of_apply, truncConstC5_apply, truncConstC6_apply,
    truncConstC7_apply, allenCahnAmp_def]
  have hmax : max (2 * (Real.sqrt (1 * 1) * ((1 / 1000000000 : ℝ) / 2)) +
      Real.sqrt (1 * 1) * ((1 / 1000000000 : ℝ) / 3) * (1 / 1000))
      (3 * (|(1 : ℝ)| * Real.sqrt (1 * 1) * ((7 / 360 : ℝ) * (117649 * (1 / 1000000000)))) *
        (1 / 1000)) ≤ 7 * (1 / 1000000000 : ℝ) := by
    rw [max_le_iff]
    norm_num
  have hmax_nn : 0 ≤ max (2 * (Real.sqrt (1 * 1) * ((1 / 1000000000 : ℝ) / 2)) +
      Real.sqrt (1 * 1) * ((1 / 1000000000 : ℝ) / 3) * (1 / 1000))
      (3 * (|(1 : ℝ)| * Real.sqrt (1 * 1) * ((7 / 360 : ℝ) * (117649 * (1 / 1000000000)))) *
        (1 / 1000)) :=
    le_max_of_le_left (by norm_num)
  calc 12 * Real.exp (4 * Real.sqrt 3 * 5 * (1 / 1000)) *
          max (2 * (Real.sqrt (1 * 1) * ((1 / 1000000000 : ℝ) / 2)) +
            Real.sqrt (1 * 1) * ((1 / 1000000000 : ℝ) / 3) * (1 / 1000))
            (3 * (|(1 : ℝ)| * Real.sqrt (1 * 1) *
              ((7 / 360 : ℝ) * (117649 * (1 / 1000000000)))) * (1 / 1000))
      ≤ 12 * 3 * (7 * (1 / 1000000000 : ℝ)) := by
        refine mul_le_mul ?_ hmax hmax_nn (by norm_num)
        exact mul_le_mul_of_nonneg_left exp_bound_witness (by norm_num)
    _ = 252 * (1 / 1000000000 : ℝ) := by ring

private lemma constC10_witness_eq :
    twoGridConstC10 1 1 (1 / 1000) 1 5 allenCahnAmp allenCahnAmp
        (117649 * allenCahnAmp) (2401 * allenCahnAmp) 1 =
      periodicConstC10 1 1 (1 / 1000) 1 5 allenCahnAmp allenCahnAmp
        (117649 * allenCahnAmp) (2401 * allenCahnAmp) 1 := by
  rw [twoGridConstC10_def, twoGridConstC10Of_apply, periodicConstC10_apply, constC8_witness_eq]

private lemma constC10_witness_le :
    twoGridConstC10 1 1 (1 / 1000) 1 5 allenCahnAmp allenCahnAmp
        (117649 * allenCahnAmp) (2401 * allenCahnAmp) 1 ≤
      1600 * allenCahnAmp := by
  rw [twoGridConstC10_def, twoGridConstC10Of_apply, cubicErrConstC1_apply, Real.sqrt_one, one_mul]
  have hC8_nn : 0 ≤ dirichletConstC8 1 1 (1 / 1000) 1 5 allenCahnAmp allenCahnAmp
      (117649 * allenCahnAmp) := by
    rw [dirichletConstC8_def, dirichletConstC8Of_apply, truncConstC5_apply, truncConstC6_apply]
    refine mul_nonneg (by positivity) (le_max_of_le_left ?_)
    rw [allenCahnAmp_def]; positivity
  have hprod : lagrangeConstC4 *
      dirichletConstC8 1 1 (1 / 1000) 1 5 allenCahnAmp allenCahnAmp (117649 * allenCahnAmp) ≤
        5 * (252 * allenCahnAmp) :=
    mul_le_mul lagrangeConstC4_le_five constC8_witness_le hC8_nn (by norm_num)
  have hamp_nn : 0 ≤ allenCahnAmp := by rw [allenCahnAmp_def]; norm_num
  linarith

private lemma allenCahn_nontrivial_witness :
    allenCahnSol (1 / 4) (1 / 4) (1 / 1000) ≠ 0 ∧
      iteratedDeriv 2 allenCahnF (1 / 2) ≠ 0 ∧
      allenCahnTau 1 ≠ allenCahnTau 2 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [allenCahnSol_apply]
    have hpi : 2 * Real.pi * (1 / 4 : ℝ) = Real.pi / 2 := by ring
    rw [hpi, Real.sin_pi_div_two, mul_one, mul_one]
    have hsin_pos : 0 < Real.sin (1 / 1000 : ℝ) :=
      Real.sin_pos_of_pos_of_lt_pi (by norm_num) (by linarith [Real.pi_gt_three])
    have hamp_pos : 0 < allenCahnAmp := by rw [allenCahnAmp_def]; norm_num
    exact (mul_pos hamp_pos hsin_pos).ne'
  · rw [allenCahnF_iteratedDeriv_two]; norm_num
  · simp only [allenCahnTau_apply]; norm_num

end Helpers

/-! ### 3. Joint Non-Vacuity Theorems (Dirichlet and Periodic Two-Grid Schemes) -/

section NonVacuityTheorems

/-- **Dirichlet non-vacuity witness** for `thm_conver_fine_wellposed`:
all joint hypotheses of the Dirichlet two-grid compact BDF2 scheme hold simultaneously on the
nontrivial Allen–Cahn cubic reaction problem
`u(x, y, s) = 10^{-9} \sin(s) \sin(2\pi x) \sin(2\pi y)`, `f(w) = w - w^3`, on
`[0, 1]^2 \times [0, 10^{-3}]` with strictly nonuniform 2-step temporal mesh `\tau_1 = 1/3000`,
`\tau_2 = 2/3000`, coarse grid `4 \times 4`, and fine grid `8 \times 8`. -/
theorem allenCahn_nonvacuity_dirichlet :
    allenCahnSol (1 / 4) (1 / 4) (1 / 1000) ≠ 0 ∧
      iteratedDeriv 2 allenCahnF (1 / 2) ≠ 0 ∧
      allenCahnTau 1 ≠ allenCahnTau 2 ∧
      ∃ (uH : ℕ → GridFun 4 4) (uFine : ℕ → GridFun (2 * 4) (2 * 4)),
        IsDirichletNonlinearSol 1 1 1 4 4 2 allenCahnF allenCahnG allenCahnTime allenCahnTau
            (exactGrid 1 1 4 4 allenCahnSol allenCahnTime 0)
            (exactGrid 1 1 4 4 allenCahnSol allenCahnTime) uH ∧
          (∀ uH' : ℕ → GridFun 4 4,
            IsDirichletNonlinearSol 1 1 1 4 4 2 allenCahnF allenCahnG allenCahnTime allenCahnTau
                (exactGrid 1 1 4 4 allenCahnSol allenCahnTime 0)
                (exactGrid 1 1 4 4 allenCahnSol allenCahnTime) uH' →
              (∀ n ∈ Finset.Icc 1 2, ∀ p,
                uH' n p ∈ Set.Icc (-(1 / 4) - 1 / 4) (1 / 4 + 1 / 4)) →
              ∀ n ≤ 2, uH' n = uH n) ∧
          (∀ n ∈ Finset.Icc 1 2, ∀ p,
            interp2D 4 4 2 2 (uH n) p ∈ Set.Icc (-(1 / 4) - 1 / 4) (1 / 4 + 1 / 4)) ∧
          IsDirichletFineSol 1 1 1 4 4 2 2 2 allenCahnF allenCahnG allenCahnTime allenCahnTau
            (exactGrid 1 1 (2 * 4) (2 * 4) allenCahnSol allenCahnTime 0)
            (exactGrid 1 1 (2 * 4) (2 * 4) allenCahnSol allenCahnTime) uH uFine ∧
          (∀ uFine' : ℕ → GridFun (2 * 4) (2 * 4),
            IsDirichletFineSol 1 1 1 4 4 2 2 2 allenCahnF allenCahnG allenCahnTime allenCahnTau
                (exactGrid 1 1 (2 * 4) (2 * 4) allenCahnSol allenCahnTime 0)
                (exactGrid 1 1 (2 * 4) (2 * 4) allenCahnSol allenCahnTime) uH uFine' →
              ∀ n ≤ 2, uFine' n = uFine n) ∧
          ∀ n ∈ Finset.Icc 1 2,
            normH (gridStep 1 (2 * 4)) (gridStep 1 (2 * 4))
                (exactGrid 1 1 (2 * 4) (2 * 4) allenCahnSol allenCahnTime n - uFine n) ≤
              twoGridConstC11 1 1 (1 / 1000) 1 5 allenCahnAmp allenCahnAmp
                  (117649 * allenCahnAmp) (2401 * allenCahnAmp) 1 *
                (maxStep allenCahnTau 2 ^ 2 +
                  max (gridStep 1 (2 * 4)) (gridStep 1 (2 * 4)) ^ 4 +
                  max (gridStep 1 4) (gridStep 1 4) ^ 7) := by
  refine ⟨allenCahn_nontrivial_witness.1, allenCahn_nontrivial_witness.2.1,
    allenCahn_nontrivial_witness.2.2, ?_⟩
  have hH : max (gridStep 1 4) (gridStep 1 4) = 1 / 4 := by
    simp only [gridStep_apply, max_self]; norm_num
  have hHmin : min (gridStep 1 4) (gridStep 1 4) = 1 / 4 := by
    simp only [gridStep_apply, min_self]; norm_num
  exact thm_conver_fine_wellposed
    (Lx := 1) (Ly := 1) (T := 1 / 1000) (c := 1)
    (m := -(1 / 4)) (M := 1 / 4) (δ := 1 / 4) (Kf := 5)
    (Mt2 := allenCahnAmp) (Mt3 := allenCahnAmp)
    (Ms6 := 117649 * allenCahnAmp) (M4 := 2401 * allenCahnAmp) (ρ := 1)
    (Nx := 4) (Ny := 4) (Mx := 2) (My := 2) (N := 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    allenCahnTime_mesh allenCahnTau_stepRatioBound allenCahnSol_regular
    (fun x _ y _ s _ ↦ ⟨(allenCahnSol_deriv4_bound x y s).2.2.1,
      (allenCahnSol_deriv4_bound x y s).2.2.2⟩)
    allenCahnF_localC2Bound
    (by rw [allenCahnTau_maxStep]; linarith [sqrt_three_lt_two])
    (by rw [hH, hHmin]; norm_num)
    (by
      rw [Real.sqrt_one, one_mul, hH, allenCahnTau_maxStep]
      have hC8 := constC8_witness_le
      rw [allenCahnAmp_def] at hC8 ⊢
      nlinarith)
    (by
      rw [hH, allenCahnTau_maxStep]
      have hC10 := constC10_witness_le
      rw [allenCahnAmp_def] at hC10 ⊢
      nlinarith)
    (by rw [hH, allenCahnTau_maxStep]; norm_num)

/-- **Periodic non-vacuity witness** for `thmp_conver_non`:
all joint hypotheses of the periodic two-grid compact BDF2 scheme hold simultaneously on the exact
same nontrivial Allen–Cahn cubic reaction problem
`u(x, y, s) = 10^{-9} \sin(s) \sin(2\pi x) \sin(2\pi y)`, `f(w) = w - w^3`, on
`[0, 1]^2 \times [0, 10^{-3}]` with strictly nonuniform 2-step temporal mesh `\tau_1 = 1/3000`,
`\tau_2 = 2/3000`, coarse grid `4 \times 4`, and fine grid `8 \times 8`. -/
theorem allenCahn_nonvacuity_periodic :
    allenCahnSol (1 / 4) (1 / 4) (1 / 1000) ≠ 0 ∧
      iteratedDeriv 2 allenCahnF (1 / 2) ≠ 0 ∧
      allenCahnTau 1 ≠ allenCahnTau 2 ∧
      ∃ (uH : ℕ → GridFun 4 4) (uh : ℕ → GridFun (2 * 4) (2 * 4)),
        IsPeriodicNonlinearSol 1 1 1 4 4 2 allenCahnF allenCahnG allenCahnTime allenCahnTau
            (exactGrid 1 1 4 4 allenCahnSol allenCahnTime 0) uH ∧
          (∀ n ∈ Finset.Icc 1 2, ∀ p,
            uH n p ∈ Set.Icc (-(1 / 4) - 1 / 4) (1 / 4 + 1 / 4)) ∧
          (∀ vH : ℕ → GridFun 4 4,
            IsPeriodicNonlinearSol 1 1 1 4 4 2 allenCahnF allenCahnG allenCahnTime allenCahnTau
                (exactGrid 1 1 4 4 allenCahnSol allenCahnTime 0) vH →
              (∀ n ∈ Finset.Icc 1 2, ∀ p,
                vH n p ∈ Set.Icc (-(1 / 4) - 1 / 4) (1 / 4 + 1 / 4)) →
              ∀ n ∈ Finset.Icc 0 2, vH n = uH n) ∧
          IsPeriodicFineSol 1 1 1 4 4 2 2 2 allenCahnF allenCahnG allenCahnTime allenCahnTau
            (exactGrid 1 1 (2 * 4) (2 * 4) allenCahnSol allenCahnTime 0) uH uh ∧
          (∀ vh : ℕ → GridFun (2 * 4) (2 * 4),
            IsPeriodicFineSol 1 1 1 4 4 2 2 2 allenCahnF allenCahnG allenCahnTime allenCahnTau
                (exactGrid 1 1 (2 * 4) (2 * 4) allenCahnSol allenCahnTime 0) uH vh →
              ∀ n ∈ Finset.Icc 0 2, vh n = uh n) ∧
          ∀ n ∈ Finset.Icc 1 2,
            normPer (gridStep 1 (2 * 4)) (gridStep 1 (2 * 4))
                (exactGrid 1 1 (2 * 4) (2 * 4) allenCahnSol allenCahnTime n - uh n) ≤
              periodicConstC12 1 1 (1 / 1000) 1 5 allenCahnAmp allenCahnAmp
                  (117649 * allenCahnAmp) (2401 * allenCahnAmp) 1 *
                (maxStep allenCahnTau 2 ^ 2 +
                  max (gridStep 1 (2 * 4)) (gridStep 1 (2 * 4)) ^ 4 +
                  max (gridStep 1 4) (gridStep 1 4) ^ 7) := by
  refine ⟨allenCahn_nontrivial_witness.1, allenCahn_nontrivial_witness.2.1,
    allenCahn_nontrivial_witness.2.2, ?_⟩
  have hH : max (gridStep 1 4) (gridStep 1 4) = 1 / 4 := by
    simp only [gridStep_apply, max_self]; norm_num
  have hHmin : min (gridStep 1 4) (gridStep 1 4) = 1 / 4 := by
    simp only [gridStep_apply, min_self]; norm_num
  exact thmp_conver_non
    (Lx := 1) (Ly := 1) (T := 1 / 1000) (c := 1)
    (m := -(1 / 4)) (M := 1 / 4) (δ := 1 / 4) (Kf := 5)
    (Mt2 := allenCahnAmp) (Mt3 := allenCahnAmp)
    (Ms6 := 117649 * allenCahnAmp) (M4 := 2401 * allenCahnAmp) (ρ := 1)
    (Nx := 4) (Ny := 4) (Mx := 2) (My := 2) (N := 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by rw [hH]; norm_num)
    (by rw [hH, allenCahnTau_maxStep]; norm_num)
    allenCahnTime_mesh allenCahnTau_stepRatioBound allenCahnSol_periodic_regular
    (fun n _ x _ y _ ↦ allenCahnSol_deriv4_bound x y (allenCahnTime n))
    allenCahnF_localC2Bound
    (by rw [allenCahnTau_maxStep]; norm_num)
    (by rw [hH, hHmin]; norm_num)
    (by
      rw [Real.sqrt_one, one_mul, hH, allenCahnTau_maxStep, ← constC8_witness_eq]
      have hC8 := constC8_witness_le
      rw [allenCahnAmp_def] at hC8 ⊢
      nlinarith)
    (by
      rw [hH, allenCahnTau_maxStep, ← constC10_witness_eq]
      have hC10 := constC10_witness_le
      rw [allenCahnAmp_def] at hC10 ⊢
      nlinarith)

end NonVacuityTheorems

end Papers.arxiv_2310_09599
