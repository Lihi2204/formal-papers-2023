module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kevin Ancourt, Jacques Peter, Olivier
   Atinault, "Adjoint and direct characteristic equations for two-dimensional compressible Euler
   flows", arXiv:2305.03499 (v1), https://arxiv.org/abs/2305.03499v1. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2305_03499.Defs
public import Papers.arxiv_2305_03499.CauchySystem
public import Papers.arxiv_2305_03499.CofactorFormulas
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Explicit `y`-Cofactors, Normalized Compatibility Equations & Streamtrace Conservation Laws

Explicit polynomial formulas for all 16 `y`-derivative `7 × 7` cofactors `K^l_{my}` (Appendix A),
the four normalized characteristic compatibility equations `e_drhodx2`–`e_drhoEdx2` (§3.2), exact
chain-rule derivatives of the Euler fluxes `eulerFluxX` and `eulerFluxY`, the streamtrace limit
`t = v / u` yielding `e_p2`, `e_p3`, `e_p4`, their rank-2 independence, and conservation of
`p / ρ^γ`, entropy `S`, and total enthalpy `H` along streamtraces (§3.3) for `arXiv:2305.03499v1`.

## Main declarations

- All 16 explicit `7 × 7` `y`-derivative Euler cofactors (Appendix A):
  `cauchyMinorY_euler_0_0` through `cauchyMinorY_euler_3_3`.
- Normalized compatibility equations along characteristic curves (§3.2, `e_drhodx2`–`e_drhoEdx2`):
  `normCompatDensityX`, `normCompatMomentumXX`, `normCompatMomentumYX`, `normCompatEnergyX`,
  and `sum_minorX_euler_0_eq` through `sum_minorX_euler_3_eq`,
  `euler_normCompat_eq_zero_of_compat`.
- Flux & thermodynamic trajectory derivatives (§2.2, §3.2, §3.3):
  `hasDerivAt_velocityX`, `hasDerivAt_velocityY`, `hasDerivAt_kineticEnergy`,
  `hasDerivAt_pressure`, `hasDerivAt_eulerFluxX`, `hasDerivAt_eulerFluxY`.
- Streamtrace differential forms & conservation laws (§3.3, `e_p2`–`e_q2`):
  `streamtrace_limit_density`, `streamtrace_limit_momentumX`, `streamtrace_limit_momentumY`,
  `streamtrace_limit_energy`, `streamtraceForm_linear_relation`,
  `streamtraceForm_linearIndependent`, `streamtraceForm_linearIndependent_of_isPhysicalState2D`,
  `hasDerivAt_pressure_div_rpow_density`, `hasDerivAt_totalEnthalpy`,
  `totalEnthalpy_form_eq_zero_of_streamtraceForms`, `streamtrace_conservation_laws`.

## Source correspondence

- `article_arxiv_v3.tex` §2.2 & §3.2 (lines 217–256, 663–690): Euler flux Jacobians `A = ∂F_x/∂W`
  and `B = ∂F_y/∂W`.
- `article_arxiv_v3.tex` Appendix A (lines 1199–1235): explicit formulas for `K^l_{my}`.
- `article_arxiv_v3.tex` §3.2 (lines 771–816, eqs. `e_drhodx2`–`e_drhoEdx2`): normalized
  characteristic compatibility equations.
- `article_arxiv_v3.tex` §3.3 (lines 854–884, eqs. `e_p2`, `e_p3`, `e_p4`, `e_q1`, `e_q2`):
  streamtrace differential forms and constancy of entropy and total enthalpy.

## Formalization notes

See `Papers/arxiv_2305_03499/README.md` (`## Formalization Notes`) regarding
`article_arxiv_v3.tex` §3.3 (line 865) and §3.3 (line 874).
-/

public section

namespace Papers.arxiv_2305_03499

open Matrix

noncomputable section

/-! ### 1. Explicit Formulas for the 16 `y`-Derivative Euler Cofactors (Appendix A) -/

/-- Explicit polynomial formula for `K^1_{1y}` (`m = 0, l = 0`) (Appendix A, line 1202). -/
theorem cauchyMinorY_euler_0_0 (γ u v H dx t : ℝ) :
    cauchyMinorY dx (t * dx) (eulerFluxJacX γ u v H) (eulerFluxJacY γ u v H) 0 0 =
      dx ^ 3 * (u * t - v) *
        (u * (u * t - v) ^ 2 + 2 * (γ - 1) * u * kineticEnergy u v +
          (γ - 1) * t * v * kineticEnergy u v + (γ - 1) * t ^ 2 * u * kineticEnergy u v -
          (γ - 1) * H * (1 + t ^ 2) * u) := by
  rw [cauchyMinorY_eq_det_updateCol, euler_updateCol_A_det]
  norm_num; ring

/-- Explicit polynomial formula for `K^2_{1y}` (`m = 0, l = 1`) (Appendix A, line 1203). -/
theorem cauchyMinorY_euler_0_1 (γ u v H dx t : ℝ) :
    cauchyMinorY dx (t * dx) (eulerFluxJacX γ u v H) (eulerFluxJacY γ u v H) 1 0 =
      dx ^ 3 * (u * t - v) * (γ * (u * t - v) * v + 2 * (γ - 1) * kineticEnergy u v) := by
  rw [cauchyMinorY_eq_det_updateCol, euler_updateCol_A_det]
  norm_num; ring

/-- Explicit polynomial formula for `K^3_{1y}` (`m = 0, l = 2`) (Appendix A, line 1204). -/
theorem cauchyMinorY_euler_0_2 (γ u v H dx t : ℝ) :
    cauchyMinorY dx (t * dx) (eulerFluxJacX γ u v H) (eulerFluxJacY γ u v H) 2 0 =
      dx ^ 3 * (u * t - v) * (-(γ - 1) * v * (t * v + u) + (u * t - v) * u) := by
  rw [cauchyMinorY_eq_det_updateCol, euler_updateCol_A_det, kineticEnergy_def]
  norm_num; ring

/-- Explicit polynomial formula for `K^4_{1y}` (`m = 0, l = 3`) (Appendix A, line 1205). -/
theorem cauchyMinorY_euler_0_3 (γ u v H dx t : ℝ) :
    cauchyMinorY dx (t * dx) (eulerFluxJacX γ u v H) (eulerFluxJacY γ u v H) 3 0 =
      -dx ^ 3 * (γ - 1) * (u * t - v) * (t * v + u) := by
  rw [cauchyMinorY_eq_det_updateCol, euler_updateCol_A_det]
  norm_num; ring

/-- Explicit polynomial formula for `K^1_{2y}` (`m = 1, l = 0`) (Appendix A, line 1211). -/
theorem cauchyMinorY_euler_1_0 (γ u v H dx t : ℝ) :
    cauchyMinorY dx (t * dx) (eulerFluxJacX γ u v H) (eulerFluxJacY γ u v H) 0 1 =
      dx ^ 3 * (γ - 1) * kineticEnergy u v * (u * t - v) *
        ((γ - 1) * H - (γ + 1) * kineticEnergy u v) := by
  rw [cauchyMinorY_eq_det_updateCol, euler_updateCol_A_det]
  norm_num; ring

/-- Explicit polynomial formula for `K^2_{2y}` (`m = 1, l = 1`) (Appendix A, line 1212). -/
theorem cauchyMinorY_euler_1_1 (γ u v H dx t : ℝ) :
    cauchyMinorY dx (t * dx) (eulerFluxJacX γ u v H) (eulerFluxJacY γ u v H) 1 1 =
      dx ^ 3 * (u * t - v) *
        ((γ - 1) * kineticEnergy u v * (t * (u * t - v) - γ * u) + t ^ 2 * u ^ 3 +
          2 * u * v ^ 2 - 3 * t * u ^ 2 * v +
          (γ - 1) * H * ((γ - 2) * u - t * (u * t - v))) := by
  rw [cauchyMinorY_eq_det_updateCol, euler_updateCol_A_det]
  norm_num; ring

/-- Explicit polynomial formula for `K^3_{2y}` (`m = 1, l = 2`) (Appendix A, line 1213). -/
theorem cauchyMinorY_euler_1_2 (γ u v H dx t : ℝ) :
    cauchyMinorY dx (t * dx) (eulerFluxJacX γ u v H) (eulerFluxJacY γ u v H) 2 1 =
      dx ^ 3 * (u * t - v) *
        (-u ^ 2 * (u * t - v) +
          (γ - 1) * ((γ + 1) * v - t * u) * kineticEnergy u v +
          (γ - 1) * H * (t * u - (γ - 1) * v)) := by
  rw [cauchyMinorY_eq_det_updateCol, euler_updateCol_A_det]
  norm_num; ring

/-- Explicit polynomial formula for `K^4_{2y}` (`m = 1, l = 3`) (Appendix A, line 1214). -/
theorem cauchyMinorY_euler_1_3 (γ u v H dx t : ℝ) :
    cauchyMinorY dx (t * dx) (eulerFluxJacX γ u v H) (eulerFluxJacY γ u v H) 3 1 =
      dx ^ 3 * (γ - 1) * (u * t - v) *
        (-(γ - 1) * H + (γ + 1) * kineticEnergy u v) := by
  rw [cauchyMinorY_eq_det_updateCol, euler_updateCol_A_det]
  norm_num; ring

/-- Explicit polynomial formula for `K^1_{3y}` (`m = 2, l = 0`) (Appendix A, line 1220). -/
theorem cauchyMinorY_euler_2_0 (γ u v H dx t : ℝ) :
    cauchyMinorY dx (t * dx) (eulerFluxJacX γ u v H) (eulerFluxJacY γ u v H) 0 2 =
      dx ^ 3 * (γ - 1) * kineticEnergy u v * (u * t - v) * t *
        (-(γ - 1) * H + (γ + 1) * kineticEnergy u v) := by
  rw [cauchyMinorY_eq_det_updateCol, euler_updateCol_A_det]
  norm_num; ring

/-- Explicit polynomial formula for `K^2_{3y}` (`m = 2, l = 1`) (Appendix A, line 1221). -/
theorem cauchyMinorY_euler_2_1 (γ u v H dx t : ℝ) :
    cauchyMinorY dx (t * dx) (eulerFluxJacX γ u v H) (eulerFluxJacY γ u v H) 1 2 =
      dx ^ 3 * (u * t - v) *
        ((γ - 1) * ((γ + 1) * t * u - v) * kineticEnergy u v +
          v ^ 2 * (u * t - v) +
          (γ - 1) * H * (v - (γ - 1) * t * u)) := by
  rw [cauchyMinorY_eq_det_updateCol, euler_updateCol_A_det]
  norm_num; ring

/-- Explicit polynomial formula for `K^3_{3y}` (`m = 2, l = 2`) (Appendix A, line 1222). -/
theorem cauchyMinorY_euler_2_2 (γ u v H dx t : ℝ) :
    cauchyMinorY dx (t * dx) (eulerFluxJacX γ u v H) (eulerFluxJacY γ u v H) 2 2 =
      dx ^ 3 * (u * t - v) * t *
        ((γ - 1) * H * ((γ - 1) * v - t * u) - 2 * (γ - 1) * v * kineticEnergy u v -
          (γ - 1) ^ 2 * v * kineticEnergy u v + u ^ 2 * (u * t - v) +
          (γ - 1) * t * u * kineticEnergy u v) := by
  rw [cauchyMinorY_eq_det_updateCol, euler_updateCol_A_det]
  norm_num; ring

/-- Explicit polynomial formula for `K^4_{3y}` (`m = 2, l = 3`) (Appendix A, line 1223). -/
theorem cauchyMinorY_euler_2_3 (γ u v H dx t : ℝ) :
    cauchyMinorY dx (t * dx) (eulerFluxJacX γ u v H) (eulerFluxJacY γ u v H) 3 2 =
      dx ^ 3 * (γ - 1) * (u * t - v) * t *
        ((γ - 1) * H - (γ + 1) * kineticEnergy u v) := by
  rw [cauchyMinorY_eq_det_updateCol, euler_updateCol_A_det]
  norm_num; ring

/-- Explicit polynomial formula for `K^1_{4y}` (`m = 3, l = 0`) (Appendix A, line 1229). -/
theorem cauchyMinorY_euler_3_0 (γ u v H dx t : ℝ) :
    cauchyMinorY dx (t * dx) (eulerFluxJacX γ u v H) (eulerFluxJacY γ u v H) 0 3 =
      -dx ^ 3 * (γ - 1) * kineticEnergy u v * (u * t - v) * (u + t * v) *
        ((γ - 1) * kineticEnergy u v + (2 - γ) * H) := by
  rw [cauchyMinorY_eq_det_updateCol, euler_updateCol_A_det]
  norm_num; ring

/-- Explicit polynomial formula for `K^2_{4y}` (`m = 3, l = 1`) (Appendix A, line 1230). -/
theorem cauchyMinorY_euler_3_1 (γ u v H dx t : ℝ) :
    cauchyMinorY dx (t * dx) (eulerFluxJacX γ u v H) (eulerFluxJacY γ u v H) 1 3 =
      -dx ^ 3 * (u * t - v) *
        (2 * (γ - 1) * kineticEnergy u v + γ * (u * t - v) * v) *
        ((γ - 1) * kineticEnergy u v + (2 - γ) * H) := by
  rw [cauchyMinorY_eq_det_updateCol, euler_updateCol_A_det]
  norm_num; ring

/-- Explicit polynomial formula for `K^3_{4y}` (`m = 3, l = 2`) (Appendix A, line 1231). -/
theorem cauchyMinorY_euler_3_2 (γ u v H dx t : ℝ) :
    cauchyMinorY dx (t * dx) (eulerFluxJacX γ u v H) (eulerFluxJacY γ u v H) 2 3 =
      dx ^ 3 * (u * t - v) *
        (-u * (u * t - v) + (γ - 1) * t * v ^ 2 + (γ - 1) * u * v) *
        ((γ - 1) * kineticEnergy u v + (2 - γ) * H) := by
  rw [cauchyMinorY_eq_det_updateCol, euler_updateCol_A_det]
  norm_num; ring

/-- Explicit polynomial formula for `K^4_{4y}` (`m = 3, l = 3`) (Appendix A, lines 1232–1233). -/
theorem cauchyMinorY_euler_3_3 (γ u v H dx t : ℝ) :
    cauchyMinorY dx (t * dx) (eulerFluxJacX γ u v H) (eulerFluxJacY γ u v H) 3 3 =
      dx ^ 3 * (u * t - v) *
        (u * (u * t - v) ^ 2 + γ * (γ - 1) * u * kineticEnergy u v +
          (γ - 1) * t ^ 2 * u * kineticEnergy u v +
          (γ - 1) ^ 2 * t * v * kineticEnergy u v -
          (γ - 1) ^ 2 * H * u - (γ - 1) ^ 2 * H * t * v -
          (γ - 1) * H * t ^ 2 * u + (γ - 1) * H * t * v) := by
  rw [cauchyMinorY_eq_det_updateCol, euler_updateCol_A_det]
  norm_num; ring

/-! ### 2. Normalized Compatibility Forms (`e_drhodx2`–`e_drhoEdx2`, §3.2) -/

/-- Normalized compatibility differential form (`e_drhodx2`) obtained after factoring out
`dx³ κ` from the `∂ρ/∂x` Cramer numerator. -/
def normCompatDensityX (γ u v H t : ℝ) (dW : Fin 4 → ℝ) : ℝ :=
  let γ₁ := γ - 1;
  let Ec := kineticEnergy u v;
  let κ := u * t - v;
  -(v * κ ^ 2 - γ₁ * v * (1 + t ^ 2) * H + γ₁ * (u * t + v) * Ec +
      2 * γ₁ * t ^ 2 * v * Ec) * dW 0 +
    t * (γ * κ * v + 2 * γ₁ * Ec) * dW 1 +
    t * (-2 * t * Ec + γ * v * (t * v + u)) * dW 2 -
    t * γ₁ * (t * v + u) * dW 3

/-- Normalized compatibility differential form (`e_drhoudx2`) obtained after factoring out
`dx³ κ` from the `∂(ρu)/∂x` Cramer numerator. -/
def normCompatMomentumXX (γ u v H t : ℝ) (dW : Fin 4 → ℝ) : ℝ :=
  let γ₁ := γ - 1;
  let Ec := kineticEnergy u v;
  let κ := u * t - v;
  -γ₁ * t * Ec * (-γ₁ * H + (γ + 1) * Ec) * dW 0 +
    (γ₁ * (γ * t * u + κ) * Ec + v ^ 2 * κ + γ₁ * (v - γ₁ * t * u) * H) * dW 1 -
    t * (u ^ 2 * κ + γ₁ * (κ - γ * v) * Ec + γ₁ * (γ₁ * v - u * t) * H) * dW 2 +
    t * γ₁ * (γ₁ * H - (γ + 1) * Ec) * dW 3

/-- Normalized compatibility differential form (`e_drhovdx2`) obtained after factoring out
`dx³ κ` from the `∂(ρv)/∂x` Cramer numerator. -/
def normCompatMomentumYX (γ u v H t : ℝ) (dW : Fin 4 → ℝ) : ℝ :=
  let γ₁ := γ - 1;
  let Ec := kineticEnergy u v;
  let κ := u * t - v;
  γ₁ * Ec * t ^ 2 * (γ₁ * H - (γ + 1) * Ec) * dW 0 -
    t * (-v ^ 2 * κ - γ₁ * κ * Ec - γ * γ₁ * t * u * Ec +
      γ₁ * (γ₁ * t * u - v) * H) * dW 1 +
    (-v ^ 3 + 3 * t * u * v ^ 2 - 2 * t ^ 2 * u ^ 2 * v +
      γ₁ * ((2 - γ) * t ^ 2 * v - κ) * H + γ₁ * (γ * t ^ 2 * v + κ) * Ec) * dW 2 -
    t ^ 2 * γ₁ * (-γ₁ * H + (γ + 1) * Ec) * dW 3

/-- Normalized compatibility differential form (`e_drhoEdx2`) obtained after factoring out
`dx³ κ` from the `∂(ρE)/∂x` Cramer numerator. -/
def normCompatEnergyX (γ u v H t : ℝ) (dW : Fin 4 → ℝ) : ℝ :=
  let γ₁ := γ - 1;
  let Ec := kineticEnergy u v;
  let κ := u * t - v;
  -γ₁ * t * (u + t * v) * Ec * (γ₁ * Ec + (2 - γ) * H) * dW 0 +
    t * (γ₁ * u ^ 2 + v * κ + γ₁ * t * u * v) * (γ₁ * Ec + (2 - γ) * H) * dW 1 -
    t * (u * κ - γ₁ * t * v ^ 2 - γ₁ * u * v) * (γ₁ * Ec + (2 - γ) * H) * dW 2 +
    (-v * κ ^ 2 - γ₁ * ((1 + γ * t ^ 2) * v + γ₁ * t * u) * Ec +
      γ₁ ^ 2 * t * (u + t * v) * H - γ₁ * κ * H) * dW 3

theorem normCompatDensityX_def (γ u v H t : ℝ) (dW : Fin 4 → ℝ) :
    normCompatDensityX γ u v H t dW =
      -(v * (u * t - v) ^ 2 - (γ - 1) * v * (1 + t ^ 2) * H +
          (γ - 1) * (u * t + v) * kineticEnergy u v +
          2 * (γ - 1) * t ^ 2 * v * kineticEnergy u v) * dW 0 +
        t * (γ * (u * t - v) * v + 2 * (γ - 1) * kineticEnergy u v) * dW 1 +
        t * (-2 * t * kineticEnergy u v + γ * v * (t * v + u)) * dW 2 -
        t * (γ - 1) * (t * v + u) * dW 3 := by
  unfold normCompatDensityX; rfl

theorem normCompatMomentumXX_def (γ u v H t : ℝ) (dW : Fin 4 → ℝ) :
    normCompatMomentumXX γ u v H t dW =
      -(γ - 1) * t * kineticEnergy u v * (-(γ - 1) * H + (γ + 1) * kineticEnergy u v) * dW 0 +
        ((γ - 1) * (γ * t * u + (u * t - v)) * kineticEnergy u v + v ^ 2 * (u * t - v) +
          (γ - 1) * (v - (γ - 1) * t * u) * H) * dW 1 -
        t * (u ^ 2 * (u * t - v) + (γ - 1) * ((u * t - v) - γ * v) * kineticEnergy u v +
          (γ - 1) * ((γ - 1) * v - u * t) * H) * dW 2 +
        t * (γ - 1) * ((γ - 1) * H - (γ + 1) * kineticEnergy u v) * dW 3 := by
  unfold normCompatMomentumXX; rfl

theorem normCompatMomentumYX_def (γ u v H t : ℝ) (dW : Fin 4 → ℝ) :
    normCompatMomentumYX γ u v H t dW =
      (γ - 1) * kineticEnergy u v * t ^ 2 * ((γ - 1) * H - (γ + 1) * kineticEnergy u v) * dW 0 -
        t * (-v ^ 2 * (u * t - v) - (γ - 1) * (u * t - v) * kineticEnergy u v -
          γ * (γ - 1) * t * u * kineticEnergy u v +
          (γ - 1) * ((γ - 1) * t * u - v) * H) * dW 1 +
        (-v ^ 3 + 3 * t * u * v ^ 2 - 2 * t ^ 2 * u ^ 2 * v +
          (γ - 1) * ((2 - γ) * t ^ 2 * v - (u * t - v)) * H +
          (γ - 1) * (γ * t ^ 2 * v + (u * t - v)) * kineticEnergy u v) * dW 2 -
        t ^ 2 * (γ - 1) * (-(γ - 1) * H + (γ + 1) * kineticEnergy u v) * dW 3 := by
  unfold normCompatMomentumYX; rfl

theorem normCompatEnergyX_def (γ u v H t : ℝ) (dW : Fin 4 → ℝ) :
    normCompatEnergyX γ u v H t dW =
      -(γ - 1) * t * (u + t * v) * kineticEnergy u v *
          ((γ - 1) * kineticEnergy u v + (2 - γ) * H) * dW 0 +
        t * ((γ - 1) * u ^ 2 + v * (u * t - v) + (γ - 1) * t * u * v) *
          ((γ - 1) * kineticEnergy u v + (2 - γ) * H) * dW 1 -
        t * (u * (u * t - v) - (γ - 1) * t * v ^ 2 - (γ - 1) * u * v) *
          ((γ - 1) * kineticEnergy u v + (2 - γ) * H) * dW 2 +
        (-v * (u * t - v) ^ 2 -
          (γ - 1) * ((1 + γ * t ^ 2) * v + (γ - 1) * t * u) * kineticEnergy u v +
          (γ - 1) ^ 2 * t * (u + t * v) * H - (γ - 1) * (u * t - v) * H) * dW 3 := by
  unfold normCompatEnergyX; rfl

/-- Exact factorization of the `∂ρ/∂x` compatibility sum as `dx³ (u t - v) normCompatDensityX`. -/
theorem sum_minorX_euler_0_eq (γ u v H dx t : ℝ) (dW : Fin 4 → ℝ) :
    (∑ l : Fin 4, (-1 : ℝ) ^ (l.val + (0 : Fin 4).val) *
      cauchyMinorX dx (t * dx) (eulerFluxJacX γ u v H) (eulerFluxJacY γ u v H) l 0 * dW l) =
      dx ^ 3 * (u * t - v) * normCompatDensityX γ u v H t dW := by
  rw [Fin.sum_univ_four, cauchyMinorX_euler_0_0, cauchyMinorX_euler_0_1,
    cauchyMinorX_euler_0_2, cauchyMinorX_euler_0_3, normCompatDensityX_def]
  norm_num; ring

/-- Exact factorization of the `∂(ρu)/∂x` compatibility sum as
`dx³ (u t - v) normCompatMomentumXX`. -/
theorem sum_minorX_euler_1_eq (γ u v H dx t : ℝ) (dW : Fin 4 → ℝ) :
    (∑ l : Fin 4, (-1 : ℝ) ^ (l.val + (1 : Fin 4).val) *
      cauchyMinorX dx (t * dx) (eulerFluxJacX γ u v H) (eulerFluxJacY γ u v H) l 1 * dW l) =
      dx ^ 3 * (u * t - v) * normCompatMomentumXX γ u v H t dW := by
  rw [Fin.sum_univ_four, cauchyMinorX_euler_1_0, cauchyMinorX_euler_1_1,
    cauchyMinorX_euler_1_2, cauchyMinorX_euler_1_3, normCompatMomentumXX_def]
  norm_num; ring

/-- Exact factorization of the `∂(ρv)/∂x` compatibility sum as
`dx³ (u t - v) normCompatMomentumYX`. -/
theorem sum_minorX_euler_2_eq (γ u v H dx t : ℝ) (dW : Fin 4 → ℝ) :
    (∑ l : Fin 4, (-1 : ℝ) ^ (l.val + (2 : Fin 4).val) *
      cauchyMinorX dx (t * dx) (eulerFluxJacX γ u v H) (eulerFluxJacY γ u v H) l 2 * dW l) =
      dx ^ 3 * (u * t - v) * normCompatMomentumYX γ u v H t dW := by
  rw [Fin.sum_univ_four, cauchyMinorX_euler_2_0, cauchyMinorX_euler_2_1,
    cauchyMinorX_euler_2_2, cauchyMinorX_euler_2_3, normCompatMomentumYX_def]
  norm_num; ring

/-- Exact factorization of the `∂(ρE)/∂x` compatibility sum as
`dx³ (u t - v) normCompatEnergyX`. -/
theorem sum_minorX_euler_3_eq (γ u v H dx t : ℝ) (dW : Fin 4 → ℝ) :
    (∑ l : Fin 4, (-1 : ℝ) ^ (l.val + (3 : Fin 4).val) *
      cauchyMinorX dx (t * dx) (eulerFluxJacX γ u v H) (eulerFluxJacY γ u v H) l 3 * dW l) =
      dx ^ 3 * (u * t - v) * normCompatEnergyX γ u v H t dW := by
  rw [Fin.sum_univ_four, cauchyMinorX_euler_3_0, cauchyMinorX_euler_3_1,
    cauchyMinorX_euler_3_2, cauchyMinorX_euler_3_3, normCompatEnergyX_def, kineticEnergy_def]
  norm_num; ring

/-- Normalized compatibility equations `e_drhodx2`–`e_drhoEdx2` along any characteristic curve
with `dx ≠ 0` and `u t - v ≠ 0` (§3.2, lines 771–816). -/
theorem euler_normCompat_eq_zero_of_compat {γ u v H dx t : ℝ}
    (hdx : dx ≠ 0) (hκ : u * t - v ≠ 0)
    (dW : Fin 4 → ℝ) (sol : Fin 4 ⊕ Fin 4 → ℝ)
    (hsol : (cauchyMatrix dx (t * dx) (eulerFluxJacX γ u v H) (eulerFluxJacY γ u v H)) *ᵥ sol =
      Sum.elim dW 0)
    (hdet : (cauchyMatrix dx (t * dx) (eulerFluxJacX γ u v H) (eulerFluxJacY γ u v H)).det = 0) :
    normCompatDensityX γ u v H t dW = 0 ∧
      normCompatMomentumXX γ u v H t dW = 0 ∧
      normCompatMomentumYX γ u v H t dW = 0 ∧
      normCompatEnergyX γ u v H t dW = 0 := by
  have hfac : dx ^ 3 * (u * t - v) ≠ 0 := mul_ne_zero (pow_ne_zero 3 hdx) hκ
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hc := cauchyMatrix_compat_x_of_det_eq_zero dx (t * dx)
      (eulerFluxJacX γ u v H) (eulerFluxJacY γ u v H) dW sol hsol hdet 0
    rw [sum_minorX_euler_0_eq] at hc
    exact (mul_eq_zero.mp hc).resolve_left hfac
  · have hc := cauchyMatrix_compat_x_of_det_eq_zero dx (t * dx)
      (eulerFluxJacX γ u v H) (eulerFluxJacY γ u v H) dW sol hsol hdet 1
    rw [sum_minorX_euler_1_eq] at hc
    exact (mul_eq_zero.mp hc).resolve_left hfac
  · have hc := cauchyMatrix_compat_x_of_det_eq_zero dx (t * dx)
      (eulerFluxJacX γ u v H) (eulerFluxJacY γ u v H) dW sol hsol hdet 2
    rw [sum_minorX_euler_2_eq] at hc
    exact (mul_eq_zero.mp hc).resolve_left hfac
  · have hc := cauchyMatrix_compat_x_of_det_eq_zero dx (t * dx)
      (eulerFluxJacX γ u v H) (eulerFluxJacY γ u v H) dW sol hsol hdet 3
    rw [sum_minorX_euler_3_eq] at hc
    exact (mul_eq_zero.mp hc).resolve_left hfac

/-! ### 3. Streamtrace Differential Forms (`e_p2`, `e_p3`, `e_p4`) & Conservation Laws (§3.3) -/

/-- Streamtrace limit `t = v / u` of `normCompatDensityX`, yielding `streamtraceForm1` (`e_p2`). -/
theorem streamtrace_limit_density {γ u v H : ℝ} (hu : u ≠ 0) (dW : Fin 4 → ℝ) :
    normCompatDensityX γ u v H (v / u) dW =
      -(γ - 1) * v * (u ^ 2 + v ^ 2) / u ^ 2 * streamtraceForm1 u v H dW := by
  rw [normCompatDensityX_def, streamtraceForm1_def, kineticEnergy_def]
  field_simp [hu]
  ring

/-- Streamtrace limit `t = v / u` of `normCompatMomentumXX`, yielding `streamtraceForm2`
(`e_p3`). -/
theorem streamtrace_limit_momentumX {γ u v H : ℝ} (hu : u ≠ 0) (dW : Fin 4 → ℝ) :
    normCompatMomentumXX γ u v H (v / u) dW =
      -(γ - 1) * (v / u) * streamtraceForm2 γ u v H dW := by
  rw [normCompatMomentumXX_def, streamtraceForm2_def, kineticEnergy_def]
  field_simp [hu]
  ring

/-- Streamtrace limit `t = v / u` of `normCompatMomentumYX`, yielding `streamtraceForm2` a second
time (`e_p3`). -/
theorem streamtrace_limit_momentumY {γ u v H : ℝ} (hu : u ≠ 0) (dW : Fin 4 → ℝ) :
    normCompatMomentumYX γ u v H (v / u) dW =
      -(γ - 1) * (v / u) ^ 2 * streamtraceForm2 γ u v H dW := by
  rw [normCompatMomentumYX_def, streamtraceForm2_def, kineticEnergy_def]
  field_simp [hu]
  ring

/-- Streamtrace limit `t = v / u` of `normCompatEnergyX`, yielding `streamtraceForm3` (`e_p4`). -/
theorem streamtrace_limit_energy {γ u v H : ℝ} (hu : u ≠ 0) (dW : Fin 4 → ℝ) :
    normCompatEnergyX γ u v H (v / u) dW =
      (γ - 1) * v * (u ^ 2 + v ^ 2) / u ^ 2 * streamtraceForm3 γ u v H dW := by
  rw [normCompatEnergyX_def, streamtraceForm3_def, kineticEnergy_def]
  field_simp [hu]
  ring

/-- Linear dependency among the three streamtrace differential forms (§3.3, line 864):
`E_c · streamtraceForm1 - streamtraceForm2 = streamtraceForm3`. -/
theorem streamtraceForm_linear_relation (γ u v H : ℝ) (dW : Fin 4 → ℝ) :
    kineticEnergy u v * streamtraceForm1 u v H dW - streamtraceForm2 γ u v H dW =
      streamtraceForm3 γ u v H dW := by
  rw [streamtraceForm1_def, streamtraceForm2_def, streamtraceForm3_def]
  ring

/-- Rank-2 linear independence of `streamtraceForm1` (`e_p2`) and `streamtraceForm2` (`e_p3`) on
`Fin 4 → ℝ` whenever `(u, v) ≠ (0, 0)` and `E_c - H ≠ 0` (§3.3, line 865). -/
theorem streamtraceForm_linearIndependent {γ u v H : ℝ}
    (hvel : u ≠ 0 ∨ v ≠ 0) (hEH : kineticEnergy u v - H ≠ 0) :
    LinearIndependent ℝ ![streamtraceForm1 u v H, streamtraceForm2 γ u v H] := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  rw [Fin.sum_univ_two] at hc
  have h1 := congrFun hc ![0, 1, 0, 0]
  have h2 := congrFun hc ![0, 0, 1, 0]
  have h3 := congrFun hc ![0, 0, 0, 1]
  simp only [Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul, Fin.isValue,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    streamtraceForm1_def, streamtraceForm2_def] at h1 h2 h3
  norm_num [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val'] at h1 h2 h3
  have hc0 : c 0 = -(((γ + 1) * kineticEnergy u v - (γ - 1) * H) * c 1) := by
    linear_combination h3
  have hrel1 : u * (kineticEnergy u v - H) * c 1 = 0 := by
    rw [hc0] at h1
    linear_combination h1
  have hrel2 : v * (kineticEnergy u v - H) * c 1 = 0 := by
    rw [hc0] at h2
    linear_combination h2
  have hc1 : c 1 = 0 := by
    rcases hvel with hu | hv
    · exact (mul_eq_zero.mp hrel1).resolve_left (mul_ne_zero hu hEH)
    · exact (mul_eq_zero.mp hrel2).resolve_left (mul_ne_zero hv hEH)
  have hc0' : c 0 = 0 := by rw [hc0, hc1, mul_zero, neg_zero]
  intro i
  fin_cases i <;> assumption

/-- Physical-state corollary: for any `IsPhysicalState2D γ W` with `(u, v) ≠ (0, 0)`,
`streamtraceForm1` and `streamtraceForm2` are linearly independent (§3.3, line 865). -/
theorem streamtraceForm_linearIndependent_of_isPhysicalState2D {γ : ℝ} {W : Fin 4 → ℝ}
    (hphys : IsPhysicalState2D γ W)
    (hvel : velocityX W ≠ 0 ∨ velocityY W ≠ 0) :
    LinearIndependent ℝ
      ![streamtraceForm1 (velocityX W) (velocityY W) (totalEnthalpy γ W),
        streamtraceForm2 γ (velocityX W) (velocityY W) (totalEnthalpy γ W)] := by
  rw [isPhysicalState2D_iff] at hphys
  rcases hphys with ⟨hγ, hρ, hp⟩
  have hdiff : totalEnthalpy γ W - kineticEnergy (velocityX W) (velocityY W) =
      γ * pressure γ W / ((γ - 1) * density W) :=
    totalEnthalpy_sub_kineticEnergy (ne_of_gt hγ) hρ.ne'
  have hpos : 0 < totalEnthalpy γ W - kineticEnergy (velocityX W) (velocityY W) := by
    rw [hdiff]
    exact div_pos (mul_pos (by linarith) hp) (mul_pos (by linarith) hρ)
  exact streamtraceForm_linearIndependent hvel (by linarith)

/-! ### 4. Euler Flux Derivatives & Exact Trajectory Conservation Laws (§2.2, §3.3) -/

/-- Exact chain-rule derivative of `velocityX (W s') = (ρu) / ρ`. -/
theorem hasDerivAt_velocityX {W : ℝ → Fin 4 → ℝ} {dW : Fin 4 → ℝ} {s : ℝ}
    (hW : ∀ i : Fin 4, HasDerivAt (fun s' ↦ W s' i) (dW i) s)
    (hρ : density (W s) ≠ 0) :
    HasDerivAt (fun s' ↦ velocityX (W s'))
      ((dW 1 - velocityX (W s) * dW 0) / density (W s)) s := by
  simp only [velocityX_def, density_def] at hρ ⊢
  refine ((hW 1).fun_div (hW 0) hρ).congr_deriv ?_
  field_simp [hρ]

/-- Exact chain-rule derivative of `velocityY (W s') = (ρv) / ρ`. -/
theorem hasDerivAt_velocityY {W : ℝ → Fin 4 → ℝ} {dW : Fin 4 → ℝ} {s : ℝ}
    (hW : ∀ i : Fin 4, HasDerivAt (fun s' ↦ W s' i) (dW i) s)
    (hρ : density (W s) ≠ 0) :
    HasDerivAt (fun s' ↦ velocityY (W s'))
      ((dW 2 - velocityY (W s) * dW 0) / density (W s)) s := by
  simp only [velocityY_def, density_def] at hρ ⊢
  refine ((hW 2).fun_div (hW 0) hρ).congr_deriv ?_
  field_simp [hρ]

/-- Exact chain-rule derivative of specific kinetic energy `E_c = (u² + v²) / 2`. -/
theorem hasDerivAt_kineticEnergy {W : ℝ → Fin 4 → ℝ} {dW : Fin 4 → ℝ} {s : ℝ}
    (hW : ∀ i : Fin 4, HasDerivAt (fun s' ↦ W s' i) (dW i) s)
    (hρ : density (W s) ≠ 0) :
    HasDerivAt (fun s' ↦ kineticEnergy (velocityX (W s')) (velocityY (W s')))
      ((velocityX (W s) * dW 1 + velocityY (W s) * dW 2 -
        2 * kineticEnergy (velocityX (W s)) (velocityY (W s)) * dW 0) / density (W s)) s := by
  have hu := hasDerivAt_velocityX hW hρ
  have hv := hasDerivAt_velocityY hW hρ
  have hEc := ((hu.fun_pow 2).fun_add (hv.fun_pow 2)).div_const 2
  simp only [kineticEnergy_def]
  refine hEc.congr_deriv ?_
  simp only [velocityX_def, velocityY_def, density_def] at hρ ⊢
  norm_num
  field_simp [hρ]
  ring

/-- Exact chain-rule derivative of static pressure `p = (γ - 1)(ρE - ρ E_c)`. -/
theorem hasDerivAt_pressure {γ : ℝ} {W : ℝ → Fin 4 → ℝ} {dW : Fin 4 → ℝ} {s : ℝ}
    (hW : ∀ i : Fin 4, HasDerivAt (fun s' ↦ W s' i) (dW i) s)
    (hρ : density (W s) ≠ 0) :
    HasDerivAt (fun s' ↦ pressure γ (W s'))
      ((γ - 1) * (kineticEnergy (velocityX (W s)) (velocityY (W s)) * dW 0 -
        velocityX (W s) * dW 1 - velocityY (W s) * dW 2 + dW 3)) s := by
  have hEc := hasDerivAt_kineticEnergy hW hρ
  have hp := ((hW 3).fun_sub ((hW 0).fun_mul hEc)).const_mul (γ - 1)
  simp only [pressure_def, density_def] at hρ ⊢
  refine hp.congr_deriv ?_
  simp only [kineticEnergy_def, velocityX_def, velocityY_def, density_def] at hρ ⊢
  field_simp [hρ]
  ring

/-- Exact Jacobian–vector product identity `d(F_x(W(s)))/ds = A(W(s)) *ᵥ dW` for the
2D compressible Euler flux `eulerFluxX` (§2.2, §3.2). -/
theorem hasDerivAt_eulerFluxX {γ : ℝ} {W : ℝ → Fin 4 → ℝ} {dW : Fin 4 → ℝ} {s : ℝ}
    (hW : ∀ i : Fin 4, HasDerivAt (fun s' ↦ W s' i) (dW i) s)
    (hρ : density (W s) ≠ 0) :
    ∀ i : Fin 4, HasDerivAt (fun s' ↦ eulerFluxX γ (W s') i)
      ((eulerFluxJacX γ (velocityX (W s)) (velocityY (W s)) (totalEnthalpy γ (W s)) *ᵥ dW) i)
      s := by
  have hu := hasDerivAt_velocityX hW hρ
  have hv := hasDerivAt_velocityY hW hρ
  have hp := hasDerivAt_pressure (γ := γ) hW hρ
  have hW0 : W s 0 ≠ 0 := by simpa [density_def] using hρ
  intro i
  simp only [eulerFluxX_def]
  fin_cases i
  · refine (hW 1).congr_deriv ?_
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  · refine (((hW 1).fun_mul hu).fun_add hp).congr_deriv ?_
    rw [Matrix.mulVec, dotProduct, Fin.sum_univ_four]
    simp only [Fin.isValue, eulerFluxJacX_apply, Matrix.of_apply, velocityX_def, velocityY_def,
      density_def, kineticEnergy_def]
    norm_num [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val']
    field_simp [hW0]
    ring
  · refine ((hW 1).fun_mul hv).congr_deriv ?_
    rw [Matrix.mulVec, dotProduct, Fin.sum_univ_four]
    simp only [Fin.isValue, eulerFluxJacX_apply, Matrix.of_apply, velocityX_def, velocityY_def,
      density_def]
    norm_num [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val']
    field_simp [hW0]
    ring
  · refine (((hW 3).fun_add hp).fun_mul hu).congr_deriv ?_
    rw [Matrix.mulVec, dotProduct, Fin.sum_univ_four]
    simp only [Fin.isValue, eulerFluxJacX_apply, Matrix.of_apply, totalEnthalpy_def,
      totalEnergy_def, pressure_def, velocityX_def, velocityY_def, density_def, kineticEnergy_def]
    norm_num [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val']
    field_simp [hW0]
    ring

/-- Exact Jacobian–vector product identity `d(F_y(W(s)))/ds = B(W(s)) *ᵥ dW` for the
2D compressible Euler flux `eulerFluxY` (§2.2, §3.2). -/
theorem hasDerivAt_eulerFluxY {γ : ℝ} {W : ℝ → Fin 4 → ℝ} {dW : Fin 4 → ℝ} {s : ℝ}
    (hW : ∀ i : Fin 4, HasDerivAt (fun s' ↦ W s' i) (dW i) s)
    (hρ : density (W s) ≠ 0) :
    ∀ i : Fin 4, HasDerivAt (fun s' ↦ eulerFluxY γ (W s') i)
      ((eulerFluxJacY γ (velocityX (W s)) (velocityY (W s)) (totalEnthalpy γ (W s)) *ᵥ dW) i)
      s := by
  have hu := hasDerivAt_velocityX hW hρ
  have hv := hasDerivAt_velocityY hW hρ
  have hp := hasDerivAt_pressure (γ := γ) hW hρ
  have hW0 : W s 0 ≠ 0 := by simpa [density_def] using hρ
  intro i
  simp only [eulerFluxY_def]
  fin_cases i
  · refine (hW 2).congr_deriv ?_
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  · refine ((hW 2).fun_mul hu).congr_deriv ?_
    rw [Matrix.mulVec, dotProduct, Fin.sum_univ_four]
    simp only [Fin.isValue, eulerFluxJacY_apply, Matrix.of_apply, velocityX_def, velocityY_def,
      density_def]
    norm_num [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val']
    field_simp [hW0]
    ring
  · refine (((hW 2).fun_mul hv).fun_add hp).congr_deriv ?_
    rw [Matrix.mulVec, dotProduct, Fin.sum_univ_four]
    simp only [Fin.isValue, eulerFluxJacY_apply, Matrix.of_apply, velocityX_def, velocityY_def,
      density_def, kineticEnergy_def]
    norm_num [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val']
    field_simp [hW0]
    ring
  · refine (((hW 3).fun_add hp).fun_mul hv).congr_deriv ?_
    rw [Matrix.mulVec, dotProduct, Fin.sum_univ_four]
    simp only [Fin.isValue, eulerFluxJacY_apply, Matrix.of_apply, totalEnthalpy_def,
      totalEnergy_def, pressure_def, velocityX_def, velocityY_def, density_def, kineticEnergy_def]
    norm_num [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val']
    field_simp [hW0]
    ring

/-- Exact differential of `p / ρ^γ` along a differentiable trajectory `W : ℝ → Fin 4 → ℝ` (`e_q1`,
§3.3 line 874): `ρ^γ d(p / ρ^γ) / ds = (γ - 1) streamtraceForm1(W)(dW/ds)`. -/
theorem hasDerivAt_pressure_div_rpow_density {γ : ℝ}
    {W : ℝ → Fin 4 → ℝ} {dW : Fin 4 → ℝ} {s : ℝ}
    (hW : ∀ i : Fin 4, HasDerivAt (fun s' ↦ W s' i) (dW i) s)
    (hρ : 0 < density (W s)) :
    HasDerivAt (fun s' ↦ pressure γ (W s') / density (W s') ^ γ)
      ((γ - 1) / density (W s) ^ γ *
        streamtraceForm1 (velocityX (W s)) (velocityY (W s)) (totalEnthalpy γ (W s)) dW) s := by
  have hp := hasDerivAt_pressure (γ := γ) hW hρ.ne'
  have hpow : HasDerivAt (fun s' ↦ density (W s') ^ γ)
      (dW 0 * γ * density (W s) ^ (γ - 1)) s := by
    simpa only [density_def] using (hW 0).rpow_const (Or.inl (by simpa [density_def] using hρ.ne'))
  have hpow_ne : density (W s) ^ γ ≠ 0 := (Real.rpow_pos_of_pos hρ γ).ne'
  refine (hp.fun_div hpow hpow_ne).congr_deriv ?_
  have hpow_split : density (W s) ^ γ = density (W s) ^ (γ - 1) * density (W s) := by
    rw [← Real.rpow_add_one hρ.ne', sub_add_cancel]
  have hpow1_ne : density (W s) ^ (γ - 1) ≠ 0 := (Real.rpow_pos_of_pos hρ (γ - 1)).ne'
  simp only [streamtraceForm1_def, totalEnthalpy_def, totalEnergy_def, pressure_def,
    velocityX_def, velocityY_def, density_def, kineticEnergy_def] at hρ hpow_split hpow1_ne ⊢
  rw [hpow_split]
  field_simp [hρ.ne', hpow1_ne]
  ring

/-- Exact differential of total enthalpy `H = E + p / ρ` along a differentiable trajectory
`W : ℝ → Fin 4 → ℝ` (`e_q2`, §3.3 line 875). -/
theorem hasDerivAt_totalEnthalpy {γ : ℝ}
    {W : ℝ → Fin 4 → ℝ} {dW : Fin 4 → ℝ} {s : ℝ}
    (hW : ∀ i : Fin 4, HasDerivAt (fun s' ↦ W s' i) (dW i) s)
    (hρ : density (W s) ≠ 0) :
    HasDerivAt (fun s' ↦ totalEnthalpy γ (W s'))
      (((-γ * totalEnergy (W s) + 2 * (γ - 1) * kineticEnergy (velocityX (W s)) (velocityY (W s))) *
          dW 0 - (γ - 1) * velocityX (W s) * dW 1 -
          (γ - 1) * velocityY (W s) * dW 2 + γ * dW 3) / density (W s)) s := by
  have hp := hasDerivAt_pressure (γ := γ) hW hρ
  have hW0 : W s 0 ≠ 0 := by simpa only [density_def] using hρ
  have hE := (hW 3).fun_div (hW 0) hW0
  have hpρ := hp.fun_div (hW 0) hW0
  simp only [totalEnthalpy_def, totalEnergy_def, density_def]
  refine (hE.fun_add hpρ).congr_deriv ?_
  simp only [pressure_def, velocityX_def, velocityY_def, density_def, kineticEnergy_def] at hρ ⊢
  field_simp [hρ]
  ring

/-- Algebraic elimination (`lines 881–883` of §3.3): when `streamtraceForm1 = 0`,
`streamtraceForm2 = 0`, and `E_c ≠ H`, the differential form `ρ dH` vanishes identically. -/
theorem totalEnthalpy_form_eq_zero_of_streamtraceForms {γ u v H E : ℝ} {dW : Fin 4 → ℝ}
    (hH : H = γ * E - (γ - 1) * kineticEnergy u v)
    (hEH : kineticEnergy u v ≠ H)
    (hf1 : streamtraceForm1 u v H dW = 0)
    (hf2 : streamtraceForm2 γ u v H dW = 0) :
    (-γ * E + 2 * (γ - 1) * kineticEnergy u v) * dW 0 -
      (γ - 1) * u * dW 1 - (γ - 1) * v * dW 2 + γ * dW 3 = 0 := by
  have hf3 : streamtraceForm3 γ u v H dW = 0 := by
    rw [← streamtraceForm_linear_relation, hf1, hf2, mul_zero, sub_zero]
  set G : ℝ := (γ - 1) * kineticEnergy u v + (2 - γ) * H
  have hcomb : G * streamtraceForm1 u v H dW + streamtraceForm3 γ u v H dW =
      (H - kineticEnergy u v) * (-G * dW 0 + dW 3) := by
    dsimp only [G]
    rw [streamtraceForm1_def, streamtraceForm3_def]
    ring
  rw [hf1, hf3, mul_zero, add_zero] at hcomb
  have hGd : -G * dW 0 + dW 3 = 0 :=
    (mul_eq_zero.mp hcomb.symm).resolve_left (sub_ne_zero.mpr hEH.symm)
  have hid : (-G * dW 0 + dW 3) + (γ - 1) * streamtraceForm1 u v H dW =
      (-γ * E + 2 * (γ - 1) * kineticEnergy u v) * dW 0 -
        (γ - 1) * u * dW 1 - (γ - 1) * v * dW 2 + γ * dW 3 := by
    dsimp only [G]
    rw [streamtraceForm1_def, hH]
    ring
  rw [← hid, hGd, hf1, mul_zero, add_zero]

private lemma is_constOn_of_hasDerivAt_zero {I : Set ℝ} (hI : Convex ℝ I) {f : ℝ → ℝ}
    (hf : ∀ s ∈ I, HasDerivAt f 0 s) : ∀ s₁ ∈ I, ∀ s₂ ∈ I, f s₁ = f s₂ := fun s₁ hs₁ s₂ hs₂ ↦ by
  have h := hI.norm_image_sub_le_of_norm_hasDerivWithin_le (C := (0 : ℝ))
    (fun x hx ↦ (hf x hx).hasDerivWithinAt) (fun _ _ ↦ by simp) hs₁ hs₂
  simpa [sub_eq_zero, eq_comm] using h

/-- Streamtrace conservation theorem (§3.3): along any differentiable trajectory `W : ℝ → Fin 4 → ℝ`
of physical states on a convex interval `I` satisfying `streamtraceForm1 = 0` and
`streamtraceForm2 = 0`, the isentropic ratio `p / ρ^γ`, the specific entropy `S`, and the specific
total enthalpy `H` are all constant on `I`. -/
theorem streamtrace_conservation_laws {γ cv : ℝ} {I : Set ℝ} (hI : Convex ℝ I)
    {W : ℝ → Fin 4 → ℝ} {dW : ℝ → Fin 4 → ℝ}
    (hphys : ∀ s ∈ I, IsPhysicalState2D γ (W s))
    (hderiv : ∀ s ∈ I, ∀ i : Fin 4, HasDerivAt (fun s' ↦ W s' i) (dW s i) s)
    (hf1 : ∀ s ∈ I,
      streamtraceForm1 (velocityX (W s)) (velocityY (W s)) (totalEnthalpy γ (W s)) (dW s) = 0)
    (hf2 : ∀ s ∈ I,
      streamtraceForm2 γ (velocityX (W s)) (velocityY (W s)) (totalEnthalpy γ (W s)) (dW s) = 0) :
    (∀ s₁ ∈ I, ∀ s₂ ∈ I,
      pressure γ (W s₁) / density (W s₁) ^ γ = pressure γ (W s₂) / density (W s₂) ^ γ) ∧
    (∀ s₁ ∈ I, ∀ s₂ ∈ I, entropy γ cv (W s₁) = entropy γ cv (W s₂)) ∧
    (∀ s₁ ∈ I, ∀ s₂ ∈ I, totalEnthalpy γ (W s₁) = totalEnthalpy γ (W s₂)) := by
  have hpr : ∀ s₁ ∈ I, ∀ s₂ ∈ I,
      pressure γ (W s₁) / density (W s₁) ^ γ = pressure γ (W s₂) / density (W s₂) ^ γ := by
    refine is_constOn_of_hasDerivAt_zero hI fun s hs ↦ ?_
    obtain ⟨_, hρ, _⟩ := isPhysicalState2D_iff.mp (hphys s hs)
    have hd := hasDerivAt_pressure_div_rpow_density (γ := γ) (hderiv s hs) hρ
    rwa [hf1 s hs, mul_zero] at hd
  refine ⟨hpr, ?_, ?_⟩
  · intro s₁ hs₁ s₂ hs₂
    simp only [entropy_def, hpr s₁ hs₁ s₂ hs₂]
  · refine is_constOn_of_hasDerivAt_zero hI fun s hs ↦ ?_
    obtain ⟨hγ, hρ, hp⟩ := isPhysicalState2D_iff.mp (hphys s hs)
    have hd := hasDerivAt_totalEnthalpy (γ := γ) (hderiv s hs) hρ.ne'
    have hH_rel := totalEnthalpy_eq_gamma_totalEnergy_sub (γ := γ) hρ.ne'
    have hEH : kineticEnergy (velocityX (W s)) (velocityY (W s)) ≠ totalEnthalpy γ (W s) := by
      have hdiff := totalEnthalpy_sub_kineticEnergy (W := W s) (ne_of_gt hγ) hρ.ne'
      have hpos : 0 < γ * pressure γ (W s) / ((γ - 1) * density (W s)) :=
        div_pos (mul_pos (by linarith) hp) (mul_pos (by linarith) hρ)
      linarith
    have hz := totalEnthalpy_form_eq_zero_of_streamtraceForms hH_rel hEH (hf1 s hs) (hf2 s hs)
    rwa [hz, zero_div] at hd

private lemma streamtraceForm1_dot_eulerCauchy (γ u v H : ℝ) (Wx Wy : Fin 4 → ℝ) :
    let r₁ : Fin 4 → ℝ := ![-H + u ^ 2 + v ^ 2, -u, -v, 1]
    r₁ ⬝ᵥ (eulerFluxJacX γ u v H *ᵥ Wx + eulerFluxJacY γ u v H *ᵥ Wy) =
      streamtraceForm1 u v H (u • Wx + v • Wy) := by
  intro r₁
  simp only [r₁, dotProduct, Matrix.mulVec, Fin.sum_univ_four, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul, Fin.isValue, eulerFluxJacX_apply, eulerFluxJacY_apply, streamtraceForm1_def,
    kineticEnergy_def, Matrix.of_apply]
  norm_num [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val']
  ring

private lemma streamtraceForm2_dot_eulerCauchy (γ u v H : ℝ) (Wx Wy : Fin 4 → ℝ) :
    let Ec := kineticEnergy u v
    let r₂ : Fin 4 → ℝ := ![2 * Ec ^ 2, -u * (H + Ec), -v * (H + Ec), 2 * Ec]
    r₂ ⬝ᵥ (eulerFluxJacX γ u v H *ᵥ Wx + eulerFluxJacY γ u v H *ᵥ Wy) =
      streamtraceForm2 γ u v H (u • Wx + v • Wy) := by
  intro Ec r₂
  simp only [r₂, Ec, dotProduct, Matrix.mulVec, Fin.sum_univ_four, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul, Fin.isValue, eulerFluxJacX_apply, eulerFluxJacY_apply, streamtraceForm2_def,
    kineticEnergy_def, Matrix.of_apply]
  norm_num [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val']
  ring

/-- Direct streamtrace compatibility equations (`e_p2`, `e_p3`): any solution `(Wx, Wy)` to the
steady 2D Euler Cauchy problem `K *ᵥ sol = [dW, 0]` along a streamtrace direction `-v dx + u dy = 0`
with `(u, v) ≠ (0, 0)` satisfies both `streamtraceForm1 = 0` and `streamtraceForm2 = 0` (§3.3). -/
theorem streamtraceForms_eq_zero_of_eulerCauchy {γ u v H dx dy : ℝ}
    (hstream : -v * dx + u * dy = 0) (hvel : u ≠ 0 ∨ v ≠ 0)
    (dW : Fin 4 → ℝ) (sol : Fin 4 ⊕ Fin 4 → ℝ)
    (hsol : (cauchyMatrix dx dy (eulerFluxJacX γ u v H) (eulerFluxJacY γ u v H)) *ᵥ sol =
      Sum.elim dW 0) :
    streamtraceForm1 u v H dW = 0 ∧ streamtraceForm2 γ u v H dW = 0 := by
  let Wx : Fin 4 → ℝ := fun i ↦ sol (Sum.inl i)
  let Wy : Fin 4 → ℝ := fun i ↦ sol (Sum.inr i)
  have htop : ∀ i : Fin 4, dx * Wx i + dy * Wy i = dW i := fun i ↦ by
    have h := congrFun hsol (Sum.inl i)
    simpa [cauchyMatrix_def, Matrix.fromBlocks_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      Wx, Wy] using h
  have hpde : eulerFluxJacX γ u v H *ᵥ Wx + eulerFluxJacY γ u v H *ᵥ Wy = 0 := by
    ext i
    have h := congrFun hsol (Sum.inr i)
    simpa [cauchyMatrix_def, Matrix.fromBlocks_mulVec, Function.comp_def, Wx, Wy] using h
  have hs1 : streamtraceForm1 u v H (u • Wx + v • Wy) = 0 := by
    rw [← streamtraceForm1_dot_eulerCauchy γ u v H Wx Wy, hpde, dotProduct_zero]
  have hs2 : streamtraceForm2 γ u v H (u • Wx + v • Wy) = 0 := by
    rw [← streamtraceForm2_dot_eulerCauchy γ u v H Wx Wy, hpde, dotProduct_zero]
  have huv_dy : u * dy = v * dx := by linear_combination hstream
  rcases hvel with hu | hv
  · have hdW : u • dW = dx • (u • Wx + v • Wy) := by
      ext i
      simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, ← htop i]
      linear_combination (Wy i) * huv_dy
    have hlin1 : u * streamtraceForm1 u v H dW =
        dx * streamtraceForm1 u v H (u • Wx + v • Wy) := by
      have hc := congrArg (streamtraceForm1 u v H) hdW
      simp only [streamtraceForm1_def, Pi.smul_apply, smul_eq_mul] at hc ⊢
      linear_combination hc
    have hlin2 : u * streamtraceForm2 γ u v H dW =
        dx * streamtraceForm2 γ u v H (u • Wx + v • Wy) := by
      have hc := congrArg (streamtraceForm2 γ u v H) hdW
      simp only [streamtraceForm2_def, Pi.smul_apply, smul_eq_mul] at hc ⊢
      linear_combination hc
    rw [hs1, mul_zero] at hlin1
    rw [hs2, mul_zero] at hlin2
    exact ⟨(mul_eq_zero.mp hlin1).resolve_left hu, (mul_eq_zero.mp hlin2).resolve_left hu⟩
  · have hdW : v • dW = dy • (u • Wx + v • Wy) := by
      ext i
      simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, ← htop i]
      linear_combination -(Wx i) * huv_dy
    have hlin1 : v * streamtraceForm1 u v H dW =
        dy * streamtraceForm1 u v H (u • Wx + v • Wy) := by
      have hc := congrArg (streamtraceForm1 u v H) hdW
      simp only [streamtraceForm1_def, Pi.smul_apply, smul_eq_mul] at hc ⊢
      linear_combination hc
    have hlin2 : v * streamtraceForm2 γ u v H dW =
        dy * streamtraceForm2 γ u v H (u • Wx + v • Wy) := by
      have hc := congrArg (streamtraceForm2 γ u v H) hdW
      simp only [streamtraceForm2_def, Pi.smul_apply, smul_eq_mul] at hc ⊢
      linear_combination hc
    rw [hs1, mul_zero] at hlin1
    rw [hs2, mul_zero] at hlin2
    exact ⟨(mul_eq_zero.mp hlin1).resolve_left hv, (mul_eq_zero.mp hlin2).resolve_left hv⟩

private lemma adjointStreamtraceForm1_dot_adjointCauchy (γ u v H : ℝ) (ψx ψy : Fin 4 → ℝ) :
    let Ec := kineticEnergy u v
    let w₁ : Fin 4 → ℝ := ![2 * Ec - H, Ec * u, Ec * v, H * Ec]
    w₁ ⬝ᵥ ((-(eulerFluxJacX γ u v H)ᵀ) *ᵥ ψx + (-(eulerFluxJacY γ u v H)ᵀ) *ᵥ ψy) =
      -adjointStreamtraceForm1 u v H (u • ψx + v • ψy) := by
  intro Ec w₁
  simp only [w₁, Ec, dotProduct, Matrix.mulVec, Fin.sum_univ_four, Pi.add_apply, Pi.smul_apply,
    Matrix.neg_apply, Matrix.transpose_apply, smul_eq_mul, Fin.isValue, eulerFluxJacX_apply,
    eulerFluxJacY_apply, adjointStreamtraceForm1_def, kineticEnergy_def, Matrix.of_apply]
  norm_num [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val']
  ring

private lemma adjointStreamtraceForm2_dot_adjointCauchy (γ u v H : ℝ) (ψx ψy : Fin 4 → ℝ) :
    let Ec := kineticEnergy u v
    let w₂ : Fin 4 → ℝ := ![1, u, v, Ec]
    w₂ ⬝ᵥ ((-(eulerFluxJacX γ u v H)ᵀ) *ᵥ ψx + (-(eulerFluxJacY γ u v H)ᵀ) *ᵥ ψy) =
      -adjointStreamtraceForm2 u v (u • ψx + v • ψy) := by
  intro Ec w₂
  simp only [w₂, Ec, dotProduct, Matrix.mulVec, Fin.sum_univ_four, Pi.add_apply, Pi.smul_apply,
    Matrix.neg_apply, Matrix.transpose_apply, smul_eq_mul, Fin.isValue, eulerFluxJacX_apply,
    eulerFluxJacY_apply, adjointStreamtraceForm2_def, kineticEnergy_def, Matrix.of_apply]
  norm_num [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val']
  ring

/-- Adjoint streamtrace compatibility equations (`§2.2`, `§4.3`): any solution `sol` to the adjoint
Cauchy problem `e_cadj` with `(-Aᵀ, -Bᵀ)` along a streamtrace direction `-v dx + u dy = 0` with
`(u, v) ≠ (0, 0)` satisfies both `adjointStreamtraceForm1 = 0` and `adjointStreamtraceForm2 = 0`.
-/
theorem adjointStreamtraceForms_eq_zero_of_adjointCauchy {γ u v H dx dy : ℝ}
    (hstream : -v * dx + u * dy = 0) (hvel : u ≠ 0 ∨ v ≠ 0)
    (dψ : Fin 4 → ℝ) (sol : Fin 4 ⊕ Fin 4 → ℝ)
    (hsol : (cauchyMatrix dx dy (-(eulerFluxJacX γ u v H)ᵀ) (-(eulerFluxJacY γ u v H)ᵀ)) *ᵥ sol =
      Sum.elim dψ 0) :
    adjointStreamtraceForm1 u v H dψ = 0 ∧ adjointStreamtraceForm2 u v dψ = 0 := by
  let ψx : Fin 4 → ℝ := fun i ↦ sol (Sum.inl i)
  let ψy : Fin 4 → ℝ := fun i ↦ sol (Sum.inr i)
  have htop : ∀ i : Fin 4, dx * ψx i + dy * ψy i = dψ i := fun i ↦ by
    have h := congrFun hsol (Sum.inl i)
    simpa [cauchyMatrix_def, Matrix.fromBlocks_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      ψx, ψy] using h
  have hpde : -(eulerFluxJacX γ u v H)ᵀ *ᵥ ψx + -(eulerFluxJacY γ u v H)ᵀ *ᵥ ψy = 0 := by
    ext i
    have h := congrFun hsol (Sum.inr i)
    simpa [cauchyMatrix_def, Matrix.fromBlocks_mulVec, Function.comp_def, ψx, ψy] using h
  have hs1 : adjointStreamtraceForm1 u v H (u • ψx + v • ψy) = 0 := by
    have h := adjointStreamtraceForm1_dot_adjointCauchy γ u v H ψx ψy
    dsimp only at h
    rw [hpde, dotProduct_zero] at h
    linarith
  have hs2 : adjointStreamtraceForm2 u v (u • ψx + v • ψy) = 0 := by
    have h := adjointStreamtraceForm2_dot_adjointCauchy γ u v H ψx ψy
    dsimp only at h
    rw [hpde, dotProduct_zero] at h
    linarith
  have huv_dy : u * dy = v * dx := by linear_combination hstream
  rcases hvel with hu | hv
  · have hdψ : u • dψ = dx • (u • ψx + v • ψy) := by
      ext i
      simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, ← htop i]
      linear_combination (ψy i) * huv_dy
    have hlin1 : u * adjointStreamtraceForm1 u v H dψ =
        dx * adjointStreamtraceForm1 u v H (u • ψx + v • ψy) := by
      have hc := congrArg (adjointStreamtraceForm1 u v H) hdψ
      simp only [adjointStreamtraceForm1_def, Pi.smul_apply, smul_eq_mul] at hc ⊢
      linear_combination hc
    have hlin2 : u * adjointStreamtraceForm2 u v dψ =
        dx * adjointStreamtraceForm2 u v (u • ψx + v • ψy) := by
      have hc := congrArg (adjointStreamtraceForm2 u v) hdψ
      simp only [adjointStreamtraceForm2_def, Pi.smul_apply, smul_eq_mul] at hc ⊢
      linear_combination hc
    rw [hs1, mul_zero] at hlin1
    rw [hs2, mul_zero] at hlin2
    exact ⟨(mul_eq_zero.mp hlin1).resolve_left hu, (mul_eq_zero.mp hlin2).resolve_left hu⟩
  · have hdψ : v • dψ = dy • (u • ψx + v • ψy) := by
      ext i
      simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, ← htop i]
      linear_combination -(ψx i) * huv_dy
    have hlin1 : v * adjointStreamtraceForm1 u v H dψ =
        dy * adjointStreamtraceForm1 u v H (u • ψx + v • ψy) := by
      have hc := congrArg (adjointStreamtraceForm1 u v H) hdψ
      simp only [adjointStreamtraceForm1_def, Pi.smul_apply, smul_eq_mul] at hc ⊢
      linear_combination hc
    have hlin2 : v * adjointStreamtraceForm2 u v dψ =
        dy * adjointStreamtraceForm2 u v (u • ψx + v • ψy) := by
      have hc := congrArg (adjointStreamtraceForm2 u v) hdψ
      simp only [adjointStreamtraceForm2_def, Pi.smul_apply, smul_eq_mul] at hc ⊢
      linear_combination hc
    rw [hs1, mul_zero] at hlin1
    rw [hs2, mul_zero] at hlin2
    exact ⟨(mul_eq_zero.mp hlin1).resolve_left hv, (mul_eq_zero.mp hlin2).resolve_left hv⟩

/-- End-to-end streamtrace conservation theorem (§3.3): along any smooth streamtrace of physical
states with nonzero velocity solving the steady 2D Euler Cauchy system `e_cbase`, `p / ρ^γ`,
specific entropy `S`, and total enthalpy `H` are constant. -/
theorem streamtrace_conservation_laws_of_eulerCauchy {γ cv : ℝ} {I : Set ℝ} (hI : Convex ℝ I)
    {W : ℝ → Fin 4 → ℝ} {dW : ℝ → Fin 4 → ℝ} {dx dy : ℝ → ℝ}
    {sol : ℝ → Fin 4 ⊕ Fin 4 → ℝ}
    (hphys : ∀ s ∈ I, IsPhysicalState2D γ (W s))
    (hvel : ∀ s ∈ I, velocityX (W s) ≠ 0 ∨ velocityY (W s) ≠ 0)
    (hstream : ∀ s ∈ I, -velocityY (W s) * dx s + velocityX (W s) * dy s = 0)
    (hderiv : ∀ s ∈ I, ∀ i : Fin 4, HasDerivAt (fun s' ↦ W s' i) (dW s i) s)
    (hsol : ∀ s ∈ I,
      (cauchyMatrix (dx s) (dy s)
        (eulerFluxJacX γ (velocityX (W s)) (velocityY (W s)) (totalEnthalpy γ (W s)))
        (eulerFluxJacY γ (velocityX (W s)) (velocityY (W s)) (totalEnthalpy γ (W s)))) *ᵥ
        sol s = Sum.elim (dW s) 0) :
    (∀ s₁ ∈ I, ∀ s₂ ∈ I,
      pressure γ (W s₁) / density (W s₁) ^ γ = pressure γ (W s₂) / density (W s₂) ^ γ) ∧
    (∀ s₁ ∈ I, ∀ s₂ ∈ I, entropy γ cv (W s₁) = entropy γ cv (W s₂)) ∧
    (∀ s₁ ∈ I, ∀ s₂ ∈ I, totalEnthalpy γ (W s₁) = totalEnthalpy γ (W s₂)) := by
  have hforms : ∀ s ∈ I,
      streamtraceForm1 (velocityX (W s)) (velocityY (W s)) (totalEnthalpy γ (W s)) (dW s) = 0 ∧
      streamtraceForm2 γ (velocityX (W s)) (velocityY (W s)) (totalEnthalpy γ (W s)) (dW s) = 0 :=
    fun s hs ↦ streamtraceForms_eq_zero_of_eulerCauchy (hstream s hs) (hvel s hs)
      (dW s) (sol s) (hsol s hs)
  exact streamtrace_conservation_laws hI hphys hderiv
    (fun s hs ↦ (hforms s hs).1) (fun s hs ↦ (hforms s hs).2)

end

end Papers.arxiv_2305_03499
