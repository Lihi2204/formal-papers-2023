module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Mirco Ciallella, Stephane Clain, Elena Gaburro, Mario Ricchiuto, "Very high order treatment of
embedded curved boundaries in compressible flows: ADER discontinuous Galerkin with a space-time
Reconstruction for Off-site data", arXiv:2312.07170, https://arxiv.org/abs/2312.07170. Original
paper copyright (c) 2023 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import PaperLib.Analysis.CompressibleEuler.Entropy
public import Papers.arxiv_2312_07170.SlipWallCalculus

import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Analytical Benchmark Solutions, Vortex Erratum Repair, and Normal Shock Interaction

Formalizes Section 6 (`\label{sec:results}`, Numerical experiments) of Ciallella, Clain, Gaburro,
and Ricchiuto (arXiv:2312.07170):

1. **Manufactured solution on a star-shaped curved domain** (`\label{test:manuf}`, Section 6.1):
   smooth steady state $\rho = 1 + \frac{1}{5}\sin(x + y)$, $\mathbf{u} = (1, 1)$,
   $p = 1 + \frac{1}{5}\sin(x + y)$ for air ($\gamma = 7/5$) driven by the exact inhomogeneous
   source $\mathcal{S} = (\frac{2}{5}, \frac{3}{5}, \frac{3}{5}, \frac{9}{5})\cos(x + y)$,
   physical admissibility on all of $\mathbb{R}^2$, exact satisfaction of both steady and unsteady
   2D Euler PDEs, and radial/box bounds for the three-lobed polar boundary curve
   $r(\theta) = r_0 (1 + \frac{1}{10}\sin(\alpha \theta))$ inside $[-3/2, 3/2]^2$.
2. **Isentropic supersonic vortex, erratum disproof, and sharp repair** (`\label{test:vort}`,
   Section 6.2): both the printed density profile `vortexDensityPaper` (with $(\gamma + 1)/2$ in
   `\eqref{eq:vortex2D rho}`) and the repaired isentropic Bernoulli profile `vortexDensity` (with
   $(\gamma - 1)/2$). Symbolic differentiation proves that `vortexDensityPaper` produces a radial
   pressure gradient equal to $(\gamma + 1)/(\gamma - 1) = 6$ times the centrifugal acceleration
   at $\gamma = 7/5$, refuting `SatisfiesSteadyEuler2DAt` at the interior annulus point
   $x_0 = (6/5, 0)$ (`not_satisfiesSteadyEuler2DAt_vortexStatePaper`). Conversely, the repaired
   vortex state `vortexState` is physically admissible, irrotational, homentropic ($S = 1/\gamma$),
   isoenergetic ($H = c_i^2/(\gamma - 1) + (c_i M_i)^2 / 2$), satisfies the exact homogeneous
   steady 2D Euler equations on $r_i \le \|x\|$, and satisfies all four curved slip-wall conditions
   `\eqref{eq:slipeqv}` on every concentric circle $\|x\| = R \ge r_i$ (including $R = 1.384$).
3. **Shock-cylinder interaction** (`\label{test:shkcyl}`, Section 6.3): general supersonic 2D
   Rankine–Hugoniot normal-shock states `normalShockUpstreamState` and `normalShockPostState`
   built from `CompressibleEuler.normalShockDensityRatio` and
   `CompressibleEuler.normalShockPressureRatio`, proving physical admissibility, the exact 4-vector
   2D normal Rankine–Hugoniot jump $\mathcal{F}(U_2)\cdot\mathbf{e}_x -
   \mathcal{F}(U_1)\cdot\mathbf{e}_x = M_s c_1 (U_2 - U_1)$, and strict thermodynamic entropy
   increase $S(U_1) < S(U_2)$, specialized to the $M_s = 1.3$, $\rho_1 = 1.4$, $p_1 = 1$ air shock
   impinging on the circular cylinder $\|x\| = 1/2$ inside $[-2, 6] \times [-3, 3]$.

## Main declarations

* Manufactured solution (Section 6.1): `manufDensity`, `manufPressure`, `manufVelocity`,
  `manufState`, `manufSource`, `manufDensity_mem_Icc`, `isPhysical_manufState`,
  `velocity_manufState`, `pressure_manufState`, `satisfiesSteadyEuler2DAt_manufState`,
  `satisfiesEuler2DAt_manufState`, `starBoundaryRadius`, `starBoundaryPoint`,
  `starBoundaryRadius_mem_Icc`, `norm_starBoundaryPoint`, `starBoundaryPoint_mem_embeddedDomain`.
* Isentropic supersonic vortex & erratum repair (Section 6.2): `vortexDensityPaper`,
  `vortexDensity`, `vortexVelocity`, `vortexStateOfDensity`, `vortexStatePaper`, `vortexState`,
  `vortexErratumPoint`, `vortexErratumPoint_mem_annulus`,
  `hasDerivAt_vortexDensityPaper_pressure_eq`, `not_satisfiesSteadyEuler2DAt_vortexStatePaper`,
  `isPhysical_vortexState`, `velocity_vortexState`, `norm_velocity_vortexState`,
  `norm_velocity_vortexState_r_one`, `pressure_vortexState`, `entropy_vortexState`,
  `totalEnthalpy_vortexState`, `vorticity2D_vortexState`, `satisfiesSteadyEuler2DAt_vortexState`,
  `vortexState_slipWall_on_circle`, `vortexBenchmarkState`, `vortexBenchmarkState_properties`,
  `vortexBenchmarkState_slipWall_outerCircle`.
* Shock-cylinder interaction (Section 6.3): `normalShockUpstreamState`, `normalShockPostState`,
  `isPhysical_normalShockUpstreamState`, `soundSpeed_normalShockUpstreamState`,
  `isPhysical_normalShockPostState`, `normalShock_rankineHugoniot_jump`,
  `entropy_normalShockUpstreamState_lt_postState`, `shockCylinderUpstream`, `shockCylinderPost`,
  `isPhysical_shockCylinderUpstream`, `isPhysical_shockCylinderPost`,
  `soundSpeed_shockCylinderUpstream`, `shockCylinder_rankineHugoniot_jump`,
  `entropy_shockCylinderUpstream_lt_post`, `shockCylinder_levelSetCurvature`,
  `shockCylinder_mem_computationalDomain`.

## Source correspondence

Paper: `ms.tex` (Ciallella–Clain–Gaburro–Ricchiuto, 2023).
* `\label{sec:results}`, `\label{test:manuf}` (lines 1025–1295): Section 1.
* `\label{test:vort}`, `\eqref{eq:vortex2D rho}`, `\eqref{eq:vortex2D u p}` (lines 1300–1426):
  Section 2.
* `\label{test:shkcyl}` (lines 1429–1487): Section 3.

## Formalization Notes

* In Section 6.2 (`\eqref{eq:vortex2D rho}`, line 1306), the isentropic supersonic vortex density
  is printed with prefactor $\frac{\gamma + 1}{2} M_i^2$ instead of the Bernoulli isentropic
  prefactor $\frac{\gamma - 1}{2} M_i^2$. For $\gamma = 7/5$, $\rho_i = 1$, $M_i = 9/4$, $r_i = 1$,
  $c_i = 1$, the printed formula produces a radial pressure derivative equal to
  $\frac{\gamma + 1}{\gamma - 1} = 6$ times the centrifugal force rather than $1$, so it does not
  satisfy the steady 2D Euler equations on the annulus $1 < \|x\| < 1.384$
  (`not_satisfiesSteadyEuler2DAt_vortexStatePaper`); replacing $\gamma + 1$ by $\gamma - 1$
  restores an exact steady homentropic, isoenergetic Euler solution
  (`satisfiesSteadyEuler2DAt_vortexState`).
-/

@[expose] public section
noncomputable section

namespace Papers.arxiv_2312_07170

open Filter
open scoped InnerProductSpace Topology

/-! ### Auxiliary 2D Euclidean coordinate and radial Fréchet-derivative helpers -/

private abbrev coordCLM (i : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
  PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) i

private lemma inner_eq_sum_two (x y : EuclideanSpace ℝ (Fin 2)) :
    ⟪x, y⟫_ℝ = x 0 * y 0 + x 1 * y 1 := by
  simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two, mul_comm]

private lemma norm_sq_eq_sum_two (x : EuclideanSpace ℝ (Fin 2)) :
    ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_eq_sum_two]; ring

private lemma abs_coord_le_norm (x : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    |x i| ≤ ‖x‖ := by
  simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le x i

private lemma single_e0_zero :
    (EuclideanSpace.single 0 (1 : ℝ) : EuclideanSpace ℝ (Fin 2)) 0 = 1 := by simp
private lemma single_e0_one :
    (EuclideanSpace.single 0 (1 : ℝ) : EuclideanSpace ℝ (Fin 2)) 1 = 0 := by simp
private lemma single_e1_zero :
    (EuclideanSpace.single 1 (1 : ℝ) : EuclideanSpace ℝ (Fin 2)) 0 = 0 := by simp
private lemma single_e1_one :
    (EuclideanSpace.single 1 (1 : ℝ) : EuclideanSpace ℝ (Fin 2)) 1 = 1 := by simp

private lemma hasDerivAt_sq_real (r : ℝ) : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * r) r := by
  have h := (hasDerivAt_id r).fun_mul (hasDerivAt_id r)
  rw [show (fun s : ℝ ↦ id s * id s) = fun s ↦ s ^ 2 from funext fun _ ↦ (sq _).symm] at h
  exact h.congr_deriv (by dsimp; ring)

private lemma hasDerivAt_inv_sq {r : ℝ} (hr : r ≠ 0) :
    HasDerivAt (fun s : ℝ ↦ (s ^ 2)⁻¹) (-2 / r ^ 3) r := by
  refine ((hasDerivAt_sq_real r).inv (pow_ne_zero 2 hr)).congr_deriv ?_
  field_simp [hr]

private lemma differentiableAt_sq_real (r : ℝ) : DifferentiableAt ℝ (fun s : ℝ ↦ s ^ 2) r :=
  (hasDerivAt_sq_real r).differentiableAt

private lemma differentiableAt_pow4_real (r : ℝ) : DifferentiableAt ℝ (fun s : ℝ ↦ s ^ 4) r := by
  convert (differentiableAt_sq_real r).fun_mul (differentiableAt_sq_real r) using 1
  ext s; ring

private lemma hasFDerivAt_norm_eucl2 {x : EuclideanSpace ℝ (Fin 2)} (hx : x ≠ 0) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ ‖y‖)
      ((x 0 / ‖x‖) • coordCLM 0 + (x 1 / ‖x‖) • coordCLM 1) x := by
  have hg := (EuclideanGeometry.hasGradientAt_sphereSignedDist 0 hx).hasFDerivAt
  have hfun : EuclideanGeometry.sphereSignedDist (d := 2) 0 = fun y ↦ ‖y‖ := by
    ext y; simp
  rw [hfun] at hg
  refine hg.congr_fderiv ?_
  ext v
  simp only [InnerProductSpace.toDual_apply_apply, real_inner_smul_left, inner_eq_sum_two,
    add_apply, smul_apply, PiLp.proj_apply, smul_eq_mul]
  ring

private lemma hasFDerivAt_radial {G : ℝ → ℝ} {G' : ℝ} {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ≠ 0) (hG : HasDerivAt G G' ‖x‖) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ G ‖y‖)
      ((G' * (x 0 / ‖x‖)) • coordCLM 0 + (G' * (x 1 / ‖x‖)) • coordCLM 1) x := by
  have hc := hG.comp_hasFDerivAt x (hasFDerivAt_norm_eucl2 hx)
  refine hc.congr_fderiv ?_
  ext v
  simp only [smul_apply, add_apply, PiLp.proj_apply, smul_eq_mul]
  ring

private lemma skewRadial_div_zero {G : ℝ → ℝ} {G' : ℝ} {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ≠ 0) (hG : HasDerivAt G G' ‖x‖) :
    DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin 2) ↦ -y 1 * G ‖y‖) x ∧
      DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0 * G ‖y‖) x ∧
      fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 2) ↦ -y 1 * G ‖y‖) x (EuclideanSpace.single 0 1) +
        fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0 * G ‖y‖) x (EuclideanSpace.single 1 1) =
        0 := by
  have h0 := (coordCLM 0).hasFDerivAt (x := x)
  have h1 := (coordCLM 1).hasFDerivAt (x := x)
  have hr := hasFDerivAt_radial hx hG
  have hfx : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ -y 1 * G ‖y‖) _ x :=
    h1.fun_neg.fun_mul hr
  have hfy : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0 * G ‖y‖) _ x :=
    h0.fun_mul hr
  refine ⟨hfx.differentiableAt, hfy.differentiableAt, ?_⟩
  rw [hfx.fderiv, hfy.fderiv]
  simp only [add_apply, smul_apply, neg_apply, PiLp.proj_apply, single_e0_zero, single_e0_one,
    single_e1_zero, single_e1_one, smul_eq_mul]
  ring

private lemma tensorRadial_div_eq {G P : ℝ → ℝ} {G' P' : ℝ} {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ≠ 0) (hG : HasDerivAt G G' ‖x‖) (hP : HasDerivAt P P' ‖x‖) :
    let fx1 := fun y : EuclideanSpace ℝ (Fin 2) ↦ y 1 ^ 2 * G ‖y‖ + P ‖y‖
    let fy1 := fun y : EuclideanSpace ℝ (Fin 2) ↦ -y 0 * y 1 * G ‖y‖
    let fy2 := fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0 ^ 2 * G ‖y‖ + P ‖y‖
    DifferentiableAt ℝ fx1 x ∧ DifferentiableAt ℝ fy1 x ∧ DifferentiableAt ℝ fy2 x ∧
      fderiv ℝ fx1 x (EuclideanSpace.single 0 1) + fderiv ℝ fy1 x (EuclideanSpace.single 1 1) =
        -x 0 * G ‖x‖ + P' * (x 0 / ‖x‖) ∧
      fderiv ℝ fy1 x (EuclideanSpace.single 0 1) + fderiv ℝ fy2 x (EuclideanSpace.single 1 1) =
        -x 1 * G ‖x‖ + P' * (x 1 / ‖x‖) := by
  intro fx1 fy1 fy2
  have h0 := (coordCLM 0).hasFDerivAt (x := x)
  have h1 := (coordCLM 1).hasFDerivAt (x := x)
  have h0_sq : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0 ^ 2)
      ((2 * x 0) • coordCLM 0) x := by
    have h := h0.fun_mul h0
    rw [show (fun y : EuclideanSpace ℝ (Fin 2) ↦ coordCLM 0 y * coordCLM 0 y) = fun y ↦ y 0 ^ 2
      from funext fun _ ↦ (sq _).symm] at h
    exact h.congr_fderiv (by ext v; simp [smul_eq_mul]; ring)
  have h1_sq : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 1 ^ 2)
      ((2 * x 1) • coordCLM 1) x := by
    have h := h1.fun_mul h1
    rw [show (fun y : EuclideanSpace ℝ (Fin 2) ↦ coordCLM 1 y * coordCLM 1 y) = fun y ↦ y 1 ^ 2
      from funext fun _ ↦ (sq _).symm] at h
    exact h.congr_fderiv (by ext v; simp [smul_eq_mul]; ring)
  have hrG := hasFDerivAt_radial hx hG
  have hrP := hasFDerivAt_radial hx hP
  have hfx1 : HasFDerivAt fx1 _ x := (h1_sq.fun_mul hrG).fun_add hrP
  have hfy1 : HasFDerivAt fy1 _ x := (h0.fun_neg.fun_mul h1).fun_mul hrG
  have hfy2 : HasFDerivAt fy2 _ x := (h0_sq.fun_mul hrG).fun_add hrP
  refine ⟨hfx1.differentiableAt, hfy1.differentiableAt, hfy2.differentiableAt, ?_, ?_⟩
  · rw [hfx1.fderiv, hfy1.fderiv]
    simp only [add_apply, smul_apply, neg_apply, PiLp.proj_apply, single_e0_zero, single_e0_one,
      single_e1_zero, single_e1_one, smul_eq_mul]
    ring
  · rw [hfy1.fderiv, hfy2.fderiv]
    simp only [add_apply, smul_apply, neg_apply, PiLp.proj_apply, single_e0_zero, single_e0_one,
      single_e1_zero, single_e1_one, smul_eq_mul]
    ring

/-! ### 1. Section 6.1 — Manufactured solution on a star-shaped curved boundary -/

section ManufacturedSolution

/-- Smooth manufactured mass density $\rho(x) = 1 + \frac{1}{5} \sin(x_0 + x_1)$
(`\label{test:manuf}`, `ms.tex` line 1052). -/
def manufDensity (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  1 + (1 / 5 : ℝ) * Real.sin (x 0 + x 1)

/-- Smooth manufactured pressure $p(x) = 1 + \frac{1}{5} \sin(x_0 + x_1)$ (`\label{test:manuf}`,
`ms.tex` line 1052). -/
def manufPressure (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  1 + (1 / 5 : ℝ) * Real.sin (x 0 + x 1)

/-- Uniform manufactured velocity $\mathbf{u} = (1, 1)$ (`\label{test:manuf}`, `ms.tex` line 1052).
-/
def manufVelocity : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]

/-- Exact conservative manufactured steady state for air ($\gamma = 7/5$) constructed from
$(\rho(x), 1, 1, p(x))$ (`\label{test:manuf}`, `ms.tex` line 1052). -/
def manufState (x : EuclideanSpace ℝ (Fin 2)) : Fin 4 → ℝ :=
  primToCons (7 / 5) ![manufDensity x, 1, 1, manufPressure x]

/-- Inhomogeneous manufactured source vector
$\mathcal{S}(x) = (\frac{2}{5}, \frac{3}{5}, \frac{3}{5}, \frac{9}{5}) \cos(x_0 + x_1)$
(`\label{test:manuf}`, `ms.tex` line 1048). -/
def manufSource (x : EuclideanSpace ℝ (Fin 2)) : Fin 4 → ℝ :=
  ![(2 / 5 : ℝ) * Real.cos (x 0 + x 1), (3 / 5 : ℝ) * Real.cos (x 0 + x 1),
    (3 / 5 : ℝ) * Real.cos (x 0 + x 1), (9 / 5 : ℝ) * Real.cos (x 0 + x 1)]

section
variable (x : EuclideanSpace ℝ (Fin 2))

theorem manufDensity_def : manufDensity x = 1 + (1 / 5 : ℝ) * Real.sin (x 0 + x 1) := rfl
theorem manufPressure_def : manufPressure x = 1 + (1 / 5 : ℝ) * Real.sin (x 0 + x 1) := rfl
/-- Equality between manufactured pressure and density. -/
theorem manufPressure_eq_manufDensity : manufPressure x = manufDensity x := rfl
theorem manufVelocity_def : manufVelocity = WithLp.toLp 2 ![1, 1] := rfl
@[simp, grind =] theorem manufVelocity_zero : manufVelocity 0 = 1 := rfl
@[simp, grind =] theorem manufVelocity_one : manufVelocity 1 = 1 := rfl

theorem manufState_def :
    manufState x = primToCons (7 / 5) ![manufDensity x, 1, 1, manufPressure x] := rfl

@[simp, grind =] theorem manufState_zero : manufState x 0 = manufDensity x := rfl
@[simp, grind =] theorem manufState_one : manufState x 1 = manufDensity x := by
  rw [manufState_def, primToCons_one]; simp
@[simp, grind =] theorem manufState_two : manufState x 2 = manufDensity x := by
  rw [manufState_def, primToCons_two]; simp
@[simp, grind =] theorem manufState_three : manufState x 3 = (7 / 2 : ℝ) * manufDensity x := by
  rw [manufState_def, primToCons_three]
  change manufPressure x / (7 / 5 - 1) + manufDensity x * (1 ^ 2 + 1 ^ 2) / 2 =
    (7 / 2 : ℝ) * manufDensity x
  rw [manufPressure_eq_manufDensity]
  ring

theorem manufSource_def :
    manufSource x =
      ![(2 / 5 : ℝ) * Real.cos (x 0 + x 1), (3 / 5 : ℝ) * Real.cos (x 0 + x 1),
        (3 / 5 : ℝ) * Real.cos (x 0 + x 1), (9 / 5 : ℝ) * Real.cos (x 0 + x 1)] := rfl

@[simp, grind =] theorem manufSource_zero :
    manufSource x 0 = (2 / 5 : ℝ) * Real.cos (x 0 + x 1) := rfl
@[simp, grind =] theorem manufSource_one :
    manufSource x 1 = (3 / 5 : ℝ) * Real.cos (x 0 + x 1) := rfl
@[simp, grind =] theorem manufSource_two :
    manufSource x 2 = (3 / 5 : ℝ) * Real.cos (x 0 + x 1) := rfl
@[simp, grind =] theorem manufSource_three :
    manufSource x 3 = (9 / 5 : ℝ) * Real.cos (x 0 + x 1) := rfl
end

/-- Tight two-sided density bounds $\frac{4}{5} \le \rho(x) \le \frac{6}{5}$ for all
$x \in \mathbb{R}^2$. -/
theorem manufDensity_mem_Icc (x : EuclideanSpace ℝ (Fin 2)) :
    manufDensity x ∈ Set.Icc (4 / 5 : ℝ) (6 / 5) := by
  rw [manufDensity_def, Set.mem_Icc]
  exact ⟨by linarith [Real.neg_one_le_sin (x 0 + x 1)],
    by linarith [Real.sin_le_one (x 0 + x 1)]⟩

/-- The manufactured density is strictly positive everywhere on $\mathbb{R}^2$. -/
theorem manufDensity_pos (x : EuclideanSpace ℝ (Fin 2)) : 0 < manufDensity x :=
  lt_of_lt_of_le (by norm_num) (manufDensity_mem_Icc x).1

/-- The manufactured conservative state `manufState x` is physically admissible everywhere on
$\mathbb{R}^2$ for air ($\gamma = 7/5$). -/
theorem isPhysical_manufState (x : EuclideanSpace ℝ (Fin 2)) :
    IsPhysical (7 / 5) (manufState x) := by
  rw [manufState_def, isPhysical_primToCons_iff]
  exact ⟨by norm_num, manufDensity_pos x, manufPressure_eq_manufDensity x ▸ manufDensity_pos x⟩

/-- Velocity of `manufState x` recovers the uniform vector `(1, 1)` everywhere. -/
@[simp, grind =] theorem velocity_manufState (x : EuclideanSpace ℝ (Fin 2)) :
    velocity (manufState x) = manufVelocity :=
  velocity_primToCons (manufDensity_pos x).ne'

/-- Pressure of `manufState x` recovers `manufPressure x` everywhere. -/
@[simp, grind =] theorem pressure_manufState (x : EuclideanSpace ℝ (Fin 2)) :
    pressure (7 / 5) (manufState x) = manufPressure x :=
  pressure_primToCons (by norm_num) (manufDensity_pos x).ne'

private lemma hasFDerivAt_const_add_mul_sin (a b : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ a + b * Real.sin (y 0 + y 1))
      ((b * Real.cos (x 0 + x 1)) • (coordCLM 0 + coordCLM 1)) x := by
  have hsum : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0 + y 1)
      (coordCLM 0 + coordCLM 1) x := ((coordCLM 0).hasFDerivAt).add ((coordCLM 1).hasFDerivAt)
  have hsin := (Real.hasDerivAt_sin (x 0 + x 1)).comp_hasFDerivAt x hsum
  refine (hsin.const_mul b |>.const_add a).congr_fderiv ?_
  ext v; simp [smul_eq_mul]; ring

/-- `manufState` is an exact classical solution of the steady 2D inhomogeneous Euler equations
$\partial_x \mathcal{F}_x(U) + \partial_y \mathcal{F}_y(U) = \mathcal{S}$ on all of $\mathbb{R}^2$
(`ms.tex` lines 1048–1053). -/
theorem satisfiesSteadyEuler2DAt_manufState (x : EuclideanSpace ℝ (Fin 2)) :
    SatisfiesSteadyEuler2DAt (7 / 5) manufState manufSource x := by
  have hfx_eq : (fun y ↦ eulerFluxX (7 / 5) (manufState y)) = fun y i ↦
      ![1, 2, 1, (9 / 2 : ℝ)] i +
        ![(1 / 5 : ℝ), 2 / 5, 1 / 5, 9 / 10] i * Real.sin (y 0 + y 1) := by
    ext y i
    rw [manufState_def, eulerFluxX_primToCons (by norm_num) (manufDensity_pos y).ne',
      primToCons_three]
    fin_cases i <;> simp [manufDensity_def, manufPressure_def] <;> ring
  have hfy_eq : (fun y ↦ eulerFluxY (7 / 5) (manufState y)) = fun y i ↦
      ![1, 1, 2, (9 / 2 : ℝ)] i +
        ![(1 / 5 : ℝ), 1 / 5, 2 / 5, 9 / 10] i * Real.sin (y 0 + y 1) := by
    ext y i
    rw [manufState_def, eulerFluxY_primToCons (by norm_num) (manufDensity_pos y).ne',
      primToCons_three]
    fin_cases i <;> simp [manufDensity_def, manufPressure_def] <;> ring
  have hfx_fd := hasFDerivAt_pi.mpr fun i : Fin 4 ↦
    hasFDerivAt_const_add_mul_sin (![1, 2, 1, (9 / 2 : ℝ)] i)
      (![(1 / 5 : ℝ), 2 / 5, 1 / 5, 9 / 10] i) x
  have hfy_fd := hasFDerivAt_pi.mpr fun i : Fin 4 ↦
    hasFDerivAt_const_add_mul_sin (![1, 1, 2, (9 / 2 : ℝ)] i)
      (![(1 / 5 : ℝ), 1 / 5, 2 / 5, 9 / 10] i) x
  rw [satisfiesSteadyEuler2DAt_iff, hfx_eq, hfy_eq]
  refine ⟨hfx_fd.differentiableAt, hfy_fd.differentiableAt, ?_⟩
  rw [hfx_fd.fderiv, hfy_fd.fderiv]
  ext i; fin_cases i <;> simp <;> ring

/-- Time-independent extension of `manufState` satisfies the unsteady 2D inhomogeneous Euler PDE
$\partial_t U + \nabla \cdot \mathcal{F}(U) = \mathcal{S}$ (`\eqref{eq:euler1}`) for all
$(t, x) \in \mathbb{R} \times \mathbb{R}^2$. -/
theorem satisfiesEuler2DAt_manufState (t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    SatisfiesEuler2DAt (7 / 5) (fun _ y ↦ manufState y) (fun _ y ↦ manufSource y) t x :=
  satisfiesSteadyEuler2DAt_iff_forall_time.mp (satisfiesSteadyEuler2DAt_manufState x) t

/-- Star-shaped polar boundary radius
$r(r_0, \alpha, \theta) = r_0 (1 + \frac{1}{10}\sin(\alpha\theta))$ (`ms.tex` line 1061). -/
def starBoundaryRadius (r₀ α θ : ℝ) : ℝ :=
  r₀ * (1 + (1 / 10 : ℝ) * Real.sin (α * θ))

/-- Star-shaped polar boundary curve point
$(r(r_0, \alpha, \theta) \cos\theta,\, r(r_0, \alpha, \theta) \sin\theta) \in \mathbb{R}^2$
(`ms.tex` line 1061). -/
def starBoundaryPoint (r₀ α θ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![starBoundaryRadius r₀ α θ * Real.cos θ, starBoundaryRadius r₀ α θ * Real.sin θ]

section
variable (r₀ α θ : ℝ)

theorem starBoundaryRadius_def :
    starBoundaryRadius r₀ α θ = r₀ * (1 + (1 / 10 : ℝ) * Real.sin (α * θ)) := rfl

theorem starBoundaryPoint_def :
    starBoundaryPoint r₀ α θ =
      WithLp.toLp 2
        ![starBoundaryRadius r₀ α θ * Real.cos θ, starBoundaryRadius r₀ α θ * Real.sin θ] := rfl

@[simp, grind =] theorem starBoundaryPoint_zero :
    starBoundaryPoint r₀ α θ 0 = starBoundaryRadius r₀ α θ * Real.cos θ := rfl

@[simp, grind =] theorem starBoundaryPoint_one :
    starBoundaryPoint r₀ α θ 1 = starBoundaryRadius r₀ α θ * Real.sin θ := rfl
end

/-- For the Section 6.1 geometry parameters $r_0 = 1$, $\alpha = 3$, the polar radius satisfies the
tight bounds $\frac{9}{10} \le r(1, 3, \theta) \le \frac{11}{10}$ for all $\theta \in \mathbb{R}$.
-/
theorem starBoundaryRadius_mem_Icc (θ : ℝ) :
    starBoundaryRadius 1 3 θ ∈ Set.Icc (9 / 10 : ℝ) (11 / 10) := by
  rw [starBoundaryRadius_def, Set.mem_Icc]
  exact ⟨by linarith [Real.neg_one_le_sin (3 * θ)], by linarith [Real.sin_le_one (3 * θ)]⟩

/-- Exact Euclidean norm identity $\| \mathrm{starBoundaryPoint}(1, 3, \theta) \| =
\mathrm{starBoundaryRadius}(1, 3, \theta)$. -/
@[simp, grind =] theorem norm_starBoundaryPoint (θ : ℝ) :
    ‖starBoundaryPoint 1 3 θ‖ = starBoundaryRadius 1 3 θ := by
  have hr : 0 ≤ starBoundaryRadius 1 3 θ := le_trans (by norm_num) (starBoundaryRadius_mem_Icc θ).1
  apply (sq_eq_sq₀ (norm_nonneg _) hr).mp
  rw [norm_sq_eq_sum_two, starBoundaryPoint_zero, starBoundaryPoint_one]
  linear_combination (starBoundaryRadius 1 3 θ) ^ 2 * Real.cos_sq_add_sin_sq θ

/-- Every point of the Section 6.1 star-shaped boundary ($r_0 = 1$, $\alpha = 3$) lies strictly
inside the background embedded-mesh square $[-3/2, 3/2]^2$ (`ms.tex` line 1136). -/
theorem starBoundaryPoint_mem_embeddedDomain (θ : ℝ) :
    starBoundaryPoint 1 3 θ 0 ∈ Set.Ioo (-3 / 2 : ℝ) (3 / 2) ∧
      starBoundaryPoint 1 3 θ 1 ∈ Set.Ioo (-3 / 2 : ℝ) (3 / 2) := by
  have hnorm : ‖starBoundaryPoint 1 3 θ‖ ≤ 11 / 10 := by
    rw [norm_starBoundaryPoint]; exact (starBoundaryRadius_mem_Icc θ).2
  have hlt : ‖starBoundaryPoint 1 3 θ‖ < 3 / 2 := lt_of_le_of_lt hnorm (by norm_num)
  have h0 := abs_lt.mp (lt_of_le_of_lt (abs_coord_le_norm _ 0) hlt)
  have h1 := abs_lt.mp (lt_of_le_of_lt (abs_coord_le_norm _ 1) hlt)
  exact ⟨⟨by linarith [h0.1], h0.2⟩, ⟨by linarith [h1.1], h1.2⟩⟩

end ManufacturedSolution

/-! ### 2. Section 6.2 — Isentropic supersonic vortex, erratum disproof, and sharp repair -/

section SupersonicVortex

/-- Verbatim vortex density formula as printed in `\eqref{eq:vortex2D rho}` (`ms.tex` line 1306),
with prefactor $\frac{\gamma + 1}{2} M_i^2$. -/
def vortexDensityPaper (γ ρ_i M_i r_i r : ℝ) : ℝ :=
  ρ_i * (1 + (γ + 1) / 2 * M_i ^ 2 * (1 - (r_i / r) ^ 2)) ^ (1 / (γ - 1))

/-- Repaired exact isentropic vortex density profile derived from homentropic Bernoulli balance,
with prefactor $\frac{\gamma - 1}{2} M_i^2$. -/
def vortexDensity (γ ρ_i M_i r_i r : ℝ) : ℝ :=
  ρ_i * (1 + (γ - 1) / 2 * M_i ^ 2 * (1 - (r_i / r) ^ 2)) ^ (1 / (γ - 1))

/-- Purely azimuthal 2D free-vortex velocity field
$\mathbf{u}(x) = \frac{c_i M_i}{\|x\|^2} (-x_1, x_0)$ (`\eqref{eq:vortex2D u p}`, `ms.tex`
line 1312). -/
def vortexVelocity (c_i M_i : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  (c_i * M_i / ‖x‖ ^ 2) • rot90CCW x

/-- Conservative 2D Euler state associated to an arbitrary radial density profile `ρFun`, azimuthal
velocity `vortexVelocity c_i M_i x`, and homentropic pressure $p = \rho^\gamma / \gamma$
(`\eqref{eq:vortex2D u p}`). -/
def vortexStateOfDensity (γ : ℝ) (ρFun : ℝ → ℝ) (c_i M_i : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) : Fin 4 → ℝ :=
  let ρ := ρFun ‖x‖
  let u := vortexVelocity c_i M_i x
  primToCons γ ![ρ, u 0, u 1, ρ ^ γ / γ]

/-- Conservative 2D state built verbatim from `\eqref{eq:vortex2D rho}` and
`\eqref{eq:vortex2D u p}`. -/
def vortexStatePaper (γ ρ_i M_i r_i c_i : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : Fin 4 → ℝ :=
  vortexStateOfDensity γ (vortexDensityPaper γ ρ_i M_i r_i) c_i M_i x

/-- Repaired exact conservative 2D isentropic vortex state for general inner radius $r_i > 0$,
scaling circulation by $c_i r_i M_i$ so that $\|u\| = |c_i M_i| r_i / \|x\|$ matches inner Mach
number $M_i$ at $\|x\| = r_i$ (and reduces literally to `c_i` at the benchmark value $r_i = 1$). -/
def vortexState (γ ρ_i M_i r_i c_i : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : Fin 4 → ℝ :=
  vortexStateOfDensity γ (vortexDensity γ ρ_i M_i r_i) (c_i * r_i) M_i x

section
variable (γ ρ_i M_i r_i c_i r : ℝ) (ρFun : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin 2))

theorem vortexDensityPaper_def :
    vortexDensityPaper γ ρ_i M_i r_i r =
      ρ_i * (1 + (γ + 1) / 2 * M_i ^ 2 * (1 - (r_i / r) ^ 2)) ^ (1 / (γ - 1)) := rfl

theorem vortexDensity_def :
    vortexDensity γ ρ_i M_i r_i r =
      ρ_i * (1 + (γ - 1) / 2 * M_i ^ 2 * (1 - (r_i / r) ^ 2)) ^ (1 / (γ - 1)) := rfl

theorem vortexVelocity_def :
    vortexVelocity c_i M_i x = (c_i * M_i / ‖x‖ ^ 2) • rot90CCW x := rfl

@[simp, grind =] theorem vortexVelocity_zero :
    vortexVelocity c_i M_i x 0 = -(c_i * M_i / ‖x‖ ^ 2) * x 1 := by
  simp [vortexVelocity_def]

@[simp, grind =] theorem vortexVelocity_one :
    vortexVelocity c_i M_i x 1 = (c_i * M_i / ‖x‖ ^ 2) * x 0 := by
  simp [vortexVelocity_def]

theorem vortexStateOfDensity_def :
    vortexStateOfDensity γ ρFun c_i M_i x =
      primToCons γ ![ρFun ‖x‖, vortexVelocity c_i M_i x 0, vortexVelocity c_i M_i x 1,
        (ρFun ‖x‖) ^ γ / γ] := rfl

@[simp, grind =] theorem vortexStateOfDensity_zero :
    vortexStateOfDensity γ ρFun c_i M_i x 0 = ρFun ‖x‖ := rfl

theorem vortexStatePaper_def :
    vortexStatePaper γ ρ_i M_i r_i c_i x =
      vortexStateOfDensity γ (vortexDensityPaper γ ρ_i M_i r_i) c_i M_i x := rfl

theorem vortexState_def :
    vortexState γ ρ_i M_i r_i c_i x =
      vortexStateOfDensity γ (vortexDensity γ ρ_i M_i r_i) (c_i * r_i) M_i x := rfl

@[simp, grind =] theorem vortexState_r_one :
    vortexState γ ρ_i M_i 1 c_i x =
      vortexStateOfDensity γ (vortexDensity γ ρ_i M_i 1) c_i M_i x := by
  rw [vortexState_def, mul_one]
end

/-- Euclidean speed of `vortexVelocity c_i M_i x` equals $|c_i M_i| / \|x\|$ for $x \ne 0$. -/
theorem norm_vortexVelocity {c_i M_i : ℝ} {x : EuclideanSpace ℝ (Fin 2)} (hx : x ≠ 0) :
    ‖vortexVelocity c_i M_i x‖ = |c_i * M_i| / ‖x‖ := by
  have hpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  rw [vortexVelocity_def, norm_smul, norm_rot90CCW, Real.norm_eq_abs, abs_div,
    abs_of_pos (sq_pos_of_pos hpos), sq, div_mul_eq_mul_div, mul_div_mul_right _ _ hpos.ne']

/-! #### Symbolic radial-vortex Euler divergence and generalized Bernoulli density calculus -/

private lemma eulerFlux_vortexStateOfDensity_eq {γ c_i M_i : ℝ} {ρFun : ℝ → ℝ}
    {y : EuclideanSpace ℝ (Fin 2)} (hγ : 1 < γ) (hy0 : y ≠ 0) (hyρ : 0 < ρFun ‖y‖) :
    let K := c_i * M_i
    let gMass := K * ρFun ‖y‖ / ‖y‖ ^ 2
    let gMom := K ^ 2 * ρFun ‖y‖ / ‖y‖ ^ 4
    let gPress := (ρFun ‖y‖) ^ γ / γ
    let gEn := (K / ‖y‖ ^ 2) * (γ / (γ - 1) * gPress + ρFun ‖y‖ * K ^ 2 / (2 * ‖y‖ ^ 2))
    eulerFluxX γ (vortexStateOfDensity γ ρFun c_i M_i y) =
        ![-y 1 * gMass, y 1 ^ 2 * gMom + gPress, -y 0 * y 1 * gMom, -y 1 * gEn] ∧
      eulerFluxY γ (vortexStateOfDensity γ ρFun c_i M_i y) =
        ![y 0 * gMass, -y 0 * y 1 * gMom, y 0 ^ 2 * gMom + gPress, y 0 * gEn] := by
  intro K gMass gMom gPress gEn
  have hy_r : ‖y‖ ≠ 0 := norm_ne_zero_iff.mpr hy0
  have hy_sq : y 0 ^ 2 + y 1 ^ 2 = ‖y‖ ^ 2 := (norm_sq_eq_sum_two y).symm
  have hγ1 : γ - 1 ≠ 0 := (sub_pos.mpr hγ).ne'
  have hke : (vortexVelocity c_i M_i y 0) ^ 2 + (vortexVelocity c_i M_i y 1) ^ 2 =
      K ^ 2 / ‖y‖ ^ 2 := by
    rw [vortexVelocity_zero, vortexVelocity_one]
    calc (-(c_i * M_i / ‖y‖ ^ 2) * y 1) ^ 2 + (c_i * M_i / ‖y‖ ^ 2 * y 0) ^ 2
        = K ^ 2 * (y 0 ^ 2 + y 1 ^ 2) / ‖y‖ ^ 4 := by dsimp only [K]; ring
      _ = K ^ 2 * ‖y‖ ^ 2 / ‖y‖ ^ 4 := by rw [hy_sq]
      _ = K ^ 2 / ‖y‖ ^ 2 := by field_simp [hy_r]
  rw [vortexStateOfDensity_def, eulerFluxX_primToCons hγ.ne' hyρ.ne',
    eulerFluxY_primToCons hγ.ne' hyρ.ne', primToCons_three]
  constructor
  · ext i; match i with
    | 0 =>
      change ρFun ‖y‖ * vortexVelocity c_i M_i y 0 = -y 1 * gMass
      rw [vortexVelocity_zero]; dsimp only [gMass, K]; field_simp [hy_r]
    | 1 =>
      change ρFun ‖y‖ * (vortexVelocity c_i M_i y 0) ^ 2 + gPress = y 1 ^ 2 * gMom + gPress
      rw [vortexVelocity_zero]; dsimp only [gMom, K]; field_simp [hy_r]
    | 2 =>
      change ρFun ‖y‖ * vortexVelocity c_i M_i y 0 * vortexVelocity c_i M_i y 1 =
        -y 0 * y 1 * gMom
      rw [vortexVelocity_zero, vortexVelocity_one]; dsimp only [gMom, K]; field_simp [hy_r]
    | 3 =>
      change vortexVelocity c_i M_i y 0 *
          ((gPress / (γ - 1) + ρFun ‖y‖ * ((vortexVelocity c_i M_i y 0) ^ 2 +
            (vortexVelocity c_i M_i y 1) ^ 2) / 2) + gPress) = -y 1 * gEn
      rw [hke, vortexVelocity_zero]; dsimp only [gEn, K]; field_simp [hy_r, hγ1]; ring
  · ext i; match i with
    | 0 =>
      change ρFun ‖y‖ * vortexVelocity c_i M_i y 1 = y 0 * gMass
      rw [vortexVelocity_one]; dsimp only [gMass, K]; field_simp [hy_r]
    | 1 =>
      change ρFun ‖y‖ * vortexVelocity c_i M_i y 1 * vortexVelocity c_i M_i y 0 =
        -y 0 * y 1 * gMom
      rw [vortexVelocity_zero, vortexVelocity_one]; dsimp only [gMom, K]; field_simp [hy_r]
    | 2 =>
      change ρFun ‖y‖ * (vortexVelocity c_i M_i y 1) ^ 2 + gPress = y 0 ^ 2 * gMom + gPress
      rw [vortexVelocity_one]; dsimp only [gMom, K]; field_simp [hy_r]
    | 3 =>
      change vortexVelocity c_i M_i y 1 *
          ((gPress / (γ - 1) + ρFun ‖y‖ * ((vortexVelocity c_i M_i y 0) ^ 2 +
            (vortexVelocity c_i M_i y 1) ^ 2) / 2) + gPress) = y 0 * gEn
      rw [hke, vortexVelocity_one]; dsimp only [gEn, K]; field_simp [hy_r, hγ1]; ring

private lemma steadyEulerResidual_vortexStateOfDensity {γ c_i M_i ρ' : ℝ} {ρFun : ℝ → ℝ}
    {x : EuclideanSpace ℝ (Fin 2)} (hγ : 1 < γ) (hx : x ≠ 0) (hρ : 0 < ρFun ‖x‖)
    (hdρ : HasDerivAt ρFun ρ' ‖x‖) :
    let U := vortexStateOfDensity γ ρFun c_i M_i
    let res := (ρFun ‖x‖) ^ (γ - 1) * ρ' - (c_i * M_i) ^ 2 * ρFun ‖x‖ / ‖x‖ ^ 3
    DifferentiableAt ℝ (fun y ↦ eulerFluxX γ (U y)) x ∧
      DifferentiableAt ℝ (fun y ↦ eulerFluxY γ (U y)) x ∧
      fderiv ℝ (fun y ↦ eulerFluxX γ (U y)) x (EuclideanSpace.single 0 1) +
        fderiv ℝ (fun y ↦ eulerFluxY γ (U y)) x (EuclideanSpace.single 1 1) =
        ![0, res * (x 0 / ‖x‖), res * (x 1 / ‖x‖), 0] := by
  intro U res
  set K := c_i * M_i
  have hγ0 : γ ≠ 0 := (lt_trans zero_lt_one hγ).ne'
  have hr_ne : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  have hnhds : ∀ᶠ y : EuclideanSpace ℝ (Fin 2) in 𝓝 x, y ≠ 0 ∧ 0 < ρFun ‖y‖ :=
    (eventually_ne_nhds hx).and
      ((hdρ.continuousAt.comp continuous_norm.continuousAt).eventually (lt_mem_nhds hρ))
  let gMass : ℝ → ℝ := fun r ↦ K * ρFun r / r ^ 2
  let gMom : ℝ → ℝ := fun r ↦ K ^ 2 * ρFun r / r ^ 4
  let gPress : ℝ → ℝ := fun r ↦ (ρFun r) ^ γ / γ
  let gEn : ℝ → ℝ := fun r ↦
    (K / r ^ 2) * (γ / (γ - 1) * ((ρFun r) ^ γ / γ) + ρFun r * K ^ 2 / (2 * r ^ 2))
  have hr2 := differentiableAt_sq_real ‖x‖
  have hr4 := differentiableAt_pow4_real ‖x‖
  have hdMass : DifferentiableAt ℝ gMass ‖x‖ :=
    (hdρ.differentiableAt.const_mul K).div hr2 (pow_ne_zero 2 hr_ne)
  have hdMom : DifferentiableAt ℝ gMom ‖x‖ :=
    (hdρ.differentiableAt.const_mul (K ^ 2)).div hr4 (pow_ne_zero 4 hr_ne)
  have hdPress : HasDerivAt gPress ((ρFun ‖x‖) ^ (γ - 1) * ρ') ‖x‖ := by
    refine ((hdρ.rpow_const (Or.inl hρ.ne')).div_const γ).congr_deriv ?_
    field_simp [hγ0]
  have hdEn : DifferentiableAt ℝ gEn ‖x‖ :=
    ((differentiableAt_const K).div hr2 (pow_ne_zero 2 hr_ne)).mul
      ((hdPress.differentiableAt.const_mul (γ / (γ - 1))).add
        ((hdρ.differentiableAt.mul_const (K ^ 2)).div
          (hr2.const_mul 2) (mul_ne_zero two_ne_zero (pow_ne_zero 2 hr_ne))))
  let fxModel : EuclideanSpace ℝ (Fin 2) → Fin 4 → ℝ := fun y ↦
    ![-y 1 * gMass ‖y‖, y 1 ^ 2 * gMom ‖y‖ + gPress ‖y‖, -y 0 * y 1 * gMom ‖y‖, -y 1 * gEn ‖y‖]
  let fyModel : EuclideanSpace ℝ (Fin 2) → Fin 4 → ℝ := fun y ↦
    ![y 0 * gMass ‖y‖, -y 0 * y 1 * gMom ‖y‖, y 0 ^ 2 * gMom ‖y‖ + gPress ‖y‖, y 0 * gEn ‖y‖]
  have hfx_ev : (fun y ↦ eulerFluxX γ (U y)) =ᶠ[𝓝 x] fxModel :=
    hnhds.mono fun _ ⟨hy0, hyρ⟩ ↦ (eulerFlux_vortexStateOfDensity_eq hγ hy0 hyρ).1
  have hfy_ev : (fun y ↦ eulerFluxY γ (U y)) =ᶠ[𝓝 x] fyModel :=
    hnhds.mono fun _ ⟨hy0, hyρ⟩ ↦ (eulerFlux_vortexStateOfDensity_eq hγ hy0 hyρ).2
  rcases skewRadial_div_zero hx hdMass.hasDerivAt with ⟨hm0x, hm0y, hm0_eq⟩
  rcases skewRadial_div_zero hx hdEn.hasDerivAt with ⟨he3x, he3y, he3_eq⟩
  rcases tensorRadial_div_eq hx hdMom.hasDerivAt hdPress with ⟨ht1x, ht12, ht2y, ht1_eq, ht2_eq⟩
  have hfx_diff : DifferentiableAt ℝ fxModel x := differentiableAt_pi.mpr fun i ↦ by
    fin_cases i
    · exact hm0x
    · exact ht1x
    · exact ht12
    · exact he3x
  have hfy_diff : DifferentiableAt ℝ fyModel x := differentiableAt_pi.mpr fun i ↦ by
    fin_cases i
    · exact hm0y
    · exact ht12
    · exact ht2y
    · exact he3y
  refine ⟨hfx_diff.congr_of_eventuallyEq hfx_ev, hfy_diff.congr_of_eventuallyEq hfy_ev, ?_⟩
  rw [hfx_ev.fderiv_eq, hfy_ev.fderiv_eq]
  have hproj : ∀ (g : EuclideanSpace ℝ (Fin 2) → Fin 4 → ℝ)
      (hg : DifferentiableAt ℝ g x) (v : EuclideanSpace ℝ (Fin 2)) (i : Fin 4),
      fderiv ℝ g x v i = fderiv ℝ (fun y ↦ g y i) x v := fun g hg v i ↦ by
    let p : (Fin 4 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) i
    have hp : HasFDerivAt (fun y ↦ g y i) (p.comp (fderiv ℝ g x)) x :=
      p.hasFDerivAt.comp x hg.hasFDerivAt
    rw [hp.fderiv]; rfl
  ext i
  rw [Pi.add_apply, hproj fxModel hfx_diff _ i, hproj fyModel hfy_diff _ i]
  match i with
  | 0 => exact hm0_eq
  | 1 =>
    change fderiv ℝ (fun y ↦ y 1 ^ 2 * gMom ‖y‖ + gPress ‖y‖) x (EuclideanSpace.single 0 1) +
        fderiv ℝ (fun y ↦ -y 0 * y 1 * gMom ‖y‖) x (EuclideanSpace.single 1 1) =
      res * (x 0 / ‖x‖)
    rw [ht1_eq]
    dsimp only [gMom, res, K]; field_simp [hr_ne]; ring
  | 2 =>
    change fderiv ℝ (fun y ↦ -y 0 * y 1 * gMom ‖y‖) x (EuclideanSpace.single 0 1) +
        fderiv ℝ (fun y ↦ y 0 ^ 2 * gMom ‖y‖ + gPress ‖y‖) x (EuclideanSpace.single 1 1) =
      res * (x 1 / ‖x‖)
    rw [ht2_eq]
    dsimp only [gMom, res, K]; field_simp [hr_ne]; ring
  | 3 => exact he3_eq

private lemma vortexBase_ge_one {κ M_i r_i r : ℝ} (hκ : 0 ≤ κ) (hr_i : 0 < r_i) (hr : r_i ≤ r) :
    1 ≤ 1 + κ * M_i ^ 2 * (1 - (r_i / r) ^ 2) := by
  have hr_pos : 0 < r := lt_of_lt_of_le hr_i hr
  have hdiv_le : r_i / r ≤ 1 := (div_le_one hr_pos).mpr hr
  have hdiv_nn : 0 ≤ r_i / r := div_nonneg hr_i.le hr_pos.le
  have hsq_le : (r_i / r) ^ 2 ≤ 1 := by nlinarith
  have h1 : 0 ≤ 1 - (r_i / r) ^ 2 := sub_nonneg.mpr hsq_le
  have hprod : 0 ≤ κ * M_i ^ 2 * (1 - (r_i / r) ^ 2) := by positivity
  linarith

private lemma vortexProfile_deriv_and_pressure {γ κ ρ_i M_i r_i r : ℝ}
    (hγ : 1 < γ) (hκ : 0 ≤ κ) (hρ_i : 0 < ρ_i) (hr_i : 0 < r_i) (hr : r_i ≤ r) :
    let B : ℝ → ℝ := fun s ↦ 1 + κ * M_i ^ 2 * (1 - (r_i / s) ^ 2)
    let ρF : ℝ → ℝ := fun s ↦ ρ_i * (B s) ^ (1 / (γ - 1))
    let ρ' := (2 * κ / (γ - 1)) * (M_i ^ 2 * r_i ^ 2 / (B r * r ^ 3)) * ρF r
    0 < ρF r ∧
      (ρF r) ^ (γ - 1) = ρ_i ^ (γ - 1) * B r ∧
      HasDerivAt ρF ρ' r ∧
      (ρF r) ^ (γ - 1) * ρ' =
        (2 * κ / (γ - 1)) * (ρ_i ^ (γ - 1) * M_i ^ 2 * r_i ^ 2 * ρF r / r ^ 3) := by
  intro B ρF ρ'
  have hγ1_pos : 0 < γ - 1 := sub_pos.mpr hγ
  have hγ1_ne : γ - 1 ≠ 0 := hγ1_pos.ne'
  have hr_pos : 0 < r := lt_of_lt_of_le hr_i hr
  have hr_ne : r ≠ 0 := hr_pos.ne'
  have hBr_ge : 1 ≤ B r := vortexBase_ge_one hκ hr_i hr
  have hBr_pos : 0 < B r := lt_of_lt_of_le zero_lt_one hBr_ge
  have hBr_ne : B r ≠ 0 := hBr_pos.ne'
  have hρ_pos : 0 < ρF r := mul_pos hρ_i (Real.rpow_pos_of_pos hBr_pos _)
  have hpow : (ρF r) ^ (γ - 1) = ρ_i ^ (γ - 1) * B r := by
    dsimp only [ρF]
    rw [Real.mul_rpow hρ_i.le (Real.rpow_nonneg hBr_pos.le _),
      ← Real.rpow_mul hBr_pos.le, one_div_mul_cancel hγ1_ne, Real.rpow_one]
  have hdB : HasDerivAt B (2 * κ * M_i ^ 2 * r_i ^ 2 / r ^ 3) r := by
    have hd_inv := hasDerivAt_inv_sq hr_ne
    have hB_eq : B = fun s ↦ 1 + κ * M_i ^ 2 * (1 - r_i ^ 2 * (s ^ 2)⁻¹) := by
      ext s; dsimp only [B]; rw [div_pow, div_eq_mul_inv]
    rw [hB_eq]
    refine ((((hd_inv.const_mul (r_i ^ 2)).const_sub 1).const_mul
      (κ * M_i ^ 2)).const_add 1).congr_deriv ?_
    field_simp [hr_ne]
  have hdρ : HasDerivAt ρF ρ' r := by
    refine ((hdB.rpow_const (Or.inl hBr_ne)).const_mul ρ_i).congr_deriv ?_
    have hrpow_sub : (B r) ^ (1 / (γ - 1) - 1) = (B r) ^ (1 / (γ - 1)) * (B r)⁻¹ := by
      rw [sub_eq_add_neg, Real.rpow_add hBr_pos, Real.rpow_neg_one]
    rw [hrpow_sub]
    dsimp only [ρ', ρF]
    field_simp [hγ1_ne, hBr_ne, hr_ne]
  refine ⟨hρ_pos, hpow, hdρ, ?_⟩
  rw [hpow]
  dsimp only [ρ']
  field_simp [hγ1_ne, hBr_ne, hr_ne]

/-! #### Erratum disproof for `\eqref{eq:vortex2D rho}` -/

/-- Interior annulus test point $x_0 = (6/5, 0) \in \mathbb{R}^2$ used to witness the radial
momentum residual of `\eqref{eq:vortex2D rho}`. -/
def vortexErratumPoint : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![6 / 5, 0]

theorem vortexErratumPoint_def : vortexErratumPoint = WithLp.toLp 2 ![6 / 5, 0] := rfl

/-- Exact Euclidean norm $\|x_0\| = 6/5$. -/
@[simp, grind =] theorem norm_vortexErratumPoint : ‖vortexErratumPoint‖ = 6 / 5 := by
  apply (sq_eq_sq₀ (norm_nonneg _) (by norm_num)).mp
  rw [norm_sq_eq_sum_two, vortexErratumPoint_def]; norm_num

/-- The point $x_0 = (6/5, 0)$ lies strictly inside the Section 6.2 benchmark annulus
$1 < \|x_0\| < 1.384$ (`ms.tex` lines 1302–1303). -/
theorem vortexErratumPoint_mem_annulus :
    1 < ‖vortexErratumPoint‖ ∧ ‖vortexErratumPoint‖ < 1384 / 1000 := by
  rw [norm_vortexErratumPoint]; constructor <;> norm_num

/-- Symbolic radial-pressure-derivative identity for the printed formula `vortexDensityPaper`:
for $1 < \gamma$, $0 < \rho_i$, $0 < r_i \le r$, and $c_i^2 = \rho_i^{\gamma - 1}$, the radial
pressure derivative $\frac{d}{dr}(\rho^\gamma / \gamma) = \rho^{\gamma - 1} \rho'(r)$ equals
$\frac{\gamma + 1}{\gamma - 1}$ times the centrifugal term $\frac{(c_i r_i M_i)^2 \rho(r)}{r^3}$
(so for air $\gamma = 7/5$ it is $6$ times the centrifugal force instead of $1$). -/
theorem hasDerivAt_vortexDensityPaper_pressure_eq {γ ρ_i M_i r_i c_i r : ℝ}
    (hγ : 1 < γ) (hρ_i : 0 < ρ_i) (hr_i : 0 < r_i) (hc_i : c_i ^ 2 = ρ_i ^ (γ - 1))
    (hr : r_i ≤ r) :
    HasDerivAt (fun s ↦ (vortexDensityPaper γ ρ_i M_i r_i s) ^ γ / γ)
      (((γ + 1) / (γ - 1)) * ((c_i * r_i * M_i) ^ 2 *
        vortexDensityPaper γ ρ_i M_i r_i r / r ^ 3)) r := by
  have hγ0 : γ ≠ 0 := (lt_trans zero_lt_one hγ).ne'
  have hκ : 0 ≤ (γ + 1) / 2 := by linarith
  rcases vortexProfile_deriv_and_pressure (M_i := M_i) hγ hκ hρ_i hr_i hr with
    ⟨hρ_pos, _, hdρ, hpress⟩
  have hfun : vortexDensityPaper γ ρ_i M_i r_i =
      fun s ↦ ρ_i * (1 + (γ + 1) / 2 * M_i ^ 2 * (1 - (r_i / s) ^ 2)) ^ (1 / (γ - 1)) :=
    funext fun _ ↦ vortexDensityPaper_def _ _ _ _ _
  rw [hfun]
  refine ((hdρ.rpow_const (Or.inl hρ_pos.ne')).div_const γ).congr_deriv ?_
  have hmul_comm : ∀ a b : ℝ, a * γ * b / γ = b * a := fun a b ↦ by field_simp [hγ0]
  rw [hmul_comm]
  dsimp only
  rw [hpress, ← hc_i]; ring

/-- **Erratum disproof for `\eqref{eq:vortex2D rho}`**: under the exact Section 6.2 benchmark
parameters ($\gamma = 7/5$, $\rho_i = 1$, $M_i = 9/4$, $r_i = 1$, $c_i = 1$), the printed state
`vortexStatePaper` does NOT satisfy the homogeneous steady 2D Euler equations at the interior
annulus point $x_0 = (6/5, 0)$ ($1 < \|x_0\| < 1.384$). -/
theorem not_satisfiesSteadyEuler2DAt_vortexStatePaper :
    ¬ SatisfiesSteadyEuler2DAt (7 / 5) (vortexStatePaper (7 / 5) 1 (9 / 4) 1 1)
        (fun _ ↦ 0) vortexErratumPoint := by
  intro hsat
  have hx0_ne : vortexErratumPoint ≠ 0 := by
    rw [← norm_pos_iff, norm_vortexErratumPoint]; norm_num
  have hr_ge : (1 : ℝ) ≤ ‖vortexErratumPoint‖ := by rw [norm_vortexErratumPoint]; norm_num
  rcases vortexProfile_deriv_and_pressure (γ := 7 / 5) (κ := (7 / 5 + 1) / 2)
    (ρ_i := 1) (M_i := 9 / 4) (r_i := 1) (by norm_num) (by norm_num) one_pos one_pos hr_ge with
    ⟨hρ_pos, _, hdρ, hpress⟩
  have hfun : vortexDensityPaper (7 / 5) 1 (9 / 4) 1 = fun s ↦
      (1 : ℝ) * (1 + (7 / 5 + 1) / 2 * (9 / 4 : ℝ) ^ 2 * (1 - (1 / s) ^ 2)) ^
        (1 / (7 / 5 - 1 : ℝ)) :=
    funext fun _ ↦ vortexDensityPaper_def _ _ _ _ _
  rw [← hfun] at hρ_pos hdρ hpress
  rcases steadyEulerResidual_vortexStateOfDensity (c_i := 1) (M_i := 9 / 4)
    (by norm_num : (1 : ℝ) < 7 / 5) hx0_ne hρ_pos hdρ with ⟨_, _, hres⟩
  rcases (satisfiesSteadyEuler2DAt_iff (7 / 5)
    (vortexStatePaper (7 / 5) 1 (9 / 4) 1 1) (fun _ ↦ 0) vortexErratumPoint).mp hsat with
    ⟨_, _, hpde⟩
  have heq1 := congr_fun (hres.symm.trans hpde) 1
  simp only [Matrix.cons_val_one, Pi.zero_apply] at heq1
  rw [hpress, Real.one_rpow, norm_vortexErratumPoint,
    show vortexErratumPoint 0 = 6 / 5 from rfl] at heq1
  have hcoeff : (2 * ((7 / 5 + 1) / 2) / (7 / 5 - 1 : ℝ)) *
      (1 * (9 / 4 : ℝ) ^ 2 * 1 ^ 2 *
        vortexDensityPaper (7 / 5) 1 (9 / 4) 1 (6 / 5) / (6 / 5) ^ 3) -
      (1 * (9 / 4 : ℝ)) ^ 2 *
        vortexDensityPaper (7 / 5) 1 (9 / 4) 1 (6 / 5) / (6 / 5) ^ 3 =
      (1875 / 128 : ℝ) * vortexDensityPaper (7 / 5) 1 (9 / 4) 1 (6 / 5) := by ring
  have hmul : ((1875 / 128 : ℝ) * vortexDensityPaper (7 / 5) 1 (9 / 4) 1 (6 / 5)) *
      ((6 / 5 : ℝ) / (6 / 5)) = 0 := by rw [← hcoeff]; exact heq1
  rw [norm_vortexErratumPoint] at hρ_pos
  linarith

/-! #### Sharp repaired properties of `vortexState` -/

/-- The repaired isentropic vortex density `vortexDensity γ ρ_i M_i r_i r` is strictly positive
for all $1 < \gamma$, $0 < \rho_i$, and $0 < r_i \le r$. -/
theorem vortexDensity_pos {γ ρ_i M_i r_i r : ℝ}
    (hγ : 1 < γ) (hρ_i : 0 < ρ_i) (hr_i : 0 < r_i) (hr : r_i ≤ r) :
    0 < vortexDensity γ ρ_i M_i r_i r := by
  have hκ : 0 ≤ (γ - 1) / 2 := by linarith
  exact (vortexProfile_deriv_and_pressure (M_i := M_i) hγ hκ hρ_i hr_i hr).1

/-- The repaired conservative vortex state `vortexState` is physically admissible on $r_i \le \|x\|$
for all $1 < \gamma$, $0 < \rho_i$, $0 < r_i$, and $c_i, M_i \in \mathbb{R}$. -/
theorem isPhysical_vortexState {γ ρ_i M_i r_i c_i : ℝ} {x : EuclideanSpace ℝ (Fin 2)}
    (hγ : 1 < γ) (hρ_i : 0 < ρ_i) (hr_i : 0 < r_i) (hr : r_i ≤ ‖x‖) :
    IsPhysical γ (vortexState γ ρ_i M_i r_i c_i x) := by
  have hρ := vortexDensity_pos (M_i := M_i) hγ hρ_i hr_i hr
  rw [vortexState_def, vortexStateOfDensity_def, isPhysical_primToCons_iff]
  exact ⟨hγ, hρ, div_pos (Real.rpow_pos_of_pos hρ γ) (lt_trans zero_lt_one hγ)⟩

/-- Velocity of `vortexState` recovers `vortexVelocity (c_i * r_i) M_i x` on $r_i \le \|x\|$. -/
theorem velocity_vortexState {γ ρ_i M_i r_i c_i : ℝ} {x : EuclideanSpace ℝ (Fin 2)}
    (hγ : 1 < γ) (hρ_i : 0 < ρ_i) (hr_i : 0 < r_i) (hr : r_i ≤ ‖x‖) :
    velocity (vortexState γ ρ_i M_i r_i c_i x) = vortexVelocity (c_i * r_i) M_i x := by
  have hρ := (vortexDensity_pos (M_i := M_i) hγ hρ_i hr_i hr).ne'
  rw [vortexState_def, vortexStateOfDensity_def, velocity_primToCons hρ]
  ext i; fin_cases i <;> rfl

/-- Speed profile $\| \mathbf{u}(x) \| = |c_i M_i| r_i / \|x\|$ of `vortexState` on
$r_i \le \|x\|$. -/
theorem norm_velocity_vortexState {γ ρ_i M_i r_i c_i : ℝ} {x : EuclideanSpace ℝ (Fin 2)}
    (hγ : 1 < γ) (hρ_i : 0 < ρ_i) (hr_i : 0 < r_i) (hr : r_i ≤ ‖x‖) :
    ‖velocity (vortexState γ ρ_i M_i r_i c_i x)‖ = |c_i * M_i| * r_i / ‖x‖ := by
  have hx : x ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le hr_i hr)
  rw [velocity_vortexState hγ hρ_i hr_i hr, norm_vortexVelocity hx,
    show c_i * r_i * M_i = (c_i * M_i) * r_i by ring, abs_mul, abs_of_pos hr_i]

/-- At unit inner radius $r_i = 1$ (`\eqref{eq:vortex2D u p}`), the speed of `vortexState` is
$|c_i M_i| / \|x\|$. -/
theorem norm_velocity_vortexState_r_one {γ ρ_i M_i c_i : ℝ} {x : EuclideanSpace ℝ (Fin 2)}
    (hγ : 1 < γ) (hρ_i : 0 < ρ_i) (hr : 1 ≤ ‖x‖) :
    ‖velocity (vortexState γ ρ_i M_i 1 c_i x)‖ = |c_i * M_i| / ‖x‖ := by
  rw [norm_velocity_vortexState hγ hρ_i one_pos hr, mul_one]

/-- Pressure of `vortexState` equals $\rho^\gamma / \gamma$ (`\eqref{eq:vortex2D u p}`) on
$r_i \le \|x\|$. -/
theorem pressure_vortexState {γ ρ_i M_i r_i c_i : ℝ} {x : EuclideanSpace ℝ (Fin 2)}
    (hγ : 1 < γ) (hρ_i : 0 < ρ_i) (hr_i : 0 < r_i) (hr : r_i ≤ ‖x‖) :
    pressure γ (vortexState γ ρ_i M_i r_i c_i x) =
      (vortexDensity γ ρ_i M_i r_i ‖x‖) ^ γ / γ := by
  have hρ := (vortexDensity_pos (M_i := M_i) hγ hρ_i hr_i hr).ne'
  rw [vortexState_def, vortexStateOfDensity_def, pressure_primToCons hγ.ne' hρ]
  rfl

/-- `vortexState` is spatially homentropic with constant entropy $S = p \rho^{-\gamma} = 1 / \gamma$
on $r_i \le \|x\|$. -/
theorem entropy_vortexState {γ ρ_i M_i r_i c_i : ℝ} {x : EuclideanSpace ℝ (Fin 2)}
    (hγ : 1 < γ) (hρ_i : 0 < ρ_i) (hr_i : 0 < r_i) (hr : r_i ≤ ‖x‖) :
    entropy γ (vortexState γ ρ_i M_i r_i c_i x) = 1 / γ := by
  have hρ := vortexDensity_pos (M_i := M_i) hγ hρ_i hr_i hr
  rw [vortexState_def, vortexStateOfDensity_def, entropy_primToCons hγ.ne' hρ.ne']
  change (vortexDensity γ ρ_i M_i r_i ‖x‖) ^ γ / γ * (vortexDensity γ ρ_i M_i r_i ‖x‖) ^ (-γ) =
    1 / γ
  rw [div_mul_eq_mul_div, ← Real.rpow_add hρ, add_neg_cancel, Real.rpow_zero]

private lemma totalEnthalpy_vortexState_of_base_pos {γ ρ_i M_i r_i c_i : ℝ}
    {x : EuclideanSpace ℝ (Fin 2)} (hγ : 1 < γ) (hρ_i : 0 < ρ_i)
    (hc_i : c_i ^ 2 = ρ_i ^ (γ - 1)) (hx : x ≠ 0)
    (hB : 0 < 1 + (γ - 1) / 2 * M_i ^ 2 * (1 - (r_i / ‖x‖) ^ 2)) :
    totalEnthalpy γ (vortexState γ ρ_i M_i r_i c_i x) =
      c_i ^ 2 / (γ - 1) + (c_i * M_i) ^ 2 / 2 := by
  have hγ1 : γ - 1 ≠ 0 := (sub_pos.mpr hγ).ne'
  have hγ0 : γ ≠ 0 := (lt_trans zero_lt_one hγ).ne'
  have hr_ne : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  set B := 1 + (γ - 1) / 2 * M_i ^ 2 * (1 - (r_i / ‖x‖) ^ 2)
  set ρ := vortexDensity γ ρ_i M_i r_i ‖x‖
  have hρ_pos : 0 < ρ := mul_pos hρ_i (Real.rpow_pos_of_pos hB _)
  have hρ_pow : ρ ^ (γ - 1) = c_i ^ 2 * B := by
    rw [hc_i]; dsimp only [ρ]
    rw [vortexDensity_def, Real.mul_rpow hρ_i.le (Real.rpow_nonneg hB.le _),
      ← Real.rpow_mul hB.le, one_div_mul_cancel hγ1, Real.rpow_one]
  have hp_div : ρ ^ γ / γ / ρ = ρ ^ (γ - 1) / γ := by
    have hsplit : ρ ^ γ = ρ ^ (γ - 1) * ρ := by
      rw [← Real.rpow_add_one hρ_pos.ne', sub_add_cancel]
    rw [hsplit]; field_simp [hρ_pos.ne', hγ0]
  have hu_sq : (vortexVelocity (c_i * r_i) M_i x 0) ^ 2 +
      (vortexVelocity (c_i * r_i) M_i x 1) ^ 2 = (c_i * r_i * M_i) ^ 2 / ‖x‖ ^ 2 := by
    rw [vortexVelocity_zero, vortexVelocity_one]
    calc (-(c_i * r_i * M_i / ‖x‖ ^ 2) * x 1) ^ 2 + (c_i * r_i * M_i / ‖x‖ ^ 2 * x 0) ^ 2
        = (c_i * r_i * M_i) ^ 2 * (x 0 ^ 2 + x 1 ^ 2) / ‖x‖ ^ 4 := by ring
      _ = (c_i * r_i * M_i) ^ 2 * ‖x‖ ^ 2 / ‖x‖ ^ 4 := by rw [← norm_sq_eq_sum_two]
      _ = (c_i * r_i * M_i) ^ 2 / ‖x‖ ^ 2 := by field_simp [hr_ne]
  rw [vortexState_def, vortexStateOfDensity_def, totalEnthalpy_primToCons hγ.ne' hρ_pos.ne']
  change γ / (γ - 1) * (ρ ^ γ / γ / ρ) +
      ((vortexVelocity (c_i * r_i) M_i x 0) ^ 2 +
        (vortexVelocity (c_i * r_i) M_i x 1) ^ 2) / 2 = _
  rw [hp_div, hρ_pow, hu_sq]
  dsimp only [B]; field_simp [hγ1, hγ0, hr_ne]; ring

/-- `vortexState` is spatially isoenergetic with constant total enthalpy
$H = \frac{c_i^2}{\gamma - 1} + \frac{(c_i M_i)^2}{2}$ on $r_i \le \|x\|$ whenever
$c_i^2 = \rho_i^{\gamma - 1}$. -/
theorem totalEnthalpy_vortexState {γ ρ_i M_i r_i c_i : ℝ} {x : EuclideanSpace ℝ (Fin 2)}
    (hγ : 1 < γ) (hρ_i : 0 < ρ_i) (hr_i : 0 < r_i) (hc_i : c_i ^ 2 = ρ_i ^ (γ - 1))
    (hr : r_i ≤ ‖x‖) :
    totalEnthalpy γ (vortexState γ ρ_i M_i r_i c_i x) =
      c_i ^ 2 / (γ - 1) + (c_i * M_i) ^ 2 / 2 := by
  have hx : x ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le hr_i hr)
  have hB : 0 < 1 + (γ - 1) / 2 * M_i ^ 2 * (1 - (r_i / ‖x‖) ^ 2) :=
    lt_of_lt_of_le zero_lt_one (vortexBase_ge_one (by linarith) hr_i hr)
  exact totalEnthalpy_vortexState_of_base_pos hγ hρ_i hc_i hx hB

private lemma nhds_vortexBase_pos {γ M_i r_i : ℝ} {x : EuclideanSpace ℝ (Fin 2)}
    (hγ : 1 < γ) (hr_i : 0 < r_i) (hr : r_i ≤ ‖x‖) :
    ∀ᶠ y : EuclideanSpace ℝ (Fin 2) in 𝓝 x,
      y ≠ 0 ∧ 0 < 1 + (γ - 1) / 2 * M_i ^ 2 * (1 - (r_i / ‖y‖) ^ 2) := by
  have hx : x ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le hr_i hr)
  have hBx : 0 < 1 + (γ - 1) / 2 * M_i ^ 2 * (1 - (r_i / ‖x‖) ^ 2) :=
    lt_of_lt_of_le zero_lt_one (vortexBase_ge_one (by linarith) hr_i hr)
  have hcont : ContinuousAt
      (fun y : EuclideanSpace ℝ (Fin 2) ↦ 1 + (γ - 1) / 2 * M_i ^ 2 * (1 - (r_i / ‖y‖) ^ 2)) x :=
    continuousAt_const.add (continuousAt_const.mul
      (continuousAt_const.sub ((continuousAt_const.div continuous_norm.continuousAt
        (norm_ne_zero_iff.mpr hx)).pow 2)))
  exact (eventually_ne_nhds hx).and (hcont.eventually (lt_mem_nhds hBx))

/-- The velocity field of `vortexState` is irrotational ($\omega(\mathbf{u})(x) = 0$) at every
point $x$ with $r_i \le \|x\|$. -/
theorem vorticity2D_vortexState {γ ρ_i M_i r_i c_i : ℝ} {x : EuclideanSpace ℝ (Fin 2)}
    (hγ : 1 < γ) (hρ_i : 0 < ρ_i) (hr_i : 0 < r_i) (hr : r_i ≤ ‖x‖) :
    vorticity2D (fun y ↦ velocity (vortexState γ ρ_i M_i r_i c_i y)) x = 0 := by
  have hx : x ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le hr_i hr)
  have hr_ne : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  set K := c_i * r_i * M_i
  have hvel_ev : (fun y ↦ velocity (vortexState γ ρ_i M_i r_i c_i y)) =ᶠ[𝓝 x]
      vortexVelocity (c_i * r_i) M_i := by
    filter_upwards [nhds_vortexBase_pos (M_i := M_i) hγ hr_i hr] with y ⟨_, hyB⟩
    have hyρ : 0 < vortexDensity γ ρ_i M_i r_i ‖y‖ :=
      mul_pos hρ_i (Real.rpow_pos_of_pos hyB _)
    rw [vortexState_def, vortexStateOfDensity_def, velocity_primToCons hyρ.ne']
    ext i; fin_cases i <;> rfl
  have h0_ev : (fun y ↦ velocity (vortexState γ ρ_i M_i r_i c_i y) 0) =ᶠ[𝓝 x]
      fun y ↦ -y 1 * (K / ‖y‖ ^ 2) :=
    hvel_ev.mono fun y hy ↦ by
      dsimp only at hy ⊢; rw [hy, vortexVelocity_zero]; ring
  have h1_ev : (fun y ↦ velocity (vortexState γ ρ_i M_i r_i c_i y) 1) =ᶠ[𝓝 x]
      fun y ↦ y 0 * (K / ‖y‖ ^ 2) :=
    hvel_ev.mono fun y hy ↦ by
      dsimp only at hy ⊢; rw [hy, vortexVelocity_one]; ring
  have hdG : HasDerivAt (fun r : ℝ ↦ K / r ^ 2) (-2 * K / ‖x‖ ^ 3) ‖x‖ := by
    have h := (hasDerivAt_inv_sq hr_ne).const_mul K
    change HasDerivAt (fun r : ℝ ↦ K * (r ^ 2)⁻¹) _ ‖x‖ at h
    rw [show (fun r : ℝ ↦ K * (r ^ 2)⁻¹) = fun r ↦ K / r ^ 2 from
      funext fun _ ↦ (div_eq_mul_inv _ _).symm] at h
    exact h.congr_deriv (by ring)
  have hrG := hasFDerivAt_radial hx hdG
  have hfd0 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ -y 1 * (K / ‖y‖ ^ 2)) _ x :=
    ((coordCLM 1).hasFDerivAt (x := x)).fun_neg.fun_mul hrG
  have hfd1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0 * (K / ‖y‖ ^ 2)) _ x :=
    ((coordCLM 0).hasFDerivAt (x := x)).fun_mul hrG
  rw [vorticity2D_def, h1_ev.fderiv_eq, h0_ev.fderiv_eq, hfd1.fderiv, hfd0.fderiv]
  simp only [add_apply, smul_apply, neg_apply, PiLp.proj_apply, single_e0_zero, single_e0_one,
    single_e1_zero, single_e1_one, smul_eq_mul]
  have hsq : x 0 ^ 2 + x 1 ^ 2 = ‖x‖ ^ 2 := (norm_sq_eq_sum_two x).symm
  field_simp [hr_ne]
  linear_combination -2 * K * hsq

/-- **Sharp repaired steady Euler theorem**: for all $1 < \gamma$, $0 < \rho_i$, $0 < r_i$,
$c_i^2 = \rho_i^{\gamma - 1}$, $M_i \in \mathbb{R}$, and $r_i \le \|x\|$, `vortexState` is an
exact classical solution of the homogeneous steady 2D Euler equations
$\partial_x \mathcal{F}_x(U) + \partial_y \mathcal{F}_y(U) = 0$. -/
theorem satisfiesSteadyEuler2DAt_vortexState {γ ρ_i M_i r_i c_i : ℝ}
    {x : EuclideanSpace ℝ (Fin 2)} (hγ : 1 < γ) (hρ_i : 0 < ρ_i) (hr_i : 0 < r_i)
    (hc_i : c_i ^ 2 = ρ_i ^ (γ - 1)) (hr : r_i ≤ ‖x‖) :
    SatisfiesSteadyEuler2DAt γ (vortexState γ ρ_i M_i r_i c_i) (fun _ ↦ 0) x := by
  have hx : x ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le hr_i hr)
  have hκ : 0 ≤ (γ - 1) / 2 := by linarith
  rcases vortexProfile_deriv_and_pressure (M_i := M_i) hγ hκ hρ_i hr_i hr with
    ⟨hρ_pos, _, hdρ, hpress⟩
  have hfun : vortexDensity γ ρ_i M_i r_i =
      fun s ↦ ρ_i * (1 + (γ - 1) / 2 * M_i ^ 2 * (1 - (r_i / s) ^ 2)) ^ (1 / (γ - 1)) :=
    funext fun _ ↦ vortexDensity_def _ _ _ _ _
  rw [← hfun] at hρ_pos hdρ hpress
  rcases steadyEulerResidual_vortexStateOfDensity (c_i := c_i * r_i) (M_i := M_i)
    hγ hx hρ_pos hdρ with ⟨hfx, hfy, hres⟩
  have hstate : vortexState γ ρ_i M_i r_i c_i =
      vortexStateOfDensity γ (vortexDensity γ ρ_i M_i r_i) (c_i * r_i) M_i :=
    funext fun _ ↦ vortexState_def _ _ _ _ _ _
  rw [hstate, satisfiesSteadyEuler2DAt_iff]
  refine ⟨hfx, hfy, ?_⟩
  have hγ1 : γ - 1 ≠ 0 := (sub_pos.mpr hγ).ne'
  rw [hres]
  ext i
  match i with
  | 0 => rfl
  | 1 =>
    change (_ - _) * (x 0 / ‖x‖) = 0
    rw [hpress, ← hc_i]; field_simp [hγ1]; ring
  | 2 =>
    change (_ - _) * (x 1 / ‖x‖) = 0
    rw [hpress, ← hc_i]; field_simp [hγ1]; ring
  | 3 => rfl

/-- **Curved slip-wall satisfaction on concentric circles**: on any circle $\|x\| = R$ with
$0 < r_i \le R$, `vortexState` satisfies all four mixed slip-wall boundary conditions
`\eqref{eq:slipeqv}` ($u_n = 0$, $\partial_n S = 0$, $\partial_n H = 0$,
$\partial_n u_\tau - u_\tau k = 0$) with respect to `EuclideanGeometry.sphereSignedDist R`. -/
theorem vortexState_slipWall_on_circle {γ ρ_i M_i r_i c_i R : ℝ}
    {x : EuclideanSpace ℝ (Fin 2)} (hγ : 1 < γ) (hρ_i : 0 < ρ_i) (hr_i : 0 < r_i)
    (hc_i : c_i ^ 2 = ρ_i ^ (γ - 1)) (hR : r_i ≤ R) (hx : ‖x‖ = R) :
    let φ := EuclideanGeometry.sphereSignedDist R
    let n := levelSetNormal φ
    let τ := levelSetTangent φ
    let U := vortexState γ ρ_i M_i r_i c_i
    let u_n : EuclideanSpace ℝ (Fin 2) → ℝ := fun y ↦ ⟪velocity (U y), n y⟫_ℝ
    let u_τ : EuclideanSpace ℝ (Fin 2) → ℝ := fun y ↦ ⟪velocity (U y), τ y⟫_ℝ
    u_n x = 0 ∧
      dirDeriv (entropy γ ∘ U) (n x) x = 0 ∧
      dirDeriv (totalEnthalpy γ ∘ U) (n x) x = 0 ∧
      dirDeriv u_τ (n x) x - u_τ x * levelSetCurvature n τ x = 0 := by
  intro φ n τ U u_n u_τ
  have hR_pos : 0 < R := lt_of_lt_of_le hr_i hR
  have hx_ge : r_i ≤ ‖x‖ := hx.symm ▸ hR
  have hx_ne : x ≠ 0 := norm_pos_iff.mp (hx.symm ▸ hR_pos)
  have hnhds := nhds_vortexBase_pos (M_i := M_i) hγ hr_i hx_ge
  set K := c_i * r_i * M_i
  have hn_At : ∀ {y : EuclideanSpace ℝ (Fin 2)}, y ≠ 0 → n y = ‖y‖⁻¹ • y := fun {y} hy0 ↦ by
    change levelSetNormal φ y = ‖y‖⁻¹ • y
    rw [levelSetNormal_eq_gradient ((EuclideanGeometry.isEikonalOn_sphereSignedDist R).2 y hy0),
      EuclideanGeometry.gradient_sphereSignedDist R hy0]
  have hu_At : ∀ {y : EuclideanSpace ℝ (Fin 2)},
      0 < 1 + (γ - 1) / 2 * M_i ^ 2 * (1 - (r_i / ‖y‖) ^ 2) →
      velocity (U y) = vortexVelocity (c_i * r_i) M_i y := fun {y} hyB ↦ by
    have hyρ : 0 < vortexDensity γ ρ_i M_i r_i ‖y‖ :=
      mul_pos hρ_i (Real.rpow_pos_of_pos hyB _)
    change velocity (vortexState γ ρ_i M_i r_i c_i y) = _
    rw [vortexState_def, vortexStateOfDensity_def, velocity_primToCons hyρ.ne']
    ext i; fin_cases i <;> rfl
  have hun_x : u_n x = 0 := by
    have hBx : 0 < 1 + (γ - 1) / 2 * M_i ^ 2 * (1 - (r_i / ‖x‖) ^ 2) :=
      lt_of_lt_of_le zero_lt_one (vortexBase_ge_one (κ := (γ - 1) / 2) (M_i := M_i)
        (by linarith) hr_i hx_ge)
    change ⟪velocity (U x), n x⟫_ℝ = 0
    rw [hu_At hBx, vortexVelocity_def, hn_At hx_ne, real_inner_smul_left, real_inner_smul_right,
      inner_rot90CCW_left, mul_zero, mul_zero]
  have hS_ev : entropy γ ∘ U =ᶠ[𝓝 x] fun _ ↦ 1 / γ := by
    filter_upwards [hnhds] with y ⟨_, hyB⟩
    have hyρ : 0 < vortexDensity γ ρ_i M_i r_i ‖y‖ :=
      mul_pos hρ_i (Real.rpow_pos_of_pos hyB _)
    change entropy γ (vortexState γ ρ_i M_i r_i c_i y) = 1 / γ
    rw [vortexState_def, vortexStateOfDensity_def, entropy_primToCons hγ.ne' hyρ.ne']
    change (vortexDensity γ ρ_i M_i r_i ‖y‖) ^ γ / γ * (vortexDensity γ ρ_i M_i r_i ‖y‖) ^ (-γ) =
      1 / γ
    rw [div_mul_eq_mul_div, ← Real.rpow_add hyρ, add_neg_cancel, Real.rpow_zero]
  have hH_ev : totalEnthalpy γ ∘ U =ᶠ[𝓝 x] fun _ ↦ c_i ^ 2 / (γ - 1) + (c_i * M_i) ^ 2 / 2 := by
    filter_upwards [hnhds] with y ⟨hy0, hyB⟩
    exact totalEnthalpy_vortexState_of_base_pos hγ hρ_i hc_i hy0 hyB
  have hdS : dirDeriv (entropy γ ∘ U) (n x) x = 0 := by
    rw [dirDeriv_def, hS_ev.fderiv_eq, fderiv_const_apply]; rfl
  have hdH : dirDeriv (totalEnthalpy γ ∘ U) (n x) x = 0 := by
    rw [dirDeriv_def, hH_ev.fderiv_eq, fderiv_const_apply]; rfl
  have huτ_Formula : ∀ {y : EuclideanSpace ℝ (Fin 2)}, y ≠ 0 →
      0 < 1 + (γ - 1) / 2 * M_i ^ 2 * (1 - (r_i / ‖y‖) ^ 2) → u_τ y = -K / ‖y‖ := by
    intro y hy0 hyB
    have hy_ne : ‖y‖ ≠ 0 := norm_ne_zero_iff.mpr hy0
    change ⟪velocity (U y), rot90CW (n y)⟫_ℝ = -K / ‖y‖
    rw [hu_At hyB, vortexVelocity_def, hn_At hy0, rot90CW_smul, rot90CCW_eq_neg_rot90CW,
      real_inner_smul_left, real_inner_smul_right, inner_neg_left, real_inner_self_eq_norm_sq,
      norm_rot90CW]
    dsimp only [K]; field_simp [hy_ne]
  have huτ_ev : u_τ =ᶠ[𝓝 x] fun y ↦ -K / ‖y‖ := by
    filter_upwards [hnhds] with y ⟨hy0, hyB⟩; exact huτ_Formula hy0 hyB
  have huτ_x : u_τ x = -K / R := by
    have hBx : 0 < 1 + (γ - 1) / 2 * M_i ^ 2 * (1 - (r_i / ‖x‖) ^ 2) :=
      lt_of_lt_of_le zero_lt_one (vortexBase_ge_one (κ := (γ - 1) / 2) (M_i := M_i)
        (by linarith) hr_i hx_ge)
    rw [huτ_Formula hx_ne hBx, hx]
  have hd_uτ : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ -K / ‖y‖)
      ((K / ‖x‖ ^ 2 * (x 0 / ‖x‖)) • coordCLM 0 + (K / ‖x‖ ^ 2 * (x 1 / ‖x‖)) • coordCLM 1) x := by
    have hd1 : HasDerivAt (fun r : ℝ ↦ -K / r) (K / ‖x‖ ^ 2) ‖x‖ := by
      have h := (hasDerivAt_inv (norm_ne_zero_iff.mpr hx_ne)).const_mul (-K)
      change HasDerivAt (fun r : ℝ ↦ -K * r⁻¹) _ ‖x‖ at h
      rw [show (fun r : ℝ ↦ -K * r⁻¹) = fun r ↦ -K / r from
        funext fun _ ↦ (div_eq_mul_inv _ _).symm] at h
      exact h.congr_deriv (by ring)
    exact hasFDerivAt_radial hx_ne hd1
  have hrob : dirDeriv u_τ (n x) x - u_τ x * levelSetCurvature n τ x = 0 := by
    have hsq : x 0 ^ 2 + x 1 ^ 2 = R ^ 2 := by rw [← norm_sq_eq_sum_two, hx]
    rw [dirDeriv_def, huτ_ev.fderiv_eq, hd_uτ.fderiv, huτ_x,
      sphereSignedDist_levelSetCurvature hR_pos hx, hn_At hx_ne, hx]
    simp only [add_apply, smul_apply, PiLp.proj_apply, PiLp.smul_apply, smul_eq_mul]
    field_simp [hR_pos.ne']
    linear_combination K * hsq
  exact ⟨hun_x, hdS, hdH, hrob⟩

/-- Repaired exact conservative vortex state specialized to the Section 6.2 benchmark parameters
($\gamma = 7/5$, $\rho_i = 1$, $M_i = 9/4$, $r_i = 1$, $c_i = 1$). -/
def vortexBenchmarkState (x : EuclideanSpace ℝ (Fin 2)) : Fin 4 → ℝ :=
  vortexState (7 / 5) 1 (9 / 4) 1 1 x

theorem vortexBenchmarkState_def (x : EuclideanSpace ℝ (Fin 2)) :
    vortexBenchmarkState x = vortexState (7 / 5) 1 (9 / 4) 1 1 x := rfl

/-- Complete thermodynamic, kinematic, and steady-Euler properties of `vortexBenchmarkState` across
the closed Section 6.2 annulus $1 \le \|x\| \le 1.384$. -/
theorem vortexBenchmarkState_properties {x : EuclideanSpace ℝ (Fin 2)}
    (hx : ‖x‖ ∈ Set.Icc (1 : ℝ) (1384 / 1000)) :
    IsPhysical (7 / 5) (vortexBenchmarkState x) ∧
      ‖velocity (vortexBenchmarkState x)‖ = (9 / 4 : ℝ) / ‖x‖ ∧
      entropy (7 / 5) (vortexBenchmarkState x) = 5 / 7 ∧
      totalEnthalpy (7 / 5) (vortexBenchmarkState x) = 161 / 32 ∧
      vorticity2D (velocity ∘ vortexBenchmarkState) x = 0 ∧
      SatisfiesSteadyEuler2DAt (7 / 5) vortexBenchmarkState (fun _ ↦ 0) x := by
  have hr : (1 : ℝ) ≤ ‖x‖ := hx.1
  have hc : (1 : ℝ) ^ 2 = (1 : ℝ) ^ ((7 / 5 : ℝ) - 1) := by norm_num
  refine ⟨isPhysical_vortexState (by norm_num) one_pos one_pos hr, ?_, ?_, ?_,
    vorticity2D_vortexState (by norm_num) one_pos one_pos hr,
    satisfiesSteadyEuler2DAt_vortexState (by norm_num) one_pos one_pos hc hr⟩
  · rw [vortexBenchmarkState_def, norm_velocity_vortexState_r_one (by norm_num) one_pos hr]
    norm_num
  · rw [vortexBenchmarkState_def, entropy_vortexState (by norm_num) one_pos one_pos hr]; norm_num
  · rw [vortexBenchmarkState_def, totalEnthalpy_vortexState (by norm_num) one_pos one_pos hc hr]
    norm_num

/-- On the outer circular boundary $\|x\| = 1.384$ (`EuclideanGeometry.sphereSignedDist
(1384 / 1000)`), `vortexBenchmarkState` satisfies all four curved slip-wall boundary conditions
`\eqref{eq:slipeqv}`. -/
theorem vortexBenchmarkState_slipWall_outerCircle {x : EuclideanSpace ℝ (Fin 2)}
    (hx : ‖x‖ = 1384 / 1000) :
    let φ := EuclideanGeometry.sphereSignedDist (1384 / 1000)
    let n := levelSetNormal φ
    let τ := levelSetTangent φ
    let u_n : EuclideanSpace ℝ (Fin 2) → ℝ := fun y ↦ ⟪velocity (vortexBenchmarkState y), n y⟫_ℝ
    let u_τ : EuclideanSpace ℝ (Fin 2) → ℝ := fun y ↦ ⟪velocity (vortexBenchmarkState y), τ y⟫_ℝ
    u_n x = 0 ∧
      dirDeriv (entropy (7 / 5) ∘ vortexBenchmarkState) (n x) x = 0 ∧
      dirDeriv (totalEnthalpy (7 / 5) ∘ vortexBenchmarkState) (n x) x = 0 ∧
      dirDeriv u_τ (n x) x - u_τ x * levelSetCurvature n τ x = 0 :=
  vortexState_slipWall_on_circle (by norm_num) one_pos one_pos (by norm_num) (by norm_num) hx

end SupersonicVortex

/-! ### 3. Section 6.3 — Shock-cylinder interaction and 2D normal Rankine–Hugoniot jump -/

section ShockCylinder

/-- Quiescent upstream conservative 2D state $(\rho_1, 0, 0, p_1 / (\gamma - 1))$ ahead of a
normal shock (`\label{test:shkcyl}`, `ms.tex` line 1445). -/
def normalShockUpstreamState (γ ρ₁ p₁ : ℝ) : Fin 4 → ℝ :=
  primToCons γ ![ρ₁, 0, 0, p₁]

/-- Post-shock conservative 2D state behind a planar shock of Mach number $M_s$ propagating in the
$+\mathbf{e}_x$ direction into quiescent gas $(\rho_1, 0, 0, p_1)$, constructed via
`CompressibleEuler.normalShockDensityRatio` and `CompressibleEuler.normalShockPressureRatio`
(`ms.tex` line 1444). -/
def normalShockPostState (γ ρ₁ p₁ Ms : ℝ) : Fin 4 → ℝ :=
  let rRatio := CompressibleEuler.normalShockDensityRatio γ Ms
  let pRatio := CompressibleEuler.normalShockPressureRatio γ Ms
  let u₂x := Ms * Real.sqrt (γ * p₁ / ρ₁) * (1 - rRatio⁻¹)
  primToCons γ ![ρ₁ * rRatio, u₂x, 0, p₁ * pRatio]

section
variable (γ ρ₁ p₁ Ms : ℝ)

theorem normalShockUpstreamState_def :
    normalShockUpstreamState γ ρ₁ p₁ = primToCons γ ![ρ₁, 0, 0, p₁] := rfl

@[simp, grind =] theorem normalShockUpstreamState_zero :
    normalShockUpstreamState γ ρ₁ p₁ 0 = ρ₁ := rfl
@[simp, grind =] theorem normalShockUpstreamState_one :
    normalShockUpstreamState γ ρ₁ p₁ 1 = 0 := by simp [normalShockUpstreamState_def]
@[simp, grind =] theorem normalShockUpstreamState_two :
    normalShockUpstreamState γ ρ₁ p₁ 2 = 0 := by simp [normalShockUpstreamState_def]
@[simp, grind =] theorem normalShockUpstreamState_three :
    normalShockUpstreamState γ ρ₁ p₁ 3 = p₁ / (γ - 1) := by simp [normalShockUpstreamState_def]

theorem normalShockPostState_def :
    normalShockPostState γ ρ₁ p₁ Ms =
      primToCons γ ![ρ₁ * CompressibleEuler.normalShockDensityRatio γ Ms,
        Ms * Real.sqrt (γ * p₁ / ρ₁) * (1 - (CompressibleEuler.normalShockDensityRatio γ Ms)⁻¹),
        0, p₁ * CompressibleEuler.normalShockPressureRatio γ Ms] := rfl

@[simp, grind =] theorem normalShockPostState_zero :
    normalShockPostState γ ρ₁ p₁ Ms 0 =
      ρ₁ * CompressibleEuler.normalShockDensityRatio γ Ms := rfl
end

/-- Upstream state `normalShockUpstreamState γ ρ₁ p₁` is physically admissible whenever
$1 < \gamma$, $0 < \rho_1$, and $0 < p_1$. -/
theorem isPhysical_normalShockUpstreamState {γ ρ₁ p₁ : ℝ}
    (hγ : 1 < γ) (hρ₁ : 0 < ρ₁) (hp₁ : 0 < p₁) :
    IsPhysical γ (normalShockUpstreamState γ ρ₁ p₁) := by
  rw [normalShockUpstreamState_def, isPhysical_primToCons_iff]
  exact ⟨hγ, hρ₁, hp₁⟩

/-- Acoustic speed of `normalShockUpstreamState γ ρ₁ p₁` equals $\sqrt{\gamma p_1 / \rho_1}$. -/
theorem soundSpeed_normalShockUpstreamState {γ ρ₁ p₁ : ℝ}
    (hγ : 1 < γ) (hρ₁ : 0 < ρ₁) :
    soundSpeed γ (normalShockUpstreamState γ ρ₁ p₁) = Real.sqrt (γ * p₁ / ρ₁) := by
  rw [soundSpeed_def, normalShockUpstreamState_def, pressure_primToCons hγ.ne' hρ₁.ne',
    primToCons_zero]; rfl

/-- Post-shock state `normalShockPostState γ ρ₁ p₁ Ms` is physically admissible for every
supersonic shock ($1 < M_s$, $1 < \gamma$, $0 < \rho_1$, $0 < p_1$). -/
theorem isPhysical_normalShockPostState {γ ρ₁ p₁ Ms : ℝ}
    (hγ : 1 < γ) (hρ₁ : 0 < ρ₁) (hp₁ : 0 < p₁) (hMs : 1 < Ms) :
    IsPhysical γ (normalShockPostState γ ρ₁ p₁ Ms) := by
  have hR : 0 < CompressibleEuler.normalShockDensityRatio γ Ms :=
    lt_trans zero_lt_one (CompressibleEuler.normalShockDensityRatio_gt_one hγ hMs)
  have hP : 0 < CompressibleEuler.normalShockPressureRatio γ Ms :=
    lt_trans zero_lt_one (CompressibleEuler.normalShockPressureRatio_gt_one hγ hMs)
  rw [normalShockPostState_def, isPhysical_primToCons_iff]
  exact ⟨hγ, mul_pos hρ₁ hR, mul_pos hp₁ hP⟩

/-- **Exact 2D normal Rankine–Hugoniot jump identity**: across a planar normal shock of Mach
number $M_s > 1$ propagating along $\mathbf{e}_x$,
$\mathcal{F}(U_2)\cdot\mathbf{e}_x - \mathcal{F}(U_1)\cdot\mathbf{e}_x =
(M_s c_1)\,(U_2 - U_1)$. -/
theorem normalShock_rankineHugoniot_jump {γ ρ₁ p₁ Ms : ℝ}
    (hγ : 1 < γ) (hρ₁ : 0 < ρ₁) (hp₁ : 0 < p₁) (hMs : 1 < Ms) :
    let ex : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    let U₁ := normalShockUpstreamState γ ρ₁ p₁
    let U₂ := normalShockPostState γ ρ₁ p₁ Ms
    normalFlux γ U₂ ex - normalFlux γ U₁ ex =
      (Ms * soundSpeed γ U₁) • (U₂ - U₁) := by
  intro ex U₁ U₂
  have hγ_ne : γ ≠ 1 := hγ.ne'
  have hγ1_ne : γ - 1 ≠ 0 := (sub_pos.mpr hγ).ne'
  have hγp_ne : γ + 1 ≠ 0 := by linarith
  have hρ₁_ne : ρ₁ ≠ 0 := hρ₁.ne'
  have hMs_ne : Ms ≠ 0 := (lt_trans zero_lt_one hMs).ne'
  have hden_ne : (γ - 1) * Ms ^ 2 + 2 ≠ 0 := by nlinarith
  set R := CompressibleEuler.normalShockDensityRatio γ Ms
  set P := CompressibleEuler.normalShockPressureRatio γ Ms
  have hR_pos : 0 < R := lt_trans zero_lt_one
    (CompressibleEuler.normalShockDensityRatio_gt_one hγ hMs)
  have hR_ne : R ≠ 0 := hR_pos.ne'
  have hρ₂_ne : ρ₁ * R ≠ 0 := (mul_pos hρ₁ hR_pos).ne'
  set c₁ := Real.sqrt (γ * p₁ / ρ₁)
  have hc₁_sq : c₁ ^ 2 = γ * p₁ / ρ₁ :=
    Real.sq_sqrt (div_nonneg (mul_nonneg (lt_trans zero_lt_one hγ).le hp₁.le) hρ₁.le)
  have hflux_ex : ∀ W : Fin 4 → ℝ, normalFlux γ W ex = eulerFluxX γ W := fun W ↦ by
    ext i; simp [normalFlux_def, ex]
  rw [hflux_ex, hflux_ex, soundSpeed_normalShockUpstreamState hγ hρ₁]
  change eulerFluxX γ U₂ - eulerFluxX γ U₁ = (Ms * c₁) • (U₂ - U₁)
  dsimp only [U₁, U₂]
  rw [normalShockUpstreamState_def, normalShockPostState_def,
    eulerFluxX_primToCons hγ_ne hρ₂_ne, eulerFluxX_primToCons hγ_ne hρ₁_ne]
  change ![_, _, _, _] - ![_, _, _, _] = (Ms * c₁) • (_ - _)
  ext i
  match i with
  | 0 =>
    change ρ₁ * R * (Ms * c₁ * (1 - R⁻¹)) - ρ₁ * 0 = Ms * c₁ * (ρ₁ * R - ρ₁)
    field_simp [hR_ne]; ring
  | 1 =>
    change (ρ₁ * R * (Ms * c₁ * (1 - R⁻¹)) ^ 2 + p₁ * P) - (ρ₁ * 0 ^ 2 + p₁) =
      Ms * c₁ * (ρ₁ * R * (Ms * c₁ * (1 - R⁻¹)) - ρ₁ * 0)
    have hsq1 : (Ms * c₁ * (1 - R⁻¹)) ^ 2 = Ms ^ 2 * (γ * p₁ / ρ₁) * (1 - R⁻¹) ^ 2 := by
      calc (Ms * c₁ * (1 - R⁻¹)) ^ 2 = Ms ^ 2 * c₁ ^ 2 * (1 - R⁻¹) ^ 2 := by ring
        _ = Ms ^ 2 * (γ * p₁ / ρ₁) * (1 - R⁻¹) ^ 2 := by rw [hc₁_sq]
    have hsq2 : Ms * c₁ * (ρ₁ * R * (Ms * c₁ * (1 - R⁻¹)) - ρ₁ * 0) =
        ρ₁ * R * Ms ^ 2 * (γ * p₁ / ρ₁) * (1 - R⁻¹) := by
      calc Ms * c₁ * (ρ₁ * R * (Ms * c₁ * (1 - R⁻¹)) - ρ₁ * 0)
          = ρ₁ * R * Ms ^ 2 * c₁ ^ 2 * (1 - R⁻¹) := by ring
        _ = ρ₁ * R * Ms ^ 2 * (γ * p₁ / ρ₁) * (1 - R⁻¹) := by rw [hc₁_sq]
    rw [hsq1, hsq2]
    dsimp only [R, P]
    rw [CompressibleEuler.normalShockDensityRatio_def,
      CompressibleEuler.normalShockPressureRatio_def]
    field_simp [hρ₁_ne, hγp_ne, hMs_ne, hden_ne]; ring
  | 2 =>
    change ρ₁ * R * (Ms * c₁ * (1 - R⁻¹)) * 0 - ρ₁ * 0 * 0 = Ms * c₁ * (ρ₁ * R * 0 - ρ₁ * 0)
    ring
  | 3 =>
    set u₂ := Ms * c₁ * (1 - R⁻¹)
    change u₂ * ((p₁ * P / (γ - 1) + ρ₁ * R * (u₂ ^ 2 + 0 ^ 2) / 2) + p₁ * P) -
        0 * ((p₁ / (γ - 1) + ρ₁ * (0 ^ 2 + 0 ^ 2) / 2) + p₁) =
      Ms * c₁ * ((p₁ * P / (γ - 1) + ρ₁ * R * (u₂ ^ 2 + 0 ^ 2) / 2) -
        (p₁ / (γ - 1) + ρ₁ * (0 ^ 2 + 0 ^ 2) / 2))
    have hu₂_sq : u₂ ^ 2 = Ms ^ 2 * (γ * p₁ / ρ₁) * (1 - R⁻¹) ^ 2 := by
      dsimp only [u₂]
      calc (Ms * c₁ * (1 - R⁻¹)) ^ 2 = Ms ^ 2 * c₁ ^ 2 * (1 - R⁻¹) ^ 2 := by ring
        _ = Ms ^ 2 * (γ * p₁ / ρ₁) * (1 - R⁻¹) ^ 2 := by rw [hc₁_sq]
    rw [hu₂_sq]; dsimp only [u₂, R, P]
    rw [CompressibleEuler.normalShockDensityRatio_def,
      CompressibleEuler.normalShockPressureRatio_def]
    field_simp [hρ₁_ne, hγ1_ne, hγp_ne, hMs_ne, hden_ne]; ring

/-- **Strict physical entropy increase across the 2D normal shock**: for all $1 < \gamma$,
$0 < \rho_1$, $0 < p_1$, and $1 < M_s$, the thermodynamic entropy $S = p \rho^{-\gamma}$ strictly
increases from `normalShockUpstreamState` to `normalShockPostState`. -/
theorem entropy_normalShockUpstreamState_lt_postState {γ ρ₁ p₁ Ms : ℝ}
    (hγ : 1 < γ) (hρ₁ : 0 < ρ₁) (hp₁ : 0 < p₁) (hMs : 1 < Ms) :
    entropy γ (normalShockUpstreamState γ ρ₁ p₁) <
      entropy γ (normalShockPostState γ ρ₁ p₁ Ms) := by
  set R := CompressibleEuler.normalShockDensityRatio γ Ms
  set P := CompressibleEuler.normalShockPressureRatio γ Ms
  have hR_pos : 0 < R := lt_trans zero_lt_one
    (CompressibleEuler.normalShockDensityRatio_gt_one hγ hMs)
  have hP_pos : 0 < P := lt_trans zero_lt_one
    (CompressibleEuler.normalShockPressureRatio_gt_one hγ hMs)
  have hS₁_pos : 0 < p₁ * ρ₁ ^ (-γ) := mul_pos hp₁ (Real.rpow_pos_of_pos hρ₁ (-γ))
  have hPR_pos : 0 < P * R ^ (-γ) := mul_pos hP_pos (Real.rpow_pos_of_pos hR_pos (-γ))
  have hlog : Real.log (P * R ^ (-γ)) = CompressibleEuler.normalShockEntropyLogJump γ Ms := by
    rw [Real.log_mul hP_pos.ne' (Real.rpow_pos_of_pos hR_pos (-γ)).ne', Real.log_rpow hR_pos,
      CompressibleEuler.normalShockEntropyLogJump_def]
    ring
  have hgt_one : 1 < P * R ^ (-γ) := by
    have hexp := Real.exp_lt_exp.mpr (CompressibleEuler.normalShockEntropyLogJump_pos hγ hMs)
    rwa [Real.exp_zero, ← hlog, Real.exp_log hPR_pos] at hexp
  rw [normalShockUpstreamState_def, normalShockPostState_def,
    entropy_primToCons hγ.ne' hρ₁.ne', entropy_primToCons hγ.ne' (mul_pos hρ₁ hR_pos).ne']
  simp only [Matrix.cons_val_three, Matrix.cons_val_zero]
  change p₁ * ρ₁ ^ (-γ) < (p₁ * P) * (ρ₁ * R) ^ (-γ)
  rw [Real.mul_rpow hρ₁.le hR_pos.le,
    show (p₁ * P) * (ρ₁ ^ (-γ) * R ^ (-γ)) = (p₁ * ρ₁ ^ (-γ)) * (P * R ^ (-γ)) by ring]
  exact lt_mul_of_one_lt_right hS₁_pos hgt_one

/-- Section 6.3 quiescent upstream air state ($\gamma = 7/5$, $\rho_1 = 7/5$, $p_1 = 1$, $c_1 = 1$,
`ms.tex` line 1445). -/
def shockCylinderUpstream : Fin 4 → ℝ :=
  normalShockUpstreamState (7 / 5) (7 / 5) 1

/-- Section 6.3 post-shock air state for shock Mach number $M_s = 13/10$ (`ms.tex` line 1444). -/
def shockCylinderPost : Fin 4 → ℝ :=
  normalShockPostState (7 / 5) (7 / 5) 1 (13 / 10)

theorem shockCylinderUpstream_def :
    shockCylinderUpstream = normalShockUpstreamState (7 / 5) (7 / 5) 1 := rfl

theorem shockCylinderPost_def :
    shockCylinderPost = normalShockPostState (7 / 5) (7 / 5) 1 (13 / 10) := rfl

/-- `shockCylinderUpstream` is physically admissible for air ($\gamma = 7/5$). -/
theorem isPhysical_shockCylinderUpstream : IsPhysical (7 / 5) shockCylinderUpstream :=
  isPhysical_normalShockUpstreamState (by norm_num) (by norm_num) one_pos

/-- `shockCylinderPost` is physically admissible for air ($\gamma = 7/5$). -/
theorem isPhysical_shockCylinderPost : IsPhysical (7 / 5) shockCylinderPost :=
  isPhysical_normalShockPostState (by norm_num) (by norm_num) one_pos (by norm_num)

/-- Exact unit upstream sound speed $c_1 = 1$ of `shockCylinderUpstream`. -/
@[simp, grind =] theorem soundSpeed_shockCylinderUpstream :
    soundSpeed (7 / 5) shockCylinderUpstream = 1 := by
  rw [shockCylinderUpstream_def, soundSpeed_normalShockUpstreamState (by norm_num) (by norm_num)]
  norm_num

/-- Exact 2D Rankine–Hugoniot jump across the Section 6.3 $M_s = 13/10$ air shock:
$\mathcal{F}(U_2)\cdot\mathbf{e}_x - \mathcal{F}(U_1)\cdot\mathbf{e}_x =
\frac{13}{10}(U_2 - U_1)$. -/
theorem shockCylinder_rankineHugoniot_jump :
    let ex : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    normalFlux (7 / 5) shockCylinderPost ex - normalFlux (7 / 5) shockCylinderUpstream ex =
      (13 / 10 : ℝ) • (shockCylinderPost - shockCylinderUpstream) := by
  intro ex
  have h := normalShock_rankineHugoniot_jump (γ := 7 / 5) (ρ₁ := 7 / 5) (p₁ := 1) (Ms := 13 / 10)
    (by norm_num) (by norm_num) one_pos (by norm_num)
  dsimp only at h
  rw [← shockCylinderUpstream_def, ← shockCylinderPost_def, soundSpeed_shockCylinderUpstream,
    mul_one] at h
  exact h

/-- Strict physical entropy increase $S(U_1) < S(U_2)$ across the Section 6.3 $M_s = 13/10$ shock.
-/
theorem entropy_shockCylinderUpstream_lt_post :
    entropy (7 / 5) shockCylinderUpstream < entropy (7 / 5) shockCylinderPost :=
  entropy_normalShockUpstreamState_lt_postState (by norm_num) (by norm_num) one_pos (by norm_num)

/-- On the Section 6.3 circular cylinder $\|x\| = 1/2$ (`ms.tex` line 1443), the signed level-set
curvature of `EuclideanGeometry.sphereSignedDist (1 / 2)` equals $-2$. -/
theorem shockCylinder_levelSetCurvature {x : EuclideanSpace ℝ (Fin 2)} (hx : ‖x‖ = 1 / 2) :
    levelSetCurvature (levelSetNormal (EuclideanGeometry.sphereSignedDist (1 / 2)))
      (levelSetTangent (EuclideanGeometry.sphereSignedDist (1 / 2))) x = -2 := by
  rw [sphereSignedDist_levelSetCurvature (by norm_num : (0 : ℝ) < 1 / 2) hx]; norm_num

/-- Every point on the Section 6.3 cylinder $\|x\| = 1/2$ lies strictly inside the computational
domain $[-2, 6] \times [-3, 3]$ (`ms.tex` lines 1435 and 1441–1443). -/
theorem shockCylinder_mem_computationalDomain {x : EuclideanSpace ℝ (Fin 2)} (hx : ‖x‖ = 1 / 2) :
    x 0 ∈ Set.Ioo (-2 : ℝ) 6 ∧ x 1 ∈ Set.Ioo (-3 : ℝ) 3 := by
  have h0 := abs_le.mp ((abs_coord_le_norm x 0).trans hx.le)
  have h1 := abs_le.mp ((abs_coord_le_norm x 1).trans hx.le)
  exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

end ShockCylinder

end Papers.arxiv_2312_07170
