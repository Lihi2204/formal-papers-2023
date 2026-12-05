module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Khemraj Shukla, Vivek Oommen, Ahmad Peyvan, Michael Penwarden, Luis Bravo, Anindya Ghoshal,
Robert M. Kirby, and George Em Karniadakis, "Deep neural operators can serve as accurate surrogates
for shape optimization: A case study for airfoils", arXiv:2302.00807 (v1),
https://arxiv.org/abs/2302.00807v1. Original paper copyright (c) 2023 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2302_00807.Defs
public import Papers.arxiv_2302_00807.Geometry
public import Papers.arxiv_2302_00807.DeepONetSurrogate
public import PaperLib.Analysis.PDE.CompressibleNavierStokes.PlanarSystem
public import PaperLib.NumericalAnalysis.Quadrature.PlanarSurfacePanel
public import PaperLib.NumericalAnalysis.FiniteDifference.OneSidedDifference
public import Mathlib.Analysis.Asymptotics.Defs

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Surface Force Integration, Wall Shear Stress Methods, and Airfoil Shape Optimization

Formalization of surface aerodynamic force discretization, finite-difference (A) and
automatic-differentiation (B) wall shear stress evaluation, DeepONet-coupled shape optimization,
the iterative Dakota EGO loop, $10 \times 10$ grid search, and cross-optimizer benchmarks from
Shukla, Oommen, Peyvan, Penwarden, Bravo, Ghoshal, Kirby, and Karniadakis, *Deep neural operators
can serve as accurate surrogates for shape optimization: A case study for airfoils*
(`arXiv:2302.00807v1`, §2.2.3, §3.2, and Appendix A.2) in `namespace Papers.arxiv_2302_00807`.

## Source correspondence

`methodology.tex` (§2.2.3, lines 128–156, , , ,
, , ), `results.tex` (§3.2, lines 52–143,
, , ), and `appendix.tex`
(Appendix A.2, lines 99–121, , ).

## Formalization Notes

* `methodology.tex:133-134` (`\eqref{eq:lift}`–`\eqref{eq:drag}`): swaps $L, D$ axes and uses
  $+p\,\overrightarrow{n}$; `discreteDrag`/`discreteLift` use streamwise $F_x$, cross-stream $F_y$,
  and inward pressure traction $-p\,\overrightarrow{n}$.
* `methodology.tex:132,137-148` (`\eqref{eq:wss}`, `\eqref{eq:fd}`, `\eqref{eq:ad}`):
  `\eqref{eq:ad}` computes $\partial U_t / \partial n$ rather than $\partial \|\mathbf{u}\|_2 /
  \partial n$ or full Newtonian shear $\partial U_t / \partial n + \partial U_n / \partial t$.
* `results.tex:62,98`: prints $[p_{\min}, m_{\max}]$ and $(m_*, p_*) = (0.2, 0.067)$ outside
  $[0.2, 0.5] \times [0, 0.09]$.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2302_00807

open Filter Topology CompressibleNavierStokes Quadrature NumericalAnalysis
open scoped Asymptotics InnerProductSpace Matrix

/-! ### 1. Airfoil Surface Frames and Discrete NACA Chord Panels -/

section SurfaceGeometry

/-- Downstream unit tangent vector $(\cos\theta, \sin\theta)$ along a camber or surface element
inclined at angle $\theta$. -/
def camberUnitTangent (θ : ℝ) : EuclideanSpace ℝ (Fin 2) := unitTangent2D θ
theorem camberUnitTangent_def (θ : ℝ) : camberUnitTangent θ = unitTangent2D θ := rfl
@[simp, grind =] theorem camberUnitTangent_zero (θ : ℝ) :
    camberUnitTangent θ 0 = Real.cos θ := unitTangent2D_zero θ
@[simp, grind =] theorem camberUnitTangent_one (θ : ℝ) :
    camberUnitTangent θ 1 = Real.sin θ := unitTangent2D_one θ

/-- Upward/outward unit normal vector $(-\sin\theta, \cos\theta)$ obtained by rotating
`camberUnitTangent θ` counterclockwise by $\pi/2$. -/
def upperUnitNormal (θ : ℝ) : EuclideanSpace ℝ (Fin 2) := leftUnitNormal2D θ
theorem upperUnitNormal_def (θ : ℝ) : upperUnitNormal θ = leftUnitNormal2D θ := rfl
@[simp, grind =] theorem upperUnitNormal_zero (θ : ℝ) :
    upperUnitNormal θ 0 = -Real.sin θ := leftUnitNormal2D_zero θ
@[simp, grind =] theorem upperUnitNormal_one (θ : ℝ) :
    upperUnitNormal θ 1 = Real.cos θ := leftUnitNormal2D_one θ

/-- Downward/outward unit normal vector $(\sin\theta, -\cos\theta)$ for the lower airfoil surface.
-/
def lowerUnitNormal (θ : ℝ) : EuclideanSpace ℝ (Fin 2) := rightUnitNormal2D θ
theorem lowerUnitNormal_def (θ : ℝ) : lowerUnitNormal θ = rightUnitNormal2D θ := rfl
@[simp, grind =] theorem lowerUnitNormal_zero (θ : ℝ) :
    lowerUnitNormal θ 0 = Real.sin θ := rightUnitNormal2D_zero θ
@[simp, grind =] theorem lowerUnitNormal_one (θ : ℝ) :
    lowerUnitNormal θ 1 = -Real.cos θ := rightUnitNormal2D_one θ

@[simp] theorem norm_camberUnitTangent (θ : ℝ) : ‖camberUnitTangent θ‖ = 1 :=
  norm_unitTangent2D θ
@[simp] theorem norm_upperUnitNormal (θ : ℝ) : ‖upperUnitNormal θ‖ = 1 :=
  norm_leftUnitNormal2D θ
@[simp] theorem norm_lowerUnitNormal (θ : ℝ) : ‖lowerUnitNormal θ‖ = 1 :=
  norm_rightUnitNormal2D θ
@[simp] theorem inner_camberUnitTangent_upperUnitNormal (θ : ℝ) :
    inner ℝ (camberUnitTangent θ) (upperUnitNormal θ) = 0 :=
  inner_unitTangent2D_leftUnitNormal2D θ
@[simp] theorem inner_camberUnitTangent_lowerUnitNormal (θ : ℝ) :
    inner ℝ (camberUnitTangent θ) (lowerUnitNormal θ) = 0 :=
  inner_unitTangent2D_rightUnitNormal2D θ

/-- Exact geometric decomposition of `nacaUpper A x` into the mean camber point plus
`nacaThickness A.thickness x • upperUnitNormal θ`. -/
theorem nacaUpper_eq_camber_add_normal (A : NacaAirfoilSpec) (x : ℝ) :
    nacaUpper A x =
      !₂[x, nacaCamber A.maxCamber A.camberPos x] +
        nacaThickness A.thickness x •
          upperUnitNormal (nacaCamberAngle A.maxCamber A.camberPos x) := by
  ext i; fin_cases i <;> simp [sub_eq_add_neg]

/-- Exact geometric decomposition of `nacaLower A x` into the mean camber point plus
`nacaThickness A.thickness x • lowerUnitNormal θ`. -/
theorem nacaLower_eq_camber_sub_normal (A : NacaAirfoilSpec) (x : ℝ) :
    nacaLower A x =
      !₂[x, nacaCamber A.maxCamber A.camberPos x] +
        nacaThickness A.thickness x •
          lowerUnitNormal (nacaCamberAngle A.maxCamber A.camberPos x) := by
  ext i; fin_cases i <;> simp [sub_eq_add_neg]

private lemma nacaThickness_one_sin_abs_le {A : NacaAirfoilSpec} (hA : NacaAdmissible A)
    (θ : ℝ) : |(21 / 2000 : ℝ) * A.thickness * Real.sin θ| ≤ (21 / 2000 : ℝ) * A.thickness := by
  have hyt0 : 0 ≤ (21 / 2000 : ℝ) * A.thickness := mul_nonneg (by norm_num) hA.1.le
  rw [abs_mul, abs_of_nonneg hyt0]
  exact mul_le_of_le_one_right hyt0 (Real.abs_sin_le_one θ)

private lemma nacaUpper_last_sub_zero_pos {A : NacaAirfoilSpec} (hA : NacaAdmissible A)
    (ht1 : A.thickness ≤ 1) :
    0 < nacaUpper A (cosineSpacing ⟨99, by decide⟩) 0 - nacaUpper A (cosineSpacing 0) 0 := by
  rw [cosineSpacing_zero, cosineSpacing_last, nacaUpper_zero (hA.2.2.imp_right And.left),
    PiLp.zero_apply, nacaUpper_apply_zero, nacaThickness_one, sub_zero]
  have hle := (abs_le.mp (nacaThickness_one_sin_abs_le hA
    (nacaCamberAngle A.maxCamber A.camberPos 1))).2
  linarith

/-- Non-coincidence of trailing-edge and leading-edge upper-surface points for admissible
NACA 4-digit airfoils with `A.thickness ≤ 1`. -/
theorem nacaUpper_last_ne_zero {A : NacaAirfoilSpec} (hA : NacaAdmissible A)
    (ht1 : A.thickness ≤ 1) :
    nacaUpper A (cosineSpacing ⟨99, by decide⟩) ≠ nacaUpper A (cosineSpacing 0) := by
  have hpos := nacaUpper_last_sub_zero_pos hA ht1
  intro h; rw [h, sub_self] at hpos; exact lt_irrefl 0 hpos

private lemma nacaLower_zero_sub_last_neg {A : NacaAirfoilSpec} (hA : NacaAdmissible A)
    (ht1 : A.thickness ≤ 1) :
    nacaLower A (cosineSpacing 0) 0 - nacaLower A (cosineSpacing ⟨99, by decide⟩) 0 < 0 := by
  rw [cosineSpacing_zero, cosineSpacing_last, nacaLower_zero (hA.2.2.imp_right And.left),
    PiLp.zero_apply, nacaLower_apply_zero, nacaThickness_one, zero_sub]
  have hlo := (abs_le.mp (nacaThickness_one_sin_abs_le hA
    (nacaCamberAngle A.maxCamber A.camberPos 1))).1
  linarith

/-- Non-coincidence of leading-edge and trailing-edge lower-surface points for admissible
NACA 4-digit airfoils with `A.thickness ≤ 1`. -/
theorem nacaLower_zero_ne_last {A : NacaAirfoilSpec} (hA : NacaAdmissible A)
    (ht1 : A.thickness ≤ 1) :
    nacaLower A (cosineSpacing 0) ≠ nacaLower A (cosineSpacing ⟨99, by decide⟩) := by
  have hneg := nacaLower_zero_sub_last_neg hA ht1
  intro h; rw [h, sub_self] at hneg; exact lt_irrefl 0 hneg

/-- Non-degenerate chordwise `Quadrature.SurfacePanel` connecting trailing edge to leading edge on
the upper surface of any admissible NACA 4-digit airfoil with `A.thickness ≤ 1`, oriented so its
outward right-hand normal points upward (`0 < normal 1`). -/
def nacaUpperChordPanel (A : NacaAirfoilSpec) (hA : NacaAdmissible A)
    (ht1 : A.thickness ≤ 1) : SurfacePanel :=
  segmentPanel (nacaUpper A (cosineSpacing ⟨99, by decide⟩)) (nacaUpper A (cosineSpacing 0))
    (nacaUpper_last_ne_zero hA ht1)

/-- Non-degenerate chordwise `Quadrature.SurfacePanel` connecting leading edge to trailing edge on
the lower surface of any admissible NACA 4-digit airfoil with `A.thickness ≤ 1`, oriented so its
outward right-hand normal points downward (`normal 1 < 0`). -/
def nacaLowerChordPanel (A : NacaAirfoilSpec) (hA : NacaAdmissible A)
    (ht1 : A.thickness ≤ 1) : SurfacePanel :=
  segmentPanel (nacaLower A (cosineSpacing 0)) (nacaLower A (cosineSpacing ⟨99, by decide⟩))
    (nacaLower_zero_ne_last hA ht1)

/-- Outward normal sign theorem for `nacaUpperChordPanel`: its right-hand unit normal has
strictly positive $y$-component. -/
theorem nacaUpperChordPanel_normal_one_pos {A : NacaAirfoilSpec} (hA : NacaAdmissible A)
    (ht1 : A.thickness ≤ 1) : 0 < (nacaUpperChordPanel A hA ht1).normal 1 := by
  have hds : 0 < (nacaUpperChordPanel A hA ht1).ds := by
    rw [nacaUpperChordPanel, segmentPanel_ds]
    exact norm_pos_iff.mpr (sub_ne_zero.mpr (nacaUpper_last_ne_zero hA ht1).symm)
  have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1)
    (segmentPanel_ds_smul_normal _ _ (nacaUpper_last_ne_zero hA ht1))
  change (nacaUpperChordPanel A hA ht1).ds * (nacaUpperChordPanel A hA ht1).normal 1 =
    nacaUpper A (cosineSpacing ⟨99, by decide⟩) 0 - nacaUpper A (cosineSpacing 0) 0 at h1
  exact pos_of_mul_pos_right (h1 ▸ nacaUpper_last_sub_zero_pos hA ht1) hds.le

/-- Outward normal sign theorem for `nacaLowerChordPanel`: its right-hand unit normal has
strictly negative $y$-component. -/
theorem nacaLowerChordPanel_normal_one_neg {A : NacaAirfoilSpec} (hA : NacaAdmissible A)
    (ht1 : A.thickness ≤ 1) : (nacaLowerChordPanel A hA ht1).normal 1 < 0 := by
  have hds : 0 < (nacaLowerChordPanel A hA ht1).ds := by
    rw [nacaLowerChordPanel, segmentPanel_ds]
    exact norm_pos_iff.mpr (sub_ne_zero.mpr (nacaLower_zero_ne_last hA ht1).symm)
  have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1)
    (segmentPanel_ds_smul_normal _ _ (nacaLower_zero_ne_last hA ht1))
  change (nacaLowerChordPanel A hA ht1).ds * (nacaLowerChordPanel A hA ht1).normal 1 =
    nacaLower A (cosineSpacing 0) 0 - nacaLower A (cosineSpacing ⟨99, by decide⟩) 0 at h1
  exact neg_of_mul_neg_right (h1 ▸ nacaLower_zero_sub_last_neg hA ht1) hds.le

end SurfaceGeometry

/-! ### 2. Wall Shear Stress via Forward Finite Differences (A) and Automatic Differentiation (B) -/

section WallShearStress

/-- Definitional characterization of `wallFDStep` (`0.001`). -/
theorem wallFDStep_def : wallFDStep = 0.001 := rfl

/-- Strict positivity of `wallFDStep`. -/
theorem wallFDStep_pos : 0 < wallFDStep := by rw [wallFDStep_def]; norm_num

/-- Second-order one-sided forward finite-difference operator
$D^+_{2, h} f(x) = \frac{-f(x + 2h) + 4 f(x + h) - 3 f(x)}{2h}$ built over
`NumericalAnalysis.forwardSecondOrderDiff`. -/
def forwardDiff2 (f : ℝ → ℝ) (x h : ℝ) : ℝ := NumericalAnalysis.forwardSecondOrderDiff h f x
theorem forwardDiff2_def (f : ℝ → ℝ) (x h : ℝ) :
    forwardDiff2 f x h = NumericalAnalysis.forwardSecondOrderDiff h f x := rfl

@[simp] theorem forwardDiff2_const (c x h : ℝ) : forwardDiff2 (fun _ ↦ c) x h = 0 :=
  forwardSecondOrderDiff_const h c x

theorem forwardDiff2_add (f g : ℝ → ℝ) (x h : ℝ) :
    forwardDiff2 (fun t ↦ f t + g t) x h = forwardDiff2 f x h + forwardDiff2 g x h :=
  forwardSecondOrderDiff_add h f g x

theorem forwardDiff2_smul (c : ℝ) (f : ℝ → ℝ) (x h : ℝ) :
    forwardDiff2 (fun t ↦ c * f t) x h = c * forwardDiff2 f x h :=
  forwardSecondOrderDiff_smul h c f x

/-- Exactness of `forwardDiff2` on all quadratic polynomials `t ↦ a * t ^ 2 + b * t + c` for
every nonzero step `h ≠ 0`. -/
theorem forwardDiff2_quadratic (a b c x : ℝ) {h : ℝ} (hh : h ≠ 0) :
    forwardDiff2 (fun t ↦ a * t ^ 2 + b * t + c) x h = 2 * a * x + b := by
  have hfun : (fun t : ℝ ↦ a * t ^ 2 + b * t + c) = fun t : ℝ ↦ c + b * t + a * t ^ 2 := by
    ext t; ring
  rw [forwardDiff2_def, hfun, forwardSecondOrderDiff_quadratic_real hh]; ring

/-- Sharp leading truncation error of `forwardDiff2` on `t ↦ t ^ 3`: for all `x` and `h ≠ 0`,
`forwardDiff2 (fun t ↦ t ^ 3) x h - 3 * x ^ 2 = -2 * h ^ 2`. -/
theorem forwardDiff2_cube_error (x : ℝ) {h : ℝ} (hh : h ≠ 0) :
    forwardDiff2 (fun t ↦ t ^ 3) x h - 3 * x ^ 2 = -2 * h ^ 2 := by
  rw [forwardDiff2_def, ← zero_add x, ← forwardSecondOrderDiff_shift h x (fun t : ℝ ↦ t ^ 3) 0]
  have hdecomp : (fun t : ℝ ↦ (t + x) ^ 3) =
      fun t : ℝ ↦ (x ^ 3 + (3 * x ^ 2) * t + (3 * x) * t ^ 2) + t ^ 3 := by ext t; ring
  have hcube := (forwardSecondOrderDiff_cube_zero hh).1
  have hderiv : deriv (fun t : ℝ ↦ t ^ 3) 0 = 0 := by
    have hd : HasDerivAt (fun t : ℝ ↦ t ^ 3) (3 * (0 : ℝ) ^ 2) 0 := by
      simpa only [Nat.cast_ofNat] using hasDerivAt_pow 3 (0 : ℝ)
    simp [hd.deriv]
  rw [hdecomp, forwardSecondOrderDiff_add, forwardSecondOrderDiff_quadratic_real hh]; linarith

/-- Second-order $\mathcal{O}(h^2)$ consistency of `forwardDiff2`: for any $C^3$ function `f` and
point `x : ℝ`, `forwardDiff2 f x h - deriv f x = O(h ^ 2)` as `h → 0` (`h ≠ 0`). -/
theorem forwardDiff2_sub_deriv_isBigO {f : ℝ → ℝ} (hf : ContDiff ℝ 3 f) (x : ℝ) :
    (fun h : ℝ ↦ forwardDiff2 f x h - deriv f x) =O[𝓝[≠] 0] (fun h ↦ h ^ 2) :=
  forwardSecondOrderDiff_sub_deriv_isBigO_nhdsNE hf.contDiffAt

/-- Approach (A) second-order forward finite-difference normal derivative of flow speed
$U(x, y) = \sqrt{u(x, y)^2 + v(x, y)^2}$ along unit normal `n` with spacing `h`. -/
def wallSpeedNormalFD (u v : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x n : EuclideanSpace ℝ (Fin 2)) (h : ℝ) : ℝ :=
  forwardDiff2 (fun s ↦ Real.sqrt (u (x + s • n) ^ 2 + v (x + s • n) ^ 2)) 0 h
theorem wallSpeedNormalFD_def (u v : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x n : EuclideanSpace ℝ (Fin 2)) (h : ℝ) :
    wallSpeedNormalFD u v x n h =
      forwardDiff2 (fun s ↦ Real.sqrt (u (x + s • n) ^ 2 + v (x + s • n) ^ 2)) 0 h := rfl

/-- Approach (B) automatic-differentiation normal gradient of tangential velocity:
$(v_y - u_x)\sin\theta\cos\theta - v_x \sin^2\theta + u_y \cos^2\theta$. -/
def adTangentialNormalDeriv (ux uy vx vy θ : ℝ) : ℝ :=
  (vy - ux) * Real.sin θ * Real.cos θ - vx * Real.sin θ ^ 2 + uy * Real.cos θ ^ 2
theorem adTangentialNormalDeriv_def (ux uy vx vy θ : ℝ) :
    adTangentialNormalDeriv ux uy vx vy θ =
      (vy - ux) * Real.sin θ * Real.cos θ - vx * Real.sin θ ^ 2 + uy * Real.cos θ ^ 2 := rfl

/-- Complementary tangential derivative $\partial U_n / \partial t$ of normal velocity along the
wall: $(v_y - u_x)\sin\theta\cos\theta + v_x \cos^2\theta - u_y \sin^2\theta$. -/
def adNormalTangentialDeriv (ux uy vx vy θ : ℝ) : ℝ :=
  (vy - ux) * Real.sin θ * Real.cos θ + vx * Real.cos θ ^ 2 - uy * Real.sin θ ^ 2
theorem adNormalTangentialDeriv_def (ux uy vx vy θ : ℝ) :
    adNormalTangentialDeriv ux uy vx vy θ =
      (vy - ux) * Real.sin θ * Real.cos θ + vx * Real.cos θ ^ 2 - uy * Real.sin θ ^ 2 := rfl

private lemma fderiv_apply_fin2 (f : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x v : EuclideanSpace ℝ (Fin 2)) :
    fderiv ℝ f x v = fderiv ℝ f x !₂[1, 0] * v 0 + fderiv ℝ f x !₂[0, 1] * v 1 := by
  have hv : v = v 0 • (!₂[1, 0] : EuclideanSpace ℝ (Fin 2)) +
      v 1 • (!₂[0, 1] : EuclideanSpace ℝ (Fin 2)) := by ext i; fin_cases i <;> simp
  conv_lhs => rw [hv]
  rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]; ring

/-- Exact directional-derivative identity for Approach (B): for any differentiable velocity field
`(u, v)` at `x`, `adTangentialNormalDeriv ux uy vx vy θ` equals the normal directional derivative
`fderiv ℝ (fun y ↦ u y * cos θ + v y * sin θ) x (upperUnitNormal θ)`. -/
theorem adTangentialNormalDeriv_eq_directional
    {u v : EuclideanSpace ℝ (Fin 2) → ℝ} {x : EuclideanSpace ℝ (Fin 2)}
    (hu : DifferentiableAt ℝ u x) (hv : DifferentiableAt ℝ v x) (θ : ℝ) :
    fderiv ℝ (fun y ↦ u y * Real.cos θ + v y * Real.sin θ) x (upperUnitNormal θ) =
      adTangentialNormalDeriv
        (fderiv ℝ u x !₂[1, 0]) (fderiv ℝ u x !₂[0, 1])
        (fderiv ℝ v x !₂[1, 0]) (fderiv ℝ v x !₂[0, 1]) θ := by
  have hcomb : fderiv ℝ (fun y ↦ u y * Real.cos θ + v y * Real.sin θ) x =
      Real.cos θ • fderiv ℝ u x + Real.sin θ • fderiv ℝ v x := by
    rw [show (fun y ↦ u y * Real.cos θ + v y * Real.sin θ) =
        (fun y ↦ u y * Real.cos θ) + (fun y ↦ v y * Real.sin θ) from rfl,
      fderiv_add (hu.mul_const _) (hv.mul_const _), fderiv_mul_const hu, fderiv_mul_const hv]
  rw [hcomb, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
    fderiv_apply_fin2 u x (upperUnitNormal θ), fderiv_apply_fin2 v x (upperUnitNormal θ),
    upperUnitNormal_zero, upperUnitNormal_one, adTangentialNormalDeriv_def]; ring

private lemma dxSpatial_eq_fderiv {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    {x : EuclideanSpace ℝ (Fin 2)} (hf : DifferentiableAt ℝ f x) :
    dxSpatial f x = fderiv ℝ f x !₂[1, 0] := by
  rw [dxSpatial_def]; let e₀ : EuclideanSpace ℝ (Fin 2) := !₂[1, 0]
  have hfun : (fun s ↦ f (WithLp.toLp 2 ![s, x 1])) = fun s ↦ f (x + (s - x 0) • e₀) := by
    ext s; congr 1; ext i; fin_cases i <;> simp [e₀]
  have hg : HasDerivAt (fun s : ℝ ↦ x + (s - x 0) • e₀) e₀ (x 0) := by
    simpa using ((hasDerivAt_id (x 0)).sub_const (x 0)).smul_const e₀ |>.const_add x
  rw [hfun]; exact ((by simpa using hf.hasFDerivAt :
    HasFDerivAt f (fderiv ℝ f x) (x + (x 0 - x 0) • e₀)).comp_hasDerivAt (x 0) hg).deriv

private lemma dySpatial_eq_fderiv {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    {x : EuclideanSpace ℝ (Fin 2)} (hf : DifferentiableAt ℝ f x) :
    dySpatial f x = fderiv ℝ f x !₂[0, 1] := by
  rw [dySpatial_def]; let e₁ : EuclideanSpace ℝ (Fin 2) := !₂[0, 1]
  have hfun : (fun s ↦ f (WithLp.toLp 2 ![x 0, s])) = fun s ↦ f (x + (s - x 1) • e₁) := by
    ext s; congr 1; ext i; fin_cases i <;> simp [e₁]
  have hg : HasDerivAt (fun s : ℝ ↦ x + (s - x 1) • e₁) e₁ (x 1) := by
    simpa using ((hasDerivAt_id (x 1)).sub_const (x 1)).smul_const e₁ |>.const_add x
  rw [hfun]; exact ((by simpa using hf.hasFDerivAt :
    HasFDerivAt f (fderiv ℝ f x) (x + (x 1 - x 1) • e₁)).comp_hasDerivAt (x 1) hg).deriv

/-- Spatial-derivative equivalence for Approach (B) on differentiable planar velocity fields. -/
theorem adTangentialNormalDeriv_eq_spatial
    {u v : EuclideanSpace ℝ (Fin 2) → ℝ} {x : EuclideanSpace ℝ (Fin 2)}
    (hu : DifferentiableAt ℝ u x) (hv : DifferentiableAt ℝ v x) (θ : ℝ) :
    adTangentialNormalDeriv (dxSpatial u x) (dySpatial u x) (dxSpatial v x) (dySpatial v x) θ =
      fderiv ℝ (fun y ↦ u y * Real.cos θ + v y * Real.sin θ) x (upperUnitNormal θ) := by
  rw [dxSpatial_eq_fderiv hu, dySpatial_eq_fderiv hu, dxSpatial_eq_fderiv hv,
    dySpatial_eq_fderiv hv, adTangentialNormalDeriv_eq_directional hu hv θ]

/-- Cauchy Newtonian wall shear stress identity: the physical tangential traction
$\overrightarrow{t}^T \boldsymbol{\tau} \overrightarrow{n}$ computed from `viscousStressMat`
equals $\mu \bigl(\partial U_t / \partial n + \partial U_n / \partial t\bigr)$. -/
theorem newtonianWallShear_eq_viscousStressMat (μ ux uy vx vy θ : ℝ) :
    let τ := viscousStressMat μ ux uy vx vy
    let t : Fin 2 → ℝ := ![Real.cos θ, Real.sin θ]
    let n : Fin 2 → ℝ := ![-Real.sin θ, Real.cos θ]
    dotProduct t (τ *ᵥ n) =
      μ * (adTangentialNormalDeriv ux uy vx vy θ + adNormalTangentialDeriv ux uy vx vy θ) := by
  intro τ t n
  rw [dotProduct, Fin.sum_univ_two]
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, τ, t, n]
  rw [viscousStressMat_zero_zero, viscousStressMat_zero_one, viscousStressMat_one_zero,
    viscousStressMat_one_one, viscousTauXX_def, viscousTauYY_def, viscousTauXY_def,
    adTangentialNormalDeriv_def, adNormalTangentialDeriv_def]; ring

/-- When the tangential derivative of normal velocity vanishes along the wall
(`adNormalTangentialDeriv ux uy vx vy θ = 0`, e.g., under exact no-slip), Cauchy's Newtonian
tangential wall shear stress reduces identically to $\mu \cdot \mathrm{adTangentialNormalDeriv}$.
-/
theorem newtonianWallShear_eq_of_zero_normalGrad (μ ux uy vx vy θ : ℝ)
    (hnorm : adNormalTangentialDeriv ux uy vx vy θ = 0) :
    let τ := viscousStressMat μ ux uy vx vy
    let t : Fin 2 → ℝ := ![Real.cos θ, Real.sin θ]
    let n : Fin 2 → ℝ := ![-Real.sin θ, Real.cos θ]
    dotProduct t (τ *ᵥ n) = μ * adTangentialNormalDeriv ux uy vx vy θ := by
  dsimp only; rw [newtonianWallShear_eq_viscousStressMat, hnorm, add_zero]

/-- Smoothness guarantee for Approach (B) on `Real.tanh`-activated `FourFieldDeepONet`
surrogates: all four predicted fields `(p, u, v, ρ)` are $C^\infty$ and satisfy the exact
directional-derivative identity for `adTangentialNormalDeriv` at every spatial point `x`. -/
theorem deeponet_adTangentialNormalDeriv_smooth {branchInDim latentDim : ℕ}
    (M : FourFieldDeepONet branchInDim latentDim)
    (ξ : Fin branchInDim → ℝ) (x : EuclideanSpace ℝ (Fin 2)) (θ : ℝ) :
    let uPred := M.evalXVel ξ
    let vPred := M.evalYVel ξ
    ContDiff ℝ (⊤ : WithTop ℕ∞) (M.evalPressure ξ) ∧
    ContDiff ℝ (⊤ : WithTop ℕ∞) uPred ∧
    ContDiff ℝ (⊤ : WithTop ℕ∞) vPred ∧
    ContDiff ℝ (⊤ : WithTop ℕ∞) (M.evalDensity ξ) ∧
    adTangentialNormalDeriv (dxSpatial uPred x) (dySpatial uPred x)
        (dxSpatial vPred x) (dySpatial vPred x) θ =
      fderiv ℝ (fun y ↦ uPred y * Real.cos θ + vPred y * Real.sin θ) x (upperUnitNormal θ) := by
  obtain ⟨hcp, hcu, hcv, hcρ, _⟩ := contDiff_fourField_tanh M ξ
  exact ⟨hcp, hcu, hcv, hcρ, adTangentialNormalDeriv_eq_spatial
    (hcu.differentiable (by simp)).differentiableAt
    (hcv.differentiable (by simp)).differentiableAt θ⟩

end WallShearStress

/-! ### 3. Discrete Lift and Drag Integration and DeepONet Aerodynamic Evaluators -/

section DiscreteForces

/-- Repaired discrete aerodynamic surface force vector built over `Quadrature.boundaryForce`:
$\mathbf{F} = \sum_k (-p_k \overrightarrow{n}_k + \tau_{w,k} \overrightarrow{t}_k)\,dS_k$. -/
def discreteAeroForce {N : ℕ} (panels : Fin N → SurfacePanel)
    (pField tauWField : Fin N → ℝ) : EuclideanSpace ℝ (Fin 2) :=
  boundaryForce panels pField tauWField
theorem discreteAeroForce_def {N : ℕ} (panels : Fin N → SurfacePanel)
    (pField tauWField : Fin N → ℝ) :
    discreteAeroForce panels pField tauWField = boundaryForce panels pField tauWField := rfl

/-- Discrete aerodynamic drag $D = F_x$ (streamwise force component along $+x$). -/
def discreteDrag {N : ℕ} (panels : Fin N → SurfacePanel)
    (pField tauWField : Fin N → ℝ) : ℝ :=
  boundaryDrag panels pField tauWField
theorem discreteDrag_def {N : ℕ} (panels : Fin N → SurfacePanel)
    (pField tauWField : Fin N → ℝ) :
    discreteDrag panels pField tauWField = boundaryDrag panels pField tauWField := rfl

/-- Discrete aerodynamic lift $L = F_y$ (cross-stream force component along $+y$). -/
def discreteLift {N : ℕ} (panels : Fin N → SurfacePanel)
    (pField tauWField : Fin N → ℝ) : ℝ :=
  boundaryLift panels pField tauWField
theorem discreteLift_def {N : ℕ} (panels : Fin N → SurfacePanel)
    (pField tauWField : Fin N → ℝ) :
    discreteLift panels pField tauWField = boundaryLift panels pField tauWField := rfl

/-- Bundled discrete aerodynamic force coefficients $(D, L)$ returned as `AerodynamicCoeffs`. -/
def discreteAeroCoeffs {N : ℕ} (panels : Fin N → SurfacePanel)
    (pField tauWField : Fin N → ℝ) : AerodynamicCoeffs :=
  ⟨discreteDrag panels pField tauWField, discreteLift panels pField tauWField⟩
theorem discreteAeroCoeffs_def {N : ℕ} (panels : Fin N → SurfacePanel)
    (pField tauWField : Fin N → ℝ) :
    discreteAeroCoeffs panels pField tauWField =
      ⟨discreteDrag panels pField tauWField, discreteLift panels pField tauWField⟩ := rfl

/-- Closed-contour hydrostatic pressure conservation: for any closed polygon `pts` and any
uniform pressure `p₀ : ℝ` with zero wall shear stress, the net discrete aerodynamic force vanishes
identically (`discreteAeroForce = 0`, `discreteDrag = 0`, `discreteLift = 0`). -/
theorem discreteAeroForce_uniform_pressure_eq_zero {N : ℕ}
    (pts : Fin (N + 1) → EuclideanSpace ℝ (Fin 2))
    (hne : ∀ k : Fin (N + 1), pts k ≠ pts (cyclicNext N k)) (p₀ : ℝ) :
    let panels := closedPolygonPanels pts hne
    discreteAeroForce panels (fun _ ↦ p₀) (fun _ ↦ 0) = 0 ∧
      discreteDrag panels (fun _ ↦ p₀) (fun _ ↦ 0) = 0 ∧
      discreteLift panels (fun _ ↦ p₀) (fun _ ↦ 0) = 0 :=
  boundaryForce_uniform_pressure_eq_zero pts hne p₀

/-- Symmetric airfoil zero-lift theorem: for paired upper and lower panels with mirror-reflected
$y$-normals, $y$-tangents, and equal panel lengths, symmetric pressure and wall shear stress yield
exact zero net lift (`discreteLift = 0`). -/
theorem discreteLift_symm_paired_eq_zero {M : ℕ}
    (upper lower : Fin M → SurfacePanel)
    (hds : ∀ k, (lower k).ds = (upper k).ds)
    (hnorm : ∀ k, (lower k).normal 1 = -(upper k).normal 1)
    (htang : ∀ k, (lower k).tangent 1 = -(upper k).tangent 1)
    (pField tauWField : Fin M → ℝ) :
    discreteLift (Sum.elim upper lower ∘ finSumFinEquiv.symm)
      (Sum.elim pField pField ∘ finSumFinEquiv.symm)
      (Sum.elim tauWField tauWField ∘ finSumFinEquiv.symm) = 0 := by
  have hL (i : Fin M) : finSumFinEquiv.symm (Fin.castAdd M i) = Sum.inl i := by
    rw [← finSumFinEquiv_apply_left]; exact finSumFinEquiv.symm_apply_apply (Sum.inl i)
  have hR (i : Fin M) : finSumFinEquiv.symm (Fin.natAdd M i) = Sum.inr i := by
    rw [← finSumFinEquiv_apply_right]; exact finSumFinEquiv.symm_apply_apply (Sum.inr i)
  rw [discreteLift_def]
  refine boundaryLift_symm_paired_eq_zero _ _ _
    (fun i ↦ by dsimp only [Function.comp_apply]; rw [hL i, hR i]; exact hds i)
    (fun i ↦ by dsimp only [Function.comp_apply]; rw [hL i, hR i]; exact hnorm i)
    (fun i ↦ by dsimp only [Function.comp_apply]; rw [hL i, hR i]; exact htang i)
    (fun i ↦ by dsimp only [Function.comp_apply]; rw [hL i, hR i]; rfl)
    (fun i ↦ by dsimp only [Function.comp_apply]; rw [hL i, hR i]; rfl)

/-- Positive-lift pressure sign theorem: across opposing flat upper/lower panels `uPanel` and
`lPanel` coupled to spatial pressure and shear fields `p, τw : EuclideanSpace ℝ (Fin 2) → ℝ`,
higher lower-surface midpoint pressure (`p uPanel.midpoint < p lPanel.midpoint`) produces strictly
positive lift (`0 < discreteLift`). -/
theorem discreteLift_pos_of_pressureDiff
    (p τw : EuclideanSpace ℝ (Fin 2) → ℝ) (uPanel lPanel : SurfacePanel)
    (hds_pos : 0 < uPanel.ds) (hds_eq : lPanel.ds = uPanel.ds)
    (hu_norm : uPanel.normal = !₂[0, 1]) (hu_tang : uPanel.tangent = !₂[1, 0])
    (hl_norm : lPanel.normal = !₂[0, -1]) (hl_tang : lPanel.tangent = !₂[1, 0])
    (hp : p uPanel.midpoint < p lPanel.midpoint) :
    0 < discreteLift ![uPanel, lPanel]
      (fun k ↦ p (![uPanel, lPanel] k).midpoint)
      (fun k ↦ τw (![uPanel, lPanel] k).midpoint) :=
  boundaryLift_pos_of_lower_over_upper_pressure p τw uPanel lPanel uPanel.ds
    hds_pos rfl hds_eq hu_norm hu_tang hl_norm hl_tang hp

/-- Concrete non-degenerate witness for `discreteLift_pos_of_pressureDiff` on opposing
airfoil panels with lower-over-upper pressure differential. -/
theorem discreteLift_pos_witness :
    ∃ (uPanel lPanel : SurfacePanel) (p τw : EuclideanSpace ℝ (Fin 2) → ℝ),
      0 < uPanel.ds ∧ lPanel.ds = uPanel.ds ∧ uPanel.midpoint ≠ lPanel.midpoint ∧
        0 < discreteLift ![uPanel, lPanel]
          (fun k ↦ p (![uPanel, lPanel] k).midpoint)
          (fun k ↦ τw (![uPanel, lPanel] k).midpoint) := by
  let uPanel : SurfacePanel :=
    { midpoint := !₂[0.5, 0.1], normal := !₂[0, 1], tangent := !₂[1, 0], ds := 1,
      ds_nonneg := zero_le_one,
      norm_normal := by rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]; norm_num,
      norm_tangent := by rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]; norm_num,
      ortho := by rw [PiLp.inner_apply, Fin.sum_univ_two]; simp }
  let lPanel : SurfacePanel :=
    { midpoint := !₂[0.5, -0.1], normal := !₂[0, -1], tangent := !₂[1, 0], ds := 1,
      ds_nonneg := zero_le_one,
      norm_normal := by rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]; norm_num,
      norm_tangent := by rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]; norm_num,
      ortho := by rw [PiLp.inner_apply, Fin.sum_univ_two]; simp }
  let p : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ 2 - x 1
  let τw : EuclideanSpace ℝ (Fin 2) → ℝ := fun _ ↦ 0.05
  have hmid : uPanel.midpoint ≠ lPanel.midpoint := by
    intro h; have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) h
    norm_num [uPanel, lPanel] at h1
  have hp : p uPanel.midpoint < p lPanel.midpoint := by norm_num [p, uPanel, lPanel]
  exact ⟨uPanel, lPanel, p, τw, zero_lt_one, rfl, hmid,
    discreteLift_pos_of_pressureDiff p τw uPanel lPanel zero_lt_one rfl rfl rfl rfl rfl hp⟩

/-- DeepONet aerodynamic force evaluation using Approach (A) forward finite differences for
wall shear stress $\tau_w = \mu_{\mathrm{eff}}(p, \rho)\,D^+_{2, h} U$ with Reynolds-scaled
effective viscosity $\mu_{\mathrm{eff}} = \mu / \mathrm{Re}$. -/
def deeponetAeroCoeffsFD {branchInDim latentDim N : ℕ} (G : IdealGasParams)
    (M : FourFieldDeepONet branchInDim latentDim) (ξ : Fin branchInDim → ℝ)
    (panels : Fin N → SurfacePanel) (h : ℝ) : AerodynamicCoeffs :=
  discreteAeroCoeffs panels (fun k ↦ M.evalPressure ξ (panels k).midpoint) fun k ↦
    let x := (panels k).midpoint
    effectiveSutherlandViscosityOfPressureDensity G (M.evalPressure ξ x) (M.evalDensity ξ x) *
      wallSpeedNormalFD (M.evalXVel ξ) (M.evalYVel ξ) x (panels k).normal h

/-- DeepONet aerodynamic force evaluation using Approach (B) automatic differentiation for
wall shear stress $\tau_w = \mu_{\mathrm{eff}}(p, \rho)\,\frac{\partial U_t}{\partial n}$ with
Reynolds-scaled effective viscosity $\mu_{\mathrm{eff}} = \mu / \mathrm{Re}$. -/
def deeponetAeroCoeffsAD {branchInDim latentDim N : ℕ} (G : IdealGasParams)
    (M : FourFieldDeepONet branchInDim latentDim) (ξ : Fin branchInDim → ℝ)
    (panels : Fin N → SurfacePanel) (θ : Fin N → ℝ) : AerodynamicCoeffs :=
  discreteAeroCoeffs panels (fun k ↦ M.evalPressure ξ (panels k).midpoint) fun k ↦
    let x := (panels k).midpoint
    effectiveSutherlandViscosityOfPressureDensity G (M.evalPressure ξ x) (M.evalDensity ξ x) *
      adTangentialNormalDeriv (dxSpatial (M.evalXVel ξ) x) (dySpatial (M.evalXVel ξ) x)
        (dxSpatial (M.evalYVel ξ) x) (dySpatial (M.evalYVel ξ) x) (θ k)

/-- Predicted lift-to-drag ratio $L / D$ from `deeponetAeroCoeffsFD`. -/
def deeponetLiftToDragFD {branchInDim latentDim N : ℕ} (G : IdealGasParams)
    (M : FourFieldDeepONet branchInDim latentDim) (ξ : Fin branchInDim → ℝ)
    (panels : Fin N → SurfacePanel) (h : ℝ) : ℝ :=
  liftToDrag (deeponetAeroCoeffsFD G M ξ panels h)

/-- Predicted lift-to-drag ratio $L / D$ from `deeponetAeroCoeffsAD`. -/
def deeponetLiftToDragAD {branchInDim latentDim N : ℕ} (G : IdealGasParams)
    (M : FourFieldDeepONet branchInDim latentDim) (ξ : Fin branchInDim → ℝ)
    (panels : Fin N → SurfacePanel) (θ : Fin N → ℝ) : ℝ :=
  liftToDrag (deeponetAeroCoeffsAD G M ξ panels θ)

end DiscreteForces

/-! ### 4. Constrained Airfoil Shape Optimization, Dakota Loop, and Benchmark Validation -/

section ShapeOptimization

/-- Constrained minimization optimality predicate: `qStar` belongs to feasible set `S` and
achieves `obj qStar ≤ obj q` for every `q ∈ S`. -/
def IsConstrainedMinimizer (obj : ℝ × ℝ → ℝ) (S : Set (ℝ × ℝ)) (qStar : ℝ × ℝ) : Prop :=
  qStar ∈ S ∧ ∀ q ∈ S, obj qStar ≤ obj q

@[simp, grind =]
theorem isConstrainedMinimizer_iff (obj : ℝ × ℝ → ℝ) (S : Set (ℝ × ℝ)) (qStar : ℝ × ℝ) :
    IsConstrainedMinimizer obj S qStar ↔ qStar ∈ S ∧ ∀ q ∈ S, obj qStar ≤ obj q :=
  Iff.rfl

/-- Minimizing `-f(p, m)` over `S` is equivalent to maximizing `f(p, m)` over `S`. -/
theorem isConstrainedMinimizer_neg_iff (f : ℝ × ℝ → ℝ) (S : Set (ℝ × ℝ)) (qStar : ℝ × ℝ) :
    IsConstrainedMinimizer (fun q ↦ -f q) S qStar ↔ qStar ∈ S ∧ ∀ q ∈ S, f q ≤ f qStar := by
  simp only [isConstrainedMinimizer_iff, neg_le_neg_iff]

/-- Weierstrass extreme-value existence theorem for airfoil shape optimization: for any
continuous lift-to-drag objective `f` on `designParamBox = [0.2, 0.5] × [0, 0.09]`, there
exists a constrained global minimizer of `-f` in `designParamBox`. -/
theorem exists_constrainedMinimizer_designParamBox {f : ℝ × ℝ → ℝ}
    (hf : ContinuousOn f designParamBox) :
    ∃ qStar ∈ designParamBox, IsConstrainedMinimizer (fun q ↦ -f q) designParamBox qStar := by
  obtain ⟨qStar, hqStar, hmin⟩ :=
    isCompact_designParamBox.exists_isMinOn nonempty_designParamBox hf.neg
  exact ⟨qStar, hqStar, ⟨hqStar, fun q hq ↦ hmin hq⟩⟩

/-- Iterative Dakota surrogate optimization loop (`n ← 0; while n != N do q ← D(q); n ← n + 1`).
-/
def dakotaOptLoop (D : (ℝ × ℝ) → (ℝ × ℝ)) (N : ℕ) (q₀ : ℝ × ℝ) : ℝ × ℝ := D^[N] q₀
theorem dakotaOptLoop_def (D : (ℝ × ℝ) → (ℝ × ℝ)) (N : ℕ) (q₀ : ℝ × ℝ) :
    dakotaOptLoop D N q₀ = D^[N] q₀ := rfl
@[simp] theorem dakotaOptLoop_zero (D : (ℝ × ℝ) → (ℝ × ℝ)) (q₀ : ℝ × ℝ) :
    dakotaOptLoop D 0 q₀ = q₀ := rfl
@[simp] theorem dakotaOptLoop_succ (D : (ℝ × ℝ) → (ℝ × ℝ)) (n : ℕ) (q₀ : ℝ × ℝ) :
    dakotaOptLoop D (n + 1) q₀ = D (dakotaOptLoop D n q₀) :=
  Function.iterate_succ_apply' D n q₀

/-- Feasibility invariance of `dakotaOptLoop`: if `q₀ ∈ S` and `D` maps `S` into `S`, then all
`N` iterates (in particular `N = 15` evaluations) remain inside `S`. -/
theorem dakotaOptLoop_mem_of_mapsTo {D : (ℝ × ℝ) → (ℝ × ℝ)} {S : Set (ℝ × ℝ)}
    (hmaps : Set.MapsTo D S S) {q₀ : ℝ × ℝ} (hq₀ : q₀ ∈ S) (N : ℕ) :
    dakotaOptLoop D N q₀ ∈ S := by
  induction N with
  | zero => exact hq₀
  | succ n ih => rw [dakotaOptLoop_succ]; exact hmaps ih

/-- Monotone descent of `dakotaOptLoop`: if `D` preserves `S` and never increases `obj`, then
`obj (dakotaOptLoop D N q₀) ≤ obj q₀` for all `N`. -/
theorem dakotaOptLoop_antitone {D : (ℝ × ℝ) → (ℝ × ℝ)} {S : Set (ℝ × ℝ)} {obj : ℝ × ℝ → ℝ}
    (hstep : ∀ q ∈ S, D q ∈ S ∧ obj (D q) ≤ obj q) {q₀ : ℝ × ℝ} (hq₀ : q₀ ∈ S) (N : ℕ) :
    dakotaOptLoop D N q₀ ∈ S ∧ obj (dakotaOptLoop D N q₀) ≤ obj q₀ := by
  induction N with
  | zero => exact ⟨hq₀, le_rfl⟩
  | succ n ih =>
    obtain ⟨hmem, hle⟩ := ih
    obtain ⟨hmem', hle'⟩ := hstep (dakotaOptLoop D n q₀) hmem
    rw [dakotaOptLoop_succ]; exact ⟨hmem', hle'.trans hle⟩

/-- Brute-force $10 \times 10$ uniform grid node `(p_i, m_j)` on `[0.2, 0.5] × [0, 0.09]`. -/
def grid10x10Node (i j : Fin 10) : ℝ × ℝ :=
  (0.2 + 0.3 * (i.1 : ℝ) / 9, 0.09 * (j.1 : ℝ) / 9)
theorem grid10x10Node_def (i j : Fin 10) :
    grid10x10Node i j = (0.2 + 0.3 * (i.1 : ℝ) / 9, 0.09 * (j.1 : ℝ) / 9) := rfl

/-- Every node of the $10 \times 10$ brute-force grid lies in `designParamBox`. -/
theorem grid10x10Node_mem_designParamBox (i j : Fin 10) :
    grid10x10Node i j ∈ designParamBox := by
  rw [grid10x10Node_def, mem_designParamBox_iff]
  have hi9 : (i.1 : ℝ) ≤ 9 := by exact_mod_cast (by omega : i.1 ≤ 9)
  have hj9 : (j.1 : ℝ) ≤ 9 := by exact_mod_cast (by omega : j.1 ≤ 9)
  refine ⟨⟨by linarith [Nat.cast_nonneg (α := ℝ) i.1], by linarith⟩,
    ⟨by positivity, by linarith⟩⟩

/-- Existence of a global minimizer on the finite $10 \times 10$ brute-force parameter grid. -/
theorem exists_grid10x10_minimizer (obj : ℝ × ℝ → ℝ) :
    ∃ iStar jStar : Fin 10, ∀ i j : Fin 10,
      obj (grid10x10Node iStar jStar) ≤ obj (grid10x10Node i j) := by
  obtain ⟨⟨iStar, jStar⟩, _, hmin⟩ :=
    (Finset.univ : Finset (Fin 10 × Fin 10)).exists_min_image
      (fun p ↦ obj (grid10x10Node p.1 p.2)) ⟨(0, 0), Finset.mem_univ _⟩
  exact ⟨iStar, jStar, fun i j ↦ hmin (i, j) (Finset.mem_univ _)⟩

private lemma exists_grid10_coord_near {x a b : ℝ} (hxa : a ≤ x) (hxb : x ≤ b) (hab : a ≤ b) :
    ∃ i : Fin 10, |x - (a + (b - a) * (i.1 : ℝ) / 9)| ≤ (b - a) / 18 := by
  have hdiff : 0 ≤ b - a := sub_nonneg.mpr hab
  rcases eq_or_lt_of_le hdiff with h0 | hpos
  · exact ⟨0, by rw [show x = a by linarith, ← h0]; norm_num⟩
  · let t : ℝ := 9 * (x - a) / (b - a)
    have ht0 : 0 ≤ t := by positivity
    have ht9 : t ≤ 9 := by rw [div_le_iff₀ hpos]; linarith
    let k : ℕ := min (Nat.floor (t + 1 / 2)) 9
    have hk9 : k ≤ 9 := Nat.min_le_right _ 9
    have hk_bounds : (k : ℝ) - 1 / 2 ≤ t ∧ t ≤ (k : ℝ) + 1 / 2 := by
      rcases le_total (Nat.floor (t + 1 / 2)) 9 with hle | hge
      · have hk_eq : k = Nat.floor (t + 1 / 2) := Nat.min_eq_left hle
        rw [hk_eq]
        exact ⟨by linarith [Nat.floor_le (by linarith : 0 ≤ t + 1 / 2)],
          by linarith [Nat.lt_floor_add_one (t + 1 / 2)]⟩
      · have hk_eq : k = 9 := Nat.min_eq_right hge
        rw [hk_eq]
        have h9 : (9 : ℝ) ≤ (Nat.floor (t + 1 / 2) : ℝ) := by exact_mod_cast hge
        exact ⟨by linarith [Nat.floor_le (by linarith : 0 ≤ t + 1 / 2)], by linarith⟩
    refine ⟨⟨k, by omega⟩, ?_⟩
    have hid : x - (a + (b - a) * (k : ℝ) / 9) = ((b - a) / 9) * (t - (k : ℝ)) := by
      dsimp only [t]; field_simp [hpos.ne']; ring
    rw [hid, abs_mul, abs_of_nonneg (by positivity)]
    have habs : |t - (k : ℝ)| ≤ 1 / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
    calc (b - a) / 9 * |t - (k : ℝ)| ≤ (b - a) / 9 * (1 / 2) :=
          mul_le_mul_of_nonneg_left habs (by positivity)
      _ = (b - a) / 18 := by ring

/-- Quantitative discretization error bound for the $10 \times 10$ brute-force grid search: if
`obj` is $\ell^1$-Lipschitz on `designParamBox` with constant `L ≥ 0`, then the grid minimum
is within `13 / 600 * L` of the continuous infimum over `designParamBox`. -/
theorem grid10x10_lipschitz_gap {obj : ℝ × ℝ → ℝ} {L : ℝ} (hL : 0 ≤ L)
    (hlip : ∀ q₁ ∈ designParamBox, ∀ q₂ ∈ designParamBox,
      |obj q₁ - obj q₂| ≤ L * (|q₁.1 - q₂.1| + |q₁.2 - q₂.2|))
    {q : ℝ × ℝ} (hq : q ∈ designParamBox) :
    ∃ iStar jStar : Fin 10,
      obj (grid10x10Node iStar jStar) - obj q ≤ (13 / 600 : ℝ) * L := by
  obtain ⟨iStar, jStar, hmin⟩ := exists_grid10x10_minimizer obj
  rw [mem_designParamBox_iff] at hq
  obtain ⟨i₀, hi₀⟩ := exists_grid10_coord_near hq.1.1 hq.1.2 (by norm_num)
  obtain ⟨j₀, hj₀⟩ := exists_grid10_coord_near hq.2.1 hq.2.2 (by norm_num)
  have hi₀' : |(grid10x10Node i₀ j₀).1 - q.1| ≤ 0.3 / 18 := by
    rw [grid10x10Node_def, abs_sub_comm]; simpa [show (0.5 : ℝ) - 0.2 = 0.3 by norm_num] using hi₀
  have hj₀' : |(grid10x10Node i₀ j₀).2 - q.2| ≤ 0.09 / 18 := by
    rw [grid10x10Node_def, abs_sub_comm]; simpa [show (0.09 : ℝ) - 0 = 0.09 by norm_num] using hj₀
  have hlip_pt := hlip (grid10x10Node i₀ j₀) (grid10x10Node_mem_designParamBox i₀ j₀)
    q ⟨hq.1, hq.2⟩
  have hdiff_le : obj (grid10x10Node i₀ j₀) - obj q ≤ (13 / 600 : ℝ) * L := by
    calc obj (grid10x10Node i₀ j₀) - obj q
        ≤ |obj (grid10x10Node i₀ j₀) - obj q| := le_abs_self _
      _ ≤ L * (|(grid10x10Node i₀ j₀).1 - q.1| + |(grid10x10Node i₀ j₀).2 - q.2|) := hlip_pt
      _ ≤ L * (0.3 / 18 + 0.09 / 18) := mul_le_mul_of_nonneg_left (add_le_add hi₀' hj₀') hL
      _ = (13 / 600 : ℝ) * L := by ring
  exact ⟨iStar, jStar, by linarith [hmin i₀ j₀]⟩

/-- Definitional characterization of `paperEvalCostComparison` from `Defs.lean`. -/
theorem paperEvalCostComparison_def :
    paperEvalCostComparison =
      { cfdCost := 32253, deeponetFDCost := 1.34, deeponetADCost := 1 } := rfl

/-- Verification of the reported $> 32{,}000\times$ online evaluation speedup of DeepONet over
baseline Nektar++ CFD (`32253 / 1 = 32253 > 32000`, `32253 / 1.34 > 24000`, and `1 < 1.34`). -/
theorem table_cost_comparison_speedup :
    (32000 : ℝ) < paperEvalCostComparison.cfdCost / paperEvalCostComparison.deeponetADCost ∧
    (24000 : ℝ) < paperEvalCostComparison.cfdCost / paperEvalCostComparison.deeponetFDCost ∧
    paperEvalCostComparison.deeponetADCost < paperEvalCostComparison.deeponetFDCost := by
  rw [paperEvalCostComparison_def]; norm_num

/-- Complete verification of the cross-optimizer validation benchmarks from `Defs.lean`:
all 6 optimal parameter pairs lie in `designParamBox` (`dakotaAResult` matches
`optimalAirfoilSpec`), all $L/D \in (0.265, 0.285)$, Approach (B) beats Approach (A) in both
$L/D$ and wall-clock time across all optimizers, and `Dakota` is fastest under both methods. -/
theorem table_geo_optim_summary :
    ((bruteForceAResult.pOpt, bruteForceAResult.mOpt) ∈ designParamBox ∧
     (bruteForceBResult.pOpt, bruteForceBResult.mOpt) ∈ designParamBox ∧
     (scipyDualAnnealingAResult.pOpt, scipyDualAnnealingAResult.mOpt) ∈ designParamBox ∧
     (scipyDualAnnealingBResult.pOpt, scipyDualAnnealingBResult.mOpt) ∈ designParamBox ∧
     (dakotaAResult.pOpt, dakotaAResult.mOpt) ∈ designParamBox ∧
     (dakotaBResult.pOpt, dakotaBResult.mOpt) ∈ designParamBox) ∧
    (dakotaAResult.pOpt = optimalAirfoilSpec.camberPos ∧
     dakotaAResult.mOpt = optimalAirfoilSpec.maxCamber) ∧
    (0.265 < bruteForceAResult.optLiftToDrag ∧ bruteForceAResult.optLiftToDrag < 0.285 ∧
     0.265 < bruteForceBResult.optLiftToDrag ∧ bruteForceBResult.optLiftToDrag < 0.285 ∧
     0.265 < scipyDualAnnealingAResult.optLiftToDrag ∧
       scipyDualAnnealingAResult.optLiftToDrag < 0.285 ∧
     0.265 < scipyDualAnnealingBResult.optLiftToDrag ∧
       scipyDualAnnealingBResult.optLiftToDrag < 0.285 ∧
     0.265 < dakotaAResult.optLiftToDrag ∧ dakotaAResult.optLiftToDrag < 0.285 ∧
     0.265 < dakotaBResult.optLiftToDrag ∧ dakotaBResult.optLiftToDrag < 0.285) ∧
    (bruteForceAResult.optLiftToDrag < bruteForceBResult.optLiftToDrag ∧
     scipyDualAnnealingAResult.optLiftToDrag < scipyDualAnnealingBResult.optLiftToDrag ∧
     dakotaAResult.optLiftToDrag < dakotaBResult.optLiftToDrag) ∧
    (bruteForceBResult.wallClockSec < bruteForceAResult.wallClockSec ∧
     scipyDualAnnealingBResult.wallClockSec < scipyDualAnnealingAResult.wallClockSec ∧
     dakotaBResult.wallClockSec < dakotaAResult.wallClockSec) ∧
    (dakotaAResult.wallClockSec < scipyDualAnnealingAResult.wallClockSec ∧
     scipyDualAnnealingAResult.wallClockSec < bruteForceAResult.wallClockSec ∧
     dakotaBResult.wallClockSec < scipyDualAnnealingBResult.wallClockSec ∧
     scipyDualAnnealingBResult.wallClockSec < bruteForceBResult.wallClockSec) := by
  have h1 : bruteForceAResult = ⟨0.2, 0.070, 0.272, 332.63⟩ := rfl
  have h2 : bruteForceBResult = ⟨0.2, 0.070, 0.281, 264.12⟩ := rfl
  have h3 : scipyDualAnnealingAResult = ⟨0.2, 0.064, 0.269, 196.09⟩ := rfl
  have h4 : scipyDualAnnealingBResult = ⟨0.2, 0.064, 0.281, 165.57⟩ := rfl
  have h5 : dakotaAResult = ⟨0.2, 0.067, 0.269, 157.71⟩ := rfl
  have h6 : dakotaBResult = ⟨0.2, 0.063, 0.282, 105.00⟩ := rfl
  have hopt : optimalAirfoilSpec = ⟨0.15, 0.2, 0.067⟩ := rfl
  rw [h1, h2, h3, h4, h5, h6, hopt]
  norm_num [mem_designParamBox_iff]

end ShapeOptimization

end Papers.arxiv_2302_00807

end
