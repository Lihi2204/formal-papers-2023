module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yannis Angelopoulos, "Supersonic flow past
   an airfoil", arXiv:2312.17408, https://arxiv.org/abs/2312.17408. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.CompressibleEuler.Isentropic
public import Mathlib.Analysis.Calculus.ContDiff.Basic

import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Core Definitions: Planar Partials, Bernoulli Equation of State, and Airfoil Geometry

Foundational definitions and structural properties for Yannis Angelopoulos,
*Supersonic flow past an airfoil* (`arXiv:2312.17408`,
`supersonic.tex`, Sections 2 and 3):

1. **Planar coordinate derivatives and velocity kinematics**:
   First and second partial derivatives `partialX`, `partialY`, `partialXX`, `partialXY`,
   `partialYX`, `partialYY` on `ℝ × ℝ`, potential velocity `potentialGrad`, swapped wave-form
   velocity `waveGradPhi`, speed `flowSpeed` / `potentialSpeed`, and irrotationality
   `partialYX_eq_partialXY` for $C^2$ velocity potentials.
2. **Bernoulli equation of state, critical sonic speed, and polytropic instantiation**:
   Barotropic equation-of-state structure `BernoulliEOS` on `(0, qMax)` with critical sonic speed
   `qCr`, exact Bernoulli differential identities for density $\rho(q)$ and pressure $p(q)$,
   sonic/subsonic/supersonic characterizations, and concrete non-degenerate instantiations
   `polytropicBernoulliEOS` (built on `CompressibleEuler.isenPressure` and
   `CompressibleEuler.isenSoundSpeed`) and `airBernoulliEOS` ($C = 1$, $\gamma = 7/5$, $H_0 = 3$,
   where $q_{\mathrm{cr}} = 1$ and $q_{\max} = \sqrt{6}$).
3. **Airfoil geometry and slip boundary condition** (Section 3):
   Smooth concave symmetric airfoil profiles `AirfoilProfile` with concrete parabolic instantiation
   `parabolicAirfoil`, airfoil curve `airfoilCurve` ($\mathcal{P}$), initial boundary surface
   `airfoilInitialSurface` ($\Sigma$), upper domain `airfoilDomain` ($\mathcal{D}$), unit normal
   `airfoilUnitNormal`, slip boundary condition `SatisfiesAirfoilSlipBC`, and uniform potential
   `uniformPotential`.

## Main declarations

- `Papers.arxiv_2312_17408.partialX`, `partialY`, `partialXX`, `partialXY`, `partialYX`,
  `partialYY`, `potentialGrad`, `waveGradPhi`, `flowSpeed`, `potentialSpeed`,
  `partialYX_eq_partialXY`.
- `Papers.arxiv_2312_17408.BernoulliEOS`, `polytropicBernoulliEOS`,
  `polytropicBernoulliEOS_soundSpeed_eq`, `airBernoulliEOS`, `airBernoulliEOS_qCr`,
  `airBernoulliEOS_qMax`.
- `Papers.arxiv_2312_17408.AirfoilProfile`, `parabolicAirfoil`, `airfoilCurve`,
  `airfoilInitialSurface`, `airfoilDomain`, `airfoilSurfacePoint`, `airfoilUnitNormal`,
  `SatisfiesAirfoilSlipBC`, `uniformPotential`.

## Source correspondence

Corresponds to `supersonic.tex` (`arXiv:2312.17408`):
- Section 2 (lines 179–196): coordinate partial derivatives, velocity kinematics, and
  `BernoulliEOS`.
- Section 3 (`\label{data}`, lines 226–249): `AirfoilProfile`, `parabolicAirfoil`,
  `airfoilCurve`, `airfoilInitialSurface`, `airfoilDomain`, `airfoilUnitNormal`, and
  `SatisfiesAirfoilSlipBC`.

## Formalization notes

None in the definitions below; see `SteadyPotentialAndHodograph.lean` and `README.md`
(`## Formalization Notes`) for sign and label notes on `supersonic.tex` lines 176 and 213.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2312_17408

open CompressibleEuler

/-! ### 1. Planar Coordinate Derivatives and Velocity Kinematics -/

section PlanarDerivatives

/-- First partial derivative $\partial_x \varphi(x, y)$ of $\varphi : \mathbb{R}^2 \to \mathbb{R}$.
-/
def partialX (φ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ := deriv (fun x ↦ φ (x, p.2)) p.1

/-- First partial derivative $\partial_y \varphi(x, y)$ of $\varphi : \mathbb{R}^2 \to \mathbb{R}$.
-/
def partialY (φ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ := deriv (fun y ↦ φ (p.1, y)) p.2

/-- Second pure $x$-partial derivative $\partial_{xx}^2 \varphi(x, y)$. -/
def partialXX (φ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ := partialX (partialX φ) p

/-- Mixed partial derivative $\partial_{xy}^2 \varphi = \partial_x (\partial_y \varphi)$. -/
def partialXY (φ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ := partialX (partialY φ) p

/-- Mixed partial derivative $\partial_{yx}^2 \varphi = \partial_y (\partial_x \varphi)$. -/
def partialYX (φ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ := partialY (partialX φ) p

/-- Second pure $y$-partial derivative $\partial_{yy}^2 \varphi(x, y)$. -/
def partialYY (φ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ := partialY (partialY φ) p

/-- Potential velocity vector $(u_1, u_2) = (\partial_x \varphi, \partial_y \varphi)$. -/
def potentialGrad (φ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ × ℝ := (partialX φ p, partialY φ p)

/-- Swapped gradient variables $(\Phi_1, \Phi_2) = (\partial_y \varphi, \partial_x \varphi)$ used in
the quasilinear wave formulation. -/
def waveGradPhi (φ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ × ℝ := (partialY φ p, partialX φ p)

/-- Euclidean flow speed $q = \sqrt{u_1^2 + u_2^2}$ of a planar velocity $(u_1, u_2)$. -/
def flowSpeed (u₁ u₂ : ℝ) : ℝ := Real.sqrt (u₁ ^ 2 + u₂ ^ 2)

/-- Flow speed $q(p) = \sqrt{(\partial_x \varphi(p))^2 + (\partial_y \varphi(p))^2}$ of a
potential $\varphi$. -/
def potentialSpeed (φ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ := flowSpeed (partialX φ p) (partialY φ p)

theorem partialX_def (φ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    partialX φ p = deriv (fun x ↦ φ (x, p.2)) p.1 := rfl

theorem partialY_def (φ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    partialY φ p = deriv (fun y ↦ φ (p.1, y)) p.2 := rfl

theorem partialXX_def (φ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    partialXX φ p = partialX (partialX φ) p := rfl

theorem partialXY_def (φ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    partialXY φ p = partialX (partialY φ) p := rfl

theorem partialYX_def (φ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    partialYX φ p = partialY (partialX φ) p := rfl

theorem partialYY_def (φ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    partialYY φ p = partialY (partialY φ) p := rfl

theorem potentialGrad_def (φ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    potentialGrad φ p = (partialX φ p, partialY φ p) := rfl

@[simp, grind =]
theorem potentialGrad_fst (φ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    (potentialGrad φ p).1 = partialX φ p := rfl

@[simp, grind =]
theorem potentialGrad_snd (φ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    (potentialGrad φ p).2 = partialY φ p := rfl

theorem waveGradPhi_def (φ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    waveGradPhi φ p = (partialY φ p, partialX φ p) := rfl

@[simp, grind =]
theorem waveGradPhi_fst (φ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    (waveGradPhi φ p).1 = partialY φ p := rfl

@[simp, grind =]
theorem waveGradPhi_snd (φ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    (waveGradPhi φ p).2 = partialX φ p := rfl

theorem flowSpeed_def (u₁ u₂ : ℝ) : flowSpeed u₁ u₂ = Real.sqrt (u₁ ^ 2 + u₂ ^ 2) := rfl

theorem potentialSpeed_def (φ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    potentialSpeed φ p = flowSpeed (partialX φ p) (partialY φ p) := rfl

/-- `flowSpeed` is nonnegative. -/
theorem flowSpeed_nonneg (u₁ u₂ : ℝ) : 0 ≤ flowSpeed u₁ u₂ := Real.sqrt_nonneg _

/-- Squaring `flowSpeed u₁ u₂` gives $u_1^2 + u_2^2$. -/
theorem flowSpeed_sq (u₁ u₂ : ℝ) : flowSpeed u₁ u₂ ^ 2 = u₁ ^ 2 + u₂ ^ 2 :=
  Real.sq_sqrt (by positivity)

/-- `potentialSpeed` is nonnegative. -/
theorem potentialSpeed_nonneg (φ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : 0 ≤ potentialSpeed φ p :=
  flowSpeed_nonneg _ _

/-- Squaring `potentialSpeed φ p` gives $(\partial_x \varphi(p))^2 + (\partial_y \varphi(p))^2$. -/
theorem potentialSpeed_sq (φ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    potentialSpeed φ p ^ 2 = partialX φ p ^ 2 + partialY φ p ^ 2 :=
  flowSpeed_sq _ _

/-- `flowSpeed u₁ u₂` is strictly positive if and only if $(u_1, u_2) \ne (0, 0)$. -/
theorem flowSpeed_pos_iff (u₁ u₂ : ℝ) : 0 < flowSpeed u₁ u₂ ↔ u₁ ≠ 0 ∨ u₂ ≠ 0 := by
  rw [flowSpeed_def, Real.sqrt_pos]
  constructor
  · intro h; by_contra h0; push Not at h0; rw [h0.1, h0.2] at h; norm_num at h
  · rintro (h | h) <;> positivity

@[simp]
theorem partialX_const (c : ℝ) (p : ℝ × ℝ) : partialX (fun _ ↦ c) p = 0 := by
  simp [partialX_def]

@[simp]
theorem partialY_const (c : ℝ) (p : ℝ × ℝ) : partialY (fun _ ↦ c) p = 0 := by
  simp [partialY_def]

/-- `partialX` of an affine-linear planar function $a x + b y$ equals $a$. -/
@[simp]
theorem partialX_linear (a b : ℝ) (p : ℝ × ℝ) :
    partialX (fun q ↦ a * q.1 + b * q.2) p = a := by
  have hd : HasDerivAt (fun x ↦ a * x + b * p.2) a p.1 := by
    simpa using ((hasDerivAt_id p.1).const_mul a).add_const (b * p.2)
  exact hd.deriv

/-- `partialY` of an affine-linear planar function $a x + b y$ equals $b$. -/
@[simp]
theorem partialY_linear (a b : ℝ) (p : ℝ × ℝ) :
    partialY (fun q ↦ a * q.1 + b * q.2) p = b := by
  have hd : HasDerivAt (fun y ↦ a * p.1 + b * y) b p.2 := by
    simpa using (((hasDerivAt_id p.2).const_mul b).const_add (a * p.1))
  exact hd.deriv

/-- For a differentiable function $\varphi : \mathbb{R}^2 \to \mathbb{R}$, the $x$-slice has
derivative `partialX φ p` and equals $D\varphi(p)(1, 0)$. -/
theorem hasDerivAt_partialX_of_differentiableAt {φ : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hφ : DifferentiableAt ℝ φ p) :
    HasDerivAt (fun x ↦ φ (x, p.2)) (partialX φ p) p.1 := by
  have h : HasDerivAt (fun x ↦ φ (x, p.2)) (fderiv ℝ φ p (1, 0)) p.1 := by
    simpa [Function.comp_def] using
      (hφ.hasFDerivAt.comp p.1 (hasFDerivAt_prodMk_left p.1 p.2)).hasDerivAt
  rwa [partialX_def, h.deriv]

/-- For a differentiable function $\varphi : \mathbb{R}^2 \to \mathbb{R}$, the $y$-slice has
derivative `partialY φ p` and equals $D\varphi(p)(0, 1)$. -/
theorem hasDerivAt_partialY_of_differentiableAt {φ : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hφ : DifferentiableAt ℝ φ p) :
    HasDerivAt (fun y ↦ φ (p.1, y)) (partialY φ p) p.2 := by
  have h : HasDerivAt (fun y ↦ φ (p.1, y)) (fderiv ℝ φ p (0, 1)) p.2 := by
    simpa [Function.comp_def] using
      (hφ.hasFDerivAt.comp p.2 (hasFDerivAt_prodMk_right p.1 p.2)).hasDerivAt
  rwa [partialY_def, h.deriv]

private lemma partialX_eq_fderiv {φ : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hφ : DifferentiableAt ℝ φ p) : partialX φ p = fderiv ℝ φ p (1, 0) := by
  have h := (hφ.hasFDerivAt.comp p.1 (hasFDerivAt_prodMk_left p.1 p.2)).hasDerivAt
  simpa [partialX_def, Function.comp_def] using h.deriv

private lemma partialY_eq_fderiv {φ : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hφ : DifferentiableAt ℝ φ p) : partialY φ p = fderiv ℝ φ p (0, 1) := by
  have h := (hφ.hasFDerivAt.comp p.2 (hasFDerivAt_prodMk_right p.1 p.2)).hasDerivAt
  simpa [partialY_def, Function.comp_def] using h.deriv

private lemma hasDerivAt_partialX_x_of_contDiffAt {φ : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hφ : ContDiffAt ℝ 2 φ p) :
    HasDerivAt (fun x ↦ partialX φ (x, p.2)) (fderiv ℝ (fderiv ℝ φ) p (1, 0) (1, 0)) p.1 := by
  have hfd : DifferentiableAt ℝ (fderiv ℝ φ) p :=
    (hφ.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have h1 := ((ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).hasFDerivAt.comp p
    hfd.hasFDerivAt).comp p.1 (hasFDerivAt_prodMk_left (𝕜 := ℝ) p.1 p.2)
  refine h1.hasDerivAt.congr_of_eventuallyEq ?_
  filter_upwards [(show ContinuousAt (fun x : ℝ ↦ (x, p.2)) p.1 by fun_prop).eventually
    (hφ.eventually (by simp))] with x hx
  simpa [Function.comp_def] using (partialX_eq_fderiv (hx.differentiableAt (by norm_num)))

private lemma hasDerivAt_partialX_y_of_contDiffAt {φ : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hφ : ContDiffAt ℝ 2 φ p) :
    HasDerivAt (fun y ↦ partialX φ (p.1, y)) (fderiv ℝ (fderiv ℝ φ) p (0, 1) (1, 0)) p.2 := by
  have hfd : DifferentiableAt ℝ (fderiv ℝ φ) p :=
    (hφ.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have h1 := ((ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).hasFDerivAt.comp p
    hfd.hasFDerivAt).comp p.2 (hasFDerivAt_prodMk_right (𝕜 := ℝ) p.1 p.2)
  refine h1.hasDerivAt.congr_of_eventuallyEq ?_
  filter_upwards [(show ContinuousAt (fun y : ℝ ↦ (p.1, y)) p.2 by fun_prop).eventually
    (hφ.eventually (by simp))] with y hy
  simpa [Function.comp_def] using (partialX_eq_fderiv (hy.differentiableAt (by norm_num)))

private lemma hasDerivAt_partialY_x_of_contDiffAt {φ : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hφ : ContDiffAt ℝ 2 φ p) :
    HasDerivAt (fun x ↦ partialY φ (x, p.2)) (fderiv ℝ (fderiv ℝ φ) p (1, 0) (0, 1)) p.1 := by
  have hfd : DifferentiableAt ℝ (fderiv ℝ φ) p :=
    (hφ.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have h1 := ((ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).hasFDerivAt.comp p
    hfd.hasFDerivAt).comp p.1 (hasFDerivAt_prodMk_left (𝕜 := ℝ) p.1 p.2)
  refine h1.hasDerivAt.congr_of_eventuallyEq ?_
  filter_upwards [(show ContinuousAt (fun x : ℝ ↦ (x, p.2)) p.1 by fun_prop).eventually
    (hφ.eventually (by simp))] with x hx
  simpa [Function.comp_def] using (partialY_eq_fderiv (hx.differentiableAt (by norm_num)))

private lemma hasDerivAt_partialY_y_of_contDiffAt {φ : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hφ : ContDiffAt ℝ 2 φ p) :
    HasDerivAt (fun y ↦ partialY φ (p.1, y)) (fderiv ℝ (fderiv ℝ φ) p (0, 1) (0, 1)) p.2 := by
  have hfd : DifferentiableAt ℝ (fderiv ℝ φ) p :=
    (hφ.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have h1 := ((ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).hasFDerivAt.comp p
    hfd.hasFDerivAt).comp p.2 (hasFDerivAt_prodMk_right (𝕜 := ℝ) p.1 p.2)
  refine h1.hasDerivAt.congr_of_eventuallyEq ?_
  filter_upwards [(show ContinuousAt (fun y : ℝ ↦ (p.1, y)) p.2 by fun_prop).eventually
    (hφ.eventually (by simp))] with y hy
  simpa [Function.comp_def] using (partialY_eq_fderiv (hy.differentiableAt (by norm_num)))

/-- For a $C^2$ potential $\varphi$ at $p$, the $x$-slice of `partialX φ` has derivative
`partialXX φ p` at $p_1$. -/
theorem hasDerivAt_partialX_x {φ : ℝ × ℝ → ℝ} {p : ℝ × ℝ} (hφ : ContDiffAt ℝ 2 φ p) :
    HasDerivAt (fun x ↦ partialX φ (x, p.2)) (partialXX φ p) p.1 := by
  have h := hasDerivAt_partialX_x_of_contDiffAt hφ
  rwa [partialXX_def, partialX_def, h.deriv]

/-- For a $C^2$ potential $\varphi$ at $p$, the $y$-slice of `partialX φ` has derivative
`partialYX φ p` at $p_2$. -/
theorem hasDerivAt_partialX_y {φ : ℝ × ℝ → ℝ} {p : ℝ × ℝ} (hφ : ContDiffAt ℝ 2 φ p) :
    HasDerivAt (fun y ↦ partialX φ (p.1, y)) (partialYX φ p) p.2 := by
  have h := hasDerivAt_partialX_y_of_contDiffAt hφ
  rwa [partialYX_def, partialY_def, h.deriv]

/-- For a $C^2$ potential $\varphi$ at $p$, the $x$-slice of `partialY φ` has derivative
`partialXY φ p` at $p_1$. -/
theorem hasDerivAt_partialY_x {φ : ℝ × ℝ → ℝ} {p : ℝ × ℝ} (hφ : ContDiffAt ℝ 2 φ p) :
    HasDerivAt (fun x ↦ partialY φ (x, p.2)) (partialXY φ p) p.1 := by
  have h := hasDerivAt_partialY_x_of_contDiffAt hφ
  rwa [partialXY_def, partialX_def, h.deriv]

/-- For a $C^2$ potential $\varphi$ at $p$, the $y$-slice of `partialY φ` has derivative
`partialYY φ p` at $p_2$. -/
theorem hasDerivAt_partialY_y {φ : ℝ × ℝ → ℝ} {p : ℝ × ℝ} (hφ : ContDiffAt ℝ 2 φ p) :
    HasDerivAt (fun y ↦ partialY φ (p.1, y)) (partialYY φ p) p.2 := by
  have h := hasDerivAt_partialY_y_of_contDiffAt hφ
  rwa [partialYY_def, partialY_def, h.deriv]

/-- **Irrotationality of $C^2$ potential flows** ($\partial_y (\partial_x \varphi) =
\partial_x (\partial_y \varphi)$): mixed second partial derivatives of a $C^2$ function on
$\mathbb{R}^2$ commute at $p$. -/
theorem partialYX_eq_partialXY {φ : ℝ × ℝ → ℝ} {p : ℝ × ℝ} (hφ : ContDiffAt ℝ 2 φ p) :
    partialY (partialX φ) p = partialX (partialY φ) p := by
  have h1 := hasDerivAt_partialX_y_of_contDiffAt hφ
  have h2 := hasDerivAt_partialY_x_of_contDiffAt hφ
  have hsymm := hφ.isSymmSndFDerivAt (by norm_num) (0, 1) (1, 0)
  rw [partialY_def, h1.deriv, partialX_def, h2.deriv, hsymm]

/-- Irrotationality residual $\partial_y u_1 - \partial_x u_2 = 0$ for the gradient velocity
$(u_1, u_2) = (\partial_x \varphi, \partial_y \varphi)$ of a $C^2$ potential $\varphi$. -/
theorem irrotational_potentialGrad {φ : ℝ × ℝ → ℝ} {p : ℝ × ℝ} (hφ : ContDiffAt ℝ 2 φ p) :
    partialY (partialX φ) p - partialX (partialY φ) p = 0 :=
  sub_eq_zero.mpr (partialYX_eq_partialXY hφ)

end PlanarDerivatives

/-! ### 2. Bernoulli Equation of State, Critical Sonic Speed, and Polytropic Instantiation -/

section BernoulliEquationOfState

/-- Barotropic Bernoulli equation of state on the admissible speed interval $(0, q_{\max})$,
relating density $\rho(q)$, pressure $p(q)$, sound speed $c(q)$, and critical sonic speed
$q_{\mathrm{cr}} \in (0, q_{\max})$ via $dp/dq = -q\rho$ and $c^2 = -\rho q / \rho'(q)$. -/
@[ext]
structure BernoulliEOS where
  /-- Upper cavitation/vacuum speed bound $q_{\max} > 0$. -/
  qMax : ℝ
  /-- Critical sonic speed $q_{\mathrm{cr}} \in (0, q_{\max})$ separating subsonic and
  supersonic regimes. -/
  qCr : ℝ
  /-- Strict positivity of the critical sonic speed $q_{\mathrm{cr}} > 0$. -/
  qCr_pos : 0 < qCr
  /-- Critical speed lies strictly below the maximal speed: $q_{\mathrm{cr}} < q_{\max}$. -/
  qCr_lt_qMax : qCr < qMax
  /-- Density $\rho(q)$ as a function of flow speed $q$. -/
  density : ℝ → ℝ
  /-- Pressure $p(q)$ as a function of flow speed $q$. -/
  pressureOfSpeed : ℝ → ℝ
  /-- Sound speed $c(q)$ as a function of flow speed $q$. -/
  soundSpeed : ℝ → ℝ
  /-- Smoothness of $\rho$ on $(0, q_{\max})$. -/
  contDiffOn_density : ContDiffOn ℝ ⊤ density (Set.Ioo 0 qMax)
  /-- Smoothness of $c$ on $(0, q_{\max})$. -/
  contDiffOn_soundSpeed : ContDiffOn ℝ ⊤ soundSpeed (Set.Ioo 0 qMax)
  /-- Strict positivity of $\rho(q)$ on $(0, q_{\max})$. -/
  density_pos : ∀ q ∈ Set.Ioo 0 qMax, 0 < density q
  /-- Strict positivity of $c(q)$ on $(0, q_{\max})$. -/
  soundSpeed_pos : ∀ q ∈ Set.Ioo 0 qMax, 0 < soundSpeed q
  /-- Bernoulli density differential identity $\rho'(q) = -\rho(q)\,q / c(q)^2$. -/
  hasDerivAt_density : ∀ q ∈ Set.Ioo 0 qMax,
    HasDerivAt density (-density q * q / soundSpeed q ^ 2) q
  /-- Bernoulli pressure differential identity $p'(q) = -q\,\rho(q)$. -/
  hasDerivAt_pressureOfSpeed : ∀ q ∈ Set.Ioo 0 qMax,
    HasDerivAt pressureOfSpeed (-q * density q) q
  /-- Subsonic threshold: $q / c(q) < 1 \iff q < q_{\mathrm{cr}}$ on $(0, q_{\max})$. -/
  subsonic_iff : ∀ q ∈ Set.Ioo 0 qMax, q / soundSpeed q < 1 ↔ q < qCr
  /-- Supersonic threshold: $1 < q / c(q) \iff q_{\mathrm{cr}} < q$ on $(0, q_{\max})$. -/
  supersonic_iff : ∀ q ∈ Set.Ioo 0 qMax, 1 < q / soundSpeed q ↔ qCr < q

/-- Maximal flow speed $q_{\max}$ is strictly positive. -/
theorem BernoulliEOS.qMax_pos (eos : BernoulliEOS) : 0 < eos.qMax :=
  eos.qCr_pos.trans eos.qCr_lt_qMax

/-- Critical sonic speed $q_{\mathrm{cr}}$ belongs to $(0, q_{\max})$. -/
theorem BernoulliEOS.qCr_mem_Ioo (eos : BernoulliEOS) : eos.qCr ∈ Set.Ioo 0 eos.qMax :=
  ⟨eos.qCr_pos, eos.qCr_lt_qMax⟩

/-- Derivative of density $\rho$ is strictly negative on $(0, q_{\max})$. -/
theorem BernoulliEOS.deriv_density_neg (eos : BernoulliEOS) {q : ℝ}
    (hq : q ∈ Set.Ioo 0 eos.qMax) : deriv eos.density q < 0 := by
  rw [(eos.hasDerivAt_density q hq).deriv]
  have hρ : 0 < eos.density q := eos.density_pos q hq
  have hc : 0 < eos.soundSpeed q := eos.soundSpeed_pos q hq
  have hq0 : 0 < q := hq.1
  exact div_neg_of_neg_of_pos (by nlinarith) (sq_pos_of_pos hc)

/-- Bernoulli sound speed squared relation $c(q)^2 = -\rho(q)\,q / \rho'(q)$ on
$(0, q_{\max})$. -/
theorem BernoulliEOS.soundSpeed_sq_eq (eos : BernoulliEOS) {q : ℝ}
    (hq : q ∈ Set.Ioo 0 eos.qMax) :
    eos.soundSpeed q ^ 2 = -eos.density q * q / deriv eos.density q := by
  have hd : deriv eos.density q = -eos.density q * q / eos.soundSpeed q ^ 2 :=
    (eos.hasDerivAt_density q hq).deriv
  have hc : eos.soundSpeed q ≠ 0 := (eos.soundSpeed_pos q hq).ne'
  have hρ : eos.density q ≠ 0 := (eos.density_pos q hq).ne'
  have hq0 : q ≠ 0 := hq.1.ne'
  rw [hd]
  field_simp [hc, hρ, hq0]

/-- Derivative of pressure $p$ with respect to speed $q$ equals $-q\,\rho(q)$ on
$(0, q_{\max})$. -/
theorem BernoulliEOS.deriv_pressureOfSpeed_eq (eos : BernoulliEOS) {q : ℝ}
    (hq : q ∈ Set.Ioo 0 eos.qMax) :
    deriv eos.pressureOfSpeed q = -q * eos.density q :=
  (eos.hasDerivAt_pressureOfSpeed q hq).deriv

/-- Sonic characterization $q / c(q) = 1 \iff q = q_{\mathrm{cr}}$ on $(0, q_{\max})$. -/
theorem BernoulliEOS.sonic_iff (eos : BernoulliEOS) {q : ℝ}
    (hq : q ∈ Set.Ioo 0 eos.qMax) : q / eos.soundSpeed q = 1 ↔ q = eos.qCr := by
  have hsub := eos.subsonic_iff q hq
  have hsup := eos.supersonic_iff q hq
  constructor
  · intro heq
    rcases lt_trichotomy q eos.qCr with hlt | hqcr | hgt
    · have h1 := hsub.mpr hlt; linarith
    · exact hqcr
    · have h1 := hsup.mpr hgt; linarith
  · intro heq
    subst heq
    rcases lt_trichotomy (eos.qCr / eos.soundSpeed eos.qCr) 1 with hlt | heq1 | hgt
    · have h1 := hsub.mp hlt; linarith
    · exact heq1
    · have h1 := hsup.mp hgt; linarith

/-- At the critical speed $q_{\mathrm{cr}}$, the sound speed equals $q_{\mathrm{cr}}$. -/
theorem BernoulliEOS.soundSpeed_qCr (eos : BernoulliEOS) : eos.soundSpeed eos.qCr = eos.qCr := by
  have h := (eos.sonic_iff eos.qCr_mem_Ioo).mpr rfl
  have hc : eos.soundSpeed eos.qCr ≠ 0 := (eos.soundSpeed_pos eos.qCr eos.qCr_mem_Ioo).ne'
  exact ((div_eq_one_iff_eq hc).mp h).symm

private lemma polytropic_enthalpy_factor_pos {C γ H₀ q : ℝ}
    (hC : 0 < C) (hγ : 1 < γ) (hq : q ∈ Set.Ioo 0 (Real.sqrt (2 * H₀))) :
    0 < (γ - 1) / (C * γ) * (H₀ - q ^ 2 / 2) := by
  have hq2 : q ^ 2 < 2 * H₀ := by
    have hsq : q ^ 2 < (Real.sqrt (2 * H₀)) ^ 2 :=
      sq_lt_sq' (by linarith [hq.1, Real.sqrt_nonneg (2 * H₀)]) hq.2
    have h2H : 0 ≤ 2 * H₀ := by
      by_contra hneg; push Not at hneg
      have h0 : Real.sqrt (2 * H₀) = 0 := Real.sqrt_eq_zero_of_nonpos hneg.le
      linarith [hq.1, hq.2]
    rwa [Real.sq_sqrt h2H] at hsq
  have hγ1 : 0 < γ - 1 := sub_pos.mpr hγ
  have hγ0 : 0 < γ := by linarith
  have hH : 0 < H₀ - q ^ 2 / 2 := by linarith
  positivity

/-- Exact sound-speed algebraic simplification for a polytropic ideal gas with Bernoulli enthalpy
constant $H_0$:
$c_{\mathrm{isen}}(C, \gamma, \rho(q)) = \sqrt{(\gamma - 1)(H_0 - q^2 / 2)}$ on $(0, \sqrt{2 H_0})$.
-/
theorem polytropicBernoulliEOS_soundSpeed_formula {C γ H₀ q : ℝ}
    (hC : 0 < C) (hγ : 1 < γ) (hq : q ∈ Set.Ioo 0 (Real.sqrt (2 * H₀))) :
    isenSoundSpeed C γ (((γ - 1) / (C * γ) * (H₀ - q ^ 2 / 2)) ^ (1 / (γ - 1))) =
      Real.sqrt ((γ - 1) * (H₀ - q ^ 2 / 2)) := by
  set A := (γ - 1) / (C * γ) * (H₀ - q ^ 2 / 2)
  have hA : 0 < A := polytropic_enthalpy_factor_pos hC hγ hq
  have hγ1 : γ - 1 ≠ 0 := sub_ne_zero.mpr hγ.ne'
  have hCγ : 0 ≤ C * γ := by positivity
  rw [isenSoundSpeed_def, ← Real.rpow_mul hA.le]
  have hexp : 1 / (γ - 1) * ((γ - 1) / 2) = 1 / 2 := by field_simp [hγ1]
  rw [hexp, ← Real.sqrt_eq_rpow, ← Real.sqrt_mul hCγ]
  congr 1
  dsimp only [A]
  field_simp [hC.ne', (show γ ≠ 0 by linarith)]

/-- Exact derivative identity for the polytropic Bernoulli density $\rho(q)$ on
$(0, \sqrt{2 H_0})$. -/
theorem polytropicBernoulliEOS_hasDerivAt_density {C γ H₀ q : ℝ}
    (hC : 0 < C) (hγ : 1 < γ) (hq : q ∈ Set.Ioo 0 (Real.sqrt (2 * H₀))) :
    HasDerivAt (fun s ↦ ((γ - 1) / (C * γ) * (H₀ - s ^ 2 / 2)) ^ (1 / (γ - 1)))
      (-(((γ - 1) / (C * γ) * (H₀ - q ^ 2 / 2)) ^ (1 / (γ - 1))) * q /
        isenSoundSpeed C γ (((γ - 1) / (C * γ) * (H₀ - q ^ 2 / 2)) ^ (1 / (γ - 1))) ^ 2) q := by
  set A : ℝ → ℝ := fun s ↦ (γ - 1) / (C * γ) * (H₀ - s ^ 2 / 2)
  have hApos : 0 < A q := polytropic_enthalpy_factor_pos hC hγ hq
  have hAderiv : HasDerivAt A ((1 - γ) / (C * γ) * q) q := by
    have hq2 : HasDerivAt (fun s : ℝ ↦ H₀ - s ^ 2 / 2) (-q) q := by
      have h1 : HasDerivAt (fun _ : ℝ ↦ H₀) 0 q := hasDerivAt_const q H₀
      have h2 : HasDerivAt (fun s : ℝ ↦ s ^ 2 / 2) q q := by
        simpa using (hasDerivAt_pow 2 q).div_const 2
      exact (h1.sub h2).congr_deriv (by ring)
    exact (hq2.const_mul ((γ - 1) / (C * γ))).congr_deriv (by ring)
  have hpow : HasDerivAt (fun s ↦ A s ^ (1 / (γ - 1)))
      ((1 / (γ - 1)) * A q ^ (1 / (γ - 1) - 1) * ((1 - γ) / (C * γ) * q)) q :=
    (Real.hasDerivAt_rpow_const (Or.inl hApos.ne')).comp q hAderiv
  have hc : isenSoundSpeed C γ (A q ^ (1 / (γ - 1))) =
      Real.sqrt ((γ - 1) * (H₀ - q ^ 2 / 2)) :=
    polytropicBernoulliEOS_soundSpeed_formula hC hγ hq
  have hγ0 : γ ≠ 0 := by linarith
  have hCγ : 0 < C * γ := mul_pos hC (by linarith)
  have hmul : C * γ * A q = (γ - 1) * (H₀ - q ^ 2 / 2) := by
    dsimp only [A]; field_simp [hC.ne', hγ0]
  have hpos_prod : 0 < (γ - 1) * (H₀ - q ^ 2 / 2) := by nlinarith [mul_pos hCγ hApos]
  have hc2 : isenSoundSpeed C γ (A q ^ (1 / (γ - 1))) ^ 2 = (γ - 1) * (H₀ - q ^ 2 / 2) := by
    rw [hc, Real.sq_sqrt hpos_prod.le]
  refine hpow.congr_deriv ?_
  rw [hc2, Real.rpow_sub_one hApos.ne']
  have hγ1 : γ - 1 ≠ 0 := sub_ne_zero.mpr hγ.ne'
  have hH2 : H₀ - q ^ 2 / 2 ≠ 0 := by nlinarith [sub_pos.mpr hγ]
  dsimp only [A]
  field_simp [hγ1, hC.ne', hγ0, hH2]; ring

private lemma polytropic_crit_data {C γ H₀ q : ℝ} (hC : 0 < C) (hγ : 1 < γ)
    (hq : q ∈ Set.Ioo 0 (Real.sqrt (2 * H₀))) :
    0 < Real.sqrt ((γ - 1) * (H₀ - q ^ 2 / 2)) ∧
      0 < Real.sqrt (2 * (γ - 1) / (γ + 1) * H₀) ∧
      Real.sqrt ((γ - 1) * (H₀ - q ^ 2 / 2)) ^ 2 = (γ - 1) * (H₀ - q ^ 2 / 2) ∧
      Real.sqrt (2 * (γ - 1) / (γ + 1) * H₀) ^ 2 = 2 * (γ - 1) / (γ + 1) * H₀ := by
  have hA := polytropic_enthalpy_factor_pos hC hγ hq
  have hCγ : 0 < C * γ := mul_pos hC (by linarith)
  have hmul : C * γ * ((γ - 1) / (C * γ) * (H₀ - q ^ 2 / 2)) = (γ - 1) * (H₀ - q ^ 2 / 2) := by
    field_simp [hC.ne', (show γ ≠ 0 by linarith)]
  have hpos1 : 0 < (γ - 1) * (H₀ - q ^ 2 / 2) := by nlinarith [mul_pos hCγ hA]
  have h1 : 0 < γ - 1 := sub_pos.mpr hγ
  have h2 : 0 < γ + 1 := by linarith
  have hH : 0 < H₀ := by nlinarith [hq.1, sq_nonneg q]
  have hpos2 : 0 < 2 * (γ - 1) / (γ + 1) * H₀ := by positivity
  exact ⟨Real.sqrt_pos.mpr hpos1, Real.sqrt_pos.mpr hpos2,
    Real.sq_sqrt hpos1.le, Real.sq_sqrt hpos2.le⟩

/-- Concrete non-degenerate polytropic Bernoulli equation of state built from
`CompressibleEuler.isenPressure C γ` and `CompressibleEuler.isenSoundSpeed C γ` with stagnation
enthalpy $H_0 > 0$, $C > 0$, and adiabatic exponent $\gamma > 1$. -/
def polytropicBernoulliEOS (C γ H₀ : ℝ) (hC : 0 < C) (hγ : 1 < γ) (hH : 0 < H₀) :
    BernoulliEOS where
  qMax := Real.sqrt (2 * H₀)
  qCr := Real.sqrt (2 * (γ - 1) / (γ + 1) * H₀)
  qCr_pos := by
    rw [Real.sqrt_pos]
    have h1 : 0 < γ - 1 := sub_pos.mpr hγ
    have h2 : 0 < γ + 1 := by linarith
    positivity
  qCr_lt_qMax := by
    apply Real.sqrt_lt_sqrt
    · have h1 : 0 < γ - 1 := sub_pos.mpr hγ
      have h2 : 0 < γ + 1 := by linarith
      positivity
    · have hdiv : (γ - 1) / (γ + 1) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
      have h2H : 0 < 2 * H₀ := by linarith
      have hmul := mul_lt_mul_of_pos_right hdiv h2H
      linarith [show 2 * (γ - 1) / (γ + 1) * H₀ = (γ - 1) / (γ + 1) * (2 * H₀) by ring]
  density q := ((γ - 1) / (C * γ) * (H₀ - q ^ 2 / 2)) ^ (1 / (γ - 1))
  pressureOfSpeed q :=
    isenPressure C γ (((γ - 1) / (C * γ) * (H₀ - q ^ 2 / 2)) ^ (1 / (γ - 1)))
  soundSpeed q :=
    isenSoundSpeed C γ (((γ - 1) / (C * γ) * (H₀ - q ^ 2 / 2)) ^ (1 / (γ - 1)))
  contDiffOn_density := by
    have hA : ContDiff ℝ ⊤ (fun q : ℝ ↦ (γ - 1) / (C * γ) * (H₀ - q ^ 2 / 2)) :=
      contDiff_const.mul (contDiff_const.sub ((contDiff_id.pow 2).div_const 2))
    exact hA.contDiffOn.rpow_const_of_ne fun q hq ↦
      (polytropic_enthalpy_factor_pos hC hγ hq).ne'
  contDiffOn_soundSpeed := by
    have hA : ContDiff ℝ ⊤ (fun q : ℝ ↦ (γ - 1) / (C * γ) * (H₀ - q ^ 2 / 2)) :=
      contDiff_const.mul (contDiff_const.sub ((contDiff_id.pow 2).div_const 2))
    have hρcd : ContDiffOn ℝ ⊤
        (fun q : ℝ ↦ ((γ - 1) / (C * γ) * (H₀ - q ^ 2 / 2)) ^ (1 / (γ - 1)))
        (Set.Ioo 0 (Real.sqrt (2 * H₀))) :=
      hA.contDiffOn.rpow_const_of_ne fun q hq ↦
        (polytropic_enthalpy_factor_pos hC hγ hq).ne'
    have hρne : ∀ q ∈ Set.Ioo 0 (Real.sqrt (2 * H₀)),
        ((γ - 1) / (C * γ) * (H₀ - q ^ 2 / 2)) ^ (1 / (γ - 1)) ≠ 0 := fun q hq ↦
      (Real.rpow_pos_of_pos (polytropic_enthalpy_factor_pos hC hγ hq) _).ne'
    have hpow := hρcd.rpow_const_of_ne (p := (γ - 1) / 2) hρne
    have hmul : ContDiffOn ℝ ⊤
        (fun q ↦ Real.sqrt (C * γ) *
          (((γ - 1) / (C * γ) * (H₀ - q ^ 2 / 2)) ^ (1 / (γ - 1))) ^ ((γ - 1) / 2))
        (Set.Ioo 0 (Real.sqrt (2 * H₀))) := contDiffOn_const.mul hpow
    exact hmul.congr fun q _ ↦ isenSoundSpeed_def C γ _
  density_pos q hq := by
    have hpos : 0 < (γ - 1) / (C * γ) * (H₀ - q ^ 2 / 2) :=
      polytropic_enthalpy_factor_pos hC hγ hq
    exact Real.rpow_pos_of_pos hpos _
  soundSpeed_pos q hq := by
    rw [polytropicBernoulliEOS_soundSpeed_formula hC hγ hq]
    exact (polytropic_crit_data hC hγ hq).1
  hasDerivAt_density q hq := polytropicBernoulliEOS_hasDerivAt_density hC hγ hq
  hasDerivAt_pressureOfSpeed q hq := by
    have hρpos : 0 < ((γ - 1) / (C * γ) * (H₀ - q ^ 2 / 2)) ^ (1 / (γ - 1)) :=
      Real.rpow_pos_of_pos (polytropic_enthalpy_factor_pos hC hγ hq) _
    have hcomp := (hasDerivAt_isenPressure (C := C) (γ := γ) hρpos).comp q
      (polytropicBernoulliEOS_hasDerivAt_density hC hγ hq)
    refine hcomp.congr_deriv ?_
    set ρq := ((γ - 1) / (C * γ) * (H₀ - q ^ 2 / 2)) ^ (1 / (γ - 1))
    rw [← isenSoundSpeed_sq (mul_pos hC (by linarith)).le hρpos.le]
    have hcne : isenSoundSpeed C γ ρq ≠ 0 := (isenSoundSpeed_pos hC (by linarith) hρpos).ne'
    field_simp [hcne]
  subsonic_iff q hq := by
    rw [polytropicBernoulliEOS_soundSpeed_formula hC hγ hq]
    obtain ⟨hc_pos, hqCr_pos, hc2, hqCr2⟩ := polytropic_crit_data hC hγ hq
    have hq_pos : 0 < q := hq.1
    have hγ1 : 0 < γ + 1 := by linarith
    rw [div_lt_one hc_pos]
    constructor
    · intro hqc
      have hsq : q ^ 2 < Real.sqrt ((γ - 1) * (H₀ - q ^ 2 / 2)) ^ 2 := sq_lt_sq' (by linarith) hqc
      rw [hc2] at hsq
      have hq2 : q ^ 2 < Real.sqrt (2 * (γ - 1) / (γ + 1) * H₀) ^ 2 := by
        rw [hqCr2, div_mul_eq_mul_div, lt_div_iff₀ hγ1]; nlinarith
      nlinarith [hq_pos, hqCr_pos]
    · intro hqlt
      have hsq : q ^ 2 < Real.sqrt (2 * (γ - 1) / (γ + 1) * H₀) ^ 2 := sq_lt_sq' (by linarith) hqlt
      rw [hqCr2, div_mul_eq_mul_div, lt_div_iff₀ hγ1] at hsq
      have hqc2 : q ^ 2 < Real.sqrt ((γ - 1) * (H₀ - q ^ 2 / 2)) ^ 2 := by rw [hc2]; nlinarith
      nlinarith [hq_pos, hc_pos]
  supersonic_iff q hq := by
    rw [polytropicBernoulliEOS_soundSpeed_formula hC hγ hq]
    obtain ⟨hc_pos, hqCr_pos, hc2, hqCr2⟩ := polytropic_crit_data hC hγ hq
    have hq_pos : 0 < q := hq.1
    have hγ1 : 0 < γ + 1 := by linarith
    rw [one_lt_div hc_pos]
    constructor
    · intro hcq
      have hsq : Real.sqrt ((γ - 1) * (H₀ - q ^ 2 / 2)) ^ 2 < q ^ 2 := sq_lt_sq' (by linarith) hcq
      rw [hc2] at hsq
      have hq2 : Real.sqrt (2 * (γ - 1) / (γ + 1) * H₀) ^ 2 < q ^ 2 := by
        rw [hqCr2, div_mul_eq_mul_div, div_lt_iff₀ hγ1]; nlinarith
      nlinarith [hq_pos, hqCr_pos]
    · intro hqgt
      have hsq : Real.sqrt (2 * (γ - 1) / (γ + 1) * H₀) ^ 2 < q ^ 2 := sq_lt_sq' (by linarith) hqgt
      rw [hqCr2, div_mul_eq_mul_div, div_lt_iff₀ hγ1] at hsq
      have hqc2 : Real.sqrt ((γ - 1) * (H₀ - q ^ 2 / 2)) ^ 2 < q ^ 2 := by rw [hc2]; nlinarith
      nlinarith [hq_pos, hc_pos]

/-- Sound speed simplification on `(0, qMax)` for `polytropicBernoulliEOS`. -/
theorem polytropicBernoulliEOS_soundSpeed_eq {C γ H₀ : ℝ}
    (hC : 0 < C) (hγ : 1 < γ) (hH : 0 < H₀) {q : ℝ}
    (hq : q ∈ Set.Ioo 0 (polytropicBernoulliEOS C γ H₀ hC hγ hH).qMax) :
    (polytropicBernoulliEOS C γ H₀ hC hγ hH).soundSpeed q =
      Real.sqrt ((γ - 1) * (H₀ - q ^ 2 / 2)) :=
  polytropicBernoulliEOS_soundSpeed_formula hC hγ hq

/-- Diatomic air specialization ($C = 1$, $\gamma = 7 / 5$, $H_0 = 3$) of `polytropicBernoulliEOS`,
normalized so that the critical sonic speed is $q_{\mathrm{cr}} = 1$. -/
def airBernoulliEOS : BernoulliEOS :=
  polytropicBernoulliEOS 1 (7 / 5) 3 zero_lt_one (by norm_num) (by norm_num)

/-- Critical sonic speed of `airBernoulliEOS` is $q_{\mathrm{cr}} = 1$. -/
theorem airBernoulliEOS_qCr : airBernoulliEOS.qCr = 1 := by
  dsimp [airBernoulliEOS, polytropicBernoulliEOS]
  norm_num

/-- Maximal speed of `airBernoulliEOS` is $q_{\max} = \sqrt{6}$. -/
theorem airBernoulliEOS_qMax : airBernoulliEOS.qMax = Real.sqrt 6 := by
  dsimp [airBernoulliEOS, polytropicBernoulliEOS]
  norm_num

end BernoulliEquationOfState

/-! ### 3. Airfoil Geometry and Slip Boundary Condition -/

section AirfoilGeometry

/-- Smooth symmetric upper airfoil profile $y = f(x)$ on $[-1, 1]$ with $f(-x) = f(x)$,
$f > 0$ on $(-1, 1)$, $f(\pm 1) = 0$, and $f$ concave on $[-1, 1]$. -/
@[ext]
structure AirfoilProfile where
  /-- Graph height function $f : \mathbb{R} \to \mathbb{R}$ describing the airfoil over $[-1, 1]$.
  -/
  f : ℝ → ℝ
  /-- Global smoothness of the profile function $f$. -/
  smooth : ContDiff ℝ ⊤ f
  /-- Symmetry of the airfoil profile: $f(-x) = f(x)$. -/
  even : ∀ x : ℝ, f (-x) = f x
  /-- Concavity of $f$ on the chord interval $[-1, 1]$. -/
  concave : ConcaveOn ℝ (Set.Icc (-1) 1) f
  /-- Strict positivity of $f$ on the open chord $(-1, 1)$. -/
  pos_on_Ioo : ∀ x ∈ Set.Ioo (-1) 1, 0 < f x
  /-- Leading/trailing endpoint vanishing $f(1) = 0$. -/
  eval_one : f 1 = 0
  /-- Leading/trailing endpoint vanishing $f(-1) = 0$. -/
  eval_neg_one : f (-1) = 0

/-- Concrete non-degenerate parabolic airfoil profile $f(x) = 1 - x^2$ on $[-1, 1]$. -/
def parabolicAirfoil : AirfoilProfile where
  f x := 1 - x ^ 2
  smooth := by
    have h1 : ContDiff ℝ ⊤ (fun _ : ℝ ↦ (1 : ℝ)) := contDiff_const
    exact h1.sub (contDiff_id.pow 2)
  even x := by ring
  concave := by
    refine ⟨convex_Icc (-1) 1, fun x _ y _ a b ha hb hab ↦ ?_⟩
    simp only [smul_eq_mul]
    have hnn : 0 ≤ a * b * (x - y) ^ 2 := mul_nonneg (mul_nonneg ha hb) (sq_nonneg (x - y))
    have h1 : a ^ 2 = a - a * b := by
      calc a ^ 2 = a * (a + b) - a * b := by ring
        _ = a * 1 - a * b := by rw [hab]
        _ = a - a * b := by ring
    have h2 : b ^ 2 = b - a * b := by
      calc b ^ 2 = b * (a + b) - a * b := by ring
        _ = b * 1 - a * b := by rw [hab]
        _ = b - a * b := by ring
    nlinarith
  pos_on_Ioo x hx := by
    have hlt : |x| < 1 := abs_lt.mpr hx
    have hsq : x ^ 2 < 1 := by nlinarith [abs_nonneg x, sq_abs x]
    linarith
  eval_one := by norm_num
  eval_neg_one := by norm_num

/-- Open airfoil curve $\mathcal{P} = \{(x, y) \mid |x| < 1,\; y = f(x)\}$. -/
def airfoilCurve (P : AirfoilProfile) : Set (ℝ × ℝ) :=
  {p | |p.1| < 1 ∧ p.2 = P.f p.1}

/-- Initial boundary hypersurface $\Sigma = \mathcal{P} \cup \{(x, y) \mid y = 0,\; |x| \ge 1\}$.
-/
def airfoilInitialSurface (P : AirfoilProfile) : Set (ℝ × ℝ) :=
  airfoilCurve P ∪ {p | p.2 = 0 ∧ 1 ≤ |p.1|}

/-- Upper domain $\mathcal{D} = \{(x, y) \mid (|x| \ge 1 \land y \ge 0) \lor
(|x| < 1 \land y \ge f(x))\}$. -/
def airfoilDomain (P : AirfoilProfile) : Set (ℝ × ℝ) :=
  {p | (1 ≤ |p.1| ∧ 0 ≤ p.2) ∨ (|p.1| < 1 ∧ P.f p.1 ≤ p.2)}

/-- Parametric point on the initial surface $\Sigma$ indexed by $x \in \mathbb{R}$. -/
def airfoilSurfacePoint (P : AirfoilProfile) (x : ℝ) : ℝ × ℝ :=
  if |x| < 1 then (x, P.f x) else (x, 0)

/-- Upward unit normal vector to $\Sigma$ at `airfoilSurfacePoint P x`. -/
def airfoilUnitNormal (P : AirfoilProfile) (x : ℝ) : ℝ × ℝ :=
  if |x| < 1 then
    (-deriv P.f x / Real.sqrt (1 + deriv P.f x ^ 2),
      1 / Real.sqrt (1 + deriv P.f x ^ 2))
  else (0, 1)

/-- Impermeability (slip) boundary condition $\left.\partial_n \varphi\right|_\Sigma = 0$,
asserting orthogonality of $\nabla \varphi$ to `airfoilUnitNormal P x` along $\Sigma$. -/
def SatisfiesAirfoilSlipBC (P : AirfoilProfile) (φ : ℝ × ℝ → ℝ) : Prop :=
  ∀ x : ℝ,
    (potentialGrad φ (airfoilSurfacePoint P x)).1 * (airfoilUnitNormal P x).1 +
      (potentialGrad φ (airfoilSurfacePoint P x)).2 * (airfoilUnitNormal P x).2 = 0

/-- Uniform horizontal flow potential $\varphi_K(x, y) = K x$ of constant speed $K$. -/
def uniformPotential (K : ℝ) (p : ℝ × ℝ) : ℝ := K * p.1

theorem airfoilCurve_def (P : AirfoilProfile) :
    airfoilCurve P = {p | |p.1| < 1 ∧ p.2 = P.f p.1} := rfl

theorem airfoilInitialSurface_def (P : AirfoilProfile) :
    airfoilInitialSurface P = airfoilCurve P ∪ {p | p.2 = 0 ∧ 1 ≤ |p.1|} := rfl

theorem airfoilDomain_def (P : AirfoilProfile) :
    airfoilDomain P = {p | (1 ≤ |p.1| ∧ 0 ≤ p.2) ∨ (|p.1| < 1 ∧ P.f p.1 ≤ p.2)} := rfl

theorem airfoilSurfacePoint_def (P : AirfoilProfile) (x : ℝ) :
    airfoilSurfacePoint P x = if |x| < 1 then (x, P.f x) else (x, 0) := rfl

theorem airfoilUnitNormal_def (P : AirfoilProfile) (x : ℝ) :
    airfoilUnitNormal P x =
      if |x| < 1 then
        (-deriv P.f x / Real.sqrt (1 + deriv P.f x ^ 2),
          1 / Real.sqrt (1 + deriv P.f x ^ 2))
      else (0, 1) := rfl

theorem SatisfiesAirfoilSlipBC_def (P : AirfoilProfile) (φ : ℝ × ℝ → ℝ) :
    SatisfiesAirfoilSlipBC P φ ↔
      ∀ x : ℝ,
        (potentialGrad φ (airfoilSurfacePoint P x)).1 * (airfoilUnitNormal P x).1 +
          (potentialGrad φ (airfoilSurfacePoint P x)).2 * (airfoilUnitNormal P x).2 = 0 :=
  Iff.rfl

theorem uniformPotential_def (K : ℝ) (p : ℝ × ℝ) : uniformPotential K p = K * p.1 := rfl

@[simp, grind =]
theorem uniformPotential_apply (K : ℝ) (p : ℝ × ℝ) : uniformPotential K p = K * p.1 := rfl

/-- The image of `airfoilSurfacePoint P` equals `airfoilInitialSurface P`. -/
theorem range_airfoilSurfacePoint_eq (P : AirfoilProfile) :
    Set.range (airfoilSurfacePoint P) = airfoilInitialSurface P := by
  ext ⟨x, y⟩
  simp only [Set.mem_range, airfoilInitialSurface_def, airfoilCurve_def, Set.mem_union,
    Set.mem_ofPred_eq, airfoilSurfacePoint_def]
  constructor
  · rintro ⟨t, ht⟩
    split_ifs at ht with hlt
    · left; obtain ⟨rfl, rfl⟩ := Prod.mk.inj ht; exact ⟨hlt, rfl⟩
    · right; obtain ⟨rfl, rfl⟩ := Prod.mk.inj ht; exact ⟨rfl, le_of_not_gt hlt⟩
  · rintro (⟨hlt, rfl⟩ | ⟨rfl, hge⟩)
    · refine ⟨x, ?_⟩
      simp [hlt]
    · refine ⟨x, ?_⟩
      simp [not_lt.mpr hge]

/-- `airfoilInitialSurface P` is contained in `airfoilDomain P`. -/
theorem airfoilInitialSurface_subset_airfoilDomain (P : AirfoilProfile) :
    airfoilInitialSurface P ⊆ airfoilDomain P := by
  rintro ⟨x, y⟩ (⟨hlt, hy⟩ | ⟨hy, hge⟩)
  · right; exact ⟨hlt, hy.ge⟩
  · left; exact ⟨hge, hy.ge⟩

/-- `airfoilUnitNormal P x` has unit Euclidean length for every $x \in \mathbb{R}$. -/
theorem airfoilUnitNormal_sq_norm (P : AirfoilProfile) (x : ℝ) :
    (airfoilUnitNormal P x).1 ^ 2 + (airfoilUnitNormal P x).2 ^ 2 = 1 := by
  rw [airfoilUnitNormal_def]
  split_ifs
  · have hpos : 0 < 1 + deriv P.f x ^ 2 := by positivity
    have hsq : Real.sqrt (1 + deriv P.f x ^ 2) ^ 2 = 1 + deriv P.f x ^ 2 :=
      Real.sq_sqrt hpos.le
    have hne : Real.sqrt (1 + deriv P.f x ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
    field_simp [hne]
    linarith
  · norm_num

end AirfoilGeometry

end Papers.arxiv_2312_17408
