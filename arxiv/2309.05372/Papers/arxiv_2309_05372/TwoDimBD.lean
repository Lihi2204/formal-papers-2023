module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. Ibraguimov, E. Zakirov, I. Indrupskiy,
   D. Anikeev, A. Zhaglova, "Peaceman Well Block Problem For Time-Dependent Flows of
   Compressible Fluid", arXiv:2309.05372v1, https://arxiv.org/abs/2309.05372v1. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.RadonTransform.BesselZero
public import PaperLib.Analysis.PlanarElasticScattering.CylindricalWave.WeberBessel
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Two-Dimensional Radial Boundary-Dominated Material Balance

Formalizes Section 4 (*Linear Boundary Dominate Material Balance*) of Ibraguimov, Zakirov,
Indrupskiy, Anikeev, and Zhaglova, *Peaceman Well Block Problem For Time-Dependent Flows of
Compressible Fluid* (`arXiv:2309.05372`): the 2-D boundary-dominated material balance equation,
the time-independence assumptions on well-block pressure and production ratios, the radial
Helmholtz Sturm–Liouville eigenmode built from Bessel functions `J_0` and `Y_0` (`N_0`), the
transcendental eigenvalue determinant condition, verification of the parabolic IBVP and
material-balance assumptions, the Sturm–Liouville Green flux identity, and the asymptotic
material balance relation as `τ → 0`.

## Main declarations

- `Is2DBDMaterialBalance`: finite-difference material balance equation in the 2-D
  boundary-dominated regime (`\eqref{basic-MB-PSS-Linear case-1}`).
- `Is2DBDAssumptions`: time-independence constraints A-1, A-2, and A-3
  (Assumption `\ref{BD-assump for MB eq}`, `\eqref{q/p1}`–`\eqref{p0s+/p0s}`).
- `bd2DRadialEigenmode`: radial Helmholtz eigenmode `\varphi_0(r)` in terms of `J_0` and `Y_0`
  (`\eqref{varphi-r-sol}`).
- `IsBD2DEigenvalueDet`: transcendental eigenvalue determinant condition (`\eqref{determ_0}`).
- `bd2DRadialPressure`: fundamental separable pressure mode `u_0(r, t)`
  (`\eqref{basic-anal-bdd-sol}`, `\eqref{problem-sol}`).
- `bd2DRadialEigenmode_well_zero`, `bd2DRadialEigenmode_ext_neumann`,
  `bd2DRadialEigenmode_sturmLiouville`: boundary conditions and Sturm–Liouville ODE
  (`\eqref{eq-SL}`–`\eqref{eq-SL-cond}`).
- `bd2DRadialPressure_pde`: verification of the 2-D radial diffusion PDE (`\eqref{ss-pde}`).
- `bd2DRadialPressure_satisfies_assumptions`: verification of A-1, A-2, and A-3 for the
  radial eigenmode pressure.
- `bd2DRadialEigenmode_flux_integral`, `bd2DRadial_asymptotic_mb`: Green flux integral
  identity and the `τ → 0` material balance relation (`\eqref{BD-eq-for-R0}`).

## Source correspondence

- `Archive-RUDN-NNP.tex` (lines 1190–1305):
  - Material balance `\eqref{basic-MB-PSS-Linear case-1}` (line 1195).
  - Assumption `\ref{BD-assump for MB eq}` and `\eqref{q/p1}`–`\eqref{p0s+/p0s}` (lines 1199–1225).
  - Boundary-dominated IBVP `\eqref{ss-pde}`–`\eqref{well-BC}` (lines 1227–1231) and separable
    mode `\eqref{basic-anal-bdd-sol}` (line 1236).
  - Sturm–Liouville eigenproblem `\eqref{eigen-eq}`–`\eqref{eigen-ext-bound-cond}` and
    `\eqref{eq-SL}`–`\eqref{eq-SL-cond}` (lines 1241–1245, 1265–1268).
  - Radial Bessel–Neumann eigenmode `\eqref{varphi-r-sol}` (line 1273), determinant condition
    `\eqref{determ_0}` (line 1278), and pressure mode `\eqref{problem-sol}` (line 1284).
  - Verification substitutions (lines 1289–1292), integral relation `\eqref{BD-eq-for-R0}`
    (line 1262), and Remark (lines 1296–1304).
-/

public section

namespace Papers.arxiv_2309_05372

open Filter Topology

/-- Two-dimensional boundary-dominated finite-difference material balance equation
(`\eqref{basic-MB-PSS-Linear case-1}`) with transmissivity `K`, well-block area `V_0`,
reservoir thickness `h`, and time step `τ` under `\phi c_p = 1`. -/
def Is2DBDMaterialBalance (K V_0 h τ : ℝ) (p_0 p_1 q : ℝ → ℝ) : Prop :=
  ∀ s : ℝ, -4 * K * (p_0 s - p_1 s) + q s / h = V_0 * ((p_0 (s + τ) - p_0 s) / τ)

/-- Time-independence assumptions A-1, A-2, and A-3 (Assumption `\ref{BD-assump for MB eq}`,
`\eqref{q/p1}`–`\eqref{p0s+/p0s}`) ensuring a time-independent Peaceman radius in the
boundary-dominated regime. -/
def Is2DBDAssumptions (p_0 p_1 q : ℝ → ℝ) (C_1 C_2 C_3 : ℝ) : Prop :=
  (∀ s : ℝ, q s / p_1 s = C_1) ∧
  (∀ s : ℝ, p_0 s / p_1 s = C_2) ∧
  (∀ s : ℝ, Tendsto (fun τ : ℝ ↦ τ⁻¹ * (p_0 (s + τ) / p_0 s - 1))
    (nhdsWithin 0 {0}ᶜ) (nhds C_3))

/-- Radial Helmholtz Sturm–Liouville eigenmode `\varphi_0(r)` (`\eqref{varphi-r-sol}`) built
from Bessel functions of the first and second kinds `J_0` and `Y_0` (`N_0`). -/
@[expose] noncomputable def bd2DRadialEigenmode (r_w lam r : ℝ) : ℝ :=
  Real.besselJ 0 (Real.sqrt lam * r_w) * Real.besselYInt 0 (Real.sqrt lam * r) -
    Real.besselYInt 0 (Real.sqrt lam * r_w) * Real.besselJ 0 (Real.sqrt lam * r)

/-- Unapplied definitional equality for `bd2DRadialEigenmode`. -/
theorem bd2DRadialEigenmode_def (r_w lam : ℝ) :
    bd2DRadialEigenmode r_w lam = fun r : ℝ ↦
      Real.besselJ 0 (Real.sqrt lam * r_w) * Real.besselYInt 0 (Real.sqrt lam * r) -
        Real.besselYInt 0 (Real.sqrt lam * r_w) * Real.besselJ 0 (Real.sqrt lam * r) :=
  rfl

/-- Applied definitional equality for `bd2DRadialEigenmode`. -/
@[simp]
theorem bd2DRadialEigenmode_apply (r_w lam r : ℝ) :
    bd2DRadialEigenmode r_w lam r =
      Real.besselJ 0 (Real.sqrt lam * r_w) * Real.besselYInt 0 (Real.sqrt lam * r) -
        Real.besselYInt 0 (Real.sqrt lam * r_w) * Real.besselJ 0 (Real.sqrt lam * r) :=
  rfl

/-- Transcendental eigenvalue determinant condition (`\eqref{determ_0}`) enforcing the
homogeneous Neumann boundary condition at the exterior radius `r = r_e`. -/
def IsBD2DEigenvalueDet (r_w r_e lam : ℝ) : Prop :=
  Real.besselYInt 0 (Real.sqrt lam * r_w) * deriv (Real.besselJ 0) (Real.sqrt lam * r_e) -
    deriv (Real.besselYInt 0) (Real.sqrt lam * r_e) * Real.besselJ 0 (Real.sqrt lam * r_w) = 0

@[simp]
theorem isBD2DEigenvalueDet_iff (r_w r_e lam : ℝ) :
    IsBD2DEigenvalueDet r_w r_e lam ↔
      Real.besselYInt 0 (Real.sqrt lam * r_w) *
          deriv (Real.besselJ 0) (Real.sqrt lam * r_e) -
        deriv (Real.besselYInt 0) (Real.sqrt lam * r_e) *
          Real.besselJ 0 (Real.sqrt lam * r_w) = 0 := by
  unfold IsBD2DEigenvalueDet
  rfl

/-- Fundamental separable pressure mode `u_0(r, t) = \exp(-\lambda K t) \varphi_0(r)`
(`\eqref{basic-anal-bdd-sol}`, `\eqref{problem-sol}`). -/
@[expose] noncomputable def bd2DRadialPressure (K r_w lam r t : ℝ) : ℝ :=
  Real.exp (-lam * K * t) * bd2DRadialEigenmode r_w lam r

/-- Unapplied definitional equality for `bd2DRadialPressure`. -/
theorem bd2DRadialPressure_def (K r_w lam r : ℝ) :
    bd2DRadialPressure K r_w lam r = fun t : ℝ ↦
      Real.exp (-lam * K * t) * bd2DRadialEigenmode r_w lam r :=
  rfl

/-- Applied definitional equality for `bd2DRadialPressure`. -/
@[simp]
theorem bd2DRadialPressure_apply (K r_w lam r t : ℝ) :
    bd2DRadialPressure K r_w lam r t =
      Real.exp (-lam * K * t) * bd2DRadialEigenmode r_w lam r :=
  rfl

/-- The radial eigenmode vanishes identically at the wellbore radius `r = r_w`
(`\eqref{eigen-well-cond}`, `\eqref{eq-SL-cond}`). -/
theorem bd2DRadialEigenmode_well_zero (r_w lam : ℝ) :
    bd2DRadialEigenmode r_w lam r_w = 0 := by
  simp [mul_comm]

private theorem hasDerivAt_besselJ_zero_scale {a r : ℝ} :
    HasDerivAt (fun ρ : ℝ ↦ Real.besselJ 0 (a * ρ))
      (deriv (Real.besselJ 0) (a * r) * a) r := by
  have hd : DifferentiableAt ℝ (Real.besselJ 0) (a * r) :=
    (Real.hasDerivAt_besselJ_zero (a * r)).differentiableAt
  have hlin : HasDerivAt (fun ρ : ℝ ↦ a * ρ) a r := by
    simpa using (hasDerivAt_id r).const_mul a
  exact hd.hasDerivAt.comp r hlin

private theorem hasDerivAt_besselYInt_zero_scale {a r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    HasDerivAt (fun ρ : ℝ ↦ Real.besselYInt 0 (a * ρ))
      (deriv (Real.besselYInt 0) (a * r) * a) r := by
  have hd : DifferentiableAt ℝ (Real.besselYInt 0) (a * r) :=
    (Real.hasDerivAt_besselYInt_zero (mul_pos ha hr)).differentiableAt
  have hlin : HasDerivAt (fun ρ : ℝ ↦ a * ρ) a r := by
    simpa using (hasDerivAt_id r).const_mul a
  exact hd.hasDerivAt.comp r hlin

private theorem hasDerivAt_bd2DRadialEigenmode {r_w lam r : ℝ} (hlam : 0 < lam) (hr : 0 < r) :
    HasDerivAt (bd2DRadialEigenmode r_w lam)
      (Real.sqrt lam *
        (Real.besselJ 0 (Real.sqrt lam * r_w) * deriv (Real.besselYInt 0) (Real.sqrt lam * r) -
          Real.besselYInt 0 (Real.sqrt lam * r_w) * deriv (Real.besselJ 0) (Real.sqrt lam * r)))
      r := by
  have ha : 0 < Real.sqrt lam := Real.sqrt_pos.mpr hlam
  have h1 := (hasDerivAt_besselYInt_zero_scale ha hr).const_mul
    (Real.besselJ 0 (Real.sqrt lam * r_w))
  have h2 := (hasDerivAt_besselJ_zero_scale (a := Real.sqrt lam) (r := r)).const_mul
    (Real.besselYInt 0 (Real.sqrt lam * r_w))
  convert h1.sub h2 using 1
  · rfl
  · ring

/-- First radial derivative of `bd2DRadialEigenmode` at `r > 0` for `lam > 0`. -/
theorem deriv_bd2DRadialEigenmode {r_w lam r : ℝ} (hlam : 0 < lam) (hr : 0 < r) :
    deriv (bd2DRadialEigenmode r_w lam) r =
      Real.sqrt lam *
        (Real.besselJ 0 (Real.sqrt lam * r_w) * deriv (Real.besselYInt 0) (Real.sqrt lam * r) -
          Real.besselYInt 0 (Real.sqrt lam * r_w) * deriv (Real.besselJ 0) (Real.sqrt lam * r)) :=
  (hasDerivAt_bd2DRadialEigenmode hlam hr).deriv

/-- Homogeneous Neumann boundary condition `\partial_r \varphi_0(r_e) = 0` at `r = r_e`
under the determinant condition `\eqref{determ_0}` (`\eqref{eigen-ext-bound-cond}`,
`\eqref{eq-SL-cond}`). -/
theorem bd2DRadialEigenmode_ext_neumann {r_w r_e lam : ℝ}
    (hlam : 0 < lam) (hre : 0 < r_e) (hdet : IsBD2DEigenvalueDet r_w r_e lam) :
    deriv (bd2DRadialEigenmode r_w lam) r_e = 0 := by
  rw [deriv_bd2DRadialEigenmode hlam hre]
  unfold IsBD2DEigenvalueDet at hdet
  linear_combination -Real.sqrt lam * hdet

private theorem hasDerivAt_deriv_besselJ_zero_scale {a r : ℝ} :
    HasDerivAt (fun ρ : ℝ ↦ deriv (Real.besselJ 0) (a * ρ))
      (deriv (deriv (Real.besselJ 0)) (a * r) * a) r := by
  have hderiv_eq : deriv (Real.besselJ 0) = fun x : ℝ ↦ -Real.besselJ 1 x :=
    funext Real.deriv_besselJ_zero
  have hd : DifferentiableAt ℝ (deriv (Real.besselJ 0)) (a * r) := by
    rw [hderiv_eq]
    have hc1 : ContDiff ℝ (↑(⊤ : ℕ∞)) (Real.besselJ 1) := by
      simpa using Real.contDiff_besselJ_natCast 1
    exact (hc1.differentiable (by simp)).differentiableAt.neg
  have hlin : HasDerivAt (fun ρ : ℝ ↦ a * ρ) a r := by
    simpa using (hasDerivAt_id r).const_mul a
  exact hd.hasDerivAt.comp r hlin

private theorem hasDerivAt_deriv_besselYInt_zero_scale {a r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    HasDerivAt (fun ρ : ℝ ↦ deriv (Real.besselYInt 0) (a * ρ))
      (deriv (deriv (Real.besselYInt 0)) (a * r) * a) r := by
  have hz : 0 < a * r := mul_pos ha hr
  have hc1 : DifferentiableAt ℝ (fun x : ℝ ↦ -Real.besselYInt 1 x) (a * r) :=
    ((Real.contDiffAt_besselYInt 1 hz).differentiableAt (by simp)).neg
  have heq : deriv (Real.besselYInt 0) =ᶠ[𝓝 (a * r)] fun x : ℝ ↦ -Real.besselYInt 1 x := by
    filter_upwards [Ioi_mem_nhds hz] with x hx
    exact Real.deriv_besselYInt_zero hx
  have hd : DifferentiableAt ℝ (deriv (Real.besselYInt 0)) (a * r) :=
    hc1.congr_of_eventuallyEq heq
  have hlin : HasDerivAt (fun ρ : ℝ ↦ a * ρ) a r := by
    simpa using (hasDerivAt_id r).const_mul a
  exact hd.hasDerivAt.comp r hlin

private theorem hasDerivAt_deriv_bd2DRadialEigenmode {r_w lam r : ℝ} (hlam : 0 < lam) (hr : 0 < r) :
    HasDerivAt (deriv (bd2DRadialEigenmode r_w lam))
      (Real.sqrt lam ^ 2 *
        (Real.besselJ 0 (Real.sqrt lam * r_w) *
            deriv (deriv (Real.besselYInt 0)) (Real.sqrt lam * r) -
          Real.besselYInt 0 (Real.sqrt lam * r_w) *
            deriv (deriv (Real.besselJ 0)) (Real.sqrt lam * r)))
      r := by
  have ha : 0 < Real.sqrt lam := Real.sqrt_pos.mpr hlam
  let g : ℝ → ℝ := fun ρ ↦
    Real.sqrt lam *
      (Real.besselJ 0 (Real.sqrt lam * r_w) * deriv (Real.besselYInt 0) (Real.sqrt lam * ρ) -
        Real.besselYInt 0 (Real.sqrt lam * r_w) * deriv (Real.besselJ 0) (Real.sqrt lam * ρ))
  have h1 := (hasDerivAt_deriv_besselYInt_zero_scale ha hr).const_mul
    (Real.besselJ 0 (Real.sqrt lam * r_w))
  have h2 := (hasDerivAt_deriv_besselJ_zero_scale (a := Real.sqrt lam) (r := r)).const_mul
    (Real.besselYInt 0 (Real.sqrt lam * r_w))
  have hg : HasDerivAt g
      (Real.sqrt lam ^ 2 *
        (Real.besselJ 0 (Real.sqrt lam * r_w) *
            deriv (deriv (Real.besselYInt 0)) (Real.sqrt lam * r) -
          Real.besselYInt 0 (Real.sqrt lam * r_w) *
            deriv (deriv (Real.besselJ 0)) (Real.sqrt lam * r)))
      r := by
    convert (h1.sub h2).const_mul (Real.sqrt lam) using 1
    ring
  have heq : deriv (bd2DRadialEigenmode r_w lam) =ᶠ[𝓝 r] g := by
    filter_upwards [Ioi_mem_nhds hr] with ρ hρ
    exact deriv_bd2DRadialEigenmode hlam hρ
  exact hg.congr_of_eventuallyEq heq

private theorem hasDerivAt_mul_deriv_bd2DRadialEigenmode {r_w lam r : ℝ}
    (hlam : 0 < lam) (hr : 0 < r) :
    HasDerivAt (fun ρ : ℝ ↦ ρ * deriv (bd2DRadialEigenmode r_w lam) ρ)
      (-lam * r * bd2DRadialEigenmode r_w lam r) r := by
  have ha : 0 < Real.sqrt lam := Real.sqrt_pos.mpr hlam
  have hz : 0 < Real.sqrt lam * r := mul_pos ha hr
  have hasq : Real.sqrt lam ^ 2 = lam := Real.sq_sqrt hlam.le
  have hprod := (hasDerivAt_id r).mul (hasDerivAt_deriv_bd2DRadialEigenmode (r_w := r_w) hlam hr)
  have hJ : Real.sqrt lam * r * deriv (deriv (Real.besselJ 0)) (Real.sqrt lam * r) +
      deriv (Real.besselJ 0) (Real.sqrt lam * r) +
      Real.sqrt lam * r * Real.besselJ 0 (Real.sqrt lam * r) = 0 :=
    Real.besselJ_zero_ode (Real.sqrt lam * r)
  have hYsq : (Real.sqrt lam * r) ^ 2 * deriv (deriv (Real.besselYInt 0)) (Real.sqrt lam * r) +
      (Real.sqrt lam * r) * deriv (Real.besselYInt 0) (Real.sqrt lam * r) +
      ((Real.sqrt lam * r) ^ 2 - (0 : ℝ) ^ 2) * Real.besselYInt 0 (Real.sqrt lam * r) = 0 := by
    simpa using Real.sq_mul_deriv_deriv_besselYInt_add 0 hz
  have hY : Real.sqrt lam * r * deriv (deriv (Real.besselYInt 0)) (Real.sqrt lam * r) +
      deriv (Real.besselYInt 0) (Real.sqrt lam * r) +
      Real.sqrt lam * r * Real.besselYInt 0 (Real.sqrt lam * r) = 0 := by
    apply mul_left_cancel₀ hz.ne'
    linear_combination hYsq
  convert hprod using 1
  · rfl
  · rw [deriv_bd2DRadialEigenmode hlam hr]
    simp only [id_eq, one_mul, bd2DRadialEigenmode_apply]
    have hcomb :
        Real.sqrt lam *
            (Real.besselJ 0 (Real.sqrt lam * r_w) *
                deriv (Real.besselYInt 0) (Real.sqrt lam * r) -
              Real.besselYInt 0 (Real.sqrt lam * r_w) *
                deriv (Real.besselJ 0) (Real.sqrt lam * r)) +
          r *
            (Real.sqrt lam ^ 2 *
              (Real.besselJ 0 (Real.sqrt lam * r_w) *
                  deriv (deriv (Real.besselYInt 0)) (Real.sqrt lam * r) -
                Real.besselYInt 0 (Real.sqrt lam * r_w) *
                  deriv (deriv (Real.besselJ 0)) (Real.sqrt lam * r))) =
        -(Real.sqrt lam ^ 2) * r *
          (Real.besselJ 0 (Real.sqrt lam * r_w) * Real.besselYInt 0 (Real.sqrt lam * r) -
            Real.besselYInt 0 (Real.sqrt lam * r_w) * Real.besselJ 0 (Real.sqrt lam * r)) := by
      linear_combination
        Real.sqrt lam * Real.besselJ 0 (Real.sqrt lam * r_w) * hY -
          Real.sqrt lam * Real.besselYInt 0 (Real.sqrt lam * r_w) * hJ
    rw [hcomb, hasq]

/-- Radial Helmholtz Sturm–Liouville equation (`\eqref{eq-SL}`, `\eqref{eigen-eq}`) satisfied by
`bd2DRadialEigenmode` for `lam > 0` and `r > 0`. -/
theorem bd2DRadialEigenmode_sturmLiouville {r_w lam r : ℝ} (hlam : 0 < lam) (hr : 0 < r) :
    (1 / r) * deriv (fun ρ : ℝ ↦ ρ * deriv (bd2DRadialEigenmode r_w lam) ρ) r +
      lam * bd2DRadialEigenmode r_w lam r = 0 := by
  rw [(hasDerivAt_mul_deriv_bd2DRadialEigenmode hlam hr).deriv]
  field_simp [hr.ne']
  ring

/-- The separable pressure mode `bd2DRadialPressure` solves the 2-D radial parabolic diffusion
PDE `\eqref{ss-pde}` (`K \Delta u_0 = \partial_t u_0` with `\phi c_p = 1`) for `lam > 0` and
`r > 0`. -/
theorem bd2DRadialPressure_pde {K r_w lam r t : ℝ} (hlam : 0 < lam) (hr : 0 < r) :
    K * ((1 / r) * deriv (fun ρ : ℝ ↦
        ρ * deriv (fun ρ' : ℝ ↦ bd2DRadialPressure K r_w lam ρ' t) ρ) r) =
      deriv (bd2DRadialPressure K r_w lam r) t := by
  have hinner :
      (fun ρ : ℝ ↦ ρ * deriv (fun ρ' : ℝ ↦ bd2DRadialPressure K r_w lam ρ' t) ρ) =
        fun ρ : ℝ ↦ Real.exp (-lam * K * t) * (ρ * deriv (bd2DRadialEigenmode r_w lam) ρ) := by
    ext ρ
    have hfun : (fun ρ' : ℝ ↦ bd2DRadialPressure K r_w lam ρ' t) =
        fun ρ' : ℝ ↦ Real.exp (-lam * K * t) * bd2DRadialEigenmode r_w lam ρ' := rfl
    rw [hfun, deriv_const_mul_field]
    ring
  rw [hinner, deriv_const_mul_field]
  have hsl := bd2DRadialEigenmode_sturmLiouville (r_w := r_w) hlam hr
  have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (-lam * K * s))
      (Real.exp (-lam * K * t) * (-lam * K)) t := by
    simpa [Function.comp_def] using (Real.hasDerivAt_exp (-lam * K * t)).comp t
      ((hasDerivAt_id t).const_mul (-lam * K))
  have ht : HasDerivAt (bd2DRadialPressure K r_w lam r)
      (-lam * K * Real.exp (-lam * K * t) * bd2DRadialEigenmode r_w lam r) t := by
    convert hexp.mul_const (bd2DRadialEigenmode r_w lam r) using 1
    · rfl
    · ring
  rw [ht.deriv]
  linear_combination K * Real.exp (-lam * K * t) * hsl

/-- Verification that the fundamental separable pressure mode (`\eqref{problem-sol}`) satisfies
all three conditions A-1, A-2, and A-3 of `Is2DBDAssumptions`
(Assumption `\ref{BD-assump for MB eq}`, lines 1289–1292) with `s`-independent constants. -/
theorem bd2DRadialPressure_satisfies_assumptions {K r_w lam Δ R_0 : ℝ}
    (hΔ : bd2DRadialEigenmode r_w lam Δ ≠ 0)
    (hR0 : bd2DRadialEigenmode r_w lam R_0 ≠ 0) :
    Is2DBDAssumptions
      (fun s : ℝ ↦ bd2DRadialPressure K r_w lam R_0 s)
      (fun s : ℝ ↦ bd2DRadialPressure K r_w lam Δ s)
      (fun s : ℝ ↦ -2 * Real.pi * r_w * K *
        deriv (fun ρ : ℝ ↦ bd2DRadialPressure K r_w lam ρ s) r_w)
      (-2 * Real.pi * r_w * K * deriv (bd2DRadialEigenmode r_w lam) r_w /
        bd2DRadialEigenmode r_w lam Δ)
      (bd2DRadialEigenmode r_w lam R_0 / bd2DRadialEigenmode r_w lam Δ)
      (-lam * K) := by
  refine ⟨?_, ?_, ?_⟩
  · intro s
    dsimp only
    have hfun : (fun ρ : ℝ ↦ bd2DRadialPressure K r_w lam ρ s) =
        fun ρ : ℝ ↦ Real.exp (-lam * K * s) * bd2DRadialEigenmode r_w lam ρ := rfl
    rw [hfun, deriv_const_mul_field, bd2DRadialPressure_apply]
    have hexp : Real.exp (-lam * K * s) ≠ 0 := Real.exp_ne_zero _
    field_simp [hexp, hΔ]
  · intro s
    dsimp only [bd2DRadialPressure_apply]
    have hexp : Real.exp (-lam * K * s) ≠ 0 := Real.exp_ne_zero _
    field_simp [hexp, hΔ]
  · intro s
    have hderiv : HasDerivAt (fun τ : ℝ ↦ Real.exp (-lam * K * τ)) (-lam * K) 0 := by
      simpa [Function.comp_def] using (Real.hasDerivAt_exp (-lam * K * 0)).comp 0
        ((hasDerivAt_id (0 : ℝ)).const_mul (-lam * K))
    have hslope : Tendsto (fun τ : ℝ ↦ τ⁻¹ * (Real.exp (-lam * K * τ) - 1))
        (nhdsWithin 0 {0}ᶜ) (nhds (-lam * K)) := by
      simpa [hasDerivAt_iff_tendsto_slope_zero] using hderiv.tendsto_slope_zero
    refine hslope.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with τ (_ : τ ≠ 0)
    dsimp only [bd2DRadialPressure_apply]
    have hexp : Real.exp (-lam * K * s) ≠ 0 := Real.exp_ne_zero _
    have hmul : -lam * K * (s + τ) = -lam * K * s + -lam * K * τ := by ring
    rw [hmul, Real.exp_add]
    field_simp [hexp, hR0]

/-- Sturm–Liouville Green flux identity on `[r_w, r_e]` (`\eqref{BD-eq-for-R0}`):
integrating `r * \varphi_0(r)` over `[r_w, r_e]` using `\eqref{eq-SL}` and the exterior Neumann
condition `\eqref{determ_0}` yields `(r_w / \lambda) \varphi_0'(r_w)`. -/
theorem bd2DRadialEigenmode_flux_integral {r_w r_e lam : ℝ}
    (hlam : 0 < lam) (hrw : 0 < r_w) (hle : r_w ≤ r_e)
    (hdet : IsBD2DEigenvalueDet r_w r_e lam) :
    ∫ r in r_w..r_e, r * bd2DRadialEigenmode r_w lam r =
      (r_w / lam) * deriv (bd2DRadialEigenmode r_w lam) r_w := by
  have hre : 0 < r_e := lt_of_lt_of_le hrw hle
  let F : ℝ → ℝ := fun r ↦ -(1 / lam) * (r * deriv (bd2DRadialEigenmode r_w lam) r)
  have hF : ∀ r ∈ Set.uIcc r_w r_e,
      HasDerivAt F (r * bd2DRadialEigenmode r_w lam r) r := by
    intro r hr
    rw [Set.uIcc_of_le hle] at hr
    have hrpos : 0 < r := lt_of_lt_of_le hrw hr.1
    have hd := (hasDerivAt_mul_deriv_bd2DRadialEigenmode (r_w := r_w) hlam hrpos).const_mul
      (-(1 / lam))
    convert hd using 1
    field_simp [hlam.ne']
  have hint : IntervalIntegrable (fun r : ℝ ↦ r * bd2DRadialEigenmode r_w lam r)
      MeasureTheory.volume r_w r_e := by
    refine ContinuousOn.intervalIntegrable ?_
    intro r hr
    rw [Set.uIcc_of_le hle] at hr
    have hrpos : 0 < r := lt_of_lt_of_le hrw hr.1
    have ha : 0 < Real.sqrt lam := Real.sqrt_pos.mpr hlam
    have hJ : ContinuousAt (fun ρ : ℝ ↦ Real.besselJ 0 (Real.sqrt lam * ρ)) r := by
      have hc0 : Continuous (Real.besselJ 0) := by
        simpa using (Real.contDiff_besselJ_natCast 0).continuous
      exact hc0.continuousAt.comp (continuousAt_const.mul continuousAt_id)
    have hY : ContinuousAt (fun ρ : ℝ ↦ Real.besselYInt 0 (Real.sqrt lam * ρ)) r :=
      (Real.contDiffAt_besselYInt 0 (mul_pos ha hrpos)).continuousAt.comp
        (continuousAt_const.mul continuousAt_id)
    have hφ : ContinuousAt (bd2DRadialEigenmode r_w lam) r :=
      (continuousAt_const.mul hY).sub (continuousAt_const.mul hJ)
    exact (continuousAt_id.mul hφ).continuousWithinAt
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF hint]
  have hneumann := bd2DRadialEigenmode_ext_neumann hlam hre hdet
  dsimp only [F]
  rw [hneumann]
  field_simp [hlam.ne']
  ring

/-- Asymptotic `τ → 0` material balance identity (Remark, lines 1296–1304, and
`\eqref{BD-eq-for-R0}`) equating the net wellbore/block flux at `h = 1` with the time-derivative
storage rate for well-block area `V_0 = \Delta^2`. -/
theorem bd2DRadial_asymptotic_mb {K r_w lam Δ R_0 : ℝ} :
    (∀ s : ℝ,
      -4 * K * (bd2DRadialPressure K r_w lam R_0 s - bd2DRadialPressure K r_w lam Δ s) +
          (-2 * Real.pi * r_w * K *
            deriv (fun ρ : ℝ ↦ bd2DRadialPressure K r_w lam ρ s) r_w) / 1 =
        Δ ^ 2 * (-lam * K * bd2DRadialPressure K r_w lam R_0 s)) ↔
      -4 * K * (bd2DRadialEigenmode r_w lam R_0 - bd2DRadialEigenmode r_w lam Δ) -
          2 * Real.pi * r_w * K * deriv (bd2DRadialEigenmode r_w lam) r_w =
        -lam * K * Δ ^ 2 * bd2DRadialEigenmode r_w lam R_0 := by
  have hrewrite : ∀ s : ℝ,
      -4 * K * (bd2DRadialPressure K r_w lam R_0 s - bd2DRadialPressure K r_w lam Δ s) +
          (-2 * Real.pi * r_w * K *
            deriv (fun ρ : ℝ ↦ bd2DRadialPressure K r_w lam ρ s) r_w) / 1 -
        Δ ^ 2 * (-lam * K * bd2DRadialPressure K r_w lam R_0 s) =
      Real.exp (-lam * K * s) *
        (-4 * K * (bd2DRadialEigenmode r_w lam R_0 - bd2DRadialEigenmode r_w lam Δ) -
            2 * Real.pi * r_w * K * deriv (bd2DRadialEigenmode r_w lam) r_w -
          -lam * K * Δ ^ 2 * bd2DRadialEigenmode r_w lam R_0) := by
    intro s
    have hfun : (fun ρ : ℝ ↦ bd2DRadialPressure K r_w lam ρ s) =
        fun ρ : ℝ ↦ Real.exp (-lam * K * s) * bd2DRadialEigenmode r_w lam ρ := rfl
    rw [hfun, deriv_const_mul_field]
    simp only [bd2DRadialPressure_apply]
    ring
  constructor
  · intro h
    have hs := h 0
    have hr := hrewrite 0
    have hexp : Real.exp (-lam * K * 0) ≠ 0 := Real.exp_ne_zero _
    have hzero : Real.exp (-lam * K * 0) *
        (-4 * K * (bd2DRadialEigenmode r_w lam R_0 - bd2DRadialEigenmode r_w lam Δ) -
            2 * Real.pi * r_w * K * deriv (bd2DRadialEigenmode r_w lam) r_w -
          -lam * K * Δ ^ 2 * bd2DRadialEigenmode r_w lam R_0) = 0 := by
      linarith [hs, hr]
    rcases mul_eq_zero.mp hzero with h1 | h2
    · exact False.elim (hexp h1)
    · linarith
  · intro h s
    have hr := hrewrite s
    linear_combination hr + Real.exp (-lam * K * s) * h

end Papers.arxiv_2309_05372
