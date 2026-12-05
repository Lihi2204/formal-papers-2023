module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Johannes G. Borgqvist, Fredrik Ohlsson, Ruth E. Baker, "Energy translation symmetries and
dynamics of separable autonomous two-dimensional ODEs", arXiv:2302.10053 (v2),
https://arxiv.org/abs/2302.10053. Original paper copyright (c) 2023 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import PaperLib.Analysis.SpecialFunctions.LambertW
public import PaperLib.Analysis.SpecialFunctions.LambertWBranches
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2302_10053.LieSymmetry
public import Papers.arxiv_2302_10053.PlanarODE
public import Papers.arxiv_2302_10053.SeparableSymmetries

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The Lotka--Volterra Model: Symmetries, Lambert W Flows, and Extrema

This module formalizes the phase-plane structure of Section 3.2 and Figure 2 of Borgqvist,
Ohlsson, and Baker (`arXiv:2302.10053v2`), analyzing the dimensionless Lotka--Volterra
predator--prey ODE system via orthogonal phase-plane Lie symmetries, Lambert $W$ point
transformations (`Real.lambertW` and `Real.lambertWNeg`), group laws, trajectory invariance, and
species population extrema under standard Lean axioms. The parametric-integral time-domain lifts
and concrete Figure 2 witnesses live in `Papers.«arxiv-2302.10053».LotkaVolterraLifts`.

## Main declarations

* `Papers.«arxiv-2302.10053».lvFu`, `Papers.«arxiv-2302.10053».lvGu`,
  `Papers.«arxiv-2302.10053».lvFv`, `Papers.«arxiv-2302.10053».lvGv`,
  `Papers.«arxiv-2302.10053».lvOmegaU`, `Papers.«arxiv-2302.10053».lvOmegaV`: separable
  Lotka--Volterra reaction terms and phase-plane slope.
* `Papers.«arxiv-2302.10053».lvSu`, `Papers.«arxiv-2302.10053».lvSv`,
  `Papers.«arxiv-2302.10053».lvEnergy`: canonical coordinates and positive internal energy
  $H_{\mathrm{LV}}$.
* `Papers.«arxiv-2302.10053».lvZetaU`, `Papers.«arxiv-2302.10053».lvZetaV`,
  `Papers.«arxiv-2302.10053».lvGeneratorU`, `Papers.«arxiv-2302.10053».lvGeneratorV`,
  `Papers.«arxiv-2302.10053».lvFlowU`, `Papers.«arxiv-2302.10053».lvFlowV`: orthogonal
  phase-plane symmetries and Lambert-$W$ one-parameter point transformations.
* `Papers.«arxiv-2302.10053».lvUMin`, `Papers.«arxiv-2302.10053».lvUMax`,
  `Papers.«arxiv-2302.10053».lvVMin`, `Papers.«arxiv-2302.10053».lvVMax`: population extrema
  and energy-monotonicity characterizations.

## Source correspondence

* `eq:LV`, `eq:LV_phase_plane` -> `lvFu`, `lvGu`, `lvFv`, `lvGv`, `lvOmegaU`, `lvOmegaV`,
  `phasePlaneSlope_lv`
* Section 3.2 internal energy & Footnote 1 -> `lvSu`, `lvSv`, `lvEnergy`,
  `sepInternalEnergy_lv_eq_neg_lvEnergy`, `one_add_le_lvEnergy`, `lvEnergy_eq_one_add_iff`,
  `lvEnergy_pos`, `hasDerivAt_lvEnergy_autSol_eq_zero`, `hasDerivAt_lvEnergy_phaseSol_eq_zero`
* `eq:Y_LV` -> `lvZetaU`, `lvZetaV`, `lvGeneratorU`, `lvGeneratorV`,
  `isPhasePlaneSymmetryAt_lvGeneratorU`, `isPhasePlaneSymmetryAt_lvGeneratorV`,
  `lvGeneratorU_inner_lvGeneratorV_eq_zero`, `isCanonicalCoordAt_lvGeneratorU`,
  `isCanonicalCoordAt_lvGeneratorV`, `planarDirDeriv_lvGeneratorU_lvEnergy`,
  `planarDirDeriv_lvGeneratorV_lvEnergy`
* `eq:Gamma_u_LV`, `eq:Gamma_v_LV` -> `lvFlowU`, `lvFlowV`, `lvSu_lvFlowU_lambertW`,
  `lvSu_lvFlowU_lambertWNeg`, `lvSv_lvFlowV_lambertW`, `lvSv_lvFlowV_lambertWNeg`,
  `lvEnergy_lvFlowU_lambertW`, `lvEnergy_lvFlowU_lambertWNeg`, `lvEnergy_lvFlowV_lambertW`,
  `lvEnergy_lvFlowV_lambertWNeg`, `lvFlowU_lambertW_add`, `lvFlowU_lambertWNeg_add`,
  `lvFlowV_lambertW_add`, `lvFlowV_lambertWNeg_add`, `isPhasePlaneSolAt_lvFlowU_lambertW`,
  `isPhasePlaneSolAt_lvFlowU_lambertWNeg`, `isPhasePlaneSolAt_lvFlowV_lambertW`,
  `isPhasePlaneSolAt_lvFlowV_lambertWNeg`, `hasDerivAt_lvFlowU_lambertW`,
  `hasDerivAt_lvFlowU_lambertWNeg`, `hasDerivAt_lvFlowV_lambertW`,
  `hasDerivAt_lvFlowV_lambertWNeg`, `not_exists_mul_exp_lvFlowU_of_lt`,
  `not_exists_mul_exp_lvFlowV_of_lt`
* Extrema (`Input/applications.tex:94-101`) -> `lvUMin`, `lvUMax`, `lvVMin`, `lvVMax`,
  `lvUMin_lt_one_lt_lvUMax`, `lvVMin_lt_one_lt_lvVMax`, `lvEnergy_eq_iff_eq_lvUMin_or_lvUMax`,
  `lvEnergy_eq_iff_eq_lvVMin_or_lvVMax`, `lvUMin_le_and_le_lvUMax_of_lvEnergy_eq`,
  `lvVMin_le_and_le_lvVMax_of_lvEnergy_eq`, `lvUMin_strictAnti_energy`,
  `lvUMax_strictMono_energy`, `lvVMin_strictAnti_energy`, `lvVMax_strictMono_energy`,
  `lvExtrema_lvFlowU_lambertW_of_pos`, `lvExtrema_lvFlowU_lambertWNeg_of_pos`,
  `lvExtrema_lvFlowV_lambertW_of_pos`, `lvExtrema_lvFlowV_lambertWNeg_of_pos`

## Formalization notes

None for the Lotka--Volterra phase-plane analysis in Section 3.2 (see Footnote 1 of the paper for
the sign convention $H_{\mathrm{LV}} = -H_{\mathrm{sep}}$).
-/

public section

namespace Papers.arxiv_2302_10053

open Filter Set
open scoped Topology

/-! ### 1. Separable Lotka--Volterra Reaction System and Phase-Plane ODE -/

/-- Separable $u$-factor $f_u(u) = u$ of the prey rate in the Lotka--Volterra system. -/
def lvFu (u : ℝ) : ℝ := u
theorem lvFu_def (u : ℝ) : lvFu u = u := by rfl
@[simp, grind =] theorem lvFu_apply (u : ℝ) : lvFu u = u := by rfl

/-- Separable $v$-factor $g_u(v) = 1 - v$ of the prey rate in the Lotka--Volterra system. -/
def lvGu (v : ℝ) : ℝ := 1 - v
theorem lvGu_def (v : ℝ) : lvGu v = 1 - v := by rfl
@[simp, grind =] theorem lvGu_apply (v : ℝ) : lvGu v = 1 - v := by rfl

/-- Separable $u$-factor $f_v(u) = \alpha(u - 1)$ of the predator rate in Lotka--Volterra. -/
def lvFv (α u : ℝ) : ℝ := α * (u - 1)
theorem lvFv_def (α u : ℝ) : lvFv α u = α * (u - 1) := by rfl
@[simp, grind =] theorem lvFv_apply (α u : ℝ) : lvFv α u = α * (u - 1) := by rfl

/-- Separable $v$-factor $g_v(v) = v$ of the predator rate in the Lotka--Volterra system. -/
def lvGv (v : ℝ) : ℝ := v
theorem lvGv_def (v : ℝ) : lvGv v = v := by rfl
@[simp, grind =] theorem lvGv_apply (v : ℝ) : lvGv v = v := by rfl

/-- Prey reaction term $\omega_u(u, v) = u(1 - v)$ of the dimensionless Lotka--Volterra system. -/
def lvOmegaU (u v : ℝ) : ℝ := u * (1 - v)
theorem lvOmegaU_def (u v : ℝ) : lvOmegaU u v = u * (1 - v) := by rfl
@[simp, grind =] theorem lvOmegaU_apply (u v : ℝ) : lvOmegaU u v = u * (1 - v) := by rfl

/-- Predator reaction term $\omega_v(u, v) = \alpha v(u - 1)$ of Lotka--Volterra. -/
def lvOmegaV (α u v : ℝ) : ℝ := α * v * (u - 1)
theorem lvOmegaV_def (α u v : ℝ) : lvOmegaV α u v = α * v * (u - 1) := by rfl
@[simp, grind =] theorem lvOmegaV_apply (α u v : ℝ) : lvOmegaV α u v = α * v * (u - 1) := by rfl

/-- Derivative $f_u'(u) = 1$. -/
theorem hasDerivAt_lvFu (u : ℝ) : HasDerivAt lvFu 1 u := hasDerivAt_id u

/-- Derivative $g_u'(v) = -1$. -/
theorem hasDerivAt_lvGu (v : ℝ) : HasDerivAt lvGu (-1) v := by
  have hd : HasDerivAt lvGu (0 - 1) v := (hasDerivAt_const v (1 : ℝ)).fun_sub (hasDerivAt_id v)
  rwa [zero_sub] at hd

/-- Derivative $f_v'(u) = \alpha$. -/
theorem hasDerivAt_lvFv (α u : ℝ) : HasDerivAt (lvFv α) α u := by
  have hd : HasDerivAt (lvFv α) (α * 1) u := ((hasDerivAt_id u).sub_const 1).const_mul α
  rwa [mul_one] at hd

/-- Derivative $g_v'(v) = 1$. -/
theorem hasDerivAt_lvGv (v : ℝ) : HasDerivAt lvGv 1 v := hasDerivAt_id v

/-- Separable factorization $\omega_u(u, v) = f_u(u) g_u(v) \cdot 1$ for Lotka--Volterra. -/
theorem lvOmegaU_eq_sepOmegaU (u v : ℝ) :
    lvOmegaU u v = sepOmegaU lvFu lvGu (fun _ _ ↦ 1) u v := by simp

theorem lvOmegaU_eq_sepOmegaU_fun : lvOmegaU = sepOmegaU lvFu lvGu (fun _ _ ↦ 1) := by
  ext u v; exact lvOmegaU_eq_sepOmegaU u v

/-- Separable factorization $\omega_v(u, v) = f_v(u) g_v(v) \cdot 1$ for Lotka--Volterra. -/
theorem lvOmegaV_eq_sepOmegaV (α u v : ℝ) :
    lvOmegaV α u v = sepOmegaV (lvFv α) lvGv (fun _ _ ↦ 1) u v := by
  simp only [lvOmegaV_apply, sepOmegaV_apply, lvFv_apply, lvGv_apply]; ring

theorem lvOmegaV_eq_sepOmegaV_fun (α : ℝ) :
    lvOmegaV α = sepOmegaV (lvFv α) lvGv (fun _ _ ↦ 1) := by
  ext u v; exact lvOmegaV_eq_sepOmegaV α u v

/-- Away from $u = 0$ and the predator nullcline $v = 1$, $\omega_u(u, v) \neq 0$. -/
theorem lvOmegaU_ne_zero {u v : ℝ} (hu : u ≠ 0) (hv : v ≠ 1) : lvOmegaU u v ≠ 0 :=
  mul_ne_zero hu (sub_ne_zero.mpr hv.symm)

/-- Phase-plane non-vanishing denominator and slope
$\frac{\mathrm{d}v}{\mathrm{d}u} = \frac{\alpha v(u - 1)}{u(1 - v)}$ away from $u = 0$ and
$v = 1$. -/
theorem phasePlaneSlope_lv (α : ℝ) {u v : ℝ} (hu : u ≠ 0) (hv : v ≠ 1) :
    lvOmegaU u v ≠ 0 ∧
      phasePlaneSlope lvOmegaU (lvOmegaV α) u v = α * v * (u - 1) / (u * (1 - v)) :=
  ⟨lvOmegaU_ne_zero hu hv, by simp⟩

/-! ### 2. Canonical Coordinates and Positive Internal Energy -/

/-- Canonical $u$-coordinate $s_u(u) = \alpha(u - \ln u)$ for the Lotka--Volterra model. -/
noncomputable def lvSu (α u : ℝ) : ℝ := α * (u - Real.log u)
theorem lvSu_def (α u : ℝ) : lvSu α u = α * (u - Real.log u) := by rfl
@[simp, grind =] theorem lvSu_apply (α u : ℝ) : lvSu α u = α * (u - Real.log u) := by rfl

/-- Canonical $v$-coordinate $s_v(v) = \ln v - v$ for the Lotka--Volterra model. -/
noncomputable def lvSv (v : ℝ) : ℝ := Real.log v - v
theorem lvSv_def (v : ℝ) : lvSv v = Real.log v - v := by rfl
@[simp, grind =] theorem lvSv_apply (v : ℝ) : lvSv v = Real.log v - v := by rfl

/-- Derivative $s_u'(u) = \alpha(u - 1) / u = f_v(u) / f_u(u)$ for $u \neq 0$. -/
theorem hasDerivAt_lvSu {α u : ℝ} (hu : u ≠ 0) : HasDerivAt (lvSu α) (lvFv α u / lvFu u) u := by
  have hd : HasDerivAt (lvSu α) (α * (1 - u⁻¹)) u :=
    ((hasDerivAt_id u).fun_sub (Real.hasDerivAt_log hu)).const_mul α
  have heq : α * (1 - u⁻¹) = lvFv α u / lvFu u := by
    simp only [lvFv_apply, lvFu_apply]; field_simp [hu]
  rwa [heq] at hd

/-- Derivative $s_v'(v) = (1 - v) / v = g_u(v) / g_v(v)$ for $v \neq 0$. -/
theorem hasDerivAt_lvSv {v : ℝ} (hv : v ≠ 0) : HasDerivAt lvSv (lvGu v / lvGv v) v := by
  have hd : HasDerivAt lvSv (v⁻¹ - 1) v :=
    (Real.hasDerivAt_log hv).fun_sub (hasDerivAt_id v)
  have heq : v⁻¹ - 1 = lvGu v / lvGv v := by
    simp only [lvGu_apply, lvGv_apply]; field_simp [hv]
  rwa [heq] at hd

/-- Manifestly positive Lotka--Volterra internal energy
$H_{\mathrm{LV}}(u, v) = \alpha(u - \ln u) + v - \ln v$. -/
noncomputable def lvEnergy (α u v : ℝ) : ℝ := α * (u - Real.log u) + v - Real.log v
theorem lvEnergy_def (α u v : ℝ) : lvEnergy α u v = α * (u - Real.log u) + v - Real.log v := by rfl
@[simp, grind =]
theorem lvEnergy_apply (α u v : ℝ) : lvEnergy α u v = α * (u - Real.log u) + v - Real.log v := by
  rfl

/-- Standard separable internal energy $s_v(v) - s_u(u)$ equals $-H_{\mathrm{LV}}(u, v)$. -/
theorem sepInternalEnergy_lv_eq_neg_lvEnergy (α u v : ℝ) :
    sepInternalEnergy (lvSu α) lvSv u v = -lvEnergy α u v := by
  simp only [sepInternalEnergy_apply, lvSu_apply, lvSv_apply, lvEnergy_apply]; ring

/-- Positive Lotka--Volterra energy expressed as $-H_{\mathrm{sep}}(u, v)$. -/
theorem lvEnergy_eq_neg_sepInternalEnergy (α u v : ℝ) :
    lvEnergy α u v = -sepInternalEnergy (lvSu α) lvSv u v := by
  rw [sepInternalEnergy_lv_eq_neg_lvEnergy, neg_neg]

private theorem one_le_sub_log {x : ℝ} (hx : 0 < x) : 1 ≤ x - Real.log x := by
  linarith [Real.log_le_sub_one_of_pos hx]

private theorem one_lt_sub_log_of_ne_one {x : ℝ} (hx : 0 < x) (hx1 : x ≠ 1) :
    1 < x - Real.log x := by
  linarith [Real.log_lt_sub_one_of_pos hx hx1]

private theorem sub_log_monoOn_Ici : MonotoneOn (fun z : ℝ ↦ z - Real.log z) (Ici 1) := by
  apply monotoneOn_of_deriv_nonneg (convex_Ici 1)
  · exact continuousOn_id.sub
      (Real.continuousOn_log.mono fun z hz ↦ (lt_of_lt_of_le zero_lt_one hz).ne')
  · intro z hz; rw [interior_Ici, mem_Ioi] at hz
    exact ((hasDerivAt_id z).fun_sub
      (Real.hasDerivAt_log (by linarith))).differentiableAt.differentiableWithinAt
  · intro z hz; rw [interior_Ici, mem_Ioi] at hz
    have hd : HasDerivAt (fun x ↦ x - Real.log x) (1 - z⁻¹) z :=
      (hasDerivAt_id z).fun_sub (Real.hasDerivAt_log (by linarith))
    rw [hd.deriv, sub_nonneg]; exact inv_le_one_of_one_le₀ hz.le

/-- Global lower bound $1 + \alpha \le H_{\mathrm{LV}}(u, v)$ for $\alpha > 0, u > 0, v > 0$. -/
theorem one_add_le_lvEnergy {α u v : ℝ} (hα : 0 < α) (hu : 0 < u) (hv : 0 < v) :
    1 + α ≤ lvEnergy α u v := by
  have hu1 : α ≤ α * (u - Real.log u) := by
    simpa using mul_le_mul_of_nonneg_left (one_le_sub_log hu) hα.le
  rw [lvEnergy_apply]; linarith [one_le_sub_log hv]

/-- The minimum energy $H_{\mathrm{LV}}(u, v) = 1 + \alpha$ on $u > 0, v > 0$ is attained uniquely
at $(u, v) = (1, 1)$. -/
theorem lvEnergy_eq_one_add_iff {α u v : ℝ} (hα : 0 < α) (hu : 0 < u) (hv : 0 < v) :
    lvEnergy α u v = 1 + α ↔ u = 1 ∧ v = 1 := by
  constructor
  · intro hE
    have hu1 : α ≤ α * (u - Real.log u) := by
      simpa using mul_le_mul_of_nonneg_left (one_le_sub_log hu) hα.le
    have hv1 : 1 ≤ v - Real.log v := one_le_sub_log hv
    rw [lvEnergy_apply] at hE
    refine ⟨by by_contra h; nlinarith [one_lt_sub_log_of_ne_one hu h],
      by by_contra h; linarith [one_lt_sub_log_of_ne_one hv h]⟩
  · rintro ⟨rfl, rfl⟩; simp [add_comm]

/-- Strict positivity $H_{\mathrm{LV}}(u, v) > 0$ on $u > 0, v > 0$ for $\alpha > 0$. -/
theorem lvEnergy_pos {α u v : ℝ} (hα : 0 < α) (hu : 0 < u) (hv : 0 < v) :
    0 < lvEnergy α u v :=
  lt_of_lt_of_le (by linarith) (one_add_le_lvEnergy hα hu hv)

/-- Partial derivative $\partial_u H_{\mathrm{LV}}(u, v) = \alpha(u - 1) / u$ for $u \neq 0$. -/
theorem hasDerivAt_lvEnergy_u {α u v : ℝ} (hu : u ≠ 0) :
    HasDerivAt (fun x ↦ lvEnergy α x v) (α * (u - 1) / u) u := by
  have hd : HasDerivAt (fun x ↦ lvEnergy α x v) (-( -(lvFv α u / lvFu u))) u := by
    rw [show (fun x ↦ lvEnergy α x v) = -fun x ↦ sepInternalEnergy (lvSu α) lvSv x v by
      ext x; exact lvEnergy_eq_neg_sepInternalEnergy α x v]
    exact (hasDerivAt_sepInternalEnergy_u (hasDerivAt_lvSu hu)).neg
  simpa only [lvFv_apply, lvFu_apply, neg_neg] using hd

/-- Partial derivative $\partial_v H_{\mathrm{LV}}(u, v) = (v - 1) / v$ for $v \neq 0$. -/
theorem hasDerivAt_lvEnergy_v {α u v : ℝ} (hv : v ≠ 0) :
    HasDerivAt (fun y ↦ lvEnergy α u y) ((v - 1) / v) v := by
  have hd : HasDerivAt (fun y ↦ lvEnergy α u y) (-(lvGu v / lvGv v)) v := by
    rw [show (fun y ↦ lvEnergy α u y) = -fun y ↦ sepInternalEnergy (lvSu α) lvSv u y by
      ext y; exact lvEnergy_eq_neg_sepInternalEnergy α u y]
    exact (hasDerivAt_sepInternalEnergy_v (hasDerivAt_lvSv hv)).neg
  have heq : -(lvGu v / lvGv v) = (v - 1) / v := by simp only [lvGu_apply, lvGv_apply]; ring
  rwa [heq] at hd

/-- Conservation of $H_{\mathrm{LV}}(u(t), v(t))$ along time-domain Lotka--Volterra solutions. -/
theorem hasDerivAt_lvEnergy_autSol_eq_zero {α : ℝ} {u v : ℝ → ℝ} {t : ℝ}
    (hsol : IsAutTwoStateSolAt lvOmegaU (lvOmegaV α) u v t) (hu : u t ≠ 0) (hv : v t ≠ 0) :
    HasDerivAt (fun τ ↦ lvEnergy α (u τ) (v τ)) 0 t := by
  rw [lvOmegaU_eq_sepOmegaU_fun, lvOmegaV_eq_sepOmegaV_fun] at hsol
  rw [show (fun τ ↦ lvEnergy α (u τ) (v τ)) =
      -fun τ ↦ sepInternalEnergy (lvSu α) lvSv (u τ) (v τ) by
    ext τ; exact lvEnergy_eq_neg_sepInternalEnergy α (u τ) (v τ), ← neg_zero]
  exact (hasDerivAt_sepInternalEnergy_autSol_eq_zero hsol hu hv
    (hasDerivAt_lvSu hu) (hasDerivAt_lvSv hv)).neg

/-- Conservation of $H_{\mathrm{LV}}(u, V(u))$ along phase-plane Lotka--Volterra solutions. -/
theorem hasDerivAt_lvEnergy_phaseSol_eq_zero {α : ℝ} {V : ℝ → ℝ} {u : ℝ}
    (hsol : IsPhasePlaneSolAt lvOmegaU (lvOmegaV α) V u) (hv : V u ≠ 0) :
    HasDerivAt (fun x ↦ lvEnergy α x (V x)) 0 u := by
  rw [lvOmegaU_eq_sepOmegaU_fun, lvOmegaV_eq_sepOmegaV_fun] at hsol
  have hu : u ≠ 0 := (sepOmegaU_ne_zero_iff.mp ((isPhasePlaneSolAt_iff _ _ _ _).mp hsol).1).1
  rw [show (fun x ↦ lvEnergy α x (V x)) = -fun x ↦ sepInternalEnergy (lvSu α) lvSv x (V x) by
    ext x; exact lvEnergy_eq_neg_sepInternalEnergy α x (V x), ← neg_zero]
  exact (hasDerivAt_sepInternalEnergy_phaseSol_eq_zero hsol hv
    (hasDerivAt_lvSu hu) (hasDerivAt_lvSv hv)).neg

/-- Constant Lotka--Volterra energy along any phase-plane solution curve on $[a, b]$. -/
theorem lvEnergy_const_of_isPhasePlaneSolOn {α a b : ℝ} {V : ℝ → ℝ}
    (hsol : IsPhasePlaneSolOn lvOmegaU (lvOmegaV α) V (Icc a b))
    (hv : ∀ x ∈ Icc a b, V x ≠ 0) :
    ∀ x ∈ Icc a b, lvEnergy α x (V x) = lvEnergy α a (V a) := by
  rw [lvOmegaU_eq_sepOmegaU_fun, lvOmegaV_eq_sepOmegaV_fun] at hsol
  intro x hx
  rw [lvEnergy_eq_neg_sepInternalEnergy, lvEnergy_eq_neg_sepInternalEnergy,
    sepInternalEnergy_const_of_isPhasePlaneSolOn hsol hv
      (fun z hz ↦ hasDerivAt_lvSu ((sepOmegaU_ne_zero_iff.mp
        ((isPhasePlaneSolAt_iff _ _ _ _).mp ((isPhasePlaneSolOn_iff _ _ _ _).mp hsol z hz)).1).1))
      (fun z hz ↦ hasDerivAt_lvSv (hv z hz)) x hx]

/-! ### 3. Orthogonal Phase-Plane Symmetry Generators -/

/-- Infinitesimal $u$-component $\zeta_u^{\mathrm{LV}}(u) = \frac{1}{\alpha}\frac{u}{u - 1}$. -/
noncomputable def lvZetaU (α u : ℝ) : ℝ := (1 / α) * (u / (u - 1))
theorem lvZetaU_def (α u : ℝ) : lvZetaU α u = (1 / α) * (u / (u - 1)) := by rfl
@[simp, grind =] theorem lvZetaU_apply (α u : ℝ) : lvZetaU α u = (1 / α) * (u / (u - 1)) := by rfl

/-- Infinitesimal $v$-component $\zeta_v^{\mathrm{LV}}(v) = \frac{v}{1 - v}$. -/
noncomputable def lvZetaV (v : ℝ) : ℝ := v / (1 - v)
theorem lvZetaV_def (v : ℝ) : lvZetaV v = v / (1 - v) := by rfl
@[simp, grind =] theorem lvZetaV_apply (v : ℝ) : lvZetaV v = v / (1 - v) := by rfl

/-- Phase-plane symmetry generator $Y_u^{\mathrm{LV}} = (\zeta_u^{\mathrm{LV}}(u), 0)$. -/
noncomputable def lvGeneratorU (α u : ℝ) : ℝ × ℝ := (lvZetaU α u, 0)
theorem lvGeneratorU_def (α u : ℝ) : lvGeneratorU α u = (lvZetaU α u, 0) := by rfl
@[simp, grind =] theorem lvGeneratorU_apply (α u : ℝ) : lvGeneratorU α u = (lvZetaU α u, 0) := by
  rfl

/-- Phase-plane symmetry generator $Y_v^{\mathrm{LV}} = (0, \zeta_v^{\mathrm{LV}}(v))$. -/
noncomputable def lvGeneratorV (v : ℝ) : ℝ × ℝ := (0, lvZetaV v)
theorem lvGeneratorV_def (v : ℝ) : lvGeneratorV v = (0, lvZetaV v) := by rfl
@[simp, grind =] theorem lvGeneratorV_apply (v : ℝ) : lvGeneratorV v = (0, lvZetaV v) := by rfl

/-- Separable generator identification $\zeta_u^{\mathrm{LV}}(u) = f_u(u) / f_v(u)$. -/
theorem lvZetaU_eq_sepZetaU (α u : ℝ) : lvZetaU α u = sepZetaU lvFu (lvFv α) u := by
  simp only [lvZetaU_apply, sepZetaU_apply, lvFu_apply, lvFv_apply, div_mul_div_comm, one_mul]

/-- Separable generator identification $\zeta_v^{\mathrm{LV}}(v) = g_v(v) / g_u(v)$. -/
theorem lvZetaV_eq_sepZetaV (v : ℝ) : lvZetaV v = sepZetaV lvGu lvGv v := by simp

/-- Separable generator vector identification $Y_u^{\mathrm{LV}}(u) = Y_u(u)$. -/
theorem lvGeneratorU_eq_sepGeneratorU (α u : ℝ) :
    lvGeneratorU α u = sepGeneratorU lvFu (lvFv α) u := by
  rw [lvGeneratorU_apply, sepGeneratorU_apply, lvZetaU_eq_sepZetaU]

/-- Separable generator vector identification $Y_v^{\mathrm{LV}}(v) = Y_v(v)$. -/
theorem lvGeneratorV_eq_sepGeneratorV (v : ℝ) :
    lvGeneratorV v = sepGeneratorV lvGu lvGv v := by simp

/-- $Y_u^{\mathrm{LV}}$ satisfies `IsPhasePlaneSymmetryAt` away from $u = 1$ ($\alpha \neq 0$). -/
theorem isPhasePlaneSymmetryAt_lvGeneratorU {α u v : ℝ} (hα : α ≠ 0) (hu1 : u ≠ 1) :
    IsPhasePlaneSymmetryAt lvOmegaU (lvOmegaV α)
      (fun x _ ↦ lvZetaU α x) (fun _ _ ↦ 0) u v := by
  rw [lvOmegaU_eq_sepOmegaU_fun, lvOmegaV_eq_sepOmegaV_fun]
  simp_rw [lvZetaU_eq_sepZetaU]
  exact isPhasePlaneSymmetryAt_sepGeneratorU (hasDerivAt_lvFu u) (hasDerivAt_lvFv α u)
    (hasDerivAt_lvGu v) (hasDerivAt_lvGv v)
    (hasDerivAt_const u (1 : ℝ)) (hasDerivAt_const v (1 : ℝ))
    (mul_ne_zero hα (sub_ne_zero.mpr hu1))

/-- $Y_v^{\mathrm{LV}}$ satisfies `IsPhasePlaneSymmetryAt` away from $v = 1$. -/
theorem isPhasePlaneSymmetryAt_lvGeneratorV {α u v : ℝ} (hv1 : v ≠ 1) :
    IsPhasePlaneSymmetryAt lvOmegaU (lvOmegaV α)
      (fun _ _ ↦ 0) (fun _ y ↦ lvZetaV y) u v := by
  rw [lvOmegaU_eq_sepOmegaU_fun, lvOmegaV_eq_sepOmegaV_fun]
  simp_rw [lvZetaV_eq_sepZetaV]
  exact isPhasePlaneSymmetryAt_sepGeneratorV (hasDerivAt_lvFu u) (hasDerivAt_lvFv α u)
    (hasDerivAt_lvGu v) (hasDerivAt_lvGv v)
    (hasDerivAt_const u (1 : ℝ)) (hasDerivAt_const v (1 : ℝ))
    (sub_ne_zero.mpr hv1.symm)

/-- Euclidean orthogonality $Y_u^{\mathrm{LV}} \cdot Y_v^{\mathrm{LV}} = 0$ on the phase plane. -/
theorem lvGeneratorU_inner_lvGeneratorV_eq_zero (α u v : ℝ) :
    (lvGeneratorU α u).1 * (lvGeneratorV v).1 +
      (lvGeneratorU α u).2 * (lvGeneratorV v).2 = 0 := by simp

/-- Canonical coordinate property $Y_u^{\mathrm{LV}}(s_u) = 1$, $Y_u^{\mathrm{LV}}(v) = 0$. -/
theorem isCanonicalCoordAt_lvGeneratorU {α u v : ℝ} (hα : α ≠ 0) (hu0 : u ≠ 0) (hu1 : u ≠ 1) :
    IsCanonicalCoordAt (fun x _ ↦ lvZetaU α x) (fun _ _ ↦ 0)
      (fun x _ ↦ lvSu α x) (fun _ y ↦ y) u v := by
  simp_rw [lvZetaU_eq_sepZetaU]
  exact isCanonicalCoordAt_sepGeneratorU hu0 (mul_ne_zero hα (sub_ne_zero.mpr hu1))
    (hasDerivAt_lvSu hu0)

/-- Canonical coordinate property $Y_v^{\mathrm{LV}}(s_v) = 1$, $Y_v^{\mathrm{LV}}(u) = 0$. -/
theorem isCanonicalCoordAt_lvGeneratorV {u v : ℝ} (hv0 : v ≠ 0) (hv1 : v ≠ 1) :
    IsCanonicalCoordAt (fun _ _ ↦ 0) (fun _ y ↦ lvZetaV y)
      (fun _ y ↦ lvSv y) (fun x _ ↦ x) u v := by
  simp_rw [lvZetaV_eq_sepZetaV]
  exact isCanonicalCoordAt_sepGeneratorV (sub_ne_zero.mpr hv1.symm) hv0 (hasDerivAt_lvSv hv0)

/-- Reversed infinitesimal energy action $Y_u^{\mathrm{LV}}(H_{\mathrm{LV}}) = 1$. -/
theorem planarDirDeriv_lvGeneratorU_lvEnergy {α u v : ℝ} (dv_H : ℝ)
    (hα : α ≠ 0) (hu0 : u ≠ 0) (hu1 : u ≠ 1) :
    planarDirDeriv (lvZetaU α u) 0 (deriv (fun x ↦ lvEnergy α x v) u) dv_H = 1 := by
  rw [(hasDerivAt_lvEnergy_u (α := α) (v := v) hu0).deriv, planarDirDeriv_apply, lvZetaU_apply]
  have hu1' : u - 1 ≠ 0 := sub_ne_zero.mpr hu1
  field_simp [hα, hu0, hu1']; ring

/-- Reversed infinitesimal energy action $Y_v^{\mathrm{LV}}(H_{\mathrm{LV}}) = -1$. -/
theorem planarDirDeriv_lvGeneratorV_lvEnergy {α u v : ℝ} (du_H : ℝ) (hv0 : v ≠ 0) (hv1 : v ≠ 1) :
    planarDirDeriv 0 (lvZetaV v) du_H (deriv (fun y ↦ lvEnergy α u y) v) = -1 := by
  rw [(hasDerivAt_lvEnergy_v (α := α) (u := u) hv0).deriv, planarDirDeriv_apply, lvZetaV_apply]
  have hv1' : 1 - v ≠ 0 := sub_ne_zero.mpr hv1.symm
  field_simp [hv0, hv1']; ring

/-! ### 4. Lambert $W$ Phase-Plane Flows $\Gamma_{2, \varepsilon}^{\mathrm{LV}, u}$ and
$\Gamma_{2, \varepsilon}^{\mathrm{LV}, v}$ -/

private def IsLVLambertBranch (W : ℝ → ℝ) : Prop :=
  (∀ x, -Real.exp (-1) ≤ x → x < 0 → W x * Real.exp (W x) = x ∧ W x < 0) ∧
    (∀ x ∈ Ioo (-Real.exp (-1)) 0,
      1 + W x ≠ 0 ∧ HasDerivAt W (W x / (x * (1 + W x))) x)

private theorem isLVLambertBranch_lambertW : IsLVLambertBranch Real.lambertW := by
  refine ⟨fun x hx1 hx0 ↦ ⟨Real.lambertW_mul_exp hx1, ?_⟩, fun x hx ↦
    ⟨by linarith [Real.lambertW_neg_one_lt hx.1],
      Real.hasDerivAt_lambertW_of_ne_zero hx.1 hx.2.ne⟩⟩
  by_contra hge; push Not at hge; linarith [(Real.lambertW_nonneg_iff hx1).mp hge]

private theorem isLVLambertBranch_lambertWNeg : IsLVLambertBranch Real.lambertWNeg :=
  ⟨fun x hx1 hx0 ↦ ⟨Real.lambertWNeg_mul_exp hx1 hx0,
    by linarith [Real.lambertWNeg_le_neg_one hx1 hx0]⟩,
    fun x hx ↦ ⟨by linarith [Real.lambertWNeg_lt_neg_one hx.1 hx.2],
      Real.hasDerivAt_lambertWNeg_div hx.1 hx.2⟩⟩

private theorem neg_mul_exp_neg_eq {y : ℝ} (hy : 0 < y) :
    (-y) * Real.exp (-y) = -Real.exp (Real.log y - y) := by
  rw [Real.exp_sub, Real.exp_log hy, div_eq_mul_inv, Real.exp_neg]; ring

private theorem sub_log_neg_branch_neg_exp_neg {W : ℝ → ℝ} (hW : IsLVLambertBranch W)
    {c : ℝ} (hc : 1 ≤ c) :
    0 < -W (-Real.exp (-c)) ∧
      (-W (-Real.exp (-c))) - Real.log (-W (-Real.exp (-c))) = c := by
  have hx1 : -Real.exp (-1) ≤ -Real.exp (-c) := neg_le_neg (Real.exp_le_exp.mpr (neg_le_neg hc))
  have hx0 : -Real.exp (-c) < 0 := neg_lt_zero.mpr (Real.exp_pos _)
  rcases hW.1 _ hx1 hx0 with ⟨hmul, hlt⟩
  have hy_pos : 0 < -W (-Real.exp (-c)) := neg_pos.mpr hlt
  refine ⟨hy_pos, ?_⟩
  have hlog := congrArg Real.log (show (-W (-Real.exp (-c))) * Real.exp (W (-Real.exp (-c))) =
    Real.exp (-c) by linarith)
  rw [Real.log_mul hy_pos.ne' (Real.exp_pos _).ne', Real.log_exp, Real.log_exp] at hlog
  linarith

private theorem hasDerivAt_neg_branch_neg_exp_neg {W : ℝ → ℝ} (hW : IsLVLambertBranch W)
    {c : ℝ} (hc : 1 < c) :
    HasDerivAt (fun s ↦ -W (-Real.exp (-s)))
      ((-W (-Real.exp (-c))) / ((-W (-Real.exp (-c))) - 1)) c := by
  have hx : -Real.exp (-c) ∈ Ioo (-Real.exp (-1)) 0 :=
    ⟨neg_lt_neg (Real.exp_lt_exp.mpr (neg_lt_neg hc)), neg_lt_zero.mpr (Real.exp_pos _)⟩
  rcases hW.2 _ hx with ⟨hW1, hWd⟩
  have hexp0 : HasDerivAt (fun s ↦ -Real.exp (-s)) (-(Real.exp (-c) * -1)) c :=
    (((hasDerivAt_id c).fun_neg).exp).fun_neg
  have hexp : HasDerivAt (fun s ↦ -Real.exp (-s)) (Real.exp (-c)) c := by
    simpa using hexp0
  have hd : HasDerivAt (fun s ↦ -W (-Real.exp (-s)))
      (-(W (-Real.exp (-c)) / (-Real.exp (-c) * (1 + W (-Real.exp (-c)))) * Real.exp (-c))) c :=
    (hWd.comp c hexp).fun_neg
  have heq : -(W (-Real.exp (-c)) / (-Real.exp (-c) * (1 + W (-Real.exp (-c)))) * Real.exp (-c)) =
      (-W (-Real.exp (-c))) / ((-W (-Real.exp (-c))) - 1) := by
    have hne : Real.exp (-c) ≠ 0 := (Real.exp_pos _).ne'
    have hden : -W (-Real.exp (-c)) - 1 ≠ 0 := fun h0 ↦ hW1 (by linarith)
    field_simp [hne, hW1, hden]; ring
  rwa [heq] at hd

/-- The $u$-directional Lambert $W$ phase-plane flow
$\Gamma_{2, \varepsilon}^{\mathrm{LV}, u}(u, v) =
\bigl(-W(-\exp(-\varepsilon / \alpha + \ln u - u)), v\bigr)$. -/
noncomputable def lvFlowU (W : ℝ → ℝ) (α ε : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (-W (-Real.exp (-ε / α + Real.log p.1 - p.1)), p.2)
theorem lvFlowU_def (W : ℝ → ℝ) (α ε : ℝ) (p : ℝ × ℝ) :
    lvFlowU W α ε p = (-W (-Real.exp (-ε / α + Real.log p.1 - p.1)), p.2) := by rfl
@[simp, grind =] theorem lvFlowU_apply (W : ℝ → ℝ) (α ε : ℝ) (p : ℝ × ℝ) :
    lvFlowU W α ε p = (-W (-Real.exp (-ε / α + Real.log p.1 - p.1)), p.2) := by rfl

/-- The $v$-directional Lambert $W$ phase-plane flow
$\Gamma_{2, \varepsilon}^{\mathrm{LV}, v}(u, v) =
\bigl(u, -W(-\exp(\varepsilon + \ln v - v))\bigr)$. -/
noncomputable def lvFlowV (W : ℝ → ℝ) (ε : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (p.1, -W (-Real.exp (ε + Real.log p.2 - p.2)))
theorem lvFlowV_def (W : ℝ → ℝ) (ε : ℝ) (p : ℝ × ℝ) :
    lvFlowV W ε p = (p.1, -W (-Real.exp (ε + Real.log p.2 - p.2))) := by rfl
@[simp, grind =] theorem lvFlowV_apply (W : ℝ → ℝ) (ε : ℝ) (p : ℝ × ℝ) :
    lvFlowV W ε p = (p.1, -W (-Real.exp (ε + Real.log p.2 - p.2))) := by rfl

/-- Identity action $\Gamma_{2, 0}^{\mathrm{LV}, u}(u, v) = (u, v)$ on $W_0$ for $0 < u \le 1$. -/
theorem lvFlowU_lambertW_zero {α u v : ℝ} (hu0 : 0 < u) (hu1 : u ≤ 1) :
    lvFlowU Real.lambertW α 0 (u, v) = (u, v) := by
  ext
  · simp only [lvFlowU_apply, neg_zero, zero_div, zero_add, ← neg_mul_exp_neg_eq hu0]
    rw [Real.lambertW_mul_exp_self (by linarith), neg_neg]
  · rfl

/-- Identity action $\Gamma_{2, 0}^{\mathrm{LV}, u}(u, v) = (u, v)$ on $W_{-1}$ for $1 \le u$. -/
theorem lvFlowU_lambertWNeg_zero {α u v : ℝ} (hu1 : 1 ≤ u) :
    lvFlowU Real.lambertWNeg α 0 (u, v) = (u, v) := by
  ext
  · simp only [lvFlowU_apply, neg_zero, zero_div, zero_add,
      ← neg_mul_exp_neg_eq (by linarith : 0 < u)]
    rw [Real.lambertWNeg_mul_exp_self (by linarith), neg_neg]
  · rfl

/-- Identity action $\Gamma_{2, 0}^{\mathrm{LV}, v}(u, v) = (u, v)$ on $W_0$ for $0 < v \le 1$. -/
theorem lvFlowV_lambertW_zero {u v : ℝ} (hv0 : 0 < v) (hv1 : v ≤ 1) :
    lvFlowV Real.lambertW 0 (u, v) = (u, v) := by
  ext
  · rfl
  · simp only [lvFlowV_apply, zero_add, ← neg_mul_exp_neg_eq hv0]
    rw [Real.lambertW_mul_exp_self (by linarith), neg_neg]

/-- Identity action $\Gamma_{2, 0}^{\mathrm{LV}, v}(u, v) = (u, v)$ on $W_{-1}$ for $1 \le v$. -/
theorem lvFlowV_lambertWNeg_zero {u v : ℝ} (hv1 : 1 ≤ v) :
    lvFlowV Real.lambertWNeg 0 (u, v) = (u, v) := by
  ext
  · rfl
  · simp only [lvFlowV_apply, zero_add, ← neg_mul_exp_neg_eq (by linarith : 0 < v)]
    rw [Real.lambertWNeg_mul_exp_self (by linarith), neg_neg]

private theorem lvSu_lvFlowU_branch {W : ℝ → ℝ} (hW : IsLVLambertBranch W)
    {α ε u v : ℝ} (hα : 0 < α) (hdom : α ≤ lvSu α u + ε) :
    0 < (lvFlowU W α ε (u, v)).1 ∧ lvSu α (lvFlowU W α ε (u, v)).1 = lvSu α u + ε := by
  set c := u - Real.log u + ε / α
  have hc : 1 ≤ c := by
    rw [lvSu_apply] at hdom
    have hdiv := div_le_div_of_nonneg_right hdom hα.le
    rwa [div_self hα.ne', add_div, mul_div_cancel_left₀ _ hα.ne'] at hdiv
  have hexp : -ε / α + Real.log u - u = -c := by dsimp [c]; ring
  rcases sub_log_neg_branch_neg_exp_neg hW hc with ⟨hpos, hsub⟩
  refine ⟨by simpa only [lvFlowU_apply, hexp] using hpos, ?_⟩
  simp only [lvFlowU_apply, hexp, lvSu_apply, hsub]; dsimp [c]; field_simp [hα.ne']

/-- Range bounds and canonical shift $s_u(\hat{u}) = s_u(u) + \varepsilon$ on $W_0$. -/
theorem lvSu_lvFlowU_lambertW {α ε u v : ℝ} (hα : 0 < α) (hdom : α ≤ lvSu α u + ε) :
    0 < (lvFlowU Real.lambertW α ε (u, v)).1 ∧
      (lvFlowU Real.lambertW α ε (u, v)).1 ≤ 1 ∧
      lvSu α (lvFlowU Real.lambertW α ε (u, v)).1 = lvSu α u + ε := by
  rcases lvSu_lvFlowU_branch isLVLambertBranch_lambertW (v := v) hα hdom with ⟨hpos, hsu⟩
  rw [lvSu_apply] at hdom
  have hdiv := div_le_div_of_nonneg_right hdom hα.le
  rw [div_self hα.ne', add_div, mul_div_cancel_left₀ _ hα.ne'] at hdiv
  have hx1 : -Real.exp (-1) ≤ -Real.exp (-ε / α + Real.log u - u) :=
    neg_le_neg (Real.exp_le_exp.mpr (by rw [neg_div]; linarith))
  exact ⟨hpos, by simp only [lvFlowU_apply]; linarith [Real.lambertW_ge_neg_one hx1], hsu⟩

/-- Range bound and canonical shift $s_u(\hat{u}) = s_u(u) + \varepsilon$ on $W_{-1}$. -/
theorem lvSu_lvFlowU_lambertWNeg {α ε u v : ℝ} (hα : 0 < α) (hdom : α ≤ lvSu α u + ε) :
    1 ≤ (lvFlowU Real.lambertWNeg α ε (u, v)).1 ∧
      lvSu α (lvFlowU Real.lambertWNeg α ε (u, v)).1 = lvSu α u + ε := by
  have hsu := (lvSu_lvFlowU_branch isLVLambertBranch_lambertWNeg (v := v) hα hdom).2
  rw [lvSu_apply] at hdom
  have hdiv := div_le_div_of_nonneg_right hdom hα.le
  rw [div_self hα.ne', add_div, mul_div_cancel_left₀ _ hα.ne'] at hdiv
  have hx1 : -Real.exp (-1) ≤ -Real.exp (-ε / α + Real.log u - u) :=
    neg_le_neg (Real.exp_le_exp.mpr (by rw [neg_div]; linarith))
  refine ⟨?_, hsu⟩
  simp only [lvFlowU_apply]
  linarith [Real.lambertWNeg_le_neg_one hx1 (neg_lt_zero.mpr (Real.exp_pos _))]

private theorem lvSv_lvFlowV_branch {W : ℝ → ℝ} (hW : IsLVLambertBranch W)
    {ε u v : ℝ} (hdom : 1 ≤ v - Real.log v - ε) :
    0 < (lvFlowV W ε (u, v)).2 ∧ lvSv (lvFlowV W ε (u, v)).2 = lvSv v + ε := by
  have hexp : ε + Real.log v - v = -(v - Real.log v - ε) := by ring
  rcases sub_log_neg_branch_neg_exp_neg hW hdom with ⟨hpos, hsub⟩
  refine ⟨by simpa only [lvFlowV_apply, hexp] using hpos, ?_⟩
  simp only [lvFlowV_apply, hexp, lvSv_apply]; linarith

/-- Range bounds and canonical shift $s_v(\hat{v}) = s_v(v) + \varepsilon$ on $W_0$. -/
theorem lvSv_lvFlowV_lambertW {ε u v : ℝ} (hdom : 1 ≤ v - Real.log v - ε) :
    0 < (lvFlowV Real.lambertW ε (u, v)).2 ∧
      (lvFlowV Real.lambertW ε (u, v)).2 ≤ 1 ∧
      lvSv (lvFlowV Real.lambertW ε (u, v)).2 = lvSv v + ε := by
  rcases lvSv_lvFlowV_branch isLVLambertBranch_lambertW (u := u) hdom with ⟨hpos, hsv⟩
  have hx1 : -Real.exp (-1) ≤ -Real.exp (ε + Real.log v - v) :=
    neg_le_neg (Real.exp_le_exp.mpr (by linarith))
  exact ⟨hpos, by simp only [lvFlowV_apply]; linarith [Real.lambertW_ge_neg_one hx1], hsv⟩

/-- Range bound and canonical shift $s_v(\hat{v}) = s_v(v) + \varepsilon$ on $W_{-1}$. -/
theorem lvSv_lvFlowV_lambertWNeg {ε u v : ℝ} (hdom : 1 ≤ v - Real.log v - ε) :
    1 ≤ (lvFlowV Real.lambertWNeg ε (u, v)).2 ∧
      lvSv (lvFlowV Real.lambertWNeg ε (u, v)).2 = lvSv v + ε := by
  have hsv := (lvSv_lvFlowV_branch isLVLambertBranch_lambertWNeg (u := u) hdom).2
  have hx1 : -Real.exp (-1) ≤ -Real.exp (ε + Real.log v - v) :=
    neg_le_neg (Real.exp_le_exp.mpr (by linarith))
  refine ⟨?_, hsv⟩
  simp only [lvFlowV_apply]
  linarith [Real.lambertWNeg_le_neg_one hx1 (neg_lt_zero.mpr (Real.exp_pos _))]

/-- Reversed energy shift $H_{\mathrm{LV}}(\Gamma_{2, \varepsilon}^{\mathrm{LV}, u}(u, v)) =
H_{\mathrm{LV}}(u, v) + \varepsilon$ on $W_0$. -/
theorem lvEnergy_lvFlowU_lambertW {α ε u v : ℝ} (hα : 0 < α) (hdom : α ≤ lvSu α u + ε) :
    lvEnergy α (lvFlowU Real.lambertW α ε (u, v)).1 (lvFlowU Real.lambertW α ε (u, v)).2 =
      lvEnergy α u v + ε := by
  have hsu := (lvSu_lvFlowU_lambertW (v := v) hα hdom).2.2
  have hsnd : (lvFlowU Real.lambertW α ε (u, v)).2 = v := rfl
  rw [lvEnergy_eq_neg_sepInternalEnergy, lvEnergy_eq_neg_sepInternalEnergy,
    sepInternalEnergy_of_canonicalShift_u hsu hsnd]; ring

/-- Reversed energy shift $H_{\mathrm{LV}}(\Gamma_{2, \varepsilon}^{\mathrm{LV}, u}(u, v)) =
H_{\mathrm{LV}}(u, v) + \varepsilon$ on $W_{-1}$. -/
theorem lvEnergy_lvFlowU_lambertWNeg {α ε u v : ℝ} (hα : 0 < α) (hdom : α ≤ lvSu α u + ε) :
    lvEnergy α (lvFlowU Real.lambertWNeg α ε (u, v)).1 (lvFlowU Real.lambertWNeg α ε (u, v)).2 =
      lvEnergy α u v + ε := by
  have hsu := (lvSu_lvFlowU_lambertWNeg (v := v) hα hdom).2
  have hsnd : (lvFlowU Real.lambertWNeg α ε (u, v)).2 = v := rfl
  rw [lvEnergy_eq_neg_sepInternalEnergy, lvEnergy_eq_neg_sepInternalEnergy,
    sepInternalEnergy_of_canonicalShift_u hsu hsnd]; ring

/-- Reversed energy shift $H_{\mathrm{LV}}(\Gamma_{2, \varepsilon}^{\mathrm{LV}, v}(u, v)) =
H_{\mathrm{LV}}(u, v) - \varepsilon$ on $W_0$. -/
theorem lvEnergy_lvFlowV_lambertW {α ε u v : ℝ} (hdom : 1 ≤ v - Real.log v - ε) :
    lvEnergy α (lvFlowV Real.lambertW ε (u, v)).1 (lvFlowV Real.lambertW ε (u, v)).2 =
      lvEnergy α u v - ε := by
  have hsv := (lvSv_lvFlowV_lambertW (u := u) hdom).2.2
  have hfst : (lvFlowV Real.lambertW ε (u, v)).1 = u := rfl
  rw [lvEnergy_eq_neg_sepInternalEnergy, lvEnergy_eq_neg_sepInternalEnergy,
    sepInternalEnergy_of_canonicalShift_v hfst hsv]; ring

/-- Reversed energy shift $H_{\mathrm{LV}}(\Gamma_{2, \varepsilon}^{\mathrm{LV}, v}(u, v)) =
H_{\mathrm{LV}}(u, v) - \varepsilon$ on $W_{-1}$. -/
theorem lvEnergy_lvFlowV_lambertWNeg {α ε u v : ℝ} (hdom : 1 ≤ v - Real.log v - ε) :
    lvEnergy α (lvFlowV Real.lambertWNeg ε (u, v)).1 (lvFlowV Real.lambertWNeg ε (u, v)).2 =
      lvEnergy α u v - ε := by
  have hsv := (lvSv_lvFlowV_lambertWNeg (u := u) hdom).2
  have hfst : (lvFlowV Real.lambertWNeg ε (u, v)).1 = u := rfl
  rw [lvEnergy_eq_neg_sepInternalEnergy, lvEnergy_eq_neg_sepInternalEnergy,
    sepInternalEnergy_of_canonicalShift_v hfst hsv]; ring

private theorem lvFlowU_comp_of_su {W₁ W₂ : ℝ → ℝ} {α ε₁ ε₂ u v : ℝ} (hα : 0 < α)
    (hsu : lvSu α (lvFlowU W₂ α ε₂ (u, v)).1 = lvSu α u + ε₂) :
    lvFlowU W₁ α ε₁ (lvFlowU W₂ α ε₂ (u, v)) = lvFlowU W₁ α (ε₁ + ε₂) (u, v) := by
  simp only [lvFlowU_apply]
  simp only [lvFlowU_apply, lvSu_apply] at hsu
  have hdiv : -W₂ (-Real.exp (-ε₂ / α + Real.log u - u)) -
      Real.log (-W₂ (-Real.exp (-ε₂ / α + Real.log u - u))) = u - Real.log u + ε₂ / α := by
    have hmul := congrArg (· / α) hsu
    rw [mul_div_cancel_left₀ _ hα.ne', add_div, mul_div_cancel_left₀ _ hα.ne'] at hmul
    exact hmul
  have heq : -ε₁ / α + Real.log (-W₂ (-Real.exp (-ε₂ / α + Real.log u - u))) -
      -W₂ (-Real.exp (-ε₂ / α + Real.log u - u)) = -(ε₁ + ε₂) / α + Real.log u - u := by
    have hsub := congrArg (fun x ↦ -ε₁ / α - x) hdiv
    linarith [show -(ε₁ + ε₂) / α = -ε₁ / α - ε₂ / α by ring]
  rw [heq]

/-- One-parameter composition law for $\Gamma_{2,\varepsilon}^{\mathrm{LV},u}$ on $W_0$. -/
theorem lvFlowU_lambertW_add {α ε₁ ε₂ u v : ℝ} (hα : 0 < α) (hdom₂ : α ≤ lvSu α u + ε₂) :
    lvFlowU Real.lambertW α ε₁ (lvFlowU Real.lambertW α ε₂ (u, v)) =
      lvFlowU Real.lambertW α (ε₁ + ε₂) (u, v) :=
  lvFlowU_comp_of_su hα (lvSu_lvFlowU_lambertW hα hdom₂).2.2

/-- One-parameter composition law for $\Gamma_{2,\varepsilon}^{\mathrm{LV},u}$ on $W_{-1}$. -/
theorem lvFlowU_lambertWNeg_add {α ε₁ ε₂ u v : ℝ} (hα : 0 < α) (hdom₂ : α ≤ lvSu α u + ε₂) :
    lvFlowU Real.lambertWNeg α ε₁ (lvFlowU Real.lambertWNeg α ε₂ (u, v)) =
      lvFlowU Real.lambertWNeg α (ε₁ + ε₂) (u, v) :=
  lvFlowU_comp_of_su hα (lvSu_lvFlowU_lambertWNeg hα hdom₂).2

/-- Inverse cancellation for $\Gamma_{2,\varepsilon}^{\mathrm{LV},u}$ on $W_0$
($0 < u \le 1$). -/
theorem lvFlowU_lambertW_neg_cancel {α ε u v : ℝ} (hα : 0 < α) (hu0 : 0 < u) (hu1 : u ≤ 1)
    (hdom : α ≤ lvSu α u + ε) :
    lvFlowU Real.lambertW α (-ε) (lvFlowU Real.lambertW α ε (u, v)) = (u, v) := by
  rw [lvFlowU_lambertW_add hα hdom, neg_add_cancel, lvFlowU_lambertW_zero hu0 hu1]

/-- Inverse cancellation for $\Gamma_{2,\varepsilon}^{\mathrm{LV},u}$ on $W_{-1}$
($1 \le u$). -/
theorem lvFlowU_lambertWNeg_neg_cancel {α ε u v : ℝ} (hα : 0 < α) (hu1 : 1 ≤ u)
    (hdom : α ≤ lvSu α u + ε) :
    lvFlowU Real.lambertWNeg α (-ε) (lvFlowU Real.lambertWNeg α ε (u, v)) = (u, v) := by
  rw [lvFlowU_lambertWNeg_add hα hdom, neg_add_cancel, lvFlowU_lambertWNeg_zero hu1]

private theorem lvFlowV_comp_of_sv {W₁ W₂ : ℝ → ℝ} {ε₁ ε₂ u v : ℝ}
    (hsv : lvSv (lvFlowV W₂ ε₂ (u, v)).2 = lvSv v + ε₂) :
    lvFlowV W₁ ε₁ (lvFlowV W₂ ε₂ (u, v)) = lvFlowV W₁ (ε₁ + ε₂) (u, v) := by
  simp only [lvFlowV_apply]
  simp only [lvFlowV_apply, lvSv_apply] at hsv
  have heq : ε₁ + Real.log (-W₂ (-Real.exp (ε₂ + Real.log v - v))) -
      -W₂ (-Real.exp (ε₂ + Real.log v - v)) = (ε₁ + ε₂) + Real.log v - v := by linarith
  rw [heq]

/-- One-parameter composition law for $\Gamma_{2,\varepsilon}^{\mathrm{LV},v}$ on $W_0$. -/
theorem lvFlowV_lambertW_add {ε₁ ε₂ u v : ℝ} (hdom₂ : 1 ≤ v - Real.log v - ε₂) :
    lvFlowV Real.lambertW ε₁ (lvFlowV Real.lambertW ε₂ (u, v)) =
      lvFlowV Real.lambertW (ε₁ + ε₂) (u, v) :=
  lvFlowV_comp_of_sv (lvSv_lvFlowV_lambertW hdom₂).2.2

/-- One-parameter composition law for $\Gamma_{2,\varepsilon}^{\mathrm{LV},v}$ on $W_{-1}$. -/
theorem lvFlowV_lambertWNeg_add {ε₁ ε₂ u v : ℝ} (hdom₂ : 1 ≤ v - Real.log v - ε₂) :
    lvFlowV Real.lambertWNeg ε₁ (lvFlowV Real.lambertWNeg ε₂ (u, v)) =
      lvFlowV Real.lambertWNeg (ε₁ + ε₂) (u, v) :=
  lvFlowV_comp_of_sv (lvSv_lvFlowV_lambertWNeg hdom₂).2

/-- Inverse cancellation for $\Gamma_{2,\varepsilon}^{\mathrm{LV},v}$ on $W_0$
($0 < v \le 1$). -/
theorem lvFlowV_lambertW_neg_cancel {ε u v : ℝ} (hv0 : 0 < v) (hv1 : v ≤ 1)
    (hdom : 1 ≤ v - Real.log v - ε) :
    lvFlowV Real.lambertW (-ε) (lvFlowV Real.lambertW ε (u, v)) = (u, v) := by
  rw [lvFlowV_lambertW_add hdom, neg_add_cancel, lvFlowV_lambertW_zero hv0 hv1]

/-- Inverse cancellation for $\Gamma_{2,\varepsilon}^{\mathrm{LV},v}$ on $W_{-1}$
($1 \le v$). -/
theorem lvFlowV_lambertWNeg_neg_cancel {ε u v : ℝ} (hv1 : 1 ≤ v)
    (hdom : 1 ≤ v - Real.log v - ε) :
    lvFlowV Real.lambertWNeg (-ε) (lvFlowV Real.lambertWNeg ε (u, v)) = (u, v) := by
  rw [lvFlowV_lambertWNeg_add hdom, neg_add_cancel, lvFlowV_lambertWNeg_zero hv1]

private theorem hasDerivAt_lvFlowU_branch {W : ℝ → ℝ} (hW : IsLVLambertBranch W)
    {α ε u v : ℝ} (hα : 0 < α) (hdom : α < lvSu α u + ε) :
    HasDerivAt (fun e ↦ (lvFlowU W α e (u, v)).1)
      (lvZetaU α (lvFlowU W α ε (u, v)).1) ε := by
  set c := u - Real.log u + ε / α
  have hc : 1 < c := by
    rw [lvSu_apply] at hdom
    have hdiv := div_lt_div_of_pos_right hdom hα
    rwa [div_self hα.ne', add_div, mul_div_cancel_left₀ _ hα.ne'] at hdiv
  have hinner : HasDerivAt (fun e ↦ u - Real.log u + e / α) (1 / α) ε := by
    have h1 : HasDerivAt (fun e ↦ e / α) (1 / α) ε := (hasDerivAt_id ε).div_const α
    exact h1.const_add (u - Real.log u)
  have hcomp := (hasDerivAt_neg_branch_neg_exp_neg hW hc).comp ε hinner
  have hd : HasDerivAt (fun e ↦ -W (-Real.exp (-(u - Real.log u + e / α))))
      ((-W (-Real.exp (-c))) / ((-W (-Real.exp (-c))) - 1) * (1 / α)) ε := hcomp
  have hfun : (fun e ↦ (lvFlowU W α e (u, v)).1) =
      fun e ↦ -W (-Real.exp (-(u - Real.log u + e / α))) := by
    ext e; simp only [lvFlowU_apply]; congr 4; ring
  have heq : (-W (-Real.exp (-c))) / ((-W (-Real.exp (-c))) - 1) * (1 / α) =
      lvZetaU α (lvFlowU W α ε (u, v)).1 := by
    simp only [lvZetaU_apply, lvFlowU_apply]
    have hexp : -ε / α + Real.log u - u = -c := by dsimp [c]; ring
    rw [hexp, mul_comm]
  rwa [← hfun, heq] at hd

/-- Infinitesimal generator ODE for $\Gamma_{2, \varepsilon}^{\mathrm{LV}, u}$ on $W_0$. -/
theorem hasDerivAt_lvFlowU_lambertW {α ε u v : ℝ} (hα : 0 < α) (hdom : α < lvSu α u + ε) :
    HasDerivAt (fun e ↦ (lvFlowU Real.lambertW α e (u, v)).1)
      (lvZetaU α (lvFlowU Real.lambertW α ε (u, v)).1) ε :=
  hasDerivAt_lvFlowU_branch isLVLambertBranch_lambertW hα hdom

/-- Infinitesimal generator ODE for $\Gamma_{2, \varepsilon}^{\mathrm{LV}, u}$ on $W_{-1}$. -/
theorem hasDerivAt_lvFlowU_lambertWNeg {α ε u v : ℝ} (hα : 0 < α) (hdom : α < lvSu α u + ε) :
    HasDerivAt (fun e ↦ (lvFlowU Real.lambertWNeg α e (u, v)).1)
      (lvZetaU α (lvFlowU Real.lambertWNeg α ε (u, v)).1) ε :=
  hasDerivAt_lvFlowU_branch isLVLambertBranch_lambertWNeg hα hdom

/-- Generator recovery at $\varepsilon = 0$ for $\Gamma_{2, \varepsilon}^{\mathrm{LV}, u}$ on $W_0$
($0 < u < 1$). -/
theorem hasDerivAt_lvFlowU_lambertW_zero {α u v : ℝ} (hα : 0 < α) (hu0 : 0 < u) (hu1 : u < 1) :
    HasDerivAt (fun e ↦ (lvFlowU Real.lambertW α e (u, v)).1) (lvZetaU α u) 0 := by
  have hdom : α < lvSu α u + 0 := by
    rw [add_zero, lvSu_apply]
    simpa using mul_lt_mul_of_pos_left (one_lt_sub_log_of_ne_one hu0 hu1.ne) hα
  have h0 : (lvFlowU Real.lambertW α 0 (u, v)).1 = u :=
    congrArg Prod.fst (lvFlowU_lambertW_zero hu0 hu1.le)
  have hd := hasDerivAt_lvFlowU_lambertW (v := v) hα hdom
  rwa [h0] at hd

/-- Generator recovery at $\varepsilon = 0$ for $\Gamma_{2, \varepsilon}^{\mathrm{LV}, u}$ on
$W_{-1}$ ($1 < u$). -/
theorem hasDerivAt_lvFlowU_lambertWNeg_zero {α u v : ℝ} (hα : 0 < α) (hu1 : 1 < u) :
    HasDerivAt (fun e ↦ (lvFlowU Real.lambertWNeg α e (u, v)).1) (lvZetaU α u) 0 := by
  have hdom : α < lvSu α u + 0 := by
    rw [add_zero, lvSu_apply]
    simpa using mul_lt_mul_of_pos_left (one_lt_sub_log_of_ne_one (by linarith) hu1.ne') hα
  have h0 : (lvFlowU Real.lambertWNeg α 0 (u, v)).1 = u :=
    congrArg Prod.fst (lvFlowU_lambertWNeg_zero hu1.le)
  have hd := hasDerivAt_lvFlowU_lambertWNeg (v := v) hα hdom
  rwa [h0] at hd

private theorem hasDerivAt_lvFlowV_branch {W : ℝ → ℝ} (hW : IsLVLambertBranch W)
    {ε u v : ℝ} (hdom : 1 < v - Real.log v - ε) :
    HasDerivAt (fun e ↦ (lvFlowV W e (u, v)).2)
      (lvZetaV (lvFlowV W ε (u, v)).2) ε := by
  set c := v - Real.log v - ε
  have hinner : HasDerivAt (fun e ↦ v - Real.log v - e) (-1) ε := by
    have h0 := (hasDerivAt_const ε (v - Real.log v)).fun_sub (hasDerivAt_id ε)
    rwa [zero_sub] at h0
  have hcomp := (hasDerivAt_neg_branch_neg_exp_neg hW hdom).comp ε hinner
  have hd : HasDerivAt (fun e ↦ -W (-Real.exp (-(v - Real.log v - e))))
      ((-W (-Real.exp (-c))) / ((-W (-Real.exp (-c))) - 1) * (-1)) ε := hcomp
  have hfun : (fun e ↦ (lvFlowV W e (u, v)).2) =
      fun e ↦ -W (-Real.exp (-(v - Real.log v - e))) := by
    ext e; simp only [lvFlowV_apply]; congr 4; ring
  have heq : (-W (-Real.exp (-c))) / ((-W (-Real.exp (-c))) - 1) * (-1) =
      lvZetaV (lvFlowV W ε (u, v)).2 := by
    simp only [lvZetaV_apply, lvFlowV_apply]
    have hx : -Real.exp (-c) ∈ Ioo (-Real.exp (-1)) 0 :=
      ⟨neg_lt_neg (Real.exp_lt_exp.mpr (neg_lt_neg hdom)), neg_lt_zero.mpr (Real.exp_pos _)⟩
    have hW1 := (hW.2 _ hx).1
    have hden2 : -W (-Real.exp (-c)) - 1 ≠ 0 := fun h0 ↦ hW1 (by linarith)
    have hexp : ε + Real.log v - v = -c := by dsimp [c]; ring
    rw [hexp]
    have h1 : 1 - -W (-Real.exp (-c)) = 1 + W (-Real.exp (-c)) := by ring
    rw [h1]; field_simp [hW1, hden2]; ring
  rwa [← hfun, heq] at hd

/-- Infinitesimal generator ODE for $\Gamma_{2, \varepsilon}^{\mathrm{LV}, v}$ on $W_0$. -/
theorem hasDerivAt_lvFlowV_lambertW {ε u v : ℝ} (hdom : 1 < v - Real.log v - ε) :
    HasDerivAt (fun e ↦ (lvFlowV Real.lambertW e (u, v)).2)
      (lvZetaV (lvFlowV Real.lambertW ε (u, v)).2) ε :=
  hasDerivAt_lvFlowV_branch isLVLambertBranch_lambertW hdom

/-- Infinitesimal generator ODE for $\Gamma_{2, \varepsilon}^{\mathrm{LV}, v}$ on $W_{-1}$. -/
theorem hasDerivAt_lvFlowV_lambertWNeg {ε u v : ℝ} (hdom : 1 < v - Real.log v - ε) :
    HasDerivAt (fun e ↦ (lvFlowV Real.lambertWNeg e (u, v)).2)
      (lvZetaV (lvFlowV Real.lambertWNeg ε (u, v)).2) ε :=
  hasDerivAt_lvFlowV_branch isLVLambertBranch_lambertWNeg hdom

/-- Generator recovery at $\varepsilon = 0$ for $\Gamma_{2, \varepsilon}^{\mathrm{LV}, v}$ on $W_0$
($0 < v < 1$). -/
theorem hasDerivAt_lvFlowV_lambertW_zero {u v : ℝ} (hv0 : 0 < v) (hv1 : v < 1) :
    HasDerivAt (fun e ↦ (lvFlowV Real.lambertW e (u, v)).2) (lvZetaV v) 0 := by
  have hdom : 1 < v - Real.log v - 0 := by
    rw [sub_zero]; exact one_lt_sub_log_of_ne_one hv0 hv1.ne
  have h0 : (lvFlowV Real.lambertW 0 (u, v)).2 = v :=
    congrArg Prod.snd (lvFlowV_lambertW_zero hv0 hv1.le)
  have hd := hasDerivAt_lvFlowV_lambertW (u := u) hdom
  rwa [h0] at hd

/-- Generator recovery at $\varepsilon = 0$ for $\Gamma_{2, \varepsilon}^{\mathrm{LV}, v}$ on
$W_{-1}$ ($1 < v$). -/
theorem hasDerivAt_lvFlowV_lambertWNeg_zero {u v : ℝ} (hv1 : 1 < v) :
    HasDerivAt (fun e ↦ (lvFlowV Real.lambertWNeg e (u, v)).2) (lvZetaV v) 0 := by
  have hdom : 1 < v - Real.log v - 0 := by
    rw [sub_zero]; exact one_lt_sub_log_of_ne_one (by linarith) hv1.ne'
  have h0 : (lvFlowV Real.lambertWNeg 0 (u, v)).2 = v :=
    congrArg Prod.snd (lvFlowV_lambertWNeg_zero hv1.le)
  have hd := hasDerivAt_lvFlowV_lambertWNeg (u := u) hdom
  rwa [h0] at hd

private theorem hasDerivAt_lvFlowU_x_branch {W : ℝ → ℝ} (hW : IsLVLambertBranch W)
    {α ε u : ℝ} (hα : 0 < α) (hu : 0 < u) (hu1 : u ≠ 1) (hdom : α < lvSu α u + ε) :
    1 + W (-Real.exp (-ε / α + Real.log u - u)) ≠ 0 ∧
      HasDerivAt (fun x ↦ (lvFlowU W α ε (x, 0)).1)
        ((lvFu (lvFlowU W α ε (u, 0)).1 / lvFv α (lvFlowU W α ε (u, 0)).1) *
          (lvFv α u / lvFu u)) u := by
  set c : ℝ := u - Real.log u + ε / α
  have hc : 1 < c := by
    rw [lvSu_apply] at hdom
    have hdiv := div_lt_div_of_pos_right hdom hα
    rwa [div_self hα.ne', add_div, mul_div_cancel_left₀ _ hα.ne'] at hdiv
  have hx : -Real.exp (-c) ∈ Ioo (-Real.exp (-1)) 0 :=
    ⟨neg_lt_neg (Real.exp_lt_exp.mpr (neg_lt_neg hc)), neg_lt_zero.mpr (Real.exp_pos _)⟩
  have hW1 : 1 + W (-Real.exp (-c)) ≠ 0 := (hW.2 _ hx).1
  have hexp : -ε / α + Real.log u - u = -c := by dsimp [c]; ring
  refine ⟨by rwa [hexp], ?_⟩
  have hinner : HasDerivAt (fun x ↦ x - Real.log x + ε / α) (1 - u⁻¹) u :=
    ((hasDerivAt_id u).fun_sub (Real.hasDerivAt_log hu.ne')).add_const (ε / α)
  have hcomp := (hasDerivAt_neg_branch_neg_exp_neg hW hc).comp u hinner
  have hfun : (fun x ↦ (lvFlowU W α ε (x, 0)).1) =
      fun x ↦ -W (-Real.exp (-(x - Real.log x + ε / α))) := by
    ext x; simp only [lvFlowU_apply]; congr 4; ring
  rw [hfun]
  refine hcomp.congr_deriv ?_
  change _ = (lvFu (-W (-Real.exp (-ε / α + Real.log u - u))) /
    lvFv α (-W (-Real.exp (-ε / α + Real.log u - u)))) * (lvFv α u / lvFu u)
  simp only [lvFu_apply, lvFv_apply, hexp]
  have hden_w : -W (-Real.exp (-c)) - 1 ≠ 0 := fun h0 ↦ hW1 (by linarith)
  have hu1' : u - 1 ≠ 0 := sub_ne_zero.mpr hu1
  field_simp [hα.ne', hu.ne', hu1', hden_w]

private theorem hasDerivAt_lvFlowV_y_branch {W : ℝ → ℝ} (hW : IsLVLambertBranch W)
    {ε v : ℝ} (hv : 0 < v) (hv1 : v ≠ 1) (hdom : 1 < v - Real.log v - ε) :
    1 + W (-Real.exp (ε + Real.log v - v)) ≠ 0 ∧
      HasDerivAt (fun y ↦ (lvFlowV W ε (0, y)).2)
        ((lvGv (lvFlowV W ε (0, v)).2 / lvGu (lvFlowV W ε (0, v)).2) *
          (lvGu v / lvGv v)) v := by
  set c : ℝ := v - Real.log v - ε
  have hx : -Real.exp (-c) ∈ Ioo (-Real.exp (-1)) 0 :=
    ⟨neg_lt_neg (Real.exp_lt_exp.mpr (neg_lt_neg hdom)), neg_lt_zero.mpr (Real.exp_pos _)⟩
  have hW1 : 1 + W (-Real.exp (-c)) ≠ 0 := (hW.2 _ hx).1
  have hexp : ε + Real.log v - v = -c := by dsimp [c]; ring
  refine ⟨by rwa [hexp], ?_⟩
  have hinner : HasDerivAt (fun y ↦ y - Real.log y - ε) (1 - v⁻¹) v :=
    ((hasDerivAt_id v).fun_sub (Real.hasDerivAt_log hv.ne')).sub_const ε
  have hcomp := (hasDerivAt_neg_branch_neg_exp_neg hW hdom).comp v hinner
  have hfun : (fun y ↦ (lvFlowV W ε (0, y)).2) =
      fun y ↦ -W (-Real.exp (-(y - Real.log y - ε))) := by
    ext y; simp only [lvFlowV_apply]; congr 4; ring
  rw [hfun]
  refine hcomp.congr_deriv ?_
  change _ = (lvGv (-W (-Real.exp (ε + Real.log v - v))) /
    lvGu (-W (-Real.exp (ε + Real.log v - v)))) * (lvGu v / lvGv v)
  simp only [lvGv_apply, lvGu_apply, hexp]
  have hden_w : 1 - -W (-Real.exp (-c)) ≠ 0 := fun h0 ↦ hW1 (by linarith)
  have hden_w' : -W (-Real.exp (-c)) - 1 ≠ 0 := fun h0 ↦ hW1 (by linarith)
  have hv1' : 1 - v ≠ 0 := sub_ne_zero.mpr hv1.symm
  field_simp [hv.ne', hv1', hden_w, hden_w']
  ring

/-- Phase-plane solution invariance under $\Gamma_{2,\varepsilon}^{\mathrm{LV},u}$ on the $W_0$
branch ($0 < u < 1$). -/
theorem isPhasePlaneSolAt_lvFlowU_lambertW {α ε u_hat : ℝ} {V : ℝ → ℝ} (hα : 0 < α)
    (hu_hat : 0 < u_hat) (hu1 : u_hat ≠ 1) (hdom : α < lvSu α u_hat - ε)
    (hsol : IsPhasePlaneSolAt lvOmegaU (lvOmegaV α) V
      (lvFlowU Real.lambertW α (-ε) (u_hat, 0)).1) :
    IsPhasePlaneSolAt lvOmegaU (lvOmegaV α)
      (fun x ↦ V (lvFlowU Real.lambertW α (-ε) (x, 0)).1) u_hat := by
  obtain ⟨hW1, hψ⟩ := hasDerivAt_lvFlowU_x_branch isLVLambertBranch_lambertW (ε := -ε) hα hu_hat hu1
    (by linarith)
  have hfv_u : lvFv α (lvFlowU Real.lambertW α (-ε) (u_hat, 0)).1 ≠ 0 := by
    simp only [lvFv_apply, lvFlowU_apply]
    exact mul_ne_zero hα.ne' (fun h0 ↦ hW1 (by linarith))
  rw [lvOmegaU_eq_sepOmegaU_fun, lvOmegaV_eq_sepOmegaV_fun] at hsol ⊢
  exact isPhasePlaneSolAt_of_canonicalShift_u hsol hψ hu_hat.ne' hfv_u one_ne_zero

/-- Phase-plane solution invariance under $\Gamma_{2,\varepsilon}^{\mathrm{LV},u}$ on the $W_{-1}$
branch ($1 < u$). -/
theorem isPhasePlaneSolAt_lvFlowU_lambertWNeg {α ε u_hat : ℝ} {V : ℝ → ℝ} (hα : 0 < α)
    (hu_hat : 0 < u_hat) (hu1 : u_hat ≠ 1) (hdom : α < lvSu α u_hat - ε)
    (hsol : IsPhasePlaneSolAt lvOmegaU (lvOmegaV α) V
      (lvFlowU Real.lambertWNeg α (-ε) (u_hat, 0)).1) :
    IsPhasePlaneSolAt lvOmegaU (lvOmegaV α)
      (fun x ↦ V (lvFlowU Real.lambertWNeg α (-ε) (x, 0)).1) u_hat := by
  obtain ⟨hW1, hψ⟩ := hasDerivAt_lvFlowU_x_branch isLVLambertBranch_lambertWNeg (ε := -ε)
    hα hu_hat hu1 (by linarith)
  have hfv_u : lvFv α (lvFlowU Real.lambertWNeg α (-ε) (u_hat, 0)).1 ≠ 0 := by
    simp only [lvFv_apply, lvFlowU_apply]
    exact mul_ne_zero hα.ne' (fun h0 ↦ hW1 (by linarith))
  rw [lvOmegaU_eq_sepOmegaU_fun, lvOmegaV_eq_sepOmegaV_fun] at hsol ⊢
  exact isPhasePlaneSolAt_of_canonicalShift_u hsol hψ hu_hat.ne' hfv_u one_ne_zero

/-- Phase-plane solution invariance under $\Gamma_{2,\varepsilon}^{\mathrm{LV},v}$ on the $W_0$
branch ($0 < v < 1$). -/
theorem isPhasePlaneSolAt_lvFlowV_lambertW {α ε u : ℝ} {V : ℝ → ℝ}
    (hsol : IsPhasePlaneSolAt lvOmegaU (lvOmegaV α) V u)
    (hv0 : 0 < V u) (hv1 : V u ≠ 1) (hdom : 1 < V u - Real.log (V u) - ε) :
    IsPhasePlaneSolAt lvOmegaU (lvOmegaV α)
      (fun x ↦ (lvFlowV Real.lambertW ε (x, V x)).2) u := by
  obtain ⟨hW1, hφ⟩ := hasDerivAt_lvFlowV_y_branch isLVLambertBranch_lambertW hv0 hv1 hdom
  have hgu_hat : lvGu (lvFlowV Real.lambertW ε (0, V u)).2 ≠ 0 := by
    simp only [lvGu_apply, lvFlowV_apply]; intro h0; exact hW1 (by linarith)
  rw [lvOmegaU_eq_sepOmegaU_fun, lvOmegaV_eq_sepOmegaV_fun] at hsol ⊢
  simpa only [lvFlowV_apply] using
    isPhasePlaneSolAt_of_canonicalShift_v hsol hφ hgu_hat hv0.ne' one_ne_zero

/-- Phase-plane solution invariance under $\Gamma_{2,\varepsilon}^{\mathrm{LV},v}$ on the $W_{-1}$
branch ($1 < v$). -/
theorem isPhasePlaneSolAt_lvFlowV_lambertWNeg {α ε u : ℝ} {V : ℝ → ℝ}
    (hsol : IsPhasePlaneSolAt lvOmegaU (lvOmegaV α) V u)
    (hv0 : 0 < V u) (hv1 : V u ≠ 1) (hdom : 1 < V u - Real.log (V u) - ε) :
    IsPhasePlaneSolAt lvOmegaU (lvOmegaV α)
      (fun x ↦ (lvFlowV Real.lambertWNeg ε (x, V x)).2) u := by
  obtain ⟨hW1, hφ⟩ := hasDerivAt_lvFlowV_y_branch isLVLambertBranch_lambertWNeg hv0 hv1 hdom
  have hgu_hat : lvGu (lvFlowV Real.lambertWNeg ε (0, V u)).2 ≠ 0 := by
    simp only [lvGu_apply, lvFlowV_apply]; intro h0; exact hW1 (by linarith)
  rw [lvOmegaU_eq_sepOmegaU_fun, lvOmegaV_eq_sepOmegaV_fun] at hsol ⊢
  simpa only [lvFlowV_apply] using
    isPhasePlaneSolAt_of_canonicalShift_v hsol hφ hgu_hat hv0.ne' one_ne_zero

/-- Domain restriction past the $u = 1$ nullcline singularity: when $s_u(u) + \varepsilon < \alpha$,
$-\exp(-\varepsilon / \alpha + \ln u - u) < -e^{-1}$, so no real Lambert $W$ preimage exists. -/
theorem not_exists_mul_exp_lvFlowU_of_lt {α ε u : ℝ} (hα : 0 < α) (hlt : lvSu α u + ε < α) :
    ¬ ∃ w : ℝ, w * Real.exp w = -Real.exp (-ε / α + Real.log u - u) := by
  apply Real.not_exists_mul_exp_eq_of_lt
  rw [lvSu_apply] at hlt
  have hdiv := div_lt_div_of_pos_right hlt hα
  rw [div_self hα.ne', add_div, mul_div_cancel_left₀ _ hα.ne'] at hdiv
  exact neg_lt_neg (Real.exp_lt_exp.mpr (by rw [neg_div]; linarith))

/-- Domain restriction past the $v = 1$ nullcline singularity: when $v - \ln v - \varepsilon < 1$,
$-\exp(\varepsilon + \ln v - v) < -e^{-1}$, so no real Lambert $W$ preimage exists. -/
theorem not_exists_mul_exp_lvFlowV_of_lt {ε v : ℝ} (hlt : v - Real.log v - ε < 1) :
    ¬ ∃ w : ℝ, w * Real.exp w = -Real.exp (ε + Real.log v - v) :=
  Real.not_exists_mul_exp_eq_of_lt (neg_lt_neg (Real.exp_lt_exp.mpr (by linarith)))

/-! ### 5. Population Extrema $u_{\min}, u_{\max}, v_{\min}, v_{\max}$ -/

/-- Minimum prey population $u_{\min}(\alpha, H) = -W_0(-\exp((1 - H) / \alpha))$. -/
noncomputable def lvUMin (α H : ℝ) : ℝ := -Real.lambertW (-Real.exp ((1 - H) / α))
theorem lvUMin_def (α H : ℝ) : lvUMin α H = -Real.lambertW (-Real.exp ((1 - H) / α)) := by rfl
@[simp, grind =]
theorem lvUMin_apply (α H : ℝ) : lvUMin α H = -Real.lambertW (-Real.exp ((1 - H) / α)) := by rfl

/-- Maximum prey population $u_{\max}(\alpha, H) = -W_{-1}(-\exp((1 - H) / \alpha))$. -/
noncomputable def lvUMax (α H : ℝ) : ℝ := -Real.lambertWNeg (-Real.exp ((1 - H) / α))
theorem lvUMax_def (α H : ℝ) : lvUMax α H = -Real.lambertWNeg (-Real.exp ((1 - H) / α)) := by rfl
@[simp, grind =]
theorem lvUMax_apply (α H : ℝ) : lvUMax α H = -Real.lambertWNeg (-Real.exp ((1 - H) / α)) := by rfl

/-- Minimum predator population $v_{\min}(\alpha, H) = -W_0(-\exp(\alpha - H))$. -/
noncomputable def lvVMin (α H : ℝ) : ℝ := -Real.lambertW (-Real.exp (α - H))
theorem lvVMin_def (α H : ℝ) : lvVMin α H = -Real.lambertW (-Real.exp (α - H)) := by rfl
@[simp, grind =]
theorem lvVMin_apply (α H : ℝ) : lvVMin α H = -Real.lambertW (-Real.exp (α - H)) := by rfl

/-- Maximum predator population $v_{\max}(\alpha, H) = -W_{-1}(-\exp(\alpha - H))$. -/
noncomputable def lvVMax (α H : ℝ) : ℝ := -Real.lambertWNeg (-Real.exp (α - H))
theorem lvVMax_def (α H : ℝ) : lvVMax α H = -Real.lambertWNeg (-Real.exp (α - H)) := by rfl
@[simp, grind =]
theorem lvVMax_apply (α H : ℝ) : lvVMax α H = -Real.lambertWNeg (-Real.exp (α - H)) := by rfl

private theorem sub_log_le_bounds {y c : ℝ} (hy : 0 < y) (hc : 1 ≤ c) (hle : y - Real.log y ≤ c) :
    -Real.lambertW (-Real.exp (-c)) ≤ y ∧ y ≤ -Real.lambertWNeg (-Real.exp (-c)) := by
  have hx1 : -Real.exp (-1) ≤ -Real.exp (-c) := neg_le_neg (Real.exp_le_exp.mpr (neg_le_neg hc))
  have hx0 : -Real.exp (-c) < 0 := neg_lt_zero.mpr (Real.exp_pos _)
  have hmul_le : (-y) * Real.exp (-y) ≤ -Real.exp (-c) := by
    rw [neg_mul_exp_neg_eq hy]; exact neg_le_neg (Real.exp_le_exp.mpr (by linarith))
  rcases le_total y 1 with hy1 | hy1
  · refine ⟨by linarith [(Real.le_lambertW_iff hx1 (by linarith)).mpr hmul_le],
      hy1.trans (by linarith [Real.lambertWNeg_le_neg_one hx1 hx0])⟩
  · refine ⟨(by linarith [Real.lambertW_ge_neg_one hx1] :
        -Real.lambertW (-Real.exp (-c)) ≤ 1).trans hy1, ?_⟩
    have hw_mem : (-y) * Real.exp (-y) ∈ Ico (-Real.exp (-1)) 0 :=
      ⟨Real.neg_exp_neg_one_le_mul_exp (-y),
        by rw [neg_mul_exp_neg_eq hy]; exact neg_lt_zero.mpr (Real.exp_pos _)⟩
    have hanti := Real.lambertWNeg_antiOn hw_mem ⟨hx1, hx0⟩ hmul_le
    rw [Real.lambertWNeg_mul_exp_self (by linarith)] at hanti; linarith

/-- Ordering $0 < u_{\min}(\alpha, H) < 1 < u_{\max}(\alpha, H)$ for $H > 1 + \alpha$. -/
theorem lvUMin_lt_one_lt_lvUMax {α H : ℝ} (hα : 0 < α) (hH : 1 + α < H) :
    0 < lvUMin α H ∧ lvUMin α H < 1 ∧ 1 < lvUMax α H := by
  have hc : 1 < (H - 1) / α := (lt_div_iff₀ hα).mpr (by linarith)
  have hx1 : -Real.exp (-1) < -Real.exp (-((H - 1) / α)) :=
    neg_lt_neg (Real.exp_lt_exp.mpr (neg_lt_neg hc))
  have hexp : (1 - H) / α = -((H - 1) / α) := by ring
  rw [lvUMin_apply, lvUMax_apply, hexp]
  exact ⟨(sub_log_neg_branch_neg_exp_neg isLVLambertBranch_lambertW hc.le).1,
    by linarith [Real.lambertW_neg_one_lt hx1],
    by linarith [Real.lambertWNeg_lt_neg_one hx1 (neg_lt_zero.mpr (Real.exp_pos _))]⟩

/-- Ordering $0 < v_{\min}(\alpha, H) < 1 < v_{\max}(\alpha, H)$ for $H > 1 + \alpha$. -/
theorem lvVMin_lt_one_lt_lvVMax {α H : ℝ} (hH : 1 + α < H) :
    0 < lvVMin α H ∧ lvVMin α H < 1 ∧ 1 < lvVMax α H := by
  have hc : 1 < H - α := by linarith
  have hx1 : -Real.exp (-1) < -Real.exp (-(H - α)) :=
    neg_lt_neg (Real.exp_lt_exp.mpr (neg_lt_neg hc))
  have hexp : α - H = -(H - α) := by ring
  rw [lvVMin_apply, lvVMax_apply, hexp]
  exact ⟨(sub_log_neg_branch_neg_exp_neg isLVLambertBranch_lambertW hc.le).1,
    by linarith [Real.lambertW_neg_one_lt hx1],
    by linarith [Real.lambertWNeg_lt_neg_one hx1 (neg_lt_zero.mpr (Real.exp_pos _))]⟩

/-- Nullcline intersection ($v = 1$, $u > 0$): $H_{\mathrm{LV}}(u, 1) = H$ iff $u = u_{\min}$ or
$u = u_{\max}$. -/
theorem lvEnergy_eq_iff_eq_lvUMin_or_lvUMax {α H u : ℝ} (hα : 0 < α) (hH : 1 + α < H)
    (hu : 0 < u) :
    lvEnergy α u 1 = H ↔ u = lvUMin α H ∨ u = lvUMax α H := by
  set c := (H - 1) / α
  have hc : 1 < c := (lt_div_iff₀ hα).mpr (by linarith)
  have hexp : (1 - H) / α = -c := by dsimp [c]; ring
  constructor
  · intro hE
    rw [lvEnergy_apply, Real.log_one, sub_zero] at hE
    have hdiv : u - Real.log u = c := by dsimp [c]; rw [eq_div_iff hα.ne']; linarith
    have hmul : (-u) * Real.exp (-u) = -Real.exp (-c) := by
      rw [neg_mul_exp_neg_eq hu]; congr 2; linarith
    have hor := (Real.mul_exp_eq_iff_of_neg_exp_neg_one_lt
      (neg_lt_neg (Real.exp_lt_exp.mpr (neg_lt_neg hc)))
      (neg_lt_zero.mpr (Real.exp_pos _)) (-u)).mp hmul
    rw [lvUMin_apply, lvUMax_apply, hexp]
    exact hor.imp (fun h ↦ by linarith) (fun h ↦ by linarith)
  · intro hor
    rw [lvEnergy_apply, Real.log_one, sub_zero]
    rw [lvUMin_apply, lvUMax_apply, hexp] at hor
    rcases hor with rfl | rfl
    · rw [(sub_log_neg_branch_neg_exp_neg isLVLambertBranch_lambertW hc.le).2]
      dsimp [c]; field_simp [hα.ne']; ring
    · rw [(sub_log_neg_branch_neg_exp_neg isLVLambertBranch_lambertWNeg hc.le).2]
      dsimp [c]; field_simp [hα.ne']; ring

/-- Global prey bounds $u_{\min}(\alpha, H) \le u \le u_{\max}(\alpha, H)$ along
$H_{\mathrm{LV}}(u, v) = H$. -/
theorem lvUMin_le_and_le_lvUMax_of_lvEnergy_eq {α H u v : ℝ} (hα : 0 < α) (hH : 1 + α ≤ H)
    (hu : 0 < u) (hv : 0 < v) (hE : lvEnergy α u v = H) :
    lvUMin α H ≤ u ∧ u ≤ lvUMax α H := by
  have hc : 1 ≤ (H - 1) / α := (le_div_iff₀ hα).mpr (by linarith)
  have hle : u - Real.log u ≤ (H - 1) / α := by
    rw [le_div_iff₀ hα]; rw [lvEnergy_apply] at hE; linarith [one_le_sub_log hv]
  have hexp : (1 - H) / α = -((H - 1) / α) := by ring
  rw [lvUMin_apply, lvUMax_apply, hexp]; exact sub_log_le_bounds hu hc hle

/-- Nullcline intersection ($u = 1$, $v > 0$): $H_{\mathrm{LV}}(1, v) = H$ iff $v = v_{\min}$ or
$v = v_{\max}$. -/
theorem lvEnergy_eq_iff_eq_lvVMin_or_lvVMax {α H v : ℝ} (hH : 1 + α < H) (hv : 0 < v) :
    lvEnergy α 1 v = H ↔ v = lvVMin α H ∨ v = lvVMax α H := by
  set c := H - α
  have hc : 1 < c := by dsimp [c]; linarith
  have hexp : α - H = -c := by dsimp [c]; ring
  constructor
  · intro hE
    rw [lvEnergy_apply, Real.log_one, sub_zero, mul_one] at hE
    have hmul : (-v) * Real.exp (-v) = -Real.exp (-c) := by
      rw [neg_mul_exp_neg_eq hv]; congr 2; dsimp [c]; linarith
    have hor := (Real.mul_exp_eq_iff_of_neg_exp_neg_one_lt
      (neg_lt_neg (Real.exp_lt_exp.mpr (neg_lt_neg hc)))
      (neg_lt_zero.mpr (Real.exp_pos _)) (-v)).mp hmul
    rw [lvVMin_apply, lvVMax_apply, hexp]
    exact hor.imp (fun h ↦ by linarith) (fun h ↦ by linarith)
  · intro hor
    rw [lvEnergy_apply, Real.log_one, sub_zero, mul_one]
    rw [lvVMin_apply, lvVMax_apply, hexp] at hor
    rcases hor with rfl | rfl
    · linarith [(sub_log_neg_branch_neg_exp_neg isLVLambertBranch_lambertW hc.le).2]
    · linarith [(sub_log_neg_branch_neg_exp_neg isLVLambertBranch_lambertWNeg hc.le).2]

/-- Global predator bounds $v_{\min}(\alpha, H) \le v \le v_{\max}(\alpha, H)$ along
$H_{\mathrm{LV}}(u, v) = H$. -/
theorem lvVMin_le_and_le_lvVMax_of_lvEnergy_eq {α H u v : ℝ} (hα : 0 < α) (hH : 1 + α ≤ H)
    (hu : 0 < u) (hv : 0 < v) (hE : lvEnergy α u v = H) :
    lvVMin α H ≤ v ∧ v ≤ lvVMax α H := by
  have hu1 : α ≤ α * (u - Real.log u) := by
    simpa using mul_le_mul_of_nonneg_left (one_le_sub_log hu) hα.le
  have hle : v - Real.log v ≤ H - α := by rw [lvEnergy_apply] at hE; linarith
  have hexp : α - H = -(H - α) := by ring
  rw [lvVMin_apply, lvVMax_apply, hexp]; exact sub_log_le_bounds hv (by linarith) hle

/-- Increasing $H_{\mathrm{LV}}$ strictly decreases $u_{\min}(\alpha, H)$. -/
theorem lvUMin_strictAnti_energy {α H₁ H₂ : ℝ} (hα : 0 < α) (hH₁ : 1 + α ≤ H₁) (hlt : H₁ < H₂) :
    lvUMin α H₂ < lvUMin α H₁ := by
  have hc₁ : (1 - H₁) / α ≤ -1 := (div_le_iff₀ hα).mpr (by linarith)
  have hx_lt : -Real.exp ((1 - H₁) / α) < -Real.exp ((1 - H₂) / α) :=
    neg_lt_neg (Real.exp_lt_exp.mpr (div_lt_div_of_pos_right (by linarith) hα))
  have hx₁ : -Real.exp (-1) ≤ -Real.exp ((1 - H₁) / α) := neg_le_neg (Real.exp_le_exp.mpr hc₁)
  simp only [lvUMin_apply]; linarith [Real.lambertW_strictMonoOn hx₁ (hx₁.trans hx_lt.le) hx_lt]

/-- Increasing $H_{\mathrm{LV}}$ strictly increases $u_{\max}(\alpha, H)$. -/
theorem lvUMax_strictMono_energy {α H₁ H₂ : ℝ} (hα : 0 < α) (hH₁ : 1 + α ≤ H₁) (hlt : H₁ < H₂) :
    lvUMax α H₁ < lvUMax α H₂ := by
  have hc₁ : (1 - H₁) / α ≤ -1 := (div_le_iff₀ hα).mpr (by linarith)
  have hx_lt : -Real.exp ((1 - H₁) / α) < -Real.exp ((1 - H₂) / α) :=
    neg_lt_neg (Real.exp_lt_exp.mpr (div_lt_div_of_pos_right (by linarith) hα))
  have hx₁ : -Real.exp ((1 - H₁) / α) ∈ Ico (-Real.exp (-1)) 0 :=
    ⟨neg_le_neg (Real.exp_le_exp.mpr hc₁), neg_lt_zero.mpr (Real.exp_pos _)⟩
  simp only [lvUMax_apply]
  linarith [Real.lambertWNeg_strictAntiOn hx₁ ⟨hx₁.1.trans hx_lt.le,
    neg_lt_zero.mpr (Real.exp_pos _)⟩ hx_lt]

/-- Increasing $H_{\mathrm{LV}}$ strictly decreases $v_{\min}(\alpha, H)$. -/
theorem lvVMin_strictAnti_energy {α H₁ H₂ : ℝ} (hH₁ : 1 + α ≤ H₁) (hlt : H₁ < H₂) :
    lvVMin α H₂ < lvVMin α H₁ := by
  have hx_lt : -Real.exp (α - H₁) < -Real.exp (α - H₂) :=
    neg_lt_neg (Real.exp_lt_exp.mpr (by linarith))
  have hx₁ : -Real.exp (-1) ≤ -Real.exp (α - H₁) := neg_le_neg (Real.exp_le_exp.mpr (by linarith))
  simp only [lvVMin_apply]; linarith [Real.lambertW_strictMonoOn hx₁ (hx₁.trans hx_lt.le) hx_lt]

/-- Increasing $H_{\mathrm{LV}}$ strictly increases $v_{\max}(\alpha, H)$. -/
theorem lvVMax_strictMono_energy {α H₁ H₂ : ℝ} (hH₁ : 1 + α ≤ H₁) (hlt : H₁ < H₂) :
    lvVMax α H₁ < lvVMax α H₂ := by
  have hx_lt : -Real.exp (α - H₁) < -Real.exp (α - H₂) :=
    neg_lt_neg (Real.exp_lt_exp.mpr (by linarith))
  have hx₁ : -Real.exp (α - H₁) ∈ Ico (-Real.exp (-1)) 0 :=
    ⟨neg_le_neg (Real.exp_le_exp.mpr (by linarith)), neg_lt_zero.mpr (Real.exp_pos _)⟩
  simp only [lvVMax_apply]
  linarith [Real.lambertWNeg_strictAntiOn hx₁ ⟨hx₁.1.trans hx_lt.le,
    neg_lt_zero.mpr (Real.exp_pos _)⟩ hx_lt]

private theorem lvExtrema_strict_of_energy_lt {α H₁ H₂ : ℝ} (hα : 0 < α) (hH₁ : 1 + α ≤ H₁)
    (hlt : H₁ < H₂) :
    lvUMin α H₂ < lvUMin α H₁ ∧ lvUMax α H₁ < lvUMax α H₂ ∧
      lvVMin α H₂ < lvVMin α H₁ ∧ lvVMax α H₁ < lvVMax α H₂ :=
  ⟨lvUMin_strictAnti_energy hα hH₁ hlt, lvUMax_strictMono_energy hα hH₁ hlt,
    lvVMin_strictAnti_energy hH₁ hlt, lvVMax_strictMono_energy hH₁ hlt⟩

/-- Widening of $(u_{\min}, u_{\max}, v_{\min}, v_{\max})$ under
$\Gamma_{2,\varepsilon}^{\mathrm{LV},u}$ ($\varepsilon > 0$) on $W_0$. -/
theorem lvExtrema_lvFlowU_lambertW_of_pos {α ε u v : ℝ} (hα : 0 < α) (hu : 0 < u) (hv : 0 < v)
    (hε : 0 < ε) (hdom : α ≤ lvSu α u + ε) :
    let q := lvFlowU Real.lambertW α ε (u, v)
    lvUMin α (lvEnergy α q.1 q.2) < lvUMin α (lvEnergy α u v) ∧
      lvUMax α (lvEnergy α u v) < lvUMax α (lvEnergy α q.1 q.2) ∧
      lvVMin α (lvEnergy α q.1 q.2) < lvVMin α (lvEnergy α u v) ∧
      lvVMax α (lvEnergy α u v) < lvVMax α (lvEnergy α q.1 q.2) := by
  dsimp only
  rw [lvEnergy_lvFlowU_lambertW hα hdom]
  exact lvExtrema_strict_of_energy_lt hα (one_add_le_lvEnergy hα hu hv) (by linarith)

/-- Widening of $(u_{\min}, u_{\max}, v_{\min}, v_{\max})$ under
$\Gamma_{2,\varepsilon}^{\mathrm{LV},u}$ ($\varepsilon > 0$) on $W_{-1}$. -/
theorem lvExtrema_lvFlowU_lambertWNeg_of_pos {α ε u v : ℝ} (hα : 0 < α) (hu : 0 < u)
    (hv : 0 < v) (hε : 0 < ε) (hdom : α ≤ lvSu α u + ε) :
    let q := lvFlowU Real.lambertWNeg α ε (u, v)
    lvUMin α (lvEnergy α q.1 q.2) < lvUMin α (lvEnergy α u v) ∧
      lvUMax α (lvEnergy α u v) < lvUMax α (lvEnergy α q.1 q.2) ∧
      lvVMin α (lvEnergy α q.1 q.2) < lvVMin α (lvEnergy α u v) ∧
      lvVMax α (lvEnergy α u v) < lvVMax α (lvEnergy α q.1 q.2) := by
  dsimp only
  rw [lvEnergy_lvFlowU_lambertWNeg hα hdom]
  exact lvExtrema_strict_of_energy_lt hα (one_add_le_lvEnergy hα hu hv) (by linarith)

/-- Narrowing of $(u_{\min}, u_{\max}, v_{\min}, v_{\max})$ under
$\Gamma_{2,\varepsilon}^{\mathrm{LV},v}$ ($\varepsilon > 0$) on $W_0$. -/
theorem lvExtrema_lvFlowV_lambertW_of_pos {α ε u v : ℝ} (hα : 0 < α) (hu : 0 < u) (hε : 0 < ε)
    (hdom : 1 ≤ v - Real.log v - ε) :
    let q := lvFlowV Real.lambertW ε (u, v)
    lvUMin α (lvEnergy α u v) < lvUMin α (lvEnergy α q.1 q.2) ∧
      lvUMax α (lvEnergy α q.1 q.2) < lvUMax α (lvEnergy α u v) ∧
      lvVMin α (lvEnergy α u v) < lvVMin α (lvEnergy α q.1 q.2) ∧
      lvVMax α (lvEnergy α q.1 q.2) < lvVMax α (lvEnergy α u v) := by
  dsimp only
  rw [lvEnergy_lvFlowV_lambertW hdom]
  have hlow : 1 + α ≤ lvEnergy α u v - ε := by
    have hu1 : α ≤ α * (u - Real.log u) := by
      simpa using mul_le_mul_of_nonneg_left (one_le_sub_log hu) hα.le
    rw [lvEnergy_apply]; linarith
  exact lvExtrema_strict_of_energy_lt hα hlow (by linarith)

/-- Narrowing of $(u_{\min}, u_{\max}, v_{\min}, v_{\max})$ under
$\Gamma_{2,\varepsilon}^{\mathrm{LV},v}$ ($\varepsilon > 0$) on $W_{-1}$. -/
theorem lvExtrema_lvFlowV_lambertWNeg_of_pos {α ε u v : ℝ} (hα : 0 < α) (hu : 0 < u) (hε : 0 < ε)
    (hdom : 1 ≤ v - Real.log v - ε) :
    let q := lvFlowV Real.lambertWNeg ε (u, v)
    lvUMin α (lvEnergy α u v) < lvUMin α (lvEnergy α q.1 q.2) ∧
      lvUMax α (lvEnergy α q.1 q.2) < lvUMax α (lvEnergy α u v) ∧
      lvVMin α (lvEnergy α u v) < lvVMin α (lvEnergy α q.1 q.2) ∧
      lvVMax α (lvEnergy α q.1 q.2) < lvVMax α (lvEnergy α u v) := by
  dsimp only
  rw [lvEnergy_lvFlowV_lambertWNeg hdom]
  have hlow : 1 + α ≤ lvEnergy α u v - ε := by
    have hu1 : α ≤ α * (u - Real.log u) := by
      simpa using mul_le_mul_of_nonneg_left (one_le_sub_log hu) hα.le
    rw [lvEnergy_apply]; linarith
  exact lvExtrema_strict_of_energy_lt hα hlow (by linarith)

end Papers.arxiv_2302_10053
