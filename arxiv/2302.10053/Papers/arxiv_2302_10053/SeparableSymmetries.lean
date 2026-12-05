module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Johannes G. Borgqvist, Fredrik Ohlsson, Ruth E. Baker, "Energy translation symmetries and
dynamics of separable autonomous two-dimensional ODEs", arXiv:2302.10053 (v2),
https://arxiv.org/abs/2302.10053. Original paper copyright (c) 2023 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Papers.arxiv_2302_10053.PlanarODE
public import Papers.arxiv_2302_10053.LieSymmetry

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Orthogonal Phase-Plane Symmetries of Separable Two-Dimensional ODEs

This module formalizes Section 2.3 and the energy-space transitivity claims of Section 4 of
Borgqvist, Ohlsson, and Baker (`arXiv:2302.10053v2`), establishing the conserved internal energy
$H(u, v) = s_v(v) - s_u(u)$, Theorem 1 (`thm:separable`, existence and orthogonality of $Y_u$ and
$Y_v$), Theorem 2 (`thm:interpretation_separable_symmetries`, canonical coordinates, energy
translations $H \mapsto H \mp \varepsilon$, non-triviality on solution curves, and invariance of
phase-plane trajectories), and the simplified $h(u, v) = 1$ lifting equation.

## Main declarations

* `Papers.«arxiv-2302.10053».sepOmegaU`, `Papers.«arxiv-2302.10053».sepOmegaV`,
  `Papers.«arxiv-2302.10053».sepInternalEnergy`, `Papers.«arxiv-2302.10053».sepCanonicalSu`,
  `Papers.«arxiv-2302.10053».sepCanonicalSv`,
  `Papers.«arxiv-2302.10053».sepIntegralEnergy`: separable reaction terms, definite-integral
  canonical coordinates, and internal energy.
* `Papers.«arxiv-2302.10053».hasDerivAt_sepInternalEnergy_autSol_eq_zero`,
  `Papers.«arxiv-2302.10053».hasDerivAt_sepInternalEnergy_phaseSol_eq_zero`,
  `Papers.«arxiv-2302.10053».hasDerivAt_sepIntegralEnergy_autSol_eq_zero`,
  `Papers.«arxiv-2302.10053».hasDerivAt_sepIntegralEnergy_phaseSol_eq_zero`,
  `Papers.«arxiv-2302.10053».sepInternalEnergy_const_of_isPhasePlaneSolOn`: conservation of
  internal energy along time-domain and phase-plane trajectories.
* `Papers.«arxiv-2302.10053».sepZetaU`, `Papers.«arxiv-2302.10053».sepZetaV`,
  `Papers.«arxiv-2302.10053».sepGeneratorU`, `Papers.«arxiv-2302.10053».sepGeneratorV`:
  orthogonal symmetry generators $Y_u$ and $Y_v$.
* `Papers.«arxiv-2302.10053».isPhasePlaneSymmetryAt_sepGeneratorU`,
  `Papers.«arxiv-2302.10053».isPhasePlaneSymmetryAt_sepGeneratorV`,
  `Papers.«arxiv-2302.10053».isPhasePlaneSymmetryAt_linearComb_sepGenerator`,
  `Papers.«arxiv-2302.10053».sepGeneratorU_inner_sepGeneratorV_eq_zero`:
  orthogonal phase-plane Lie symmetries (`thm:separable`).
* `Papers.«arxiv-2302.10053».isCanonicalCoordAt_sepGeneratorU`,
  `Papers.«arxiv-2302.10053».isCanonicalCoordAt_sepGeneratorV`,
  `Papers.«arxiv-2302.10053».isCanonicalCoordAt_sepGeneratorU_integral`,
  `Papers.«arxiv-2302.10053».isCanonicalCoordAt_sepGeneratorV_integral`,
  `Papers.«arxiv-2302.10053».hasDerivAt_sepInternalEnergy_flow_u`,
  `Papers.«arxiv-2302.10053».hasDerivAt_sepInternalEnergy_flow_v`,
  `Papers.«arxiv-2302.10053».hasDerivAt_sepIntegralEnergy_flow_u`,
  `Papers.«arxiv-2302.10053».hasDerivAt_sepIntegralEnergy_flow_v`,
  `Papers.«arxiv-2302.10053».isPhasePlaneSolAt_of_canonicalShift_u`,
  `Papers.«arxiv-2302.10053».isPhasePlaneSolAt_of_canonicalShift_v`,
  `Papers.«arxiv-2302.10053».exists_canonicalShift_u_near`,
  `Papers.«arxiv-2302.10053».exists_canonicalShift_u_sepInternalEnergy_eq_of_mem_range`:
  canonical coordinates, energy-translation action (`thm:interpretation_separable_symmetries`),
  trajectory preservation, non-triviality, and energy-space transitivity.
* `Papers.«arxiv-2302.10053».liftingRHS_sepGeneratorU_unit_h`,
  `Papers.«arxiv-2302.10053».liftingRHS_sepGeneratorV_unit_h`,
  `Papers.«arxiv-2302.10053».isLiftingSolutionAt_sepGeneratorU_unit_h_of_comp`,
  `Papers.«arxiv-2302.10053».isLiftingSolutionAt_sepGeneratorV_unit_h_of_comp`: simplified lifting
  equation for $h(u, v) = 1$ and general first-integral lift theorems.

## Source correspondence

* `eq:sep_reac` -> `sepOmegaU`, `sepOmegaV`, `phasePlaneSlope_sepOmega`
* `eq:internal_energy`, `eq:internal_energy_canonical` -> `sepInternalEnergy`,
  `sepCanonicalSu`, `sepCanonicalSv`, `sepIntegralEnergy`,
  `hasDerivAt_sepInternalEnergy_autSol_eq_zero`,
  `hasDerivAt_sepInternalEnergy_phaseSol_eq_zero`,
  `hasDerivAt_sepIntegralEnergy_autSol_eq_zero`,
  `hasDerivAt_sepIntegralEnergy_phaseSol_eq_zero`,
  `sepInternalEnergy_const_of_isPhasePlaneSolOn`
* `thm:separable`, `eq:Y_u`, `eq:Y_v` -> `sepZetaU`, `sepZetaV`, `sepGeneratorU`, `sepGeneratorV`,
  `isPhaseSymmetryJet_sepGeneratorU`, `isPhaseSymmetryJet_sepGeneratorV`,
  `isPhasePlaneSymmetryAt_sepGeneratorU`, `isPhasePlaneSymmetryAt_sepGeneratorV`,
  `isPhasePlaneSymmetryAt_linearComb_sepGenerator`, `sepGeneratorU_inner_sepGeneratorV_eq_zero`
* `thm:interpretation_separable_symmetries`, `eq:Gamma_u_v` ->
  `isCanonicalCoordAt_sepGeneratorU`, `isCanonicalCoordAt_sepGeneratorV`,
  `isCanonicalCoordAt_sepGeneratorU_integral`, `isCanonicalCoordAt_sepGeneratorV_integral`,
  `planarDirDeriv_sepGeneratorU_sepInternalEnergy`,
  `planarDirDeriv_sepGeneratorV_sepInternalEnergy`,
  `hasDerivAt_sepInternalEnergy_flow_u`, `hasDerivAt_sepInternalEnergy_flow_v`,
  `sepInternalEnergy_flow_u`, `sepInternalEnergy_flow_v`,
  `hasDerivAt_sepIntegralEnergy_flow_u`, `hasDerivAt_sepIntegralEnergy_flow_v`,
  `sepInternalEnergy_of_canonicalShift_u`, `sepInternalEnergy_of_canonicalShift_v`,
  `disjoint_energyLevelSet_sub`, `disjoint_energyLevelSet_add`,
  `isPhasePlaneSolAt_of_canonicalShift_u`, `isPhasePlaneSolAt_of_canonicalShift_v`,
  `exists_canonicalShift_u_near`, `exists_canonicalShift_v_near`
* Section 2.3 simplified lifting equation -> `liftingRHS_sepGeneratorU_unit_h`,
  `liftingRHS_sepGeneratorV_unit_h`, `liftingRHS_sepGeneratorSum_unit_h`,
  `isLiftingSolutionAt_sepGeneratorU_unit_h_of_comp`,
  `isLiftingSolutionAt_sepGeneratorV_unit_h_of_comp`
* Section 4 discussion claims -> `exists_canonicalShift_u_sepInternalEnergy_eq_of_mem_range`,
  `exists_canonicalShift_v_sepInternalEnergy_eq_of_mem_range`,
  `exists_timeAndEnergyShift_u_of_mem_range`, `exists_timeAndEnergyShift_v_of_mem_range`

## Formalization notes

None for the theorem statements and displayed equations in Section 2.3.
-/

public section

namespace Papers.arxiv_2302_10053

open Filter Set
open scoped Topology

/-! ### 1. Separable Reaction Terms and Internal Energy Conservation -/

/-- The $u$-component reaction term $\omega_u(u, v) = f_u(u) g_u(v) h(u, v)$ of a separable
autonomous two-dimensional ODE system. -/
def sepOmegaU (f_u g_u : ℝ → ℝ) (h : ℝ → ℝ → ℝ) (u v : ℝ) : ℝ :=
  f_u u * g_u v * h u v

theorem sepOmegaU_def (f_u g_u : ℝ → ℝ) (h : ℝ → ℝ → ℝ) (u v : ℝ) :
    sepOmegaU f_u g_u h u v = f_u u * g_u v * h u v := by rfl

@[simp, grind =]
theorem sepOmegaU_apply (f_u g_u : ℝ → ℝ) (h : ℝ → ℝ → ℝ) (u v : ℝ) :
    sepOmegaU f_u g_u h u v = f_u u * g_u v * h u v := by rfl

/-- The $v$-component reaction term $\omega_v(u, v) = f_v(u) g_v(v) h(u, v)$ of a separable
autonomous two-dimensional ODE system. -/
def sepOmegaV (f_v g_v : ℝ → ℝ) (h : ℝ → ℝ → ℝ) (u v : ℝ) : ℝ :=
  f_v u * g_v v * h u v

theorem sepOmegaV_def (f_v g_v : ℝ → ℝ) (h : ℝ → ℝ → ℝ) (u v : ℝ) :
    sepOmegaV f_v g_v h u v = f_v u * g_v v * h u v := by rfl

@[simp, grind =]
theorem sepOmegaV_apply (f_v g_v : ℝ → ℝ) (h : ℝ → ℝ → ℝ) (u v : ℝ) :
    sepOmegaV f_v g_v h u v = f_v u * g_v v * h u v := by rfl

/-- The separable $u$-reaction term $\omega_u(u, v) = f_u(u) g_u(v) h(u, v)$ is non-zero if and
only if each factor $f_u(u)$, $g_u(v)$, and $h(u, v)$ is non-zero. -/
theorem sepOmegaU_ne_zero_iff {f_u g_u : ℝ → ℝ} {h : ℝ → ℝ → ℝ} {u v : ℝ} :
    sepOmegaU f_u g_u h u v ≠ 0 ↔ f_u u ≠ 0 ∧ g_u v ≠ 0 ∧ h u v ≠ 0 := by
  simp [and_assoc]

/-- For a separable system with $f_u(u) \neq 0$, $g_u(v) \neq 0$, and $h(u, v) \neq 0$, the common
factor $h(u, v)$ cancels in the phase-plane slope
$\Omega(u, v) = (f_v(u) g_v(v)) / (f_u(u) g_u(v))$. -/
theorem phasePlaneSlope_sepOmega {f_u f_v g_u g_v : ℝ → ℝ} {h : ℝ → ℝ → ℝ} {u v : ℝ}
    (hfu : f_u u ≠ 0) (hgu : g_u v ≠ 0) (hh : h u v ≠ 0) :
    phasePlaneSlope (sepOmegaU f_u g_u h) (sepOmegaV f_v g_v h) u v =
      (f_v u * g_v v) / (f_u u * g_u v) := by
  simp only [phasePlaneSlope_apply, sepOmegaU_apply, sepOmegaV_apply]
  field_simp [hfu, hgu, hh]

/-- When $f_u(u) \neq 0$, $g_u(v) \neq 0$, and $h(u, v) \neq 0$, the denominator
$\omega_u(u, v) = f_u(u) g_u(v) h(u, v)$ is non-zero and the phase-plane slope reduces to
$(f_v(u) g_v(v)) / (f_u(u) g_u(v))$. -/
theorem sepOmegaU_ne_zero_and_phasePlaneSlope_eq {f_u f_v g_u g_v : ℝ → ℝ} {h : ℝ → ℝ → ℝ}
    {u v : ℝ} (hfu : f_u u ≠ 0) (hgu : g_u v ≠ 0) (hh : h u v ≠ 0) :
    sepOmegaU f_u g_u h u v ≠ 0 ∧
      phasePlaneSlope (sepOmegaU f_u g_u h) (sepOmegaV f_v g_v h) u v =
        (f_v u * g_v v) / (f_u u * g_u v) :=
  ⟨sepOmegaU_ne_zero_iff.mpr ⟨hfu, hgu, hh⟩, phasePlaneSlope_sepOmega hfu hgu hh⟩

/-- The internal energy (first integral) $H(u, v) = s_v(v) - s_u(u)$ of a separable autonomous
two-dimensional ODE system, where $s_u'(u) = f_v(u) / f_u(u)$ and $s_v'(v) = g_u(v) / g_v(v)$. -/
def sepInternalEnergy (s_u s_v : ℝ → ℝ) (u v : ℝ) : ℝ :=
  s_v v - s_u u

theorem sepInternalEnergy_def (s_u s_v : ℝ → ℝ) (u v : ℝ) :
    sepInternalEnergy s_u s_v u v = s_v v - s_u u := by rfl

@[simp, grind =]
theorem sepInternalEnergy_apply (s_u s_v : ℝ → ℝ) (u v : ℝ) :
    sepInternalEnergy s_u s_v u v = s_v v - s_u u := by rfl

/-- Partial derivative $\partial_u H = -f_v(u) / f_u(u)$ of the internal energy
$H(u, v) = s_v(v) - s_u(u)$. -/
theorem hasDerivAt_sepInternalEnergy_u {f_u f_v s_u s_v : ℝ → ℝ} {u v : ℝ}
    (hsu : HasDerivAt s_u (f_v u / f_u u) u) :
    HasDerivAt (fun x ↦ sepInternalEnergy s_u s_v x v) (-(f_v u / f_u u)) u := by
  simpa only [sepInternalEnergy_apply, zero_sub] using (hasDerivAt_const u (s_v v)).fun_sub hsu

/-- Partial derivative $\partial_v H = g_u(v) / g_v(v)$ of the internal energy
$H(u, v) = s_v(v) - s_u(u)$. -/
theorem hasDerivAt_sepInternalEnergy_v {g_u g_v s_u s_v : ℝ → ℝ} {u v : ℝ}
    (hsv : HasDerivAt s_v (g_u v / g_v v) v) :
    HasDerivAt (fun y ↦ sepInternalEnergy s_u s_v u y) (g_u v / g_v v) v := by
  simpa only [sepInternalEnergy_apply] using hsv.sub_const (s_u u)

/-- First-integral orthogonality identity $\omega_u \partial_u H + \omega_v \partial_v H = 0$
for any separable reaction system with $f_u(u) \neq 0$ and $g_v(v) \neq 0$. -/
theorem firstIntegral_eq_zero_sepOmega {f_u f_v g_u g_v : ℝ → ℝ} {h : ℝ → ℝ → ℝ} {u v : ℝ}
    (hfu : f_u u ≠ 0) (hgv : g_v v ≠ 0) :
    sepOmegaU f_u g_u h u v * (-(f_v u / f_u u)) +
      sepOmegaV f_v g_v h u v * (g_u v / g_v v) = 0 := by
  simp only [sepOmegaU_apply, sepOmegaV_apply]
  field_simp [hfu, hgv]
  ring

/-- Conservation of the internal energy $H(u(t), v(t)) = s_v(v(t)) - s_u(u(t))$ along any
solution trajectory $(u(t), v(t))$ of a separable autonomous two-state ODE system. -/
theorem hasDerivAt_sepInternalEnergy_autSol_eq_zero {f_u f_v g_u g_v : ℝ → ℝ}
    {h : ℝ → ℝ → ℝ} {s_u s_v u v : ℝ → ℝ} {t : ℝ}
    (hsol : IsAutTwoStateSolAt (sepOmegaU f_u g_u h) (sepOmegaV f_v g_v h) u v t)
    (hfu : f_u (u t) ≠ 0) (hgv : g_v (v t) ≠ 0)
    (hsu : HasDerivAt s_u (f_v (u t) / f_u (u t)) (u t))
    (hsv : HasDerivAt s_v (g_u (v t) / g_v (v t)) (v t)) :
    HasDerivAt (fun τ ↦ sepInternalEnergy s_u s_v (u τ) (v τ)) 0 t := by
  rw [isAutTwoStateSolAt_iff] at hsol
  rcases hsol with ⟨hu, hv⟩
  have hcomp_v :
      HasDerivAt (fun τ ↦ s_v (v τ))
        ((g_u (v t) / g_v (v t)) * sepOmegaV f_v g_v h (u t) (v t)) t :=
    hsv.comp t hv
  have hcomp_u :
      HasDerivAt (fun τ ↦ s_u (u τ))
        ((f_v (u t) / f_u (u t)) * sepOmegaU f_u g_u h (u t) (v t)) t :=
    hsu.comp t hu
  have hdiff :
      HasDerivAt (fun τ ↦ sepInternalEnergy s_u s_v (u τ) (v τ))
        ((g_u (v t) / g_v (v t)) * sepOmegaV f_v g_v h (u t) (v t) -
          (f_v (u t) / f_u (u t)) * sepOmegaU f_u g_u h (u t) (v t)) t := by
    simpa only [sepInternalEnergy_apply] using hcomp_v.fun_sub hcomp_u
  have hzero :
      (g_u (v t) / g_v (v t)) * sepOmegaV f_v g_v h (u t) (v t) -
        (f_v (u t) / f_u (u t)) * sepOmegaU f_u g_u h (u t) (v t) = 0 := by
    simp only [sepOmegaU_apply, sepOmegaV_apply]
    field_simp [hfu, hgv]
    ring
  rwa [hzero] at hdiff

/-- Conservation of the internal energy $H(u, V(u)) = s_v(V(u)) - s_u(u)$ along any phase-plane
solution curve $u \mapsto V(u)$ of a separable system. -/
theorem hasDerivAt_sepInternalEnergy_phaseSol_eq_zero {f_u f_v g_u g_v : ℝ → ℝ}
    {h : ℝ → ℝ → ℝ} {s_u s_v V : ℝ → ℝ} {u : ℝ}
    (hsol : IsPhasePlaneSolAt (sepOmegaU f_u g_u h) (sepOmegaV f_v g_v h) V u)
    (hgv : g_v (V u) ≠ 0)
    (hsu : HasDerivAt s_u (f_v u / f_u u) u)
    (hsv : HasDerivAt s_v (g_u (V u) / g_v (V u)) (V u)) :
    HasDerivAt (fun x ↦ sepInternalEnergy s_u s_v x (V x)) 0 u := by
  rw [isPhasePlaneSolAt_iff] at hsol
  rcases hsol with ⟨hωu, hV⟩
  rcases sepOmegaU_ne_zero_iff.mp hωu with ⟨hfu, hgu, hh⟩
  have hcomp_v :
      HasDerivAt (fun x ↦ s_v (V x))
        ((g_u (V u) / g_v (V u)) *
          phasePlaneSlope (sepOmegaU f_u g_u h) (sepOmegaV f_v g_v h) u (V u)) u :=
    hsv.comp u hV
  have hdiff :
      HasDerivAt (fun x ↦ sepInternalEnergy s_u s_v x (V x))
        ((g_u (V u) / g_v (V u)) *
          phasePlaneSlope (sepOmegaU f_u g_u h) (sepOmegaV f_v g_v h) u (V u) -
          f_v u / f_u u) u := by
    simpa only [sepInternalEnergy_apply] using hcomp_v.fun_sub hsu
  have hzero :
      (g_u (V u) / g_v (V u)) *
        phasePlaneSlope (sepOmegaU f_u g_u h) (sepOmegaV f_v g_v h) u (V u) -
        f_v u / f_u u = 0 := by
    rw [phasePlaneSlope_sepOmega hfu hgu hh]
    field_simp [hfu, hgu, hgv]
    ring
  rwa [hzero] at hdiff

/-- On any interval $[a, b]$, a phase-plane solution curve $V$ has constant internal energy
$H(x, V(x)) = H(a, V(a))$. -/
theorem sepInternalEnergy_const_of_isPhasePlaneSolOn {f_u f_v g_u g_v : ℝ → ℝ}
    {h : ℝ → ℝ → ℝ} {s_u s_v V : ℝ → ℝ} {a b : ℝ}
    (hsol : IsPhasePlaneSolOn (sepOmegaU f_u g_u h) (sepOmegaV f_v g_v h) V (Icc a b))
    (hgv : ∀ x ∈ Icc a b, g_v (V x) ≠ 0)
    (hsu : ∀ x ∈ Icc a b, HasDerivAt s_u (f_v x / f_u x) x)
    (hsv : ∀ x ∈ Icc a b, HasDerivAt s_v (g_u (V x) / g_v (V x)) (V x)) :
    ∀ x ∈ Icc a b, sepInternalEnergy s_u s_v x (V x) = sepInternalEnergy s_u s_v a (V a) := by
  rw [isPhasePlaneSolOn_iff] at hsol
  have hder : ∀ x ∈ Icc a b,
      HasDerivAt (fun t ↦ sepInternalEnergy s_u s_v t (V t)) 0 x :=
    fun x hx ↦ hasDerivAt_sepInternalEnergy_phaseSol_eq_zero (hsol x hx) (hgv x hx)
      (hsu x hx) (hsv x hx)
  exact constant_of_has_deriv_right_zero
    (fun x hx ↦ (hder x hx).continuousAt.continuousWithinAt)
    (fun x hx ↦ (hder x (Ico_subset_Icc_self hx)).hasDerivWithinAt)

/-- On any time interval $[t_1, t_2]$, a solution trajectory $(u(t), v(t))$ of a separable
autonomous ODE system conserves the internal energy $H(u(t), v(t)) = H(u(t_1), v(t_1))$. -/
theorem sepInternalEnergy_const_of_isAutTwoStateSolOn {f_u f_v g_u g_v : ℝ → ℝ}
    {h : ℝ → ℝ → ℝ} {s_u s_v u v : ℝ → ℝ} {t₁ t₂ : ℝ}
    (hsol : IsAutTwoStateSolOn (sepOmegaU f_u g_u h) (sepOmegaV f_v g_v h) u v (Icc t₁ t₂))
    (hfu : ∀ t ∈ Icc t₁ t₂, f_u (u t) ≠ 0) (hgv : ∀ t ∈ Icc t₁ t₂, g_v (v t) ≠ 0)
    (hsu : ∀ t ∈ Icc t₁ t₂, HasDerivAt s_u (f_v (u t) / f_u (u t)) (u t))
    (hsv : ∀ t ∈ Icc t₁ t₂, HasDerivAt s_v (g_u (v t) / g_v (v t)) (v t)) :
    ∀ t ∈ Icc t₁ t₂,
      sepInternalEnergy s_u s_v (u t) (v t) = sepInternalEnergy s_u s_v (u t₁) (v t₁) := by
  rw [isAutTwoStateSolOn_iff] at hsol
  have hder : ∀ t ∈ Icc t₁ t₂,
      HasDerivAt (fun τ ↦ sepInternalEnergy s_u s_v (u τ) (v τ)) 0 t :=
    fun t ht ↦ hasDerivAt_sepInternalEnergy_autSol_eq_zero (hsol t ht) (hfu t ht) (hgv t ht)
      (hsu t ht) (hsv t ht)
  exact constant_of_has_deriv_right_zero
    (fun t ht ↦ (hder t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ (hder t (Ico_subset_Icc_self ht)).hasDerivWithinAt)

/-- Canonical $u$-coordinate antiderivative
$s_u(u) = \int_{u_0}^u \frac{f_v(x)}{f_u(x)}\,\mathrm{d}x$ constructed directly from continuous
factors $f_u, f_v$ with $f_u \neq 0$. -/
noncomputable def sepCanonicalSu (f_u f_v : ℝ → ℝ) (u₀ u : ℝ) : ℝ :=
  ∫ x in u₀..u, f_v x / f_u x

theorem sepCanonicalSu_def (f_u f_v : ℝ → ℝ) (u₀ u : ℝ) :
    sepCanonicalSu f_u f_v u₀ u = ∫ x in u₀..u, f_v x / f_u x := by rfl

@[simp, grind =]
theorem sepCanonicalSu_apply (f_u f_v : ℝ → ℝ) (u₀ u : ℝ) :
    sepCanonicalSu f_u f_v u₀ u = ∫ x in u₀..u, f_v x / f_u x := by rfl

/-- Canonical $v$-coordinate antiderivative
$s_v(v) = \int_{v_0}^v \frac{g_u(y)}{g_v(y)}\,\mathrm{d}y$ constructed directly from continuous
factors $g_u, g_v$ with $g_v \neq 0$. -/
noncomputable def sepCanonicalSv (g_u g_v : ℝ → ℝ) (v₀ v : ℝ) : ℝ :=
  ∫ y in v₀..v, g_u y / g_v y

theorem sepCanonicalSv_def (g_u g_v : ℝ → ℝ) (v₀ v : ℝ) :
    sepCanonicalSv g_u g_v v₀ v = ∫ y in v₀..v, g_u y / g_v y := by rfl

@[simp, grind =]
theorem sepCanonicalSv_apply (g_u g_v : ℝ → ℝ) (v₀ v : ℝ) :
    sepCanonicalSv g_u g_v v₀ v = ∫ y in v₀..v, g_u y / g_v y := by rfl

/-- Direct definite-integral internal energy
$$H(u, v) = \int_{v_0}^v \frac{g_u(y)}{g_v(y)}\,\mathrm{d}y -
  \int_{u_0}^u \frac{f_v(x)}{f_u(x)}\,\mathrm{d}x.$$ -/
noncomputable def sepIntegralEnergy (f_u f_v g_u g_v : ℝ → ℝ) (u₀ v₀ u v : ℝ) : ℝ :=
  sepInternalEnergy (sepCanonicalSu f_u f_v u₀) (sepCanonicalSv g_u g_v v₀) u v

theorem sepIntegralEnergy_def (f_u f_v g_u g_v : ℝ → ℝ) (u₀ v₀ u v : ℝ) :
    sepIntegralEnergy f_u f_v g_u g_v u₀ v₀ u v =
      sepInternalEnergy (sepCanonicalSu f_u f_v u₀) (sepCanonicalSv g_u g_v v₀) u v := by rfl

@[simp, grind =]
theorem sepIntegralEnergy_apply (f_u f_v g_u g_v : ℝ → ℝ) (u₀ v₀ u v : ℝ) :
    sepIntegralEnergy f_u f_v g_u g_v u₀ v₀ u v =
      (∫ y in v₀..v, g_u y / g_v y) - ∫ x in u₀..u, f_v x / f_u x := by rfl

/-- Fundamental-theorem-of-calculus derivative $s_u'(u) = f_v(u) / f_u(u)$ of `sepCanonicalSu`
on any open set $U$ where $f_u, f_v$ are continuous and $f_u$ is non-vanishing. -/
theorem hasDerivAt_sepCanonicalSu {f_u f_v : ℝ → ℝ} {U : Set ℝ} {u₀ u : ℝ}
    (hU : IsOpen U) (hsub : uIcc u₀ u ⊆ U)
    (hfu : ContinuousOn f_u U) (hfv : ContinuousOn f_v U) (hfu0 : ∀ x ∈ U, f_u x ≠ 0) :
    HasDerivAt (sepCanonicalSu f_u f_v u₀) (f_v u / f_u u) u := by
  have hfst : MapsTo Prod.fst (U ×ˢ (Set.univ : Set ℝ)) U := fun _ hp ↦ hp.1
  have hcont : ContinuousOn (fun p : ℝ × ℝ ↦ f_v p.1 / f_u p.1) (U ×ˢ (Set.univ : Set ℝ)) :=
    (hfv.comp continuous_fst.continuousOn hfst).div
      (hfu.comp continuous_fst.continuousOn hfst) (fun _ hp ↦ hfu0 _ hp.1)
  have hFD := hasFDerivAt_intervalIntegral_snd hU isOpen_univ hsub (Set.mem_univ (0 : ℝ)) hcont
    (hasDerivAt_const (0 : ℝ) (∫ z in u₀..u, f_v z / f_u z))
  have hd := (hasDerivAt_comp_firstIntegral_u (ω_u := fun _ _ ↦ 0) (ω_v := fun _ _ ↦ 0)
    (Φ := fun x _ ↦ ∫ z in u₀..x, f_v z / f_u z) (H := fun _ _ ↦ 0) (v := 0) hFD
    (hasDerivAt_const u 0) (hasDerivAt_const 0 0) (by simp)).1
  change HasDerivAt (fun x ↦ ∫ z in u₀..x, f_v z / f_u z) (f_v u / f_u u) u
  simpa using hd

/-- Fundamental-theorem-of-calculus derivative $s_v'(v) = g_u(v) / g_v(v)$ of `sepCanonicalSv`
on any open set $V$ where $g_u, g_v$ are continuous and $g_v$ is non-vanishing. -/
theorem hasDerivAt_sepCanonicalSv {g_u g_v : ℝ → ℝ} {V : Set ℝ} {v₀ v : ℝ}
    (hV : IsOpen V) (hsub : uIcc v₀ v ⊆ V)
    (hgu : ContinuousOn g_u V) (hgv : ContinuousOn g_v V) (hgv0 : ∀ y ∈ V, g_v y ≠ 0) :
    HasDerivAt (sepCanonicalSv g_u g_v v₀) (g_u v / g_v v) v :=
  hasDerivAt_sepCanonicalSu hV hsub hgv hgu hgv0

/-- Conservation of the definite-integral internal energy `sepIntegralEnergy` along any time-domain
solution trajectory when $f_u, f_v, g_u, g_v$ are continuous with $f_u \neq 0$ and $g_v \neq 0$. -/
theorem hasDerivAt_sepIntegralEnergy_autSol_eq_zero {f_u f_v g_u g_v : ℝ → ℝ}
    {h : ℝ → ℝ → ℝ} {u v : ℝ → ℝ} {U V : Set ℝ} {u₀ v₀ t : ℝ}
    (hsol : IsAutTwoStateSolAt (sepOmegaU f_u g_u h) (sepOmegaV f_v g_v h) u v t)
    (hU : IsOpen U) (hV : IsOpen V) (hsubU : uIcc u₀ (u t) ⊆ U) (hsubV : uIcc v₀ (v t) ⊆ V)
    (hfu : ContinuousOn f_u U) (hfv : ContinuousOn f_v U) (hfu0 : ∀ x ∈ U, f_u x ≠ 0)
    (hgu : ContinuousOn g_u V) (hgv : ContinuousOn g_v V) (hgv0 : ∀ y ∈ V, g_v y ≠ 0) :
    HasDerivAt (fun τ ↦ sepIntegralEnergy f_u f_v g_u g_v u₀ v₀ (u τ) (v τ)) 0 t :=
  hasDerivAt_sepInternalEnergy_autSol_eq_zero hsol
    (hfu0 (u t) (hsubU right_mem_uIcc)) (hgv0 (v t) (hsubV right_mem_uIcc))
    (hasDerivAt_sepCanonicalSu hU hsubU hfu hfv hfu0)
    (hasDerivAt_sepCanonicalSv hV hsubV hgu hgv hgv0)

/-- Conservation of the definite-integral internal energy `sepIntegralEnergy` along any phase-plane
solution curve when $f_u, f_v, g_u, g_v$ are continuous with $f_u \neq 0$ and $g_v \neq 0$. -/
theorem hasDerivAt_sepIntegralEnergy_phaseSol_eq_zero {f_u f_v g_u g_v : ℝ → ℝ}
    {h : ℝ → ℝ → ℝ} {W : ℝ → ℝ} {U V : Set ℝ} {u₀ v₀ u : ℝ}
    (hsol : IsPhasePlaneSolAt (sepOmegaU f_u g_u h) (sepOmegaV f_v g_v h) W u)
    (hU : IsOpen U) (hV : IsOpen V) (hsubU : uIcc u₀ u ⊆ U) (hsubV : uIcc v₀ (W u) ⊆ V)
    (hfu : ContinuousOn f_u U) (hfv : ContinuousOn f_v U) (hfu0 : ∀ x ∈ U, f_u x ≠ 0)
    (hgu : ContinuousOn g_u V) (hgv : ContinuousOn g_v V) (hgv0 : ∀ y ∈ V, g_v y ≠ 0) :
    HasDerivAt (fun x ↦ sepIntegralEnergy f_u f_v g_u g_v u₀ v₀ x (W x)) 0 u :=
  hasDerivAt_sepInternalEnergy_phaseSol_eq_zero hsol (hgv0 (W u) (hsubV right_mem_uIcc))
    (hasDerivAt_sepCanonicalSu hU hsubU hfu hfv hfu0)
    (hasDerivAt_sepCanonicalSv hV hsubV hgu hgv hgv0)

/-! ### 2. Orthogonal Phase-Plane Symmetries -/

/-- The $u$-component $\zeta_u(u) = f_u(u) / f_v(u)$ of the generator $Y_u$. -/
noncomputable def sepZetaU (f_u f_v : ℝ → ℝ) (u : ℝ) : ℝ :=
  f_u u / f_v u

theorem sepZetaU_def (f_u f_v : ℝ → ℝ) (u : ℝ) :
    sepZetaU f_u f_v u = f_u u / f_v u := by rfl

@[simp, grind =]
theorem sepZetaU_apply (f_u f_v : ℝ → ℝ) (u : ℝ) :
    sepZetaU f_u f_v u = f_u u / f_v u := by rfl

/-- The $v$-component $\zeta_v(v) = g_v(v) / g_u(v)$ of the generator $Y_v$. -/
noncomputable def sepZetaV (g_u g_v : ℝ → ℝ) (v : ℝ) : ℝ :=
  g_v v / g_u v

theorem sepZetaV_def (g_u g_v : ℝ → ℝ) (v : ℝ) :
    sepZetaV g_u g_v v = g_v v / g_u v := by rfl

@[simp, grind =]
theorem sepZetaV_apply (g_u g_v : ℝ → ℝ) (v : ℝ) :
    sepZetaV g_u g_v v = g_v v / g_u v := by rfl

/-- The $u$-directional phase-plane symmetry generator $Y_u = (f_u(u) / f_v(u), 0)$. -/
noncomputable def sepGeneratorU (f_u f_v : ℝ → ℝ) (u : ℝ) : ℝ × ℝ :=
  (sepZetaU f_u f_v u, 0)

theorem sepGeneratorU_def (f_u f_v : ℝ → ℝ) (u : ℝ) :
    sepGeneratorU f_u f_v u = (sepZetaU f_u f_v u, 0) := by rfl

@[simp, grind =]
theorem sepGeneratorU_apply (f_u f_v : ℝ → ℝ) (u : ℝ) :
    sepGeneratorU f_u f_v u = (sepZetaU f_u f_v u, 0) := by rfl

@[grind =]
theorem sepGeneratorU_fst (f_u f_v : ℝ → ℝ) (u : ℝ) :
    (sepGeneratorU f_u f_v u).1 = sepZetaU f_u f_v u := by rfl

@[grind =]
theorem sepGeneratorU_snd (f_u f_v : ℝ → ℝ) (u : ℝ) :
    (sepGeneratorU f_u f_v u).2 = 0 := by rfl

/-- The $v$-directional phase-plane symmetry generator $Y_v = (0, g_v(v) / g_u(v))$. -/
noncomputable def sepGeneratorV (g_u g_v : ℝ → ℝ) (v : ℝ) : ℝ × ℝ :=
  (0, sepZetaV g_u g_v v)

theorem sepGeneratorV_def (g_u g_v : ℝ → ℝ) (v : ℝ) :
    sepGeneratorV g_u g_v v = (0, sepZetaV g_u g_v v) := by rfl

@[simp, grind =]
theorem sepGeneratorV_apply (g_u g_v : ℝ → ℝ) (v : ℝ) :
    sepGeneratorV g_u g_v v = (0, sepZetaV g_u g_v v) := by rfl

@[grind =]
theorem sepGeneratorV_fst (g_u g_v : ℝ → ℝ) (v : ℝ) :
    (sepGeneratorV g_u g_v v).1 = 0 := by rfl

@[grind =]
theorem sepGeneratorV_snd (g_u g_v : ℝ → ℝ) (v : ℝ) :
    (sepGeneratorV g_u g_v v).2 = sepZetaV g_u g_v v := by rfl

/-- Quotient derivative of $\zeta_u(u) = f_u(u) / f_v(u)$ when $f_v(u) \neq 0$. -/
theorem hasDerivAt_sepZetaU {f_u f_v : ℝ → ℝ} {u f_u' f_v' : ℝ}
    (hfu : HasDerivAt f_u f_u' u) (hfv : HasDerivAt f_v f_v' u) (hfv0 : f_v u ≠ 0) :
    HasDerivAt (sepZetaU f_u f_v) ((f_u' * f_v u - f_u u * f_v') / (f_v u) ^ 2) u :=
  hfu.div hfv hfv0

/-- Quotient derivative of $\zeta_v(v) = g_v(v) / g_u(v)$ when $g_u(v) \neq 0$. -/
theorem hasDerivAt_sepZetaV {g_u g_v : ℝ → ℝ} {v g_u' g_v' : ℝ}
    (hgu : HasDerivAt g_u g_u' v) (hgv : HasDerivAt g_v g_v' v) (hgu0 : g_u v ≠ 0) :
    HasDerivAt (sepZetaV g_u g_v) ((g_v' * g_u v - g_v v * g_u') / (g_u v) ^ 2) v :=
  hgv.div hgu hgu0

/-- Partial derivative with respect to $u$ of $\omega_u(u, v) = f_u(u) g_u(v) h(u, v)$. -/
theorem hasDerivAt_sepOmegaU_u {f_u g_u : ℝ → ℝ} {h : ℝ → ℝ → ℝ} {u v f_u' du_h : ℝ}
    (hfu : HasDerivAt f_u f_u' u) (hdu_h : HasDerivAt (fun x ↦ h x v) du_h u) :
    HasDerivAt (fun x ↦ sepOmegaU f_u g_u h x v)
      (f_u' * g_u v * h u v + f_u u * g_u v * du_h) u := by
  simpa only [sepOmegaU_apply] using (hfu.mul_const (g_u v)).fun_mul hdu_h

/-- Partial derivative with respect to $v$ of $\omega_u(u, v) = f_u(u) g_u(v) h(u, v)$. -/
theorem hasDerivAt_sepOmegaU_v {f_u g_u : ℝ → ℝ} {h : ℝ → ℝ → ℝ} {u v g_u' dv_h : ℝ}
    (hgu : HasDerivAt g_u g_u' v) (hdv_h : HasDerivAt (fun y ↦ h u y) dv_h v) :
    HasDerivAt (fun y ↦ sepOmegaU f_u g_u h u y)
      (f_u u * g_u' * h u v + f_u u * g_u v * dv_h) v := by
  simpa only [sepOmegaU_apply] using (hgu.const_mul (f_u u)).fun_mul hdv_h

/-- Partial derivative with respect to $u$ of $\omega_v(u, v) = f_v(u) g_v(v) h(u, v)$. -/
theorem hasDerivAt_sepOmegaV_u {f_v g_v : ℝ → ℝ} {h : ℝ → ℝ → ℝ} {u v f_v' du_h : ℝ}
    (hfv : HasDerivAt f_v f_v' u) (hdu_h : HasDerivAt (fun x ↦ h x v) du_h u) :
    HasDerivAt (fun x ↦ sepOmegaV f_v g_v h x v)
      (f_v' * g_v v * h u v + f_v u * g_v v * du_h) u := by
  simpa only [sepOmegaV_apply] using (hfv.mul_const (g_v v)).fun_mul hdu_h

/-- Partial derivative with respect to $v$ of $\omega_v(u, v) = f_v(u) g_v(v) h(u, v)$. -/
theorem hasDerivAt_sepOmegaV_v {f_v g_v : ℝ → ℝ} {h : ℝ → ℝ → ℝ} {u v g_v' dv_h : ℝ}
    (hgv : HasDerivAt g_v g_v' v) (hdv_h : HasDerivAt (fun y ↦ h u y) dv_h v) :
    HasDerivAt (fun y ↦ sepOmegaV f_v g_v h u y)
      (f_v u * g_v' * h u v + f_v u * g_v v * dv_h) v := by
  simpa only [sepOmegaV_apply] using (hgv.const_mul (f_v u)).fun_mul hdv_h

/-- Jet-level phase-plane symmetry of $Y_u = (f_u(u)/f_v(u))\partial_u$ (`IsPhaseSymmetryJet`)
whenever $f_v(u) \neq 0$. -/
theorem isPhaseSymmetryJet_sepGeneratorU {f_u f_v g_u g_v : ℝ → ℝ} {h : ℝ → ℝ → ℝ}
    {u v f_u' f_v' du_h : ℝ} (dv_ωu dv_ωv : ℝ)
    (hfu : HasDerivAt f_u f_u' u) (hfv : HasDerivAt f_v f_v' u)
    (hdu_h : HasDerivAt (fun x ↦ h x v) du_h u) (hfv0 : f_v u ≠ 0) :
    IsPhaseSymmetryJet
      (sepOmegaU f_u g_u h u v) (sepOmegaV f_v g_v h u v)
      (sepZetaU f_u f_v u) 0
      (deriv (sepZetaU f_u f_v) u) 0
      0 0
      (deriv (fun x ↦ sepOmegaU f_u g_u h x v) u) dv_ωu
      (deriv (fun x ↦ sepOmegaV f_v g_v h x v) u) dv_ωv := by
  rw [(hasDerivAt_sepZetaU hfu hfv hfv0).deriv,
    (hasDerivAt_sepOmegaU_u hfu hdu_h).deriv,
    (hasDerivAt_sepOmegaV_u hfv hdu_h).deriv,
    isPhaseSymmetryJet_iff]
  simp only [sepOmegaU_apply, sepOmegaV_apply, sepZetaU_apply]
  field_simp [hfv0]
  ring

/-- The $u$-directional generator $Y_u = (f_u(u)/f_v(u))\partial_u$ is a phase-plane Lie symmetry
(`IsPhasePlaneSymmetryAt`) whenever $f_u, f_v, g_u, g_v, h$ have partial derivatives at $(u, v)$
and $f_v(u) \neq 0$. -/
theorem isPhasePlaneSymmetryAt_sepGeneratorU {f_u f_v g_u g_v : ℝ → ℝ} {h : ℝ → ℝ → ℝ}
    {u v f_u' f_v' g_u' g_v' du_h dv_h : ℝ}
    (hfu : HasDerivAt f_u f_u' u) (hfv : HasDerivAt f_v f_v' u)
    (hgu : HasDerivAt g_u g_u' v) (hgv : HasDerivAt g_v g_v' v)
    (hdu_h : HasDerivAt (fun x ↦ h x v) du_h u)
    (hdv_h : HasDerivAt (fun y ↦ h u y) dv_h v) (hfv0 : f_v u ≠ 0) :
    IsPhasePlaneSymmetryAt (sepOmegaU f_u g_u h) (sepOmegaV f_v g_v h)
      (fun x _ ↦ sepZetaU f_u f_v x) (fun _ _ ↦ 0) u v := by
  rw [isPhasePlaneSymmetryAt_iff]
  refine ⟨deriv (sepZetaU f_u f_v) u, 0, 0, 0,
    deriv (fun x ↦ sepOmegaU f_u g_u h x v) u,
    deriv (fun y ↦ sepOmegaU f_u g_u h u y) v,
    deriv (fun x ↦ sepOmegaV f_v g_v h x v) u,
    deriv (fun y ↦ sepOmegaV f_v g_v h u y) v,
    (hasDerivAt_sepZetaU hfu hfv hfv0).deriv ▸ hasDerivAt_sepZetaU hfu hfv hfv0,
    hasDerivAt_const v (sepZetaU f_u f_v u),
    hasDerivAt_const u (0 : ℝ), hasDerivAt_const v (0 : ℝ),
    (hasDerivAt_sepOmegaU_u hfu hdu_h).deriv ▸ hasDerivAt_sepOmegaU_u hfu hdu_h,
    (hasDerivAt_sepOmegaU_v hgu hdv_h).deriv ▸ hasDerivAt_sepOmegaU_v hgu hdv_h,
    (hasDerivAt_sepOmegaV_u hfv hdu_h).deriv ▸ hasDerivAt_sepOmegaV_u hfv hdu_h,
    (hasDerivAt_sepOmegaV_v hgv hdv_h).deriv ▸ hasDerivAt_sepOmegaV_v hgv hdv_h, ?_⟩
  exact isPhaseSymmetryJet_sepGeneratorU _ _ hfu hfv hdu_h hfv0

/-- Vanishing of the linearised phase-plane symmetry residual for $Y_u$ whenever
$\omega_u(u, v) \neq 0$ and $f_v(u) \neq 0$. -/
theorem phaseSymmetryResidual_sepGeneratorU_eq_zero {f_u f_v g_u g_v : ℝ → ℝ} {h : ℝ → ℝ → ℝ}
    {u v f_u' f_v' du_h : ℝ} (dv_Ω : ℝ)
    (hfu : HasDerivAt f_u f_u' u) (hfv : HasDerivAt f_v f_v' u)
    (hdu_h : HasDerivAt (fun x ↦ h x v) du_h u)
    (hfv0 : f_v u ≠ 0) (hωu : sepOmegaU f_u g_u h u v ≠ 0) :
    phaseSymmetryResidual
      (phasePlaneSlope (sepOmegaU f_u g_u h) (sepOmegaV f_v g_v h) u v)
      0 0 (deriv (sepZetaU f_u f_v) u) 0
      (sepZetaU f_u f_v u) 0
      (deriv (fun x ↦ phasePlaneSlope (sepOmegaU f_u g_u h) (sepOmegaV f_v g_v h) x v) u)
      dv_Ω = 0 := by
  have hdu_ωu := hasDerivAt_sepOmegaU_u (g_u := g_u) hfu hdu_h
  have hdu_ωv := hasDerivAt_sepOmegaV_u (g_v := g_v) hfv hdu_h
  have hdu_Ω :
      HasDerivAt (fun x ↦ phasePlaneSlope (sepOmegaU f_u g_u h) (sepOmegaV f_v g_v h) x v)
        ((deriv (fun x ↦ sepOmegaV f_v g_v h x v) u * sepOmegaU f_u g_u h u v -
          sepOmegaV f_v g_v h u v * deriv (fun x ↦ sepOmegaU f_u g_u h x v) u) /
          (sepOmegaU f_u g_u h u v) ^ 2) u := by
    rw [hdu_ωu.deriv, hdu_ωv.deriv]
    simpa only [phasePlaneSlope_apply] using hdu_ωv.fun_div hdu_ωu hωu
  have hdv_eq :
      dv_Ω =
        ((dv_Ω * sepOmegaU f_u g_u h u v) * sepOmegaU f_u g_u h u v -
          sepOmegaV f_v g_v h u v * 0) /
          (sepOmegaU f_u g_u h u v) ^ 2 := by
    field_simp [hωu]
    ring
  apply (phaseSymmetryResidual_eq_zero_iff_isPhaseSymmetryJet
    hωu (phasePlaneSlope_apply _ _ u v) hdu_Ω.deriv hdv_eq).mpr
  exact isPhaseSymmetryJet_sepGeneratorU 0 (dv_Ω * sepOmegaU f_u g_u h u v)
    hfu hfv hdu_h hfv0

/-- Jet-level phase-plane symmetry of $Y_v = (g_v(v)/g_u(v))\partial_v$ (`IsPhaseSymmetryJet`)
whenever $g_u(v) \neq 0$. -/
theorem isPhaseSymmetryJet_sepGeneratorV {f_u f_v g_u g_v : ℝ → ℝ} {h : ℝ → ℝ → ℝ}
    {u v g_u' g_v' dv_h : ℝ} (du_ωu du_ωv : ℝ)
    (hgu : HasDerivAt g_u g_u' v) (hgv : HasDerivAt g_v g_v' v)
    (hdv_h : HasDerivAt (fun y ↦ h u y) dv_h v) (hgu0 : g_u v ≠ 0) :
    IsPhaseSymmetryJet
      (sepOmegaU f_u g_u h u v) (sepOmegaV f_v g_v h u v)
      0 (sepZetaV g_u g_v v)
      0 0
      0 (deriv (sepZetaV g_u g_v) v)
      du_ωu (deriv (fun y ↦ sepOmegaU f_u g_u h u y) v)
      du_ωv (deriv (fun y ↦ sepOmegaV f_v g_v h u y) v) := by
  rw [(hasDerivAt_sepZetaV hgu hgv hgu0).deriv,
    (hasDerivAt_sepOmegaU_v hgu hdv_h).deriv,
    (hasDerivAt_sepOmegaV_v hgv hdv_h).deriv,
    isPhaseSymmetryJet_iff]
  simp only [sepOmegaU_apply, sepOmegaV_apply, sepZetaV_apply]
  field_simp [hgu0]
  ring

/-- The $v$-directional generator $Y_v = (g_v(v)/g_u(v))\partial_v$ is a phase-plane Lie symmetry
(`IsPhasePlaneSymmetryAt`) whenever $f_u, f_v, g_u, g_v, h$ have partial derivatives at $(u, v)$
and $g_u(v) \neq 0$. -/
theorem isPhasePlaneSymmetryAt_sepGeneratorV {f_u f_v g_u g_v : ℝ → ℝ} {h : ℝ → ℝ → ℝ}
    {u v f_u' f_v' g_u' g_v' du_h dv_h : ℝ}
    (hfu : HasDerivAt f_u f_u' u) (hfv : HasDerivAt f_v f_v' u)
    (hgu : HasDerivAt g_u g_u' v) (hgv : HasDerivAt g_v g_v' v)
    (hdu_h : HasDerivAt (fun x ↦ h x v) du_h u)
    (hdv_h : HasDerivAt (fun y ↦ h u y) dv_h v) (hgu0 : g_u v ≠ 0) :
    IsPhasePlaneSymmetryAt (sepOmegaU f_u g_u h) (sepOmegaV f_v g_v h)
      (fun _ _ ↦ 0) (fun _ y ↦ sepZetaV g_u g_v y) u v := by
  rw [isPhasePlaneSymmetryAt_iff]
  refine ⟨0, 0, 0, deriv (sepZetaV g_u g_v) v,
    deriv (fun x ↦ sepOmegaU f_u g_u h x v) u,
    deriv (fun y ↦ sepOmegaU f_u g_u h u y) v,
    deriv (fun x ↦ sepOmegaV f_v g_v h x v) u,
    deriv (fun y ↦ sepOmegaV f_v g_v h u y) v,
    hasDerivAt_const u (0 : ℝ), hasDerivAt_const v (0 : ℝ),
    hasDerivAt_const u (sepZetaV g_u g_v v),
    (hasDerivAt_sepZetaV hgu hgv hgu0).deriv ▸ hasDerivAt_sepZetaV hgu hgv hgu0,
    (hasDerivAt_sepOmegaU_u hfu hdu_h).deriv ▸ hasDerivAt_sepOmegaU_u hfu hdu_h,
    (hasDerivAt_sepOmegaU_v hgu hdv_h).deriv ▸ hasDerivAt_sepOmegaU_v hgu hdv_h,
    (hasDerivAt_sepOmegaV_u hfv hdu_h).deriv ▸ hasDerivAt_sepOmegaV_u hfv hdu_h,
    (hasDerivAt_sepOmegaV_v hgv hdv_h).deriv ▸ hasDerivAt_sepOmegaV_v hgv hdv_h, ?_⟩
  exact isPhaseSymmetryJet_sepGeneratorV _ _ hgu hgv hdv_h hgu0

/-- Vanishing of the linearised phase-plane symmetry residual for $Y_v$ whenever
$\omega_u(u, v) \neq 0$ and $g_u(v) \neq 0$. -/
theorem phaseSymmetryResidual_sepGeneratorV_eq_zero {f_u f_v g_u g_v : ℝ → ℝ} {h : ℝ → ℝ → ℝ}
    {u v g_u' g_v' dv_h : ℝ} (du_Ω : ℝ)
    (hgu : HasDerivAt g_u g_u' v) (hgv : HasDerivAt g_v g_v' v)
    (hdv_h : HasDerivAt (fun y ↦ h u y) dv_h v)
    (hgu0 : g_u v ≠ 0) (hωu : sepOmegaU f_u g_u h u v ≠ 0) :
    phaseSymmetryResidual
      (phasePlaneSlope (sepOmegaU f_u g_u h) (sepOmegaV f_v g_v h) u v)
      0 (deriv (sepZetaV g_u g_v) v) 0 0
      0 (sepZetaV g_u g_v v)
      du_Ω
      (deriv (fun y ↦ phasePlaneSlope (sepOmegaU f_u g_u h) (sepOmegaV f_v g_v h) u y) v) = 0 := by
  have hdv_ωu := hasDerivAt_sepOmegaU_v (f_u := f_u) hgu hdv_h
  have hdv_ωv := hasDerivAt_sepOmegaV_v (f_v := f_v) hgv hdv_h
  have hdv_Ω :
      HasDerivAt (fun y ↦ phasePlaneSlope (sepOmegaU f_u g_u h) (sepOmegaV f_v g_v h) u y)
        ((deriv (fun y ↦ sepOmegaV f_v g_v h u y) v * sepOmegaU f_u g_u h u v -
          sepOmegaV f_v g_v h u v * deriv (fun y ↦ sepOmegaU f_u g_u h u y) v) /
          (sepOmegaU f_u g_u h u v) ^ 2) v := by
    rw [hdv_ωu.deriv, hdv_ωv.deriv]
    simpa only [phasePlaneSlope_apply] using hdv_ωv.fun_div hdv_ωu hωu
  have hdu_eq :
      du_Ω =
        ((du_Ω * sepOmegaU f_u g_u h u v) * sepOmegaU f_u g_u h u v -
          sepOmegaV f_v g_v h u v * 0) /
          (sepOmegaU f_u g_u h u v) ^ 2 := by
    field_simp [hωu]
    ring
  apply (phaseSymmetryResidual_eq_zero_iff_isPhaseSymmetryJet
    hωu (phasePlaneSlope_apply _ _ u v) hdu_eq hdv_Ω.deriv).mpr
  exact isPhaseSymmetryJet_sepGeneratorV 0 (du_Ω * sepOmegaU f_u g_u h u v)
    hgu hgv hdv_h hgu0

/-- Any constant-coefficient linear combination $c_u Y_u + c_v Y_v$ of the orthogonal separable
phase-plane generators satisfies `IsPhaseSymmetryJet`. -/
theorem isPhaseSymmetryJet_linearComb_sepGenerator {f_u f_v g_u g_v : ℝ → ℝ}
    {h : ℝ → ℝ → ℝ} {u v f_u' f_v' g_u' g_v' du_h dv_h : ℝ} (c_u c_v : ℝ)
    (hfu : HasDerivAt f_u f_u' u) (hfv : HasDerivAt f_v f_v' u)
    (hgu : HasDerivAt g_u g_u' v) (hgv : HasDerivAt g_v g_v' v)
    (hdu_h : HasDerivAt (fun x ↦ h x v) du_h u)
    (hdv_h : HasDerivAt (fun y ↦ h u y) dv_h v)
    (hfv0 : f_v u ≠ 0) (hgu0 : g_u v ≠ 0) :
    IsPhaseSymmetryJet
      (sepOmegaU f_u g_u h u v) (sepOmegaV f_v g_v h u v)
      (c_u * sepZetaU f_u f_v u) (c_v * sepZetaV g_u g_v v)
      (c_u * deriv (sepZetaU f_u f_v) u) 0
      0 (c_v * deriv (sepZetaV g_u g_v) v)
      (deriv (fun x ↦ sepOmegaU f_u g_u h x v) u)
      (deriv (fun y ↦ sepOmegaU f_u g_u h u y) v)
      (deriv (fun x ↦ sepOmegaV f_v g_v h x v) u)
      (deriv (fun y ↦ sepOmegaV f_v g_v h u y) v) := by
  rw [(hasDerivAt_sepZetaU hfu hfv hfv0).deriv,
    (hasDerivAt_sepZetaV hgu hgv hgu0).deriv,
    (hasDerivAt_sepOmegaU_u hfu hdu_h).deriv,
    (hasDerivAt_sepOmegaU_v hgu hdv_h).deriv,
    (hasDerivAt_sepOmegaV_u hfv hdu_h).deriv,
    (hasDerivAt_sepOmegaV_v hgv hdv_h).deriv,
    isPhaseSymmetryJet_iff]
  simp only [sepOmegaU_apply, sepOmegaV_apply, sepZetaU_apply, sepZetaV_apply]
  field_simp [hfv0, hgu0]
  ring

/-- Function-level linear combination theorem: $c_u Y_u + c_v Y_v$ satisfies
`IsPhasePlaneSymmetryAt`. -/
theorem isPhasePlaneSymmetryAt_linearComb_sepGenerator {f_u f_v g_u g_v : ℝ → ℝ}
    {h : ℝ → ℝ → ℝ} {u v f_u' f_v' g_u' g_v' du_h dv_h : ℝ} (c_u c_v : ℝ)
    (hfu : HasDerivAt f_u f_u' u) (hfv : HasDerivAt f_v f_v' u)
    (hgu : HasDerivAt g_u g_u' v) (hgv : HasDerivAt g_v g_v' v)
    (hdu_h : HasDerivAt (fun x ↦ h x v) du_h u)
    (hdv_h : HasDerivAt (fun y ↦ h u y) dv_h v)
    (hfv0 : f_v u ≠ 0) (hgu0 : g_u v ≠ 0) :
    IsPhasePlaneSymmetryAt (sepOmegaU f_u g_u h) (sepOmegaV f_v g_v h)
      (fun x _ ↦ c_u * sepZetaU f_u f_v x) (fun _ y ↦ c_v * sepZetaV g_u g_v y) u v := by
  rw [isPhasePlaneSymmetryAt_iff]
  have hdz_u := (hasDerivAt_sepZetaU hfu hfv hfv0).const_mul c_u
  have hdz_v := (hasDerivAt_sepZetaV hgu hgv hgu0).const_mul c_v
  rw [← (hasDerivAt_sepZetaU hfu hfv hfv0).deriv] at hdz_u
  rw [← (hasDerivAt_sepZetaV hgu hgv hgu0).deriv] at hdz_v
  refine ⟨c_u * deriv (sepZetaU f_u f_v) u, 0, 0, c_v * deriv (sepZetaV g_u g_v) v,
    deriv (fun x ↦ sepOmegaU f_u g_u h x v) u,
    deriv (fun y ↦ sepOmegaU f_u g_u h u y) v,
    deriv (fun x ↦ sepOmegaV f_v g_v h x v) u,
    deriv (fun y ↦ sepOmegaV f_v g_v h u y) v,
    hdz_u, hasDerivAt_const v _, hasDerivAt_const u _, hdz_v,
    (hasDerivAt_sepOmegaU_u hfu hdu_h).deriv ▸ hasDerivAt_sepOmegaU_u hfu hdu_h,
    (hasDerivAt_sepOmegaU_v hgu hdv_h).deriv ▸ hasDerivAt_sepOmegaU_v hgu hdv_h,
    (hasDerivAt_sepOmegaV_u hfv hdu_h).deriv ▸ hasDerivAt_sepOmegaV_u hfv hdu_h,
    (hasDerivAt_sepOmegaV_v hgv hdv_h).deriv ▸ hasDerivAt_sepOmegaV_v hgv hdv_h, ?_⟩
  exact isPhaseSymmetryJet_linearComb_sepGenerator c_u c_v
    hfu hfv hgu hgv hdu_h hdv_h hfv0 hgu0

/-- Euclidean orthogonality $Y_u \cdot Y_v = 0$ of the separable phase-plane symmetry generators
$Y_u = (f_u(u)/f_v(u), 0)$ and $Y_v = (0, g_v(v)/g_u(v))$. -/
theorem sepGeneratorU_inner_sepGeneratorV_eq_zero (f_u f_v g_u g_v : ℝ → ℝ) (u v : ℝ) :
    (sepGeneratorU f_u f_v u).1 * (sepGeneratorV g_u g_v v).1 +
      (sepGeneratorU f_u f_v u).2 * (sepGeneratorV g_u g_v v).2 = 0 := by
  simp

/-! ### 3. Canonical Coordinates, Energy Translation, and Trajectory Invariance -/

/-- Canonical coordinate pair $(s_u(u), v)$ for $Y_u = (f_u(u)/f_v(u))\partial_u$. -/
theorem isCanonicalCoordPair_sepGeneratorU {f_u f_v s_u : ℝ → ℝ} {u : ℝ}
    (hfu : f_u u ≠ 0) (hfv : f_v u ≠ 0) (hsu : HasDerivAt s_u (f_v u / f_u u) u) :
    IsCanonicalCoordPair (sepZetaU f_u f_v u) 0 (deriv s_u u) 0 0 1 := by
  rw [hsu.deriv, isCanonicalCoordPair_iff]
  simp only [planarDirDeriv_apply, sepZetaU_apply]
  constructor
  · field_simp [hfu, hfv]; ring
  · ring

/-- Function-level canonical coordinates $(s_u(u), v)$ for $Y_u$. -/
theorem isCanonicalCoordAt_sepGeneratorU {f_u f_v s_u : ℝ → ℝ} {u v : ℝ}
    (hfu : f_u u ≠ 0) (hfv : f_v u ≠ 0) (hsu : HasDerivAt s_u (f_v u / f_u u) u) :
    IsCanonicalCoordAt (fun x _ ↦ sepZetaU f_u f_v x) (fun _ _ ↦ 0)
      (fun x _ ↦ s_u x) (fun _ y ↦ y) u v := by
  rw [isCanonicalCoordAt_iff]
  exact ⟨deriv s_u u, 0, 0, 1,
    hsu.deriv ▸ hsu, hasDerivAt_const v (s_u u),
    hasDerivAt_const u v, hasDerivAt_id v,
    isCanonicalCoordPair_sepGeneratorU hfu hfv hsu⟩

/-- Canonical coordinate pair $(s_v(v), u)$ for $Y_v = (g_v(v)/g_u(v))\partial_v$. -/
theorem isCanonicalCoordPair_sepGeneratorV {g_u g_v s_v : ℝ → ℝ} {v : ℝ}
    (hgu : g_u v ≠ 0) (hgv : g_v v ≠ 0) (hsv : HasDerivAt s_v (g_u v / g_v v) v) :
    IsCanonicalCoordPair 0 (sepZetaV g_u g_v v) 0 (deriv s_v v) 1 0 := by
  rw [hsv.deriv, isCanonicalCoordPair_iff]
  simp only [planarDirDeriv_apply, sepZetaV_apply]
  constructor
  · field_simp [hgu, hgv]; ring
  · ring

/-- Function-level canonical coordinates $(s_v(v), u)$ for $Y_v$. -/
theorem isCanonicalCoordAt_sepGeneratorV {g_u g_v s_v : ℝ → ℝ} {u v : ℝ}
    (hgu : g_u v ≠ 0) (hgv : g_v v ≠ 0) (hsv : HasDerivAt s_v (g_u v / g_v v) v) :
    IsCanonicalCoordAt (fun _ _ ↦ 0) (fun _ y ↦ sepZetaV g_u g_v y)
      (fun _ y ↦ s_v y) (fun x _ ↦ x) u v := by
  rw [isCanonicalCoordAt_iff]
  exact ⟨0, deriv s_v v, 1, 0,
    hasDerivAt_const u (s_v v), hsv.deriv ▸ hsv,
    hasDerivAt_id u, hasDerivAt_const v u,
    isCanonicalCoordPair_sepGeneratorV hgu hgv hsv⟩

/-- Infinitesimal energy-lowering action $Y_u(H) = -1$ on $H(u, v) = s_v(v) - s_u(u)$. -/
theorem planarDirDeriv_sepGeneratorU_sepInternalEnergy {f_u f_v s_u s_v : ℝ → ℝ} {u v : ℝ}
    (dv_H : ℝ) (hfu : f_u u ≠ 0) (hfv : f_v u ≠ 0)
    (hsu : HasDerivAt s_u (f_v u / f_u u) u) :
    planarDirDeriv (sepZetaU f_u f_v u) 0
      (deriv (fun x ↦ sepInternalEnergy s_u s_v x v) u) dv_H = -1 := by
  have hH_u : HasDerivAt (fun x ↦ sepInternalEnergy s_u s_v x v) (-(f_v u / f_u u)) u :=
    hasDerivAt_sepInternalEnergy_u hsu
  rw [hH_u.deriv, planarDirDeriv_apply, sepZetaU_apply]
  field_simp [hfu, hfv]
  ring

/-- Infinitesimal energy-raising action $Y_v(H) = 1$ on $H(u, v) = s_v(v) - s_u(u)$. -/
theorem planarDirDeriv_sepGeneratorV_sepInternalEnergy {g_u g_v s_u s_v : ℝ → ℝ} {u v : ℝ}
    (du_H : ℝ) (hgu : g_u v ≠ 0) (hgv : g_v v ≠ 0)
    (hsv : HasDerivAt s_v (g_u v / g_v v) v) :
    planarDirDeriv 0 (sepZetaV g_u g_v v) du_H
      (deriv (fun y ↦ sepInternalEnergy s_u s_v u y) v) = 1 := by
  have hH_v : HasDerivAt (fun y ↦ sepInternalEnergy s_u s_v u y) (g_u v / g_v v) v :=
    hasDerivAt_sepInternalEnergy_v hsv
  rw [hH_v.deriv, planarDirDeriv_apply, sepZetaV_apply]
  field_simp [hgu, hgv]
  ring

/-- Integral-curve energy derivative for $Y_u$: if $\varepsilon \mapsto U(\varepsilon)$ solves the
generator ODE $U'(\varepsilon) = f_u(U(\varepsilon)) / f_v(U(\varepsilon))$, then
$\frac{\mathrm{d}}{\mathrm{d}\varepsilon} s_u(U(\varepsilon)) = 1$ and
$\frac{\mathrm{d}}{\mathrm{d}\varepsilon} H(U(\varepsilon), v) = -1$. -/
theorem hasDerivAt_sepInternalEnergy_flow_u {f_u f_v s_u s_v U : ℝ → ℝ} {v ε : ℝ}
    (hU : HasDerivAt U (sepZetaU f_u f_v (U ε)) ε)
    (hfu : f_u (U ε) ≠ 0) (hfv : f_v (U ε) ≠ 0)
    (hsu : HasDerivAt s_u (f_v (U ε) / f_u (U ε)) (U ε)) :
    HasDerivAt (fun e ↦ s_u (U e)) 1 ε ∧
      HasDerivAt (fun e ↦ sepInternalEnergy s_u s_v (U e) v) (-1) ε := by
  have hs : HasDerivAt (fun e ↦ s_u (U e))
      ((f_v (U ε) / f_u (U ε)) * sepZetaU f_u f_v (U ε)) ε := hsu.comp ε hU
  have h1 : (f_v (U ε) / f_u (U ε)) * sepZetaU f_u f_v (U ε) = 1 := by
    rw [sepZetaU_apply]
    field_simp [hfu, hfv]
  rw [h1] at hs
  refine ⟨hs, ?_⟩
  simpa only [sepInternalEnergy_apply, zero_sub] using (hasDerivAt_const ε (s_v v)).fun_sub hs

/-- Integral-curve energy derivative for $Y_v$: if $\varepsilon \mapsto V(\varepsilon)$ solves the
generator ODE $V'(\varepsilon) = g_v(V(\varepsilon)) / g_u(V(\varepsilon))$, then
$\frac{\mathrm{d}}{\mathrm{d}\varepsilon} s_v(V(\varepsilon)) = 1$ and
$\frac{\mathrm{d}}{\mathrm{d}\varepsilon} H(u, V(\varepsilon)) = 1$. -/
theorem hasDerivAt_sepInternalEnergy_flow_v {g_u g_v s_u s_v V : ℝ → ℝ} {u ε : ℝ}
    (hV : HasDerivAt V (sepZetaV g_u g_v (V ε)) ε)
    (hgu : g_u (V ε) ≠ 0) (hgv : g_v (V ε) ≠ 0)
    (hsv : HasDerivAt s_v (g_u (V ε) / g_v (V ε)) (V ε)) :
    HasDerivAt (fun e ↦ s_v (V e)) 1 ε ∧
      HasDerivAt (fun e ↦ sepInternalEnergy s_u s_v u (V e)) 1 ε := by
  have hs : HasDerivAt (fun e ↦ s_v (V e))
      ((g_u (V ε) / g_v (V ε)) * sepZetaV g_u g_v (V ε)) ε := hsv.comp ε hV
  have h1 : (g_u (V ε) / g_v (V ε)) * sepZetaV g_u g_v (V ε) = 1 := by
    rw [sepZetaV_apply]
    field_simp [hgu, hgv]
  rw [h1] at hs
  refine ⟨hs, ?_⟩
  simpa only [sepInternalEnergy_apply, sub_zero] using hs.fun_sub (hasDerivAt_const ε (s_u u))

/-- Finite integral-curve energy-lowering translation for $Y_u$: if $U$ solves the generator ODE
$U'(e) = f_u(U(e)) / f_v(U(e))$ on `uIcc 0 ε` with $U(0) = u$, then $s_u(U(\varepsilon)) =
s_u(u) + \varepsilon$ and $H(U(\varepsilon), v) = H(u, v) - \varepsilon$. -/
theorem sepInternalEnergy_flow_u {f_u f_v s_u s_v U : ℝ → ℝ} {u v ε : ℝ}
    (hU0 : U 0 = u)
    (hU : ∀ e ∈ uIcc 0 ε, HasDerivAt U (sepZetaU f_u f_v (U e)) e)
    (hfu : ∀ e ∈ uIcc 0 ε, f_u (U e) ≠ 0) (hfv : ∀ e ∈ uIcc 0 ε, f_v (U e) ≠ 0)
    (hsu : ∀ e ∈ uIcc 0 ε, HasDerivAt s_u (f_v (U e) / f_u (U e)) (U e)) :
    s_u (U ε) = s_u u + ε ∧
      sepInternalEnergy s_u s_v (U ε) v = sepInternalEnergy s_u s_v u v - ε := by
  have hder : ∀ e ∈ uIcc 0 ε, HasDerivAt (fun τ ↦ s_u (U τ) - τ) 0 e := fun e he ↦ by
    have hs := (hasDerivAt_sepInternalEnergy_flow_u (s_v := s_v) (v := v)
      (hU e he) (hfu e he) (hfv e he) (hsu e he)).1
    simpa only [sub_self] using hs.fun_sub (hasDerivAt_id' e)
  have hconst : s_u (U ε) - ε = s_u (U 0) - 0 := by
    rcases le_total 0 ε with hle | hle
    · rw [uIcc_of_le hle] at hder
      exact constant_of_has_deriv_right_zero
        (fun e he ↦ (hder e he).continuousAt.continuousWithinAt)
        (fun e he ↦ (hder e (Ico_subset_Icc_self he)).hasDerivWithinAt)
        ε ⟨hle, le_rfl⟩
    · rw [uIcc_of_ge hle] at hder
      exact (constant_of_has_deriv_right_zero
        (fun e he ↦ (hder e he).continuousAt.continuousWithinAt)
        (fun e he ↦ (hder e (Ico_subset_Icc_self he)).hasDerivWithinAt)
        0 ⟨hle, le_rfl⟩).symm
  have hshift : s_u (U ε) = s_u u + ε := by rw [hU0, sub_zero] at hconst; linarith
  exact ⟨hshift, by simp only [sepInternalEnergy_apply, hshift]; ring⟩

/-- Finite integral-curve energy-raising translation for $Y_v$: if $V$ solves the generator ODE
$V'(e) = g_v(V(e)) / g_u(V(e))$ on `uIcc 0 ε` with $V(0) = v$, then $s_v(V(\varepsilon)) =
s_v(v) + \varepsilon$ and $H(u, V(\varepsilon)) = H(u, v) + \varepsilon$. -/
theorem sepInternalEnergy_flow_v {g_u g_v s_u s_v V : ℝ → ℝ} {u v ε : ℝ}
    (hV0 : V 0 = v)
    (hV : ∀ e ∈ uIcc 0 ε, HasDerivAt V (sepZetaV g_u g_v (V e)) e)
    (hgu : ∀ e ∈ uIcc 0 ε, g_u (V e) ≠ 0) (hgv : ∀ e ∈ uIcc 0 ε, g_v (V e) ≠ 0)
    (hsv : ∀ e ∈ uIcc 0 ε, HasDerivAt s_v (g_u (V e) / g_v (V e)) (V e)) :
    s_v (V ε) = s_v v + ε ∧
      sepInternalEnergy s_u s_v u (V ε) = sepInternalEnergy s_u s_v u v + ε := by
  have hder : ∀ e ∈ uIcc 0 ε, HasDerivAt (fun τ ↦ s_v (V τ) - τ) 0 e := fun e he ↦ by
    have hs := (hasDerivAt_sepInternalEnergy_flow_v (s_u := s_u) (u := u)
      (hV e he) (hgu e he) (hgv e he) (hsv e he)).1
    simpa only [sub_self] using hs.fun_sub (hasDerivAt_id' e)
  have hconst : s_v (V ε) - ε = s_v (V 0) - 0 := by
    rcases le_total 0 ε with hle | hle
    · rw [uIcc_of_le hle] at hder
      exact constant_of_has_deriv_right_zero
        (fun e he ↦ (hder e he).continuousAt.continuousWithinAt)
        (fun e he ↦ (hder e (Ico_subset_Icc_self he)).hasDerivWithinAt)
        ε ⟨hle, le_rfl⟩
    · rw [uIcc_of_ge hle] at hder
      exact (constant_of_has_deriv_right_zero
        (fun e he ↦ (hder e he).continuousAt.continuousWithinAt)
        (fun e he ↦ (hder e (Ico_subset_Icc_self he)).hasDerivWithinAt)
        0 ⟨hle, le_rfl⟩).symm
  have hshift : s_v (V ε) = s_v v + ε := by rw [hV0, sub_zero] at hconst; linarith
  exact ⟨hshift, by simp only [sepInternalEnergy_apply, hshift]; ring⟩

/-- Finite energy-lowering translation $\Gamma_{2, \varepsilon}^u : H \mapsto H - \varepsilon$. -/
theorem sepInternalEnergy_of_canonicalShift_u {s_u s_v : ℝ → ℝ} {u v u' v' ε : ℝ}
    (hsu : s_u u' = s_u u + ε) (hv : v' = v) :
    sepInternalEnergy s_u s_v u' v' = sepInternalEnergy s_u s_v u v - ε := by
  simp only [sepInternalEnergy_apply, hsu, hv]
  ring

/-- Finite energy-raising translation $\Gamma_{2, \varepsilon}^v : H \mapsto H + \varepsilon$. -/
theorem sepInternalEnergy_of_canonicalShift_v {s_u s_v : ℝ → ℝ} {u v u' v' ε : ℝ}
    (hu : u' = u) (hsv : s_v v' = s_v v + ε) :
    sepInternalEnergy s_u s_v u' v' = sepInternalEnergy s_u s_v u v + ε := by
  simp only [sepInternalEnergy_apply, hu, hsv]
  ring

/-- Non-triviality of $\Gamma_{2, \varepsilon}^u$ on energy level sets when $\varepsilon \neq 0$. -/
theorem sepInternalEnergy_ne_of_canonicalShift_u {s_u s_v : ℝ → ℝ} {u v u' v' ε : ℝ}
    (hsu : s_u u' = s_u u + ε) (hv : v' = v) (hε : ε ≠ 0) :
    sepInternalEnergy s_u s_v u' v' ≠ sepInternalEnergy s_u s_v u v := by
  rw [sepInternalEnergy_of_canonicalShift_u hsu hv, ne_eq, sub_eq_self]
  exact hε

/-- Non-triviality of $\Gamma_{2, \varepsilon}^v$ on energy level sets when $\varepsilon \neq 0$. -/
theorem sepInternalEnergy_ne_of_canonicalShift_v {s_u s_v : ℝ → ℝ} {u v u' v' ε : ℝ}
    (hu : u' = u) (hsv : s_v v' = s_v v + ε) (hε : ε ≠ 0) :
    sepInternalEnergy s_u s_v u' v' ≠ sepInternalEnergy s_u s_v u v := by
  rw [sepInternalEnergy_of_canonicalShift_v hu hsv, ne_eq, add_eq_left]
  exact hε

/-- The constant-energy level set $\{(u, v) \in \mathbb{R}^2 \mid H(u, v) = H_0\}$. -/
def energyLevelSet (s_u s_v : ℝ → ℝ) (H₀ : ℝ) : Set (ℝ × ℝ) :=
  {p | sepInternalEnergy s_u s_v p.1 p.2 = H₀}

theorem energyLevelSet_def (s_u s_v : ℝ → ℝ) (H₀ : ℝ) :
    energyLevelSet s_u s_v H₀ = {p | sepInternalEnergy s_u s_v p.1 p.2 = H₀} := by rfl

@[simp, grind =]
theorem mem_energyLevelSet_iff (s_u s_v : ℝ → ℝ) (H₀ : ℝ) (p : ℝ × ℝ) :
    p ∈ energyLevelSet s_u s_v H₀ ↔ sepInternalEnergy s_u s_v p.1 p.2 = H₀ := Iff.rfl

/-- For $\varepsilon \neq 0$, `energyLevelSet s_u s_v (H₀ - ε)` is disjoint from
`energyLevelSet s_u s_v H₀`. -/
theorem disjoint_energyLevelSet_sub {s_u s_v : ℝ → ℝ} {H₀ ε : ℝ} (hε : ε ≠ 0) :
    Disjoint (energyLevelSet s_u s_v H₀) (energyLevelSet s_u s_v (H₀ - ε)) := by
  rw [Set.disjoint_left]
  intro p hp₁ hp₂
  rw [mem_energyLevelSet_iff] at hp₁ hp₂
  apply hε
  linarith

/-- For $\varepsilon \neq 0$, `energyLevelSet s_u s_v (H₀ + ε)` is disjoint from
`energyLevelSet s_u s_v H₀`. -/
theorem disjoint_energyLevelSet_add {s_u s_v : ℝ → ℝ} {H₀ ε : ℝ} (hε : ε ≠ 0) :
    Disjoint (energyLevelSet s_u s_v H₀) (energyLevelSet s_u s_v (H₀ + ε)) := by
  rw [Set.disjoint_left]
  intro p hp₁ hp₂
  rw [mem_energyLevelSet_iff] at hp₁ hp₂
  apply hε
  linarith

/-- Solution-preservation under $\Gamma_{2, \varepsilon}^u$: if $V$ solves the phase-plane ODE
at $u = \psi(\hat{u})$ and the pullback $\psi$ satisfies
$\psi'(\hat{u}) = \frac{f_u(\psi(\hat{u}))}{f_v(\psi(\hat{u}))} \cdot
\frac{f_v(\hat{u})}{f_u(\hat{u})}$, then $\hat{V} = V \circ \psi$ solves the **same**
phase-plane ODE at $\hat{u}$. -/
theorem isPhasePlaneSolAt_of_canonicalShift_u {f_u f_v g_u g_v : ℝ → ℝ} {h : ℝ → ℝ → ℝ}
    {V ψ : ℝ → ℝ} {u_hat : ℝ}
    (hsol : IsPhasePlaneSolAt (sepOmegaU f_u g_u h) (sepOmegaV f_v g_v h) V (ψ u_hat))
    (hψ : HasDerivAt ψ ((f_u (ψ u_hat) / f_v (ψ u_hat)) * (f_v u_hat / f_u u_hat)) u_hat)
    (hfu_hat : f_u u_hat ≠ 0) (hfv_u : f_v (ψ u_hat) ≠ 0) (hh_hat : h u_hat (V (ψ u_hat)) ≠ 0) :
    IsPhasePlaneSolAt (sepOmegaU f_u g_u h) (sepOmegaV f_v g_v h) (fun x ↦ V (ψ x)) u_hat := by
  rw [isPhasePlaneSolAt_iff] at hsol ⊢
  rcases hsol with ⟨hωu, hV⟩
  rcases sepOmegaU_ne_zero_iff.mp hωu with ⟨hfu_u, hgu, _⟩
  refine ⟨sepOmegaU_ne_zero_iff.mpr ⟨hfu_hat, hgu, hh_hat⟩, ?_⟩
  have hcomp : HasDerivAt (fun x ↦ V (ψ x))
      (phasePlaneSlope (sepOmegaU f_u g_u h) (sepOmegaV f_v g_v h) (ψ u_hat) (V (ψ u_hat)) *
        ((f_u (ψ u_hat) / f_v (ψ u_hat)) * (f_v u_hat / f_u u_hat))) u_hat := hV.comp u_hat hψ
  convert hcomp using 1
  simp only [phasePlaneSlope_apply, sepOmegaU_apply, sepOmegaV_apply]
  field_simp [hfu_u, hfv_u, hfu_hat, hgu, hh_hat]

/-- Solution-preservation under $\Gamma_{2, \varepsilon}^v$: if $V$ solves the phase-plane ODE
at $u$ and $\phi$ satisfies
$\phi'(V(u)) = \frac{g_v(\phi(V(u)))}{g_u(\phi(V(u)))} \cdot \frac{g_u(V(u))}{g_v(V(u))}$,
then $\hat{V} = \phi \circ V$ solves the **same** phase-plane ODE at $u$. -/
theorem isPhasePlaneSolAt_of_canonicalShift_v {f_u f_v g_u g_v : ℝ → ℝ} {h : ℝ → ℝ → ℝ}
    {V φ : ℝ → ℝ} {u : ℝ}
    (hsol : IsPhasePlaneSolAt (sepOmegaU f_u g_u h) (sepOmegaV f_v g_v h) V u)
    (hφ : HasDerivAt φ
      ((g_v (φ (V u)) / g_u (φ (V u))) * (g_u (V u) / g_v (V u))) (V u))
    (hgu_hat : g_u (φ (V u)) ≠ 0) (hgv_v : g_v (V u) ≠ 0)
    (hh_hat : h u (φ (V u)) ≠ 0) :
    IsPhasePlaneSolAt (sepOmegaU f_u g_u h) (sepOmegaV f_v g_v h) (fun x ↦ φ (V x)) u := by
  rw [isPhasePlaneSolAt_iff] at hsol ⊢
  rcases hsol with ⟨hωu, hV⟩
  rcases sepOmegaU_ne_zero_iff.mp hωu with ⟨hfu, hgu_v, hh⟩
  refine ⟨sepOmegaU_ne_zero_iff.mpr ⟨hfu, hgu_hat, hh_hat⟩, ?_⟩
  have hcomp : HasDerivAt (fun x ↦ φ (V x))
      (((g_v (φ (V u)) / g_u (φ (V u))) * (g_u (V u) / g_v (V u))) *
        phasePlaneSlope (sepOmegaU f_u g_u h) (sepOmegaV f_v g_v h) u (V u)) u := hφ.comp u hV
  convert hcomp using 1
  simp only [phasePlaneSlope_apply, sepOmegaU_apply, sepOmegaV_apply]
  field_simp [hfu, hgu_v, hgv_v, hgu_hat, hh, hh_hat]

/-- Local non-triviality existence for $\Gamma_{2, \varepsilon}^u$: if $s_u$ is continuous on
$[a, b]$ and $u \in [a, b]$ satisfies $s_u(u) < s_u(b)$, then for sufficiently small
$\varepsilon > 0$ there exists $u' \in [a, b]$ with $s_u(u') = s_u(u) + \varepsilon$ and
$H(u', v) \neq H(u, v)$. -/
theorem exists_canonicalShift_u_near {s_u s_v : ℝ → ℝ} {a b u v : ℝ}
    (hcont : ContinuousOn s_u (Icc a b)) (hu : u ∈ Icc a b) (hne : s_u u < s_u b) :
    ∃ δ > 0, ∀ ε ∈ Ioo 0 δ, ∃ u' ∈ Icc a b,
      s_u u' = s_u u + ε ∧
      sepInternalEnergy s_u s_v u' v = sepInternalEnergy s_u s_v u v - ε ∧
      sepInternalEnergy s_u s_v u' v ≠ sepInternalEnergy s_u s_v u v := by
  refine ⟨s_u b - s_u u, sub_pos.mpr hne, fun ε hε ↦ ?_⟩
  have hmem : s_u u + ε ∈ Icc (s_u u) (s_u b) := ⟨by linarith [hε.1], by linarith [hε.2]⟩
  obtain ⟨u', hu', hsu'⟩ := intermediate_value_Icc hu.2 (hcont.mono (Icc_subset_Icc_left hu.1)) hmem
  refine ⟨u', Icc_subset_Icc_left hu.1 hu', hsu',
    sepInternalEnergy_of_canonicalShift_u hsu' rfl,
    sepInternalEnergy_ne_of_canonicalShift_u hsu' rfl hε.1.ne'⟩

/-- Local non-triviality existence for $\Gamma_{2, \varepsilon}^v$: when $s_v$ is continuous on
$[a, b]$ and $v \in [a, b]$ satisfies $s_v(v) < s_v(b)$, small positive $\varepsilon$ admit
$v' \in [a, b]$ with $s_v(v') = s_v(v) + \varepsilon$ and $H(u, v') \neq H(u, v)$. -/
theorem exists_canonicalShift_v_near {s_u s_v : ℝ → ℝ} {a b u v : ℝ}
    (hcont : ContinuousOn s_v (Icc a b)) (hv : v ∈ Icc a b) (hne : s_v v < s_v b) :
    ∃ δ > 0, ∀ ε ∈ Ioo 0 δ, ∃ v' ∈ Icc a b,
      s_v v' = s_v v + ε ∧
      sepInternalEnergy s_u s_v u v' = sepInternalEnergy s_u s_v u v + ε ∧
      sepInternalEnergy s_u s_v u v' ≠ sepInternalEnergy s_u s_v u v := by
  refine ⟨s_v b - s_v v, sub_pos.mpr hne, fun ε hε ↦ ?_⟩
  have hmem : s_v v + ε ∈ Icc (s_v v) (s_v b) := ⟨by linarith [hε.1], by linarith [hε.2]⟩
  obtain ⟨v', hv', hsv'⟩ := intermediate_value_Icc hv.2 (hcont.mono (Icc_subset_Icc_left hv.1)) hmem
  refine ⟨v', Icc_subset_Icc_left hv.1 hv', hsv',
    sepInternalEnergy_of_canonicalShift_v rfl hsv',
    sepInternalEnergy_ne_of_canonicalShift_v rfl hsv' hε.1.ne'⟩

/-- Energy-space transitivity along $u$: whenever $s_v(v) - H' \in s_u '' U$, there exist an
energy shift $\varepsilon$ and a state $u' \in U$ with $s_u(u') = s_u(u) + \varepsilon$ and
$H(u', v) = H'$. -/
theorem exists_canonicalShift_u_sepInternalEnergy_eq_of_mem_range {s_u s_v : ℝ → ℝ} {U : Set ℝ}
    {u v H' : ℝ} (hrange : s_v v - H' ∈ s_u '' U) :
    ∃ ε : ℝ, ∃ u' ∈ U, s_u u' = s_u u + ε ∧ sepInternalEnergy s_u s_v u' v = H' := by
  rcases hrange with ⟨u', hu'U, hsu'⟩
  refine ⟨sepInternalEnergy s_u s_v u v - H', u', hu'U, ?_, ?_⟩
  · simp only [sepInternalEnergy_apply]
    linarith
  · simp only [sepInternalEnergy_apply]
    linarith

/-- Energy-space transitivity along $v$: whenever $H' + s_u(u) \in s_v '' V$, there exist an
energy shift $\varepsilon$ and a state $v' \in V$ with $s_v(v') = s_v(v) + \varepsilon$ and
$H(u, v') = H'$. -/
theorem exists_canonicalShift_v_sepInternalEnergy_eq_of_mem_range {s_u s_v : ℝ → ℝ} {V : Set ℝ}
    {u v H' : ℝ} (hrange : H' + s_u u ∈ s_v '' V) :
    ∃ ε : ℝ, ∃ v' ∈ V, s_v v' = s_v v + ε ∧ sepInternalEnergy s_u s_v u v' = H' := by
  rcases hrange with ⟨v', hv'V, hsv'⟩
  refine ⟨H' - sepInternalEnergy s_u s_v u v, v', hv'V, ?_, ?_⟩
  · simp only [sepInternalEnergy_apply]
    linarith
  · simp only [sepInternalEnergy_apply]
    linarith

/-- Non-triviality on solution trajectories for $\Gamma_{2, \varepsilon}^u$ ($\varepsilon \neq 0$):
if $(\psi(x), V(\psi(x)))$ lies on energy level $H_0$ and $s_u(x) = s_u(\psi(x)) + \varepsilon$
(so $(x, V(\psi(x)))$ is the $\Gamma_{2, \varepsilon}^u$-image of $(\psi(x), V(\psi(x)))$), then
$(x, V(\psi(x)))$ lies on energy level $H_0 - \varepsilon$ and is disjoint from
`energyLevelSet s_u s_v H₀`. -/
theorem canonicalShift_u_graph_mem_energyLevelSet_sub {s_u s_v V ψ : ℝ → ℝ} {H₀ ε x : ℝ}
    (hH : sepInternalEnergy s_u s_v (ψ x) (V (ψ x)) = H₀) (hψ : s_u x = s_u (ψ x) + ε)
    (hε : ε ≠ 0) :
    (x, V (ψ x)) ∈ energyLevelSet s_u s_v (H₀ - ε) ∧
      (x, V (ψ x)) ∉ energyLevelSet s_u s_v H₀ := by
  have hmem : (x, V (ψ x)) ∈ energyLevelSet s_u s_v (H₀ - ε) := by
    rw [sepInternalEnergy_apply] at hH
    rw [mem_energyLevelSet_iff, sepInternalEnergy_apply]
    dsimp only
    linarith
  exact ⟨hmem, Set.disjoint_right.mp (disjoint_energyLevelSet_sub hε) hmem⟩

/-- Non-triviality on solution trajectories for $\Gamma_{2, \varepsilon}^v$ ($\varepsilon \neq 0$):
if $(x, V(x))$ lies on energy level $H_0$ and $\phi$ satisfies $s_v(\phi(V(x))) = s_v(V(x)) +
\varepsilon$, then $(x, \phi(V(x)))$ lies on energy level $H_0 + \varepsilon$ and is disjoint from
`energyLevelSet s_u s_v H₀`. -/
theorem canonicalShift_v_graph_mem_energyLevelSet_add {s_u s_v V φ : ℝ → ℝ} {H₀ ε x : ℝ}
    (hH : sepInternalEnergy s_u s_v x (V x) = H₀) (hφ : s_v (φ (V x)) = s_v (V x) + ε)
    (hε : ε ≠ 0) :
    (x, φ (V x)) ∈ energyLevelSet s_u s_v (H₀ + ε) ∧
      (x, φ (V x)) ∉ energyLevelSet s_u s_v H₀ := by
  have hmem : (x, φ (V x)) ∈ energyLevelSet s_u s_v (H₀ + ε) := by
    rw [sepInternalEnergy_apply] at hH
    rw [mem_energyLevelSet_iff, sepInternalEnergy_apply]
    dsimp only
    linarith
  exact ⟨hmem, Set.disjoint_right.mp (disjoint_energyLevelSet_add hε) hmem⟩

/-- Combined time-domain transitivity: time translation $t \mapsto t + \tau$ preserves autonomous
ODE solutions and internal energy, while energy translation along $u$ reaches any energy level
$H'$ in the range of $s_u$. -/
theorem exists_timeAndEnergyShift_u_of_mem_range {f_u f_v g_u g_v : ℝ → ℝ} {h : ℝ → ℝ → ℝ}
    {s_u s_v u_sol v_sol : ℝ → ℝ} {U : Set ℝ} {t τ H' : ℝ}
    (hsol : IsAutTwoStateSolAt (sepOmegaU f_u g_u h) (sepOmegaV f_v g_v h) u_sol v_sol (t + τ))
    (hrange : s_v (v_sol (t + τ)) - H' ∈ s_u '' U) :
    IsAutTwoStateSolAt (sepOmegaU f_u g_u h) (sepOmegaV f_v g_v h)
        (fun s ↦ u_sol (s + τ)) (fun s ↦ v_sol (s + τ)) t ∧
      ∃ ε : ℝ, ∃ u' ∈ U,
        s_u u' = s_u (u_sol (t + τ)) + ε ∧
        sepInternalEnergy s_u s_v u' (v_sol (t + τ)) = H' :=
  ⟨isAutTwoStateSolAt_comp_add_right hsol,
    exists_canonicalShift_u_sepInternalEnergy_eq_of_mem_range hrange⟩

/-- Combined time-domain transitivity along $v$: time translation $t \mapsto t + \tau$ preserves
autonomous ODE solutions while energy translation along $v$ reaches any energy level $H'$ in the
range of $s_v$. -/
theorem exists_timeAndEnergyShift_v_of_mem_range {f_u f_v g_u g_v : ℝ → ℝ} {h : ℝ → ℝ → ℝ}
    {s_u s_v u_sol v_sol : ℝ → ℝ} {V : Set ℝ} {t τ H' : ℝ}
    (hsol : IsAutTwoStateSolAt (sepOmegaU f_u g_u h) (sepOmegaV f_v g_v h) u_sol v_sol (t + τ))
    (hrange : H' + s_u (u_sol (t + τ)) ∈ s_v '' V) :
    IsAutTwoStateSolAt (sepOmegaU f_u g_u h) (sepOmegaV f_v g_v h)
        (fun s ↦ u_sol (s + τ)) (fun s ↦ v_sol (s + τ)) t ∧
      ∃ ε : ℝ, ∃ v' ∈ V,
        s_v v' = s_v (v_sol (t + τ)) + ε ∧
        sepInternalEnergy s_u s_v (u_sol (t + τ)) v' = H' :=
  ⟨isAutTwoStateSolAt_comp_add_right hsol,
    exists_canonicalShift_v_sepInternalEnergy_eq_of_mem_range hrange⟩

/-- Direct definite-integral canonical coordinates $(s_u(u), v)$ for $Y_u$ on continuous factors
$f_u, f_v$ with $f_u \neq 0$ and $f_v(u) \neq 0$. -/
theorem isCanonicalCoordAt_sepGeneratorU_integral {f_u f_v : ℝ → ℝ} {U : Set ℝ} {u₀ u v : ℝ}
    (hU : IsOpen U) (hsub : uIcc u₀ u ⊆ U)
    (hfu : ContinuousOn f_u U) (hfv : ContinuousOn f_v U)
    (hfu0 : ∀ x ∈ U, f_u x ≠ 0) (hfv0 : f_v u ≠ 0) :
    IsCanonicalCoordAt (fun x _ ↦ sepZetaU f_u f_v x) (fun _ _ ↦ 0)
      (fun x _ ↦ sepCanonicalSu f_u f_v u₀ x) (fun _ y ↦ y) u v :=
  isCanonicalCoordAt_sepGeneratorU (hfu0 u (hsub right_mem_uIcc)) hfv0
    (hasDerivAt_sepCanonicalSu hU hsub hfu hfv hfu0)

/-- Direct definite-integral canonical coordinates $(s_v(v), u)$ for $Y_v$ on continuous factors
$g_u, g_v$ with $g_v \neq 0$ and $g_u(v) \neq 0$. -/
theorem isCanonicalCoordAt_sepGeneratorV_integral {g_u g_v : ℝ → ℝ} {V : Set ℝ} {v₀ u v : ℝ}
    (hV : IsOpen V) (hsub : uIcc v₀ v ⊆ V)
    (hgu : ContinuousOn g_u V) (hgv : ContinuousOn g_v V)
    (hgv0 : ∀ y ∈ V, g_v y ≠ 0) (hgu0 : g_u v ≠ 0) :
    IsCanonicalCoordAt (fun _ _ ↦ 0) (fun _ y ↦ sepZetaV g_u g_v y)
      (fun _ y ↦ sepCanonicalSv g_u g_v v₀ y) (fun x _ ↦ x) u v :=
  isCanonicalCoordAt_sepGeneratorV hgu0 (hgv0 v (hsub right_mem_uIcc))
    (hasDerivAt_sepCanonicalSv hV hsub hgu hgv hgv0)

/-- Direct definite-integral energy-lowering derivative $\frac{\mathrm{d}}{\mathrm{d}\varepsilon}
H(U(\varepsilon), v) = -1$ along any $Y_u$-integral curve when $f_u, f_v$ are continuous. -/
theorem hasDerivAt_sepIntegralEnergy_flow_u {f_u f_v g_u g_v U_flow : ℝ → ℝ} {U_dom : Set ℝ}
    {u₀ v₀ v ε : ℝ} (hU_flow : HasDerivAt U_flow (sepZetaU f_u f_v (U_flow ε)) ε)
    (hU_dom : IsOpen U_dom) (hsub : uIcc u₀ (U_flow ε) ⊆ U_dom)
    (hfu : ContinuousOn f_u U_dom) (hfv : ContinuousOn f_v U_dom)
    (hfu0 : ∀ x ∈ U_dom, f_u x ≠ 0) (hfv0 : f_v (U_flow ε) ≠ 0) :
    HasDerivAt (fun e ↦ sepCanonicalSu f_u f_v u₀ (U_flow e)) 1 ε ∧
      HasDerivAt (fun e ↦ sepIntegralEnergy f_u f_v g_u g_v u₀ v₀ (U_flow e) v) (-1) ε :=
  hasDerivAt_sepInternalEnergy_flow_u hU_flow (hfu0 (U_flow ε) (hsub right_mem_uIcc)) hfv0
    (hasDerivAt_sepCanonicalSu hU_dom hsub hfu hfv hfu0)

/-- Direct definite-integral energy-raising derivative $\frac{\mathrm{d}}{\mathrm{d}\varepsilon}
H(u, V(\varepsilon)) = 1$ along any $Y_v$-integral curve when $g_u, g_v$ are continuous. -/
theorem hasDerivAt_sepIntegralEnergy_flow_v {f_u f_v g_u g_v V_flow : ℝ → ℝ} {V_dom : Set ℝ}
    {u₀ v₀ u ε : ℝ} (hV_flow : HasDerivAt V_flow (sepZetaV g_u g_v (V_flow ε)) ε)
    (hV_dom : IsOpen V_dom) (hsub : uIcc v₀ (V_flow ε) ⊆ V_dom)
    (hgu : ContinuousOn g_u V_dom) (hgv : ContinuousOn g_v V_dom)
    (hgv0 : ∀ y ∈ V_dom, g_v y ≠ 0) (hgu0 : g_u (V_flow ε) ≠ 0) :
    HasDerivAt (fun e ↦ sepCanonicalSv g_u g_v v₀ (V_flow e)) 1 ε ∧
      HasDerivAt (fun e ↦ sepIntegralEnergy f_u f_v g_u g_v u₀ v₀ u (V_flow e)) 1 ε :=
  hasDerivAt_sepInternalEnergy_flow_v hV_flow hgu0 (hgv0 (V_flow ε) (hsub right_mem_uIcc))
    (hasDerivAt_sepCanonicalSv hV_dom hsub hgu hgv hgv0)

/-! ### 4. Simplified Lifting Condition for $h(u, v) = 1$ -/

/-- Derivative of the reciprocal function $x \mapsto 1 / f(x)$ at $x$ when $f(x) \neq 0$. -/
theorem hasDerivAt_one_div {f : ℝ → ℝ} {x f' : ℝ} (hf : HasDerivAt f f' x) (hf0 : f x ≠ 0) :
    HasDerivAt (fun z ↦ 1 / f z) (-f' / (f x) ^ 2) x := by
  have h1 : HasDerivAt (fun z ↦ 1 / f z) ((0 * f x - 1 * f') / (f x) ^ 2) x :=
    (hasDerivAt_const x (1 : ℝ)).fun_div hf hf0
  have heq : (0 * f x - 1 * f') / (f x) ^ 2 = -f' / (f x) ^ 2 := by ring
  rwa [heq] at h1

/-- Simplified lifting RHS for $Y_u$ when $h(u, v) = 1$:
$\mathrm{liftingRHS} = f_u(u)\partial_u(1 / f_v(u))$. -/
theorem liftingRHS_sepGeneratorU_unit_h {f_u f_v g_u g_v : ℝ → ℝ} {u v f_u' f_v' : ℝ}
    (dv_ωu : ℝ) (hfu : HasDerivAt f_u f_u' u) (hfv : HasDerivAt f_v f_v' u)
    (hfu0 : f_u u ≠ 0) (hfv0 : f_v u ≠ 0) (hgu0 : g_u v ≠ 0) :
    liftingRHS
      (sepOmegaU f_u g_u (fun _ _ ↦ 1) u v)
      (sepOmegaV f_v g_v (fun _ _ ↦ 1) u v)
      (sepZetaU f_u f_v u) 0
      (deriv (sepZetaU f_u f_v) u) 0
      (deriv (fun x ↦ sepOmegaU f_u g_u (fun _ _ ↦ 1) x v) u) dv_ωu =
      f_u u * deriv (fun x ↦ 1 / f_v x) u := by
  rw [(hasDerivAt_sepZetaU hfu hfv hfv0).deriv,
    (hasDerivAt_sepOmegaU_u hfu (hasDerivAt_const u (1 : ℝ))).deriv,
    (hasDerivAt_one_div hfv hfv0).deriv]
  simp only [liftingRHS_apply, sepOmegaU_apply, sepOmegaV_apply, sepZetaU_apply]
  field_simp [hfu0, hfv0, hgu0]
  ring

/-- Simplified lifting RHS for $Y_v$ when $h(u, v) = 1$:
$\mathrm{liftingRHS} = g_v(v)\partial_v(1 / g_u(v))$. -/
theorem liftingRHS_sepGeneratorV_unit_h {f_u f_v g_u g_v : ℝ → ℝ} {u v g_u' : ℝ} (du_ωu : ℝ)
    (hgu : HasDerivAt g_u g_u' v) (hfu0 : f_u u ≠ 0) (hgu0 : g_u v ≠ 0) :
    liftingRHS
      (sepOmegaU f_u g_u (fun _ _ ↦ 1) u v)
      (sepOmegaV f_v g_v (fun _ _ ↦ 1) u v)
      0 (sepZetaV g_u g_v v)
      0 0
      du_ωu (deriv (fun y ↦ sepOmegaU f_u g_u (fun _ _ ↦ 1) u y) v) =
      g_v v * deriv (fun y ↦ 1 / g_u y) v := by
  rw [(hasDerivAt_sepOmegaU_v hgu (hasDerivAt_const v (1 : ℝ))).deriv,
    (hasDerivAt_one_div hgu hgu0).deriv]
  simp only [liftingRHS_apply, sepOmegaU_apply, sepOmegaV_apply, sepZetaV_apply]
  field_simp [hfu0, hgu0]
  ring

/-- Simplified lifting RHS for $Y_u + Y_v$ when $h(u, v) = 1$:
$\mathrm{liftingRHS} = f_u(u)\partial_u(1 / f_v(u)) + g_v(v)\partial_v(1 / g_u(v))$. -/
theorem liftingRHS_sepGeneratorSum_unit_h {f_u f_v g_u g_v : ℝ → ℝ} {u v f_u' f_v' g_u' : ℝ}
    (hfu : HasDerivAt f_u f_u' u) (hfv : HasDerivAt f_v f_v' u)
    (hgu : HasDerivAt g_u g_u' v)
    (hfu0 : f_u u ≠ 0) (hfv0 : f_v u ≠ 0) (hgu0 : g_u v ≠ 0) :
    liftingRHS
      (sepOmegaU f_u g_u (fun _ _ ↦ 1) u v)
      (sepOmegaV f_v g_v (fun _ _ ↦ 1) u v)
      (sepZetaU f_u f_v u) (sepZetaV g_u g_v v)
      (deriv (sepZetaU f_u f_v) u) 0
      (deriv (fun x ↦ sepOmegaU f_u g_u (fun _ _ ↦ 1) x v) u)
      (deriv (fun y ↦ sepOmegaU f_u g_u (fun _ _ ↦ 1) u y) v) =
      f_u u * deriv (fun x ↦ 1 / f_v x) u + g_v v * deriv (fun y ↦ 1 / g_u y) v := by
  rw [(hasDerivAt_sepZetaU hfu hfv hfv0).deriv,
    (hasDerivAt_sepOmegaU_u hfu (hasDerivAt_const u (1 : ℝ))).deriv,
    (hasDerivAt_sepOmegaU_v hgu (hasDerivAt_const v (1 : ℝ))).deriv,
    (hasDerivAt_one_div hfv hfv0).deriv,
    (hasDerivAt_one_div hgu hgu0).deriv]
  simp only [liftingRHS_apply, sepOmegaU_apply, sepOmegaV_apply, sepZetaU_apply, sepZetaV_apply]
  field_simp [hfu0, hfv0, hgu0]
  ring

/-- General $u$-directional lifting theorem for $h(u, v) = 1$: if
$\xi(t, u, v) = \Phi(u, H(u, v))$ where $\Phi$ has Fréchet derivative $L$ at $(u, H(u, v))$ with
$\omega_u(u, v) L(1, 0) = f_u(u) (-f_v'(u) / f_v(u)^2)$, then $\xi$ solves the lifting PDE
(`IsLiftingSolutionAt`) for $Y_u$. -/
theorem isLiftingSolutionAt_sepGeneratorU_unit_h_of_comp {f_u f_v g_u g_v s_u s_v : ℝ → ℝ}
    {Φ : ℝ → ℝ → ℝ} {L : ℝ × ℝ →L[ℝ] ℝ} {t u v f_u' f_v' g_u' : ℝ}
    (hfu : HasDerivAt f_u f_u' u) (hfv : HasDerivAt f_v f_v' u) (hgu : HasDerivAt g_u g_u' v)
    (hfu0 : f_u u ≠ 0) (hfv0 : f_v u ≠ 0) (hgu0 : g_u v ≠ 0) (hgv0 : g_v v ≠ 0)
    (hsu : HasDerivAt s_u (f_v u / f_u u) u) (hsv : HasDerivAt s_v (g_u v / g_v v) v)
    (hΦ : HasFDerivAt (fun p : ℝ × ℝ ↦ Φ p.1 p.2) L (u, sepInternalEnergy s_u s_v u v))
    (hL : sepOmegaU f_u g_u (fun _ _ ↦ 1) u v * L (1, 0) =
      f_u u * (-f_v' / (f_v u) ^ 2)) :
    IsLiftingSolutionAt (sepOmegaU f_u g_u (fun _ _ ↦ 1)) (sepOmegaV f_v g_v (fun _ _ ↦ 1))
      (fun x _ ↦ sepZetaU f_u f_v x) (fun _ _ ↦ 0)
      (fun _ x y ↦ Φ x (sepInternalEnergy s_u s_v x y)) t u v := by
  rw [isLiftingSolutionAt_iff]
  have hcomp := hasDerivAt_comp_firstIntegral_u
    (ω_u := sepOmegaU f_u g_u (fun _ _ ↦ 1)) (ω_v := sepOmegaV f_v g_v (fun _ _ ↦ 1))
    hΦ (hasDerivAt_sepInternalEnergy_u hsu) (hasDerivAt_sepInternalEnergy_v hsv)
    (firstIntegral_eq_zero_sepOmega hfu0 hgv0)
  have hdv_ωu := hasDerivAt_sepOmegaU_v (f_u := f_u) (h := fun _ _ ↦ (1 : ℝ)) (u := u)
    hgu (hasDerivAt_const v (1 : ℝ))
  have hdu_ωu := hasDerivAt_sepOmegaU_u (g_u := g_u) (h := fun _ _ ↦ (1 : ℝ)) (v := v)
    hfu (hasDerivAt_const u (1 : ℝ))
  have hRHS := liftingRHS_sepGeneratorU_unit_h (g_v := g_v)
    (deriv (fun y ↦ sepOmegaU f_u g_u (fun _ _ ↦ 1) u y) v) hfu hfv hfu0 hfv0 hgu0
  rw [(hasDerivAt_one_div hfv hfv0).deriv] at hRHS
  refine ⟨sepOmegaU_ne_zero_iff.mpr ⟨hfu0, hgu0, one_ne_zero⟩,
    ⟨0, L (1, 0) + L (0, 1) * -(f_v u / f_u u), L (0, 1) * (g_u v / g_v v),
      deriv (sepZetaU f_u f_v) u, 0,
      deriv (fun x ↦ sepOmegaU f_u g_u (fun _ _ ↦ 1) x v) u,
      deriv (fun y ↦ sepOmegaU f_u g_u (fun _ _ ↦ 1) u y) v,
      hasDerivAt_const t _, hcomp.1, hcomp.2.1,
      (hasDerivAt_sepZetaU hfu hfv hfv0).deriv ▸ hasDerivAt_sepZetaU hfu hfv hfv0,
      hasDerivAt_const v _, hdu_ωu.deriv ▸ hdu_ωu, hdv_ωu.deriv ▸ hdv_ωu, ?_⟩⟩
  rw [isLiftingJet_iff, hRHS, ← hL, ← hcomp.2.2, timeTotalDeriv_apply]

/-- General $v$-directional lifting theorem for $h(u, v) = 1$: if
$\xi(t, u, v) = \Psi(v, H(u, v))$ where $\Psi$ has Fréchet derivative $L$ at $(v, H(u, v))$ with
$\omega_v(u, v) L(1, 0) = g_v(v) (-g_u'(v) / g_u(v)^2)$, then $\xi$ solves the lifting PDE
(`IsLiftingSolutionAt`) for $Y_v$. -/
theorem isLiftingSolutionAt_sepGeneratorV_unit_h_of_comp {f_u f_v g_u g_v s_u s_v : ℝ → ℝ}
    {Ψ : ℝ → ℝ → ℝ} {L : ℝ × ℝ →L[ℝ] ℝ} {t u v f_u' g_u' : ℝ}
    (hfu : HasDerivAt f_u f_u' u) (hgu : HasDerivAt g_u g_u' v)
    (hfu0 : f_u u ≠ 0) (hgu0 : g_u v ≠ 0) (hgv0 : g_v v ≠ 0)
    (hsu : HasDerivAt s_u (f_v u / f_u u) u) (hsv : HasDerivAt s_v (g_u v / g_v v) v)
    (hΨ : HasFDerivAt (fun p : ℝ × ℝ ↦ Ψ p.1 p.2) L (v, sepInternalEnergy s_u s_v u v))
    (hL : sepOmegaV f_v g_v (fun _ _ ↦ 1) u v * L (1, 0) =
      g_v v * (-g_u' / (g_u v) ^ 2)) :
    IsLiftingSolutionAt (sepOmegaU f_u g_u (fun _ _ ↦ 1)) (sepOmegaV f_v g_v (fun _ _ ↦ 1))
      (fun _ _ ↦ 0) (fun _ y ↦ sepZetaV g_u g_v y)
      (fun _ x y ↦ Ψ y (sepInternalEnergy s_u s_v x y)) t u v := by
  rw [isLiftingSolutionAt_iff]
  have hcomp := hasDerivAt_comp_firstIntegral_v
    (ω_u := sepOmegaU f_u g_u (fun _ _ ↦ 1)) (ω_v := sepOmegaV f_v g_v (fun _ _ ↦ 1))
    hΨ (hasDerivAt_sepInternalEnergy_u hsu) (hasDerivAt_sepInternalEnergy_v hsv)
    (firstIntegral_eq_zero_sepOmega hfu0 hgv0)
  have hdu_ωu := hasDerivAt_sepOmegaU_u (g_u := g_u) (h := fun _ _ ↦ (1 : ℝ)) (v := v)
    hfu (hasDerivAt_const u (1 : ℝ))
  have hdv_ωu := hasDerivAt_sepOmegaU_v (f_u := f_u) (h := fun _ _ ↦ (1 : ℝ)) (u := u)
    hgu (hasDerivAt_const v (1 : ℝ))
  have hRHS := liftingRHS_sepGeneratorV_unit_h (f_v := f_v) (g_v := g_v)
    (deriv (fun x ↦ sepOmegaU f_u g_u (fun _ _ ↦ 1) x v) u) hgu hfu0 hgu0
  rw [(hasDerivAt_one_div hgu hgu0).deriv] at hRHS
  refine ⟨sepOmegaU_ne_zero_iff.mpr ⟨hfu0, hgu0, one_ne_zero⟩,
    ⟨0, L (0, 1) * -(f_v u / f_u u), L (1, 0) + L (0, 1) * (g_u v / g_v v),
      0, 0,
      deriv (fun x ↦ sepOmegaU f_u g_u (fun _ _ ↦ 1) x v) u,
      deriv (fun y ↦ sepOmegaU f_u g_u (fun _ _ ↦ 1) u y) v,
      hasDerivAt_const t _, hcomp.1, hcomp.2.1,
      hasDerivAt_const u _, hasDerivAt_const v _,
      hdu_ωu.deriv ▸ hdu_ωu, hdv_ωu.deriv ▸ hdv_ωu, ?_⟩⟩
  rw [isLiftingJet_iff, hRHS, ← hL, ← hcomp.2.2, timeTotalDeriv_apply]

end Papers.arxiv_2302_10053
