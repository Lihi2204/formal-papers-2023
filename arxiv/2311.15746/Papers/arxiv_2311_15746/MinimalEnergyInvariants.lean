module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergey Basalaev, Sergei Agapov, "Dynamics
   in the Kepler problem on the Heisenberg group", arXiv:2311.15746,
   https://arxiv.org/abs/2311.15746, DOI: https://doi.org/10.1007/s13324-024-00921-2. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2311_15746.OriginAndStationaryTrajectories

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Minimal-Energy (`J = 0`) Trajectory Invariants, Parameterization, and Transit Time

Formalization of the invariants, ellipsoid confinement, velocity law (`\eqref{EqDotZ}`),
monotonicity, closed-form azimuth parameterization, and transit-time integral for minimal-energy
($J = 0$) Heisenberg Kepler trajectories:
- Every off-axis trajectory with $J = 0$ satisfies $H < 0$, $F_3 = 2 k z_0$ for
  $z_0 = k / (4 |H|)$, lies on the ellipsoid $r^2 / (2 z_0) + z^2 / z_0^2 = 1$, and satisfies
  `\eqref{EqDotZ}` and the scalar $z$-equation.
- Both $z(t)$ and $\theta(t)$ are strictly monotone (with matching direction), satisfy
  $\theta(t_2) - \theta(t_1) = \frac{1}{2} \log \frac{z_0 + z(t_2)}{z_0 - z(t_2)} -
  \frac{1}{2} \log \frac{z_0 + z(t_1)}{z_0 - z(t_1)}$, and obey the transit time formula
  $t - t_0 = \pm t(z(t))$ with closed-form `minEnergyTransitTime_eq`.

## Main declarations

- `minEnergy_pointwise_invariants`, `minEnergy_trajectory_energy`,
  `minEnergy_trajectory_ellipsoid`, `minEnergy_trajectory_velocity`,
  `minEnergy_trajectory_mono`, `minEnergy_trajectory_theta`,
  `minEnergy_trajectory_theta_of_z_zero`, `minEnergyTransitTime`, `minEnergyTransitTime_def`,
  `minEnergyTransitTime_eq`, `minEnergy_trajectory_transitTime`.

## Source correspondence

From `heisenberg-motion.tex` (`arXiv:2311.15746`, Section 3
`\label{SecKepler}`):
- Unlabelled $J = 0$ heteroclinic theorem and `\label{EqDotZ}` (lines 974–1041, invariants,
  monotonicity, $\theta(z)$, and transit time integral): `minEnergy_pointwise_invariants`,
  `minEnergy_trajectory_energy`, `minEnergy_trajectory_ellipsoid`,
  `minEnergy_trajectory_velocity`, `minEnergy_trajectory_mono`, `minEnergy_trajectory_theta`,
  `minEnergy_trajectory_theta_of_z_zero`, `minEnergyTransitTime`, `minEnergyTransitTime_eq`,
  `minEnergy_trajectory_transitTime`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2311_15746

open Set
open scoped Topology

namespace HeisenbergKepler

private lemma is_const_on_isPreconnected_of_hasDerivWithinAt_zero {f : ℝ → ℝ} {s : Set ℝ}
    (hs : IsPreconnected s) (hf : ∀ t ∈ s, HasDerivWithinAt f 0 s t)
    {t₀ t : ℝ} (ht₀ : t₀ ∈ s) (ht : t ∈ s) : f t = f t₀ := by
  have hord : s.OrdConnected := isPreconnected_iff_ordConnected.mp hs
  have hcont : ContinuousOn f s := fun x hx ↦ (hf x hx).continuousWithinAt
  have hseg : ∀ a b, a ∈ s → b ∈ s → a < b → f b = f a := fun a b ha hb hab ↦ by
    have hsub : Icc a b ⊆ s := hord.out ha hb
    refine constant_of_has_deriv_right_zero (hcont.mono hsub) (fun x hx ↦ ?_) b
      (right_mem_Icc.mpr hab.le)
    exact ((hf x (hsub (mem_Icc_of_Ico hx))).mono hsub).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsGE_of_mem hx)
  rcases lt_trichotomy t₀ t with hlt | rfl | hgt
  · exact hseg t₀ t ht₀ ht hlt
  · rfl
  · exact (hseg t t₀ ht ht₀ hgt).symm

private lemma cylDenom_pos {u : Fin 5 → ℝ} (hu : u 0 ≠ 0) :
    0 < (u 0) ^ 4 + 16 * (u 2) ^ 2 := by positivity

/-! ### 1. Minimal-Energy (`J = 0`) Invariants, Parameterization, and Transit Time -/

section MinimalEnergyInvariants

/-- Pointwise invariants for any off-axis cylindrical state `u` with `0 < k` and `J(u) = 0`:
$H(u) < 0$, $z_0 = k / (4 |H(u)|) > 0$, $H(u) = -k / (4 z_0)$, and $F_3(u) = 2 k z_0$. -/
theorem minEnergy_pointwise_invariants {k : ℝ} (hk : 0 < k) {u : Fin 5 → ℝ} (hu : u 0 ≠ 0)
    (hJ : firstIntegralF1 k u ^ 2 + firstIntegralF2 k u ^ 2 = 0) :
    cylHamiltonian k u < 0 ∧
      0 < k / (4 * |cylHamiltonian k u|) ∧
      cylHamiltonian k u = -k / (4 * (k / (4 * |cylHamiltonian k u|))) ∧
      firstIntegralF3 k u = 2 * k * (k / (4 * |cylHamiltonian k u|)) := by
  have hrel := firstIntegralF1_sq_add_firstIntegralF2_sq k hu
  rw [hJ] at hrel
  have hF3_nn : 0 ≤ firstIntegralF3 k u := firstIntegralF3_nonneg hk.le u
  have hprod : 2 * cylHamiltonian k u * firstIntegralF3 k u = -k ^ 2 := by linarith
  have hF3_pos : 0 < firstIntegralF3 k u := lt_of_le_of_ne hF3_nn fun h0 ↦ by
    rw [← h0, mul_zero] at hprod; nlinarith
  have hH_neg : cylHamiltonian k u < 0 := by nlinarith
  have hH_abs : 0 < |cylHamiltonian k u| := abs_pos.mpr hH_neg.ne
  refine ⟨hH_neg, by positivity, ?_, ?_⟩
  · rw [abs_of_neg hH_neg]; field_simp [hk.ne', hH_neg.ne]
  · rw [abs_of_neg hH_neg]; field_simp [hH_neg.ne]; linarith

private lemma minEnergy_pointwise_ellipsoid_aux {k z₀ : ℝ} (hk : 0 < k) (hz₀ : 0 < z₀)
    {u : Fin 5 → ℝ} (hu : 0 < u 0)
    (hH_eq : cylHamiltonian k u = -k / (4 * z₀))
    (hF3_eq : firstIntegralF3 k u = 2 * k * z₀)
    (hF1 : firstIntegralF1 k u = 0) (hF2 : firstIntegralF2 k u = 0) :
    (u 0) ^ 2 / (2 * z₀) + (u 2) ^ 2 / z₀ ^ 2 = 1 ∧ |u 2| < z₀ ∧
      u 0 = √(2 * (z₀ ^ 2 - (u 2) ^ 2) / z₀) ∧
      ((u 3) ^ 2 + (u 4) ^ 2 / (u 0) ^ 2) / 2 =
        k * (z₀ ^ 2 - (u 2) ^ 2) / (4 * z₀ * (z₀ ^ 2 + (u 2) ^ 2)) ∧
      u 0 * u 3 + (u 2 / z₀) * u 4 = 0 := by
  have hsurf := eqSurfProof1 k hu.ne'
  rw [hF1, hF2, zero_mul, zero_mul, add_zero, mul_zero, sub_zero, hF3_eq, hH_eq] at hsurf
  set s := √((u 0) ^ 4 + 16 * (u 2) ^ 2)
  have hpos := cylDenom_pos hu.ne'
  have hs_sq : s ^ 2 = (u 0) ^ 4 + 16 * (u 2) ^ 2 := Real.sq_sqrt hpos.le
  have hs_eq : s = 2 * (z₀ ^ 2 + (u 2) ^ 2) / z₀ := by
    have hsurf' : k * s = k * (2 * (z₀ ^ 2 + (u 2) ^ 2) / z₀) := by
      field_simp [hz₀.ne'] at hsurf ⊢; linarith
    exact mul_left_cancel₀ hk.ne' hsurf'
  have hH_neg : cylHamiltonian k u < 0 := by
    rw [hH_eq]; exact div_neg_of_neg_of_pos (neg_lt_zero.mpr hk) (by positivity)
  have hbound : s ≤ 4 * z₀ := by
    calc s ≤ k / |cylHamiltonian k u| := cylHamiltonian_neg_imp_koranyi_le hu.ne' hH_neg
      _ = 4 * z₀ := by
          rw [hH_eq, abs_div, abs_neg, abs_of_pos hk, abs_of_pos (by positivity)]
          field_simp [hk.ne']
  have hz_abs : |u 2| < z₀ := by
    have hs_nn : 0 ≤ s := Real.sqrt_nonneg _
    have h16 : 16 * (u 2) ^ 2 < (4 * z₀) ^ 2 := by
      have hssq : s ^ 2 ≤ (4 * z₀) ^ 2 := by nlinarith
      nlinarith [pow_pos hu 4]
    exact abs_lt.mpr (abs_lt_of_sq_lt_sq' (by linarith) hz₀.le)
  have hz_diff_pos : 0 < z₀ ^ 2 - (u 2) ^ 2 := by nlinarith [abs_lt.mp hz_abs]
  have hr2_eq : z₀ * (u 0) ^ 2 = 2 * (z₀ ^ 2 - (u 2) ^ 2) := by
    have hmul : z₀ ^ 2 * s ^ 2 = (2 * (z₀ ^ 2 + (u 2) ^ 2)) ^ 2 := by
      rw [hs_eq]; field_simp [hz₀.ne']
    rw [hs_sq] at hmul
    have hsq : (z₀ * (u 0) ^ 2) ^ 2 = (2 * (z₀ ^ 2 - (u 2) ^ 2)) ^ 2 := by linarith
    nlinarith [mul_nonneg hz₀.le (sq_nonneg (u 0)), hz_diff_pos]
  have hellip : (u 0) ^ 2 / (2 * z₀) + (u 2) ^ 2 / z₀ ^ 2 = 1 := by
    field_simp [hz₀.ne']; linarith
  have hr_sqrt : u 0 = √(2 * (z₀ ^ 2 - (u 2) ^ 2) / z₀) := by
    have heq : 2 * (z₀ ^ 2 - (u 2) ^ 2) / z₀ = (u 0) ^ 2 := by field_simp [hz₀.ne']; linarith
    rw [heq, Real.sqrt_sq hu.le]
  have hsum_pos : 0 < z₀ ^ 2 + (u 2) ^ 2 := by positivity
  have hkin : ((u 3) ^ 2 + (u 4) ^ 2 / (u 0) ^ 2) / 2 =
      k * (z₀ ^ 2 - (u 2) ^ 2) / (4 * z₀ * (z₀ ^ 2 + (u 2) ^ 2)) := by
    have hHdef' : ((u 3) ^ 2 + (u 4) ^ 2 / (u 0) ^ 2) / 2 - k / s = -k / (4 * z₀) := by
      rw [← cylHamiltonian_def k u, hH_eq]
    rw [hs_eq] at hHdef'; field_simp [hz₀.ne', hsum_pos.ne'] at hHdef' ⊢; linarith
  have hB : 4 * u 3 * u 4 * u 2 / u 0 - (u 4) ^ 2 + k * (u 0) ^ 2 / s = 0 := by
    have h1 := firstIntegralF1_def k u; have h2 := firstIntegralF2_def k u
    rw [hF1] at h1; rw [hF2] at h2
    set A := u 3 * u 4 * u 0 - 2 * (u 3) ^ 2 * u 2 + 2 * (u 4) ^ 2 * u 2 / (u 0) ^ 2
    set B := 4 * u 3 * u 4 * u 2 / u 0 - (u 4) ^ 2 + k * (u 0) ^ 2 / s
    have htrig : B * (Real.cos (2 * u 1) ^ 2 + Real.sin (2 * u 1) ^ 2) = 0 := by
      linear_combination Real.sin (2 * u 1) * h1.symm + Real.cos (2 * u 1) * h2.symm
    rwa [Real.cos_sq_add_sin_sq, mul_one] at htrig
  have hB2 : 4 * u 3 * u 4 * u 2 / u 0 - (u 4) ^ 2 +
      2 * z₀ * ((u 3) ^ 2 + (u 4) ^ 2 / (u 0) ^ 2) = 0 := by
    have hu2 : (u 0) ^ 2 = 2 * (z₀ ^ 2 - (u 2) ^ 2) / z₀ := by
      field_simp [hz₀.ne'] at hr2_eq ⊢; linarith
    have h1 : k * (u 0) ^ 2 / s = k * (z₀ ^ 2 - (u 2) ^ 2) / (z₀ ^ 2 + (u 2) ^ 2) := by
      rw [hs_eq, hu2]; field_simp [hz₀.ne', hsum_pos.ne']
    have h2 : k * (u 0) ^ 2 / s = 2 * z₀ * ((u 3) ^ 2 + (u 4) ^ 2 / (u 0) ^ 2) := by
      rw [h1]; field_simp [hu.ne', hz₀.ne', hsum_pos.ne'] at hkin ⊢; linarith
    linarith
  have hperp : u 0 * u 3 + (u 2 / z₀) * u 4 = 0 := by
    have hA : 4 * u 0 * u 2 * u 3 * u 4 - (u 0) ^ 2 * (u 4) ^ 2 +
        2 * z₀ * ((u 0) ^ 2 * (u 3) ^ 2 + (u 4) ^ 2) = 0 := by
      field_simp [hu.ne'] at hB2; linarith
    have h2sq : 2 * (z₀ * u 0 * u 3 + u 2 * u 4) ^ 2 = 0 := by
      linear_combination z₀ * hA + (u 4) ^ 2 * hr2_eq
    have hlin : z₀ * u 0 * u 3 + u 2 * u 4 = 0 := sq_eq_zero_iff.mp (by linarith)
    field_simp [hz₀.ne']; linarith
  exact ⟨hellip, hz_abs, hr_sqrt, hkin, hperp⟩

/-- Energy and `F₃` conservation along a minimal-energy (`J = 0`) trajectory on a preconnected
domain avoiding `r = 0`. -/
theorem minEnergy_trajectory_energy {k : ℝ} (hk : 0 < k) {γ : ℝ → Fin 5 → ℝ} {s : Set ℝ}
    (hs : IsPreconnected s)
    (hγ : ∀ t ∈ s, HasDerivAt γ (cylKeplerField k (γ t)) t)
    (hr : ∀ t ∈ s, 0 < γ t 0) {t₀ : ℝ} (ht₀ : t₀ ∈ s)
    (hJ : firstIntegralF1 k (γ t₀) ^ 2 + firstIntegralF2 k (γ t₀) ^ 2 = 0) :
    let z₀ := k / (4 * |cylHamiltonian k (γ t₀)|)
    cylHamiltonian k (γ t₀) < 0 ∧ 0 < z₀ ∧
      (∀ t ∈ s, cylHamiltonian k (γ t) = -k / (4 * z₀)) ∧
      (∀ t ∈ s, firstIntegralF3 k (γ t) = 2 * k * z₀) := by
  obtain ⟨hH_neg, hz₀_pos, hH_eq, hF3_eq⟩ := minEnergy_pointwise_invariants hk (hr t₀ ht₀).ne' hJ
  have hγw : ∀ τ ∈ s, HasDerivWithinAt γ (cylKeplerField k (γ τ)) s τ := fun τ hτ ↦
    (hγ τ hτ).hasDerivWithinAt
  have hr_ne : ∀ τ ∈ s, γ τ 0 ≠ 0 := fun τ hτ ↦ (hr τ hτ).ne'
  refine ⟨hH_neg, hz₀_pos,
    fun t ht ↦ (cylHamiltonian_const_on_trajectory k hs hγw hr_ne ht₀ ht).trans hH_eq,
    fun t ht ↦ (firstIntegral_const_on_trajectory k hs hγw hr_ne ht₀ ht).2.2.trans hF3_eq⟩

private lemma minEnergy_traj_pointwise {k z₀ : ℝ} (hk : 0 < k) (hz₀_pos : 0 < z₀)
    {γ : ℝ → Fin 5 → ℝ} {s : Set ℝ} (hs : IsPreconnected s)
    (hγ : ∀ t ∈ s, HasDerivAt γ (cylKeplerField k (γ t)) t) (hr : ∀ t ∈ s, 0 < γ t 0)
    {t₀ t : ℝ} (ht₀ : t₀ ∈ s) (ht : t ∈ s)
    (hJ : firstIntegralF1 k (γ t₀) ^ 2 + firstIntegralF2 k (γ t₀) ^ 2 = 0)
    (hH₀ : cylHamiltonian k (γ t₀) = -k / (4 * z₀))
    (hF3₀ : firstIntegralF3 k (γ t₀) = 2 * k * z₀) :
    (γ t 0) ^ 2 / (2 * z₀) + (γ t 2) ^ 2 / z₀ ^ 2 = 1 ∧ |γ t 2| < z₀ ∧
      γ t 0 = √(2 * (z₀ ^ 2 - (γ t 2) ^ 2) / z₀) ∧
      ((γ t 3) ^ 2 + (γ t 4) ^ 2 / (γ t 0) ^ 2) / 2 =
        k * (z₀ ^ 2 - (γ t 2) ^ 2) / (4 * z₀ * (z₀ ^ 2 + (γ t 2) ^ 2)) ∧
      γ t 0 * γ t 3 + (γ t 2 / z₀) * γ t 4 = 0 := by
  have hγw : ∀ τ ∈ s, HasDerivWithinAt γ (cylKeplerField k (γ τ)) s τ := fun τ hτ ↦
    (hγ τ hτ).hasDerivWithinAt
  have hr_ne : ∀ τ ∈ s, γ τ 0 ≠ 0 := fun τ hτ ↦ (hr τ hτ).ne'
  obtain ⟨hF1, hF2, hF3⟩ := firstIntegral_const_on_trajectory k hs hγw hr_ne ht₀ ht
  have hH := cylHamiltonian_const_on_trajectory k hs hγw hr_ne ht₀ ht
  exact minEnergy_pointwise_ellipsoid_aux hk hz₀_pos (hr t ht) (hH.trans hH₀) (hF3.trans hF3₀)
    (by rw [hF1]; nlinarith [sq_nonneg (firstIntegralF2 k (γ t₀))])
    (by rw [hF2]; nlinarith [sq_nonneg (firstIntegralF1 k (γ t₀))])

/-- Ellipsoid of revolution `\eqref{EqSurfaceMinH}` and radial parameterization $r(z)$ for a
minimal-energy (`J = 0`) trajectory. -/
theorem minEnergy_trajectory_ellipsoid {k : ℝ} (hk : 0 < k) {γ : ℝ → Fin 5 → ℝ} {s : Set ℝ}
    (hs : IsPreconnected s)
    (hγ : ∀ t ∈ s, HasDerivAt γ (cylKeplerField k (γ t)) t)
    (hr : ∀ t ∈ s, 0 < γ t 0) {t₀ : ℝ} (ht₀ : t₀ ∈ s)
    (hJ : firstIntegralF1 k (γ t₀) ^ 2 + firstIntegralF2 k (γ t₀) ^ 2 = 0) :
    let z₀ := k / (4 * |cylHamiltonian k (γ t₀)|)
    ∀ t ∈ s, (γ t 0) ^ 2 / (2 * z₀) + (γ t 2) ^ 2 / z₀ ^ 2 = 1 ∧ |γ t 2| < z₀ ∧
      γ t 0 = √(2 * (z₀ ^ 2 - (γ t 2) ^ 2) / z₀) := fun t ht ↦ by
  obtain ⟨_, hz₀_pos, hH₀, hF3₀⟩ := minEnergy_pointwise_invariants hk (hr t₀ ht₀).ne' hJ
  obtain ⟨h1, h2, h3, _⟩ :=
    minEnergy_traj_pointwise hk hz₀_pos hs hγ hr ht₀ ht hJ hH₀ hF3₀
  exact ⟨h1, h2, h3⟩

private lemma minEnergy_trajectory_velocity_aux {k z₀ : ℝ} (hk : 0 < k) (hz₀_pos : 0 < z₀)
    {γ : ℝ → Fin 5 → ℝ} {s : Set ℝ} (hs : IsPreconnected s)
    (hγ : ∀ t ∈ s, HasDerivAt γ (cylKeplerField k (γ t)) t)
    (hr : ∀ t ∈ s, 0 < γ t 0) {t₀ t : ℝ} (ht₀ : t₀ ∈ s) (ht : t ∈ s)
    (hJ : firstIntegralF1 k (γ t₀) ^ 2 + firstIntegralF2 k (γ t₀) ^ 2 = 0)
    (hH₀ : cylHamiltonian k (γ t₀) = -k / (4 * z₀))
    (hF3₀ : firstIntegralF3 k (γ t₀) = 2 * k * z₀) :
    ((deriv (fun τ ↦ γ τ 0) t) ^ 2 + 4 * (deriv (fun τ ↦ γ τ 2) t) ^ 2 / (γ t 0) ^ 2) / 2 =
        k * (z₀ ^ 2 - (γ t 2) ^ 2) / (4 * z₀ * (z₀ ^ 2 + (γ t 2) ^ 2)) ∧
      (deriv (fun τ ↦ γ τ 2) t) ^ 2 =
        k * (z₀ ^ 2 - (γ t 2) ^ 2) ^ 2 / (4 * ((γ t 2) ^ 2 + z₀ ^ 2) ^ 2) ∧
      0 < (deriv (fun τ ↦ γ τ 2) t) ^ 2 := by
  obtain ⟨hellip, hz_abs, _, hkin, hperp⟩ :=
    minEnergy_traj_pointwise hk hz₀_pos hs hγ hr ht₀ ht hJ hH₀ hF3₀
  have hpi := hasDerivAt_pi.mp (hγ t ht)
  have hdr : deriv (fun τ ↦ γ τ 0) t = γ t 3 := by
    have h0 := hpi 0; rw [cylKeplerField_zero] at h0; exact h0.deriv
  have hdz : deriv (fun τ ↦ γ τ 2) t = γ t 4 / 2 := by
    have h2 := hpi 2; rw [cylKeplerField_two] at h2; exact h2.deriv
  have hvel : ((deriv (fun τ ↦ γ τ 0) t) ^ 2 +
      4 * (deriv (fun τ ↦ γ τ 2) t) ^ 2 / (γ t 0) ^ 2) / 2 =
      k * (z₀ ^ 2 - (γ t 2) ^ 2) / (4 * z₀ * (z₀ ^ 2 + (γ t 2) ^ 2)) := by
    rw [hdr, hdz, ← hkin]; ring
  have hsum_pos : 0 < (γ t 2) ^ 2 + z₀ ^ 2 := by positivity
  have hdiff_pos : 0 < z₀ ^ 2 - (γ t 2) ^ 2 := by nlinarith [abs_lt.mp hz_abs]
  have hr_pos := hr t ht
  have hdz_sq : (deriv (fun τ ↦ γ τ 2) t) ^ 2 =
      k * (z₀ ^ 2 - (γ t 2) ^ 2) ^ 2 / (4 * ((γ t 2) ^ 2 + z₀ ^ 2) ^ 2) := by
    have hr2_eq : (γ t 0) ^ 2 = 2 * (z₀ ^ 2 - (γ t 2) ^ 2) / z₀ := by
      field_simp [hz₀_pos.ne'] at hellip ⊢; linarith
    have hpR_eq : γ t 3 = -(γ t 2 * γ t 4) / (z₀ * γ t 0) := by
      field_simp [hz₀_pos.ne', hr_pos.ne'] at hperp ⊢; linarith
    rw [hpR_eq] at hkin
    have hkin' : (γ t 4) ^ 2 * ((γ t 2) ^ 2 + z₀ ^ 2) / (z₀ ^ 2 * (γ t 0) ^ 2) =
        k * (z₀ ^ 2 - (γ t 2) ^ 2) / (2 * z₀ * (z₀ ^ 2 + (γ t 2) ^ 2)) := by
      field_simp [hz₀_pos.ne', hr_pos.ne', hsum_pos.ne'] at hkin ⊢; linarith
    rw [hr2_eq] at hkin'; rw [hdz]
    field_simp [hz₀_pos.ne', hsum_pos.ne', hdiff_pos.ne'] at hkin' ⊢; linarith
  exact ⟨hvel, hdz_sq, by rw [hdz_sq]; positivity⟩

/-- Velocity identity `\eqref{EqDotZ}` and the scalar differential equation for $\dot{z}^2$ along
a minimal-energy (`J = 0`) trajectory. -/
theorem minEnergy_trajectory_velocity {k : ℝ} (hk : 0 < k) {γ : ℝ → Fin 5 → ℝ} {s : Set ℝ}
    (hs : IsPreconnected s)
    (hγ : ∀ t ∈ s, HasDerivAt γ (cylKeplerField k (γ t)) t)
    (hr : ∀ t ∈ s, 0 < γ t 0) {t₀ : ℝ} (ht₀ : t₀ ∈ s)
    (hJ : firstIntegralF1 k (γ t₀) ^ 2 + firstIntegralF2 k (γ t₀) ^ 2 = 0) :
    let z₀ := k / (4 * |cylHamiltonian k (γ t₀)|)
    ∀ t ∈ s,
      ((deriv (fun τ ↦ γ τ 0) t) ^ 2 + 4 * (deriv (fun τ ↦ γ τ 2) t) ^ 2 / (γ t 0) ^ 2) / 2 =
          k * (z₀ ^ 2 - (γ t 2) ^ 2) / (4 * z₀ * (z₀ ^ 2 + (γ t 2) ^ 2)) ∧
        (deriv (fun τ ↦ γ τ 2) t) ^ 2 =
          k * (z₀ ^ 2 - (γ t 2) ^ 2) ^ 2 / (4 * ((γ t 2) ^ 2 + z₀ ^ 2) ^ 2) ∧
        0 < (deriv (fun τ ↦ γ τ 2) t) ^ 2 := fun t ht ↦ by
  obtain ⟨_, hz₀_pos, hH₀, hF3₀⟩ := minEnergy_pointwise_invariants hk (hr t₀ ht₀).ne' hJ
  exact minEnergy_trajectory_velocity_aux hk hz₀_pos hs hγ hr ht₀ ht hJ hH₀ hF3₀

private lemma minEnergy_pS_sign {k : ℝ} (hk : 0 < k) {γ : ℝ → Fin 5 → ℝ} {s : Set ℝ}
    (hs : IsPreconnected s)
    (hγ : ∀ t ∈ s, HasDerivAt γ (cylKeplerField k (γ t)) t)
    (hr : ∀ t ∈ s, 0 < γ t 0) {t₀ : ℝ} (ht₀ : t₀ ∈ s)
    (hJ : firstIntegralF1 k (γ t₀) ^ 2 + firstIntegralF2 k (γ t₀) ^ 2 = 0) :
    (∀ t ∈ s, 0 < γ t 4) ∨ (∀ t ∈ s, γ t 4 < 0) := by
  have hvel := minEnergy_trajectory_velocity hk hs hγ hr ht₀ hJ
  have hne : ∀ t ∈ s, γ t 4 ≠ 0 := fun t ht h0 ↦ by
    have hdz : deriv (fun τ ↦ γ τ 2) t = γ t 4 / 2 := by
      have h2 := (hasDerivAt_pi.mp (hγ t ht)) 2; rw [cylKeplerField_two] at h2; exact h2.deriv
    have hpos := (hvel t ht).2.2
    rw [hdz, h0, zero_div] at hpos; norm_num at hpos
  have hcont : ContinuousOn (fun t ↦ γ t 4) s := fun t ht ↦
    ((hasDerivAt_pi.mp (hγ t ht)) 4).continuousAt.continuousWithinAt
  by_contra hnot; push Not at hnot
  obtain ⟨⟨t₁, ht₁, hle₁⟩, ⟨t₂, ht₂, hle₂⟩⟩ := hnot
  have hord := isPreconnected_iff_ordConnected.mp (hs.image _ hcont)
  obtain ⟨t, ht, ht0⟩ := hord.out ⟨t₁, ht₁, rfl⟩ ⟨t₂, ht₂, rfl⟩
    ⟨(lt_of_le_of_ne hle₁ (hne t₁ ht₁)).le, (lt_of_le_of_ne hle₂ (hne t₂ ht₂).symm).le⟩
  exact hne t ht ht0

/-- Strict monotonicity of $z(t)$ and $\theta(t)$ along a minimal-energy (`J = 0`) trajectory on
an open preconnected interval `s`: either both are strictly increasing on `s`, or both are
strictly decreasing on `s`. -/
theorem minEnergy_trajectory_mono {k : ℝ} (hk : 0 < k) {γ : ℝ → Fin 5 → ℝ} {s : Set ℝ}
    (hs_open : IsOpen s) (hs : IsPreconnected s)
    (hγ : ∀ t ∈ s, HasDerivAt γ (cylKeplerField k (γ t)) t)
    (hr : ∀ t ∈ s, 0 < γ t 0) {t₀ : ℝ} (ht₀ : t₀ ∈ s)
    (hJ : firstIntegralF1 k (γ t₀) ^ 2 + firstIntegralF2 k (γ t₀) ^ 2 = 0) :
    (StrictMonoOn (fun t ↦ γ t 2) s ∧ StrictMonoOn (fun t ↦ γ t 1) s) ∨
      (StrictAntiOn (fun t ↦ γ t 2) s ∧ StrictAntiOn (fun t ↦ γ t 1) s) := by
  have hconv : Convex ℝ s := hs.convex
  have hcont2 : ContinuousOn (fun t ↦ γ t 2) s := fun t ht ↦
    ((hasDerivAt_pi.mp (hγ t ht)) 2).continuousAt.continuousWithinAt
  have hcont1 : ContinuousOn (fun t ↦ γ t 1) s := fun t ht ↦
    ((hasDerivAt_pi.mp (hγ t ht)) 1).continuousAt.continuousWithinAt
  have hdz : ∀ t ∈ s, deriv (fun τ ↦ γ τ 2) t = γ t 4 / 2 := fun t ht ↦ by
    have h2 := (hasDerivAt_pi.mp (hγ t ht)) 2; rw [cylKeplerField_two] at h2; exact h2.deriv
  have hdθ : ∀ t ∈ s, deriv (fun τ ↦ γ τ 1) t = γ t 4 / (γ t 0) ^ 2 := fun t ht ↦ by
    have h1 := (hasDerivAt_pi.mp (hγ t ht)) 1; rw [cylKeplerField_one] at h1; exact h1.deriv
  rcases minEnergy_pS_sign hk hs hγ hr ht₀ hJ with hpos | hneg
  · left
    refine ⟨strictMonoOn_of_deriv_pos hconv hcont2 fun t ht ↦ ?_,
      strictMonoOn_of_deriv_pos hconv hcont1 fun t ht ↦ ?_⟩
    · rw [hs_open.interior_eq] at ht; rw [hdz t ht]; exact div_pos (hpos t ht) two_pos
    · rw [hs_open.interior_eq] at ht; rw [hdθ t ht]; exact div_pos (hpos t ht) (pow_pos (hr t ht) 2)
  · right
    refine ⟨strictAntiOn_of_deriv_neg hconv hcont2 fun t ht ↦ ?_,
      strictAntiOn_of_deriv_neg hconv hcont1 fun t ht ↦ ?_⟩
    · rw [hs_open.interior_eq] at ht; rw [hdz t ht]; exact div_neg_of_neg_of_pos (hneg t ht) two_pos
    · rw [hs_open.interior_eq] at ht; rw [hdθ t ht]
      exact div_neg_of_neg_of_pos (hneg t ht) (pow_pos (hr t ht) 2)

private lemma minEnergy_trajectory_theta_aux {k z₀ : ℝ} (hk : 0 < k) (hz₀_pos : 0 < z₀)
    {γ : ℝ → Fin 5 → ℝ} {s : Set ℝ} (hs : IsPreconnected s)
    (hγ : ∀ t ∈ s, HasDerivAt γ (cylKeplerField k (γ t)) t)
    (hr : ∀ t ∈ s, 0 < γ t 0) {t₀ t₁ t₂ : ℝ} (ht₀ : t₀ ∈ s) (ht₁ : t₁ ∈ s) (ht₂ : t₂ ∈ s)
    (hJ : firstIntegralF1 k (γ t₀) ^ 2 + firstIntegralF2 k (γ t₀) ^ 2 = 0)
    (hH₀ : cylHamiltonian k (γ t₀) = -k / (4 * z₀))
    (hF3₀ : firstIntegralF3 k (γ t₀) = 2 * k * z₀) :
    γ t₂ 1 - γ t₁ 1 =
      (1 / 2) * Real.log ((z₀ + γ t₂ 2) / (z₀ - γ t₂ 2)) -
        (1 / 2) * Real.log ((z₀ + γ t₁ 2) / (z₀ - γ t₁ 2)) := by
  have hconst : γ t₂ 1 - (1 / 2) * Real.log ((z₀ + γ t₂ 2) / (z₀ - γ t₂ 2)) =
      γ t₁ 1 - (1 / 2) * Real.log ((z₀ + γ t₁ 2) / (z₀ - γ t₁ 2)) := by
    refine is_const_on_isPreconnected_of_hasDerivWithinAt_zero
      (f := fun τ ↦ γ τ 1 - (1 / 2) * Real.log ((z₀ + γ τ 2) / (z₀ - γ τ 2)))
      hs (fun x hx ↦ ?_) ht₁ ht₂
    have hpi := hasDerivAt_pi.mp (hγ x hx)
    have h1 : HasDerivAt (fun τ ↦ γ τ 1) (γ x 4 / (γ x 0) ^ 2) x := by
      simpa only [cylKeplerField_one] using hpi 1
    have h2 : HasDerivAt (fun τ ↦ γ τ 2) (γ x 4 / 2) x := by
      simpa only [cylKeplerField_two] using hpi 2
    obtain ⟨hx_ell, hx_abs, _⟩ :=
      minEnergy_traj_pointwise hk hz₀_pos hs hγ hr ht₀ hx hJ hH₀ hF3₀
    have hplus : 0 < z₀ + γ x 2 := by linarith [(abs_lt.mp hx_abs).1]
    have hminus : 0 < z₀ - γ x 2 := by linarith [(abs_lt.mp hx_abs).2]
    have hquot : HasDerivAt (fun τ ↦ (z₀ + γ τ 2) / (z₀ - γ τ 2))
        (((γ x 4 / 2) * (z₀ - γ x 2) - (z₀ + γ x 2) * -(γ x 4 / 2)) / (z₀ - γ x 2) ^ 2) x :=
      ((h2.const_add z₀).fun_div (h2.fun_neg.const_add z₀) hminus.ne').congr_deriv (by ring)
    have hr2 : (γ x 0) ^ 2 = 2 * (z₀ ^ 2 - (γ x 2) ^ 2) / z₀ := by
      field_simp [hz₀_pos.ne'] at hx_ell ⊢; linarith
    have hdiff_ne : z₀ ^ 2 - (γ x 2) ^ 2 ≠ 0 := by nlinarith [abs_lt.mp hx_abs]
    refine (h1.fun_sub ((hquot.log (div_pos hplus hminus).ne').const_mul
      (1 / 2 : ℝ))).hasDerivWithinAt.congr_deriv ?_
    rw [hr2]; field_simp [hz₀_pos.ne', hplus.ne', hminus.ne', hdiff_ne]; ring
  linarith

/-- Closed-form angle relation between any two times on a minimal-energy (`J = 0`) trajectory:
$\theta(t_2) - \theta(t_1) = \frac{1}{2} \log \frac{z_0 + z(t_2)}{z_0 - z(t_2)} -
\frac{1}{2} \log \frac{z_0 + z(t_1)}{z_0 - z(t_1)}$. -/
theorem minEnergy_trajectory_theta {k : ℝ} (hk : 0 < k) {γ : ℝ → Fin 5 → ℝ} {s : Set ℝ}
    (hs : IsPreconnected s)
    (hγ : ∀ t ∈ s, HasDerivAt γ (cylKeplerField k (γ t)) t)
    (hr : ∀ t ∈ s, 0 < γ t 0) {t₀ : ℝ} (ht₀ : t₀ ∈ s)
    (hJ : firstIntegralF1 k (γ t₀) ^ 2 + firstIntegralF2 k (γ t₀) ^ 2 = 0) :
    let z₀ := k / (4 * |cylHamiltonian k (γ t₀)|)
    ∀ t₁ ∈ s, ∀ t₂ ∈ s, γ t₂ 1 - γ t₁ 1 =
      (1 / 2) * Real.log ((z₀ + γ t₂ 2) / (z₀ - γ t₂ 2)) -
        (1 / 2) * Real.log ((z₀ + γ t₁ 2) / (z₀ - γ t₁ 2)) := fun t₁ ht₁ t₂ ht₂ ↦ by
  obtain ⟨_, hz₀_pos, hH₀, hF3₀⟩ := minEnergy_pointwise_invariants hk (hr t₀ ht₀).ne' hJ
  exact minEnergy_trajectory_theta_aux hk hz₀_pos hs hγ hr ht₀ ht₁ ht₂ hJ hH₀ hF3₀

/-- Closed-form angle parameterization anchored at a time $t_0 \in s$ where $z(t_0) = 0$:
$\theta(t) = \frac{1}{2} \log \frac{z_0 + z(t)}{z_0 - z(t)} + \theta(t_0)$. -/
theorem minEnergy_trajectory_theta_of_z_zero {k : ℝ} (hk : 0 < k) {γ : ℝ → Fin 5 → ℝ} {s : Set ℝ}
    (hs : IsPreconnected s)
    (hγ : ∀ t ∈ s, HasDerivAt γ (cylKeplerField k (γ t)) t)
    (hr : ∀ t ∈ s, 0 < γ t 0) {t₀ : ℝ} (ht₀ : t₀ ∈ s) (hz₀_init : γ t₀ 2 = 0)
    (hJ : firstIntegralF1 k (γ t₀) ^ 2 + firstIntegralF2 k (γ t₀) ^ 2 = 0) :
    let z₀ := k / (4 * |cylHamiltonian k (γ t₀)|)
    ∀ t ∈ s, γ t 1 = (1 / 2) * Real.log ((z₀ + γ t 2) / (z₀ - γ t 2)) + γ t₀ 1 := by
  intro z₀ t ht
  have hz₀_pos : 0 < z₀ := (minEnergy_pointwise_invariants hk (hr t₀ ht₀).ne' hJ).2.1
  have hdiff := minEnergy_trajectory_theta hk hs hγ hr ht₀ hJ t₀ ht₀ t ht
  rw [hz₀_init, add_zero, sub_zero, div_self hz₀_pos.ne', Real.log_one, mul_zero, sub_zero] at hdiff
  linarith

/-- Transit time integral
$t(z_1) = \frac{2}{\sqrt{k}} \int_0^{z_1} \frac{z_0^2 + z^2}{z_0^2 - z^2} \, dz$
along the increasing-$z$ minimal-energy trajectory. -/
noncomputable def minEnergyTransitTime (k z₀ z₁ : ℝ) : ℝ :=
  (2 / √k) * ∫ z in (0 : ℝ)..z₁, (z₀ ^ 2 + z ^ 2) / (z₀ ^ 2 - z ^ 2)

lemma minEnergyTransitTime_def (k z₀ z₁ : ℝ) :
    minEnergyTransitTime k z₀ z₁ =
      (2 / √k) * ∫ z in (0 : ℝ)..z₁, (z₀ ^ 2 + z ^ 2) / (z₀ ^ 2 - z ^ 2) := rfl

private lemma hasDerivAt_minEnergyLogAux {z₀ z : ℝ} (hz : z ∈ Ioo (-z₀) z₀) :
    HasDerivAt (fun x ↦ z₀ * Real.log ((z₀ + x) / (z₀ - x)) - x)
      ((z₀ ^ 2 + z ^ 2) / (z₀ ^ 2 - z ^ 2)) z := by
  have hplus : 0 < z₀ + z := by linarith [hz.1]
  have hminus : 0 < z₀ - z := by linarith [hz.2]
  have hdiff_ne : z₀ ^ 2 - z ^ 2 ≠ 0 := by nlinarith [hz.1, hz.2]
  have hquot : HasDerivAt (fun x ↦ (z₀ + x) / (z₀ - x))
      ((1 * (z₀ - z) - (z₀ + z) * (-1)) / (z₀ - z) ^ 2) z :=
    (((hasDerivAt_id' z).const_add z₀).fun_div ((hasDerivAt_id' z).fun_neg.const_add z₀)
      hminus.ne').congr_deriv (by ring)
  refine (((hquot.log (div_pos hplus hminus).ne').const_mul z₀).fun_sub
    (hasDerivAt_id' z)).congr_deriv ?_
  field_simp [hplus.ne', hminus.ne', hdiff_ne]; ring

/-- Closed-form evaluation of `minEnergyTransitTime` for `0 < z₀` and `z₁ ∈ Ioo (-z₀) z₀`:
$t(z_1) = \frac{2}{\sqrt{k}} \left( z_0 \log \frac{z_0 + z_1}{z_0 - z_1} - z_1 \right)$. -/
theorem minEnergyTransitTime_eq (k : ℝ) {z₀ z₁ : ℝ} (hz₀ : 0 < z₀)
    (hz₁ : z₁ ∈ Ioo (-z₀) z₀) :
    minEnergyTransitTime k z₀ z₁ =
      (2 / √k) * (z₀ * Real.log ((z₀ + z₁) / (z₀ - z₁)) - z₁) := by
  rw [minEnergyTransitTime_def]
  have hsub : uIcc (0 : ℝ) z₁ ⊆ Ioo (-z₀) z₀ :=
    ordConnected_Ioo.uIcc_subset ⟨neg_lt_zero.mpr hz₀, hz₀⟩ hz₁
  have hcont : ContinuousOn (fun x ↦ (z₀ ^ 2 + x ^ 2) / (z₀ ^ 2 - x ^ 2)) (uIcc (0 : ℝ) z₁) :=
    ContinuousOn.div (by fun_prop) (by fun_prop) fun x hx ↦ by
      have hm := hsub hx; nlinarith [hm.1, hm.2]
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x hx ↦ hasDerivAt_minEnergyLogAux (hsub hx)) hcont.intervalIntegrable
  rw [hint]; simp [hz₀.ne']

private lemma minEnergy_trajectory_transitTime_aux {k z₀ : ℝ} (hk : 0 < k) (hz₀_pos : 0 < z₀)
    {γ : ℝ → Fin 5 → ℝ} {s : Set ℝ} (hs : IsPreconnected s)
    (hγ : ∀ t ∈ s, HasDerivAt γ (cylKeplerField k (γ t)) t)
    (hr : ∀ t ∈ s, 0 < γ t 0) {t₀ : ℝ} (ht₀ : t₀ ∈ s) (hz₀_init : γ t₀ 2 = 0)
    (hJ : firstIntegralF1 k (γ t₀) ^ 2 + firstIntegralF2 k (γ t₀) ^ 2 = 0)
    (hH₀ : cylHamiltonian k (γ t₀) = -k / (4 * z₀))
    (hF3₀ : firstIntegralF3 k (γ t₀) = 2 * k * z₀) :
    (0 < deriv (fun τ ↦ γ τ 2) t₀ → ∀ t ∈ s, t - t₀ = minEnergyTransitTime k z₀ (γ t 2)) ∧
      (deriv (fun τ ↦ γ τ 2) t₀ < 0 → ∀ t ∈ s, t - t₀ = -minEnergyTransitTime k z₀ (γ t 2)) := by
  have hsign := minEnergy_pS_sign hk hs hγ hr ht₀ hJ
  have hdz_eq : ∀ t ∈ s, deriv (fun τ ↦ γ τ 2) t = γ t 4 / 2 := fun t ht ↦ by
    have h2 := (hasDerivAt_pi.mp (hγ t ht)) 2; rw [cylKeplerField_two] at h2; exact h2.deriv
  have hk_sqrt : 0 < √k := Real.sqrt_pos.mpr hk
  have hk_sq : √k ^ 2 = k := Real.sq_sqrt hk.le
  have hbranch : ∀ c : ℝ, c = 1 ∨ c = -1 → (∀ t ∈ s, 0 < c * γ t 4) →
      ∀ t ∈ s, t - t₀ = c * minEnergyTransitTime k z₀ (γ t 2) := by
    intro c hc hcsign t ht
    have hrate : ∀ x ∈ s, γ x 4 / 2 =
        c * (√k * (z₀ ^ 2 - (γ x 2) ^ 2) / (2 * ((γ x 2) ^ 2 + z₀ ^ 2))) := fun x hx ↦ by
      have hvel := minEnergy_trajectory_velocity_aux hk hz₀_pos hs hγ hr ht₀ hx hJ hH₀ hF3₀
      have hsq : (γ x 4 / 2) ^ 2 =
          k * (z₀ ^ 2 - (γ x 2) ^ 2) ^ 2 / (4 * ((γ x 2) ^ 2 + z₀ ^ 2) ^ 2) := by
        simpa only [hdz_eq x hx] using hvel.2.1
      have hz_abs := (minEnergy_traj_pointwise hk hz₀_pos hs hγ hr ht₀ hx hJ hH₀ hF3₀).2.1
      have hdiff_pos : 0 < z₀ ^ 2 - (γ x 2) ^ 2 := by nlinarith [abs_lt.mp hz_abs]
      have hsum_pos : 0 < (γ x 2) ^ 2 + z₀ ^ 2 := by positivity
      have hsq' : (γ x 4 / 2) ^ 2 =
          (c * (√k * (z₀ ^ 2 - (γ x 2) ^ 2) / (2 * ((γ x 2) ^ 2 + z₀ ^ 2)))) ^ 2 := by
        rw [hsq, mul_pow, (by rcases hc with rfl | rfl <;> norm_num : c ^ 2 = 1), one_mul,
          div_pow, mul_pow, hk_sq]; ring
      have hpos_rhs := div_pos (mul_pos hk_sqrt hdiff_pos) (mul_pos two_pos hsum_pos)
      rcases hc with rfl | rfl <;> nlinarith [hcsign x hx]
    have hzero : minEnergyTransitTime k z₀ (γ t 2) - c * (t - t₀) = 0 := by
      have hconst := is_const_on_isPreconnected_of_hasDerivWithinAt_zero
        (f := fun τ ↦ minEnergyTransitTime k z₀ (γ τ 2) - c * (τ - t₀))
        hs (fun x hx ↦ ?_) ht₀ ht
      · have heq₀ : minEnergyTransitTime k z₀ (γ t₀ 2) = 0 := by
          rw [hz₀_init, minEnergyTransitTime_def, intervalIntegral.integral_same, mul_zero]
        rwa [heq₀, sub_self, mul_zero, sub_zero] at hconst
      · have hz_mem : ∀ y ∈ s, γ y 2 ∈ Ioo (-z₀) z₀ := fun y hy ↦
          abs_lt.mp (minEnergy_traj_pointwise hk hz₀_pos hs hγ hr ht₀ hy hJ hH₀ hF3₀).2.1
        have hx_mem := hz_mem x hx
        have hF := hasDerivAt_minEnergyLogAux hx_mem
        have h2 : HasDerivAt (fun y ↦ γ y 2) (γ x 4 / 2) x := by
          simpa only [cylKeplerField_two] using (hasDerivAt_pi.mp (hγ x hx)) 2
        have hcomp : HasDerivAt
            (fun y ↦ (2 / √k) * (z₀ * Real.log ((z₀ + γ y 2) / (z₀ - γ y 2)) - γ y 2) -
              c * (y - t₀))
            ((2 / √k) * ((z₀ ^ 2 + (γ x 2) ^ 2) / (z₀ ^ 2 - (γ x 2) ^ 2) * (γ x 4 / 2)) -
              c * 1) x :=
          ((hF.comp x h2).const_mul (2 / √k)).fun_sub
            (((hasDerivAt_id' x).sub_const t₀).const_mul c)
        refine (hcomp.hasDerivWithinAt.congr_of_mem (fun y hy ↦ by
          rw [minEnergyTransitTime_eq k hz₀_pos (hz_mem y hy)]) hx).congr_deriv ?_
        rw [hrate x hx]
        have hdiff_ne : z₀ ^ 2 - (γ x 2) ^ 2 ≠ 0 := by nlinarith [hx_mem.1, hx_mem.2]
        have hsum_ne : (γ x 2) ^ 2 + z₀ ^ 2 ≠ 0 := by positivity
        rcases hc with rfl | rfl <;> field_simp [hk_sqrt.ne', hdiff_ne, hsum_ne] <;> ring
    rcases hc with rfl | rfl <;> linarith
  refine ⟨fun hpos t ht ↦ ?_, fun hneg t ht ↦ ?_⟩
  · simpa only [one_mul] using hbranch 1 (Or.inl rfl) (fun x hx ↦ by
      rcases hsign with hp | hn
      · simpa only [one_mul] using hp x hx
      · rw [hdz_eq t₀ ht₀] at hpos; linarith [hn t₀ ht₀]) t ht
  · simpa only [neg_mul, one_mul] using hbranch (-1) (Or.inr rfl) (fun x hx ↦ by
      rcases hsign with hp | hn
      · rw [hdz_eq t₀ ht₀] at hneg; linarith [hp t₀ ht₀]
      · linarith [hn x hx]) t ht

/-- Transit time relation along any minimal-energy (`J = 0`) trajectory with $z(t_0) = 0$:
$t - t_0 = t(z(t))$ on the increasing-$z$ branch and $t - t_0 = -t(z(t))$ on the decreasing-$z$
branch. -/
theorem minEnergy_trajectory_transitTime {k : ℝ} (hk : 0 < k) {γ : ℝ → Fin 5 → ℝ} {s : Set ℝ}
    (hs : IsPreconnected s)
    (hγ : ∀ t ∈ s, HasDerivAt γ (cylKeplerField k (γ t)) t)
    (hr : ∀ t ∈ s, 0 < γ t 0) {t₀ : ℝ} (ht₀ : t₀ ∈ s) (hz₀_init : γ t₀ 2 = 0)
    (hJ : firstIntegralF1 k (γ t₀) ^ 2 + firstIntegralF2 k (γ t₀) ^ 2 = 0) :
    let z₀ := k / (4 * |cylHamiltonian k (γ t₀)|)
    (0 < deriv (fun τ ↦ γ τ 2) t₀ → ∀ t ∈ s, t - t₀ = minEnergyTransitTime k z₀ (γ t 2)) ∧
      (deriv (fun τ ↦ γ τ 2) t₀ < 0 → ∀ t ∈ s, t - t₀ = -minEnergyTransitTime k z₀ (γ t 2)) := by
  obtain ⟨_, hz₀_pos, hH₀, hF3₀⟩ := minEnergy_pointwise_invariants hk (hr t₀ ht₀).ne' hJ
  exact minEnergy_trajectory_transitTime_aux hk hz₀_pos hs hγ hr ht₀ hz₀_init hJ hH₀ hF3₀

end MinimalEnergyInvariants

end HeisenbergKepler

end Papers.arxiv_2311_15746
