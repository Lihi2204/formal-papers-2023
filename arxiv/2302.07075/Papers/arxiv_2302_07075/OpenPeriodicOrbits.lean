module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hanrui Pang, Siming Liu, Rong Liu, "Orbits
   of charged particles with an azimuthal initial velocity in a dipole magnetic field",
   arXiv:2302.07075 (v1), https://arxiv.org/abs/2302.07075. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2302_07075.Defs

import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Topology.Connected.Clopen

/-!
# General Characteristics of Open Periodic Orbits

Formalization of Section III (`\label{proof}`, eqs. (6)–(24) and Subsections III.A–III.B) of
Hanrui Pang, Siming Liu, and Rong Liu, *Orbits of charged particles with an azimuthal initial
velocity in a dipole magnetic field* (`arXiv:2302.07075v1`), under standard Lean axioms.

## Main declarations

* `SecondOrderPlanarSystem.ivp_unique_at`, `SecondOrderPlanarSystem.ivp_unique`:
  global initial-value uniqueness for `C¹` autonomous second-order planar ODE systems.
* `SecondOrderPlanarSystem.IsOpenOrbit.reflect_trajectory`,
  `SecondOrderPlanarSystem.IsOpenOrbit.even_z`,
  `SecondOrderPlanarSystem.IsOpenOrbit.even_rho`,
  `SecondOrderPlanarSystem.IsOpenOrbit.odd_deriv_z`,
  `SecondOrderPlanarSystem.IsOpenOrbit.odd_deriv_rho`:
  time-reversal symmetry of open orbits started from rest (`\dot{z}(0) = \dot{\rho}(0) = 0`).
* `SecondOrderPlanarSystem.IsOpenPeriodicOrbit.deriv_z_half_period`,
  `SecondOrderPlanarSystem.IsOpenPeriodicOrbit.deriv_rho_half_period`,
  `SecondOrderPlanarSystem.IsOpenPeriodicOrbit.half_period_point_ne_initial`,
  `SecondOrderPlanarSystem.IsOpenPeriodicOrbit.unique_interior_static_point`:
  existence, distinctness, and uniqueness of the half-period static point `t = T / 2` in `(0, T)`.
* `SecondOrderPlanarSystem.IsSymmetricOpenPeriodicOrbit.half_period_anti_z`,
  `SecondOrderPlanarSystem.IsSymmetricOpenPeriodicOrbit.half_period_symm_rho`,
  `SecondOrderPlanarSystem.IsSymmetricOpenPeriodicOrbit.half_period_symm_deriv_rho`,
  `SecondOrderPlanarSystem.IsSymmetricOpenPeriodicOrbit.z_quarter_period`,
  `SecondOrderPlanarSystem.IsSymmetricOpenPeriodicOrbit.deriv_rho_quarter_period`,
  `SecondOrderPlanarSystem.IsSymmetricOpenPeriodicOrbit.z_three_quarters_period`,
  `SecondOrderPlanarSystem.IsSymmetricOpenPeriodicOrbit.deriv_rho_three_quarters_period`,
  `SecondOrderPlanarSystem.IsSymmetricOpenPeriodicOrbit.rho_three_quarters_eq_quarter`,
  `SecondOrderPlanarSystem.IsSymmetricOpenPeriodicOrbit.unique_perp_crossing_half`:
  half-period reflection symmetry and unique perpendicular equatorial crossing at `t = T / 4`.
* `SecondOrderPlanarSystem.IsOpenOrbit.symmetric_periodic_of_perp_crossing`,
  `SecondOrderPlanarSystem.IsOpenOrbit.symmetric_min_periodic_of_perp_crossing`:
  converse showing that an open orbit crossing `z = 0` perpendicularly at `t₁ > 0` is a
  symmetric open periodic orbit.

## Source correspondence

* `apssamp.tex`, Section III (`\label{proof}`, eqs. (8)–(10)): `IsOpenOrbit.reflect_trajectory`,
  `IsOpenOrbit.even_z`, `IsOpenOrbit.even_rho`, `IsOpenOrbit.odd_deriv_z`,
  `IsOpenOrbit.odd_deriv_rho`.
* `apssamp.tex`, Subsection III.A (eqs. (11)–(14)): `IsOpenPeriodicOrbit.deriv_z_half_period`,
  `IsOpenPeriodicOrbit.deriv_rho_half_period`, `IsOpenPeriodicOrbit.half_period_point_ne_initial`,
  `IsOpenPeriodicOrbit.unique_interior_static_point`.
* `apssamp.tex`, Subsection III.B (`\label{Symmetric Orbits}`, eqs. (15)–(24)):
  `IsSymmetricOpenPeriodicOrbit.half_period_anti_z`,
  `IsSymmetricOpenPeriodicOrbit.half_period_symm_rho`,
  `IsSymmetricOpenPeriodicOrbit.half_period_symm_deriv_rho`,
  `IsSymmetricOpenPeriodicOrbit.z_quarter_period`,
  `IsSymmetricOpenPeriodicOrbit.deriv_rho_quarter_period`,
  `IsSymmetricOpenPeriodicOrbit.z_three_quarters_period`,
  `IsSymmetricOpenPeriodicOrbit.deriv_rho_three_quarters_period`,
  `IsSymmetricOpenPeriodicOrbit.rho_three_quarters_eq_quarter`,
  `IsSymmetricOpenPeriodicOrbit.unique_perp_crossing_half`,
  `IsOpenOrbit.symmetric_periodic_of_perp_crossing`,
  `IsOpenOrbit.symmetric_min_periodic_of_perp_crossing`.
-/

public section

namespace Papers.arxiv_2302_07075

open scoped Topology

namespace SecondOrderPlanarSystem

/-! ### Global Initial-Value Uniqueness -/

private lemma isOpen_phaseDomain (sys : SecondOrderPlanarSystem) :
    IsOpen sys.phaseDomain := by
  rw [sys.phaseDomain_def]
  exact sys.domain_open.prod isOpen_univ

private lemma contDiffOn_vectorField (sys : SecondOrderPlanarSystem) :
    ContDiffOn ℝ 1 (fun x : PhaseState ↦ sys.vectorField x) sys.phaseDomain := by
  rw [sys.vectorField_def]
  have hv1 : ContDiffOn ℝ 1 (fun x : PhaseState ↦ x.2.1) sys.phaseDomain :=
    (contDiff_fst.comp contDiff_snd).contDiffOn
  have hv2 : ContDiffOn ℝ 1 (fun x : PhaseState ↦ x.2.2) sys.phaseDomain :=
    (contDiff_snd.comp contDiff_snd).contDiffOn
  have hmaps : Set.MapsTo (fun x : PhaseState ↦ x.1) sys.phaseDomain sys.domain :=
    fun x hx ↦ (sys.mem_phaseDomain_iff x).mp hx
  have hf : ContDiffOn ℝ 1 (fun x : PhaseState ↦ sys.f x.1.1 x.1.2) sys.phaseDomain :=
    sys.f_contDiff.comp contDiff_fst.contDiffOn hmaps
  have hg : ContDiffOn ℝ 1 (fun x : PhaseState ↦ sys.g x.1.1 x.1.2) sys.phaseDomain :=
    sys.g_contDiff.comp contDiff_fst.contDiffOn hmaps
  exact (hv1.prodMk hv2).prodMk (hf.prodMk hg)

private lemma locallyLipschitzOn_vectorField (sys : SecondOrderPlanarSystem) :
    LocallyLipschitzOn sys.phaseDomain (fun x : PhaseState ↦ sys.vectorField x) := by
  intro x hx
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp sys.isOpen_phaseDomain x hx
  have hlipBall :
      LocallyLipschitzOn (Metric.ball x r) (fun y : PhaseState ↦ sys.vectorField y) :=
    (sys.contDiffOn_vectorField.mono hball).locallyLipschitzOn (convex_ball x r)
  obtain ⟨K, U, hU, hlipU⟩ := hlipBall (Metric.mem_ball_self hr)
  rw [nhdsWithin_eq_nhds.mpr (Metric.ball_mem_nhds x hr)] at hU
  exact ⟨K, U, nhdsWithin_le_nhds hU, hlipU⟩

private lemma continuous_stateCurve {sys : SecondOrderPlanarSystem} {z ρ : ℝ → ℝ}
    (h : sys.IsTrajectory z ρ) : Continuous (stateCurve z ρ) := by
  rw [stateCurve_def]
  exact (h.continuous_z.prodMk h.continuous_rho).prodMk
    (h.continuous_deriv_z.prodMk h.continuous_deriv_rho)

private lemma stateCurve_eq {sys : SecondOrderPlanarSystem} {z₁ ρ₁ z₂ ρ₂ : ℝ → ℝ}
    (h₁ : sys.IsTrajectory z₁ ρ₁) (h₂ : sys.IsTrajectory z₂ ρ₂)
    {t₀ : ℝ} (heq₀ : stateCurve z₁ ρ₁ t₀ = stateCurve z₂ ρ₂ t₀) :
    stateCurve z₁ ρ₁ = stateCurve z₂ ρ₂ := by
  let S : Set ℝ := {t : ℝ | stateCurve z₁ ρ₁ t = stateCurve z₂ ρ₂ t}
  have hclosed : IsClosed S :=
    isClosed_eq (continuous_stateCurve h₁) (continuous_stateCurve h₂)
  have hopen : IsOpen S := by
    rw [isOpen_iff_mem_nhds]
    intro t₁ ht₁
    have hx₁ : stateCurve z₁ ρ₁ t₁ ∈ sys.phaseDomain := by
      rw [sys.mem_phaseDomain_iff, stateCurve_apply]
      exact h₁.mem_domain t₁
    obtain ⟨K, U, hU, hlipU⟩ := sys.locallyLipschitzOn_vectorField hx₁
    rw [nhdsWithin_eq_nhds.mpr (sys.isOpen_phaseDomain.mem_nhds hx₁)] at hU
    have hmem₁ : ∀ᶠ t in 𝓝 t₁, stateCurve z₁ ρ₁ t ∈ U :=
      (continuous_stateCurve h₁).continuousAt.tendsto.eventually hU
    have hmem₂ : ∀ᶠ t in 𝓝 t₁, stateCurve z₂ ρ₂ t ∈ U :=
      (continuous_stateCurve h₂).continuousAt.tendsto.eventually (by rw [ht₁] at hU; exact hU)
    exact ODE_solution_unique_of_eventually (K := K)
      (v := fun _ ↦ sys.vectorField) (s := fun _ ↦ U)
      (Filter.Eventually.of_forall fun _ ↦ hlipU)
      (hmem₁.mono fun t ht ↦ ⟨h₁.isIntegralCurve t, ht⟩)
      (hmem₂.mono fun t ht ↦ ⟨h₂.isIntegralCurve t, ht⟩)
      ht₁
  have hclopen : S = ∅ ∨ S = Set.univ := isClopen_iff.mp ⟨hclosed, hopen⟩
  have hne : S.Nonempty := ⟨t₀, heq₀⟩
  have huniv : S = Set.univ := hclopen.resolve_left hne.ne_empty
  funext t
  have ht : t ∈ S := by rw [huniv]; trivial
  exact ht

/-- Global initial-value uniqueness pointwise in time: two trajectories of `sys` sharing the same
position and velocity at `t₀` agree at every `t : ℝ`. -/
theorem ivp_unique_at {sys : SecondOrderPlanarSystem} {z₁ ρ₁ z₂ ρ₂ : ℝ → ℝ}
    (h₁ : sys.IsTrajectory z₁ ρ₁) (h₂ : sys.IsTrajectory z₂ ρ₂)
    {t₀ : ℝ} (hz : z₁ t₀ = z₂ t₀) (hρ : ρ₁ t₀ = ρ₂ t₀)
    (hdz : deriv z₁ t₀ = deriv z₂ t₀) (hdρ : deriv ρ₁ t₀ = deriv ρ₂ t₀) (t : ℝ) :
    z₁ t = z₂ t ∧ ρ₁ t = ρ₂ t := by
  have heq₀ : stateCurve z₁ ρ₁ t₀ = stateCurve z₂ ρ₂ t₀ := by
    simp only [stateCurve_apply, hz, hρ, hdz, hdρ]
  have hcurve := congrFun (stateCurve_eq h₁ h₂ heq₀) t
  simp only [stateCurve_apply, Prod.mk.injEq] at hcurve
  exact hcurve.1

/-- Global initial-value uniqueness: two trajectories of `sys` sharing the same position and
velocity at `t₀` are equal as functions on `ℝ`. -/
theorem ivp_unique {sys : SecondOrderPlanarSystem} {z₁ ρ₁ z₂ ρ₂ : ℝ → ℝ}
    (h₁ : sys.IsTrajectory z₁ ρ₁) (h₂ : sys.IsTrajectory z₂ ρ₂)
    {t₀ : ℝ} (hz : z₁ t₀ = z₂ t₀) (hρ : ρ₁ t₀ = ρ₂ t₀)
    (hdz : deriv z₁ t₀ = deriv z₂ t₀) (hdρ : deriv ρ₁ t₀ = deriv ρ₂ t₀) :
    z₁ = z₂ ∧ ρ₁ = ρ₂ := by
  refine ⟨funext fun t ↦ (ivp_unique_at h₁ h₂ hz hρ hdz hdρ t).1,
    funext fun t ↦ (ivp_unique_at h₁ h₂ hz hρ hdz hdρ t).2⟩

/-! ### Trajectory Symmetries & Time-Reversal of Open Orbits -/

private lemma hasDerivAt_shift {φ φ' : ℝ → ℝ} (hφ : ∀ t : ℝ, HasDerivAt φ (φ' t) t) (c t : ℝ) :
    HasDerivAt (fun s ↦ φ (s + c)) (φ' (t + c)) t := by
  have hd := (hφ (t + c)).comp t ((hasDerivAt_id t).add_const c)
  rw [mul_one] at hd
  exact hd

private lemma hasDerivAt_reflect {φ φ' : ℝ → ℝ} (hφ : ∀ t : ℝ, HasDerivAt φ (φ' t) t)
    (c t : ℝ) : HasDerivAt (fun s ↦ φ (-s + c)) (-φ' (-t + c)) t := by
  have hd := (hφ (-t + c)).comp t ((hasDerivAt_id t).neg.add_const c)
  rw [mul_neg, mul_one] at hd
  exact hd

private lemma IsTrajectory.shift {sys : SecondOrderPlanarSystem} {z ρ : ℝ → ℝ}
    (h : sys.IsTrajectory z ρ) (c : ℝ) :
    sys.IsTrajectory (fun t ↦ z (t + c)) (fun t ↦ ρ (t + c)) := by
  have hz' : ∀ t : ℝ, HasDerivAt (fun s ↦ z (s + c)) (deriv z (t + c)) t :=
    hasDerivAt_shift h.hasDerivAt_z c
  have hρ' : ∀ t : ℝ, HasDerivAt (fun s ↦ ρ (s + c)) (deriv ρ (t + c)) t :=
    hasDerivAt_shift h.hasDerivAt_rho c
  have hdz_eq : deriv (fun s ↦ z (s + c)) = fun s ↦ deriv z (s + c) :=
    funext fun s ↦ (hz' s).deriv
  have hdρ_eq : deriv (fun s ↦ ρ (s + c)) = fun s ↦ deriv ρ (s + c) :=
    funext fun s ↦ (hρ' s).deriv
  refine IsTrajectory.mk (fun t ↦ ?_) (fun t ↦ ?_) (fun t ↦ ?_) (fun t ↦ ?_)
    (fun t ↦ h.mem_domain (t + c))
  · rw [hdz_eq]; exact hz' t
  · rw [hdρ_eq]; exact hρ' t
  · rw [hdz_eq]; exact hasDerivAt_shift h.hasDerivAt_deriv_z c t
  · rw [hdρ_eq]; exact hasDerivAt_shift h.hasDerivAt_deriv_rho c t

private lemma IsTrajectory.reflect {sys : SecondOrderPlanarSystem} {z ρ : ℝ → ℝ}
    (h : sys.IsTrajectory z ρ) (c : ℝ) :
    sys.IsTrajectory (fun t ↦ z (-t + c)) (fun t ↦ ρ (-t + c)) := by
  have hz' : ∀ t : ℝ, HasDerivAt (fun s ↦ z (-s + c)) (-deriv z (-t + c)) t :=
    hasDerivAt_reflect h.hasDerivAt_z c
  have hρ' : ∀ t : ℝ, HasDerivAt (fun s ↦ ρ (-s + c)) (-deriv ρ (-t + c)) t :=
    hasDerivAt_reflect h.hasDerivAt_rho c
  have hdz_eq : deriv (fun s ↦ z (-s + c)) = fun s ↦ -deriv z (-s + c) :=
    funext fun s ↦ (hz' s).deriv
  have hdρ_eq : deriv (fun s ↦ ρ (-s + c)) = fun s ↦ -deriv ρ (-s + c) :=
    funext fun s ↦ (hρ' s).deriv
  refine IsTrajectory.mk (fun t ↦ ?_) (fun t ↦ ?_) (fun t ↦ ?_) (fun t ↦ ?_)
    (fun t ↦ h.mem_domain (-t + c))
  · rw [hdz_eq]; exact hz' t
  · rw [hdρ_eq]; exact hρ' t
  · rw [hdz_eq]
    have hd := (hasDerivAt_reflect h.hasDerivAt_deriv_z c t).neg
    rw [neg_neg] at hd
    exact hd
  · rw [hdρ_eq]
    have hd := (hasDerivAt_reflect h.hasDerivAt_deriv_rho c t).neg
    rw [neg_neg] at hd
    exact hd

private lemma IsTrajectory.neg_z {sys : SecondOrderPlanarSystem} {z ρ : ℝ → ℝ}
    (h : sys.IsTrajectory z ρ) :
    sys.IsTrajectory (fun t ↦ -z t) ρ := by
  have hz' : ∀ t : ℝ, HasDerivAt (fun s ↦ -z s) (-deriv z t) t :=
    fun t ↦ (h.hasDerivAt_z t).neg
  have hdz_eq : deriv (fun s ↦ -z s) = fun s ↦ -deriv z s :=
    funext fun s ↦ (hz' s).deriv
  refine IsTrajectory.mk (fun t ↦ ?_) h.hasDerivAt_rho (fun t ↦ ?_) (fun t ↦ ?_)
    (fun t ↦ sys.domain_symm (h.mem_domain t))
  · rw [hdz_eq]; exact hz' t
  · rw [hdz_eq, sys.f_odd (h.mem_domain t)]
    exact (h.hasDerivAt_deriv_z t).neg
  · rw [sys.g_even (h.mem_domain t)]
    exact h.hasDerivAt_deriv_rho t

/-- Time reflection of a trajectory around any static point `t₀` where
`\dot{z}(t₀) = \dot{\rho}(t₀) = 0` yields another trajectory with the same state at `t₀`. -/
theorem IsOpenOrbit.reflect_trajectory {sys : SecondOrderPlanarSystem} {z ρ : ℝ → ℝ}
    (h : sys.IsTrajectory z ρ) {t₀ : ℝ} (hdz : deriv z t₀ = 0) (hdρ : deriv ρ t₀ = 0) :
    sys.IsTrajectory (fun t ↦ z (-t + 2 * t₀)) (fun t ↦ ρ (-t + 2 * t₀)) ∧
      z (-t₀ + 2 * t₀) = z t₀ ∧ ρ (-t₀ + 2 * t₀) = ρ t₀ ∧
      deriv (fun t ↦ z (-t + 2 * t₀)) t₀ = deriv z t₀ ∧
      deriv (fun t ↦ ρ (-t + 2 * t₀)) t₀ = deriv ρ t₀ := by
  have ht₀ : -t₀ + 2 * t₀ = t₀ := by ring
  have hdz' : deriv (fun t ↦ z (-t + 2 * t₀)) t₀ = -deriv z (-t₀ + 2 * t₀) :=
    (hasDerivAt_reflect h.hasDerivAt_z (2 * t₀) t₀).deriv
  have hdρ' : deriv (fun t ↦ ρ (-t + 2 * t₀)) t₀ = -deriv ρ (-t₀ + 2 * t₀) :=
    (hasDerivAt_reflect h.hasDerivAt_rho (2 * t₀) t₀).deriv
  refine ⟨h.reflect (2 * t₀), by rw [ht₀], by rw [ht₀], ?_, ?_⟩
  · rw [hdz', ht₀, hdz, neg_zero]
  · rw [hdρ', ht₀, hdρ, neg_zero]

private lemma IsTrajectory.reflect_eq_of_static {sys : SecondOrderPlanarSystem} {z ρ : ℝ → ℝ}
    (h : sys.IsTrajectory z ρ) {t₀ : ℝ} (hdz : deriv z t₀ = 0) (hdρ : deriv ρ t₀ = 0) (t : ℝ) :
    z (-t + 2 * t₀) = z t ∧ ρ (-t + 2 * t₀) = ρ t := by
  obtain ⟨hrefl, hz0, hρ0, hdz0, hdρ0⟩ := IsOpenOrbit.reflect_trajectory h hdz hdρ
  exact ivp_unique_at hrefl h hz0 hρ0 hdz0 hdρ0 t

/-- For an open orbit starting from rest at `t = 0`, `z` is an even function of time:
`z(-t) = z(t)`. -/
theorem IsOpenOrbit.even_z {sys : SecondOrderPlanarSystem} {z ρ : ℝ → ℝ}
    (h : sys.IsOpenOrbit z ρ) (t : ℝ) : z (-t) = z t := by
  have heq := (h.isTrajectory.reflect_eq_of_static h.deriv_z_zero h.deriv_rho_zero t).1
  simpa using heq

/-- For an open orbit starting from rest at `t = 0`, `\rho` is an even function of time:
`\rho(-t) = \rho(t)`. -/
theorem IsOpenOrbit.even_rho {sys : SecondOrderPlanarSystem} {z ρ : ℝ → ℝ}
    (h : sys.IsOpenOrbit z ρ) (t : ℝ) : ρ (-t) = ρ t := by
  have heq := (h.isTrajectory.reflect_eq_of_static h.deriv_z_zero h.deriv_rho_zero t).2
  simpa using heq

/-- For an open orbit starting from rest at `t = 0`, `\dot{z}` is an odd function of time:
`\dot{z}(-t) = -\dot{z}(t)`. -/
theorem IsOpenOrbit.odd_deriv_z {sys : SecondOrderPlanarSystem} {z ρ : ℝ → ℝ}
    (h : sys.IsOpenOrbit z ρ) (t : ℝ) : deriv z (-t) = -deriv z t := by
  have hfun : (fun s ↦ z (-s)) = z := funext h.even_z
  have hderiv : deriv (fun s ↦ z (-s)) t = -deriv z (-t) := by
    simpa using (hasDerivAt_reflect h.isTrajectory.hasDerivAt_z 0 t).deriv
  rw [hfun] at hderiv
  linarith

/-- For an open orbit starting from rest at `t = 0`, `\dot{\rho}` is an odd function of time:
`\dot{\rho}(-t) = -\dot{\rho}(t)`. -/
theorem IsOpenOrbit.odd_deriv_rho {sys : SecondOrderPlanarSystem} {z ρ : ℝ → ℝ}
    (h : sys.IsOpenOrbit z ρ) (t : ℝ) : deriv ρ (-t) = -deriv ρ t := by
  have hfun : (fun s ↦ ρ (-s)) = ρ := funext h.even_rho
  have hderiv : deriv (fun s ↦ ρ (-s)) t = -deriv ρ (-t) := by
    simpa using (hasDerivAt_reflect h.isTrajectory.hasDerivAt_rho 0 t).deriv
  rw [hfun] at hderiv
  linarith

/-! ### Open Periodic Orbits: Half-Period Static Point & Uniqueness in `(0, T)` -/

private lemma periodic_deriv_of_hasDerivAt {φ : ℝ → ℝ}
    (hφ : ∀ t : ℝ, HasDerivAt φ (deriv φ t) t) {T : ℝ}
    (hper : Function.Periodic φ T) (t : ℝ) :
    deriv φ (t + T) = deriv φ t := by
  have hderiv : deriv (fun s ↦ φ (s + T)) t = deriv φ (t + T) :=
    (hasDerivAt_shift hφ T t).deriv
  rw [hper.funext] at hderiv
  exact hderiv.symm

/-- For an open periodic orbit of minimum positive period `T`, the vertical velocity vanishes at
the half-period: `\dot{z}(T / 2) = 0`. -/
theorem IsOpenPeriodicOrbit.deriv_z_half_period {sys : SecondOrderPlanarSystem}
    {z ρ : ℝ → ℝ} {T : ℝ} (h : sys.IsOpenPeriodicOrbit z ρ T) :
    deriv z (T / 2) = 0 := by
  have hper := periodic_deriv_of_hasDerivAt h.isOpenOrbit.isTrajectory.hasDerivAt_z
    h.isMinPosPeriod.periodic_z (-(T / 2))
  have ht : -(T / 2) + T = T / 2 := by ring
  rw [ht, h.isOpenOrbit.odd_deriv_z (T / 2)] at hper
  linarith

/-- For an open periodic orbit of minimum positive period `T`, the radial velocity vanishes at
the half-period: `\dot{\rho}(T / 2) = 0`. -/
theorem IsOpenPeriodicOrbit.deriv_rho_half_period {sys : SecondOrderPlanarSystem}
    {z ρ : ℝ → ℝ} {T : ℝ} (h : sys.IsOpenPeriodicOrbit z ρ T) :
    deriv ρ (T / 2) = 0 := by
  have hper := periodic_deriv_of_hasDerivAt h.isOpenOrbit.isTrajectory.hasDerivAt_rho
    h.isMinPosPeriod.periodic_rho (-(T / 2))
  have ht : -(T / 2) + T = T / 2 := by ring
  rw [ht, h.isOpenOrbit.odd_deriv_rho (T / 2)] at hper
  linarith

/-- The half-period turning point `(z(T / 2), \rho(T / 2))` of an open periodic orbit is
distinct from the initial position `(z(0), \rho(0))`. -/
theorem IsOpenPeriodicOrbit.half_period_point_ne_initial {sys : SecondOrderPlanarSystem}
    {z ρ : ℝ → ℝ} {T : ℝ} (h : sys.IsOpenPeriodicOrbit z ρ T) :
    (z (T / 2), ρ (T / 2)) ≠ (z 0, ρ 0) := by
  intro heq
  obtain ⟨hz0, hρ0⟩ := Prod.mk.inj heq
  have ho := h.isOpenOrbit
  have htraj' := ho.isTrajectory.shift (T / 2)
  have hdz0 : deriv (fun t ↦ z (t + T / 2)) 0 = deriv z 0 := by
    rw [(hasDerivAt_shift ho.isTrajectory.hasDerivAt_z (T / 2) 0).deriv, zero_add,
      h.deriv_z_half_period, ho.deriv_z_zero]
  have hdρ0 : deriv (fun t ↦ ρ (t + T / 2)) 0 = deriv ρ 0 := by
    rw [(hasDerivAt_shift ho.isTrajectory.hasDerivAt_rho (T / 2) 0).deriv, zero_add,
      h.deriv_rho_half_period, ho.deriv_rho_zero]
  obtain ⟨hz_eq, hρ_eq⟩ := ivp_unique htraj' ho.isTrajectory
    (by simpa using hz0) (by simpa using hρ0) hdz0 hdρ0
  have hz_per : Function.Periodic z (T / 2) := fun t ↦ congrFun hz_eq t
  have hρ_per : Function.Periodic ρ (T / 2) := fun t ↦ congrFun hρ_eq t
  have hpos : 0 < T := h.isMinPosPeriod.pos
  have hle := h.isMinPosPeriod.min_le (by linarith) hz_per hρ_per
  linarith

/-- Within the open period interval `(0, T)`, `t = T / 2` is the unique time at which both
velocity components `\dot{z}(t)` and `\dot{\rho}(t)` vanish simultaneously. -/
theorem IsOpenPeriodicOrbit.unique_interior_static_point {sys : SecondOrderPlanarSystem}
    {z ρ : ℝ → ℝ} {T : ℝ} (h : sys.IsOpenPeriodicOrbit z ρ T)
    {t₁ : ℝ} (ht₁ : t₁ ∈ Set.Ioo 0 T) :
    (deriv z t₁ = 0 ∧ deriv ρ t₁ = 0) ↔ t₁ = T / 2 := by
  constructor
  · rintro ⟨hdz₁, hdρ₁⟩
    have ho := h.isOpenOrbit
    have hmin := h.isMinPosPeriod
    have hrefl := ho.isTrajectory.reflect_eq_of_static hdz₁ hdρ₁
    have hz_per : Function.Periodic z (2 * t₁) := fun t ↦ by
      have h1 := (hrefl (t + 2 * t₁)).1
      have h2 : -(t + 2 * t₁) + 2 * t₁ = -t := by ring
      rw [h2, ho.even_z] at h1
      exact h1.symm
    have hρ_per : Function.Periodic ρ (2 * t₁) := fun t ↦ by
      have h1 := (hrefl (t + 2 * t₁)).2
      have h2 : -(t + 2 * t₁) + 2 * t₁ = -t := by ring
      rw [h2, ho.even_rho] at h1
      exact h1.symm
    rcases lt_trichotomy t₁ (T / 2) with hlt | heq | hgt
    · have hle := hmin.min_le (by linarith [ht₁.1]) hz_per hρ_per
      linarith
    · exact heq
    · have hz_per' : Function.Periodic z (2 * t₁ - T) := hz_per.sub_period hmin.periodic_z
      have hρ_per' : Function.Periodic ρ (2 * t₁ - T) := hρ_per.sub_period hmin.periodic_rho
      have hle := hmin.min_le (by linarith) hz_per' hρ_per'
      linarith [ht₁.2]
  · rintro rfl
    exact ⟨h.deriv_z_half_period, h.deriv_rho_half_period⟩

/-! ### Symmetric Open Periodic Orbits: Half-Period Reflection & Quarter-Period Crossing -/

private lemma IsSymmetricOpenPeriodicOrbit.half_period_shift_eq
    {sys : SecondOrderPlanarSystem} {z ρ : ℝ → ℝ} {T : ℝ}
    (h : sys.IsSymmetricOpenPeriodicOrbit z ρ T) (s : ℝ) :
    -z (s + T / 2) = z s ∧ ρ (s + T / 2) = ρ s := by
  have hop := h.isOpenPeriodicOrbit
  have ho := hop.isOpenOrbit
  have htraj' := (ho.isTrajectory.shift (T / 2)).neg_z
  have hdz_shift : deriv (fun t ↦ -z (t + T / 2)) 0 = deriv z 0 := by
    have hd1 : deriv (fun t ↦ -z (t + T / 2)) 0 = -deriv z (0 + T / 2) :=
      (hasDerivAt_shift ho.isTrajectory.hasDerivAt_z (T / 2) 0).neg.deriv
    rw [hd1, zero_add, hop.deriv_z_half_period, ho.deriv_z_zero, neg_zero]
  have hdρ_shift : deriv (fun t ↦ ρ (t + T / 2)) 0 = deriv ρ 0 := by
    have hd2 : deriv (fun t ↦ ρ (t + T / 2)) 0 = deriv ρ (0 + T / 2) :=
      (hasDerivAt_shift ho.isTrajectory.hasDerivAt_rho (T / 2) 0).deriv
    rw [hd2, zero_add, hop.deriv_rho_half_period, ho.deriv_rho_zero]
  exact ivp_unique_at htraj' ho.isTrajectory
    (by simpa using h.z_zero_eq_neg_half.symm)
    (by simpa using h.rho_zero_eq_half.symm)
    hdz_shift hdρ_shift s

/-- For a symmetric open periodic orbit of period `T`, `z` changes sign under a half-period shift:
`z(t) = -z(t - T / 2)`. -/
theorem IsSymmetricOpenPeriodicOrbit.half_period_anti_z {sys : SecondOrderPlanarSystem}
    {z ρ : ℝ → ℝ} {T : ℝ} (h : sys.IsSymmetricOpenPeriodicOrbit z ρ T) (t : ℝ) :
    z t = -z (t - T / 2) := by
  have hs := (h.half_period_shift_eq (t - T / 2)).1
  have ht : t - T / 2 + T / 2 = t := by ring
  rw [ht] at hs
  linarith

/-- For a symmetric open periodic orbit of period `T`, `\rho` is invariant under a half-period
shift: `\rho(t) = \rho(t - T / 2)`. -/
theorem IsSymmetricOpenPeriodicOrbit.half_period_symm_rho {sys : SecondOrderPlanarSystem}
    {z ρ : ℝ → ℝ} {T : ℝ} (h : sys.IsSymmetricOpenPeriodicOrbit z ρ T) (t : ℝ) :
    ρ t = ρ (t - T / 2) := by
  have hs := (h.half_period_shift_eq (t - T / 2)).2
  have ht : t - T / 2 + T / 2 = t := by ring
  rw [ht] at hs
  exact hs

/-- For a symmetric open periodic orbit of period `T`, `\dot{\rho}` is invariant under a
half-period shift: `\dot{\rho}(t) = \dot{\rho}(t - T / 2)`. -/
theorem IsSymmetricOpenPeriodicOrbit.half_period_symm_deriv_rho
    {sys : SecondOrderPlanarSystem} {z ρ : ℝ → ℝ} {T : ℝ}
    (h : sys.IsSymmetricOpenPeriodicOrbit z ρ T) (t : ℝ) :
    deriv ρ t = deriv ρ (t - T / 2) := by
  have hfun : (fun s ↦ ρ (s - T / 2)) = ρ := funext fun s ↦ (h.half_period_symm_rho s).symm
  have hd : deriv (fun s ↦ ρ (s - T / 2)) t = deriv ρ (t - T / 2) := by
    simpa [sub_eq_add_neg] using
      (hasDerivAt_shift h.isOpenPeriodicOrbit.isOpenOrbit.isTrajectory.hasDerivAt_rho
        (-(T / 2)) t).deriv
  rw [hfun] at hd
  exact hd

/-- At the quarter-period `t = T / 4`, a symmetric open periodic orbit crosses the equatorial
plane `z = 0`. -/
theorem IsSymmetricOpenPeriodicOrbit.z_quarter_period {sys : SecondOrderPlanarSystem}
    {z ρ : ℝ → ℝ} {T : ℝ} (h : sys.IsSymmetricOpenPeriodicOrbit z ρ T) :
    z (T / 4) = 0 := by
  have h1 := h.half_period_anti_z (T / 4)
  have h2 : T / 4 - T / 2 = -(T / 4) := by ring
  rw [h2, h.isOpenPeriodicOrbit.isOpenOrbit.even_z] at h1
  linarith

/-- At the quarter-period `t = T / 4`, a symmetric open periodic orbit crosses `z = 0`
perpendicularly with `\dot{\rho}(T / 4) = 0`. -/
theorem IsSymmetricOpenPeriodicOrbit.deriv_rho_quarter_period
    {sys : SecondOrderPlanarSystem} {z ρ : ℝ → ℝ} {T : ℝ}
    (h : sys.IsSymmetricOpenPeriodicOrbit z ρ T) :
    deriv ρ (T / 4) = 0 := by
  have h1 := h.half_period_symm_deriv_rho (T / 4)
  have h2 : T / 4 - T / 2 = -(T / 4) := by ring
  rw [h2, h.isOpenPeriodicOrbit.isOpenOrbit.odd_deriv_rho] at h1
  linarith

/-- At `t = 3T / 4`, a symmetric open periodic orbit again crosses the equatorial plane `z = 0`. -/
theorem IsSymmetricOpenPeriodicOrbit.z_three_quarters_period
    {sys : SecondOrderPlanarSystem} {z ρ : ℝ → ℝ} {T : ℝ}
    (h : sys.IsSymmetricOpenPeriodicOrbit z ρ T) :
    z (3 * T / 4) = 0 := by
  have h1 := h.half_period_anti_z (3 * T / 4)
  have h2 : 3 * T / 4 - T / 2 = T / 4 := by ring
  rw [h2, h.z_quarter_period, neg_zero] at h1
  exact h1

/-- At `t = 3T / 4`, a symmetric open periodic orbit again crosses `z = 0` perpendicularly with
`\dot{\rho}(3T / 4) = 0`. -/
theorem IsSymmetricOpenPeriodicOrbit.deriv_rho_three_quarters_period
    {sys : SecondOrderPlanarSystem} {z ρ : ℝ → ℝ} {T : ℝ}
    (h : sys.IsSymmetricOpenPeriodicOrbit z ρ T) :
    deriv ρ (3 * T / 4) = 0 := by
  have h1 := h.half_period_symm_deriv_rho (3 * T / 4)
  have h2 : 3 * T / 4 - T / 2 = T / 4 := by ring
  rw [h2, h.deriv_rho_quarter_period] at h1
  exact h1

/-- The radial coordinate of a symmetric open periodic orbit agrees at `t = 3T / 4` and
`t = T / 4`: `\rho(3T / 4) = \rho(T / 4)`. -/
theorem IsSymmetricOpenPeriodicOrbit.rho_three_quarters_eq_quarter
    {sys : SecondOrderPlanarSystem} {z ρ : ℝ → ℝ} {T : ℝ}
    (h : sys.IsSymmetricOpenPeriodicOrbit z ρ T) :
    ρ (3 * T / 4) = ρ (T / 4) := by
  have h1 := h.half_period_symm_rho (3 * T / 4)
  have h2 : 3 * T / 4 - T / 2 = T / 4 := by ring
  rw [h2] at h1
  exact h1

private lemma IsOpenOrbit.perp_reflect_eq {sys : SecondOrderPlanarSystem} {z ρ : ℝ → ℝ}
    (h : sys.IsOpenOrbit z ρ) {t₁ : ℝ} (hz₁ : z t₁ = 0) (hdρ₁ : deriv ρ t₁ = 0) (t : ℝ) :
    z t = -z (t - 2 * t₁) ∧ ρ t = ρ (t - 2 * t₁) := by
  have htraj' := (h.isTrajectory.reflect (2 * t₁)).neg_z
  have ht₁ : -t₁ + 2 * t₁ = t₁ := by ring
  have hdz' : deriv (fun s ↦ -z (-s + 2 * t₁)) t₁ = deriv z t₁ := by
    have hd1 : deriv (fun s ↦ -z (-s + 2 * t₁)) t₁ = - -deriv z (-t₁ + 2 * t₁) :=
      (hasDerivAt_reflect h.isTrajectory.hasDerivAt_z (2 * t₁) t₁).neg.deriv
    rw [hd1, ht₁, neg_neg]
  have hdρ' : deriv (fun s ↦ ρ (-s + 2 * t₁)) t₁ = deriv ρ t₁ := by
    have hd2 : deriv (fun s ↦ ρ (-s + 2 * t₁)) t₁ = -deriv ρ (-t₁ + 2 * t₁) :=
      (hasDerivAt_reflect h.isTrajectory.hasDerivAt_rho (2 * t₁) t₁).deriv
    rw [hd2, ht₁, hdρ₁, neg_zero]
  obtain ⟨hz_eq, hρ_eq⟩ := ivp_unique_at htraj' h.isTrajectory
    (by rw [ht₁, hz₁, neg_zero])
    (by rw [ht₁])
    hdz' hdρ' t
  have hneg : -(t - 2 * t₁) = -t + 2 * t₁ := by ring
  refine ⟨?_, ?_⟩
  · rw [← h.even_z (t - 2 * t₁), hneg]
    exact hz_eq.symm
  · rw [← h.even_rho (t - 2 * t₁), hneg]
    exact hρ_eq.symm

/-- Within the half-period interval `[0, T / 2)`, `t = T / 4` is the unique time at which a
symmetric open periodic orbit crosses `z = 0` perpendicularly with `\dot{\rho}(t) = 0`. -/
theorem IsSymmetricOpenPeriodicOrbit.unique_perp_crossing_half
    {sys : SecondOrderPlanarSystem} {z ρ : ℝ → ℝ} {T : ℝ}
    (h : sys.IsSymmetricOpenPeriodicOrbit z ρ T)
    {t₁ : ℝ} (ht₁ : t₁ ∈ Set.Ico 0 (T / 2)) :
    (z t₁ = 0 ∧ deriv ρ t₁ = 0) ↔ t₁ = T / 4 := by
  constructor
  · rintro ⟨hz₁, hdρ₁⟩
    have hop := h.isOpenPeriodicOrbit
    have ho := hop.isOpenOrbit
    have hmin := hop.isMinPosPeriod
    have hrefl := ho.perp_reflect_eq hz₁ hdρ₁
    rcases lt_trichotomy t₁ (T / 4) with hlt | heq | hgt
    · have hz_per : Function.Periodic z (T / 2 - 2 * t₁) := fun t ↦ by
        have h1 : t + (T / 2 - 2 * t₁) = (t + T / 2) - 2 * t₁ := by ring
        have h2 : (t + T / 2) - T / 2 = t := by ring
        rw [h1]
        have h3 := (hrefl (t + T / 2)).1
        have h4 := h.half_period_anti_z (t + T / 2)
        rw [h2] at h4
        linarith
      have hρ_per : Function.Periodic ρ (T / 2 - 2 * t₁) := fun t ↦ by
        have h1 : t + (T / 2 - 2 * t₁) = (t + T / 2) - 2 * t₁ := by ring
        have h2 : (t + T / 2) - T / 2 = t := by ring
        rw [h1]
        have h3 := (hrefl (t + T / 2)).2
        have h4 := h.half_period_symm_rho (t + T / 2)
        rw [h2] at h4
        linarith
      have hpos : 0 < T := hmin.pos
      have hle := hmin.min_le (by linarith [ht₁.1]) hz_per hρ_per
      linarith [ht₁.1]
    · exact heq
    · have hz_per : Function.Periodic z (2 * t₁ - T / 2) := fun t ↦ by
        have h1 : t + (2 * t₁ - T / 2) = (t + 2 * t₁) - T / 2 := by ring
        have h2 : (t + 2 * t₁) - 2 * t₁ = t := by ring
        rw [h1]
        have h3 := h.half_period_anti_z (t + 2 * t₁)
        have h4 := (hrefl (t + 2 * t₁)).1
        rw [h2] at h4
        linarith
      have hρ_per : Function.Periodic ρ (2 * t₁ - T / 2) := fun t ↦ by
        have h1 : t + (2 * t₁ - T / 2) = (t + 2 * t₁) - T / 2 := by ring
        have h2 : (t + 2 * t₁) - 2 * t₁ = t := by ring
        rw [h1]
        have h3 := h.half_period_symm_rho (t + 2 * t₁)
        have h4 := (hrefl (t + 2 * t₁)).2
        rw [h2] at h4
        linarith
      have hpos : 0 < T := hmin.pos
      have hle := hmin.min_le (by linarith) hz_per hρ_per
      linarith [ht₁.2]
  · rintro rfl
    exact ⟨h.z_quarter_period, h.deriv_rho_quarter_period⟩

/-! ### Converse: Perpendicular Equatorial Crossing Implies Symmetric Periodic Orbit -/

/-- Converse symmetry and periodicity: any open orbit crossing `z = 0` perpendicularly at
`t₁ > 0` (`z(t₁) = 0`, `\dot{\rho}(t₁) = 0`) satisfies `z(t) = -z(t - 2t₁)` and
`\rho(t) = \rho(t - 2t₁)` for all `t`, and is symmetric periodic with positive period `4t₁`. -/
theorem IsOpenOrbit.symmetric_periodic_of_perp_crossing {sys : SecondOrderPlanarSystem}
    {z ρ : ℝ → ℝ} (h : sys.IsOpenOrbit z ρ) {t₁ : ℝ} (ht₁ : 0 < t₁)
    (hz₁ : z t₁ = 0) (hdρ₁ : deriv ρ t₁ = 0) :
    (∀ t : ℝ, z t = -z (t - 2 * t₁)) ∧ (∀ t : ℝ, ρ t = ρ (t - 2 * t₁)) ∧
      Function.Periodic z (4 * t₁) ∧ Function.Periodic ρ (4 * t₁) ∧
      0 < 4 * t₁ ∧ z 0 = -z ((4 * t₁) / 2) ∧ ρ 0 = ρ ((4 * t₁) / 2) := by
  have hrefl := h.perp_reflect_eq hz₁ hdρ₁
  have hz_anti : ∀ t : ℝ, z t = -z (t - 2 * t₁) := fun t ↦ (hrefl t).1
  have hρ_symm : ∀ t : ℝ, ρ t = ρ (t - 2 * t₁) := fun t ↦ (hrefl t).2
  have hz_per : Function.Periodic z (4 * t₁) := fun t ↦ by
    have h1 := hz_anti (t + 4 * t₁)
    have h2 := hz_anti (t + 2 * t₁)
    have h3 : t + 4 * t₁ - 2 * t₁ = t + 2 * t₁ := by ring
    have h4 : t + 2 * t₁ - 2 * t₁ = t := by ring
    rw [h3] at h1
    rw [h4] at h2
    linarith
  have hρ_per : Function.Periodic ρ (4 * t₁) := fun t ↦ by
    have h1 := hρ_symm (t + 4 * t₁)
    have h2 := hρ_symm (t + 2 * t₁)
    have h3 : t + 4 * t₁ - 2 * t₁ = t + 2 * t₁ := by ring
    have h4 : t + 2 * t₁ - 2 * t₁ = t := by ring
    rw [h3] at h1
    rw [h4] at h2
    linarith
  have hhalf : (4 * t₁) / 2 = 2 * t₁ := by ring
  have hz0 : z 0 = -z ((4 * t₁) / 2) := by
    have h1 := hz_anti 0
    rw [zero_sub, h.even_z (2 * t₁), ← hhalf] at h1
    exact h1
  have hρ0 : ρ 0 = ρ ((4 * t₁) / 2) := by
    have h1 := hρ_symm 0
    rw [zero_sub, h.even_rho (2 * t₁), ← hhalf] at h1
    exact h1
  exact ⟨hz_anti, hρ_symm, hz_per, hρ_per, by linarith, hz0, hρ0⟩

private lemma periodic_sInf {φ : ℝ → ℝ} (hφ : Continuous φ) {P : Set ℝ}
    (hP_ne : P.Nonempty) (hP_bdd : BddBelow P)
    (hP_per : ∀ p ∈ P, Function.Periodic φ p) :
    Function.Periodic φ (sInf P) := by
  intro t
  have hseq : ∀ n : ℕ, ∃ p ∈ P, sInf P ≤ p ∧ p < sInf P + 1 / ((n : ℝ) + 1) := by
    intro n
    have hpos : 0 < 1 / ((n : ℝ) + 1) := by positivity
    have hlt : sInf P < sInf P + 1 / ((n : ℝ) + 1) := lt_add_of_pos_right _ hpos
    obtain ⟨p, hpP, hp_lt⟩ := exists_lt_of_csInf_lt hP_ne hlt
    exact ⟨p, hpP, csInf_le hP_bdd hpP, hp_lt⟩
  choose p hpP hp_ge hp_lt using hseq
  have hlim :
      Filter.Tendsto (fun n : ℕ ↦ sInf P + 1 / ((n : ℝ) + 1)) Filter.atTop (nhds (sInf P)) := by
    have h0 : Filter.Tendsto (fun n : ℕ ↦ sInf P + 1 / ((n : ℝ) + 1))
        Filter.atTop (nhds (sInf P + 0)) :=
      tendsto_const_nhds.add tendsto_one_div_add_atTop_nhds_zero_nat
    rwa [add_zero] at h0
  have hp_tendsto : Filter.Tendsto p Filter.atTop (nhds (sInf P)) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim hp_ge
      (fun n ↦ le_of_lt (hp_lt n))
  have hφ_tendsto :
      Filter.Tendsto (fun n ↦ φ (t + p n)) Filter.atTop (nhds (φ (t + sInf P))) :=
    hφ.continuousAt.tendsto.comp (tendsto_const_nhds.add hp_tendsto)
  have hφ_const : (fun n ↦ φ (t + p n)) = fun _ ↦ φ t :=
    funext fun n ↦ hP_per (p n) (hpP n) t
  rw [hφ_const] at hφ_tendsto
  exact tendsto_nhds_unique hφ_tendsto tendsto_const_nhds

/-- Existence of a minimum positive period for a nontrivial open orbit with a perpendicular
equatorial crossing: if `z(0) ≠ 0` and `z(t₁) = 0`, `\dot{\rho}(t₁) = 0` for some `t₁ > 0`,
then `(z, \rho)` is a symmetric open periodic orbit with minimum positive period `T > 0`. -/
theorem IsOpenOrbit.symmetric_min_periodic_of_perp_crossing
    {sys : SecondOrderPlanarSystem} {z ρ : ℝ → ℝ} (h : sys.IsOpenOrbit z ρ)
    {t₁ : ℝ} (ht₁ : 0 < t₁) (hz₁ : z t₁ = 0) (hdρ₁ : deriv ρ t₁ = 0) (hz₀ : z 0 ≠ 0) :
    ∃ T : ℝ, 0 < T ∧ sys.IsSymmetricOpenPeriodicOrbit z ρ T := by
  obtain ⟨hz_anti2, hρ_symm2, hz_per4, hρ_per4, hpos4, _, _⟩ :=
    h.symmetric_periodic_of_perp_crossing ht₁ hz₁ hdρ₁
  let P : Set ℝ := {T' : ℝ | 0 < T' ∧ Function.Periodic z T' ∧ Function.Periodic ρ T'}
  have hP_ne : P.Nonempty := ⟨4 * t₁, hpos4, hz_per4, hρ_per4⟩
  have hP_bdd : BddBelow P := ⟨0, fun _ hT' ↦ le_of_lt hT'.1⟩
  let T : ℝ := sInf P
  have hT_nonneg : 0 ≤ T := le_csInf hP_ne fun _ hT' ↦ le_of_lt hT'.1
  have hT_pos : 0 < T := by
    by_contra hT_le
    have hT_zero : T = 0 := le_antisymm (not_lt.mp hT_le) hT_nonneg
    have hz_eq0 : z t₁ = z 0 := by
      refine eq_of_forall_dist_le fun δ hδ ↦ ?_
      obtain ⟨η, hη, hcont⟩ :=
        Metric.continuousAt_iff.mp h.isTrajectory.continuous_z.continuousAt δ hδ
      have hsInf_lt : sInf P < η := by
        change T < η
        rw [hT_zero]
        exact hη
      obtain ⟨p, hpP, hp_lt⟩ := exists_lt_of_csInf_lt hP_ne hsInf_lt
      let k : ℤ := ⌊t₁ / p⌋
      let y : ℝ := t₁ - (k : ℝ) * p
      have hy_nonneg : 0 ≤ y := by
        have hk : (k : ℝ) ≤ t₁ / p := Int.floor_le (t₁ / p)
        have hkp : (k : ℝ) * p ≤ t₁ := (le_div_iff₀ hpP.1).mp hk
        dsimp only [y]
        linarith
      have hy_lt : y < η := by
        have hk : t₁ / p < (k : ℝ) + 1 := Int.lt_floor_add_one (t₁ / p)
        have hkp : t₁ < ((k : ℝ) + 1) * p := (div_lt_iff₀ hpP.1).mp hk
        dsimp only [y]
        linarith
      have hy_dist : dist y 0 < η := by
        rw [Real.dist_eq, sub_zero, abs_of_nonneg hy_nonneg]
        exact hy_lt
      have hzy : z y = z t₁ := by
        have hper_k := hpP.2.1.int_mul k y
        have hsum : y + (k : ℝ) * p = t₁ := by dsimp only [y]; ring
        rw [hsum] at hper_k
        exact hper_k.symm
      rw [← hzy]
      exact le_of_lt (hcont hy_dist)
    exact hz₀ (hz₁ ▸ hz_eq0.symm)
  have hz_perT : Function.Periodic z T :=
    periodic_sInf h.isTrajectory.continuous_z hP_ne hP_bdd fun _ hp ↦ hp.2.1
  have hρ_perT : Function.Periodic ρ T :=
    periodic_sInf h.isTrajectory.continuous_rho hP_ne hP_bdd fun _ hp ↦ hp.2.2
  have hmin : IsMinPosPeriod z ρ T :=
    (isMinPosPeriod_iff z ρ T).mpr
      ⟨hT_pos, hz_perT, hρ_perT, fun T' hT' hz' hρ' ↦ csInf_le hP_bdd ⟨hT', hz', hρ'⟩⟩
  let k : ℤ := ⌊(4 * t₁) / T⌋
  let r : ℝ := 4 * t₁ - (k : ℝ) * T
  have hr_nonneg : 0 ≤ r := by
    have hk : (k : ℝ) ≤ (4 * t₁) / T := Int.floor_le ((4 * t₁) / T)
    have hkT : (k : ℝ) * T ≤ 4 * t₁ := (le_div_iff₀ hT_pos).mp hk
    dsimp only [r]
    linarith
  have hr_lt : r < T := by
    have hk : (4 * t₁) / T < (k : ℝ) + 1 := Int.lt_floor_add_one ((4 * t₁) / T)
    have hkT : 4 * t₁ < ((k : ℝ) + 1) * T := (div_lt_iff₀ hT_pos).mp hk
    dsimp only [r]
    linarith
  have hr_zero : r = 0 := by
    by_contra hr_ne
    have hr_pos : 0 < r := lt_of_le_of_ne hr_nonneg (Ne.symm hr_ne)
    have hz_per_r : Function.Periodic z r := hz_per4.sub_period (hz_perT.int_mul k)
    have hρ_per_r : Function.Periodic ρ r := hρ_per4.sub_period (hρ_perT.int_mul k)
    have hle := hmin.min_le hr_pos hz_per_r hρ_per_r
    linarith
  have h4t₁_eq : 4 * t₁ = (k : ℝ) * T := sub_eq_zero.mp hr_zero
  rcases Int.even_or_odd k with ⟨q, hq⟩ | ⟨q, hq⟩
  · have h2t₁ : 2 * t₁ = (q : ℝ) * T := by
      have hkq : (k : ℝ) = (q : ℝ) + (q : ℝ) := by exact_mod_cast hq
      calc 2 * t₁ = (4 * t₁) / 2 := by ring
        _ = ((k : ℝ) * T) / 2 := by rw [h4t₁_eq]
        _ = (((q : ℝ) + (q : ℝ)) * T) / 2 := by rw [hkq]
        _ = (q : ℝ) * T := by ring
    have hz_per_q := hz_perT.int_mul q 0
    rw [zero_add, ← h2t₁] at hz_per_q
    have hz_anti0 := hz_anti2 0
    rw [zero_sub, h.even_z (2 * t₁), hz_per_q] at hz_anti0
    exact False.elim (hz₀ (by linarith))
  · have h2t₁ : 2 * t₁ = T / 2 + (q : ℝ) * T := by
      have hkq : (k : ℝ) = 2 * (q : ℝ) + 1 := by exact_mod_cast hq
      calc 2 * t₁ = (4 * t₁) / 2 := by ring
        _ = ((k : ℝ) * T) / 2 := by rw [h4t₁_eq]
        _ = ((2 * (q : ℝ) + 1) * T) / 2 := by rw [hkq]
        _ = T / 2 + (q : ℝ) * T := by ring
    have hz_half : z 0 = -z (T / 2) := by
      have hz1 := hz_anti2 0
      rw [zero_sub, h.even_z (2 * t₁), h2t₁, hz_perT.int_mul q (T / 2)] at hz1
      exact hz1
    have hρ_half : ρ 0 = ρ (T / 2) := by
      have hρ1 := hρ_symm2 0
      rw [zero_sub, h.even_rho (2 * t₁), h2t₁, hρ_perT.int_mul q (T / 2)] at hρ1
      exact hρ1
    exact ⟨T, hT_pos, (isSymmetricOpenPeriodicOrbit_iff sys z ρ T).mpr
      ⟨(isOpenPeriodicOrbit_iff sys z ρ T).mpr ⟨h, hmin⟩, hz_half, hρ_half⟩⟩

end SecondOrderPlanarSystem

end Papers.arxiv_2302_07075
