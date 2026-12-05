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

public import Papers.arxiv_2302_07075.DipoleDynamics
public import Papers.arxiv_2302_07075.OpenPeriodicOrbits

import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Orbital Geometry, Hamiltonian Equations, and Dipole Boundary Characterization

Complementary structural results from Sections I–IV of Hanrui Pang, Siming Liu, and Rong Liu,
*Orbits of charged particles with an azimuthal initial velocity in a dipole magnetic field*
(`arXiv:2302.07075v1`), proved under standard Lean axioms.

## Main declarations

* `SecondOrderPlanarSystem.f_zero_eq_zero`,
  `SecondOrderPlanarSystem.IsOpenOrbit.z_eq_zero_of_initial_zero`: vanishing vertical force on
  `z = 0` and equatorial-plane invariance for open orbits launched with `z(0) = 0`.
* `SecondOrderPlanarSystem.IsOpenPeriodicOrbit.periodic_deriv_z`,
  `SecondOrderPlanarSystem.IsOpenPeriodicOrbit.periodic_deriv_rho`,
  `SecondOrderPlanarSystem.IsOpenPeriodicOrbit.not_const`: velocity periodicity and
  non-constancy of open periodic orbits.
* `SecondOrderPlanarSystem.IsSymmetricOpenPeriodicOrbit.antiperiodic_z`,
  `SecondOrderPlanarSystem.IsSymmetricOpenPeriodicOrbit.unique_perp_crossing_period`,
  `SecondOrderPlanarSystem.IsSymmetricOpenPeriodicOrbit.radius_three_quarters_eq_quarter`,
  `SecondOrderPlanarSystem.IsOpenOrbit.symmetric_min_periodic_of_first_perp_crossing`: full-period
  crossing multiplicity, equal crossing radius, and minimal-period converse.
* `hasDerivAt_stormerHamiltonian_pz`, `hasDerivAt_stormerHamiltonian_pRho`,
  `hasDerivAt_stormerHamiltonian_z`, `hasDerivAt_stormerHamiltonian_rho`: partial derivatives of
  the Størmer Hamiltonian matching the canonical Hamiltonian equations of motion.
* `stormer_thalweg_polar_iff`, `stormerPotential_four_mul_r_cubed_sub_one`,
  `stormer_outer_boundary_iff`, `stormerPotential_equatorial_eq_iff_turning_points`: thalweg
  `r = \cos^2 \lambda`, outer boundary `r = 2 \cos^2 \lambda`, and exact turning-point roots
  `\rho_{\min}(H)`, `\rho_{\max}(H)` in `(0, 2)`.

## Source correspondence

* `apssamp.tex`, Section I (`\label{sec:level1}`), Section III (`\label{proof}`, eq. (7) and
  Subsection III.B): `periodic_deriv_z`, `periodic_deriv_rho`, `not_const`,
  `unique_perp_crossing_period`, `radius_three_quarters_eq_quarter`,
  `symmetric_min_periodic_of_first_perp_crossing`.
* `apssamp.tex`, Section II (`\label{stormer}`, eqs. (3)–(6)): `hasDerivAt_stormerHamiltonian_*`.
* `apssamp.tex`, Section IV (`\label{results}`): `stormer_thalweg_polar_iff`,
  `stormerPotential_four_mul_r_cubed_sub_one`, `stormer_outer_boundary_iff`,
  `stormerPotential_equatorial_eq_iff_turning_points`.
-/

public section

namespace Papers.arxiv_2302_07075

/-! ### Section I & III Completions: Invariance, Velocity Periodicity, and Crossings -/

namespace SecondOrderPlanarSystem

/-- Odd parity in `z` forces the vertical acceleration to vanish along the equatorial plane
`z = 0`. -/
theorem f_zero_eq_zero (sys : SecondOrderPlanarSystem) {ρ : ℝ} (hρ : (0, ρ) ∈ sys.domain) :
    sys.f 0 ρ = 0 := by
  have h := sys.f_odd hρ
  rw [neg_zero] at h
  linarith

private lemma isTrajectory_neg_z {sys : SecondOrderPlanarSystem} {z ρ : ℝ → ℝ}
    (h : sys.IsTrajectory z ρ) : sys.IsTrajectory (fun t ↦ -z t) ρ := by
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

/-- Any open orbit launched on the equatorial plane `z(0) = 0` remains identically in the
equatorial plane `z(t) = 0` for all `t \in \mathbb{R}`. -/
theorem IsOpenOrbit.z_eq_zero_of_initial_zero {sys : SecondOrderPlanarSystem} {z ρ : ℝ → ℝ}
    (h : sys.IsOpenOrbit z ρ) (hz₀ : z 0 = 0) (t : ℝ) : z t = 0 := by
  have htraj := h.isTrajectory
  have hneg := isTrajectory_neg_z htraj
  have hdz0 : deriv (fun s ↦ -z s) 0 = deriv z 0 := by
    have hd : deriv (fun s ↦ -z s) 0 = -deriv z 0 := (htraj.hasDerivAt_z 0).neg.deriv
    rw [hd, h.deriv_z_zero, neg_zero]
  have heq := (ivp_unique_at hneg htraj (by rw [hz₀, neg_zero]) rfl hdz0 rfl t).1
  linarith

/-- Along an open periodic orbit of period `T`, `\dot{z}` is periodic with period `T`. -/
theorem IsOpenPeriodicOrbit.periodic_deriv_z {sys : SecondOrderPlanarSystem}
    {z ρ : ℝ → ℝ} {T : ℝ} (h : sys.IsOpenPeriodicOrbit z ρ T) :
    Function.Periodic (deriv z) T := by
  intro t
  have hshift : HasDerivAt (fun s ↦ z (s + T)) (deriv z (t + T)) t := by
    have hd := (h.isOpenOrbit.isTrajectory.hasDerivAt_z (t + T)).comp t
      ((hasDerivAt_id t).add_const T)
    rw [mul_one] at hd
    exact hd
  have hfun : (fun s ↦ z (s + T)) = z := h.isMinPosPeriod.periodic_z.funext
  have hd := hshift.deriv
  rw [hfun] at hd
  exact hd.symm

/-- Along an open periodic orbit of period `T`, `\dot{\rho}` is periodic with period `T`. -/
theorem IsOpenPeriodicOrbit.periodic_deriv_rho {sys : SecondOrderPlanarSystem}
    {z ρ : ℝ → ℝ} {T : ℝ} (h : sys.IsOpenPeriodicOrbit z ρ T) :
    Function.Periodic (deriv ρ) T := by
  intro t
  have hshift : HasDerivAt (fun s ↦ ρ (s + T)) (deriv ρ (t + T)) t := by
    have hd := (h.isOpenOrbit.isTrajectory.hasDerivAt_rho (t + T)).comp t
      ((hasDerivAt_id t).add_const T)
    rw [mul_one] at hd
    exact hd
  have hfun : (fun s ↦ ρ (s + T)) = ρ := h.isMinPosPeriod.periodic_rho.funext
  have hd := hshift.deriv
  rw [hfun] at hd
  exact hd.symm

/-- An open periodic orbit with minimum positive period `T > 0` cannot be a constant (static)
orbit. -/
theorem IsOpenPeriodicOrbit.not_const {sys : SecondOrderPlanarSystem}
    {z ρ : ℝ → ℝ} {T : ℝ} (h : sys.IsOpenPeriodicOrbit z ρ T) :
    ¬ (∀ t : ℝ, z t = z 0 ∧ ρ t = ρ 0) := by
  intro hconst
  have hz_per : Function.Periodic z (T / 2) := fun t ↦ by
    rw [(hconst (t + T / 2)).1, (hconst t).1]
  have hρ_per : Function.Periodic ρ (T / 2) := fun t ↦ by
    rw [(hconst (t + T / 2)).2, (hconst t).2]
  have hpos : 0 < T := h.isMinPosPeriod.pos
  have hle := h.isMinPosPeriod.min_le (by linarith) hz_per hρ_per
  linarith

/-- For a symmetric open periodic orbit of period `T`, `z` is antiperiodic with antiperiod `T / 2`
in the sense of `Function.Antiperiodic`. -/
theorem IsSymmetricOpenPeriodicOrbit.antiperiodic_z {sys : SecondOrderPlanarSystem}
    {z ρ : ℝ → ℝ} {T : ℝ} (h : sys.IsSymmetricOpenPeriodicOrbit z ρ T) :
    Function.Antiperiodic z (T / 2) := by
  intro t
  have hs := h.half_period_anti_z (t + T / 2)
  have ht : t + T / 2 - T / 2 = t := by ring
  rw [ht] at hs
  linarith

/-- Within one full period `[0, T)`, a symmetric open periodic orbit crosses `z = 0`
perpendicularly (`z(t) = 0` and `\dot{\rho}(t) = 0`) precisely twice: at `t = T / 4` and at
`t = 3T / 4`. -/
theorem IsSymmetricOpenPeriodicOrbit.unique_perp_crossing_period
    {sys : SecondOrderPlanarSystem} {z ρ : ℝ → ℝ} {T : ℝ}
    (h : sys.IsSymmetricOpenPeriodicOrbit z ρ T) {t₁ : ℝ} (ht₁ : t₁ ∈ Set.Ico 0 T) :
    (z t₁ = 0 ∧ deriv ρ t₁ = 0) ↔ t₁ = T / 4 ∨ t₁ = 3 * T / 4 := by
  constructor
  · rintro ⟨hz₁, hdρ₁⟩
    rcases lt_or_ge t₁ (T / 2) with hlt | hge
    · left
      exact (h.unique_perp_crossing_half ⟨ht₁.1, hlt⟩).mp ⟨hz₁, hdρ₁⟩
    · right
      have hs : t₁ - T / 2 ∈ Set.Ico 0 (T / 2) := ⟨by linarith, by linarith [ht₁.2]⟩
      have hzs : z (t₁ - T / 2) = 0 := by
        have h1 := h.half_period_anti_z t₁
        rw [hz₁] at h1
        linarith
      have hdρs : deriv ρ (t₁ - T / 2) = 0 := by
        rw [← h.half_period_symm_deriv_rho t₁]
        exact hdρ₁
      have heq := (h.unique_perp_crossing_half hs).mp ⟨hzs, hdρs⟩
      linarith
  · rintro (rfl | rfl)
    · exact ⟨h.z_quarter_period, h.deriv_rho_quarter_period⟩
    · exact ⟨h.z_three_quarters_period, h.deriv_rho_three_quarters_period⟩

/-- The two perpendicular equatorial crossings at `t = T / 4` and `t = 3T / 4` lie at the same
distance from the origin. -/
theorem IsSymmetricOpenPeriodicOrbit.radius_three_quarters_eq_quarter
    {sys : SecondOrderPlanarSystem} {z ρ : ℝ → ℝ} {T : ℝ}
    (h : sys.IsSymmetricOpenPeriodicOrbit z ρ T) :
    Real.sqrt (z (3 * T / 4) ^ 2 + ρ (3 * T / 4) ^ 2) =
      Real.sqrt (z (T / 4) ^ 2 + ρ (T / 4) ^ 2) := by
  rw [h.z_three_quarters_period, h.z_quarter_period, h.rho_three_quarters_eq_quarter]

/-- Minimal-period converse: if an open orbit with `z(0) \ne 0` has `t₁ > 0` as its first
perpendicular equatorial crossing (`z(t₁) = 0`, `\dot{\rho}(t₁) = 0`, and no `s \in (0, t₁)`
satisfies both), then `4 * t₁` is its minimum positive period and the orbit is a symmetric open
periodic orbit of period `4 * t₁`. -/
theorem IsOpenOrbit.symmetric_min_periodic_of_first_perp_crossing
    {sys : SecondOrderPlanarSystem} {z ρ : ℝ → ℝ} (h : sys.IsOpenOrbit z ρ)
    {t₁ : ℝ} (ht₁ : 0 < t₁) (hz₁ : z t₁ = 0) (hdρ₁ : deriv ρ t₁ = 0) (hz₀ : z 0 ≠ 0)
    (hfirst : ∀ s ∈ Set.Ioo 0 t₁, ¬ (z s = 0 ∧ deriv ρ s = 0)) :
    sys.IsSymmetricOpenPeriodicOrbit z ρ (4 * t₁) := by
  obtain ⟨T, hT_pos, hsymm⟩ :=
    h.symmetric_min_periodic_of_perp_crossing ht₁ hz₁ hdρ₁ hz₀
  have hle : t₁ ≤ T / 4 := by
    by_contra hgt
    push Not at hgt
    exact hfirst (T / 4) ⟨by linarith, hgt⟩
      ⟨hsymm.z_quarter_period, hsymm.deriv_rho_quarter_period⟩
  have hlt_half : t₁ < T / 2 := by linarith
  have hquarter : t₁ = T / 4 :=
    (hsymm.unique_perp_crossing_half ⟨ht₁.le, hlt_half⟩).mp ⟨hz₁, hdρ₁⟩
  have hT_eq : T = 4 * t₁ := by linarith
  rwa [hT_eq] at hsymm

end SecondOrderPlanarSystem

/-! ### Canonical Hamiltonian Equations of Motion (Section II, eqs. (3)–(6)) -/

/-- Canonical velocity relation `\partial H / \partial p_z = p_z`. -/
theorem hasDerivAt_stormerHamiltonian_pz (z ρ pz pρ : ℝ) :
    HasDerivAt (fun pz' ↦ stormerHamiltonian z ρ pz' pρ) pz pz := by
  have hfun : (fun pz' ↦ stormerHamiltonian z ρ pz' pρ) =
      fun pz' ↦ (1 / 2 : ℝ) * (pz' ^ 2 + pρ ^ 2) + stormerPotential z ρ := by
    ext pz'
    rw [stormerHamiltonian_def]
  rw [hfun]
  convert ((((hasDerivAt_pow 2 pz).add_const (pρ ^ 2)).const_mul (1 / 2 : ℝ)).add_const
    (stormerPotential z ρ)) using 1
  norm_num
  ring

/-- Canonical velocity relation `\partial H / \partial p_\rho = p_\rho`. -/
theorem hasDerivAt_stormerHamiltonian_pRho (z ρ pz pρ : ℝ) :
    HasDerivAt (fun pρ' ↦ stormerHamiltonian z ρ pz pρ') pρ pρ := by
  have hfun : (fun pρ' ↦ stormerHamiltonian z ρ pz pρ') =
      fun pρ' ↦ (1 / 2 : ℝ) * (pz ^ 2 + pρ' ^ 2) + stormerPotential z ρ := by
    ext pρ'
    rw [stormerHamiltonian_def]
  rw [hfun]
  convert ((((hasDerivAt_pow 2 pρ).const_add (pz ^ 2)).const_mul (1 / 2 : ℝ)).add_const
    (stormerPotential z ρ)) using 1
  norm_num
  ring

/-- Canonical force relation `\partial H / \partial z = -F_z(z, \rho)` for `\rho \ne 0`. -/
theorem hasDerivAt_stormerHamiltonian_z {z ρ : ℝ} (pz pρ : ℝ) (hρ : ρ ≠ 0) :
    HasDerivAt (fun z' ↦ stormerHamiltonian z' ρ pz pρ) (-stormerForceZ z ρ) z := by
  have hfun : (fun z' ↦ stormerHamiltonian z' ρ pz pρ) =
      fun z' ↦ (1 / 2 : ℝ) * (pz ^ 2 + pρ ^ 2) + stormerPotential z' ρ := by
    ext z'
    rw [stormerHamiltonian_def]
  rw [hfun]
  simpa using (hasDerivAt_stormerPotential_z hρ).const_add ((1 / 2 : ℝ) * (pz ^ 2 + pρ ^ 2))

/-- Canonical force relation `\partial H / \partial \rho = -F_\rho(z, \rho)` for `\rho \ne 0`. -/
theorem hasDerivAt_stormerHamiltonian_rho {z ρ : ℝ} (pz pρ : ℝ) (hρ : ρ ≠ 0) :
    HasDerivAt (fun ρ' ↦ stormerHamiltonian z ρ' pz pρ) (-stormerForceRho z ρ) ρ := by
  have hfun : (fun ρ' ↦ stormerHamiltonian z ρ' pz pρ) =
      fun ρ' ↦ (1 / 2 : ℝ) * (pz ^ 2 + pρ ^ 2) + stormerPotential z ρ' := by
    ext ρ'
    rw [stormerHamiltonian_def]
  rw [hfun]
  simpa using (hasDerivAt_stormerPotential_rho hρ).const_add ((1 / 2 : ℝ) * (pz ^ 2 + pρ ^ 2))

/-! ### Thalweg, Outer Boundary, and Unique Equatorial Turning Points (Section IV) -/

private lemma rpow_three_halves_eq_sqrt_cube {x : ℝ} (hx : 0 ≤ x) :
    x ^ ((3 : ℝ) / 2) = Real.sqrt x ^ 3 := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hx]
  norm_num

/-- For `\rho > 0`, the zero-potential thalweg `\rho^2 = (z^2 + \rho^2)^{3/2}` is equivalent to
the dipole field line `r = \cos^2 \lambda = (\rho / r)^2` where `r = \sqrt{z^2 + \rho^2}`. -/
theorem stormer_thalweg_polar_iff {z ρ : ℝ} (hρ : 0 < ρ) :
    ρ ^ 2 = (z ^ 2 + ρ ^ 2) ^ ((3 : ℝ) / 2) ↔
      Real.sqrt (z ^ 2 + ρ ^ 2) = (ρ / Real.sqrt (z ^ 2 + ρ ^ 2)) ^ 2 := by
  have hx : 0 < z ^ 2 + ρ ^ 2 := add_pos_of_nonneg_of_pos (sq_nonneg z) (sq_pos_of_ne_zero hρ.ne')
  set r : ℝ := Real.sqrt (z ^ 2 + ρ ^ 2)
  have hr_pos : 0 < r := Real.sqrt_pos.mpr hx
  have hr3 : (z ^ 2 + ρ ^ 2) ^ ((3 : ℝ) / 2) = r ^ 3 := rpow_three_halves_eq_sqrt_cube hx.le
  rw [hr3, div_pow, eq_div_iff (pow_ne_zero 2 hr_pos.ne')]
  have hcube : r * r ^ 2 = r ^ 3 := by ring
  rw [hcube]
  exact eq_comm

/-- Exact algebraic identity comparing `V(z, \rho)` with `(4 r^3)^{-1}`:
`4 V(z, \rho) r^3 - 1 = (2 \rho^2 - r^3)(\rho^2 - 2 r^3) / (\rho^2 r^3)` for `\rho > 0`. -/
theorem stormerPotential_four_mul_r_cubed_sub_one {z ρ : ℝ} (hρ : 0 < ρ) :
    let r : ℝ := Real.sqrt (z ^ 2 + ρ ^ 2)
    4 * stormerPotential z ρ * r ^ 3 - 1 =
      (2 * ρ ^ 2 - r ^ 3) * (ρ ^ 2 - 2 * r ^ 3) / (ρ ^ 2 * r ^ 3) := by
  have hx : 0 < z ^ 2 + ρ ^ 2 := add_pos_of_nonneg_of_pos (sq_nonneg z) (sq_pos_of_ne_zero hρ.ne')
  set r : ℝ := Real.sqrt (z ^ 2 + ρ ^ 2)
  have hr_pos : 0 < r := Real.sqrt_pos.mpr hx
  have hr3 : (z ^ 2 + ρ ^ 2) ^ ((3 : ℝ) / 2) = r ^ 3 := rpow_three_halves_eq_sqrt_cube hx.le
  rw [stormerPotential_def, hr3]
  field_simp [hρ.ne', hr_pos.ne']
  ring

/-- On the outer side of the thalweg (`\rho^2 \le r^3`, i.e., `r \ge \cos^2 \lambda`) with
positive potential `V(z, \rho) > 0`, the zero-velocity threshold `r \le (4 V(z, \rho))^{-1/3}` is
equivalent to lying inside the dipole field line `r \le 2 (\rho / r)^2 = 2 \cos^2 \lambda`. -/
theorem stormer_outer_boundary_iff {z ρ : ℝ} (hρ : 0 < ρ)
    (houter : ρ ^ 2 ≤ Real.sqrt (z ^ 2 + ρ ^ 2) ^ 3)
    (hV : 0 < stormerPotential z ρ) :
    Real.sqrt (z ^ 2 + ρ ^ 2) ≤ (4 * stormerPotential z ρ) ^ (-(1 : ℝ) / 3) ↔
      Real.sqrt (z ^ 2 + ρ ^ 2) ≤ 2 * (ρ / Real.sqrt (z ^ 2 + ρ ^ 2)) ^ 2 := by
  have hx : 0 < z ^ 2 + ρ ^ 2 := add_pos_of_nonneg_of_pos (sq_nonneg z) (sq_pos_of_ne_zero hρ.ne')
  set r : ℝ := Real.sqrt (z ^ 2 + ρ ^ 2)
  have hr_pos : 0 < r := Real.sqrt_pos.mpr hx
  have h4V_pos : 0 < 4 * stormerPotential z ρ := by linarith
  have hcube_pow : ((4 * stormerPotential z ρ) ^ (-(1 : ℝ) / 3)) ^ 3 =
      (4 * stormerPotential z ρ)⁻¹ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul h4V_pos.le]
    have hexp : (-(1 : ℝ) / 3) * (3 : ℕ) = -1 := by norm_num
    rw [hexp, Real.rpow_neg_one]
  have hle_cube : r ≤ (4 * stormerPotential z ρ) ^ (-(1 : ℝ) / 3) ↔
      4 * stormerPotential z ρ * r ^ 3 ≤ 1 := by
    have hc_pos : 0 < (4 * stormerPotential z ρ) ^ (-(1 : ℝ) / 3) :=
      Real.rpow_pos_of_pos h4V_pos _
    constructor
    · intro hle
      have h1 : r ^ 3 ≤ ((4 * stormerPotential z ρ) ^ (-(1 : ℝ) / 3)) ^ 3 :=
        pow_le_pow_left₀ hr_pos.le hle 3
      rw [hcube_pow] at h1
      have h2 := mul_le_mul_of_nonneg_left h1 h4V_pos.le
      rwa [mul_inv_cancel₀ h4V_pos.ne'] at h2
    · intro hmul
      have h1 : r ^ 3 ≤ (4 * stormerPotential z ρ)⁻¹ := by
        rw [inv_eq_one_div, le_div_iff₀ h4V_pos]
        linarith
      rw [← hcube_pow] at h1
      by_contra hlt
      push Not at hlt
      have h2 : ((4 * stormerPotential z ρ) ^ (-(1 : ℝ) / 3)) ^ 3 < r ^ 3 :=
        pow_lt_pow_left₀ hlt hc_pos.le (by norm_num)
      linarith
  have hfactor := stormerPotential_four_mul_r_cubed_sub_one (z := z) hρ
  change 4 * stormerPotential z ρ * r ^ 3 - 1 =
    (2 * ρ ^ 2 - r ^ 3) * (ρ ^ 2 - 2 * r ^ 3) / (ρ ^ 2 * r ^ 3) at hfactor
  have hden_pos : 0 < ρ ^ 2 * r ^ 3 := mul_pos (sq_pos_of_ne_zero hρ.ne') (pow_pos hr_pos 3)
  have hneg_fac : ρ ^ 2 - 2 * r ^ 3 < 0 := by
    have hr3_pos : 0 < r ^ 3 := pow_pos hr_pos 3
    linarith
  have hfield : r ≤ 2 * (ρ / r) ^ 2 ↔ r ^ 3 ≤ 2 * ρ ^ 2 := by
    rw [div_pow, mul_div_assoc', le_div_iff₀ (pow_pos hr_pos 2)]
    have hcube : r * r ^ 2 = r ^ 3 := by ring
    rw [hcube]
  rw [hle_cube, hfield]
  constructor
  · intro hmul
    have hdiv : (2 * ρ ^ 2 - r ^ 3) * (ρ ^ 2 - 2 * r ^ 3) / (ρ ^ 2 * r ^ 3) ≤ 0 := by
      linarith
    have hnum : (2 * ρ ^ 2 - r ^ 3) * (ρ ^ 2 - 2 * r ^ 3) ≤ 0 := by
      by_contra hpos
      push Not at hpos
      exact absurd (div_pos hpos hden_pos) (not_lt.mpr hdiv)
    have hnonneg : 0 ≤ 2 * ρ ^ 2 - r ^ 3 := by
      by_contra hlt
      push Not at hlt
      have hpos : 0 < (2 * ρ ^ 2 - r ^ 3) * (ρ ^ 2 - 2 * r ^ 3) :=
        mul_pos_of_neg_of_neg hlt hneg_fac
      linarith
    linarith
  · intro hle
    have hnum : (2 * ρ ^ 2 - r ^ 3) * (ρ ^ 2 - 2 * r ^ 3) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by linarith) hneg_fac.le
    have hdiv : (2 * ρ ^ 2 - r ^ 3) * (ρ ^ 2 - 2 * r ^ 3) / (ρ ^ 2 * r ^ 3) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg hnum hden_pos.le
    linarith

/-- For `0 < H < 1/32` and `0 < \rho < 2`, `\rho_{\min}(H)` and `\rho_{\max}(H)` are the exact
solutions of `V(0, \rho) = H` in the open interval `(0, 2)`. -/
theorem stormerPotential_equatorial_eq_iff_turning_points {H ρ : ℝ}
    (hH₀ : 0 < H) (hH₁ : H < 1 / 32) (hρ₀ : 0 < ρ) (hρ₂ : ρ < 2) :
    stormerPotential 0 ρ = H ↔ ρ = equatorialRhoMin H ∨ ρ = equatorialRhoMax H := by
  constructor
  · intro hV
    set a : ℝ := Real.sqrt (2 * H)
    have ha₀ : 0 < a := Real.sqrt_pos.mpr (by linarith)
    have ha₁ : a < 1 / 4 := by
      dsimp [a]
      rw [show (1 / 4 : ℝ) = Real.sqrt ((1 / 4 : ℝ) ^ 2) from
        (Real.sqrt_sq (by norm_num)).symm]
      exact Real.sqrt_lt_sqrt (by linarith) (by linarith)
    rw [stormerPotential_equatorial_eq hρ₀] at hV
    have ha_sq : a ^ 2 = 2 * H := Real.sq_sqrt (by linarith)
    have hsq : (1 / ρ - 1 / ρ ^ 2) ^ 2 = a ^ 2 := by linarith
    have hcases := sq_eq_sq_iff_eq_or_eq_neg.mp hsq
    have hrmin_pos : 0 < equatorialRhoMin H := (equatorialRhoMin_bounds hH₀ hH₁).1
    have hrmax_pos : 0 < equatorialRhoMax H :=
      lt_trans zero_lt_one (equatorialRhoMax_bounds hH₀ hH₁).1
    have hrmax_lt2 : equatorialRhoMax H < 2 := (equatorialRhoMax_bounds hH₀ hH₁).2
    rcases hcases with hpos_case | hneg_case
    · right
      have hquad : a * ρ ^ 2 - ρ + 1 = 0 := by
        have h1 : (1 / ρ - 1 / ρ ^ 2) * ρ ^ 2 = a * ρ ^ 2 := by rw [hpos_case]
        have h2 : (1 / ρ - 1 / ρ ^ 2) * ρ ^ 2 = ρ - 1 := by field_simp [hρ₀.ne']
        linarith
      have hquad_max : a * equatorialRhoMax H ^ 2 - equatorialRhoMax H + 1 = 0 := by
        have hv := stormerPotential_equatorialRhoMax hH₀ hH₁
        rw [stormerPotential_equatorial_eq hrmax_pos] at hv
        have hsq' : (1 / equatorialRhoMax H - 1 / equatorialRhoMax H ^ 2) ^ 2 = a ^ 2 := by
          linarith
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq' with h1 | h2
        · have h3 : (1 / equatorialRhoMax H - 1 / equatorialRhoMax H ^ 2) *
              equatorialRhoMax H ^ 2 = a * equatorialRhoMax H ^ 2 := by rw [h1]
          have h4 : (1 / equatorialRhoMax H - 1 / equatorialRhoMax H ^ 2) *
              equatorialRhoMax H ^ 2 = equatorialRhoMax H - 1 := by
            field_simp [hrmax_pos.ne']
          linarith
        · exfalso
          have h3 : (1 / equatorialRhoMax H - 1 / equatorialRhoMax H ^ 2) *
              equatorialRhoMax H ^ 2 = -(a * equatorialRhoMax H ^ 2) := by rw [h2]; ring
          have h4 : (1 / equatorialRhoMax H - 1 / equatorialRhoMax H ^ 2) *
              equatorialRhoMax H ^ 2 = equatorialRhoMax H - 1 := by
            field_simp [hrmax_pos.ne']
          have hlt : 1 < equatorialRhoMax H := (equatorialRhoMax_bounds hH₀ hH₁).1
          nlinarith [sq_pos_of_pos hrmax_pos]
      have hfac : (ρ - equatorialRhoMax H) * (a * (ρ + equatorialRhoMax H) - 1) = 0 := by
        linear_combination hquad - hquad_max
      rcases mul_eq_zero.mp hfac with hzero | hother
      · exact sub_eq_zero.mp hzero
      · exfalso
        nlinarith
    · left
      have hquad : a * ρ ^ 2 + ρ - 1 = 0 := by
        have h1 : (1 / ρ - 1 / ρ ^ 2) * ρ ^ 2 = -(a * ρ ^ 2) := by rw [hneg_case]; ring
        have h2 : (1 / ρ - 1 / ρ ^ 2) * ρ ^ 2 = ρ - 1 := by field_simp [hρ₀.ne']
        linarith
      have hquad_min : a * equatorialRhoMin H ^ 2 + equatorialRhoMin H - 1 = 0 := by
        have hv := stormerPotential_equatorialRhoMin hH₀ hH₁
        rw [stormerPotential_equatorial_eq hrmin_pos] at hv
        have hsq' : (1 / equatorialRhoMin H - 1 / equatorialRhoMin H ^ 2) ^ 2 = a ^ 2 := by
          linarith
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq' with h1 | h2
        · exfalso
          have h3 : (1 / equatorialRhoMin H - 1 / equatorialRhoMin H ^ 2) *
              equatorialRhoMin H ^ 2 = a * equatorialRhoMin H ^ 2 := by rw [h1]
          have h4 : (1 / equatorialRhoMin H - 1 / equatorialRhoMin H ^ 2) *
              equatorialRhoMin H ^ 2 = equatorialRhoMin H - 1 := by
            field_simp [hrmin_pos.ne']
          have hlt : equatorialRhoMin H < 1 := (equatorialRhoMin_bounds hH₀ hH₁).2
          nlinarith [sq_pos_of_pos hrmin_pos]
        · have h3 : (1 / equatorialRhoMin H - 1 / equatorialRhoMin H ^ 2) *
              equatorialRhoMin H ^ 2 = -(a * equatorialRhoMin H ^ 2) := by rw [h2]; ring
          have h4 : (1 / equatorialRhoMin H - 1 / equatorialRhoMin H ^ 2) *
              equatorialRhoMin H ^ 2 = equatorialRhoMin H - 1 := by
            field_simp [hrmin_pos.ne']
          linarith
      have hfac : (ρ - equatorialRhoMin H) * (a * (ρ + equatorialRhoMin H) + 1) = 0 := by
        linear_combination hquad - hquad_min
      rcases mul_eq_zero.mp hfac with hzero | hother
      · exact sub_eq_zero.mp hzero
      · exfalso
        nlinarith
  · rintro (rfl | rfl)
    · exact stormerPotential_equatorialRhoMin hH₀ hH₁
    · exact stormerPotential_equatorialRhoMax hH₀ hH₁

end Papers.arxiv_2302_07075
