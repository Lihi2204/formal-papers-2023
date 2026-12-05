module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Erica Scantamburlo, Giovanni F. Gronchi,
   Giulio Baù, "Orbit determination from one position vector and a very short arc of optical
   observations", arXiv:2312.14764 (v1), https://arxiv.org/abs/2312.14764. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_14764.KeplerIVP
public import Papers.arxiv_2312_14764.OrbitSelection
public import Papers.arxiv_2312_14764.MainTheorems

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Orbit Determination Corollaries from Kepler's Two-Body IVP

Unconditional corollaries connecting the Picard–Lindelöf local and global Keplerian initial value
problem well-posedness theorems (`KeplerIVP`) with the mixed orbit determination polynomial
systems (`Defs`), Keplerian orbital element invariance and the 5-component system
`\boldsymbol{\Phi}` (`OrbitSelection`), and the generic elimination polynomial and canonical
physical witness (`MainTheorems`) of E. Scantamburlo, G. F. Gronchi, and G. Baù, *Orbit
determination from one position vector and a very short arc of optical observations*
(`arXiv:2312.14764v1`).

## Main declarations

- `keplerTrajectory_satisfiesFullSystem`: any Keplerian trajectory matching the topocentric
  position and velocity decompositions at epochs `t₁` and `t₂` yields a real positive solution `x`
  (`z_2 > 0`) of both `SatisfiesReducedSystem` and `SatisfiesFullSystem`, and when `obs` is generic
  its range `\rho_2` is a root of `univariatePoly obs`.
- `keplerTrajectory_phi_eq_zero`: the 5-component consistency system `\boldsymbol{\Phi} =
  (\mathbf{c}_1 - \mathbf{c}_2, \Phi_4, \Phi_5) = \mathbf{0}` vanishes along any such Keplerian
  trajectory.
- `exists_local_keplerTrajectory_and_od_solution`: unconditional Picard–Lindelöf local IVP
  existence and uniqueness at `(t₁, \mathbf{r}_1, \dot{\mathbf{r}}_1)` combined with forward
  orbit-determination consistency at every subsequent optical epoch `t₂`.
- `existsUnique_local_keplerSolution_of_real_pos_solution`: unconditional local Keplerian
  trajectory realization and uniqueness from any real positive OD solution `x`, with constancy of
  all Keplerian first integrals and all seven orbital elements
  `(i, \mathbf{n}, \Omega, p, e, \omega, a)` across epochs.
- `existsUnique_global_keplerSolution_of_real_pos_solution`: unconditional global Keplerian
  trajectory realization and uniqueness on `Set.univ` when `\mathbf{c}_1 \neq \mathbf{0}`, with
  global constancy of all integrals and orbital elements.
- `real_pos_solution_orbit_const_and_phi_zero`: combined global orbital-element invariance and
  vanishing of the 5-component system `\boldsymbol{\Phi}` for real positive OD solutions.
- `exists_physical_kepler_real_pos_od_witness`: unconditional joint non-vacuity witness, for every
  `\mu > 0`, of a physical `MixedObservation`, a global circular Keplerian trajectory on `Set.univ`
  matching topocentric observations at two distinct epochs `t₁ ≠ t₂` with `\rho_2 > 0`, and a real
  positive solution `x` to `SatisfiesFullSystem` with non-zero angular momentum and non-zero energy.
- `exists_physical_generic_kepler_od_witness`: unconditional existence, for every `\mu > 0`, of a
  physical and generic `MixedObservation` together with a global circular Keplerian trajectory on
  `Set.univ` starting at `\mathbf{r}_1`, having non-zero angular momentum, and admitting complex
  solutions to `SatisfiesFullSystem`.

## Source correspondence

- `OD_mixed.tex:180-393` (Secs. 2–4): Keplerian integrals, topocentric decompositions, and
  polynomial systems `\eqref{fullsys}`–`\eqref{redsys}`.
- `OD_mixed.tex:687-788` (Secs. 4–5): generic elimination polynomial `\mathfrak{v}(\rho_2)` and
  consistent solution lifting.
- `OD_mixed.tex:796-954` (Sec. 6): Keplerian orbital element equality across epochs and the
  5-component system `\boldsymbol{\Phi} = \mathbf{0}`.
-/

namespace Papers.arxiv_2312_14764

open scoped Matrix

public section

/-! ### Private Trajectory State Alignment Helpers -/

private lemma state_eq_trajectory_at_epochs (obs : MixedObservation)
    {r v : ℝ → Fin 3 → ℝ} {t₁ t₂ ρdot₁ ξ₁ ζ₁ ρ₂ ρdot₂ z₂ : ℝ}
    (hr₁_eq : r t₁ = obs.r₁)
    (hv₁_eq : v t₁ = obs.qdot₁ + ρdot₁ • obs.erho₁ + ξ₁ • obs.ealpha₁ + ζ₁ • obs.edelta₁)
    (hr₂_eq : r t₂ = obs.q₂ + ρ₂ • obs.erho₂)
    (hv₂_eq : v t₂ = obs.qdot₂ + ρdot₂ • obs.erho₂ + ρ₂ • obs.eperp₂) :
    let x : Fin 6 → ℝ := ![ρdot₁, ρdot₂, ξ₁, z₂, ζ₁, ρ₂]
    r₁Val obs = r t₁ ∧ v₁Val obs x = v t₁ ∧
    r₂Val obs x = r t₂ ∧ v₂Val obs x = v t₂ := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [r₁Val_def, liftVec_real, hr₁_eq]
  · rw [v₁Val_def, liftVec_real, liftVec_real, liftVec_real, liftVec_real, hv₁_eq]
    rfl
  · rw [r₂Val_def, liftVec_real, liftVec_real, hr₂_eq]
    rfl
  · rw [v₂Val_def, liftVec_real, liftVec_real, liftVec_real, hv₂_eq]
    rfl

private lemma trajectory_reduced_system (obs : MixedObservation) (hμ : 0 < obs.μ)
    {I : Set ℝ} (hI : I.OrdConnected) {r v : ℝ → Fin 3 → ℝ}
    (hsol : IsKeplerSolution obs.μ r v I) {t₁ t₂ ρdot₁ ξ₁ ζ₁ ρ₂ ρdot₂ : ℝ}
    (ht₁ : t₁ ∈ I) (ht₂ : t₂ ∈ I) (hr₁_eq : r t₁ = obs.r₁)
    (hv₁_eq : v t₁ = obs.qdot₁ + ρdot₁ • obs.erho₁ + ξ₁ • obs.ealpha₁ + ζ₁ • obs.edelta₁)
    (hr₂_eq : r t₂ = obs.q₂ + ρ₂ • obs.erho₂)
    (hv₂_eq : v t₂ = obs.qdot₂ + ρdot₂ • obs.erho₂ + ρ₂ • obs.eperp₂) :
    let z₂ : ℝ := obs.μ / euclidNorm (r t₂)
    let x : Fin 6 → ℝ := ![ρdot₁, ρdot₂, ξ₁, z₂, ζ₁, ρ₂]
    SatisfiesReducedSystem obs x := by
  dsimp only
  set z₂ : ℝ := obs.μ / euclidNorm (r t₂)
  set x : Fin 6 → ℝ := ![ρdot₁, ρdot₂, ξ₁, z₂, ζ₁, ρ₂]
  have ⟨hr₁_val, hv₁_val, hr₂_val, hv₂_val⟩ :=
    state_eq_trajectory_at_epochs obs hr₁_eq hv₁_eq hr₂_eq hv₂_eq (z₂ := z₂)
  have ⟨hc_const, hE_const, hL_const⟩ :=
    keplerIntegrals_const (ne_of_gt hμ) hI hsol ht₁ ht₂
  rw [satisfiesReducedSystem_iff]
  refine ⟨?_, ?_, ?_⟩
  · rw [c₁Val_def, c₂Val_def, hr₁_val, hv₁_val, hr₂_val, hv₂_val, hc_const]
  · rw [muL₁Val_real_eq obs (ne_of_gt hμ) x, muL₂TildeVal_def,
      hr₁_val, hv₁_val, hr₂_val, hv₂_val, hL_const]
    exact smul_laplaceLenz_eq_scaledLaplaceLenz (ne_of_gt hμ) (r t₂) (v t₂)
  · rw [E₁Val_def, E₂TildeVal_def, obs.muDivNormR₁_def, Algebra.algebraMap_self,
      RingHom.id_apply, ← hr₁_eq, hv₁_val, hv₂_val,
      auxEnergy_real_eq_keplerEnergy, hE_const]
    exact (auxEnergy_real_eq_keplerEnergy obs.μ (r t₂) (v t₂)).symm

private lemma aeval_q5_q6_of_reduced (obs : MixedObservation) (x : Fin 6 → ℝ)
    (hred : SatisfiesReducedSystem obs x) :
    MvPolynomial.aeval x (q5Poly obs) = 0 ∧ MvPolynomial.aeval x (q6Poly obs) = 0 := by
  rcases (satisfiesReducedSystem_iff obs x).mp hred with ⟨_, hL, _⟩
  exact ⟨by simp only [q5Poly_def, dotProduct, Fin.sum_univ_three, map_add, map_sub, map_mul,
      Pi.sub_apply, aeval_muL₁Poly, aeval_muL₂TildePoly, liftVec_apply, hL, sub_self, zero_mul,
      add_zero],
    by simp only [q6Poly_def, dotProduct, Fin.sum_univ_three, map_add, map_sub, map_mul,
      Pi.sub_apply, aeval_muL₁Poly, aeval_muL₂TildePoly, liftVec_apply, hL, sub_self, zero_mul,
      add_zero]⟩

private lemma satisfiesFullSystem_real_to_complex (obs : MixedObservation) (x : Fin 6 → ℝ)
    (hfull : SatisfiesFullSystem obs x) :
    SatisfiesFullSystem obs (fun i ↦ (x i : ℂ)) := by
  let φ : ℝ →ₐ[ℝ] ℂ := Algebra.ofId ℝ ℂ
  have hφ : ∀ r : ℝ, φ r = (r : ℂ) := fun _ ↦ rfl
  rcases (satisfiesFullSystem_iff obs x).mp hfull with ⟨hred, hz2⟩
  rcases (satisfiesReducedSystem_iff obs x).mp hred with ⟨hc, hL, hE⟩
  rw [satisfiesFullSystem_iff, satisfiesReducedSystem_iff]
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · ext i
    have h1 := congr_arg φ (congr_fun hc i)
    rwa [map_c₁Val φ obs x i, map_c₂Val φ obs x i] at h1
  · ext i
    have h1 := congr_arg φ (congr_fun hL i)
    rwa [map_muL₁Val φ obs x i, map_muL₂TildeVal φ obs x i] at h1
  · have h1 := congr_arg φ hE
    rwa [map_E₁Val φ obs x, map_E₂TildeVal φ obs x] at h1
  · have h1 := congr_arg φ hz2
    have hdot : φ (r₂Val obs x ⬝ᵥ r₂Val obs x) =
        r₂Val obs (fun j ↦ φ (x j)) ⬝ᵥ r₂Val obs (fun j ↦ φ (x j)) := by
      simp only [dotProduct, Fin.sum_univ_three, map_add, map_mul,
        congr_fun (map_r₂Val φ obs x)]
    rw [map_mul, map_pow, hdot, AlgHom.commutes] at h1
    simpa only [hφ] using h1

private lemma trajectory_integrals_and_elements_eq (obs : MixedObservation) (hμ : 0 < obs.μ)
    (hr₁ : obs.r₁ ≠ 0) {x : Fin 6 → ℝ} (hsol_od : SatisfiesReducedSystem obs x)
    (hz₂ : 0 < x varZ2) {I : Set ℝ} (hI : I.OrdConnected) {r v : ℝ → Fin 3 → ℝ}
    (hsol_kep : IsKeplerSolution obs.μ r v I) {t₁ t : ℝ} (ht₁ : t₁ ∈ I) (ht : t ∈ I)
    (hr_t₁ : r t₁ = r₁Val obs) (hv_t₁ : v t₁ = v₁Val obs x) :
    angularMomentum (r t) (v t) = angularMomentum (r₁Val obs) (v₁Val obs x) ∧
    angularMomentum (r t) (v t) = angularMomentum (r₂Val obs x) (v₂Val obs x) ∧
    keplerEnergy obs.μ (r t) (v t) = keplerEnergy obs.μ (r₁Val obs) (v₁Val obs x) ∧
    keplerEnergy obs.μ (r t) (v t) = keplerEnergy obs.μ (r₂Val obs x) (v₂Val obs x) ∧
    laplaceLenz obs.μ (r t) (v t) = laplaceLenz obs.μ (r₁Val obs) (v₁Val obs x) ∧
    laplaceLenz obs.μ (r t) (v t) = laplaceLenz obs.μ (r₂Val obs x) (v₂Val obs x) ∧
    inclination (r t) (v t) = inclination (r₁Val obs) (v₁Val obs x) ∧
    inclination (r t) (v t) = inclination (r₂Val obs x) (v₂Val obs x) ∧
    nodeVector (r t) (v t) = nodeVector (r₁Val obs) (v₁Val obs x) ∧
    nodeVector (r t) (v t) = nodeVector (r₂Val obs x) (v₂Val obs x) ∧
    ascendingNode (r t) (v t) = ascendingNode (r₁Val obs) (v₁Val obs x) ∧
    ascendingNode (r t) (v t) = ascendingNode (r₂Val obs x) (v₂Val obs x) ∧
    semiLatusRectum obs.μ (r t) (v t) = semiLatusRectum obs.μ (r₁Val obs) (v₁Val obs x) ∧
    semiLatusRectum obs.μ (r t) (v t) = semiLatusRectum obs.μ (r₂Val obs x) (v₂Val obs x) ∧
    eccentricity obs.μ (r t) (v t) = eccentricity obs.μ (r₁Val obs) (v₁Val obs x) ∧
    eccentricity obs.μ (r t) (v t) = eccentricity obs.μ (r₂Val obs x) (v₂Val obs x) ∧
    argOfPericenter obs.μ (r t) (v t) = argOfPericenter obs.μ (r₁Val obs) (v₁Val obs x) ∧
    argOfPericenter obs.μ (r t) (v t) = argOfPericenter obs.μ (r₂Val obs x) (v₂Val obs x) ∧
    semiMajorAxis obs.μ (r t) (v t) = semiMajorAxis obs.μ (r₁Val obs) (v₁Val obs x) ∧
    semiMajorAxis obs.μ (r t) (v t) = semiMajorAxis obs.μ (r₂Val obs x) (v₂Val obs x) := by
  have ⟨hc_t, hE_t, hL_t⟩ := keplerIntegrals_const (ne_of_gt hμ) hI hsol_kep ht₁ ht
  rw [hr_t₁, hv_t₁] at hc_t hE_t hL_t
  have ⟨_, _, hc_12, hL_12, hE_12⟩ := real_pos_solution_integrals_eq obs hμ hr₁ hsol_od hz₂
  have ⟨hi_12, hn_12, hO_12, hp_12, he_12, hw_12, ha_12⟩ :=
    real_pos_solution_elements_eq obs hμ hr₁ hsol_od hz₂
  have hnode_t : nodeVector (r t) (v t) = nodeVector (r₁Val obs) (v₁Val obs x) := by
    rw [nodeVector_def, nodeVector_def, hc_t]
  have hinc_t : inclination (r t) (v t) = inclination (r₁Val obs) (v₁Val obs x) := by
    rw [inclination_def, inclination_def, hc_t]
  have hasc_t : ascendingNode (r t) (v t) = ascendingNode (r₁Val obs) (v₁Val obs x) := by
    rw [ascendingNode_def, ascendingNode_def, hnode_t]
  have hslr_t : semiLatusRectum obs.μ (r t) (v t) =
      semiLatusRectum obs.μ (r₁Val obs) (v₁Val obs x) := by
    rw [semiLatusRectum_def, semiLatusRectum_def, hc_t]
  have hecc_t : eccentricity obs.μ (r t) (v t) = eccentricity obs.μ (r₁Val obs) (v₁Val obs x) := by
    rw [eccentricity_def, eccentricity_def, hL_t]
  have harg_t : argOfPericenter obs.μ (r t) (v t) =
      argOfPericenter obs.μ (r₁Val obs) (v₁Val obs x) := by
    rw [argOfPericenter_def, argOfPericenter_def, hnode_t, hL_t, hc_t]
  have hsma_t : semiMajorAxis obs.μ (r t) (v t) =
      semiMajorAxis obs.μ (r₁Val obs) (v₁Val obs x) := by
    rw [semiMajorAxis_def, semiMajorAxis_def, hE_t]
  exact ⟨hc_t.symm, hc_t.symm.trans hc_12, hE_t.symm, hE_t.symm.trans hE_12,
    hL_t.symm, hL_t.symm.trans hL_12, hinc_t, hinc_t.trans hi_12, hnode_t, hnode_t.trans hn_12,
    hasc_t, hasc_t.trans hO_12, hslr_t, hslr_t.trans hp_12, hecc_t, hecc_t.trans he_12,
    harg_t, harg_t.trans hw_12, hsma_t, hsma_t.trans ha_12⟩

/-! ### 1. Forward Trajectory-to-OD Consistency -/

/-- Forward consistency from Keplerian trajectories to the mixed orbit determination systems:
any solution `(r, v)` of Kepler's ODE on an order-connected interval `I` matching the topocentric
position and velocity decompositions at `t₁, t₂ ∈ I` yields a positive real solution `x`
(`z_2 > 0`) of both `SatisfiesReducedSystem` and `SatisfiesFullSystem`, whose range `\rho_2`
annihilates `univariatePoly obs` whenever `obs` is generic. -/
theorem keplerTrajectory_satisfiesFullSystem (obs : MixedObservation) (hμ : 0 < obs.μ)
    {I : Set ℝ} (hI : I.OrdConnected) {r v : ℝ → Fin 3 → ℝ}
    (hsol : IsKeplerSolution obs.μ r v I) {t₁ t₂ ρdot₁ ξ₁ ζ₁ ρ₂ ρdot₂ : ℝ}
    (ht₁ : t₁ ∈ I) (ht₂ : t₂ ∈ I) (hr₁_eq : r t₁ = obs.r₁)
    (hv₁_eq : v t₁ = obs.qdot₁ + ρdot₁ • obs.erho₁ + ξ₁ • obs.ealpha₁ + ζ₁ • obs.edelta₁)
    (hr₂_eq : r t₂ = obs.q₂ + ρ₂ • obs.erho₂)
    (hv₂_eq : v t₂ = obs.qdot₂ + ρdot₂ • obs.erho₂ + ρ₂ • obs.eperp₂) :
    let z₂ : ℝ := obs.μ / euclidNorm (r t₂)
    let x : Fin 6 → ℝ := ![ρdot₁, ρdot₂, ξ₁, z₂, ζ₁, ρ₂]
    0 < z₂ ∧ SatisfiesFullSystem obs x ∧ SatisfiesReducedSystem obs x ∧
      (IsGenericObservation obs → Polynomial.aeval (x varRho2 : ℂ) (univariatePoly obs) = 0) := by
  dsimp only
  set z₂ : ℝ := obs.μ / euclidNorm (r t₂)
  set x : Fin 6 → ℝ := ![ρdot₁, ρdot₂, ξ₁, z₂, ζ₁, ρ₂]
  have hr₁_ne : obs.r₁ ≠ 0 := hr₁_eq ▸ ((isKeplerSolution_iff obs.μ r v I).mp hsol t₁ ht₁).1
  have hr₂_ne : r t₂ ≠ 0 := ((isKeplerSolution_iff obs.μ r v I).mp hsol t₂ ht₂).1
  have hz₂_pos : 0 < z₂ := div_pos hμ ((euclidNorm_pos_iff (r t₂)).mpr hr₂_ne)
  have hred : SatisfiesReducedSystem obs x :=
    trajectory_reduced_system obs hμ hI hsol ht₁ ht₂ hr₁_eq hv₁_eq hr₂_eq hv₂_eq
  have hfull : SatisfiesFullSystem obs x :=
    (satisfiesFullSystem_iff_satisfiesReducedSystem obs hr₁_ne x).mpr hred
  refine ⟨hz₂_pos, hfull, hred, fun hgen ↦ ?_⟩
  have hfullℂ := satisfiesFullSystem_real_to_complex obs x hfull
  exact ((complex_solution_iff_root_univariatePoly obs hgen _).mp hfullℂ).1

/-- Along any Keplerian trajectory matching the observations at `t₁, t₂ ∈ I`,
the 5-component consistency system `\boldsymbol{\Phi} = (\mathbf{c}_1 - \mathbf{c}_2, \Phi_4,
\Phi_5)` vanishes identically. -/
theorem keplerTrajectory_phi_eq_zero (obs : MixedObservation) (hμ : 0 < obs.μ)
    {I : Set ℝ} (hI : I.OrdConnected) {r v : ℝ → Fin 3 → ℝ}
    (hsol : IsKeplerSolution obs.μ r v I) {t₁ t₂ ρdot₁ ξ₁ ζ₁ ρ₂ ρdot₂ : ℝ}
    (ht₁ : t₁ ∈ I) (ht₂ : t₂ ∈ I) (hr₁_eq : r t₁ = obs.r₁)
    (hv₁_eq : v t₁ = obs.qdot₁ + ρdot₁ • obs.erho₁ + ξ₁ • obs.ealpha₁ + ζ₁ • obs.edelta₁)
    (hr₂_eq : r t₂ = obs.q₂ + ρ₂ • obs.erho₂)
    (hv₂_eq : v t₂ = obs.qdot₂ + ρdot₂ • obs.erho₂ + ρ₂ • obs.eperp₂) :
    let z₂ : ℝ := obs.μ / euclidNorm (r t₂)
    let x : Fin 6 → ℝ := ![ρdot₁, ρdot₂, ξ₁, z₂, ζ₁, ρ₂]
    c₁Val obs x - c₂Val obs x = 0 ∧
      phi4 obs.μ obs.q₂ (r₁Val obs) (v₁Val obs x) (r₂Val obs x) (v₂Val obs x) = 0 ∧
      phi5 obs.μ obs.q₂ (r₁Val obs) (v₁Val obs x) (r₂Val obs x) (v₂Val obs x) = 0 := by
  dsimp only
  set z₂ : ℝ := obs.μ / euclidNorm (r t₂)
  set x : Fin 6 → ℝ := ![ρdot₁, ρdot₂, ξ₁, z₂, ζ₁, ρ₂]
  have hred := (keplerTrajectory_satisfiesFullSystem obs hμ hI hsol ht₁ ht₂
    hr₁_eq hv₁_eq hr₂_eq hv₂_eq).2.2.1
  rcases (satisfiesReducedSystem_iff obs x).mp hred with ⟨hc, _, hE⟩
  have ⟨hq5, hq6⟩ := aeval_q5_q6_of_reduced obs x hred
  refine ⟨sub_eq_zero.mpr hc, ?_, ?_⟩
  · rw [phi4_eq_rho2_mul_q5, hq5, mul_zero]
  · rw [phi5_eq_rho2_mul_q6 obs x hE, hq6, mul_zero]

/-! ### 2. Unconditional Local IVP Construction and Forward OD Consistency -/

/-- Unconditional Picard–Lindelöf local Keplerian trajectory construction and forward OD
consistency: for any `obs` with `\mu > 0` and `\mathbf{r}_1 \neq \mathbf{0}`, and any initial
epoch `t₁` and velocity components `(\dot{\rho}_1, \xi_1, \zeta_1)`, there exists a unique local
Keplerian trajectory on `Set.Ioo (t₁ - ε) (t₁ + ε)` starting from `(\mathbf{r}_1,
\dot{\mathbf{r}}_1)` such that every optical observation `(t₂, \rho_2, \dot{\rho}_2)` along the
trajectory satisfies `SatisfiesFullSystem obs`. -/
theorem exists_local_keplerTrajectory_and_od_solution (obs : MixedObservation) (hμ : 0 < obs.μ)
    (hr₁ : obs.r₁ ≠ 0) (t₁ ρdot₁ ξ₁ ζ₁ : ℝ) :
    let v₀ : Fin 3 → ℝ :=
      obs.qdot₁ + ρdot₁ • obs.erho₁ + ξ₁ • obs.ealpha₁ + ζ₁ • obs.edelta₁
    ∃ ε > 0, ∃ r v : ℝ → Fin 3 → ℝ,
      r t₁ = obs.r₁ ∧ v t₁ = v₀ ∧
      IsKeplerSolution obs.μ r v (Set.Ioo (t₁ - ε) (t₁ + ε)) ∧
      (∀ r' v' : ℝ → Fin 3 → ℝ,
        IsKeplerSolution obs.μ r' v' (Set.Ioo (t₁ - ε) (t₁ + ε)) →
        r' t₁ = obs.r₁ → v' t₁ = v₀ →
        ∀ t ∈ Set.Ioo (t₁ - ε) (t₁ + ε), r' t = r t ∧ v' t = v t) ∧
      (∀ t₂ ∈ Set.Ioo (t₁ - ε) (t₁ + ε), ∀ ρ₂ ρdot₂ : ℝ,
        r t₂ = obs.q₂ + ρ₂ • obs.erho₂ →
        v t₂ = obs.qdot₂ + ρdot₂ • obs.erho₂ + ρ₂ • obs.eperp₂ →
        SatisfiesFullSystem obs ![ρdot₁, ρdot₂, ξ₁, obs.μ / euclidNorm (r t₂), ζ₁, ρ₂]) := by
  dsimp only
  set v₀ : Fin 3 → ℝ :=
    obs.qdot₁ + ρdot₁ • obs.erho₁ + ξ₁ • obs.ealpha₁ + ζ₁ • obs.edelta₁
  obtain ⟨ε, hε, r, v, hr0, hv0, hsol⟩ := exists_isKeplerSolution_Ioo obs.μ t₁ hr₁ v₀
  have ht₁ : t₁ ∈ Set.Ioo (t₁ - ε) (t₁ + ε) := ⟨by linarith, by linarith⟩
  refine ⟨ε, hε, r, v, hr0, hv0, hsol, ?_, ?_⟩
  · intro r' v' hsol' hr' hv' t ht
    exact isKeplerSolution_unique_on_Ioo ht₁ hsol' hsol
      (hr'.trans hr0.symm) (hv'.trans hv0.symm) t ht
  · intro t₂ ht₂ ρ₂ ρdot₂ hr₂ hv₂
    exact (keplerTrajectory_satisfiesFullSystem obs hμ Set.ordConnected_Ioo hsol ht₁ ht₂
      hr0 hv0 hr₂ hv₂).2.1

/-! ### 3. Unconditional Local and Global Kepler Trajectory Realization from OD Solutions -/

/-- Unconditional local Keplerian trajectory realization and uniqueness from any real positive
solution `x` (`z_2 > 0`) of `SatisfiesReducedSystem obs x`: for any initial epoch `t₁`, there
exists a unique local Keplerian trajectory on `Set.Ioo (t₁ - ε) (t₁ + ε)` starting at
`(r₁Val obs, v₁Val obs x)`, and throughout this interval all Keplerian first integrals
(`angularMomentum`, `keplerEnergy`, `laplaceLenz`) and all seven orbital elements (`inclination`,
`nodeVector`, `ascendingNode`, `semiLatusRectum`, `eccentricity`, `argOfPericenter`,
`semiMajorAxis`) agree with those at both `(r₁Val obs, v₁Val obs x)` and
`(r₂Val obs x, v₂Val obs x)`. -/
theorem existsUnique_local_keplerSolution_of_real_pos_solution (obs : MixedObservation)
    (hμ : 0 < obs.μ) (hr₁ : obs.r₁ ≠ 0) {x : Fin 6 → ℝ}
    (hsol : SatisfiesReducedSystem obs x) (hz₂ : 0 < x varZ2) (t₁ : ℝ) :
    ∃ ε > 0, ∃ r v : ℝ → Fin 3 → ℝ,
      r t₁ = r₁Val obs ∧ v t₁ = v₁Val obs x ∧
      IsKeplerSolution obs.μ r v (Set.Ioo (t₁ - ε) (t₁ + ε)) ∧
      (∀ r' v' : ℝ → Fin 3 → ℝ,
        IsKeplerSolution obs.μ r' v' (Set.Ioo (t₁ - ε) (t₁ + ε)) →
        r' t₁ = r₁Val obs → v' t₁ = v₁Val obs x →
        ∀ t ∈ Set.Ioo (t₁ - ε) (t₁ + ε), r' t = r t ∧ v' t = v t) ∧
      (∀ t ∈ Set.Ioo (t₁ - ε) (t₁ + ε),
        angularMomentum (r t) (v t) = angularMomentum (r₁Val obs) (v₁Val obs x) ∧
        angularMomentum (r t) (v t) = angularMomentum (r₂Val obs x) (v₂Val obs x) ∧
        keplerEnergy obs.μ (r t) (v t) = keplerEnergy obs.μ (r₁Val obs) (v₁Val obs x) ∧
        keplerEnergy obs.μ (r t) (v t) = keplerEnergy obs.μ (r₂Val obs x) (v₂Val obs x) ∧
        laplaceLenz obs.μ (r t) (v t) = laplaceLenz obs.μ (r₁Val obs) (v₁Val obs x) ∧
        laplaceLenz obs.μ (r t) (v t) = laplaceLenz obs.μ (r₂Val obs x) (v₂Val obs x) ∧
        inclination (r t) (v t) = inclination (r₁Val obs) (v₁Val obs x) ∧
        inclination (r t) (v t) = inclination (r₂Val obs x) (v₂Val obs x) ∧
        nodeVector (r t) (v t) = nodeVector (r₁Val obs) (v₁Val obs x) ∧
        nodeVector (r t) (v t) = nodeVector (r₂Val obs x) (v₂Val obs x) ∧
        ascendingNode (r t) (v t) = ascendingNode (r₁Val obs) (v₁Val obs x) ∧
        ascendingNode (r t) (v t) = ascendingNode (r₂Val obs x) (v₂Val obs x) ∧
        semiLatusRectum obs.μ (r t) (v t) = semiLatusRectum obs.μ (r₁Val obs) (v₁Val obs x) ∧
        semiLatusRectum obs.μ (r t) (v t) = semiLatusRectum obs.μ (r₂Val obs x) (v₂Val obs x) ∧
        eccentricity obs.μ (r t) (v t) = eccentricity obs.μ (r₁Val obs) (v₁Val obs x) ∧
        eccentricity obs.μ (r t) (v t) = eccentricity obs.μ (r₂Val obs x) (v₂Val obs x) ∧
        argOfPericenter obs.μ (r t) (v t) = argOfPericenter obs.μ (r₁Val obs) (v₁Val obs x) ∧
        argOfPericenter obs.μ (r t) (v t) = argOfPericenter obs.μ (r₂Val obs x) (v₂Val obs x) ∧
        semiMajorAxis obs.μ (r t) (v t) = semiMajorAxis obs.μ (r₁Val obs) (v₁Val obs x) ∧
        semiMajorAxis obs.μ (r t) (v t) = semiMajorAxis obs.μ (r₂Val obs x) (v₂Val obs x)) := by
  have hr₁_val_ne : (r₁Val obs : Fin 3 → ℝ) ≠ 0 := by
    rwa [r₁Val_def, liftVec_real]
  obtain ⟨ε, hε, r, v, hr0, hv0, hsol_kep⟩ :=
    exists_isKeplerSolution_Ioo obs.μ t₁ hr₁_val_ne (v₁Val obs x)
  have ht₁ : t₁ ∈ Set.Ioo (t₁ - ε) (t₁ + ε) := ⟨by linarith, by linarith⟩
  refine ⟨ε, hε, r, v, hr0, hv0, hsol_kep, ?_, ?_⟩
  · intro r' v' hsol' hr' hv' t ht
    exact isKeplerSolution_unique_on_Ioo ht₁ hsol' hsol_kep
      (hr'.trans hr0.symm) (hv'.trans hv0.symm) t ht
  · intro t ht
    exact trajectory_integrals_and_elements_eq obs hμ hr₁ hsol hz₂
      Set.ordConnected_Ioo hsol_kep ht₁ ht hr0 hv0

/-- Unconditional global Keplerian trajectory realization and uniqueness on `Set.univ` from any
real positive solution `x` (`z_2 > 0`) with non-zero angular momentum `\mathbf{c}_1 \neq
\mathbf{0}`: there exists a unique global Keplerian trajectory `(r, v)` on `Set.univ` starting at
`(r₁Val obs, v₁Val obs x)`, and for every `t : ℝ` all Keplerian first integrals and all seven
orbital elements at `(r t, v t)` coincide with those at both `(r₁Val obs, v₁Val obs x)` and
`(r₂Val obs x, v₂Val obs x)`. -/
theorem existsUnique_global_keplerSolution_of_real_pos_solution (obs : MixedObservation)
    (hμ : 0 < obs.μ) (hr₁ : obs.r₁ ≠ 0) {x : Fin 6 → ℝ}
    (hsol : SatisfiesReducedSystem obs x) (hz₂ : 0 < x varZ2)
    (hc₁ : angularMomentum (r₁Val obs) (v₁Val obs x) ≠ 0) (t₁ : ℝ) :
    (∃! sol : (ℝ → Fin 3 → ℝ) × (ℝ → Fin 3 → ℝ),
      sol.1 t₁ = r₁Val obs ∧ sol.2 t₁ = v₁Val obs x ∧
      IsKeplerSolution obs.μ sol.1 sol.2 Set.univ) ∧
    (∀ r v : ℝ → Fin 3 → ℝ,
      r t₁ = r₁Val obs → v t₁ = v₁Val obs x → IsKeplerSolution obs.μ r v Set.univ →
      ∀ t : ℝ,
        angularMomentum (r t) (v t) = angularMomentum (r₁Val obs) (v₁Val obs x) ∧
        angularMomentum (r t) (v t) = angularMomentum (r₂Val obs x) (v₂Val obs x) ∧
        keplerEnergy obs.μ (r t) (v t) = keplerEnergy obs.μ (r₁Val obs) (v₁Val obs x) ∧
        keplerEnergy obs.μ (r t) (v t) = keplerEnergy obs.μ (r₂Val obs x) (v₂Val obs x) ∧
        laplaceLenz obs.μ (r t) (v t) = laplaceLenz obs.μ (r₁Val obs) (v₁Val obs x) ∧
        laplaceLenz obs.μ (r t) (v t) = laplaceLenz obs.μ (r₂Val obs x) (v₂Val obs x) ∧
        inclination (r t) (v t) = inclination (r₁Val obs) (v₁Val obs x) ∧
        inclination (r t) (v t) = inclination (r₂Val obs x) (v₂Val obs x) ∧
        nodeVector (r t) (v t) = nodeVector (r₁Val obs) (v₁Val obs x) ∧
        nodeVector (r t) (v t) = nodeVector (r₂Val obs x) (v₂Val obs x) ∧
        ascendingNode (r t) (v t) = ascendingNode (r₁Val obs) (v₁Val obs x) ∧
        ascendingNode (r t) (v t) = ascendingNode (r₂Val obs x) (v₂Val obs x) ∧
        semiLatusRectum obs.μ (r t) (v t) = semiLatusRectum obs.μ (r₁Val obs) (v₁Val obs x) ∧
        semiLatusRectum obs.μ (r t) (v t) = semiLatusRectum obs.μ (r₂Val obs x) (v₂Val obs x) ∧
        eccentricity obs.μ (r t) (v t) = eccentricity obs.μ (r₁Val obs) (v₁Val obs x) ∧
        eccentricity obs.μ (r t) (v t) = eccentricity obs.μ (r₂Val obs x) (v₂Val obs x) ∧
        argOfPericenter obs.μ (r t) (v t) = argOfPericenter obs.μ (r₁Val obs) (v₁Val obs x) ∧
        argOfPericenter obs.μ (r t) (v t) = argOfPericenter obs.μ (r₂Val obs x) (v₂Val obs x) ∧
        semiMajorAxis obs.μ (r t) (v t) = semiMajorAxis obs.μ (r₁Val obs) (v₁Val obs x) ∧
        semiMajorAxis obs.μ (r t) (v t) = semiMajorAxis obs.μ (r₂Val obs x) (v₂Val obs x)) := by
  refine ⟨existsUnique_isKeplerSolution_univ hμ t₁ hc₁, fun r v hr0 hv0 hsol_kep t ↦ ?_⟩
  exact trajectory_integrals_and_elements_eq obs hμ hr₁ hsol hz₂
    Set.ordConnected_univ hsol_kep trivial trivial hr0 hv0

/-- Combined global trajectory realization, auxiliary range relation `z_2 = \mu / |\mathbf{r}_2|`,
conic-section identity `a (1 - e^2) = p`, and vanishing of the 5-component map `\boldsymbol{\Phi}`
at `(r₁Val obs, v₁Val obs x, r₂Val obs x, v₂Val obs x)` for any real positive solution `x` with
`\mathbf{c}_1 \neq \mathbf{0}` and `\rho_2 \neq 0`. -/
theorem real_pos_solution_orbit_const_and_phi_zero (obs : MixedObservation)
    (hμ : 0 < obs.μ) (hr₁ : obs.r₁ ≠ 0) {x : Fin 6 → ℝ}
    (hsol : SatisfiesReducedSystem obs x) (hz₂ : 0 < x varZ2) (hρ₂ : x varRho2 ≠ 0)
    (hc₁ : angularMomentum (r₁Val obs) (v₁Val obs x) ≠ 0)
    (hE₁ : keplerEnergy obs.μ (r₁Val obs) (v₁Val obs x) ≠ 0) (t₁ : ℝ) :
    (∃! sol : (ℝ → Fin 3 → ℝ) × (ℝ → Fin 3 → ℝ),
      sol.1 t₁ = r₁Val obs ∧ sol.2 t₁ = v₁Val obs x ∧
      IsKeplerSolution obs.μ sol.1 sol.2 Set.univ) ∧
    (r₂Val obs x ≠ 0 ∧ x varZ2 = obs.μ / euclidNorm (r₂Val obs x)) ∧
    semiMajorAxis obs.μ (r₁Val obs) (v₁Val obs x) *
        (1 - eccentricity obs.μ (r₁Val obs) (v₁Val obs x) ^ 2) =
      semiLatusRectum obs.μ (r₁Val obs) (v₁Val obs x) ∧
    (c₁Val obs x - c₂Val obs x = 0 ∧
      phi4 obs.μ obs.q₂ (r₁Val obs) (v₁Val obs x) (r₂Val obs x) (v₂Val obs x) = 0 ∧
      phi5 obs.μ obs.q₂ (r₁Val obs) (v₁Val obs x) (r₂Val obs x) (v₂Val obs x) = 0) := by
  have hr₁_val_ne : (r₁Val obs : Fin 3 → ℝ) ≠ 0 := by rwa [r₁Val_def, liftVec_real]
  rcases (satisfiesReducedSystem_iff obs x).mp hsol with ⟨hc, _, hE⟩
  have ⟨hq5, hq6⟩ := aeval_q5_q6_of_reduced obs x hsol
  refine ⟨existsUnique_isKeplerSolution_univ hμ t₁ hc₁,
    real_pos_solution_z2_eq obs hμ hr₁ hsol hz₂,
    semiMajorAxis_mul_one_sub_eccentricity_sq (ne_of_gt hμ) hr₁_val_ne hE₁,
    (phi_eq_zero_iff_c_q5_q6 obs x hρ₂ hE).mpr ⟨hc, hq5, hq6⟩⟩

/-! ### 4. Concrete Physical Generic Global Circular Kepler Witness -/

private noncomputable def witnessPos (ω : ℝ) (t : ℝ) : Fin 3 → ℝ :=
  (3 : ℝ) • (Real.cos (ω * t) • (![2 / 3, 1 / 3, 2 / 3] : Fin 3 → ℝ) +
    Real.sin (ω * t) • (![-2 / 3, 2 / 3, 1 / 3] : Fin 3 → ℝ))

private noncomputable def witnessVel (ω : ℝ) (t : ℝ) : Fin 3 → ℝ :=
  (3 * ω) • (-Real.sin (ω * t) • (![2 / 3, 1 / 3, 2 / 3] : Fin 3 → ℝ) +
    Real.cos (ω * t) • (![-2 / 3, 2 / 3, 1 / 3] : Fin 3 → ℝ))

private lemma witnessPos_dot_self (ω t : ℝ) :
    witnessPos ω t ⬝ᵥ witnessPos ω t = 9 := by
  let u : Fin 3 → ℝ := ![2 / 3, 1 / 3, 2 / 3]
  let w : Fin 3 → ℝ := ![-2 / 3, 2 / 3, 1 / 3]
  have hu : u ⬝ᵥ u = 1 := by simp [u, dotProduct, Fin.sum_univ_three]; norm_num
  have hw : w ⬝ᵥ w = 1 := by simp [w, dotProduct, Fin.sum_univ_three]; norm_num
  have huw : u ⬝ᵥ w = 0 := by simp [u, w, dotProduct, Fin.sum_univ_three]; norm_num
  have hpos : witnessPos ω t = (3 : ℝ) • (Real.cos (ω * t) • u + Real.sin (ω * t) • w) := rfl
  rw [hpos]
  simp only [smul_dotProduct, dotProduct_smul, add_dotProduct, dotProduct_add, smul_eq_mul,
    hu, hw, huw, dotProduct_comm w u]
  linear_combination (9 : ℝ) * Real.cos_sq_add_sin_sq (ω * t)

private lemma euclidNorm_witnessPos (ω t : ℝ) : euclidNorm (witnessPos ω t) = 3 := by
  have hsq : euclidNorm (witnessPos ω t) ^ 2 = 3 ^ 2 := by
    rw [euclidNorm_sq, witnessPos_dot_self]
    norm_num
  nlinarith [euclidNorm_nonneg (witnessPos ω t)]

private lemma isKeplerSolution_witness {μ : ℝ} (hμ : 0 < μ) :
    let ω : ℝ := Real.sqrt (μ / 27)
    IsKeplerSolution μ (witnessPos ω) (witnessVel ω) Set.univ := by
  dsimp only
  set ω : ℝ := Real.sqrt (μ / 27)
  have hω_sq : ω ^ 2 * 27 = μ := by
    have hsq : ω ^ 2 = μ / 27 := Real.sq_sqrt (by positivity)
    rw [hsq, div_mul_cancel₀ _ (by norm_num)]
  rw [isKeplerSolution_iff]
  intro t _
  have hnorm : euclidNorm (witnessPos ω t) = 3 := euclidNorm_witnessPos ω t
  have hr0 : witnessPos ω t ≠ 0 := by
    intro h0
    rw [h0, (euclidNorm_eq_zero_iff 0).mpr rfl] at hnorm
    norm_num at hnorm
  have harg : HasDerivAt (fun s : ℝ ↦ ω * s) ω t := by
    simpa using (hasDerivAt_id t).const_mul ω
  have hcos : HasDerivAt (fun s : ℝ ↦ Real.cos (ω * s)) (-Real.sin (ω * t) * ω) t :=
    (Real.hasDerivAt_cos (ω * t)).comp t harg
  have hsin : HasDerivAt (fun s : ℝ ↦ Real.sin (ω * s)) (Real.cos (ω * t) * ω) t :=
    (Real.hasDerivAt_sin (ω * t)).comp t harg
  have hpos_deriv : HasDerivAt (witnessPos ω) (witnessVel ω t) t := by
    have h1 := ((hcos.smul_const (![2 / 3, 1 / 3, 2 / 3] : Fin 3 → ℝ)).add
      (hsin.smul_const (![-2 / 3, 2 / 3, 1 / 3] : Fin 3 → ℝ))).const_smul (3 : ℝ)
    convert h1 using 1
    · ext s i
      simp only [witnessPos, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
    · ext i
      simp only [witnessVel, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
      ring
  have hvel_deriv : HasDerivAt (witnessVel ω)
      (-(μ / euclidNorm (witnessPos ω t) ^ 3) • witnessPos ω t) t := by
    have h1 := (((hsin.neg).smul_const (![2 / 3, 1 / 3, 2 / 3] : Fin 3 → ℝ)).add
      (hcos.smul_const (![-2 / 3, 2 / 3, 1 / 3] : Fin 3 → ℝ))).const_smul (3 * ω)
    have hfn : witnessVel ω =
        (3 * ω) • ((fun y ↦ (-fun s ↦ Real.sin (ω * s)) y • (![2 / 3, 1 / 3, 2 / 3] : Fin 3 → ℝ)) +
          fun y ↦ Real.cos (ω * y) • (![-2 / 3, 2 / 3, 1 / 3] : Fin 3 → ℝ)) := by
      ext s i
      simp only [witnessVel, Pi.smul_apply, Pi.add_apply, Pi.neg_apply, smul_eq_mul]
    rw [hfn, hnorm]
    convert h1 using 1
    ext i
    simp only [witnessPos, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
    calc
      -(μ / 3 ^ 3) * (3 * (Real.cos (ω * t) * (![2 / 3, 1 / 3, 2 / 3] : Fin 3 → ℝ) i +
          Real.sin (ω * t) * (![-2 / 3, 2 / 3, 1 / 3] : Fin 3 → ℝ) i))
        = -((ω ^ 2 * 27) / 3 ^ 3) *
            (3 * (Real.cos (ω * t) * (![2 / 3, 1 / 3, 2 / 3] : Fin 3 → ℝ) i +
              Real.sin (ω * t) * (![-2 / 3, 2 / 3, 1 / 3] : Fin 3 → ℝ) i)) := by rw [hω_sq]
      _ = 3 * ω * (-(Real.cos (ω * t) * ω) * (![2 / 3, 1 / 3, 2 / 3] : Fin 3 → ℝ) i +
            -Real.sin (ω * t) * ω * (![-2 / 3, 2 / 3, 1 / 3] : Fin 3 → ℝ) i) := by ring
  exact ⟨hr0, hpos_deriv, hvel_deriv⟩

/-- Concrete unconditional physical, generic, and global circular Keplerian orbit witness:
for every `\mu > 0`, `canonicalGenericObs μ` is physical and generic, admits a global circular
Keplerian orbit `(r, v)` on `Set.univ` starting at `\mathbf{r}_1 = (2, 1, 2)` with radius `3` and
non-zero angular momentum, and admits complex solutions to `SatisfiesFullSystem`. -/
theorem exists_physical_generic_kepler_od_witness {μ : ℝ} (hμ : 0 < μ) :
    ∃ obs : MixedObservation, ∃ r v : ℝ → Fin 3 → ℝ,
      obs.IsPhysical ∧ IsGenericObservation obs ∧
      IsKeplerSolution μ r v Set.univ ∧ r 0 = obs.r₁ ∧
      angularMomentum (r 0) (v 0) ≠ 0 ∧
      ∃ z : Fin 6 → ℂ, SatisfiesFullSystem obs z := by
  let ω : ℝ := Real.sqrt (μ / 27)
  have hω_pos : 0 < ω := Real.sqrt_pos.mpr (by positivity)
  have hgen : IsGenericObservation (canonicalGenericObs μ) := canonicalGenericObs_isGeneric hμ
  refine ⟨canonicalGenericObs μ, witnessPos ω, witnessVel ω,
    canonicalGenericObs_isPhysical hμ, hgen, isKeplerSolution_witness hμ, ?_, ?_,
    exists_complex_solution_of_isGeneric (canonicalGenericObs μ) hgen⟩
  · rw [canonicalGenericObs_r₁]
    ext i
    fin_cases i <;> simp [witnessPos] <;> norm_num
  · intro hc0
    have h0 := congr_fun hc0 0
    simp only [angularMomentum_apply, witnessPos, witnessVel, mul_zero,
      Real.cos_zero, Real.sin_zero, neg_zero, one_smul, zero_smul, add_zero, zero_add,
      cross_apply, Matrix.smul_cons, Matrix.smul_empty, smul_eq_mul,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, Pi.zero_apply] at h0
    linarith

/-- Concrete unconditional joint non-vacuity witness for real positive Keplerian orbit
determination: for every `\mu > 0`, there exist a physical `MixedObservation` with gravitational
parameter `\mu`, a global circular Keplerian trajectory `(r, v)` on `Set.univ`, two distinct
epochs `t₁ ≠ t₂`, and a real positive state `x : Fin 6 → ℝ` matching the topocentric position and
velocity decompositions at both epochs with `\rho_2 > 0`, `z_2 > 0`, non-zero angular momentum,
non-zero energy, and `SatisfiesFullSystem obs x`. -/
theorem exists_physical_kepler_real_pos_od_witness {μ : ℝ} (hμ : 0 < μ) :
    ∃ obs : MixedObservation, ∃ r v : ℝ → Fin 3 → ℝ,
      ∃ t₁ t₂ : ℝ, ∃ ρdot₁ ξ₁ ζ₁ ρ₂ ρdot₂ : ℝ,
      obs.μ = μ ∧ obs.IsPhysical ∧ IsKeplerSolution μ r v Set.univ ∧ t₁ ≠ t₂ ∧ 0 < ρ₂ ∧
      r t₁ = obs.r₁ ∧
      v t₁ = obs.qdot₁ + ρdot₁ • obs.erho₁ + ξ₁ • obs.ealpha₁ + ζ₁ • obs.edelta₁ ∧
      r t₂ = obs.q₂ + ρ₂ • obs.erho₂ ∧
      v t₂ = obs.qdot₂ + ρdot₂ • obs.erho₂ + ρ₂ • obs.eperp₂ ∧
      let z₂ : ℝ := obs.μ / euclidNorm (r t₂)
      let x : Fin 6 → ℝ := ![ρdot₁, ρdot₂, ξ₁, z₂, ζ₁, ρ₂]
      0 < x varZ2 ∧ x varRho2 ≠ 0 ∧
      SatisfiesFullSystem obs x ∧ SatisfiesReducedSystem obs x ∧
      angularMomentum (r₁Val obs) (v₁Val obs x) ≠ 0 ∧
      keplerEnergy obs.μ (r₁Val obs) (v₁Val obs x) ≠ 0 := by
  let ω : ℝ := Real.sqrt μ
  have hω_pos : 0 < ω := Real.sqrt_pos.mpr hμ
  have hω_sq : ω ^ 2 = μ := Real.sq_sqrt (le_of_lt hμ)
  let u : Fin 3 → ℝ := ![1, 0, 0]
  let w : Fin 3 → ℝ := ![0, 1, 0]
  have hu : u ⬝ᵥ u = 1 := by simp [u, dotProduct, Fin.sum_univ_three]
  have hw : w ⬝ᵥ w = 1 := by simp [w, dotProduct, Fin.sum_univ_three]
  have huw : u ⬝ᵥ w = 0 := by simp [u, w, dotProduct, Fin.sum_univ_three]
  have hsol : IsKeplerSolution μ (circularKeplerPos 1 ω u w)
      (circularKeplerVel 1 ω u w) Set.univ :=
    isKeplerSolution_circular zero_lt_one (by simpa [one_pow, mul_one] using hω_sq) hu hw huw
  let obs : MixedObservation :=
    { μ := μ
      pos₁ := ⟨0, 0, 1⟩
      att₂ := ⟨Real.pi / 2, 0, ω, 0⟩
      q₁ := 0
      qdot₁ := 0
      q₂ := 0
      qdot₂ := 0 }
  have hr₁_eq : obs.r₁ = ![1, 0, 0] := by
    ext i
    fin_cases i <;> simp [obs, MixedObservation.r₁_def, MixedObservation.erho₁_def]
  have hphys : obs.IsPhysical := by
    rw [obs.isPhysical_iff, TopocentricPosition.isPhysical_iff, OpticalAttributable.isPhysical_iff]
    dsimp only [obs]
    refine ⟨hμ, ⟨by linarith [Real.pi_pos], Real.pi_pos, by linarith [Real.pi_pos],
      by linarith [Real.pi_pos], zero_lt_one⟩,
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos], by linarith [Real.pi_pos],
      by linarith [Real.pi_pos]⟩, ?_⟩
    intro h0
    have h := congr_fun (hr₁_eq.symm.trans h0) 0
    norm_num at h
  let t₁ : ℝ := 0
  let t₂ : ℝ := Real.pi / (2 * ω)
  have ht₁₂ : t₁ ≠ t₂ := ne_of_lt (div_pos Real.pi_pos (by positivity))
  have hωt₂ : ω * t₂ = Real.pi / 2 := by
    dsimp [t₂]
    field_simp [ne_of_gt hω_pos]
  have hr_t₁ : circularKeplerPos 1 ω u w t₁ = obs.r₁ := by
    rw [hr₁_eq]
    ext i
    fin_cases i <;> simp [circularKeplerPos_def, t₁, u, w]
  have hv_t₁ : circularKeplerVel 1 ω u w t₁ =
      obs.qdot₁ + (0 : ℝ) • obs.erho₁ + ω • obs.ealpha₁ + (0 : ℝ) • obs.edelta₁ := by
    ext i
    fin_cases i <;>
      simp [circularKeplerVel_def, obs, t₁, u, w, MixedObservation.erho₁_def,
        MixedObservation.ealpha₁_def, MixedObservation.edelta₁_def]
  have hr_t₂ : circularKeplerPos 1 ω u w t₂ = obs.q₂ + (1 : ℝ) • obs.erho₂ := by
    ext i
    fin_cases i <;>
      simp [circularKeplerPos_def, obs, hωt₂, u, w, MixedObservation.erho₂_def]
  have hv_t₂ : circularKeplerVel 1 ω u w t₂ =
      obs.qdot₂ + (0 : ℝ) • obs.erho₂ + (1 : ℝ) • obs.eperp₂ := by
    ext i
    fin_cases i <;>
      simp [circularKeplerVel_def, obs, hωt₂, u, w, MixedObservation.erho₂_def,
        MixedObservation.eperp₂_def, perpRate_def]
  have hfwd := keplerTrajectory_satisfiesFullSystem obs hμ Set.ordConnected_univ hsol
    trivial trivial hr_t₁ hv_t₁ hr_t₂ hv_t₂
  refine ⟨obs, circularKeplerPos 1 ω u w, circularKeplerVel 1 ω u w,
    t₁, t₂, 0, ω, 0, 1, 0, rfl, hphys, hsol, ht₁₂, zero_lt_one,
    hr_t₁, hv_t₁, hr_t₂, hv_t₂, ?_, one_ne_zero, hfwd.2.1, hfwd.2.2.1, ?_, ?_⟩
  · exact hfwd.1
  · intro hc0
    have hst := state_eq_trajectory_at_epochs obs hr_t₁ hv_t₁ hr_t₂ hv_t₂
      (z₂ := obs.μ / euclidNorm (circularKeplerPos 1 ω u w t₂))
    have hc2 := congr_fun hc0 2
    rw [hst.1, hst.2.1] at hc2
    simp only [angularMomentum_apply, circularKeplerPos_def, circularKeplerVel_def, t₁, mul_zero,
      Real.cos_zero, Real.sin_zero, neg_zero, one_smul, zero_smul, add_zero, zero_add, one_mul,
      cross_apply, u, w, Matrix.smul_cons, Matrix.smul_empty, smul_eq_mul, mul_one, mul_zero,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, sub_zero, Pi.zero_apply] at hc2
    linarith
  · have hst := state_eq_trajectory_at_epochs obs hr_t₁ hv_t₁ hr_t₂ hv_t₂
      (z₂ := obs.μ / euclidNorm (circularKeplerPos 1 ω u w t₂))
    rw [hst.1, hst.2.1, keplerEnergy_def]
    have hnorm1 : euclidNorm (circularKeplerPos 1 ω u w t₁) = 1 := by
      have hsq : euclidNorm (circularKeplerPos 1 ω u w t₁) ^ 2 = 1 ^ 2 := by
        rw [euclidNorm_sq]
        simp [circularKeplerPos_def, t₁, u, w, dotProduct, Fin.sum_univ_three]
      nlinarith [euclidNorm_nonneg (circularKeplerPos 1 ω u w t₁)]
    have hvdot : circularKeplerVel 1 ω u w t₁ ⬝ᵥ circularKeplerVel 1 ω u w t₁ = μ := by
      simp [circularKeplerVel_def, t₁, u, w, dotProduct, Fin.sum_univ_three, ← sq, hω_sq]
    rw [hnorm1, hvdot, div_one]
    change (1 / 2 : ℝ) * μ - μ ≠ 0
    linarith

end

end Papers.arxiv_2312_14764
