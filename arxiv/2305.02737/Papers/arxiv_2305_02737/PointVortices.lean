module

/- Source paper attribution (adapted work):
Creators: Gil Marques, Marco Martins Afonso, Sílvio Gama.
Title: Tracking Point Vortices and Circulations via Advected Passive Particles: an Estimation
Approach.
Source: arXiv:2305.02737 (v1), https://arxiv.org/abs/2305.02737v1 (arXiv math.OC, 2023-05-04).
Copyright: Copyright © 2023 Gil Marques, Marco Martins Afonso, Sílvio Gama.
License: Creative Commons Attribution 4.0 International (CC BY 4.0),
https://creativecommons.org/licenses/by/4.0/ (legalcode:
https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (see
Section 5).
Modifications: Adapted in this AI-generated Lean 4 formalization; modifications were made, and
no endorsement by the authors is implied. -/

public import Papers.arxiv_2305_02737.Defs

import Mathlib.Analysis.Calculus.Deriv.Star
import TauCeti.Analysis.Calculus.MeanValue

/-!
# Point Vortices, Singular Vorticity, and Advected Passive Particles

Formalization of the singular point-vortex vorticity measure, conjugate Kirchhoff dynamics, single
point-vortex stationarity, advected passive-particle dynamics, and same-sign vortex confinement
from Section 2 (, lines 65–90 of `root.tex`) and
Section 5 (line 237) of Marques, Martins Afonso, and Gama (`arXiv:2305.02737v1`).

## Main declarations

* **Singular point-vortex vorticity measure**:
  `Papers.arxiv_2305_02737.pointVortexVorticityMeasure_apply`,
  `Papers.arxiv_2305_02737.pointVortexVorticityMeasure_univ`,
  `Papers.arxiv_2305_02737.pointVortexVorticityMeasure_zero`,
  `Papers.arxiv_2305_02737.pointVortexVorticityMeasure_empty`.
* **Conjugate Kirchhoff point-vortex ODE**:
  `Papers.arxiv_2305_02737.star_conjKirchhoffRHS_eq_kirchhoffVelocity`,
  `Papers.arxiv_2305_02737.conjKirchhoffRHS_eq_star_kirchhoffVelocity`,
  `Papers.arxiv_2305_02737.isKirchhoffVortexTrajectoryOn_iff_conj`.
* **Single point-vortex stationarity and time-independent velocity field**:
  `Papers.arxiv_2305_02737.kirchhoffVelocity_of_subsingleton`,
  `Papers.arxiv_2305_02737.isKirchhoffVortexTrajectoryOn_const_of_subsingleton`,
  `Papers.arxiv_2305_02737.eq_of_isKirchhoffVortexTrajectoryOn_of_subsingleton`,
  `Papers.arxiv_2305_02737.passiveParticleVelocity_eq_of_subsingleton`.
* **Advected passive particles and zero-circulation embedding**:
  `Papers.arxiv_2305_02737.star_conjPassiveParticleRHS_eq_passiveParticleVelocity`,
  `Papers.arxiv_2305_02737.conjPassiveParticleRHS_eq_star_passiveParticleVelocity`,
  `Papers.arxiv_2305_02737.isPassiveParticleTrajectoryOn_iff_conj`,
  `Papers.arxiv_2305_02737.kirchhoffVelocity_sum_elim_zero_inl`,
  `Papers.arxiv_2305_02737.kirchhoffVelocity_sum_elim_zero_inr`,
  `Papers.arxiv_2305_02737.isKirchhoffVortexTrajectoryOn_sum_elim_zero_iff`,
  `Papers.arxiv_2305_02737.isKirchhoffVortexTrajectoryOn_sum_elim_zero_unit_iff`.
* **Same-sign confinement and uniform pairwise separation**:
  `Papers.arxiv_2305_02737.norm_sq_le_of_sameSign`,
  `Papers.arxiv_2305_02737.norm_sub_ge_pos_of_sameSign` (and `_of_pos` / `_of_neg` corollaries).

## Source correspondence

* Source file: `root.tex` (`arXiv:2305.02737v1`).
* Section 2 (, lines 65–90):
  - Eq. (2) (lines 65–70): `Papers.arxiv_2305_02737.pointVortexVorticityMeasure` and its
    evaluation API (`pointVortexVorticityMeasure_apply`, `pointVortexVorticityMeasure_univ`,
    `pointVortexVorticityMeasure_zero`, `pointVortexVorticityMeasure_empty`).
  - Line 76 (single point vortex stationarity and time-independent induced velocity field):
    `Papers.arxiv_2305_02737.kirchhoffVelocity_of_subsingleton`,
    `Papers.arxiv_2305_02737.isKirchhoffVortexTrajectoryOn_const_of_subsingleton`,
    `Papers.arxiv_2305_02737.eq_of_isKirchhoffVortexTrajectoryOn_of_subsingleton`,
    `Papers.arxiv_2305_02737.passiveParticleVelocity_eq_of_subsingleton`.
  - Eq. (3) (, lines 78–84): `Papers.arxiv_2305_02737.conjKirchhoffRHS`,
    `Papers.arxiv_2305_02737.isKirchhoffVortexTrajectoryOn_iff_conj`.
  - Eq. (4) (, lines 86–90):
    `Papers.arxiv_2305_02737.passiveParticleVelocity`,
    `Papers.arxiv_2305_02737.conjPassiveParticleRHS`,
    `Papers.arxiv_2305_02737.IsPassiveParticleTrajectoryOn`,
    `Papers.arxiv_2305_02737.isKirchhoffVortexTrajectoryOn_sum_elim_zero_iff`,
    `Papers.arxiv_2305_02737.isKirchhoffVortexTrajectoryOn_sum_elim_zero_unit_iff`.
* Section 5 (, line 237, same-sign vortex confinement):
  `Papers.arxiv_2305_02737.norm_sq_le_of_sameSign`,
  `Papers.arxiv_2305_02737.norm_sub_ge_pos_of_sameSign`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2305_02737

open TauCeti.PDE
open Set

/-! ### 1. Singular point-vortex vorticity measure -/

section SingularVorticity

/-- Evaluation of the singular point-vortex vorticity measure on a subset `A ⊆ ℂ`. -/
@[simp, grind =]
theorem pointVortexVorticityMeasure_apply {ι : Type*} [Fintype ι]
    (Γ : ι → ℝ) (z : ι → ℂ) (A : Set ℂ) :
    pointVortexVorticityMeasure Γ z A =
      ∑ v : ι, @ite ℝ (MeasurableSet A ∧ z v ∈ A) (Classical.propDecidable _) (Γ v) 0 := by
  classical
  rw [pointVortexVorticityMeasure_def, FunLike.coe_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  by_cases hA : MeasurableSet A
  · by_cases hv : z v ∈ A
    · simp [MeasureTheory.VectorMeasure.dirac_apply_of_mem hA hv, hA, hv]
    · simp [MeasureTheory.VectorMeasure.dirac_apply_of_notMem hv, hv]
  · simp [MeasureTheory.VectorMeasure.not_measurable _ hA, hA]

/-- Total mass of the point-vortex vorticity measure over `ℂ` equals the total circulation. -/
theorem pointVortexVorticityMeasure_univ {ι : Type*} [Fintype ι] (Γ : ι → ℝ) (z : ι → ℂ) :
    pointVortexVorticityMeasure Γ z Set.univ = totalCirculation Γ := by
  rw [pointVortexVorticityMeasure_apply, totalCirculation_apply]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  simp [MeasurableSet.univ]

/-- The point-vortex vorticity measure vanishes identically when all circulations are zero. -/
@[simp, grind =]
theorem pointVortexVorticityMeasure_zero {ι : Type*} [Fintype ι] (z : ι → ℂ) :
    pointVortexVorticityMeasure (0 : ι → ℝ) z = 0 := by
  rw [pointVortexVorticityMeasure_def]
  simp [MeasureTheory.VectorMeasure.dirac_zero]

/-- The point-vortex vorticity measure assigns mass zero to the empty set. -/
theorem pointVortexVorticityMeasure_empty {ι : Type*} [Fintype ι] (Γ : ι → ℝ) (z : ι → ℂ) :
    pointVortexVorticityMeasure Γ z ∅ = 0 := by
  simp

end SingularVorticity

/-! ### 2. Conjugate Kirchhoff velocity and single-vortex stationarity -/

section ConjugateKirchhoff

private lemma star_inv_two_pi_I_mul_div (γ : ℝ) (w : ℂ) :
    star ((2 * Real.pi * Complex.I)⁻¹ * ((γ : ℂ) / w)) = γ • planarBiotSavartKernel w := by
  rw [planarBiotSavartKernel_def]
  rcases eq_or_ne w 0 with rfl | hw
  · simp
  · have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have hconj_w : starRingEnd ℂ w ≠ 0 := star_ne_zero.mpr hw
    have hnorm2 : (‖w‖ : ℂ) ^ 2 = w * starRingEnd ℂ w := by
      rw [← Complex.ofReal_pow, Complex.sq_norm, Complex.mul_conj]
    have hnorm2_ne : (‖w‖ : ℂ) ^ 2 ≠ 0 := by
      rw [hnorm2]; exact mul_ne_zero hw hconj_w
    simp only [star_mul, star_inv₀, star_div₀, Complex.star_def, map_ofNat,
      Complex.conj_ofReal, Complex.conj_I, Complex.real_smul]
    rw [hnorm2]
    field_simp
    rw [Complex.I_sq]
    ring

/-- Complex conjugation of `conjKirchhoffRHS` equals `kirchhoffVelocity`. -/
theorem star_conjKirchhoffRHS_eq_kirchhoffVelocity {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Γ : ι → ℝ) (z : ι → ℂ) (v : ι) :
    star (conjKirchhoffRHS Γ z v) = kirchhoffVelocity Γ z v := by
  rw [conjKirchhoffRHS_def, kirchhoffVelocity_eq_sum_erase, Finset.mul_sum, star_sum]
  exact Finset.sum_congr rfl fun s _ ↦ star_inv_two_pi_I_mul_div (Γ s) (z v - z s)

/-- `conjKirchhoffRHS` equals the complex conjugate of `kirchhoffVelocity`. -/
theorem conjKirchhoffRHS_eq_star_kirchhoffVelocity {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Γ : ι → ℝ) (z : ι → ℂ) (v : ι) :
    conjKirchhoffRHS Γ z v = star (kirchhoffVelocity Γ z v) := by
  rw [← star_conjKirchhoffRHS_eq_kirchhoffVelocity, star_star]

/-- Conjugate-ODE equivalence for Kirchhoff point-vortex trajectories on `J`. -/
theorem isKirchhoffVortexTrajectoryOn_iff_conj {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Γ : ι → ℝ} {J : Set ℝ} {z : ℝ → ι → ℂ} :
    IsKirchhoffVortexTrajectoryOn Γ J z ↔
      (∀ t ∈ J, Pairwise fun j k ↦ z t j ≠ z t k) ∧
        ∀ t ∈ J, ∀ v : ι,
          HasDerivWithinAt (fun s ↦ star (z s v)) (conjKirchhoffRHS Γ (z t) v) J t := by
  rw [isKirchhoffVortexTrajectoryOn_iff]
  refine and_congr_right fun _ ↦ forall₂_congr fun t _ ↦ forall_congr' fun v ↦ ?_
  constructor
  · intro hd
    rw [conjKirchhoffRHS_eq_star_kirchhoffVelocity]
    exact hd.star
  · intro hd
    have hss := hd.star
    simp only [star_star, star_conjKirchhoffRHS_eq_kirchhoffVelocity] at hss
    exact hss

/-- In a system with at most one point vortex, the Kirchhoff velocity vanishes identically. -/
theorem kirchhoffVelocity_of_subsingleton {ι : Type*} [Fintype ι] [Subsingleton ι]
    (Γ : ι → ℝ) (z : ι → ℂ) (v : ι) :
    kirchhoffVelocity Γ z v = 0 := by
  rw [kirchhoffVelocity_apply]
  exact Finset.sum_eq_zero fun k _ ↦ by
    rw [Subsingleton.elim k v, sub_self, planarBiotSavartKernel_zero, smul_zero]

/-- Any constant position is a Kirchhoff trajectory when there is at most one vortex. -/
theorem isKirchhoffVortexTrajectoryOn_const_of_subsingleton {ι : Type*} [Fintype ι] [Subsingleton ι]
    (Γ : ι → ℝ) (J : Set ℝ) (z₀ : ι → ℂ) :
    IsKirchhoffVortexTrajectoryOn Γ J (fun _ ↦ z₀) := by
  rw [isKirchhoffVortexTrajectoryOn_iff]
  refine ⟨fun _ _ j k hjk ↦ absurd (Subsingleton.elim j k) hjk, fun t _ v ↦ ?_⟩
  rw [kirchhoffVelocity_of_subsingleton]
  exact hasDerivWithinAt_const t J (z₀ v)

/-- A single isolated point vortex remains stationary along any Kirchhoff trajectory on a convex
time set `J`. -/
theorem eq_of_isKirchhoffVortexTrajectoryOn_of_subsingleton {ι : Type*} [Fintype ι] [Subsingleton ι]
    {Γ : ι → ℝ} {J : Set ℝ} {z : ℝ → ι → ℂ}
    (hz : IsKirchhoffVortexTrajectoryOn Γ J z) (hJ : Convex ℝ J)
    {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ J) (ht₂ : t₂ ∈ J) :
    z t₁ = z t₂ := by
  ext v
  refine hJ.isPreconnected.eq_of_hasDerivWithinAt_zero (f := fun s ↦ z s v) (fun s hs ↦ ?_) ht₁ ht₂
  have hd := hz.hasDerivWithinAt hs v
  rwa [kirchhoffVelocity_of_subsingleton] at hd

/-- In a system with at most one point vortex along a Kirchhoff trajectory on a convex time set
`J`, the induced velocity field `passiveParticleVelocity Γ (z_v t) w` is time-independent on
`J`. -/
theorem passiveParticleVelocity_eq_of_subsingleton {ι : Type*} [Fintype ι] [Subsingleton ι]
    {Γ : ι → ℝ} {J : Set ℝ} {z_v : ℝ → ι → ℂ}
    (hz : IsKirchhoffVortexTrajectoryOn Γ J z_v) (hJ : Convex ℝ J)
    {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ J) (ht₂ : t₂ ∈ J) (w : ℂ) :
    passiveParticleVelocity Γ (z_v t₁) w = passiveParticleVelocity Γ (z_v t₂) w := by
  rw [eq_of_isKirchhoffVortexTrajectoryOn_of_subsingleton hz hJ ht₁ ht₂]

end ConjugateKirchhoff

/-! ### 3. Advected passive particles and zero-circulation embedding -/

section PassiveParticles

/-- Invariance of `passiveParticleVelocity` under reindexing of the point vortices. -/
theorem passiveParticleVelocity_comp_perm {ι ι' : Type*} [Fintype ι] [Fintype ι']
    (e : ι' ≃ ι) (Γ : ι → ℝ) (z_v : ι → ℂ) (w : ℂ) :
    passiveParticleVelocity (Γ ∘ e) (z_v ∘ e) w = passiveParticleVelocity Γ z_v w := by
  simp only [passiveParticleVelocity_apply, Function.comp_apply]
  exact Equiv.sum_comp e fun v ↦ Γ v • planarBiotSavartKernel (w - z_v v)

/-- Additivity of `passiveParticleVelocity` in the circulation vector `Γ`. -/
theorem passiveParticleVelocity_add_Γ {ι : Type*} [Fintype ι]
    (Γ₁ Γ₂ : ι → ℝ) (z_v : ι → ℂ) (w : ℂ) :
    passiveParticleVelocity (Γ₁ + Γ₂) z_v w =
      passiveParticleVelocity Γ₁ z_v w + passiveParticleVelocity Γ₂ z_v w := by
  simp only [passiveParticleVelocity_apply, Pi.add_apply, add_smul, Finset.sum_add_distrib]

/-- Scalar homogeneity of `passiveParticleVelocity` in the circulation vector `Γ`. -/
theorem passiveParticleVelocity_smul_Γ {ι : Type*} [Fintype ι]
    (c : ℝ) (Γ : ι → ℝ) (z_v : ι → ℂ) (w : ℂ) :
    passiveParticleVelocity (c • Γ) z_v w = c • passiveParticleVelocity Γ z_v w := by
  simp only [passiveParticleVelocity_apply, Pi.smul_apply, smul_eq_mul, Finset.smul_sum, smul_smul]

/-- Complex conjugation of `conjPassiveParticleRHS` equals `passiveParticleVelocity`. -/
theorem star_conjPassiveParticleRHS_eq_passiveParticleVelocity {ι : Type*} [Fintype ι]
    (Γ : ι → ℝ) (z_v : ι → ℂ) (w : ℂ) :
    star (conjPassiveParticleRHS Γ z_v w) = passiveParticleVelocity Γ z_v w := by
  rw [conjPassiveParticleRHS_def, passiveParticleVelocity_apply, Finset.mul_sum, star_sum]
  exact Finset.sum_congr rfl fun v _ ↦ star_inv_two_pi_I_mul_div (Γ v) (w - z_v v)

/-- `conjPassiveParticleRHS` equals the complex conjugate of `passiveParticleVelocity`. -/
theorem conjPassiveParticleRHS_eq_star_passiveParticleVelocity {ι : Type*} [Fintype ι]
    (Γ : ι → ℝ) (z_v : ι → ℂ) (w : ℂ) :
    conjPassiveParticleRHS Γ z_v w = star (passiveParticleVelocity Γ z_v w) := by
  rw [← star_conjPassiveParticleRHS_eq_passiveParticleVelocity, star_star]

/-- Conjugate-ODE characterization of `IsPassiveParticleTrajectoryOn`. -/
theorem isPassiveParticleTrajectoryOn_iff_conj {ι κ : Type*} [Fintype ι]
    {Γ : ι → ℝ} {z_v : ℝ → ι → ℂ} {J : Set ℝ} {z_p : ℝ → κ → ℂ} :
    IsPassiveParticleTrajectoryOn Γ z_v J z_p ↔
      (∀ t ∈ J, ∀ p : κ, ∀ v : ι, z_p t p ≠ z_v t v) ∧
        ∀ t ∈ J, ∀ p : κ,
          HasDerivWithinAt (fun s ↦ star (z_p s p))
            (conjPassiveParticleRHS Γ (z_v t) (z_p t p)) J t := by
  rw [isPassiveParticleTrajectoryOn_iff]
  refine and_congr_right fun _ ↦ forall₂_congr fun t _ ↦ forall_congr' fun p ↦ ?_
  constructor
  · intro hd
    rw [conjPassiveParticleRHS_eq_star_passiveParticleVelocity]
    exact hd.star
  · intro hd
    have hss := hd.star
    simp only [star_star, star_conjPassiveParticleRHS_eq_passiveParticleVelocity] at hss
    exact hss

/-- Non-collision of a passive particle with any point vortex at any time `t ∈ J`. -/
theorem IsPassiveParticleTrajectoryOn.ne_vortex {ι κ : Type*} [Fintype ι]
    {Γ : ι → ℝ} {z_v : ℝ → ι → ℂ} {J : Set ℝ} {z_p : ℝ → κ → ℂ}
    (hz : IsPassiveParticleTrajectoryOn Γ z_v J z_p) {t : ℝ} (ht : t ∈ J) (p : κ) (v : ι) :
    z_p t p ≠ z_v t v :=
  (isPassiveParticleTrajectoryOn_iff.mp hz).1 t ht p v

/-- Pointwise differential equation `z_p'(t) = passiveParticleVelocity Γ (z_v t) (z_p t p)` within
`J` along a passive particle trajectory. -/
theorem IsPassiveParticleTrajectoryOn.hasDerivWithinAt {ι κ : Type*} [Fintype ι]
    {Γ : ι → ℝ} {z_v : ℝ → ι → ℂ} {J : Set ℝ} {z_p : ℝ → κ → ℂ}
    (hz : IsPassiveParticleTrajectoryOn Γ z_v J z_p) {t : ℝ} (ht : t ∈ J) (p : κ) :
    HasDerivWithinAt (fun s ↦ z_p s p) (passiveParticleVelocity Γ (z_v t) (z_p t p)) J t :=
  (isPassiveParticleTrajectoryOn_iff.mp hz).2 t ht p

/-- Restriction of a passive particle trajectory from `J₂` to any subset `J₁ ⊆ J₂`. -/
theorem IsPassiveParticleTrajectoryOn.mono {ι κ : Type*} [Fintype ι]
    {Γ : ι → ℝ} {z_v : ℝ → ι → ℂ} {J₁ J₂ : Set ℝ} {z_p : ℝ → κ → ℂ}
    (hz : IsPassiveParticleTrajectoryOn Γ z_v J₂ z_p) (hJ : J₁ ⊆ J₂) :
    IsPassiveParticleTrajectoryOn Γ z_v J₁ z_p :=
  isPassiveParticleTrajectoryOn_iff.mpr
    ⟨fun _ ht ↦ hz.ne_vortex (hJ ht), fun _ ht p ↦ (hz.hasDerivWithinAt (hJ ht) p).mono hJ⟩

/-- Invariance of `IsPassiveParticleTrajectoryOn` under reindexing of the point vortices. -/
theorem IsPassiveParticleTrajectoryOn.comp_perm_vortex {ι ι' κ : Type*}
    [Fintype ι] [Fintype ι'] {Γ : ι → ℝ} {z_v : ℝ → ι → ℂ} {J : Set ℝ} {z_p : ℝ → κ → ℂ}
    (hz : IsPassiveParticleTrajectoryOn Γ z_v J z_p) (e : ι' ≃ ι) :
    IsPassiveParticleTrajectoryOn (Γ ∘ e) (fun t ↦ z_v t ∘ e) J z_p := by
  rw [isPassiveParticleTrajectoryOn_iff] at hz ⊢
  refine ⟨fun t ht p v' ↦ hz.1 t ht p (e v'), fun t ht p ↦ ?_⟩
  rw [passiveParticleVelocity_comp_perm]
  exact hz.2 t ht p

/-- Invariance of `IsPassiveParticleTrajectoryOn` under reindexing of the passive particles. -/
theorem IsPassiveParticleTrajectoryOn.comp_equiv_particle {ι κ κ' : Type*} [Fintype ι]
    {Γ : ι → ℝ} {z_v : ℝ → ι → ℂ} {J : Set ℝ} {z_p : ℝ → κ → ℂ}
    (hz : IsPassiveParticleTrajectoryOn Γ z_v J z_p) (e : κ' ≃ κ) :
    IsPassiveParticleTrajectoryOn Γ z_v J (fun t ↦ z_p t ∘ e) := by
  rw [isPassiveParticleTrajectoryOn_iff] at hz ⊢
  exact ⟨fun t ht p' v ↦ hz.1 t ht (e p') v, fun t ht p' ↦ hz.2 t ht (e p')⟩

/-- Appending zero-circulation particles leaves the Kirchhoff velocity of every vortex unchanged. -/
theorem kirchhoffVelocity_sum_elim_zero_inl {ι κ : Type*} [Fintype ι] [Fintype κ]
    (Γ : ι → ℝ) (z_v : ι → ℂ) (z_p : κ → ℂ) (v : ι) :
    kirchhoffVelocity (Sum.elim Γ (0 : κ → ℝ)) (Sum.elim z_v z_p) (Sum.inl v) =
      kirchhoffVelocity Γ z_v v := by
  rw [kirchhoffVelocity_apply, kirchhoffVelocity_apply, Fintype.sum_sum_type]
  simp

/-- In an augmented point-vortex system where `κ`-indexed particles have zero circulation, the
Kirchhoff velocity at a passive particle equals `passiveParticleVelocity`. -/
theorem kirchhoffVelocity_sum_elim_zero_inr {ι κ : Type*} [Fintype ι] [Fintype κ]
    (Γ : ι → ℝ) (z_v : ι → ℂ) (z_p : κ → ℂ) (p : κ) :
    kirchhoffVelocity (Sum.elim Γ (0 : κ → ℝ)) (Sum.elim z_v z_p) (Sum.inr p) =
      passiveParticleVelocity Γ z_v (z_p p) := by
  rw [kirchhoffVelocity_apply, passiveParticleVelocity_apply, Fintype.sum_sum_type]
  simp

private lemma pairwise_sum_elim_iff {ι κ : Type*} (a : ι → ℂ) (b : κ → ℂ) :
    (Pairwise fun x y : ι ⊕ κ ↦ Sum.elim a b x ≠ Sum.elim a b y) ↔
      (Pairwise fun j k : ι ↦ a j ≠ a k) ∧
        (∀ (p : κ) (v : ι), b p ≠ a v) ∧
        (Pairwise fun p q : κ ↦ b p ≠ b q) := by
  constructor
  · intro h
    refine ⟨fun j k hjk ↦ h (Sum.inl_injective.ne hjk),
      fun p v ↦ h Sum.inr_ne_inl, fun p q hpq ↦ h (Sum.inr_injective.ne hpq)⟩
  · rintro ⟨hv, hcross, hp⟩ x y hxy
    rcases x with j | p <;> rcases y with k | q
    · exact hv fun h ↦ hxy (congrArg Sum.inl h)
    · exact (hcross q j).symm
    · exact hcross p k
    · exact hp fun h ↦ hxy (congrArg Sum.inr h)

/-- A combined system of vortices `(Γ, z_v)` and zero-circulation particles `(0, z_p)` is a
Kirchhoff point-vortex trajectory on `J` if and only if `z_v` is a Kirchhoff vortex trajectory,
`z_p` is an advected passive-particle trajectory, and the passive particles remain pairwise distinct
on `J`. -/
theorem isKirchhoffVortexTrajectoryOn_sum_elim_zero_iff {ι κ : Type*} [Fintype ι] [Fintype κ]
    {Γ : ι → ℝ} {J : Set ℝ} {z_v : ℝ → ι → ℂ} {z_p : ℝ → κ → ℂ} :
    IsKirchhoffVortexTrajectoryOn (Sum.elim Γ (0 : κ → ℝ)) J (fun t ↦ Sum.elim (z_v t) (z_p t)) ↔
      IsKirchhoffVortexTrajectoryOn Γ J z_v ∧
        IsPassiveParticleTrajectoryOn Γ z_v J z_p ∧
        (∀ t ∈ J, Pairwise fun p q : κ ↦ z_p t p ≠ z_p t q) := by
  rw [isKirchhoffVortexTrajectoryOn_iff, isKirchhoffVortexTrajectoryOn_iff,
    isPassiveParticleTrajectoryOn_iff]
  simp_rw [pairwise_sum_elim_iff]
  constructor
  · rintro ⟨hpair, hderiv⟩
    refine ⟨⟨fun t ht ↦ (hpair t ht).1, fun t ht v ↦ ?_⟩,
      ⟨fun t ht ↦ (hpair t ht).2.1, fun t ht p ↦ ?_⟩,
      fun t ht ↦ (hpair t ht).2.2⟩
    · simpa [kirchhoffVelocity_sum_elim_zero_inl] using hderiv t ht (Sum.inl v)
    · simpa [kirchhoffVelocity_sum_elim_zero_inr] using hderiv t ht (Sum.inr p)
  · rintro ⟨⟨hvv, hdv⟩, ⟨hpv, hdp⟩, hpp⟩
    refine ⟨fun t ht ↦ ⟨hvv t ht, hpv t ht, hpp t ht⟩, fun t ht x ↦ ?_⟩
    rcases x with v | p
    · simpa [kirchhoffVelocity_sum_elim_zero_inl] using hdv t ht v
    · simpa [kirchhoffVelocity_sum_elim_zero_inr] using hdp t ht p

/-- A single passive particle (`κ = Unit`) advected by vortices `(Γ, z_v)` is equivalent to a
zero-circulation point vortex in the augmented Kirchhoff system. -/
theorem isKirchhoffVortexTrajectoryOn_sum_elim_zero_unit_iff {ι : Type*} [Fintype ι]
    {Γ : ι → ℝ} {J : Set ℝ} {z_v : ℝ → ι → ℂ} {z_p : ℝ → Unit → ℂ} :
    IsKirchhoffVortexTrajectoryOn (Sum.elim Γ (0 : Unit → ℝ)) J
        (fun t ↦ Sum.elim (z_v t) (z_p t)) ↔
      IsKirchhoffVortexTrajectoryOn Γ J z_v ∧ IsPassiveParticleTrajectoryOn Γ z_v J z_p := by
  rw [isKirchhoffVortexTrajectoryOn_sum_elim_zero_iff]
  simp [Pairwise]

end PassiveParticles

/-! ### 4. Same-sign confinement and uniform pairwise separation -/

section SameSignConfinement

private lemma sameSign_cases {ι : Type*} {Γ : ι → ℝ} (hΓ : ∀ j k : ι, 0 < Γ j * Γ k) :
    (∀ j : ι, 0 < Γ j) ∨ (∀ j : ι, Γ j < 0) := by
  by_cases hne : Nonempty ι
  · obtain ⟨j₀⟩ := hne
    have hsq : 0 < Γ j₀ * Γ j₀ := hΓ j₀ j₀
    have hne0 : Γ j₀ ≠ 0 := by intro h; rw [h, mul_zero] at hsq; exact lt_irrefl 0 hsq
    rcases lt_or_gt_of_ne hne0 with hneg | hpos
    · exact Or.inr fun k ↦ neg_of_mul_pos_right (hΓ j₀ k) hneg.le
    · exact Or.inl fun k ↦ pos_of_mul_pos_right (hΓ j₀ k) hpos.le
  · exact Or.inl fun j ↦ (hne ⟨j⟩).elim

/-- **Same-sign vortex confinement.** When all circulations share the same strict sign
(`∀ j k, 0 < Γ j * Γ k`), every point vortex along a Kirchhoff trajectory on a convex set `J`
remains bounded by `‖z t j‖ ^ 2 ≤ |angularImpulse Γ (z t₀)| / |Γ j|`. -/
theorem norm_sq_le_of_sameSign {ι : Type*} [Fintype ι]
    {Γ : ι → ℝ} {J : Set ℝ} {z : ℝ → ι → ℂ}
    (hΓ : ∀ j k : ι, 0 < Γ j * Γ k) (hJ : Convex ℝ J) {t₀ : ℝ} (ht₀ : t₀ ∈ J)
    (hz : IsKirchhoffVortexTrajectoryOn Γ J z) :
    ∀ t ∈ J, ∀ j : ι, ‖z t j‖ ^ 2 ≤ |angularImpulse Γ (z t₀)| / |Γ j| := by
  intro t ht j
  rcases sameSign_cases hΓ with hpos | hneg
  · have hL_nonneg : 0 ≤ angularImpulse Γ (z t₀) := by
      rw [angularImpulse_apply]
      exact Finset.sum_nonneg fun k _ ↦ mul_nonneg (hpos k).le (sq_nonneg _)
    have hbound := hz.norm_sq_le_inv_mul_angularImpulse hJ (fun k ↦ (hpos k).le) (hpos j) ht ht₀
    rw [abs_of_nonneg hL_nonneg, abs_of_pos (hpos j), div_eq_inv_mul]
    exact hbound
  · have hL_neg : angularImpulse Γ (z t₀) ≤ 0 := by
      rw [angularImpulse_apply]
      exact Finset.sum_nonpos fun k _ ↦ mul_nonpos_of_nonpos_of_nonneg (hneg k).le (sq_nonneg _)
    have hsingle : (-Γ j) * ‖z t j‖ ^ 2 ≤ -angularImpulse Γ (z t) := by
      rw [angularImpulse_apply, ← Finset.sum_neg_distrib]
      refine (Finset.single_le_sum (f := fun k ↦ -(Γ k * ‖z t k‖ ^ 2)) (fun k _ ↦ ?_)
        (Finset.mem_univ j)).trans_eq' ?_
      · rw [← neg_mul]; exact mul_nonneg (neg_nonneg.mpr (hneg k).le) (sq_nonneg _)
      · rw [neg_mul]
    rw [hz.angularImpulse_eq hJ ht ht₀] at hsingle
    rw [abs_of_nonpos hL_neg, abs_of_neg (hneg j)]
    exact (le_div_iff₀ (neg_pos.mpr (hneg j))).mpr (by linarith)

/-- **Positive-circulation confinement corollary.** When `∀ j, 0 < Γ j`, every vortex satisfies
`‖z t j‖ ^ 2 ≤ angularImpulse Γ (z t₀) / Γ j` for all `t, t₀ ∈ J`. -/
theorem norm_sq_le_of_pos {ι : Type*} [Fintype ι]
    {Γ : ι → ℝ} {J : Set ℝ} {z : ℝ → ι → ℂ}
    (hΓ : ∀ j : ι, 0 < Γ j) (hJ : Convex ℝ J) {t₀ : ℝ} (ht₀ : t₀ ∈ J)
    (hz : IsKirchhoffVortexTrajectoryOn Γ J z) :
    ∀ t ∈ J, ∀ j : ι, ‖z t j‖ ^ 2 ≤ angularImpulse Γ (z t₀) / Γ j := by
  intro t ht j
  have hL_nonneg : 0 ≤ angularImpulse Γ (z t₀) := by
    rw [angularImpulse_apply]
    exact Finset.sum_nonneg fun k _ ↦ mul_nonneg (hΓ k).le (sq_nonneg _)
  have h := norm_sq_le_of_sameSign (fun a b ↦ mul_pos (hΓ a) (hΓ b)) hJ ht₀ hz t ht j
  rwa [abs_of_nonneg hL_nonneg, abs_of_pos (hΓ j)] at h

/-- **Negative-circulation confinement corollary.** When `∀ j, Γ j < 0`, every vortex satisfies
`‖z t j‖ ^ 2 ≤ angularImpulse Γ (z t₀) / Γ j` for all `t, t₀ ∈ J`. -/
theorem norm_sq_le_of_neg {ι : Type*} [Fintype ι]
    {Γ : ι → ℝ} {J : Set ℝ} {z : ℝ → ι → ℂ}
    (hΓ : ∀ j : ι, Γ j < 0) (hJ : Convex ℝ J) {t₀ : ℝ} (ht₀ : t₀ ∈ J)
    (hz : IsKirchhoffVortexTrajectoryOn Γ J z) :
    ∀ t ∈ J, ∀ j : ι, ‖z t j‖ ^ 2 ≤ angularImpulse Γ (z t₀) / Γ j := by
  intro t ht j
  have hL_nonpos : angularImpulse Γ (z t₀) ≤ 0 := by
    rw [angularImpulse_apply]
    exact Finset.sum_nonpos fun k _ ↦ mul_nonpos_of_nonpos_of_nonneg (hΓ k).le (sq_nonneg _)
  have h := norm_sq_le_of_sameSign (fun a b ↦ mul_pos_of_neg_of_neg (hΓ a) (hΓ b)) hJ ht₀ hz t ht j
  rwa [abs_of_nonpos hL_nonpos, abs_of_neg (hΓ j), neg_div_neg_eq] at h

/-- **Uniform pairwise separation for same-sign vortices.** When all circulations share the same
strict sign (`∀ j k, 0 < Γ j * Γ k`), conservation of angular impulse and the Kirchhoff Hamiltonian
ensures a uniform positive lower bound `d > 0` on all inter-vortex distances `‖z t j - z t k‖`
across the entire convex time set `J`. -/
theorem norm_sub_ge_pos_of_sameSign {ι : Type*} [Fintype ι]
    {Γ : ι → ℝ} {J : Set ℝ} {z : ℝ → ι → ℂ}
    (hΓ : ∀ j k : ι, 0 < Γ j * Γ k) (hJ : Convex ℝ J) {t₀ : ℝ} (ht₀ : t₀ ∈ J)
    (hz : IsKirchhoffVortexTrajectoryOn Γ J z) :
    ∃ d > 0, ∀ t ∈ J, ∀ j k : ι, j ≠ k → d ≤ ‖z t j - z t k‖ := by
  classical
  rcases subsingleton_or_nontrivial ι with hsub | hnontriv
  · exact ⟨1, one_pos, fun _ _ j k hjk ↦ absurd (Subsingleton.elim j k) hjk⟩
  · have hne : (Finset.univ : Finset ι).Nonempty := Finset.univ_nonempty
    let m : ℝ := Finset.univ.inf' hne fun j ↦ |Γ j|
    have hm_pos : 0 < m := by
      rw [Finset.lt_inf'_iff]
      intro j _
      have hj : Γ j ≠ 0 := by
        intro h0
        have hsq := hΓ j j
        rw [h0, mul_zero] at hsq
        exact lt_irrefl 0 hsq
      exact abs_pos.mpr hj
    have hm_le : ∀ j : ι, m ≤ |Γ j| := fun j ↦ Finset.inf'_le (fun k ↦ |Γ k|) (Finset.mem_univ j)
    let R : ℝ := Real.sqrt (|angularImpulse Γ (z t₀)| / m) + 1
    have hR_pos : 0 < R := by positivity
    let B : ℝ := 2 * R
    have hB_pos : 0 < B := by positivity
    have hconf := norm_sq_le_of_sameSign hΓ hJ ht₀ hz
    have hnorm_le_R : ∀ t ∈ J, ∀ j : ι, ‖z t j‖ ≤ R := fun t ht j ↦ by
      have h1 : ‖z t j‖ ^ 2 ≤ |angularImpulse Γ (z t₀)| / m :=
        (hconf t ht j).trans (div_le_div_of_nonneg_left (abs_nonneg _) hm_pos (hm_le j))
      have h2 : ‖z t j‖ ≤ Real.sqrt (|angularImpulse Γ (z t₀)| / m) :=
        Real.le_sqrt_of_sq_le h1
      linarith
    have hdist_le_B : ∀ t ∈ J, ∀ a b : ι, ‖z t a - z t b‖ ≤ B := fun t ht a b ↦
      (norm_sub_le (z t a) (z t b)).trans (by linarith [hnorm_le_R t ht a, hnorm_le_R t ht b])
    let cLow : ℝ := -(2 * Real.pi)⁻¹ * Real.log B
    let S : ℝ :=
      2 * kirchhoffHamiltonian Γ (z t₀) -
        cLow * ∑ a : ι, ∑ b ∈ Finset.univ.erase a, Γ a * Γ b
    have hterm_nonneg : ∀ t ∈ J, ∀ a b : ι, a ≠ b →
        0 ≤ Γ a * Γ b * (TauCeti.planarNewtonianKernel (z t a - z t b) - cLow) := by
      intro t ht a b hab
      have hpos_d : 0 < ‖z t a - z t b‖ :=
        norm_pos_iff.mpr (sub_ne_zero.mpr (hz.pairwise_ne ht hab))
      have hlog : Real.log ‖z t a - z t b‖ ≤ Real.log B :=
        Real.log_le_log hpos_d (hdist_le_B t ht a b)
      have hG : cLow ≤ TauCeti.planarNewtonianKernel (z t a - z t b) := by
        rw [TauCeti.planarNewtonianKernel_def]
        exact mul_le_mul_of_nonpos_left hlog (neg_nonpos.mpr (by positivity))
      exact mul_nonneg (hΓ a b).le (sub_nonneg.mpr hG)
    have hsum_eq : ∀ t ∈ J,
        (∑ a : ι, ∑ b ∈ Finset.univ.erase a,
          Γ a * Γ b * (TauCeti.planarNewtonianKernel (z t a - z t b) - cLow)) = S := by
      intro t ht
      have h1 : (∑ a : ι, ∑ b ∈ Finset.univ.erase a,
            Γ a * Γ b * (TauCeti.planarNewtonianKernel (z t a - z t b) - cLow)) =
          (∑ a : ι, ∑ b ∈ Finset.univ.erase a,
            Γ a * Γ b * TauCeti.planarNewtonianKernel (z t a - z t b)) -
            cLow * ∑ a : ι, ∑ b ∈ Finset.univ.erase a, Γ a * Γ b := by
        simp_rw [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring
      have hH := kirchhoffHamiltonian_eq_sum_erase Γ (z t)
      have hH2 : ∑ a : ι, ∑ b ∈ Finset.univ.erase a,
          Γ a * Γ b * TauCeti.planarNewtonianKernel (z t a - z t b) =
          2 * kirchhoffHamiltonian Γ (z t) := by linarith
      rw [h1, hH2, hz.kirchhoffHamiltonian_eq hJ ht ht₀]
    let U : ℝ := cLow + S / m ^ 2
    refine ⟨Real.exp (-(2 * Real.pi * U)), Real.exp_pos _, fun t ht j k hjk ↦ ?_⟩
    have hsingle_b :
        Γ j * Γ k * (TauCeti.planarNewtonianKernel (z t j - z t k) - cLow) ≤
          ∑ b ∈ Finset.univ.erase j,
            Γ j * Γ b * (TauCeti.planarNewtonianKernel (z t j - z t b) - cLow) :=
      Finset.single_le_sum (fun b hb ↦ hterm_nonneg t ht j b (Finset.ne_of_mem_erase hb).symm)
        (Finset.mem_erase.mpr ⟨hjk.symm, Finset.mem_univ k⟩)
    have hsingle_a :
        (∑ b ∈ Finset.univ.erase j,
          Γ j * Γ b * (TauCeti.planarNewtonianKernel (z t j - z t b) - cLow)) ≤
          ∑ a : ι, ∑ b ∈ Finset.univ.erase a,
            Γ a * Γ b * (TauCeti.planarNewtonianKernel (z t a - z t b) - cLow) :=
      Finset.single_le_sum (fun a _ ↦ Finset.sum_nonneg fun b hb ↦
        hterm_nonneg t ht a b (Finset.ne_of_mem_erase hb).symm) (Finset.mem_univ j)
    have hS_ge := hsingle_b.trans (hsingle_a.trans_eq (hsum_eq t ht))
    have hG_ge : 0 ≤ TauCeti.planarNewtonianKernel (z t j - z t k) - cLow := by
      have hmul := hterm_nonneg t ht j k hjk
      exact nonneg_of_mul_nonneg_right hmul (hΓ j k)
    have hm2_le : m ^ 2 ≤ Γ j * Γ k := by
      have h_abs : Γ j * Γ k = |Γ j| * |Γ k| := by
        rw [← abs_mul, abs_of_pos (hΓ j k)]
      rw [h_abs, sq]
      exact mul_le_mul (hm_le j) (hm_le k) hm_pos.le (abs_nonneg _)
    have hm2_S : m ^ 2 * (TauCeti.planarNewtonianKernel (z t j - z t k) - cLow) ≤ S :=
      (mul_le_mul_of_nonneg_right hm2_le hG_ge).trans hS_ge
    have hG_le_U : TauCeti.planarNewtonianKernel (z t j - z t k) ≤ U := by
      have hm2_pos : 0 < m ^ 2 := sq_pos_of_pos hm_pos
      have hdiv := (le_div_iff₀' hm2_pos).mpr hm2_S
      dsimp only [U]
      linarith
    rw [TauCeti.planarNewtonianKernel_def] at hG_le_U
    have hlog_ge : -(2 * Real.pi * U) ≤ Real.log ‖z t j - z t k‖ := by
      have h2pi : 0 < 2 * Real.pi := by positivity
      have hneg := mul_le_mul_of_nonpos_left hG_le_U (neg_nonpos.mpr h2pi.le)
      have hcancel : -(2 * Real.pi) * (-(2 * Real.pi)⁻¹ * Real.log ‖z t j - z t k‖) =
          Real.log ‖z t j - z t k‖ := by
        field_simp
      linarith
    have hpos_d : 0 < ‖z t j - z t k‖ :=
      norm_pos_iff.mpr (sub_ne_zero.mpr (hz.pairwise_ne ht hjk))
    calc Real.exp (-(2 * Real.pi * U))
        ≤ Real.exp (Real.log ‖z t j - z t k‖) := Real.exp_le_exp.mpr hlog_ge
      _ = ‖z t j - z t k‖ := Real.exp_log hpos_d

/-- **Uniform pairwise separation for positive-circulation vortices.** -/
theorem norm_sub_ge_pos_of_pos {ι : Type*} [Fintype ι]
    {Γ : ι → ℝ} {J : Set ℝ} {z : ℝ → ι → ℂ}
    (hΓ : ∀ j : ι, 0 < Γ j) (hJ : Convex ℝ J) {t₀ : ℝ} (ht₀ : t₀ ∈ J)
    (hz : IsKirchhoffVortexTrajectoryOn Γ J z) :
    ∃ d > 0, ∀ t ∈ J, ∀ j k : ι, j ≠ k → d ≤ ‖z t j - z t k‖ :=
  norm_sub_ge_pos_of_sameSign (fun a b ↦ mul_pos (hΓ a) (hΓ b)) hJ ht₀ hz

/-- **Uniform pairwise separation for negative-circulation vortices.** -/
theorem norm_sub_ge_pos_of_neg {ι : Type*} [Fintype ι]
    {Γ : ι → ℝ} {J : Set ℝ} {z : ℝ → ι → ℂ}
    (hΓ : ∀ j : ι, Γ j < 0) (hJ : Convex ℝ J) {t₀ : ℝ} (ht₀ : t₀ ∈ J)
    (hz : IsKirchhoffVortexTrajectoryOn Γ J z) :
    ∃ d > 0, ∀ t ∈ J, ∀ j k : ι, j ≠ k → d ≤ ‖z t j - z t k‖ :=
  norm_sub_ge_pos_of_sameSign (fun a b ↦ mul_pos_of_neg_of_neg (hΓ a) (hΓ b)) hJ ht₀ hz

end SameSignConfinement

end Papers.arxiv_2305_02737

end
