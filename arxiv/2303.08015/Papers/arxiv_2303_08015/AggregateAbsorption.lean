module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuting Fang, Stuart T. Johnston, Matt
   Faria, Xinyu Huang, Andrew W. Eckford, Jamie Evans, "Molecular Communication for Quorum
   Sensing Inspired Cooperative Drug Delivery", arXiv:2303.08015 (v1),
   https://arxiv.org/abs/2303.08015. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_08015.ActivationMeasurability
public import Papers.arxiv_2303_08015.ActivationProbability
public import Papers.arxiv_2303_08015.ChannelResponse
public import Papers.arxiv_2303_08015.SphericalCoordinates3D

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import TauCeti.MeasureTheory.Integral.NormRpow
import TauCeti.Probability.PointProcess.Poisson.Basic

/-!
# Aggregate Drug Absorption Rate with Quorum-Sensing Coordination

Formalization under standard Lean axioms of the expected asymptotic aggregate absorption rate
of drug molecules at a spherical tumor under quorum-sensing (QS) coordinated bacterium-based
nanomachines (B-NMs) distributed as a three-dimensional Poisson point process on `Metric.ball 0 R₁`,
following Section IV (`\label{the:AggDrug}`, Eqs. (5) and (8)–(11)) and Appendix D
(`\label{proof:AggDrug}`, Eq. (25)) of Fang et al. (`arXiv:2303.08015v1`).

## Main declarations

* `Papers.arxiv_2303_08015.sphericalTumorDist`,
  `Papers.arxiv_2303_08015.sphericalTumorDist_def`,
  `Papers.arxiv_2303_08015.sphericalTumorDist_nonneg`,
  `Papers.arxiv_2303_08015.sphericalTumorDist_eq_sphericalDist3D`: Euclidean distance
  `√(normX ^ 2 + normXab ^ 2 + 2 * normX * normXab * sin α * cos β)` between a B-NM at spherical
  coordinates `(normX, α, β)` and a tumor center at radial distance `normXab`.
* `Papers.arxiv_2303_08015.aggAbsorptionSphericalFactor`,
  `Papers.arxiv_2303_08015.aggAbsorptionSphericalFactor_def`: spherical-coordinate geometric and
  attenuation kernel factor `F(x, x_ab, α, β)`.
* `Papers.arxiv_2303_08015.expectedAggAbsorptionRate`,
  `Papers.arxiv_2303_08015.expectedAggAbsorptionRate_def`,
  `Papers.arxiv_2303_08015.expectedAggAbsorptionRate_eq_of_norm_eq`: closed-form triple
  spherical integral for the expected asymptotic aggregate drug absorption rate at `x_ab`, and
  its rotational invariance in `x_ab`.
*
  `Papers.arxiv_2303_08015.integrableOn_absorbing_mul_expectedActivationProb_ball`,
  `Papers.arxiv_2303_08015.integral_ball_absorbing_mul_expectedActivationProb_eq_spherical`,
  `Papers.arxiv_2303_08015.the_AggDrug_expectedAggAbsorptionRate`,
  `Papers.arxiv_2303_08015.expectedAggAbsorptionRate_eq_poissonLaw_shotNoise`,
  `Papers.arxiv_2303_08015.expectedAggAbsorptionRate_eq_timeIntegral_shotNoise`: Campbell's
  theorem evaluation of the uncoupled QS-activated drug shot noise, spherical-coordinate
  reduction, canonical `poissonLaw` form, and end-to-end synthesis with the first-passage
  hitting rate integral and expected Poisson-tail activation probability.
* `Papers.arxiv_2303_08015.expectedAggAbsorptionRate_nonneg`,
  `Papers.arxiv_2303_08015.expectedAggAbsorptionRate_zero_threshold`,
  `Papers.arxiv_2303_08015.expectedAggAbsorptionRate_anti_threshold`,
  `Papers.arxiv_2303_08015.table1_biophysical_parameters_joint_satisfiability`: nonnegativity,
  zero-threshold uncoordinated limit, threshold antitonicity, and intended-domain verification
  on the biophysical parameters of Table I.

## Source correspondence

* `QS_drugDelivery_Final_arXiv.tex` (Section IV & Appendix D):
  - `\label{the:AggDrug}`, Eqs. (8)–(11), and Appendix D Eq. (25): `sphericalTumorDist`,
    `aggAbsorptionSphericalFactor`, `expectedAggAbsorptionRate`,
    `integral_ball_absorbing_mul_expectedActivationProb_eq_spherical`,
    `the_AggDrug_expectedAggAbsorptionRate`.
  - Section V Table I & Fig. 1 biophysical parameters:
    `table1_biophysical_parameters_joint_satisfiability`.

## Formalization Notes

* In `arXiv:2303.08015v1`, Section IV Eq. (10) writes `\Lambda(\vec{x}, \vec{x}_\ab)` with two
  arguments in place of the four-argument function `\Lambda(\vec{x}, \vec{x}_\ab, \alpha, \beta)`
  defined in Eq. (11). Furthermore, interpreting the absorbing kernel as the physical steady-state
  hitting rate requires the tumor sphere `Metric.closedBall x_ab R_ab` to be disjoint from the
  B-NM ball `Metric.ball 0 R₁` (`R₁ + R_ab < ‖x_ab‖`).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Metric Module ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2303_08015

/-! ### Spherical-coordinate tumor distance and aggregate absorption kernel -/

/-- Euclidean distance `√(normX ^ 2 + normXab ^ 2 + 2 * normX * normXab * sin α * cos β)` between
a B-NM at spherical radius `normX` with polar angle `α` and azimuthal angle `β`, and a spherical
tumor centered at radial distance `normXab`. -/
def sphericalTumorDist (normX normXab α β : ℝ) : ℝ :=
  Real.sqrt (normX ^ 2 + normXab ^ 2 + 2 * normX * normXab * Real.sin α * Real.cos β)

/-- Unfolding lemma for `sphericalTumorDist`. -/
theorem sphericalTumorDist_def (normX normXab α β : ℝ) :
    sphericalTumorDist normX normXab α β =
      Real.sqrt (normX ^ 2 + normXab ^ 2 + 2 * normX * normXab * Real.sin α * Real.cos β) :=
  rfl

/-- Nonnegativity of `sphericalTumorDist`. -/
theorem sphericalTumorDist_nonneg (normX normXab α β : ℝ) :
    0 ≤ sphericalTumorDist normX normXab α β :=
  Real.sqrt_nonneg _

/-- Identification of `sphericalTumorDist normX normXab α β` with
`sphericalDist3D normXab normX α β`. -/
theorem sphericalTumorDist_eq_sphericalDist3D (normX normXab α β : ℝ) :
    sphericalTumorDist normX normXab α β = sphericalDist3D normXab normX α β := by
  rw [sphericalTumorDist_def, sphericalDist3D_def]
  congr 1
  ring

/-- Distance between the aligned tumor center `(-‖x_ab‖) • EuclideanSpace.single 0 1` and the
spherical coordinate point `sphericalPoint3D r α β` equals `sphericalTumorDist r ‖x_ab‖ α β`. -/
theorem norm_neg_smul_single_sub_sphericalPoint3D_eq_tumorDist
    (x_ab : EuclideanSpace ℝ (Fin 3)) (r α β : ℝ) :
    ‖(-‖x_ab‖) • EuclideanSpace.single 0 (1 : ℝ) - sphericalPoint3D r α β‖ =
      sphericalTumorDist r ‖x_ab‖ α β := by
  rw [norm_neg_smul_single_sub_sphericalPoint3D, sphericalTumorDist_eq_sphericalDist3D]

/-- Spherical-coordinate geometric and attenuation factor
`exp(√(k_D / D_D) * (R_ab - Λ(r, ‖x_ab‖, α, β))) * (R_ab / Λ(r, ‖x_ab‖, α, β)) * (r ^ 2 * sin α)`
for drug absorption at a spherical tumor of radius `R_ab`. -/
def aggAbsorptionSphericalFactor (R_ab D_D k_D normX normXab α β : ℝ) : ℝ :=
  Real.exp (Real.sqrt (k_D / D_D) * (R_ab - sphericalTumorDist normX normXab α β)) *
    (R_ab / sphericalTumorDist normX normXab α β) * (normX ^ 2 * Real.sin α)

/-- Unfolding lemma for `aggAbsorptionSphericalFactor`. -/
theorem aggAbsorptionSphericalFactor_def (R_ab D_D k_D normX normXab α β : ℝ) :
    aggAbsorptionSphericalFactor R_ab D_D k_D normX normXab α β =
      Real.exp (Real.sqrt (k_D / D_D) * (R_ab - sphericalTumorDist normX normXab α β)) *
        (R_ab / sphericalTumorDist normX normXab α β) * (normX ^ 2 * Real.sin α) :=
  rfl

/-- Approximate expected asymptotic aggregate absorption rate of drug molecules at a spherical
tumor of radius `R_ab` centered at `x_ab`, due to QS-activated B-NMs distributed in `ball 0 R₁`
with density `lam`. -/
def expectedAggAbsorptionRate
    (R₀ R₁ R_ab lam q_QS D_QS k_QS q_D D_D k_D : ℝ) (η : ℕ)
    (x_ab : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  q_D * lam * ∫ α in (0 : ℝ)..Real.pi, ∫ r in (0 : ℝ)..R₁, ∫ β in (0 : ℝ)..(2 * Real.pi),
    aggAbsorptionSphericalFactor R_ab D_D k_D r ‖x_ab‖ α β *
      expectedActivationProb R₀ R₁ lam q_QS D_QS k_QS η (sphericalPoint3D r α β)

/-- Unfolding lemma for `expectedAggAbsorptionRate`. -/
theorem expectedAggAbsorptionRate_def
    (R₀ R₁ R_ab lam q_QS D_QS k_QS q_D D_D k_D : ℝ) (η : ℕ)
    (x_ab : EuclideanSpace ℝ (Fin 3)) :
    expectedAggAbsorptionRate R₀ R₁ R_ab lam q_QS D_QS k_QS q_D D_D k_D η x_ab =
      q_D * lam * ∫ α in (0 : ℝ)..Real.pi, ∫ r in (0 : ℝ)..R₁, ∫ β in (0 : ℝ)..(2 * Real.pi),
        aggAbsorptionSphericalFactor R_ab D_D k_D r ‖x_ab‖ α β *
          expectedActivationProb R₀ R₁ lam q_QS D_QS k_QS η (sphericalPoint3D r α β) :=
  rfl

/-- Rotational invariance of `expectedAggAbsorptionRate`: it depends on the tumor center `x_ab`
only through its Euclidean distance `‖x_ab‖` from the origin. -/
theorem expectedAggAbsorptionRate_eq_of_norm_eq
    (R₀ R₁ R_ab lam q_QS D_QS k_QS q_D D_D k_D : ℝ) (η : ℕ)
    {x_ab y_ab : EuclideanSpace ℝ (Fin 3)} (hnorm : ‖x_ab‖ = ‖y_ab‖) :
    expectedAggAbsorptionRate R₀ R₁ R_ab lam q_QS D_QS k_QS q_D D_D k_D η x_ab =
      expectedAggAbsorptionRate R₀ R₁ R_ab lam q_QS D_QS k_QS q_D D_D k_D η y_ab := by
  simp only [expectedAggAbsorptionRate_def, hnorm]

/-! ### Campbell's theorem and 3D spherical-coordinate evaluation -/

private lemma measurable_absorbingContinuousKernel (R_ab q_D D_D k_D : ℝ)
    (x_ab : EuclideanSpace ℝ (Fin 3)) :
    Measurable fun x : EuclideanSpace ℝ (Fin 3) ↦
      absorbingContinuousKernel R_ab q_D D_D k_D x_ab x := by
  simp only [absorbingContinuousKernel_def]
  fun_prop

private lemma integrableOn_absorbingContinuousKernel_ball
    {R_ab q_D D_D k_D : ℝ} (hR_ab : 0 ≤ R_ab) (hq_D : 0 ≤ q_D) (hD_D : 0 < D_D) (hk_D : 0 ≤ k_D)
    (x_ab : EuclideanSpace ℝ (Fin 3)) (R₁ : ℝ) :
    MeasureTheory.IntegrableOn
      (fun x ↦ absorbingContinuousKernel R_ab q_D D_D k_D x_ab x)
      (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) R₁) := by
  let _ := hD_D
  let _ := hk_D
  have hsub : Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) R₁ ⊆
      Metric.ball x_ab (R₁ + ‖x_ab‖) := by
    intro x hx
    rw [Metric.mem_ball] at hx ⊢
    calc
      dist x x_ab ≤ dist x 0 + dist 0 x_ab := dist_triangle x 0 x_ab
      _ < R₁ + ‖x_ab‖ := by rw [dist_zero_left]; exact add_lt_add_of_lt_of_le hx le_rfl
  have hrpow_ball : IntegrableOn (fun x : EuclideanSpace ℝ (Fin 3) ↦ ‖x_ab - x‖ ^ (-1 : ℝ))
      (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) R₁) :=
    (TauCeti.integrableOn_norm_sub_rpow_ball
      (by simp : -(Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) : ℝ) < -1) x_ab).mono_set hsub
  set C : ℝ := Real.exp (Real.sqrt (k_D / D_D) * R_ab) * q_D * R_ab
  have hC : 0 ≤ C := by positivity
  refine (hrpow_ball.const_mul C).mono'
    (measurable_absorbingContinuousKernel R_ab q_D D_D k_D x_ab).aestronglyMeasurable ?_
  filter_upwards with x
  rw [Real.norm_of_nonneg (absorbingContinuousKernel_nonneg D_D k_D x_ab x hR_ab hq_D),
    absorbingContinuousKernel_def, Real.rpow_neg_one]
  have hexp_le : Real.exp (Real.sqrt (k_D / D_D) * (R_ab - ‖x_ab - x‖)) ≤
      Real.exp (Real.sqrt (k_D / D_D) * R_ab) := by
    refine Real.exp_le_exp.mpr ?_
    nlinarith [Real.sqrt_nonneg (k_D / D_D), norm_nonneg (x_ab - x)]
  have hmul_le : Real.exp (Real.sqrt (k_D / D_D) * (R_ab - ‖x_ab - x‖)) * (q_D * R_ab) ≤ C := by
    dsimp only [C]
    calc
      Real.exp (Real.sqrt (k_D / D_D) * (R_ab - ‖x_ab - x‖)) * (q_D * R_ab)
        ≤ Real.exp (Real.sqrt (k_D / D_D) * R_ab) * (q_D * R_ab) :=
          mul_le_mul_of_nonneg_right hexp_le (by positivity)
      _ = Real.exp (Real.sqrt (k_D / D_D) * R_ab) * q_D * R_ab := by ring
  calc
    Real.exp (Real.sqrt (k_D / D_D) * (R_ab - ‖x_ab - x‖)) * (q_D * R_ab / ‖x_ab - x‖)
      = (Real.exp (Real.sqrt (k_D / D_D) * (R_ab - ‖x_ab - x‖)) * (q_D * R_ab)) *
          ‖x_ab - x‖⁻¹ := by ring
    _ ≤ C * ‖x_ab - x‖⁻¹ :=
          mul_le_mul_of_nonneg_right hmul_le (inv_nonneg.mpr (norm_nonneg _))

/-- Bochner integrability on `Metric.ball 0 R₁` of the QS-weighted absorbing drug absorption
kernel `x ↦ absorbingContinuousKernel R_ab q_D D_D k_D x_ab x * expectedActivationProb ... x`. -/
theorem integrableOn_absorbing_mul_expectedActivationProb_ball
    {R₀ R₁ R_ab lam q_QS D_QS k_QS q_D D_D k_D : ℝ}
    (hR₀ : 0 < R₀) (hR₁ : 0 < R₁) (hR_ab : 0 ≤ R_ab)
    (hq_QS : 0 ≤ q_QS) (hD_QS : 0 < D_QS) (hk_QS : 0 < k_QS)
    (hq_D : 0 ≤ q_D) (hD_D : 0 < D_D) (hk_D : 0 ≤ k_D)
    (hlam : 1 ≤ lam * ((4 / 3 : ℝ) * Real.pi * R₁ ^ 3))
    (η : ℕ) (x_ab : EuclideanSpace ℝ (Fin 3)) :
    MeasureTheory.IntegrableOn
      (fun x ↦ absorbingContinuousKernel R_ab q_D D_D k_D x_ab x *
        expectedActivationProb R₀ R₁ lam q_QS D_QS k_QS η x)
      (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) R₁) := by
  have habs_int := integrableOn_absorbingContinuousKernel_ball hR_ab hq_D hD_D hk_D x_ab R₁
  have hmeas : Measurable fun x : EuclideanSpace ℝ (Fin 3) ↦
      absorbingContinuousKernel R_ab q_D D_D k_D x_ab x *
        expectedActivationProb R₀ R₁ lam q_QS D_QS k_QS η x :=
    (measurable_absorbingContinuousKernel R_ab q_D D_D k_D x_ab).mul
      (measurable_expectedActivationProb R₀ R₁ lam q_QS D_QS k_QS η)
  refine habs_int.mono' hmeas.aestronglyMeasurable ?_
  filter_upwards with x
  have hp_nn := expectedActivationProb_nonneg hR₀ hR₁ hq_QS hD_QS hk_QS hlam η x
  have hp_le := expectedActivationProb_le_one hR₀ hR₁ hq_QS hD_QS hk_QS hlam η x
  have hk_nn := absorbingContinuousKernel_nonneg D_D k_D x_ab x hR_ab hq_D
  rw [Real.norm_of_nonneg (mul_nonneg hk_nn hp_nn)]
  simpa using mul_le_mul_of_nonneg_left hp_le hk_nn

/-- Evaluation of the 3D ball integral of `absorbingContinuousKernel * expectedActivationProb` in
spherical coordinates `(α, r, β) ∈ (0, π) × (0, R₁) × (0, 2π)` aligned with `x_ab`. -/
theorem integral_ball_absorbing_mul_expectedActivationProb_eq_spherical
    {R₀ R₁ R_ab lam q_QS D_QS k_QS q_D D_D k_D : ℝ}
    (hR₀ : 0 < R₀) (hR₁ : 0 < R₁) (hR_ab : 0 ≤ R_ab)
    (hq_QS : 0 ≤ q_QS) (hD_QS : 0 < D_QS) (hk_QS : 0 < k_QS)
    (hq_D : 0 ≤ q_D) (hD_D : 0 < D_D) (hk_D : 0 ≤ k_D)
    (hlam : 1 ≤ lam * ((4 / 3 : ℝ) * Real.pi * R₁ ^ 3))
    (η : ℕ) (x_ab : EuclideanSpace ℝ (Fin 3)) :
    ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) R₁,
        absorbingContinuousKernel R_ab q_D D_D k_D x_ab x *
          expectedActivationProb R₀ R₁ lam q_QS D_QS k_QS η x =
      q_D * ∫ α in (0 : ℝ)..Real.pi, ∫ r in (0 : ℝ)..R₁, ∫ β in (0 : ℝ)..(2 * Real.pi),
        aggAbsorptionSphericalFactor R_ab D_D k_D r ‖x_ab‖ α β *
          expectedActivationProb R₀ R₁ lam q_QS D_QS k_QS η (sphericalPoint3D r α β) := by
  let g : EuclideanSpace ℝ (Fin 3) → ℝ := fun x ↦
    absorbingContinuousKernel R_ab q_D D_D k_D x_ab x *
      expectedActivationProb R₀ R₁ lam q_QS D_QS k_QS η x
  have hg_int : IntegrableOn g (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) R₁) :=
    integrableOn_absorbing_mul_expectedActivationProb_ball
      hR₀ hR₁ hR_ab hq_QS hD_QS hk_QS hq_D hD_D hk_D hlam η x_ab
  obtain ⟨U, hU⟩ := exists_linearIsometryEquiv_apply_eq_neg_norm_single x_ab
  let w : EuclideanSpace ℝ (Fin 3) := (-‖x_ab‖) • EuclideanSpace.single 0 (1 : ℝ)
  let h : EuclideanSpace ℝ (Fin 3) → ℝ := fun y ↦
    (Real.exp (Real.sqrt (k_D / D_D) * (R_ab - ‖w - y‖)) * (q_D * R_ab / ‖w - y‖)) *
      expectedActivationProb R₀ R₁ lam q_QS D_QS k_QS η y
  have h_comp : g = h ∘ U := by
    ext x
    have hnorm_sub : ‖x_ab - x‖ = ‖w - U x‖ := by
      dsimp only [w]
      rw [← hU, ← map_sub, U.norm_map]
    have hp_eq : expectedActivationProb R₀ R₁ lam q_QS D_QS k_QS η x =
        expectedActivationProb R₀ R₁ lam q_QS D_QS k_QS η (U x) :=
      expectedActivationProb_eq_of_norm_eq R₀ R₁ lam q_QS D_QS k_QS η (U.norm_map x).symm
    simp only [Function.comp_apply, g, h, absorbingContinuousKernel_def, hnorm_sub, hp_eq]
  have h_pre : U ⁻¹' Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) R₁ =
      Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) R₁ := by
    rw [U.preimage_ball, map_zero]
  have hh_int : IntegrableOn h (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) R₁) volume := by
    have h_emb : MeasurableEmbedding U := U.toMeasurableEquiv.measurableEmbedding
    have h_res : MeasurePreserving U (volume.restrict (Metric.ball 0 R₁))
        (volume.restrict (Metric.ball 0 R₁)) := by
      conv_lhs => rw [← h_pre]
      exact U.measurePreserving.restrict_preimage measurableSet_ball
    have hh_comp : Integrable (h ∘ U) (volume.restrict (Metric.ball 0 R₁)) := by
      simpa [IntegrableOn, h_comp] using hg_int
    exact (h_res.integrable_comp_emb h_emb).mp hh_comp
  have h_ball_eq : ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) R₁, g x =
      ∫ y in Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) R₁, h y := by
    rw [h_comp]
    have h_emb : MeasurableEmbedding U := U.toMeasurableEquiv.measurableEmbedding
    have h_map := h_emb.setIntegral_map (μ := volume) h (Metric.ball 0 R₁)
    rw [U.measurePreserving.map_eq, h_pre] at h_map
    exact h_map.symm
  rw [h_ball_eq, integral_ball_eq_spherical_alpha_r_beta hR₁.le hh_int,
    ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun α _ ↦ ?_
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun r _ ↦ ?_
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun β _ ↦ ?_
  have hdist : ‖w - sphericalPoint3D r α β‖ = sphericalTumorDist r ‖x_ab‖ α β :=
    norm_neg_smul_single_sub_sphericalPoint3D_eq_tumorDist x_ab r α β
  dsimp only [h]
  rw [smul_eq_mul, hdist, aggAbsorptionSphericalFactor_def]
  ring

/-- **Main expected aggregate drug absorption rate theorem**: for any 3D Poisson point process `N`
on `Metric.ball 0 R₁` with nominal intensity `lam`, the expected uncoupled QS-activated drug
absorption shot noise at a tumor centered at `x_ab` equals `expectedAggAbsorptionRate`. -/
theorem the_AggDrug_expectedAggAbsorptionRate
    {Ω : Type*} [MeasurableSpace Ω] {P : MeasureTheory.Measure Ω}
    {N : Ω → MeasureTheory.Measure (EuclideanSpace ℝ (Fin 3))}
    {R₀ R₁ R_ab lam q_QS D_QS k_QS q_D D_D k_D : ℝ}
    (hR₀ : 0 < R₀) (hR₁ : 0 < R₁) (hR_ab : 0 ≤ R_ab)
    (hq_QS : 0 ≤ q_QS) (hD_QS : 0 < D_QS) (hk_QS : 0 < k_QS)
    (hq_D : 0 ≤ q_D) (hD_D : 0 < D_D) (hk_D : 0 ≤ k_D)
    (hlam : 1 ≤ lam * ((4 / 3 : ℝ) * Real.pi * R₁ ^ 3))
    (hN : TauCeti.Probability.IsPoissonRandomMeasure P N
      ((ENNReal.ofReal lam) •
        MeasureTheory.volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) R₁)))
    (η : ℕ) (x_ab : EuclideanSpace ℝ (Fin 3)) :
    ∫ ω, ProbabilityTheory.shotNoise N
        (fun x (_ : Unit) ↦ absorbingContinuousKernel R_ab q_D D_D k_D x_ab x *
          expectedActivationProb R₀ R₁ lam q_QS D_QS k_QS η x) ω () ∂P =
      expectedAggAbsorptionRate R₀ R₁ R_ab lam q_QS D_QS k_QS q_D D_D k_D η x_ab := by
  have hlam_pos : 0 < lam := by
    have hvol : 0 < (4 / 3 : ℝ) * Real.pi * R₁ ^ 3 := by positivity
    nlinarith
  let g : EuclideanSpace ℝ (Fin 3) → ℝ := fun x ↦
    absorbingContinuousKernel R_ab q_D D_D k_D x_ab x *
      expectedActivationProb R₀ R₁ lam q_QS D_QS k_QS η x
  have hg_meas : Measurable g :=
    (measurable_absorbingContinuousKernel R_ab q_D D_D k_D x_ab).mul
      (measurable_expectedActivationProb R₀ R₁ lam q_QS D_QS k_QS η)
  set Λ : Measure (EuclideanSpace ℝ (Fin 3)) :=
    ENNReal.ofReal lam • volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) R₁)
  have hg_int_Λ : Integrable g Λ :=
    (integrableOn_absorbing_mul_expectedActivationProb_ball
      hR₀ hR₁ hR_ab hq_QS hD_QS hk_QS hq_D hD_D hk_D hlam η x_ab).smul_measure
      ENNReal.ofReal_ne_top
  rw [hN.integral_shotNoise (h := fun x (_ : Unit) ↦ g x) (y := ()) hg_meas hg_int_Λ,
    integral_smul_measure, ENNReal.toReal_ofReal hlam_pos.le, smul_eq_mul,
    integral_ball_absorbing_mul_expectedActivationProb_eq_spherical
      hR₀ hR₁ hR_ab hq_QS hD_QS hk_QS hq_D hD_D hk_D hlam η x_ab,
    expectedAggAbsorptionRate_def]
  ring

/-- Canonical Poisson-law representation of `expectedAggAbsorptionRate` as the expectation of the
QS-weighted absorbing drug shot noise under
`((Real.toNNReal lam) • volume.restrict (Metric.ball 0 R₁)).poissonLaw`. -/
theorem expectedAggAbsorptionRate_eq_poissonLaw_shotNoise
    {R₀ R₁ R_ab lam q_QS D_QS k_QS q_D D_D k_D : ℝ}
    (hR₀ : 0 < R₀) (hR₁ : 0 < R₁) (hR_ab : 0 ≤ R_ab)
    (hq_QS : 0 ≤ q_QS) (hD_QS : 0 < D_QS) (hk_QS : 0 < k_QS)
    (hq_D : 0 ≤ q_D) (hD_D : 0 < D_D) (hk_D : 0 ≤ k_D)
    (hlam : 1 ≤ lam * ((4 / 3 : ℝ) * Real.pi * R₁ ^ 3))
    (η : ℕ) (x_ab : EuclideanSpace ℝ (Fin 3)) :
    expectedAggAbsorptionRate R₀ R₁ R_ab lam q_QS D_QS k_QS q_D D_D k_D η x_ab =
      ∫ ω, ProbabilityTheory.shotNoise id
          (fun x (_ : Unit) ↦ absorbingContinuousKernel R_ab q_D D_D k_D x_ab x *
            expectedActivationProb R₀ R₁ lam q_QS D_QS k_QS η x) ω ()
        ∂((Real.toNNReal lam) •
          MeasureTheory.volume.restrict
            (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) R₁)).poissonLaw := by
  have hsmul : (Real.toNNReal lam) •
      MeasureTheory.volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) R₁) =
      (ENNReal.ofReal lam) •
        MeasureTheory.volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) R₁) := by
    ext s _
    simp [ENNReal.ofReal]
  have hN : TauCeti.Probability.IsPoissonRandomMeasure
      ((Real.toNNReal lam) •
        MeasureTheory.volume.restrict
          (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) R₁)).poissonLaw
      id
      ((ENNReal.ofReal lam) •
        MeasureTheory.volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) R₁)) := by
    rw [← hsmul]
    exact TauCeti.Probability.isPoissonRandomMeasure_poissonLaw _
  exact (the_AggDrug_expectedAggAbsorptionRate
    hR₀ hR₁ hR_ab hq_QS hD_QS hk_QS hq_D hD_D hk_D hlam hN η x_ab).symm

/-- **End-to-end physical synthesis**: when the spherical tumor of radius `R_ab` centered at `x_ab`
lies strictly outside the B-NM ball `Metric.ball 0 R₁` (`R₁ + R_ab < ‖x_ab‖`),
`expectedAggAbsorptionRate` equals the Campbell integral of the time-integrated first-passage
hitting rate multiplied by the expected Poisson-tail activation probability. -/
theorem expectedAggAbsorptionRate_eq_timeIntegral_shotNoise
    {Ω_qs : Type*} [MeasurableSpace Ω_qs] {P_qs : MeasureTheory.Measure Ω_qs}
    {N_qs : Ω_qs → MeasureTheory.Measure (EuclideanSpace ℝ (Fin 3))}
    {R₀ R₁ R_ab lam q_QS D_QS k_QS q_D D_D k_D : ℝ}
    (hR₀ : 0 < R₀) (hR₁ : 0 < R₁) (hR_ab : 0 ≤ R_ab)
    (hq_QS : 0 ≤ q_QS) (hD_QS : 0 < D_QS) (hk_QS : 0 < k_QS)
    (hq_D : 0 ≤ q_D) (hD_D : 0 < D_D) (hk_D : 0 ≤ k_D)
    (hlam : 1 ≤ lam * ((4 / 3 : ℝ) * Real.pi * R₁ ^ 3))
    (hN_qs : TauCeti.Probability.IsPoissonRandomMeasure P_qs N_qs
      ((ENNReal.ofReal (effectiveDensity lam R₁)) •
        MeasureTheory.volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) R₁)))
    (η : ℕ) {x_ab : EuclideanSpace ℝ (Fin 3)} (h_ext : R₁ + R_ab < ‖x_ab‖) :
    expectedAggAbsorptionRate R₀ R₁ R_ab lam q_QS D_QS k_QS q_D D_D k_D η x_ab =
      lam * ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) R₁,
        (∫ t in Set.Ioi (0 : ℝ), absorbingImpulseHittingRate R_ab q_D D_D k_D x_ab x t) *
          (∫ ω', poissonTail η (aggMeanObs R₀ q_QS D_QS k_QS N_qs x ω') ∂P_qs) := by
  have hcongr : Set.EqOn
      (fun x ↦ absorbingContinuousKernel R_ab q_D D_D k_D x_ab x *
        expectedActivationProb R₀ R₁ lam q_QS D_QS k_QS η x)
      (fun x ↦ (∫ t in Set.Ioi (0 : ℝ), absorbingImpulseHittingRate R_ab q_D D_D k_D x_ab x t) *
        (∫ ω', poissonTail η (aggMeanObs R₀ q_QS D_QS k_QS N_qs x ω') ∂P_qs))
      (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) R₁) := by
    intro x (hx : x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) R₁)
    rw [Metric.mem_ball, dist_zero_right] at hx
    have hdist : R_ab < ‖x_ab - x‖ := by
      have htri : ‖x_ab‖ ≤ ‖x_ab - x‖ + ‖x‖ := by
        simpa using norm_add_le (x_ab - x) x
      linarith
    dsimp only
    rw [absorbingContinuousKernel_eq_integral q_D hdist hD_D hk_D,
      lem_prob_expectedActivationProb hR₀ hR₁ hq_QS hD_QS hk_QS hlam hN_qs x η]
  rw [← setIntegral_congr_fun measurableSet_ball hcongr,
    integral_ball_absorbing_mul_expectedActivationProb_eq_spherical
      hR₀ hR₁ hR_ab hq_QS hD_QS hk_QS hq_D hD_D hk_D hlam η x_ab,
    expectedAggAbsorptionRate_def]
  ring

/-! ### Qualitative monotonicity, bounds, and intended-domain verification -/

/-- Nonnegativity of `expectedAggAbsorptionRate` under physical parameter bounds. -/
theorem expectedAggAbsorptionRate_nonneg
    {R₀ R₁ R_ab lam q_QS D_QS k_QS q_D D_D k_D : ℝ}
    (hR₀ : 0 < R₀) (hR₁ : 0 < R₁) (hR_ab : 0 ≤ R_ab)
    (hq_QS : 0 ≤ q_QS) (hD_QS : 0 < D_QS) (hk_QS : 0 < k_QS)
    (hq_D : 0 ≤ q_D) (hD_D : 0 < D_D) (hk_D : 0 ≤ k_D)
    (hlam : 1 ≤ lam * ((4 / 3 : ℝ) * Real.pi * R₁ ^ 3))
    (η : ℕ) (x_ab : EuclideanSpace ℝ (Fin 3)) :
    0 ≤ expectedAggAbsorptionRate R₀ R₁ R_ab lam q_QS D_QS k_QS q_D D_D k_D η x_ab := by
  have hlam_pos : 0 < lam := by
    have hvol : 0 < (4 / 3 : ℝ) * Real.pi * R₁ ^ 3 := by positivity
    nlinarith
  rw [expectedAggAbsorptionRate_def, mul_assoc q_D lam, mul_left_comm q_D lam,
    ← integral_ball_absorbing_mul_expectedActivationProb_eq_spherical
      hR₀ hR₁ hR_ab hq_QS hD_QS hk_QS hq_D hD_D hk_D hlam η x_ab]
  refine mul_nonneg hlam_pos.le (setIntegral_nonneg measurableSet_ball fun x _ ↦ ?_)
  exact mul_nonneg (absorbingContinuousKernel_nonneg D_D k_D x_ab x hR_ab hq_D)
    (expectedActivationProb_nonneg hR₀ hR₁ hq_QS hD_QS hk_QS hlam η x)

/-- At threshold `η = 0`, `expectedAggAbsorptionRate` reduces to the uncoordinated (always-active)
expected aggregate drug absorption rate. -/
theorem expectedAggAbsorptionRate_zero_threshold
    {R₀ R₁ R_ab lam q_QS D_QS k_QS q_D D_D k_D : ℝ}
    (hR₀ : 0 < R₀) (hR₁ : 0 < R₁) (hR_ab : 0 ≤ R_ab)
    (hq_QS : 0 ≤ q_QS) (hD_QS : 0 < D_QS) (hk_QS : 0 < k_QS)
    (hq_D : 0 ≤ q_D) (hD_D : 0 < D_D) (hk_D : 0 ≤ k_D)
    (hlam : 1 ≤ lam * ((4 / 3 : ℝ) * Real.pi * R₁ ^ 3))
    (x_ab : EuclideanSpace ℝ (Fin 3)) :
    expectedAggAbsorptionRate R₀ R₁ R_ab lam q_QS D_QS k_QS q_D D_D k_D 0 x_ab =
      lam * ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) R₁,
        absorbingContinuousKernel R_ab q_D D_D k_D x_ab x := by
  rw [expectedAggAbsorptionRate_def, mul_assoc q_D lam, mul_left_comm q_D lam,
    ← integral_ball_absorbing_mul_expectedActivationProb_eq_spherical
      hR₀ hR₁ hR_ab hq_QS hD_QS hk_QS hq_D hD_D hk_D hlam 0 x_ab]
  simp [expectedActivationProb_zero]

/-- Antitonicity of `expectedAggAbsorptionRate` in the quorum-sensing activation threshold `η`. -/
theorem expectedAggAbsorptionRate_anti_threshold
    {R₀ R₁ R_ab lam q_QS D_QS k_QS q_D D_D k_D : ℝ}
    (hR₀ : 0 < R₀) (hR₁ : 0 < R₁) (hR_ab : 0 ≤ R_ab)
    (hq_QS : 0 ≤ q_QS) (hD_QS : 0 < D_QS) (hk_QS : 0 < k_QS)
    (hq_D : 0 ≤ q_D) (hD_D : 0 < D_D) (hk_D : 0 ≤ k_D)
    (hlam : 1 ≤ lam * ((4 / 3 : ℝ) * Real.pi * R₁ ^ 3))
    {η₁ η₂ : ℕ} (hη : η₁ ≤ η₂) (x_ab : EuclideanSpace ℝ (Fin 3)) :
    expectedAggAbsorptionRate R₀ R₁ R_ab lam q_QS D_QS k_QS q_D D_D k_D η₂ x_ab ≤
      expectedAggAbsorptionRate R₀ R₁ R_ab lam q_QS D_QS k_QS q_D D_D k_D η₁ x_ab := by
  have hlam_pos : 0 < lam := by
    have hvol : 0 < (4 / 3 : ℝ) * Real.pi * R₁ ^ 3 := by positivity
    nlinarith
  rw [expectedAggAbsorptionRate_def, expectedAggAbsorptionRate_def,
    mul_assoc q_D lam, mul_left_comm q_D lam,
    mul_assoc q_D lam, mul_left_comm q_D lam,
    ← integral_ball_absorbing_mul_expectedActivationProb_eq_spherical
      hR₀ hR₁ hR_ab hq_QS hD_QS hk_QS hq_D hD_D hk_D hlam η₂ x_ab,
    ← integral_ball_absorbing_mul_expectedActivationProb_eq_spherical
      hR₀ hR₁ hR_ab hq_QS hD_QS hk_QS hq_D hD_D hk_D hlam η₁ x_ab]
  refine mul_le_mul_of_nonneg_left (setIntegral_mono_on
    (integrableOn_absorbing_mul_expectedActivationProb_ball
      hR₀ hR₁ hR_ab hq_QS hD_QS hk_QS hq_D hD_D hk_D hlam η₂ x_ab)
    (integrableOn_absorbing_mul_expectedActivationProb_ball
      hR₀ hR₁ hR_ab hq_QS hD_QS hk_QS hq_D hD_D hk_D hlam η₁ x_ab)
    measurableSet_ball fun x _ ↦ ?_) hlam_pos.le
  exact mul_le_mul_of_nonneg_left
    (expectedActivationProb_anti_threshold hR₀ hR₁ hq_QS hD_QS hk_QS hlam hη x)
    (absorbingContinuousKernel_nonneg D_D k_D x_ab x hR_ab hq_D)

/-- Intended-domain joint satisfiability check on the biophysical parameter regime of Table I and
Fig. 1 (`R₀ = 0.757 μm`, `R_ab = 1 μm`, `D_QS = 5.5 × 10⁻¹⁰ m²/s`, `q_QS = 10⁴ molecule/s`,
`k_QS = 10 s⁻¹`, `D_D = 8 × 10⁻¹¹ m²/s`, `q_D = 500 molecule/s`, `k_D = 0.8 s⁻¹`,
`R₁ = 50 μm`, `λ = 2 × 10⁻⁴ μm⁻³`, and exterior tumor center at distance `100 μm`). -/
theorem table1_biophysical_parameters_joint_satisfiability :
    let R₀ : ℝ := 757 / 10 ^ 9
    let R_ab : ℝ := 1 / 10 ^ 6
    let D_QS : ℝ := 55 / 10 ^ 11
    let q_QS : ℝ := 10 ^ 4
    let k_QS : ℝ := 10
    let D_D : ℝ := 8 / 10 ^ 11
    let q_D : ℝ := 500
    let k_D : ℝ := 8 / 10
    let R₁ : ℝ := 50 / 10 ^ 6
    let lam : ℝ := 2 * 10 ^ 14
    let x_ab : EuclideanSpace ℝ (Fin 3) := (100 / 10 ^ 6 : ℝ) • EuclideanSpace.single 0 (1 : ℝ)
    0 < R₀ ∧ 0 < R₁ ∧ 0 < R_ab ∧ 0 < q_QS ∧ 0 < D_QS ∧ 0 < k_QS ∧
      0 < q_D ∧ 0 < D_D ∧ 0 < k_D ∧
      1 ≤ lam * ((4 / 3 : ℝ) * Real.pi * R₁ ^ 3) ∧
      R₁ + R_ab < ‖x_ab‖ ∧
      0 < expectedActivationProb R₀ R₁ lam q_QS D_QS k_QS 50 0 ∧
      0 ≤ expectedAggAbsorptionRate R₀ R₁ R_ab lam q_QS D_QS k_QS q_D D_D k_D 50 x_ab := by
  intro R₀ R_ab D_QS q_QS k_QS D_D q_D k_D R₁ lam x_ab
  have hR₀ : 0 < R₀ := by dsimp only [R₀]; norm_num
  have hR₁ : 0 < R₁ := by dsimp only [R₁]; norm_num
  have hR_ab : 0 < R_ab := by dsimp only [R_ab]; norm_num
  have hq_QS : 0 < q_QS := by dsimp only [q_QS]; norm_num
  have hD_QS : 0 < D_QS := by dsimp only [D_QS]; norm_num
  have hk_QS : 0 < k_QS := by dsimp only [k_QS]; norm_num
  have hq_D : 0 < q_D := by dsimp only [q_D]; norm_num
  have hD_D : 0 < D_D := by dsimp only [D_D]; norm_num
  have hk_D : 0 < k_D := by dsimp only [k_D]; norm_num
  have hlam : 1 ≤ lam * ((4 / 3 : ℝ) * Real.pi * R₁ ^ 3) := by
    have hpi : (2 : ℝ) ≤ Real.pi := Real.two_le_pi
    dsimp only [lam, R₁]
    nlinarith
  have hnorm : ‖x_ab‖ = 100 / 10 ^ 6 := by
    dsimp only [x_ab]
    rw [norm_smul]
    simp
  have hext : R₁ + R_ab < ‖x_ab‖ := by
    rw [hnorm]
    dsimp only [R₁, R_ab]
    norm_num
  exact ⟨hR₀, hR₁, hR_ab, hq_QS, hD_QS, hk_QS, hq_D, hD_D, hk_D, hlam, hext,
    expectedActivationProb_pos_of_pos hR₀ hR₁ hq_QS hD_QS hk_QS hlam 50 0,
    expectedAggAbsorptionRate_nonneg hR₀ hR₁ hR_ab.le hq_QS.le hD_QS hk_QS
      hq_D.le hD_D hk_D.le hlam 50 x_ab⟩

end Papers.arxiv_2303_08015

end
