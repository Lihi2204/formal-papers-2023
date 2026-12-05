module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lawrence Thul and Warren B. Powell,
   "An Information-Collecting Drone Management Problem for Wildfire Mitigation",
   arXiv:2301.07013 (v1), https://arxiv.org/abs/2301.07013v1. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors or copyright holders is implied. See README.md. -/

public import TauCeti.Probability.Distributions.Multinomial.Moments

/-!
# Wildfire Environment, Spatial Grid, and Agent States

This module formalizes the physical environment, discrete spatial grid carrier, multinomial fuel
compartment law, one-hot routing and extinguishing decisions, spatial masks, interzone fire-spread
and intrazone fuel-transition dynamics, and unified-framework agent state records for the
multi-agent wildfire mitigation model.

## Main declarations

* `GridZone`, `gridEmbed`, `instMetricSpaceGridZone`: `m × n` spatial grid with `30 m × 30 m` cell
  centers embedded in `EuclideanSpace ℝ (Fin 2)` and induced `MetricSpace` structure.
* `FuelCompartment`, `mkFuelSimplex`, `fuelMultinomialMeasure`: three-compartment fuel model
  (`burning`, `healthy`, `dead`) and its multinomial law with exact first and second moments.
* `ZoneParams`, `fireIntensity`, `ignitionIndicator`, `IsOneHotDecision`, `oneHotDecision`,
  `heliExtinguishSet`, `droneObsSet`, `fovMask`, `reachMask`: zone parameters, intensity, one-hot
  agent decisions, and spatial indicator masks.
* `extinguishedSetUpdate`, `postDecisionIgnition`, `nextIgnitionIndicator`, `spreadAdjMatrix`,
  `postFuelQ`, `postFuelH`, `postFuelD`, `nextFuelQ`, `nextFuelH`, `nextFuelD`: extinguishment
  monotonicity, non-reignition permanence, fire spread dynamics, and fuel conservation laws.
* `EnvState`, `PostEnvState`, `EnvExogenous`, `BeliefState`, `DroneState`, `HeliState`,
  `nextBattery`, `batteryFailIndicator`, `oneStepCost`: unified-framework state records, battery
  transition, failure penalty indicator, and one-step contribution function.

All declarations live in `namespace Papers.arxiv_2301_07013`.

## Source correspondence

* Section 3, Section 6, and Appendix A.2
  (`WF_Belief.tex`, lines 504–523, 1138, 1601–1637): `GridZone`, `gridEmbed`, `ZoneParams`,
  `spreadAdjMatrix`.
* Section 4.1 (, lines 557–647): ,
  , , ,
  , `EnvState`, `PostEnvState`, `EnvExogenous`.
* Section 4.2.1 (, lines 664–713) and Appendix A.3 (lines 1749–1754):
  –, Lemma 4.1,
  , `FuelCompartment`, `mkFuelSimplex`, `fuelMultinomialMeasure`, and
  its first/second moments.
* Section 4.2.2 (, lines 857–918) and Section 4.3
  (, lines 920–945): `DroneState`, `HeliState`,
  (`nextBattery`),  (`batteryFailIndicator`),
   (`oneStepCost`).

## Formalization notes

None.
-/

public section

noncomputable section

open Convexity MeasureTheory ProbabilityTheory
open scoped Matrix

namespace Papers.arxiv_2301_07013

section GridZone

/-- A zone in an `m × n` rectangular wildfire grid, indexed by `(row, col)`. -/
@[ext]
structure GridZone (m n : ℕ) where
  /-- Zero-based row coordinate of the zone. -/
  row : Fin m
  /-- Zero-based column coordinate of the zone. -/
  col : Fin n
  deriving DecidableEq

/-- Canonical bijection between `GridZone m n` and `Fin m × Fin n`. -/
def gridZoneEquivProd (m n : ℕ) : GridZone m n ≃ Fin m × Fin n where
  toFun z := (z.row, z.col)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Projection equivalence `gridZoneEquivProd` maps `z` to `(z.row, z.col)`. -/
@[simp]
theorem gridZoneEquivProd_apply {m n : ℕ} (z : GridZone m n) :
    gridZoneEquivProd m n z = (z.row, z.col) := (rfl)

/-- Inverse of `gridZoneEquivProd` constructs a `GridZone` from a pair of indices. -/
@[simp]
theorem gridZoneEquivProd_symm_apply {m n : ℕ} (p : Fin m × Fin n) :
    (gridZoneEquivProd m n).symm p = ⟨p.1, p.2⟩ := (rfl)

/-- Finite enumeration of all zones in an `m × n` grid. -/
instance instFintypeGridZone (m n : ℕ) : Fintype (GridZone m n) :=
  @Fintype.ofFinite (GridZone m n)
    (Finite.of_equiv (Fin m × Fin n) (gridZoneEquivProd m n).symm)

/-- An `m × n` grid contains exactly `m * n` zones. -/
@[simp, grind =]
theorem card_gridZone (m n : ℕ) : Fintype.card (GridZone m n) = m * n := by
  rw [Fintype.card_congr (gridZoneEquivProd m n), Fintype.card_prod, Fintype.card_fin,
    Fintype.card_fin]

/-- Any grid with positive side lengths is nonempty. -/
instance instNonemptyGridZoneSucc (m n : ℕ) : Nonempty (GridZone (m + 1) (n + 1)) :=
  ⟨⟨0, 0⟩⟩

/-- Physical `30 m × 30 m` cell-center embedding of a grid zone into `EuclideanSpace ℝ (Fin 2)`. -/
def gridEmbed {m n : ℕ} (z : GridZone m n) : EuclideanSpace ℝ (Fin 2) :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm ![30 * (z.row : ℝ), 30 * (z.col : ℝ)]

/-- Defining formula for `gridEmbed`. -/
theorem gridEmbed_def {m n : ℕ} (z : GridZone m n) :
    gridEmbed z = (EuclideanSpace.equiv (Fin 2) ℝ).symm ![30 * (z.row : ℝ), 30 * (z.col : ℝ)] :=
  (rfl)

/-- First coordinate of `gridEmbed z` equals `30 * z.row`. -/
@[simp, grind =]
theorem gridEmbed_apply_zero {m n : ℕ} (z : GridZone m n) :
    gridEmbed z 0 = 30 * (z.row : ℝ) := (rfl)

/-- Second coordinate of `gridEmbed z` equals `30 * z.col`. -/
@[simp, grind =]
theorem gridEmbed_apply_one {m n : ℕ} (z : GridZone m n) :
    gridEmbed z 1 = 30 * (z.col : ℝ) := (rfl)

/-- Embedding `30 m × 30 m` grid centers into `ℝ²` is injective. -/
theorem gridEmbed_injective {m n : ℕ} : Function.Injective (gridEmbed (m := m) (n := n)) := by
  intro z z' h
  have h0 : gridEmbed z 0 = gridEmbed z' 0 := congr_arg (fun x ↦ x 0) h
  have h1 : gridEmbed z 1 = gridEmbed z' 1 := congr_arg (fun x ↦ x 1) h
  rw [gridEmbed_apply_zero, gridEmbed_apply_zero] at h0
  rw [gridEmbed_apply_one, gridEmbed_apply_one] at h1
  have hr : (z.row : ℕ) = (z'.row : ℕ) := by exact_mod_cast mul_left_cancel₀ (by norm_num) h0
  have hc : (z.col : ℕ) = (z'.col : ℕ) := by exact_mod_cast mul_left_cancel₀ (by norm_num) h1
  exact GridZone.ext (Fin.ext hr) (Fin.ext hc)

/-- Euclidean metric on `GridZone m n` induced by `gridEmbed`. -/
instance instMetricSpaceGridZone (m n : ℕ) : MetricSpace (GridZone m n) :=
  MetricSpace.induced gridEmbed gridEmbed_injective inferInstance

/-- Distance between grid zones equals the Euclidean norm of the difference of their embeddings. -/
theorem dist_gridZone_eq_norm {m n : ℕ} (z z' : GridZone m n) :
    dist z z' = ‖gridEmbed z - gridEmbed z'‖ := by
  change dist (gridEmbed z) (gridEmbed z') = ‖gridEmbed z - gridEmbed z'‖
  exact dist_eq_norm (gridEmbed z) (gridEmbed z')

/-- Orthogonal adjacent cells in a `2 × 2` grid lie `30` meters apart. -/
theorem dist_gridZone_adjacent :
    dist (⟨0, 0⟩ : GridZone 2 2) ⟨0, 1⟩ = 30 := by
  rw [dist_gridZone_eq_norm, EuclideanSpace.norm_eq]
  simp [Fin.sum_univ_two]

end GridZone

section FuelLaw

/-- The three fuel compartments of a wildfire zone: burning, healthy, and dead. -/
inductive FuelCompartment
  /-- Actively burning fuel compartment. -/
  | burning
  /-- Susceptible healthy fuel compartment. -/
  | healthy
  /-- Dead or extinguished fuel compartment. -/
  | dead
  deriving DecidableEq

/-- Canonical equivalence between `FuelCompartment` and `Fin 3`. -/
def fuelCompartmentEquivFin3 : FuelCompartment ≃ Fin 3 where
  toFun
    | .burning => 0
    | .healthy => 1
    | .dead => 2
  invFun
    | 0 => .burning
    | 1 => .healthy
    | 2 => .dead
  left_inv c := by cases c <;> rfl
  right_inv i := by fin_cases i <;> rfl

/-- Burning compartment index in `Fin 3` is `0`. -/
@[simp]
theorem fuelCompartmentEquivFin3_burning :
    fuelCompartmentEquivFin3 .burning = 0 := (rfl)

/-- Healthy compartment index in `Fin 3` is `1`. -/
@[simp]
theorem fuelCompartmentEquivFin3_healthy :
    fuelCompartmentEquivFin3 .healthy = 1 := (rfl)

/-- Dead compartment index in `Fin 3` is `2`. -/
@[simp]
theorem fuelCompartmentEquivFin3_dead :
    fuelCompartmentEquivFin3 .dead = 2 := (rfl)

/-- Finite enumeration of the three fuel compartments. -/
instance instFintypeFuelCompartment : Fintype FuelCompartment :=
  Fintype.ofEquiv (Fin 3) fuelCompartmentEquivFin3.symm

/-- There are exactly three fuel compartments. -/
@[simp, grind =]
theorem card_fuelCompartment : Fintype.card FuelCompartment = 3 := by
  rw [Fintype.card_congr fuelCompartmentEquivFin3, Fintype.card_fin]

/-- Summation over `FuelCompartment` expands into burning, healthy, and dead terms. -/
theorem sum_fuelCompartment {M : Type*} [AddCommMonoid M] (f : FuelCompartment → M) :
    ∑ c : FuelCompartment, f c = f .burning + f .healthy + f .dead := by
  rw [Fintype.sum_equiv fuelCompartmentEquivFin3 f (fun i ↦ f (fuelCompartmentEquivFin3.symm i))
    (fun c ↦ by simp), Fin.sum_univ_three]
  rfl

/-- Product over `FuelCompartment` expands into burning, healthy, and dead factors. -/
theorem prod_fuelCompartment {M : Type*} [CommMonoid M] (f : FuelCompartment → M) :
    ∏ c : FuelCompartment, f c = f .burning * f .healthy * f .dead := by
  rw [Fintype.prod_equiv fuelCompartmentEquivFin3 f (fun i ↦ f (fuelCompartmentEquivFin3.symm i))
    (fun c ↦ by simp), Fin.prod_univ_three]
  rfl

private def fuelWeightFn (pQ pH pD : ℝ) (hQ : 0 ≤ pQ) (hH : 0 ≤ pH) (hD : 0 ≤ pD) :
    FuelCompartment → NNReal
  | .burning => ⟨pQ, hQ⟩
  | .healthy => ⟨pH, hH⟩
  | .dead => ⟨pD, hD⟩

/-- Construct a standard simplex point on `FuelCompartment` from nonnegative compartment
fractions summing to `1`. -/
def mkFuelSimplex (pQ pH pD : ℝ) (hQ : 0 ≤ pQ) (hH : 0 ≤ pH) (hD : 0 ≤ pD)
    (hsum : pQ + pH + pD = 1) : StdSimplex NNReal FuelCompartment where
  weights := Finsupp.equivFunOnFinite.symm (fuelWeightFn pQ pH pD hQ hH hD)
  nonneg _ := NNReal.coe_nonneg _
  total := by
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), sum_fuelCompartment]
    change (⟨pQ, hQ⟩ : NNReal) + ⟨pH, hH⟩ + ⟨pD, hD⟩ = 1
    exact NNReal.eq hsum

/-- Weight of the burning compartment in `mkFuelSimplex`. -/
@[simp, grind =]
theorem mkFuelSimplex_weights_burning (pQ pH pD : ℝ) (hQ : 0 ≤ pQ) (hH : 0 ≤ pH) (hD : 0 ≤ pD)
    (hsum : pQ + pH + pD = 1) :
    (mkFuelSimplex pQ pH pD hQ hH hD hsum).weights .burning = ⟨pQ, hQ⟩ := (rfl)

/-- Weight of the healthy compartment in `mkFuelSimplex`. -/
@[simp, grind =]
theorem mkFuelSimplex_weights_healthy (pQ pH pD : ℝ) (hQ : 0 ≤ pQ) (hH : 0 ≤ pH) (hD : 0 ≤ pD)
    (hsum : pQ + pH + pD = 1) :
    (mkFuelSimplex pQ pH pD hQ hH hD hsum).weights .healthy = ⟨pH, hH⟩ := (rfl)

/-- Weight of the dead compartment in `mkFuelSimplex`. -/
@[simp, grind =]
theorem mkFuelSimplex_weights_dead (pQ pH pD : ℝ) (hQ : 0 ≤ pQ) (hH : 0 ≤ pH) (hD : 0 ≤ pD)
    (hsum : pQ + pH + pD = 1) :
    (mkFuelSimplex pQ pH pD hQ hH hD hsum).weights .dead = ⟨pD, hD⟩ := (rfl)

/-- For any probability vector over `FuelCompartment`, the real-valued weights sum to `1`. -/
@[simp, grind =]
theorem sum_fuelSimplex_weights (p : StdSimplex NNReal FuelCompartment) :
    (p.weights .burning : ℝ) + p.weights .healthy + p.weights .dead = 1 := by
  rw [← sum_fuelCompartment (fun c ↦ (p.weights c : ℝ))]
  exact_mod_cast p.total_of_fintype

/-- Multinomial probability measure over discretized `(Q, H, D)` fuel counts in a zone with total
particulate budget `η` and compartment probabilities `p`. -/
def fuelMultinomialMeasure (η : ℕ) (p : StdSimplex NNReal FuelCompartment) :
    Measure (FuelCompartment → ℕ) :=
  TauCeti.Probability.multinomialMeasure η p

/-- Defining formula for `fuelMultinomialMeasure`. -/
theorem fuelMultinomialMeasure_def (η : ℕ) (p : StdSimplex NNReal FuelCompartment) :
    fuelMultinomialMeasure η p = TauCeti.Probability.multinomialMeasure η p := (rfl)

/-- The multinomial fuel law is a probability measure. -/
instance instIsProbabilityMeasureFuelMultinomialMeasure (η : ℕ)
    (p : StdSimplex NNReal FuelCompartment) :
    IsProbabilityMeasure (fuelMultinomialMeasure η p) :=
  TauCeti.Probability.isProbabilityMeasure_multinomialMeasure η p

/-- Singleton probability mass of `fuelMultinomialMeasure` in `ℝ≥0∞`. -/
@[simp]
theorem fuelMultinomialMeasure_singleton (η : ℕ) (p : StdSimplex NNReal FuelCompartment)
    (k : FuelCompartment → ℕ) :
    fuelMultinomialMeasure η p {k} =
      if k .burning + k .healthy + k .dead = η then
        TauCeti.Probability.multinomialWeight p.weights k
      else 0 := by
  rw [fuelMultinomialMeasure_def, TauCeti.Probability.multinomialMeasure_singleton,
    sum_fuelCompartment]

/-- Real-valued singleton mass of `fuelMultinomialMeasure` in factorial form. -/
@[simp]
theorem fuelMultinomialMeasure_real_singleton (η : ℕ) (p : StdSimplex NNReal FuelCompartment)
    (k : FuelCompartment → ℕ) :
    (fuelMultinomialMeasure η p).real {k} =
      if k .burning + k .healthy + k .dead = η then
        ((η.factorial : ℝ) /
            (((k .burning).factorial : ℝ) * (k .healthy).factorial * (k .dead).factorial)) *
          ((p.weights .burning : ℝ) ^ k .burning * (p.weights .healthy : ℝ) ^ k .healthy *
            (p.weights .dead : ℝ) ^ k .dead)
      else 0 := by
  rw [fuelMultinomialMeasure_def, TauCeti.Probability.multinomialMeasure_real_singleton,
    sum_fuelCompartment]
  simp_rw [prod_fuelCompartment]

/-- Almost surely under `fuelMultinomialMeasure η p`, the compartment counts sum to `η`. -/
theorem ae_sum_eq_fuelMultinomialMeasure (η : ℕ) (p : StdSimplex NNReal FuelCompartment) :
    ∀ᵐ k ∂fuelMultinomialMeasure η p, k .burning + k .healthy + k .dead = η := by
  classical
  have hprob : fuelMultinomialMeasure η p {k | k .burning + k .healthy + k .dead = η} = 1 := by
    simpa only [fuelMultinomialMeasure_def, sum_fuelCompartment] using
      TauCeti.Probability.multinomialMeasure_sum_eq η p
  rw [ae_iff]
  have hmeas : MeasurableSet {k : FuelCompartment → ℕ | k .burning + k .healthy + k .dead = η} :=
    MeasurableSet.of_discrete
  rw [show {k : FuelCompartment → ℕ | ¬ k .burning + k .healthy + k .dead = η} =
      {k : FuelCompartment → ℕ | k .burning + k .healthy + k .dead = η}ᶜ from rfl,
    measure_compl hmeas (measure_ne_top _ _), measure_univ, hprob, tsub_self]

/-- Expected burning fuel count `η p^Q`. -/
@[simp]
theorem integral_burning_fuelMultinomialMeasure (η : ℕ)
    (p : StdSimplex NNReal FuelCompartment) :
    ∫ k, (k .burning : ℝ) ∂fuelMultinomialMeasure η p = (η : ℝ) * p.weights .burning := by
  rw [fuelMultinomialMeasure_def, TauCeti.Probability.integral_cast_apply_multinomialMeasure]

/-- Expected healthy fuel count `η p^H`. -/
@[simp]
theorem integral_healthy_fuelMultinomialMeasure (η : ℕ)
    (p : StdSimplex NNReal FuelCompartment) :
    ∫ k, (k .healthy : ℝ) ∂fuelMultinomialMeasure η p = (η : ℝ) * p.weights .healthy := by
  rw [fuelMultinomialMeasure_def, TauCeti.Probability.integral_cast_apply_multinomialMeasure]

/-- Expected dead fuel count `η p^D`. -/
@[simp]
theorem integral_dead_fuelMultinomialMeasure (η : ℕ)
    (p : StdSimplex NNReal FuelCompartment) :
    ∫ k, (k .dead : ℝ) ∂fuelMultinomialMeasure η p = (η : ℝ) * p.weights .dead := by
  rw [fuelMultinomialMeasure_def, TauCeti.Probability.integral_cast_apply_multinomialMeasure]

/-- Variance of the burning fuel count `η p^Q (1 - p^Q)`. -/
@[simp]
theorem variance_burning_fuelMultinomialMeasure (η : ℕ)
    (p : StdSimplex NNReal FuelCompartment) :
    Var[fun k : FuelCompartment → ℕ ↦ (k .burning : ℝ); fuelMultinomialMeasure η p] =
      (η : ℝ) * p.weights .burning * (1 - p.weights .burning) := by
  have hm : AEMeasurable (fun k : FuelCompartment → ℕ ↦ (k .burning : ℝ))
      (fuelMultinomialMeasure η p) :=
    (measurable_from_nat.comp (measurable_pi_apply FuelCompartment.burning)).aemeasurable
  rw [← covariance_self hm, fuelMultinomialMeasure_def,
    TauCeti.Probability.covariance_cast_apply_multinomialMeasure]
  simp only [↓reduceIte]
  ring

/-- Covariance between burning and healthy fuel counts `-η p^Q p^H`. -/
@[simp]
theorem covariance_burning_healthy_fuelMultinomialMeasure (η : ℕ)
    (p : StdSimplex NNReal FuelCompartment) :
    cov[fun k : FuelCompartment → ℕ ↦ (k .burning : ℝ), fun k ↦ (k .healthy : ℝ);
      fuelMultinomialMeasure η p] =
      -(η : ℝ) * p.weights .burning * p.weights .healthy := by
  rw [fuelMultinomialMeasure_def, TauCeti.Probability.covariance_cast_apply_multinomialMeasure]
  have hne : FuelCompartment.burning ≠ FuelCompartment.healthy := by decide
  simp only [hne, ↓reduceIte]
  ring

/-- Cross moment `E[Q H] = η (η - 1) p^Q p^H` of burning and healthy fuel counts. -/
@[simp]
theorem integral_burning_mul_healthy_fuelMultinomialMeasure (η : ℕ)
    (p : StdSimplex NNReal FuelCompartment) :
    ∫ k, (k .burning : ℝ) * (k .healthy : ℝ) ∂fuelMultinomialMeasure η p =
      (η : ℝ) * ((η : ℝ) - 1) * p.weights .burning * p.weights .healthy := by
  have hQ : MemLp (fun k : FuelCompartment → ℕ ↦ (k .burning : ℝ)) 2
      (fuelMultinomialMeasure η p) := by
    have hmQ : Measurable (fun k : FuelCompartment → ℕ ↦ (k .burning : ℝ)) :=
      measurable_from_nat.comp (measurable_pi_apply FuelCompartment.burning)
    refine (memLp_two_iff_integrable_sq_norm hmQ.aestronglyMeasurable).2 ?_
    exact TauCeti.Probability.integrable_multinomialMeasure _ η p
  have hH : MemLp (fun k : FuelCompartment → ℕ ↦ (k .healthy : ℝ)) 2
      (fuelMultinomialMeasure η p) := by
    have hmH : Measurable (fun k : FuelCompartment → ℕ ↦ (k .healthy : ℝ)) :=
      measurable_from_nat.comp (measurable_pi_apply FuelCompartment.healthy)
    refine (memLp_two_iff_integrable_sq_norm hmH.aestronglyMeasurable).2 ?_
    exact TauCeti.Probability.integrable_multinomialMeasure _ η p
  have hcov := covariance_eq_sub hQ hH
  simp only [Pi.mul_apply] at hcov
  rw [covariance_burning_healthy_fuelMultinomialMeasure,
    integral_burning_fuelMultinomialMeasure, integral_healthy_fuelMultinomialMeasure] at hcov
  have hmul :
      ∫ k, (k .burning : ℝ) * (k .healthy : ℝ) ∂fuelMultinomialMeasure η p =
        -(η : ℝ) * (p.weights .burning : ℝ) * (p.weights .healthy : ℝ) +
          ((η : ℝ) * (p.weights .burning : ℝ)) * ((η : ℝ) * (p.weights .healthy : ℝ)) := by
    linarith [hcov]
  rw [hmul]
  ring

end FuelLaw

section DecisionsAndMasks

/-- Static zone-level fuel, intensity, and cost parameters `(η_z, r_z, c_z, λ_z, ξ_z, Q^{init}_z)`.
-/
@[ext]
structure ZoneParams where
  /-- Fixed total integer fuel particulates `η_z` in the zone. -/
  eta : ℕ
  /-- Per-unit burning fuel cost `r_z` associated with the zone. -/
  cost : ℝ
  /-- Characteristic fire-intensity proportionality constant `c_z`. -/
  intensityConst : ℝ
  /-- Rate `λ_z` at which healthy fuel is ignited by burning fuel. -/
  burnRate : ℝ
  /-- Rate `ξ_z` at which burning fuel naturally extinguishes. -/
  extinguishRate : ℝ
  /-- Initial amount `Q^{init}_z` of healthy fuel ignited when the zone catches fire. -/
  initBurn : ℝ

/-- Fire intensity `Y_{tz} = c_z Q_{tz}` proportional to burning fuel `Q_{tz}`. -/
def fireIntensity (c Q : ℝ) : ℝ := c * Q

/-- Defining formula for `fireIntensity`. -/
theorem fireIntensity_def (c Q : ℝ) : fireIntensity c Q = c * Q := (rfl)

/-- Fire intensity vanishes when burning fuel is zero. -/
@[simp]
theorem fireIntensity_zero_right (c : ℝ) : fireIntensity c 0 = 0 := by
  rw [fireIntensity_def, mul_zero]

/-- Fire intensity vanishes when the proportionality constant is zero. -/
@[simp]
theorem fireIntensity_zero_left (Q : ℝ) : fireIntensity 0 Q = 0 := by
  rw [fireIntensity_def, zero_mul]

/-- Binary ignition indicator `K_{tz} = 1` when `Y_{tz} > 0` and `0` otherwise. -/
def ignitionIndicator (Y : ℝ) : ℝ :=
  let _ := Classical.propDecidable
  if 0 < Y then 1 else 0

/-- Defining formula for `ignitionIndicator`. -/
theorem ignitionIndicator_def (Y : ℝ) :
    ignitionIndicator Y = (let _ := Classical.propDecidable; if 0 < Y then 1 else 0) := (rfl)

/-- Positive fire intensity produces ignition indicator `1`. -/
@[simp, grind =]
theorem ignitionIndicator_of_pos {Y : ℝ} (hY : 0 < Y) : ignitionIndicator Y = 1 := by
  classical
  simp [ignitionIndicator_def, hY]

/-- Nonpositive fire intensity produces ignition indicator `0`. -/
@[simp, grind =]
theorem ignitionIndicator_of_nonpos {Y : ℝ} (hY : Y ≤ 0) : ignitionIndicator Y = 0 := by
  classical
  simp [ignitionIndicator_def, hY.not_gt]

/-- An ignition indicator is always `0` or `1`. -/
theorem ignitionIndicator_eq_zero_or_one (Y : ℝ) :
    ignitionIndicator Y = 0 ∨ ignitionIndicator Y = 1 := by
  by_cases hY : 0 < Y
  · exact Or.inr (ignitionIndicator_of_pos hY)
  · exact Or.inl (ignitionIndicator_of_nonpos (le_of_not_gt hY))

/-- For `c > 0`, ignition of `fireIntensity c Q` agrees with ignition of `Q`. -/
theorem ignitionIndicator_fireIntensity_of_pos {c Q : ℝ} (hc : 0 < c) :
    ignitionIndicator (fireIntensity c Q) = ignitionIndicator Q := by
  rw [fireIntensity_def]
  by_cases hQ : 0 < Q
  · rw [ignitionIndicator_of_pos (mul_pos hc hQ), ignitionIndicator_of_pos hQ]
  · have hQle : Q ≤ 0 := le_of_not_gt hQ
    rw [ignitionIndicator_of_nonpos (mul_nonpos_of_nonneg_of_nonpos hc.le hQle),
      ignitionIndicator_of_nonpos hQle]

/-- Predicate expressing that `x : Z → ℝ` is a binary one-hot decision vector. -/
def IsOneHotDecision {Z : Type*} [Fintype Z] (x : Z → ℝ) : Prop :=
  (∀ z, x z = 0 ∨ x z = 1) ∧ ∑ z, x z = 1

/-- Unfolding lemma for `IsOneHotDecision`. -/
theorem isOneHotDecision_def {Z : Type*} [Fintype Z] (x : Z → ℝ) :
    IsOneHotDecision x ↔ (∀ z, x z = 0 ∨ x z = 1) ∧ ∑ z, x z = 1 := Iff.rfl

/-- Canonical one-hot indicator vector taking value `1` at `z₀` and `0` elsewhere. -/
def oneHotDecision {Z : Type*} (z₀ : Z) (z : Z) : ℝ :=
  let _ := Classical.propDecidable
  if z = z₀ then 1 else 0

/-- Defining formula for `oneHotDecision`. -/
theorem oneHotDecision_def {Z : Type*} (z₀ z : Z) :
    oneHotDecision z₀ z = (let _ := Classical.propDecidable; if z = z₀ then 1 else 0) := (rfl)

/-- A one-hot vector evaluates to `1` at its chosen zone `z₀`. -/
@[simp, grind =]
theorem oneHotDecision_self {Z : Type*} (z₀ : Z) : oneHotDecision z₀ z₀ = 1 := by
  classical
  simp [oneHotDecision_def]

/-- A one-hot vector evaluates to `0` away from its chosen zone `z₀`. -/
@[simp, grind =]
theorem oneHotDecision_of_ne {Z : Type*} {z₀ z : Z} (hz : z ≠ z₀) :
    oneHotDecision z₀ z = 0 := by
  classical
  simp [oneHotDecision_def, hz]

/-- Characterization of when `oneHotDecision z₀ z` equals `1`. -/
theorem oneHotDecision_eq_one_iff {Z : Type*} (z₀ z : Z) :
    oneHotDecision z₀ z = 1 ↔ z = z₀ := by
  classical
  simp [oneHotDecision_def]

/-- Characterization of when `oneHotDecision z₀ z` equals `0`. -/
theorem oneHotDecision_eq_zero_iff {Z : Type*} (z₀ z : Z) :
    oneHotDecision z₀ z = 0 ↔ z ≠ z₀ := by
  classical
  simp [oneHotDecision_def]

/-- A canonical one-hot vector satisfies `IsOneHotDecision`. -/
@[simp]
theorem isOneHotDecision_oneHotDecision {Z : Type*} [Fintype Z] (z₀ : Z) :
    IsOneHotDecision (oneHotDecision z₀) := by
  rw [isOneHotDecision_def]
  refine ⟨fun z ↦ ?_, ?_⟩
  · by_cases hz : z = z₀
    · subst hz; exact Or.inr (oneHotDecision_self z)
    · exact Or.inl (oneHotDecision_of_ne hz)
  · rw [Finset.sum_eq_single z₀]
    · exact oneHotDecision_self z₀
    · intro z _ hz
      exact oneHotDecision_of_ne hz
    · intro hnot
      exact (hnot (Finset.mem_univ z₀)).elim

/-- Binary vectors summing to `1` are precisely binary vectors with a unique `1` entry. -/
theorem isOneHotDecision_iff_existsUnique {Z : Type*} [Fintype Z] (x : Z → ℝ) :
    IsOneHotDecision x ↔ (∀ z, x z = 0 ∨ x z = 1) ∧ ∃! z₀, x z₀ = 1 := by
  classical
  rw [isOneHotDecision_def]
  constructor
  · rintro ⟨hbin, hsum⟩
    refine ⟨hbin, ?_⟩
    have hex : ∃ z₀, x z₀ = 1 := by
      by_contra hno
      push Not at hno
      have hzero : ∀ z, x z = 0 := fun z ↦ (hbin z).resolve_right (hno z)
      have hsum0 : ∑ z, x z = 0 := Finset.sum_eq_zero fun z _ ↦ hzero z
      linarith
    rcases hex with ⟨z₀, hz₀⟩
    refine ⟨z₀, hz₀, fun z₁ hz₁ ↦ ?_⟩
    by_contra hne
    have hnonneg : ∀ z ∈ Finset.univ, 0 ≤ x z := fun z _ ↦ by
      rcases hbin z with h0 | h1 <;> linarith
    have hle := Finset.add_sum_erase Finset.univ x (Finset.mem_univ z₀)
    have hz₁_mem : z₁ ∈ Finset.univ.erase z₀ := Finset.mem_erase.mpr ⟨hne, Finset.mem_univ z₁⟩
    have hsingle := Finset.single_le_sum
      (fun z hz ↦ hnonneg z (Finset.mem_of_mem_erase hz)) hz₁_mem
    linarith
  · rintro ⟨hbin, ⟨z₀, hz₀, huniq⟩⟩
    refine ⟨hbin, ?_⟩
    rw [Finset.sum_eq_single z₀]
    · exact hz₀
    · intro z _ hne
      rcases hbin z with h0 | h1
      · exact h0
      · exact (hne (huniq z h1)).elim
    · intro hnot
      exact (hnot (Finset.mem_univ z₀)).elim

/-- A vector satisfies `IsOneHotDecision` if and only if it equals `oneHotDecision z₀` for some
zone `z₀`. -/
theorem isOneHotDecision_iff_exists_eq_oneHotDecision {Z : Type*} [Fintype Z] (x : Z → ℝ) :
    IsOneHotDecision x ↔ ∃ z₀, x = oneHotDecision z₀ := by
  constructor
  · intro hx
    obtain ⟨hbin, z₀, hz₀, huniq⟩ := (isOneHotDecision_iff_existsUnique x).mp hx
    refine ⟨z₀, funext fun z ↦ ?_⟩
    by_cases hz : z = z₀
    · subst hz
      rw [hz₀, oneHotDecision_self]
    · rw [oneHotDecision_of_ne hz]
      rcases hbin z with h0 | h1
      · exact h0
      · exact (hz (huniq z h1)).elim
  · rintro ⟨z₀, rfl⟩
    exact isOneHotDecision_oneHotDecision z₀

/-- Summing against a one-hot decision evaluates the function at the chosen zone. -/
@[simp]
theorem sum_mul_of_oneHotDecision {Z : Type*} [Fintype Z] (z₀ : Z) (f : Z → ℝ) :
    ∑ z, oneHotDecision z₀ z * f z = f z₀ := by
  rw [Finset.sum_eq_single z₀]
  · simp
  · intro z _ hz
    simp [hz]
  · intro hnot
    exact (hnot (Finset.mem_univ z₀)).elim

/-- Right-hand multiplication against a one-hot decision evaluates the function at the chosen zone.
-/
@[simp]
theorem sum_mul_oneHotDecision_right {Z : Type*} [Fintype Z] (z₀ : Z) (f : Z → ℝ) :
    ∑ z, f z * oneHotDecision z₀ z = f z₀ := by
  simp_rw [mul_comm (f _) (oneHotDecision z₀ _)]
  exact sum_mul_of_oneHotDecision z₀ f

/-- Set `Z_t^{heli}(x)` of zones within helicopter extinguishing radius `ρHeli` of a selected
zone. -/
def heliExtinguishSet {Z : Type*} [PseudoMetricSpace Z] [Fintype Z]
    (ρHeli : ℝ) (x : Z → ℝ) : Finset Z :=
  let _ := Classical.propDecidable
  Finset.univ.filter fun z' ↦ ∃ z, x z = 1 ∧ dist z' z ≤ ρHeli

/-- Defining formula for `heliExtinguishSet`. -/
theorem heliExtinguishSet_def {Z : Type*} [PseudoMetricSpace Z] [Fintype Z]
    (ρHeli : ℝ) (x : Z → ℝ) :
    heliExtinguishSet ρHeli x =
      (let _ := Classical.propDecidable
       Finset.univ.filter fun z' ↦ ∃ z, x z = 1 ∧ dist z' z ≤ ρHeli) :=
  (rfl)

/-- Membership characterization for `heliExtinguishSet`. -/
theorem mem_heliExtinguishSet {Z : Type*} [PseudoMetricSpace Z] [Fintype Z]
    (ρHeli : ℝ) (x : Z → ℝ) (z' : Z) :
    z' ∈ heliExtinguishSet ρHeli x ↔ ∃ z, x z = 1 ∧ dist z' z ≤ ρHeli := by
  classical
  simp [heliExtinguishSet_def]

/-- For a one-hot decision at `z₀`, `heliExtinguishSet` is the closed `ρHeli`-ball around `z₀`. -/
@[simp, grind =]
theorem mem_heliExtinguishSet_oneHotDecision {Z : Type*} [PseudoMetricSpace Z] [Fintype Z]
    (ρHeli : ℝ) (z₀ z' : Z) :
    z' ∈ heliExtinguishSet ρHeli (oneHotDecision z₀) ↔ dist z' z₀ ≤ ρHeli := by
  rw [mem_heliExtinguishSet]
  simp [oneHotDecision_eq_one_iff]

/-- Set `Z_t^{obs}(r)` of zones within drone field-of-view radius `ρObs` of a selected location. -/
def droneObsSet {Z : Type*} [PseudoMetricSpace Z] [Fintype Z]
    (ρObs : ℝ) (r : Z → ℝ) : Finset Z :=
  let _ := Classical.propDecidable
  Finset.univ.filter fun z' ↦ ∃ z, r z = 1 ∧ dist z' z ≤ ρObs

/-- Defining formula for `droneObsSet`. -/
theorem droneObsSet_def {Z : Type*} [PseudoMetricSpace Z] [Fintype Z]
    (ρObs : ℝ) (r : Z → ℝ) :
    droneObsSet ρObs r =
      (let _ := Classical.propDecidable
       Finset.univ.filter fun z' ↦ ∃ z, r z = 1 ∧ dist z' z ≤ ρObs) :=
  (rfl)

/-- Membership characterization for `droneObsSet`. -/
theorem mem_droneObsSet {Z : Type*} [PseudoMetricSpace Z] [Fintype Z]
    (ρObs : ℝ) (r : Z → ℝ) (z' : Z) :
    z' ∈ droneObsSet ρObs r ↔ ∃ z, r z = 1 ∧ dist z' z ≤ ρObs := by
  classical
  simp [droneObsSet_def]

/-- For a one-hot position at `z₀`, `droneObsSet` is the closed `ρObs`-ball around `z₀`. -/
@[simp, grind =]
theorem mem_droneObsSet_oneHotDecision {Z : Type*} [PseudoMetricSpace Z] [Fintype Z]
    (ρObs : ℝ) (z₀ z' : Z) :
    z' ∈ droneObsSet ρObs (oneHotDecision z₀) ↔ dist z' z₀ ≤ ρObs := by
  rw [mem_droneObsSet]
  simp [oneHotDecision_eq_one_iff]

/-- Binary field-of-view mask matrix `M` whose `z₀`-column indicates zones observable from `z₀`. -/
def fovMask {Z : Type*} [PseudoMetricSpace Z] (ρObs : ℝ) : Matrix Z Z ℝ :=
  let _ := Classical.propDecidable
  Matrix.of fun z z' ↦ if dist z z' ≤ ρObs then 1 else 0

/-- Defining formula for `fovMask`. -/
theorem fovMask_def {Z : Type*} [PseudoMetricSpace Z] (ρObs : ℝ) :
    fovMask ρObs =
      (let _ := Classical.propDecidable
       Matrix.of fun (z z' : Z) ↦ if dist z z' ≤ ρObs then 1 else 0) :=
  (rfl)

/-- Entry `(z, z')` of `fovMask ρObs` indicates whether `dist z z' ≤ ρObs`. -/
@[simp, grind =]
theorem fovMask_apply {Z : Type*} [PseudoMetricSpace Z] (ρObs : ℝ) (z z' : Z) :
    fovMask ρObs z z' =
      (let _ := Classical.propDecidable; if dist z z' ≤ ρObs then 1 else 0) := (rfl)

/-- Applying `fovMask ρObs` to a one-hot position vector yields the indicator of `droneObsSet`. -/
theorem fovMask_mulVec_oneHotDecision {Z : Type*} [PseudoMetricSpace Z] [Fintype Z]
    (ρObs : ℝ) (z₀ z : Z) :
    (fovMask ρObs *ᵥ oneHotDecision z₀) z =
      (let _ := Classical.propDecidable
       if z ∈ droneObsSet ρObs (oneHotDecision z₀) then 1 else 0) := by
  classical
  dsimp only [Matrix.mulVec, dotProduct]
  simp only [fovMask_apply, sum_mul_oneHotDecision_right, mem_droneObsSet_oneHotDecision]

/-- Applying `fovMask ρObs` to a one-hot position vector directly tests `dist z z₀ ≤ ρObs`. -/
theorem fovMask_mulVec_oneHotDecision_eq_ite_dist {Z : Type*} [PseudoMetricSpace Z] [Fintype Z]
    (ρObs : ℝ) (z₀ z : Z) :
    (fovMask ρObs *ᵥ oneHotDecision z₀) z =
      (let _ := Classical.propDecidable; if dist z z₀ ≤ ρObs then 1 else 0) := by
  classical
  rw [fovMask_mulVec_oneHotDecision, mem_droneObsSet_oneHotDecision]

/-- Binary one-step reachability matrix `V` whose `z₀`-column indicates zones within distance
`dMax` of `z₀`. -/
def reachMask {Z : Type*} [PseudoMetricSpace Z] (dMax : ℝ) : Matrix Z Z ℝ :=
  let _ := Classical.propDecidable
  Matrix.of fun z z' ↦ if dist z z' ≤ dMax then 1 else 0

/-- Defining formula for `reachMask`. -/
theorem reachMask_def {Z : Type*} [PseudoMetricSpace Z] (dMax : ℝ) :
    reachMask dMax =
      (let _ := Classical.propDecidable
       Matrix.of fun (z z' : Z) ↦ if dist z z' ≤ dMax then 1 else 0) :=
  (rfl)

/-- Entry `(z, z')` of `reachMask dMax` indicates whether `dist z z' ≤ dMax`. -/
@[simp, grind =]
theorem reachMask_apply {Z : Type*} [PseudoMetricSpace Z] (dMax : ℝ) (z z' : Z) :
    reachMask dMax z z' =
      (let _ := Classical.propDecidable; if dist z z' ≤ dMax then 1 else 0) := (rfl)

/-- Applying `reachMask dMax` to a one-hot position vector yields the indicator of the reachable
`dMax`-ball around `z₀`. -/
theorem reachMask_mulVec_oneHotDecision {Z : Type*} [PseudoMetricSpace Z] [Fintype Z]
    (dMax : ℝ) (z₀ z : Z) :
    (reachMask dMax *ᵥ oneHotDecision z₀) z =
      (let _ := Classical.propDecidable; if dist z z₀ ≤ dMax then 1 else 0) := by
  classical
  dsimp only [Matrix.mulVec, dotProduct]
  simp only [reachMask_apply, sum_mul_oneHotDecision_right]

end DecisionsAndMasks

section SpreadAndFuelTransitions

/-- Updated set of extinguished zones `Z_t^{ext} = Z_{t-1}^{ext} ∪ Z_t^{heli}(x_t^{heli})`. -/
def extinguishedSetUpdate {Z : Type*} [PseudoMetricSpace Z] [Fintype Z]
    (prevExt : Finset Z) (ρHeli : ℝ) (xHeli : Z → ℝ) : Finset Z :=
  let _ := Classical.decEq Z
  prevExt ∪ heliExtinguishSet ρHeli xHeli

/-- Defining formula for `extinguishedSetUpdate`. -/
theorem extinguishedSetUpdate_def {Z : Type*} [PseudoMetricSpace Z] [Fintype Z]
    (prevExt : Finset Z) (ρHeli : ℝ) (xHeli : Z → ℝ) :
    extinguishedSetUpdate prevExt ρHeli xHeli =
      (let _ := Classical.decEq Z; prevExt ∪ heliExtinguishSet ρHeli xHeli) := (rfl)

/-- Membership characterization for `extinguishedSetUpdate`. -/
@[simp, grind =]
theorem mem_extinguishedSetUpdate {Z : Type*} [PseudoMetricSpace Z] [Fintype Z]
    (prevExt : Finset Z) (ρHeli : ℝ) (xHeli : Z → ℝ) (z : Z) :
    z ∈ extinguishedSetUpdate prevExt ρHeli xHeli ↔
      z ∈ prevExt ∨ z ∈ heliExtinguishSet ρHeli xHeli := by
  classical
  rw [extinguishedSetUpdate_def, Finset.mem_union]

/-- Monotonicity of extinguished zones: previously extinguished zones remain extinguished. -/
theorem subset_extinguishedSetUpdate {Z : Type*} [PseudoMetricSpace Z] [Fintype Z]
    (prevExt : Finset Z) (ρHeli : ℝ) (xHeli : Z → ℝ) :
    prevExt ⊆ extinguishedSetUpdate prevExt ρHeli xHeli := by
  intro z hz
  exact (mem_extinguishedSetUpdate prevExt ρHeli xHeli z).mpr (Or.inl hz)

/-- Newly extinguished zones are contained in `extinguishedSetUpdate`. -/
theorem heliExtinguishSet_subset_extinguishedSetUpdate {Z : Type*} [PseudoMetricSpace Z] [Fintype Z]
    (prevExt : Finset Z) (ρHeli : ℝ) (xHeli : Z → ℝ) :
    heliExtinguishSet ρHeli xHeli ⊆ extinguishedSetUpdate prevExt ρHeli xHeli := by
  intro z hz
  exact (mem_extinguishedSetUpdate prevExt ρHeli xHeli z).mpr (Or.inr hz)

/-- Equality with `Finset.union` when `Z` has a `DecidableEq` instance. -/
theorem extinguishedSetUpdate_eq_union {Z : Type*} [PseudoMetricSpace Z] [Fintype Z]
    [DecidableEq Z] (prevExt : Finset Z) (ρHeli : ℝ) (xHeli : Z → ℝ) :
    extinguishedSetUpdate prevExt ρHeli xHeli = prevExt ∪ heliExtinguishSet ρHeli xHeli := by
  ext z
  simp

/-- Post-decision ignition indicator `K_{tz}^x = K_{tz} 1_{Z \ Z_t^{ext}}`. -/
def postDecisionIgnition {Z : Type*} (K : Z → ℝ) (extSet : Finset Z) (z : Z) : ℝ :=
  let _ := Classical.propDecidable
  if z ∈ extSet then 0 else K z

/-- Defining formula for `postDecisionIgnition`. -/
theorem postDecisionIgnition_def {Z : Type*} (K : Z → ℝ) (extSet : Finset Z) (z : Z) :
    postDecisionIgnition K extSet z =
      (let _ := Classical.propDecidable; if z ∈ extSet then 0 else K z) := (rfl)

/-- Post-decision ignition vanishes on extinguished zones. -/
@[simp, grind =]
theorem postDecisionIgnition_of_mem {Z : Type*} (K : Z → ℝ) {extSet : Finset Z} {z : Z}
    (hz : z ∈ extSet) : postDecisionIgnition K extSet z = 0 := by
  classical
  simp [postDecisionIgnition_def, hz]

/-- Post-decision ignition preserves the prior indicator outside `extSet`. -/
@[simp, grind =]
theorem postDecisionIgnition_of_notMem {Z : Type*} (K : Z → ℝ) {extSet : Finset Z} {z : Z}
    (hz : z ∉ extSet) : postDecisionIgnition K extSet z = K z := by
  classical
  simp [postDecisionIgnition_def, hz]

/-- Post-decision ignition preserves `{0, 1}`-valuedness. -/
theorem postDecisionIgnition_eq_zero_or_one {Z : Type*} {K : Z → ℝ} (extSet : Finset Z)
    (hK : ∀ z, K z = 0 ∨ K z = 1) (z : Z) :
    postDecisionIgnition K extSet z = 0 ∨ postDecisionIgnition K extSet z = 1 := by
  by_cases hz : z ∈ extSet
  · exact Or.inl (postDecisionIgnition_of_mem K hz)
  · rw [postDecisionIgnition_of_notMem K hz]
    exact hK z

/-- Next-step ignition indicator `K_{t+1,z} = 1 - ∏_{z'} (1 - a_{t+1,zz'} K_{tz'}^x)`. -/
def nextIgnitionIndicator {Z : Type*} [Fintype Z] (adj : Matrix Z Z ℝ)
    (Kx : Z → ℝ) (z : Z) : ℝ :=
  1 - ∏ z' : Z, (1 - adj z z' * Kx z')

/-- Defining formula for `nextIgnitionIndicator`. -/
theorem nextIgnitionIndicator_def {Z : Type*} [Fintype Z] (adj : Matrix Z Z ℝ)
    (Kx : Z → ℝ) (z : Z) :
    nextIgnitionIndicator adj Kx z = 1 - ∏ z' : Z, (1 - adj z z' * Kx z') := (rfl)

/-- Binary preservation: if `adj` and `Kx` are `{0, 1}`-valued, so is `nextIgnitionIndicator`. -/
theorem nextIgnitionIndicator_eq_zero_or_one {Z : Type*} [Fintype Z] {adj : Matrix Z Z ℝ}
    {Kx : Z → ℝ} (hadj : ∀ z z', adj z z' = 0 ∨ adj z z' = 1)
    (hKx : ∀ z', Kx z' = 0 ∨ Kx z' = 1) (z : Z) :
    nextIgnitionIndicator adj Kx z = 0 ∨ nextIgnitionIndicator adj Kx z = 1 := by
  have hfac : ∀ z', 1 - adj z z' * Kx z' = 0 ∨ 1 - adj z z' * Kx z' = 1 := fun z' ↦ by
    rcases hadj z z' with ha | ha <;> rcases hKx z' with hk | hk <;> simp [ha, hk]
  have hprod : (∏ z' : Z, (1 - adj z z' * Kx z')) = 0 ∨
      (∏ z' : Z, (1 - adj z z' * Kx z')) = 1 := by
    by_cases hex : ∃ z', 1 - adj z z' * Kx z' = 0
    · obtain ⟨z', hz'⟩ := hex
      exact Or.inl (Finset.prod_eq_zero (Finset.mem_univ z') hz')
    · push Not at hex
      refine Or.inr (Finset.prod_eq_one fun z' _ ↦ ?_)
      exact (hfac z').resolve_left (hex z')
  rw [nextIgnitionIndicator_def]
  rcases hprod with h0 | h1
  · exact Or.inr (by linarith)
  · exact Or.inl (by linarith)

/-- Disjunction characterization: `nextIgnitionIndicator adj Kx z = 1` iff some post-decision
ignited neighbor `z'` has an active spread edge to `z`. -/
theorem nextIgnitionIndicator_eq_one_iff {Z : Type*} [Fintype Z] {adj : Matrix Z Z ℝ}
    {Kx : Z → ℝ} (hadj : ∀ z z', adj z z' = 0 ∨ adj z z' = 1)
    (hKx : ∀ z', Kx z' = 0 ∨ Kx z' = 1) (z : Z) :
    nextIgnitionIndicator adj Kx z = 1 ↔ ∃ z', adj z z' = 1 ∧ Kx z' = 1 := by
  rw [nextIgnitionIndicator_def]
  have hsub : 1 - ∏ z' : Z, (1 - adj z z' * Kx z') = 1 ↔
      ∏ z' : Z, (1 - adj z z' * Kx z') = 0 := ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  rw [hsub, Finset.prod_eq_zero_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨z', _, hz'⟩
    have hmul : adj z z' * Kx z' = 1 := by linarith
    rcases hadj z z' with ha | ha <;> rcases hKx z' with hk | hk
    · simp [ha, hk] at hmul
    · simp [ha, hk] at hmul
    · simp [ha, hk] at hmul
    · exact ⟨z', ha, hk⟩
  · rintro ⟨z', ha1, hk1⟩
    exact ⟨z', Finset.mem_univ z', by simp [ha1, hk1]⟩

/-- Characterization of non-ignition at the next time step. -/
theorem nextIgnitionIndicator_eq_zero_iff {Z : Type*} [Fintype Z] {adj : Matrix Z Z ℝ}
    {Kx : Z → ℝ} (hadj : ∀ z z', adj z z' = 0 ∨ adj z z' = 1)
    (hKx : ∀ z', Kx z' = 0 ∨ Kx z' = 1) (z : Z) :
    nextIgnitionIndicator adj Kx z = 0 ↔ ¬ ∃ z', adj z z' = 1 ∧ Kx z' = 1 := by
  rw [← nextIgnitionIndicator_eq_one_iff hadj hKx z]
  rcases nextIgnitionIndicator_eq_zero_or_one hadj hKx z with h0 | h1
  · simp [h0]
  · simp [h1]

/-- Realized binary fire-spread adjacency matrix removing extinguished zones and connecting
`(z', z)` whenever the spread distance `L z z'` reaches `dist z z'`. -/
def spreadAdjMatrix {Z : Type*} [PseudoMetricSpace Z] (extSet : Finset Z) (L : Matrix Z Z ℝ) :
    Matrix Z Z ℝ :=
  let _ := Classical.propDecidable
  Matrix.of fun z z' ↦ if z ∈ extSet then 0 else if dist z z' ≤ L z z' then 1 else 0

/-- Defining formula for `spreadAdjMatrix`. -/
theorem spreadAdjMatrix_def {Z : Type*} [PseudoMetricSpace Z] (extSet : Finset Z)
    (L : Matrix Z Z ℝ) :
    spreadAdjMatrix extSet L =
      (let _ := Classical.propDecidable
       Matrix.of fun (z z' : Z) ↦
         if z ∈ extSet then 0 else if dist z z' ≤ L z z' then 1 else 0) :=
  (rfl)

/-- Extinguished zones have zero incoming entries in `spreadAdjMatrix`. -/
@[simp, grind =]
theorem spreadAdjMatrix_of_mem {Z : Type*} [PseudoMetricSpace Z] {extSet : Finset Z}
    (L : Matrix Z Z ℝ) {z : Z} (hz : z ∈ extSet) (z' : Z) :
    spreadAdjMatrix extSet L z z' = 0 := by
  classical
  simp [spreadAdjMatrix_def, hz]

/-- On non-extinguished zones, `spreadAdjMatrix` indicates whether `dist z z' ≤ L z z'`. -/
theorem spreadAdjMatrix_of_notMem {Z : Type*} [PseudoMetricSpace Z] {extSet : Finset Z}
    (L : Matrix Z Z ℝ) {z : Z} (hz : z ∉ extSet) (z' : Z) :
    spreadAdjMatrix extSet L z z' =
      (let _ := Classical.propDecidable; if dist z z' ≤ L z z' then 1 else 0) := by
  classical
  simp [spreadAdjMatrix_def, hz]

/-- Every entry of `spreadAdjMatrix` is `0` or `1`. -/
theorem spreadAdjMatrix_eq_zero_or_one {Z : Type*} [PseudoMetricSpace Z] (extSet : Finset Z)
    (L : Matrix Z Z ℝ) (z z' : Z) :
    spreadAdjMatrix extSet L z z' = 0 ∨ spreadAdjMatrix extSet L z z' = 1 := by
  classical
  by_cases hz : z ∈ extSet
  · exact Or.inl (spreadAdjMatrix_of_mem L hz z')
  · rw [spreadAdjMatrix_of_notMem L hz z']
    split_ifs <;> simp

/-- Permanence (non-reignition): an extinguished zone remains unignited after spread. -/
theorem nextIgnitionIndicator_spreadAdjMatrix_of_mem {Z : Type*} [PseudoMetricSpace Z] [Fintype Z]
    (extSet : Finset Z) (L : Matrix Z Z ℝ) (Kx : Z → ℝ) {z : Z} (hz : z ∈ extSet) :
    nextIgnitionIndicator (spreadAdjMatrix extSet L) Kx z = 0 := by
  rw [nextIgnitionIndicator_def]
  have hprod : ∏ z' : Z, (1 - spreadAdjMatrix extSet L z z' * Kx z') = 1 :=
    Finset.prod_eq_one fun z' _ ↦ by simp [spreadAdjMatrix_of_mem L hz z']
  linarith

/-- Self-persistence for `[0, 1]`-valued ignition indicators: any non-extinguished zone with
nonnegative self-spread `0 ≤ L z z` remains at least as ignited after one spread step. -/
theorem postDecisionIgnition_le_nextIgnitionIndicator_of_unitInterval {Z : Type*}
    [PseudoMetricSpace Z] [Fintype Z] {K : Z → ℝ} (extSet : Finset Z) (L : Matrix Z Z ℝ)
    (hK : ∀ z', 0 ≤ K z' ∧ K z' ≤ 1) {z : Z} (hz : z ∉ extSet) (hL : 0 ≤ L z z) :
    postDecisionIgnition K extSet z ≤
      nextIgnitionIndicator (spreadAdjMatrix extSet L) (postDecisionIgnition K extSet) z := by
  classical
  have hKx_mem : ∀ z', 0 ≤ postDecisionIgnition K extSet z' ∧
      postDecisionIgnition K extSet z' ≤ 1 := fun z' ↦ by
    by_cases hz' : z' ∈ extSet
    · simp [hz']
    · rw [postDecisionIgnition_of_notMem K hz']
      exact hK z'
  have hfac_mem : ∀ z', 0 ≤ 1 - spreadAdjMatrix extSet L z z' * postDecisionIgnition K extSet z' ∧
      1 - spreadAdjMatrix extSet L z z' * postDecisionIgnition K extSet z' ≤ 1 := fun z' ↦ by
    rcases spreadAdjMatrix_eq_zero_or_one extSet L z z' with ha0 | ha1
    · simp [ha0]
    · have hk := hKx_mem z'
      rw [ha1, one_mul]
      exact ⟨sub_nonneg.mpr hk.2, sub_le_self _ hk.1⟩
  have hprod_le :
      ∏ z' : Z, (1 - spreadAdjMatrix extSet L z z' * postDecisionIgnition K extSet z') ≤
        1 - spreadAdjMatrix extSet L z z * postDecisionIgnition K extSet z := by
    have hmul := Finset.mul_prod_erase (s := Finset.univ)
      (f := fun z' ↦ 1 - spreadAdjMatrix extSet L z z' * postDecisionIgnition K extSet z')
      (a := z) (Finset.mem_univ z)
    rw [← hmul]
    have hrest_le : ∏ z' ∈ Finset.univ.erase z,
        (1 - spreadAdjMatrix extSet L z z' * postDecisionIgnition K extSet z') ≤ 1 :=
      Finset.prod_le_one₀ (fun z' _ ↦ (hfac_mem z').1) (fun z' _ ↦ (hfac_mem z').2)
    exact mul_le_of_le_one_right (hfac_mem z).1 hrest_le
  have hadj_zz : spreadAdjMatrix extSet L z z = 1 := by
    rw [spreadAdjMatrix_of_notMem L hz z]
    simp [hL]
  rw [nextIgnitionIndicator_def]
  rw [hadj_zz, one_mul] at hprod_le
  linarith

/-- Self-persistence for binary ignition indicators: any non-extinguished zone with nonnegative
self-spread `0 ≤ L z z` satisfies `K_z^x ≤ K_{t+1,z}`. -/
theorem postDecisionIgnition_le_nextIgnitionIndicator {Z : Type*} [PseudoMetricSpace Z]
    [Fintype Z] {K : Z → ℝ} (extSet : Finset Z) (L : Matrix Z Z ℝ)
    (hK : ∀ z', K z' = 0 ∨ K z' = 1) {z : Z} (hz : z ∉ extSet) (hL : 0 ≤ L z z) :
    postDecisionIgnition K extSet z ≤
      nextIgnitionIndicator (spreadAdjMatrix extSet L) (postDecisionIgnition K extSet) z :=
  postDecisionIgnition_le_nextIgnitionIndicator_of_unitInterval extSet L
    (fun z' ↦ by rcases hK z' with h0 | h1 <;> constructor <;> linarith) hz hL

/-- Multi-step rollout of the extinguished zone set `Z_{t-1}^{ext}` starting from `ext₀`. -/
def extStep {Z : Type*} [PseudoMetricSpace Z] [Fintype Z]
    (ext₀ : Finset Z) (ρHeli : ℝ) (xHeli : ℕ → Z → ℝ) : ℕ → Finset Z
  | 0 => ext₀
  | t + 1 => extinguishedSetUpdate (extStep ext₀ ρHeli xHeli t) ρHeli (xHeli t)

/-- Defining base equation for `extStep`. -/
@[simp]
theorem extStep_zero {Z : Type*} [PseudoMetricSpace Z] [Fintype Z]
    (ext₀ : Finset Z) (ρHeli : ℝ) (xHeli : ℕ → Z → ℝ) :
    extStep ext₀ ρHeli xHeli 0 = ext₀ := (rfl)

/-- Defining recurrence for `extStep`. -/
@[simp]
theorem extStep_succ {Z : Type*} [PseudoMetricSpace Z] [Fintype Z]
    (ext₀ : Finset Z) (ρHeli : ℝ) (xHeli : ℕ → Z → ℝ) (t : ℕ) :
    extStep ext₀ ρHeli xHeli (t + 1) =
      extinguishedSetUpdate (extStep ext₀ ρHeli xHeli t) ρHeli (xHeli t) := (rfl)

/-- Multi-step rollout of zone ignition indicators `K_t` along helicopter decisions `xHeli` and
spread lengths `L`. -/
def ignitionRollout {Z : Type*} [PseudoMetricSpace Z] [Fintype Z]
    (ext₀ : Finset Z) (K₀ : Z → ℝ) (ρHeli : ℝ) (xHeli : ℕ → Z → ℝ) (L : ℕ → Matrix Z Z ℝ) :
    ℕ → Z → ℝ
  | 0 => K₀
  | t + 1 =>
    let extCurr := extStep ext₀ ρHeli xHeli (t + 1)
    let Kx := postDecisionIgnition (ignitionRollout ext₀ K₀ ρHeli xHeli L t) extCurr
    nextIgnitionIndicator (spreadAdjMatrix extCurr (L t)) Kx

/-- Defining base equation for `ignitionRollout`. -/
@[simp]
theorem ignitionRollout_zero {Z : Type*} [PseudoMetricSpace Z] [Fintype Z]
    (ext₀ : Finset Z) (K₀ : Z → ℝ) (ρHeli : ℝ) (xHeli : ℕ → Z → ℝ)
    (L : ℕ → Matrix Z Z ℝ) :
    ignitionRollout ext₀ K₀ ρHeli xHeli L 0 = K₀ := (rfl)

/-- Defining recurrence for `ignitionRollout`. -/
@[simp]
theorem ignitionRollout_succ {Z : Type*} [PseudoMetricSpace Z] [Fintype Z]
    (ext₀ : Finset Z) (K₀ : Z → ℝ) (ρHeli : ℝ) (xHeli : ℕ → Z → ℝ)
    (L : ℕ → Matrix Z Z ℝ) (t : ℕ) :
    ignitionRollout ext₀ K₀ ρHeli xHeli L (t + 1) =
      let extCurr := extStep ext₀ ρHeli xHeli (t + 1)
      let Kx := postDecisionIgnition (ignitionRollout ext₀ K₀ ρHeli xHeli L t) extCurr
      nextIgnitionIndicator (spreadAdjMatrix extCurr (L t)) Kx := (rfl)

/-- The extinguished zone set grows monotonically along a multi-step rollout. -/
theorem extStep_mono {Z : Type*} [PseudoMetricSpace Z] [Fintype Z]
    (ext₀ : Finset Z) (ρHeli : ℝ) (xHeli : ℕ → Z → ℝ) {s t : ℕ} (hst : s ≤ t) :
    extStep ext₀ ρHeli xHeli s ⊆ extStep ext₀ ρHeli xHeli t := by
  induction t with
  | zero =>
    obtain rfl : s = 0 := Nat.le_zero.mp hst
    exact Finset.Subset.rfl
  | succ t ih =>
    rcases Nat.eq_or_lt_of_le hst with rfl | hlt
    · exact Finset.Subset.rfl
    · exact (ih (Nat.lt_succ_iff.mp hlt)).trans
        (subset_extinguishedSetUpdate (extStep ext₀ ρHeli xHeli t) ρHeli (xHeli t))

/-- Multi-step non-reignition permanence: once a zone lies in `extStep ... s`, it stays
unignited at all subsequent rollout times `t + 1` with `s ≤ t`. -/
theorem ignitionRollout_eq_zero_of_mem_extStep {Z : Type*} [PseudoMetricSpace Z] [Fintype Z]
    (ext₀ : Finset Z) (K₀ : Z → ℝ) (ρHeli : ℝ) (xHeli : ℕ → Z → ℝ)
    (L : ℕ → Matrix Z Z ℝ) {s t : ℕ} (hst : s ≤ t) {z : Z}
    (hz : z ∈ extStep ext₀ ρHeli xHeli s) :
    ignitionRollout ext₀ K₀ ρHeli xHeli L (t + 1) z = 0 := by
  have hz' : z ∈ extStep ext₀ ρHeli xHeli (t + 1) :=
    extStep_mono ext₀ ρHeli xHeli (hst.trans (Nat.le_succ t)) hz
  rw [ignitionRollout_succ]
  exact nextIgnitionIndicator_spreadAdjMatrix_of_mem _ _ _ hz'

/-- Multi-step non-reignition permanence indexed by `1 ≤ s ≤ t`: any zone extinguished by step
`s ≥ 1` has ignition indicator `0` at every time `t ≥ s`. -/
theorem ignitionRollout_eq_zero_of_mem_extStep_pos {Z : Type*} [PseudoMetricSpace Z] [Fintype Z]
    (ext₀ : Finset Z) (K₀ : Z → ℝ) (ρHeli : ℝ) (xHeli : ℕ → Z → ℝ)
    (L : ℕ → Matrix Z Z ℝ) {s t : ℕ} (hs : 1 ≤ s) (hst : s ≤ t) {z : Z}
    (hz : z ∈ extStep ext₀ ρHeli xHeli s) :
    ignitionRollout ext₀ K₀ ρHeli xHeli L t z = 0 := by
  cases t with
  | zero => exact (Nat.not_succ_le_zero 0 (hs.trans hst)).elim
  | succ m =>
    have hz' := extStep_mono ext₀ ρHeli xHeli hst hz
    rw [ignitionRollout_succ]
    exact nextIgnitionIndicator_spreadAdjMatrix_of_mem _ _ _ hz'

/-- Post-decision burning fuel level `Q_{tz}^x = Q_{tz} K_{tz}^x`. -/
def postFuelQ (Q Kx : ℝ) : ℝ := Q * Kx

/-- Defining formula for `postFuelQ`. -/
theorem postFuelQ_def (Q Kx : ℝ) : postFuelQ Q Kx = Q * Kx := (rfl)

/-- Post-decision healthy fuel level `H_{tz}^x = H_{tz}`. -/
def postFuelH (H : ℝ) : ℝ := H

/-- Defining formula for `postFuelH`. -/
theorem postFuelH_def (H : ℝ) : postFuelH H = H := (rfl)

/-- Post-decision dead fuel level `D_{tz}^x = D_{tz} + Q_{tz}(1 - K_{tz}^x)`. -/
def postFuelD (D Q Kx : ℝ) : ℝ := D + Q * (1 - Kx)

/-- Defining formula for `postFuelD`. -/
theorem postFuelD_def (D Q Kx : ℝ) : postFuelD D Q Kx = D + Q * (1 - Kx) := (rfl)

/-- Exact fuel conservation across the post-decision update. -/
theorem postFuel_sum_eq (Q H D Kx : ℝ) :
    postFuelQ Q Kx + postFuelH H + postFuelD D Q Kx = Q + H + D := by
  rw [postFuelQ_def, postFuelH_def, postFuelD_def]
  ring

/-- Next-step burning fuel transition
`Q_{t+1,z} = Q_{tz}^x - ξ Q_{tz}^x + λ Q_{tz}^x H_{tz} + Q^{init} (K_{t+1,z} - K_{tz}^x)`. -/
def nextFuelQ (ξ lam qInit Qx H Kx Knext : ℝ) : ℝ :=
  Qx - ξ * Qx + lam * Qx * H + qInit * (Knext - Kx)

/-- Defining formula for `nextFuelQ`. -/
theorem nextFuelQ_def (ξ lam qInit Qx H Kx Knext : ℝ) :
    nextFuelQ ξ lam qInit Qx H Kx Knext =
      Qx - ξ * Qx + lam * Qx * H + qInit * (Knext - Kx) := (rfl)

/-- Next-step healthy fuel transition
`H_{t+1,z} = H_{tz}^x - λ Q_{tz}^x H_{tz} - Q^{init} (K_{t+1,z} - K_{tz}^x)` (with
`H_{tz}^x = H_{tz}`). -/
def nextFuelH (lam qInit Qx H Kx Knext : ℝ) : ℝ :=
  H - lam * Qx * H - qInit * (Knext - Kx)

/-- Defining formula for `nextFuelH`. -/
theorem nextFuelH_def (lam qInit Qx H Kx Knext : ℝ) :
    nextFuelH lam qInit Qx H Kx Knext = H - lam * Qx * H - qInit * (Knext - Kx) := (rfl)

/-- Next-step dead fuel transition `D_{t+1,z} = D_{tz}^x + ξ Q_{tz}^x`. -/
def nextFuelD (ξ Dx Qx : ℝ) : ℝ := Dx + ξ * Qx

/-- Defining formula for `nextFuelD`. -/
theorem nextFuelD_def (ξ Dx Qx : ℝ) : nextFuelD ξ Dx Qx = Dx + ξ * Qx := (rfl)

/-- Standalone conservation identity for the intrazone fuel transition step. -/
theorem nextFuel_sum_eq (ξ lam qInit Qx H Dx Kx Knext : ℝ) :
    nextFuelQ ξ lam qInit Qx H Kx Knext + nextFuelH lam qInit Qx H Kx Knext +
        nextFuelD ξ Dx Qx =
      Qx + H + Dx := by
  rw [nextFuelQ_def, nextFuelH_def, nextFuelD_def]
  ring

/-- Two-stage fuel conservation composing post-decision and next-step transitions. -/
theorem nextFuel_comp_sum_eq (ξ lam qInit Q H D Kx Knext : ℝ) :
    nextFuelQ ξ lam qInit (postFuelQ Q Kx) (postFuelH H) Kx Knext +
        nextFuelH lam qInit (postFuelQ Q Kx) (postFuelH H) Kx Knext +
        nextFuelD ξ (postFuelD D Q Kx) (postFuelQ Q Kx) =
      Q + H + D := by
  rw [nextFuel_sum_eq, postFuel_sum_eq]

end SpreadAndFuelTransitions

section UnifiedFrameworkStates

/-- Pre-decision environment state
`S_t^{env} = ((Q_{tz}, H_{tz}, D_{tz}, K_{tz})_{z}, Z_{t-1}^{ext})`. -/
@[ext]
structure EnvState (Z : Type*) where
  /-- Burning fuel `Q_{tz}` in each zone. -/
  burning : Z → ℝ
  /-- Healthy fuel `H_{tz}` in each zone. -/
  healthy : Z → ℝ
  /-- Dead or extinguished fuel `D_{tz}` in each zone. -/
  dead : Z → ℝ
  /-- Binary ignition indicator `K_{tz}` in each zone. -/
  ignited : Z → ℝ
  /-- Set `Z_{t-1}^{ext}` of zones extinguished before time `t`. -/
  extSet : Finset Z

/-- Post-decision environment state
`S_t^{env,x} = ((Q_{tz}^x, H_{tz}^x, D_{tz}^x, K_{tz}^x)_z, Z_t^{ext})`. -/
@[ext]
structure PostEnvState (Z : Type*) where
  /-- Post-decision burning fuel `Q_{tz}^x` in each zone. -/
  burning : Z → ℝ
  /-- Post-decision healthy fuel `H_{tz}^x` in each zone. -/
  healthy : Z → ℝ
  /-- Post-decision dead or extinguished fuel `D_{tz}^x` in each zone. -/
  dead : Z → ℝ
  /-- Post-decision ignition indicator `K_{tz}^x` in each zone. -/
  ignited : Z → ℝ
  /-- Updated set `Z_t^{ext}` of extinguished zones after the helicopter decision. -/
  extSet : Finset Z

/-- Environment exogenous information `W_{t+1}^{env} = (\hat{A}_{t+1}, Z_t^{heli})`. -/
@[ext]
structure EnvExogenous (Z : Type*) where
  /-- Realized binary fire-spread adjacency matrix `\hat{A}_{t+1}`. -/
  adj : Matrix Z Z ℝ
  /-- Set `Z_t^{heli}` of zones extinguished by the helicopter at time `t`. -/
  heliSet : Finset Z

/-- Belief state `B_t = (\bar{p}_{tz}^K, \bar{p}_{tz}^Q, \bar{p}_{tz}^H, \bar{p}_{tz}^D)_z`. -/
@[ext]
structure BeliefState (Z : Type*) where
  /-- Estimated Bernoulli ignition probability `\bar{p}_{tz}^K` in each zone. -/
  pK : Z → ℝ
  /-- Estimated burning-fuel fraction `\bar{p}_{tz}^Q` in each zone. -/
  pQ : Z → ℝ
  /-- Estimated healthy-fuel fraction `\bar{p}_{tz}^H` in each zone. -/
  pH : Z → ℝ
  /-- Estimated dead-fuel fraction `\bar{p}_{tz}^D` in each zone. -/
  pD : Z → ℝ

/-- Drone pre-decision state
`S_t^{drone} = (R_t^{drone}, R_t^{batt}, U_t, φ_t, Z_{t-1}^{ext}, B_t)`. -/
@[ext]
structure DroneState (Z : Type*) where
  /-- One-hot physical location vector `R_t^{drone}` of the drone. -/
  pos : Z → ℝ
  /-- Remaining drone battery life `R_t^{batt}`. -/
  batt : ℝ
  /-- Current wind speed `U_t`. -/
  windSpeed : ℝ
  /-- Current wind direction `φ_t`. -/
  windDir : ℝ
  /-- Set `Z_{t-1}^{ext}` of extinguished zones known to the drone. -/
  extSet : Finset Z
  /-- Current belief state `B_t`. -/
  belief : BeliefState Z

/-- Helicopter pre-decision state `S_t^{heli} = (B_t)`. -/
@[ext]
structure HeliState (Z : Type*) where
  /-- Current belief state `B_t` communicated to the helicopter. -/
  belief : BeliefState Z

/-- Drone battery transition `R_{t+1}^{batt} = max(R_t^{batt} - 10, 0)`. -/
def nextBattery (b : ℝ) : ℝ := max (b - 10) 0

/-- Defining formula for `nextBattery`. -/
theorem nextBattery_def (b : ℝ) : nextBattery b = max (b - 10) 0 := (rfl)

/-- Remaining battery level after a step is always nonnegative. -/
@[simp]
theorem nextBattery_nonneg (b : ℝ) : 0 ≤ nextBattery b := le_max_right _ _

/-- From a nonnegative battery level, one step never increases battery life. -/
theorem nextBattery_le_self {b : ℝ} (hb : 0 ≤ b) : nextBattery b ≤ b := by
  rw [nextBattery_def]
  exact max_le (by linarith) hb

/-- Battery transition from zero remaining battery remains zero. -/
@[simp]
theorem nextBattery_zero : nextBattery 0 = 0 := by
  rw [nextBattery_def]
  norm_num

/-- Penalty indicator `I_t = 1` if `R_t^{batt} = 0` and the drone is at some zone `z ≠ z₀`, and `0`
otherwise. -/
def batteryFailIndicator {Z : Type*} [Fintype Z] (z₀ : Z) (batt : ℝ) (pos : Z → ℝ) : ℝ :=
  let _ := Classical.propDecidable
  if batt = 0 ∧ ∃ z ∈ (Finset.univ : Finset Z), z ≠ z₀ ∧ pos z = 1 then 1 else 0

/-- Defining formula for `batteryFailIndicator`. -/
theorem batteryFailIndicator_def {Z : Type*} [Fintype Z] (z₀ : Z) (batt : ℝ) (pos : Z → ℝ) :
    batteryFailIndicator z₀ batt pos =
      (let _ := Classical.propDecidable
       if batt = 0 ∧ ∃ z ∈ (Finset.univ : Finset Z), z ≠ z₀ ∧ pos z = 1 then 1 else 0) :=
  (rfl)

/-- The battery failure indicator takes values in `{0, 1}`. -/
theorem batteryFailIndicator_eq_zero_or_one {Z : Type*} [Fintype Z] (z₀ : Z) (batt : ℝ)
    (pos : Z → ℝ) :
    batteryFailIndicator z₀ batt pos = 0 ∨ batteryFailIndicator z₀ batt pos = 1 := by
  classical
  rw [batteryFailIndicator_def]
  split_ifs <;> simp

/-- When remaining battery is nonzero, the battery failure indicator is `0`. -/
@[simp, grind =]
theorem batteryFailIndicator_of_ne_zero {Z : Type*} [Fintype Z] (z₀ : Z) {batt : ℝ}
    (hb : batt ≠ 0) (pos : Z → ℝ) : batteryFailIndicator z₀ batt pos = 0 := by
  classical
  simp [batteryFailIndicator_def, hb]

/-- When the drone is positioned at the home base `z₀`, no failure penalty is incurred. -/
@[simp, grind =]
theorem batteryFailIndicator_oneHotDecision_home {Z : Type*} [Fintype Z] (z₀ : Z)
    (batt : ℝ) : batteryFailIndicator z₀ batt (oneHotDecision z₀) = 0 := by
  classical
  simp [batteryFailIndicator_def, oneHotDecision_eq_one_iff]

/-- When remaining battery is zero and the drone is at `z ≠ z₀`, the failure indicator is `1`. -/
theorem batteryFailIndicator_oneHotDecision_of_ne {Z : Type*} [Fintype Z] {z₀ z : Z}
    (hz : z ≠ z₀) : batteryFailIndicator z₀ 0 (oneHotDecision z) = 1 := by
  classical
  rw [batteryFailIndicator_def]
  simp only [Finset.mem_univ, true_and, oneHotDecision_eq_one_iff]
  split_ifs with h
  · rfl
  · exfalso
    exact h ⟨z, hz, rfl⟩

/-- One-step contribution cost `∑_{z ∈ Z} r_z Q_{t+1,z} + c^{fail} I_t`. -/
def oneStepCost {Z : Type*} [Fintype Z] (r : Z → ℝ) (Qnext : Z → ℝ)
    (cFail : ℝ) (failInd : ℝ) : ℝ :=
  (∑ z, r z * Qnext z) + cFail * failInd

/-- Defining formula for `oneStepCost`. -/
theorem oneStepCost_def {Z : Type*} [Fintype Z] (r : Z → ℝ) (Qnext : Z → ℝ)
    (cFail : ℝ) (failInd : ℝ) :
    oneStepCost r Qnext cFail failInd = (∑ z, r z * Qnext z) + cFail * failInd := (rfl)

/-- Nonnegativity of `oneStepCost` under nonnegative zone costs, fuel levels, penalty, and
indicator. -/
theorem oneStepCost_nonneg {Z : Type*} [Fintype Z] {r Qnext : Z → ℝ} {cFail failInd : ℝ}
    (hr : ∀ z, 0 ≤ r z) (hQ : ∀ z, 0 ≤ Qnext z) (hc : 0 ≤ cFail) (hf : 0 ≤ failInd) :
    0 ≤ oneStepCost r Qnext cFail failInd := by
  rw [oneStepCost_def]
  exact add_nonneg (Finset.sum_nonneg fun z _ ↦ mul_nonneg (hr z) (hQ z)) (mul_nonneg hc hf)

/-- When the failure indicator vanishes, `oneStepCost` reduces to the weighted burning fuel sum.
-/
@[simp]
theorem oneStepCost_of_failInd_zero {Z : Type*} [Fintype Z] (r : Z → ℝ) (Qnext : Z → ℝ)
    (cFail : ℝ) : oneStepCost r Qnext cFail 0 = ∑ z, r z * Qnext z := by
  rw [oneStepCost_def, mul_zero, add_zero]

/-- Non-degenerate `2 × 2` grid environment witness inhabiting `ZoneParams`, `mkFuelSimplex`,
`EnvState`, `PostEnvState`, `EnvExogenous`, `BeliefState`, `DroneState`, and `HeliState`. -/
theorem gridZone_two_two_inhabited_witness :
    ∃ (zp : ZoneParams) (p : StdSimplex NNReal FuelCompartment)
      (sEnv : EnvState (GridZone 2 2)) (sPost : PostEnvState (GridZone 2 2))
      (wEnv : EnvExogenous (GridZone 2 2)) (sDrone : DroneState (GridZone 2 2))
      (sHeli : HeliState (GridZone 2 2)),
      zp.eta = 10 ∧
        (p.weights .burning : ℝ) + p.weights .healthy + p.weights .dead = 1 ∧
        sEnv.extSet = ∅ ∧ sPost.extSet = {⟨0, 0⟩} ∧
        wEnv.heliSet = {⟨0, 0⟩} ∧ IsOneHotDecision sDrone.pos ∧
        sHeli.belief = sDrone.belief := by
  let zp : ZoneParams := ⟨10, 1, 2, 0.1, 0.2, 1⟩
  let p := mkFuelSimplex (1 / 5) (3 / 5) (1 / 5) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)
  let b : BeliefState (GridZone 2 2) :=
    ⟨fun _ ↦ 0.5, fun _ ↦ 0.2, fun _ ↦ 0.6, fun _ ↦ 0.2⟩
  let sEnv : EnvState (GridZone 2 2) :=
    ⟨fun _ ↦ 2, fun _ ↦ 6, fun _ ↦ 2, oneHotDecision ⟨0, 0⟩, ∅⟩
  let sPost : PostEnvState (GridZone 2 2) :=
    ⟨fun _ ↦ 0, fun _ ↦ 6, fun _ ↦ 4, fun _ ↦ 0, {⟨0, 0⟩}⟩
  let wEnv : EnvExogenous (GridZone 2 2) :=
    ⟨spreadAdjMatrix {⟨0, 0⟩} (Matrix.of fun _ _ ↦ 30), {⟨0, 0⟩}⟩
  let sDrone : DroneState (GridZone 2 2) :=
    ⟨oneHotDecision ⟨0, 0⟩, 120, 5, 0, ∅, b⟩
  let sHeli : HeliState (GridZone 2 2) := ⟨b⟩
  exact ⟨zp, p, sEnv, sPost, wEnv, sDrone, sHeli, rfl, sum_fuelSimplex_weights p, rfl, rfl, rfl,
    isOneHotDecision_oneHotDecision (⟨0, 0⟩ : GridZone 2 2), rfl⟩

end UnifiedFrameworkStates

end Papers.arxiv_2301_07013

end
