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

public import Papers.arxiv_2301_07013.Environment
public import Papers.arxiv_2301_07013.IgnitionForecast
import Mathlib.Probability.Independence.Integration

/-!
# Wildfire Fuel Conservation, Observation Estimation, and Fuel Belief Updates

Formalization of zone-level fuel conservation, sensor intensity observations and minimum mean-square
burning-fuel estimation, observed and unobserved fuel-level belief updates, measure-theoretic
derivations of the start/burn event probabilities and multinomial-Bernoulli conditional
expectations, and the assembled belief-state update from Lawrence Thul and Warren B. Powell,
*An Information-Collecting Drone Management Problem for Wildfire Mitigation*
(`WF_Belief.tex`, `arXiv:2301.07013v1`).

## Main declarations

All declarations live in `namespace Papers.arxiv_2301_07013`.

- **Fuel conservation**: `IsFuelPartition`, `IsFuelPartition.sum_eq`, `isFuelPartition_postFuel`,
  `isFuelPartition_nextFuel`, `isFuelPartition_nextFuel_comp`, `ae_sum_fuelCount_eq_eta`.
- **Observed zone MMSE & fuel belief updates**: `obsMeasurementSet`, `intensityObservation`,
  `mmseBurningEstimate`, `mmseBurningEstimate_eq_of_zero_noise`, `integral_mmseBurningEstimate_eq`,
  `obsNextBeliefQ`, `obsNextBeliefH`, `obsNextBeliefD`, `obsNextBelief_sum_eq_one`,
  `obsNextBeliefQ_mem_Icc`, `obsNextBeliefH_mem_Icc`.
- **Unobserved zone prior/posterior ignition split**: `priorStartProb`, `priorBurnProb`,
  `measureReal_start_burn_eq`, `postBurnProb`, `postStartProb`, `postStartProb_add_postBurnProb`,
  `postBurnProb_mem_Icc`, `postStartProb_mem_Icc`, `eq_postBurnProb_postStartProb_of_bayesRatio`,
  `eq_postBurnProb_postStartProb_of_ratio_eq`.
- **Unobserved zone fuel belief updates & assembled update**: `unobsNextBeliefQ`,
  `unobsNextBeliefH`, `unobsNextBeliefHPaperLiteral`, `unobsNextBeliefD`,
  `unobsNextBelief_sum_eq`, `integral_nextFuelQ_div_eq_unobsNextBeliefQ`,
  `integral_nextFuelH_div_eq_unobsNextBeliefH`, `integral_nextFuelD_div_eq_unobsNextBeliefD`,
  `updateBeliefState`, `updateBeliefState_fuel_sum_eq_one`.
- **Witness & counterexample**: `fuelBelief_product_witness`,
  `unobsNextBelief_paperLiteral_counterexample`.

## Source correspondence

Formalizes `WF_Belief.tex` (`arXiv:2301.07013v1`):
-  (line 570): `IsFuelPartition`, `isFuelPartition_postFuel`,
  `isFuelPartition_nextFuel`.
-  and MMSE estimation (lines 686–691, 814, 1674–1684): `obsMeasurementSet`,
  `intensityObservation`, `mmseBurningEstimate`, `integral_mmseBurningEstimate_eq`.
- Observed-zone fuel updates (–, lines 829,
  834, 839): `obsNextBeliefQ`, `obsNextBeliefH`, `obsNextBeliefD`.
- Unobserved-zone start/burn split (lines 816–821, 1685–1732): `priorStartProb`,
  `priorBurnProb`, `measureReal_start_burn_eq`, `postBurnProb`, `postStartProb`,
  `eq_postBurnProb_postStartProb_of_bayesRatio`.
- Fuel update lemma (, –
  , lines 824–845 and Appendix A.3 lines 1734–1776): `unobsNextBeliefQ`,
  `unobsNextBeliefH`, `unobsNextBeliefD`, `integral_nextFuelQ_div_eq_unobsNextBeliefQ`,
  `integral_nextFuelH_div_eq_unobsNextBeliefH`, `integral_nextFuelD_div_eq_unobsNextBeliefD`,
  `updateBeliefState`.

## Formalization notes

In `WF_Belief.tex` (`arXiv:2301.07013v1`):
1. Line 833 and Appendix A.3 line 1766 omit the division by `\eta_z`
   on the last term of the unobserved healthy-fuel belief update, writing `- Q^{init}_z
   \bar{p}^{start}_{t+1,z}` instead of `- (Q^{init}_z / \eta_z) \bar{p}^{start}_{t+1,z}` (whereas
    on line 828 and line 1759 include `1 / \eta_z`). Formalized via
   `unobsNextBeliefH` (repaired), `unobsNextBeliefHPaperLiteral` (source literal), and
   `unobsNextBelief_paperLiteral_counterexample`.
2. Lines 819 and 1730 label the second equation `\bar{p}^{start}_{t+1,z}` instead of
   `\bar{p}^{burn}_{t+1,z}`, and lines 818–819, 821, 1729–1732 write `f_{t,t+1,z}` for
   `f^K_{t,t+1,z}` (defined in line 734).
3. Appendix A.3 lines 1746, 1757–1759, 1766, and 1770 write the prior `\bar{p}^{K,x}_{tz}` in
   place of the posterior `\bar{p}^{burn}_{t+1,z}` used in the main-text statement (lines 828,
   833, 838); line 1710 writes `\bar{p}^K_{t+1,z} - \bar{p}^K_{t+1,z}` for `f^K_{t,t+1,z} -
   f^K_{t,t+1,z}`; and line 1678 writes `Y_{t+1,z'} - \varepsilon_{t+1,z'}` where `\hat{y}_{t+1,z'}
   - \varepsilon_{t+1,z'}` is meant.
-/

@[expose] public section

open Convexity MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace Papers.arxiv_2301_07013

/-! ### 1. Fuel conservation predicate -/

section FuelPartition

/-- Fuel conservation property stating that healthy, burning, and dead fuel levels in every zone
sum to the zone capacity `η_z`. -/
def IsFuelPartition {Z : Type*} (zp : Z → ZoneParams) (H Q D : Z → ℝ) : Prop :=
  ∀ z, H z + Q z + D z = (zp z).eta

/-- Definitional unfolding of `IsFuelPartition`. -/
theorem isFuelPartition_def {Z : Type*} (zp : Z → ZoneParams) (H Q D : Z → ℝ) :
    IsFuelPartition zp H Q D ↔ ∀ z, H z + Q z + D z = (zp z).eta := Iff.rfl

/-- Extract the per-zone conservation identity from `IsFuelPartition`. -/
theorem IsFuelPartition.sum_eq {Z : Type*} {zp : Z → ZoneParams} {H Q D : Z → ℝ}
    (h : IsFuelPartition zp H Q D) (z : Z) : H z + Q z + D z = (zp z).eta := h z

/-- Fuel conservation is preserved across the post-decision transition `(H^x, Q^x, D^x)`. -/
theorem isFuelPartition_postFuel {Z : Type*} {zp : Z → ZoneParams} {H Q D : Z → ℝ}
    (h : IsFuelPartition zp H Q D) (Kx : Z → ℝ) :
    IsFuelPartition zp (fun z ↦ postFuelH (H z)) (fun z ↦ postFuelQ (Q z) (Kx z))
      (fun z ↦ postFuelD (D z) (Q z) (Kx z)) := by
  rw [isFuelPartition_def]; intro z; linarith [postFuel_sum_eq (Q z) (H z) (D z) (Kx z), h.sum_eq z]

/-- Fuel conservation is preserved across the intrazone transition `(H_{t+1}, Q_{t+1}, D_{t+1})`
from any post-decision partition `(Hx, Qx, Dx)`. -/
theorem isFuelPartition_nextFuel {Z : Type*} {zp : Z → ZoneParams} {Hx Qx Dx : Z → ℝ}
    (h : IsFuelPartition zp Hx Qx Dx) (ξ lam qInit Kx Knext : Z → ℝ) :
    IsFuelPartition zp
      (fun z ↦ nextFuelH (lam z) (qInit z) (Qx z) (Hx z) (Kx z) (Knext z))
      (fun z ↦ nextFuelQ (ξ z) (lam z) (qInit z) (Qx z) (Hx z) (Kx z) (Knext z))
      (fun z ↦ nextFuelD (ξ z) (Dx z) (Qx z)) := by
  rw [isFuelPartition_def]; intro z
  linarith [nextFuel_sum_eq (ξ z) (lam z) (qInit z) (Qx z) (Hx z) (Dx z) (Kx z) (Knext z),
    h.sum_eq z]

/-- Two-stage fuel conservation composing post-decision and intrazone fuel transitions. -/
theorem isFuelPartition_nextFuel_comp {Z : Type*} {zp : Z → ZoneParams} {H Q D : Z → ℝ}
    (h : IsFuelPartition zp H Q D) (ξ lam qInit Kx Knext : Z → ℝ) :
    IsFuelPartition zp
      (fun z ↦ nextFuelH (lam z) (qInit z) (postFuelQ (Q z) (Kx z)) (postFuelH (H z))
        (Kx z) (Knext z))
      (fun z ↦ nextFuelQ (ξ z) (lam z) (qInit z) (postFuelQ (Q z) (Kx z)) (postFuelH (H z))
        (Kx z) (Knext z))
      (fun z ↦ nextFuelD (ξ z) (postFuelD (D z) (Q z) (Kx z)) (postFuelQ (Q z) (Kx z))) := by
  rw [isFuelPartition_def]; intro z
  linarith [nextFuel_comp_sum_eq (ξ z) (lam z) (qInit z) (Q z) (H z) (D z) (Kx z) (Knext z),
    h.sum_eq z]

/-- A random fuel count vector distributed according to `fuelMultinomialMeasure η p` almost surely
satisfies the zone fuel conservation identity. -/
theorem ae_sum_fuelCount_eq_eta {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {η : ℕ} {p : StdSimplex NNReal FuelCompartment}
    {fuelCount : Ω → FuelCompartment → ℕ} (hLaw : HasLaw fuelCount (fuelMultinomialMeasure η p) P) :
    ∀ᵐ ω ∂P,
      (fuelCount ω .healthy : ℝ) + (fuelCount ω .burning : ℝ) + (fuelCount ω .dead : ℝ) = η := by
  have hlaw_ae : ∀ᵐ ω ∂P, fuelCount ω .burning + fuelCount ω .healthy + fuelCount ω .dead = η :=
    (hLaw.ae_iff Measurable.of_discrete).mpr (ae_sum_eq_fuelMultinomialMeasure η p)
  filter_upwards [hlaw_ae] with ω hω
  have hcast :
      ((fuelCount ω .burning + fuelCount ω .healthy + fuelCount ω .dead : ℕ) : ℝ) = (η : ℝ) := by
    exact_mod_cast hω
  push_cast at hcast; linarith

end FuelPartition

/-! ### 2. Observed zone MMSE and fuel belief updates -/

section ObservedUpdates

/-- Set of intensity measurements `{ yHat z' | z' ∈ obsSet }` collected from observed zones. -/
def obsMeasurementSet {Z : Type*} (obsSet : Finset Z) (yHat : Z → ℝ) : Set ℝ :=
  yHat '' (obsSet : Set Z)

/-- Definitional unfolding of `obsMeasurementSet`. -/
theorem obsMeasurementSet_def {Z : Type*} (obsSet : Finset Z) (yHat : Z → ℝ) :
    obsMeasurementSet obsSet yHat = yHat '' (obsSet : Set Z) := rfl

/-- Membership characterization for `obsMeasurementSet`. -/
@[simp, grind =]
theorem mem_obsMeasurementSet {Z : Type*} (obsSet : Finset Z) (yHat : Z → ℝ) (y : ℝ) :
    y ∈ obsMeasurementSet obsSet yHat ↔ ∃ z ∈ obsSet, yHat z = y := by
  rw [obsMeasurementSet_def]; rfl

/-- Noisy fire-intensity observation `c * Q + eps` with proportionality constant `c` and sensor
noise `eps`. -/
def intensityObservation (c Q eps : ℝ) : ℝ := c * Q + eps

/-- Definitional unfolding of `intensityObservation`. -/
theorem intensityObservation_def (c Q eps : ℝ) : intensityObservation c Q eps = c * Q + eps := rfl

/-- Zero-noise intensity observation equals `c * Q`. -/
@[simp, grind =]
theorem intensityObservation_zero_noise (c Q : ℝ) : intensityObservation c Q 0 = c * Q := by
  rw [intensityObservation_def, add_zero]

/-- An intensity observation equals `fireIntensity c Q + eps`. -/
theorem intensityObservation_eq_fireIntensity_add (c Q eps : ℝ) :
    intensityObservation c Q eps = fireIntensity c Q + eps := by
  rw [intensityObservation_def, fireIntensity_def]

/-- Minimum mean-square burning-fuel estimate `yHat / c` from an intensity observation `yHat` and
proportionality constant `c`. -/
noncomputable def mmseBurningEstimate (yHat c : ℝ) : ℝ := yHat / c

/-- Definitional unfolding of `mmseBurningEstimate`. -/
theorem mmseBurningEstimate_def (yHat c : ℝ) : mmseBurningEstimate yHat c = yHat / c := rfl

/-- A zero intensity reading gives burning-fuel estimate `0`. -/
@[simp, grind =]
theorem mmseBurningEstimate_zero (c : ℝ) : mmseBurningEstimate 0 c = 0 := by
  rw [mmseBurningEstimate_def, zero_div]

/-- Under zero sensor noise and nonzero `c`, `mmseBurningEstimate` recovers `Q` exactly. -/
theorem mmseBurningEstimate_eq_of_zero_noise {c : ℝ} (hc : c ≠ 0) (Q : ℝ) :
    mmseBurningEstimate (intensityObservation c Q 0) c = Q := by
  rw [intensityObservation_zero_noise, mmseBurningEstimate_def, mul_div_cancel_left₀ Q hc]

/-- Under nonzero `c` and zero-mean integrable sensor noise `eps`, the expected MMSE burning-fuel
estimate equals the expected burning fuel `E[Q]`. -/
theorem integral_mmseBurningEstimate_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Q eps : Ω → ℝ} {c : ℝ} (hc : c ≠ 0) (hQ : Integrable Q P) (heps : Integrable eps P)
    (hmean : ∫ ω, eps ω ∂P = 0) :
    ∫ ω, mmseBurningEstimate (intensityObservation c (Q ω) (eps ω)) c ∂P = ∫ ω, Q ω ∂P := by
  have hfun : (fun ω ↦ mmseBurningEstimate (intensityObservation c (Q ω) (eps ω)) c) =
      fun ω ↦ Q ω + eps ω / c := by
    ext ω; rw [mmseBurningEstimate_def, intensityObservation_def]; field_simp
  rw [hfun, integral_add hQ (heps.div_const c), integral_div, hmean, zero_div, add_zero]

/-- Updated burning-fuel fraction `qHat / η` for an observed zone with capacity `η`. -/
noncomputable def obsNextBeliefQ (η : ℕ) (qHat : ℝ) : ℝ := qHat / η

/-- Definitional unfolding of `obsNextBeliefQ`. -/
theorem obsNextBeliefQ_def (η : ℕ) (qHat : ℝ) : obsNextBeliefQ η qHat = qHat / η := rfl

/-- Zero burning-fuel estimate yields `obsNextBeliefQ = 0`. -/
@[simp, grind =]
theorem obsNextBeliefQ_zero (η : ℕ) : obsNextBeliefQ η 0 = 0 := by rw [obsNextBeliefQ_def, zero_div]

/-- When capacity `η = 0`, `obsNextBeliefQ` evaluates to `0` by division convention. -/
@[simp, grind =]
theorem obsNextBeliefQ_eta_zero (qHat : ℝ) : obsNextBeliefQ 0 qHat = 0 := by
  rw [obsNextBeliefQ_def, Nat.cast_zero, div_zero]

/-- Full burning-fuel estimate `qHat = η` with `η ≠ 0` yields `obsNextBeliefQ = 1`. -/
theorem obsNextBeliefQ_self {η : ℕ} (hη : η ≠ 0) : obsNextBeliefQ η η = 1 := by
  rw [obsNextBeliefQ_def, div_self (Nat.cast_ne_zero.mpr hη)]

/-- Updated healthy-fuel fraction `(η - qHat) / η` for an observed zone (assuming all remaining
fuel is susceptible). -/
noncomputable def obsNextBeliefH (η : ℕ) (qHat : ℝ) : ℝ := (η - qHat) / η

/-- Definitional unfolding of `obsNextBeliefH`. -/
theorem obsNextBeliefH_def (η : ℕ) (qHat : ℝ) : obsNextBeliefH η qHat = (η - qHat) / η := rfl

/-- Zero burning-fuel estimate with `η ≠ 0` yields `obsNextBeliefH = 1`. -/
theorem obsNextBeliefH_zero {η : ℕ} (hη : η ≠ 0) : obsNextBeliefH η 0 = 1 := by
  rw [obsNextBeliefH_def, sub_zero, div_self (Nat.cast_ne_zero.mpr hη)]

/-- When capacity `η = 0`, `obsNextBeliefH` evaluates to `0` by division convention. -/
@[simp, grind =]
theorem obsNextBeliefH_eta_zero (qHat : ℝ) : obsNextBeliefH 0 qHat = 0 := by
  rw [obsNextBeliefH_def, Nat.cast_zero, div_zero]

/-- Full burning-fuel estimate `qHat = η` yields `obsNextBeliefH = 0`. -/
@[simp, grind =]
theorem obsNextBeliefH_self (η : ℕ) : obsNextBeliefH η η = 0 := by
  rw [obsNextBeliefH_def, sub_self, zero_div]

/-- Updated dead-fuel fraction `0` for an observed zone. -/
def obsNextBeliefD : ℝ := 0

/-- Definitional unfolding of `obsNextBeliefD`. -/
theorem obsNextBeliefD_def : obsNextBeliefD = 0 := rfl

/-- Observed-zone dead-fuel belief equals `0`. -/
@[simp, grind =]
theorem obsNextBeliefD_eq_zero : obsNextBeliefD = 0 := rfl

/-- For `η ≠ 0`, the observed-zone fuel belief fractions sum to `1`. -/
theorem obsNextBelief_sum_eq_one {η : ℕ} (hη : η ≠ 0) (qHat : ℝ) :
    obsNextBeliefQ η qHat + obsNextBeliefH η qHat + obsNextBeliefD = 1 := by
  rw [obsNextBeliefQ_def, obsNextBeliefH_def, obsNextBeliefD_def]
  have hη' : (η : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hη
  field_simp; ring

/-- When `0 < η` and `0 ≤ qHat ≤ η`, `obsNextBeliefQ η qHat` lies in `[0, 1]`. -/
theorem obsNextBeliefQ_mem_Icc {η : ℕ} (hη : 0 < η) {qHat : ℝ} (hq0 : 0 ≤ qHat) (hqη : qHat ≤ η) :
    obsNextBeliefQ η qHat ∈ Set.Icc 0 1 := by
  rw [obsNextBeliefQ_def]
  have hη0 : (0 : ℝ) < η := Nat.cast_pos.mpr hη
  exact ⟨div_nonneg hq0 hη0.le, div_le_one_of_le₀ hqη hη0.le⟩

/-- When `0 < η` and `0 ≤ qHat ≤ η`, `obsNextBeliefH η qHat` lies in `[0, 1]`. -/
theorem obsNextBeliefH_mem_Icc {η : ℕ} (hη : 0 < η) {qHat : ℝ} (hq0 : 0 ≤ qHat) (hqη : qHat ≤ η) :
    obsNextBeliefH η qHat ∈ Set.Icc 0 1 := by
  rw [obsNextBeliefH_def]
  have hη0 : (0 : ℝ) < η := Nat.cast_pos.mpr hη
  exact ⟨div_nonneg (sub_nonneg.mpr hqη) hη0.le, (div_le_one hη0).mpr (by linarith)⟩

/-- Observed dead-fuel fraction `obsNextBeliefD` lies in `[0, 1]`. -/
theorem obsNextBeliefD_mem_Icc : obsNextBeliefD ∈ Set.Icc 0 1 := by
  rw [obsNextBeliefD_def]; exact ⟨le_rfl, zero_le_one⟩

end ObservedUpdates

/-! ### 3. Unobserved zone prior and posterior ignition split -/

section IgnitionSplit

/-- Prior forecast probability `f^K - p^{K,x}` that a zone ignites for the first time at the
next step. -/
def priorStartProb (fK pKx : ℝ) : ℝ := fK - pKx

/-- Definitional unfolding of `priorStartProb`. -/
theorem priorStartProb_def (fK pKx : ℝ) : priorStartProb fK pKx = fK - pKx := rfl

/-- When `fK = pKx`, `priorStartProb` vanishes. -/
@[simp, grind =]
theorem priorStartProb_self (fK : ℝ) : priorStartProb fK fK = 0 := by
  rw [priorStartProb_def, sub_self]

/-- When `pKx = 0`, `priorStartProb fK 0` equals `fK`. -/
@[simp, grind =]
theorem priorStartProb_zero_right (fK : ℝ) : priorStartProb fK 0 = fK := by
  rw [priorStartProb_def, sub_zero]

/-- Prior forecast probability `p^{K,x}` that a zone continues burning from the post-decision
state. -/
def priorBurnProb (pKx : ℝ) : ℝ := pKx

/-- Definitional unfolding of `priorBurnProb`. -/
theorem priorBurnProb_def (pKx : ℝ) : priorBurnProb pKx = pKx := rfl

/-- When `pKx = 0`, `priorBurnProb` equals `0`. -/
@[simp, grind =]
theorem priorBurnProb_zero : priorBurnProb 0 = 0 := rfl

/-- Prior start and burn probabilities partition the forecasted ignition probability `fK`. -/
@[simp, grind =]
theorem priorStartProb_add_priorBurnProb (fK pKx : ℝ) :
    priorStartProb fK pKx + priorBurnProb pKx = fK := by
  rw [priorStartProb_def, priorBurnProb_def]; ring

/-- Measure-theoretic derivation of the prior first-ignition and continue-burning event
probabilities on a probability space `(Ω, P)` under non-extinction persistence
`P (EKnextᶜ ∩ EKgx) = 0`. -/
theorem measureReal_start_burn_eq {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {EKnext EKgx : Set Ω} (hEKnext : MeasurableSet EKnext)
    (hEKgx : MeasurableSet EKgx) (hPers : P (EKnextᶜ ∩ EKgx) = 0) {fK pKx : ℝ}
    (hfK : P.real EKnext = fK) (hpKx : P.real EKgx = pKx) :
    P.real (EKnext ∩ EKgxᶜ) = priorStartProb fK pKx ∧
      P.real (EKnext ∩ EKgx) = priorBurnProb pKx ∧
      Disjoint (EKnext ∩ EKgxᶜ) (EKnext ∩ EKgx) := by
  have hdisj : Disjoint (EKnext ∩ EKgxᶜ) (EKnext ∩ EKgx) :=
    Set.disjoint_left.mpr fun _ ⟨_, hnot⟩ ⟨_, hmem⟩ ↦ hnot hmem
  have hsplit_gx : P.real (EKgx ∩ EKnext) + P.real (EKgx \ EKnext) = P.real EKgx :=
    measureReal_inter_add_sdiff₀ hEKnext.nullMeasurableSet
  have hnull : P.real (EKgx \ EKnext) = 0 := by
    have hdiff : EKgx \ EKnext = EKnextᶜ ∩ EKgx := by ext ω; simp [Set.sdiff_eq, and_comm]
    simp [Measure.real, hdiff, hPers]
  have hburn : P.real (EKnext ∩ EKgx) = priorBurnProb pKx := by
    rw [Set.inter_comm]; rw [hnull, add_zero, hpKx] at hsplit_gx; rw [hsplit_gx, priorBurnProb_def]
  have hsplit_next : P.real (EKnext ∩ EKgx) + P.real (EKnext \ EKgx) = P.real EKnext :=
    measureReal_inter_add_sdiff₀ hEKgx.nullMeasurableSet
  have hstart : P.real (EKnext ∩ EKgxᶜ) = priorStartProb fK pKx := by
    rw [Set.sdiff_eq, hburn, hfK, priorBurnProb_def] at hsplit_next
    rw [priorStartProb_def]; linarith
  exact ⟨hstart, hburn, hdisj⟩

/-- Bayesian posterior probability that fire continues burning in an unobserved zone, with
fallback `0` when the forecast denominator `fK` vanishes. -/
noncomputable def postBurnProb (pKNext pKx fK : ℝ) : ℝ :=
  if fK = 0 then 0 else pKNext * pKx / fK

/-- Definitional unfolding of `postBurnProb`. -/
theorem postBurnProb_def (pKNext pKx fK : ℝ) :
    postBurnProb pKNext pKx fK = if fK = 0 then 0 else pKNext * pKx / fK := rfl

/-- When the forecast `fK = 0`, `postBurnProb` equals `0`. -/
@[simp, grind =]
theorem postBurnProb_of_fK_eq_zero (pKNext pKx : ℝ) : postBurnProb pKNext pKx 0 = 0 := by
  rw [postBurnProb_def, ite_eq_left rfl]

/-- When `pKNext = 0`, `postBurnProb` equals `0`. -/
@[simp, grind =]
theorem postBurnProb_zero_left (pKx fK : ℝ) : postBurnProb 0 pKx fK = 0 := by
  rw [postBurnProb_def]; split_ifs <;> simp

/-- When `pKx = 0`, `postBurnProb` equals `0`. -/
@[simp, grind =]
theorem postBurnProb_zero_middle (pKNext fK : ℝ) : postBurnProb pKNext 0 fK = 0 := by
  rw [postBurnProb_def]; split_ifs <;> simp

/-- For nonzero forecast `fK ≠ 0`, `postBurnProb` equals `pKNext * pKx / fK`. -/
theorem postBurnProb_of_fK_ne_zero {fK : ℝ} (hfK : fK ≠ 0) (pKNext pKx : ℝ) :
    postBurnProb pKNext pKx fK = pKNext * pKx / fK := by rw [postBurnProb_def, ite_eq_right hfK]

/-- Bayesian posterior probability that fire starts for the first time in an unobserved zone,
defined as `pKNext - postBurnProb pKNext pKx fK`. -/
noncomputable def postStartProb (pKNext pKx fK : ℝ) : ℝ := pKNext - postBurnProb pKNext pKx fK

/-- Definitional unfolding of `postStartProb`. -/
theorem postStartProb_def (pKNext pKx fK : ℝ) :
    postStartProb pKNext pKx fK = pKNext - postBurnProb pKNext pKx fK := rfl

/-- When the forecast `fK = 0`, `postStartProb` equals `pKNext`. -/
@[simp, grind =]
theorem postStartProb_of_fK_eq_zero (pKNext pKx : ℝ) : postStartProb pKNext pKx 0 = pKNext := by
  rw [postStartProb_def, postBurnProb_of_fK_eq_zero, sub_zero]

/-- When `pKNext = 0`, `postStartProb` equals `0`. -/
@[simp, grind =]
theorem postStartProb_zero_left (pKx fK : ℝ) : postStartProb 0 pKx fK = 0 := by
  rw [postStartProb_def, postBurnProb_zero_left, sub_zero]

/-- For nonzero forecast `fK ≠ 0`, `postStartProb` equals `pKNext - pKNext * pKx / fK`. -/
theorem postStartProb_of_fK_ne_zero {fK : ℝ} (hfK : fK ≠ 0) (pKNext pKx : ℝ) :
    postStartProb pKNext pKx fK = pKNext - pKNext * pKx / fK := by
  rw [postStartProb_def, postBurnProb_of_fK_ne_zero hfK]

/-- Posterior start and burn probabilities sum to `pKNext`. -/
@[simp, grind =]
theorem postStartProb_add_postBurnProb (pKNext pKx fK : ℝ) :
    postStartProb pKNext pKx fK + postBurnProb pKNext pKx fK = pKNext := by
  rw [postStartProb_def]; ring

/-- Under `0 ≤ pKx ≤ fK` and `pKNext ∈ [0, 1]`, `postBurnProb` lies in `[0, 1]`. -/
theorem postBurnProb_mem_Icc {pKNext pKx fK : ℝ} (hpKx0 : 0 ≤ pKx) (hpKxf : pKx ≤ fK)
    (hpKNext : pKNext ∈ Set.Icc 0 1) :
    postBurnProb pKNext pKx fK ∈ Set.Icc 0 1 := by
  by_cases hfK : fK = 0
  · subst hfK; simp
  · have hfKpos : 0 < fK := lt_of_le_of_ne (hpKx0.trans hpKxf) (Ne.symm hfK)
    rw [postBurnProb_of_fK_ne_zero hfK]
    exact ⟨div_nonneg (mul_nonneg hpKNext.1 hpKx0) hfKpos.le,
      (div_le_one hfKpos).mpr ((mul_le_of_le_one_left hpKx0 hpKNext.2).trans hpKxf)⟩

/-- Under `0 ≤ pKx ≤ fK` and `pKNext ∈ [0, 1]`, `postStartProb` lies in `[0, 1]`. -/
theorem postStartProb_mem_Icc {pKNext pKx fK : ℝ} (hpKx0 : 0 ≤ pKx) (hpKxf : pKx ≤ fK)
    (hpKNext : pKNext ∈ Set.Icc 0 1) :
    postStartProb pKNext pKx fK ∈ Set.Icc 0 1 := by
  by_cases hfK : fK = 0
  · subst hfK; simpa using hpKNext
  · have hfKpos : 0 < fK := lt_of_le_of_ne (hpKx0.trans hpKxf) (Ne.symm hfK)
    have hburn_le : postBurnProb pKNext pKx fK ≤ pKNext := by
      rw [postBurnProb_of_fK_ne_zero hfK, mul_div_assoc]
      exact mul_le_of_le_one_right hpKNext.1 ((div_le_one hfKpos).mpr hpKxf)
    rw [postStartProb_def]
    exact ⟨sub_nonneg.mpr hburn_le, by linarith [hpKNext.2,
      (postBurnProb_mem_Icc hpKx0 hpKxf hpKNext).1]⟩

/-- When posterior start and burn probabilities share a common Bayes likelihood factor `r`
relative to `priorStartProb` and `priorBurnProb` and sum to `pKNext` (with `fK ≠ 0`), they agree
with `postBurnProb` and `postStartProb`. -/
theorem eq_postBurnProb_postStartProb_of_bayesRatio {pKNext pKx fK pBurn pStart r : ℝ}
    (hfK : fK ≠ 0) (hsum : pStart + pBurn = pKNext)
    (hStart : pStart = r * priorStartProb fK pKx) (hBurn : pBurn = r * priorBurnProb pKx) :
    pBurn = postBurnProb pKNext pKx fK ∧ pStart = postStartProb pKNext pKx fK := by
  have hr_eq : r * fK = pKNext := by
    calc
      r * fK = r * priorStartProb fK pKx + r * priorBurnProb pKx := by
        rw [priorStartProb_def, priorBurnProb_def]; ring
      _ = pStart + pBurn := by rw [← hStart, ← hBurn]
      _ = pKNext := hsum
  have hr : r = pKNext / fK := eq_div_of_mul_eq hfK hr_eq
  have hpBurn : pBurn = postBurnProb pKNext pKx fK := by
    rw [hBurn, hr, priorBurnProb_def, postBurnProb_of_fK_ne_zero hfK]; ring
  have hpStart : pStart = postStartProb pKNext pKx fK := by
    rw [postStartProb_def, ← hpBurn]; linarith
  exact ⟨hpBurn, hpStart⟩

/-- Ratio form of the Bayesian split: when `pStart / priorStartProb = pBurn / priorBurnProb`
and `pStart + pBurn = pKNext` with nonzero denominators, `pBurn` and `pStart` equal
`postBurnProb` and `postStartProb`. -/
theorem eq_postBurnProb_postStartProb_of_ratio_eq {pKNext pKx fK pBurn pStart : ℝ}
    (hfK : fK ≠ 0) (hpKx : pKx ≠ 0) (hPriorStart : priorStartProb fK pKx ≠ 0)
    (hsum : pStart + pBurn = pKNext)
    (hratio : pStart / priorStartProb fK pKx = pBurn / priorBurnProb pKx) :
    pBurn = postBurnProb pKNext pKx fK ∧ pStart = postStartProb pKNext pKx fK := by
  let r := pBurn / priorBurnProb pKx
  have hpKx' : priorBurnProb pKx ≠ 0 := by simpa [priorBurnProb_def] using hpKx
  have hBurn : pBurn = r * priorBurnProb pKx := by
    dsimp only [r]; rw [div_mul_cancel₀ _ hpKx']
  have hStart : pStart = r * priorStartProb fK pKx := by
    dsimp only [r]; rw [← hratio, div_mul_cancel₀ _ hPriorStart]
  exact eq_postBurnProb_postStartProb_of_bayesRatio hfK hsum hStart hBurn

end IgnitionSplit

/-! ### 4. Unobserved zone fuel belief updates and multinomial-Bernoulli derivation -/

section UnobservedUpdates

/-- Updated burning-fuel fraction `\bar{p}_{t+1,z}^Q` for an unobserved zone. -/
noncomputable def unobsNextBeliefQ (η : ℕ) (ξ lam qInit pQ pH pBurn pStart : ℝ) : ℝ :=
  (1 - ξ + lam * ((η : ℝ) - 1) * pH) * pQ * pBurn + (qInit / η) * pStart

/-- Definitional unfolding of `unobsNextBeliefQ`. -/
theorem unobsNextBeliefQ_def (η : ℕ) (ξ lam qInit pQ pH pBurn pStart : ℝ) :
    unobsNextBeliefQ η ξ lam qInit pQ pH pBurn pStart =
      (1 - ξ + lam * ((η : ℝ) - 1) * pH) * pQ * pBurn + (qInit / η) * pStart := rfl

/-- Repaired updated healthy-fuel fraction `\bar{p}_{t+1,z}^H` for an unobserved zone, with the
missing `1 / η` normalization restored on `qInit * pStart`. -/
noncomputable def unobsNextBeliefH (η : ℕ) (lam qInit pQ pH pBurn pStart : ℝ) : ℝ :=
  pH - lam * ((η : ℝ) - 1) * pQ * pH * pBurn - (qInit / η) * pStart

/-- Definitional unfolding of `unobsNextBeliefH`. -/
theorem unobsNextBeliefH_def (η : ℕ) (lam qInit pQ pH pBurn pStart : ℝ) :
    unobsNextBeliefH η lam qInit pQ pH pBurn pStart =
      pH - lam * ((η : ℝ) - 1) * pQ * pH * pBurn - (qInit / η) * pStart := rfl

/-- Literal source formula for `\bar{p}_{t+1,z}^H` in an unobserved zone, omitting division by
`η` on `qInit * pStart`. -/
def unobsNextBeliefHPaperLiteral (η : ℕ) (lam qInit pQ pH pBurn pStart : ℝ) : ℝ :=
  pH - lam * ((η : ℝ) - 1) * pQ * pH * pBurn - qInit * pStart

/-- Definitional unfolding of `unobsNextBeliefHPaperLiteral`. -/
theorem unobsNextBeliefHPaperLiteral_def (η : ℕ) (lam qInit pQ pH pBurn pStart : ℝ) :
    unobsNextBeliefHPaperLiteral η lam qInit pQ pH pBurn pStart =
      pH - lam * ((η : ℝ) - 1) * pQ * pH * pBurn - qInit * pStart := rfl

/-- Updated dead-fuel fraction `\bar{p}_{t+1,z}^D` for an unobserved zone. -/
def unobsNextBeliefD (pD pQ ξ pBurn : ℝ) : ℝ :=
  pD + pQ * (1 - pBurn) + ξ * pQ * pBurn

/-- Definitional unfolding of `unobsNextBeliefD`. -/
theorem unobsNextBeliefD_def (pD pQ ξ pBurn : ℝ) :
    unobsNextBeliefD pD pQ ξ pBurn = pD + pQ * (1 - pBurn) + ξ * pQ * pBurn := rfl

/-- Exact discrepancy between the literal source healthy-fuel belief formula and the repaired
formula. -/
theorem unobsNextBeliefHPaperLiteral_sub_eq (η : ℕ) (lam qInit pQ pH pBurn pStart : ℝ) :
    unobsNextBeliefHPaperLiteral η lam qInit pQ pH pBurn pStart -
        unobsNextBeliefH η lam qInit pQ pH pBurn pStart =
      qInit * pStart * ((η : ℝ)⁻¹ - 1) := by
  rw [unobsNextBeliefHPaperLiteral_def, unobsNextBeliefH_def, div_eq_mul_inv]; ring

/-- Conservation of the prior fuel belief sum under the repaired unobserved-zone update. -/
theorem unobsNextBelief_sum_eq (η : ℕ) (ξ lam qInit pQ pH pD pBurn pStart : ℝ) :
    unobsNextBeliefQ η ξ lam qInit pQ pH pBurn pStart +
        unobsNextBeliefH η lam qInit pQ pH pBurn pStart +
        unobsNextBeliefD pD pQ ξ pBurn =
      pQ + pH + pD := by
  rw [unobsNextBeliefQ_def, unobsNextBeliefH_def, unobsNextBeliefD_def]; ring

/-- When the prior fuel belief fractions are nonnegative and sum to `1`, and the repaired
healthy-fuel belief stays nonnegative under physical parameter bounds, all three unobserved-zone
updated fuel belief fractions lie in `[0, 1]`. -/
theorem unobsNextBelief_mem_Icc {η : ℕ} (hη : 0 < η) {ξ lam qInit pQ pH pD pBurn pStart : ℝ}
    (hξ : ξ ∈ Set.Icc 0 1) (hlam : 0 ≤ lam) (hqInit : 0 ≤ qInit)
    (hpQ : 0 ≤ pQ) (hpH : 0 ≤ pH) (hpD : 0 ≤ pD) (hsum : pQ + pH + pD = 1)
    (hpBurn : pBurn ∈ Set.Icc 0 1) (hpStart : 0 ≤ pStart)
    (hHnonneg : 0 ≤ unobsNextBeliefH η lam qInit pQ pH pBurn pStart) :
    unobsNextBeliefQ η ξ lam qInit pQ pH pBurn pStart ∈ Set.Icc 0 1 ∧
      unobsNextBeliefH η lam qInit pQ pH pBurn pStart ∈ Set.Icc 0 1 ∧
      unobsNextBeliefD pD pQ ξ pBurn ∈ Set.Icc 0 1 := by
  have hη1 : (0 : ℝ) ≤ (η : ℝ) - 1 := by
    have : (1 : ℝ) ≤ η := by exact_mod_cast hη
    linarith
  have hQ0 : 0 ≤ unobsNextBeliefQ η ξ lam qInit pQ pH pBurn pStart := by
    rw [unobsNextBeliefQ_def]
    have hfac : 0 ≤ 1 - ξ + lam * ((η : ℝ) - 1) * pH :=
      add_nonneg (sub_nonneg.mpr hξ.2) (by positivity)
    exact add_nonneg (mul_nonneg (mul_nonneg hfac hpQ) hpBurn.1)
      (mul_nonneg (div_nonneg hqInit (Nat.cast_nonneg η)) hpStart)
  have hD0 : 0 ≤ unobsNextBeliefD pD pQ ξ pBurn := by
    rw [unobsNextBeliefD_def]
    exact add_nonneg (add_nonneg hpD (mul_nonneg hpQ (sub_nonneg.mpr hpBurn.2)))
      (mul_nonneg (mul_nonneg hξ.1 hpQ) hpBurn.1)
  have htot := (unobsNextBelief_sum_eq η ξ lam qInit pQ pH pD pBurn pStart).trans hsum
  exact ⟨⟨hQ0, by linarith⟩, ⟨hHnonneg, by linarith⟩, ⟨hD0, by linarith⟩⟩

private lemma integrable_fuelCount_comp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {η : ℕ} {p : StdSimplex NNReal FuelCompartment} {fuelCount : Ω → FuelCompartment → ℕ}
    (hLaw : HasLaw fuelCount (fuelMultinomialMeasure η p) P) (f : (FuelCompartment → ℕ) → ℝ) :
    Integrable (fun ω ↦ f (fuelCount ω)) P := by
  have hf : Integrable f (fuelMultinomialMeasure η p) := by
    rw [fuelMultinomialMeasure_def]
    exact TauCeti.Probability.integrable_multinomialMeasure f η p
  exact hLaw.integrable_comp hf

private lemma integrable_kx_and_integral {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Kx : Ω → ℝ} (hKxMeas : Measurable Kx)
    (hKxBin : ∀ ω, Kx ω = 0 ∨ Kx ω = 1) {pBurn : ℝ} (hpBurn : P.real {ω | Kx ω = 1} = pBurn) :
    Integrable Kx P ∧ ∫ ω, Kx ω ∂P = pBurn := by
  have hint : Integrable Kx P := by
    refine Integrable.of_bound hKxMeas.aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun ω ↦ ?_)
    rcases hKxBin ω with h | h <;> simp [h]
  have hset : MeasurableSet {ω | Kx ω = 1} := hKxMeas (measurableSet_singleton 1)
  have heq : Kx = {ω | Kx ω = 1}.indicator 1 := by
    ext ω
    by_cases hω : Kx ω = 1
    · simp [hω]
    · simp [(hKxBin ω).resolve_right hω]
  exact ⟨hint, by rw [heq, integral_indicator_one hset, hpBurn]⟩

private lemma integrable_knext_sub_kx_and_integral {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Kx KNext : Ω → ℝ} (hKxMeas : Measurable Kx)
    (hKNextMeas : Measurable KNext) (hKxBin : ∀ ω, Kx ω = 0 ∨ Kx ω = 1)
    (hKNextBin : ∀ ω, KNext ω = 0 ∨ KNext ω = 1) (hPers : ∀ᵐ ω ∂P, KNext ω = 0 → Kx ω = 0)
    {pStart : ℝ} (hpStart : P.real {ω | KNext ω = 1 ∧ Kx ω = 0} = pStart) :
    Integrable (fun ω ↦ KNext ω - Kx ω) P ∧ ∫ ω, (KNext ω - Kx ω) ∂P = pStart := by
  have hint : Integrable (fun ω ↦ KNext ω - Kx ω) P := by
    refine Integrable.of_bound (hKNextMeas.sub hKxMeas).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun ω ↦ ?_)
    rcases hKxBin ω with h | h <;> rcases hKNextBin ω with k | k <;> simp [h, k]
  have hset : MeasurableSet {ω | KNext ω = 1 ∧ Kx ω = 0} :=
    (hKNextMeas (measurableSet_singleton 1)).inter (hKxMeas (measurableSet_singleton 0))
  have hae : (fun ω ↦ KNext ω - Kx ω) =ᵐ[P] {ω | KNext ω = 1 ∧ Kx ω = 0}.indicator 1 := by
    filter_upwards [hPers] with ω hω
    rcases hKxBin ω with h0 | h1 <;> rcases hKNextBin ω with k0 | k1
    · simp [h0, k0]
    · simp [h0, k1]
    · exact ((by norm_num : (1 : ℝ) ≠ 0) (h1 ▸ hω k0)).elim
    · simp [h1, k1]
  exact ⟨hint, by rw [integral_congr_ae hae, integral_indicator_one hset, hpStart]⟩

private lemma integrable_and_integral_fuel_mul_kx {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {η : ℕ} {p : StdSimplex NNReal FuelCompartment}
    {fuelCount : Ω → FuelCompartment → ℕ} (hLaw : HasLaw fuelCount (fuelMultinomialMeasure η p) P)
    {Kx : Ω → ℝ} (hKxMeas : Measurable Kx) (hKxBin : ∀ ω, Kx ω = 0 ∨ Kx ω = 1)
    (hIndep : fuelCount ⟂ᵢ[P] Kx) {pBurn : ℝ} (hpBurn : P.real {ω | Kx ω = 1} = pBurn)
    {f : (FuelCompartment → ℕ) → ℝ} (hfMeas : Measurable f) :
    Integrable (fun ω ↦ f (fuelCount ω) * Kx ω) P ∧
      ∫ ω, f (fuelCount ω) * Kx ω ∂P = (∫ k, f k ∂fuelMultinomialMeasure η p) * pBurn := by
  have hfInt : Integrable (fun ω ↦ f (fuelCount ω)) P := integrable_fuelCount_comp hLaw f
  obtain ⟨hKxInt, hKxItg⟩ := integrable_kx_and_integral hKxMeas hKxBin hpBurn
  have hind : (fun ω ↦ f (fuelCount ω)) ⟂ᵢ[P] Kx := hIndep.comp hfMeas measurable_id
  have hmulInt : Integrable (fun ω ↦ f (fuelCount ω) * Kx ω) P := hind.integrable_mul hfInt hKxInt
  have hfAE : AEStronglyMeasurable (fun ω ↦ f (fuelCount ω)) P :=
    (hfMeas.comp_aemeasurable hLaw.aemeasurable).aestronglyMeasurable
  have hmulItg : ∫ ω, f (fuelCount ω) * Kx ω ∂P =
      (∫ k, f k ∂fuelMultinomialMeasure η p) * pBurn := by
    rw [hind.integral_fun_mul_eq_mul_integral hfAE hKxMeas.aestronglyMeasurable,
      ← Function.comp_def f fuelCount, hLaw.integral_comp hfMeas.aestronglyMeasurable, hKxItg]
  exact ⟨hmulInt, hmulItg⟩

private lemma measurable_fuelCoord (c : FuelCompartment) :
    Measurable (fun k : FuelCompartment → ℕ ↦ (k c : ℝ)) :=
  measurable_from_nat.comp (measurable_pi_apply c)

/-- Multinomial-Bernoulli conditional expectation derivation of the unobserved burning-fuel
belief update `unobsNextBeliefQ`. -/
theorem integral_nextFuelQ_div_eq_unobsNextBeliefQ {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {η : ℕ} (hη : 0 < η)
    (p : StdSimplex NNReal FuelCompartment) (fuelCount : Ω → FuelCompartment → ℕ)
    (hLaw : HasLaw fuelCount (fuelMultinomialMeasure η p) P) (Kx KNext : Ω → ℝ)
    (hKxMeas : Measurable Kx) (hKNextMeas : Measurable KNext)
    (hKxBin : ∀ ω, Kx ω = 0 ∨ Kx ω = 1) (hKNextBin : ∀ ω, KNext ω = 0 ∨ KNext ω = 1)
    (hIndep : fuelCount ⟂ᵢ[P] (fun ω ↦ (Kx ω, KNext ω)))
    (hPers : ∀ᵐ ω ∂P, KNext ω = 0 → Kx ω = 0)
    {pBurn pStart : ℝ} (hpBurn : P.real {ω | Kx ω = 1} = pBurn)
    (hpStart : P.real {ω | KNext ω = 1 ∧ Kx ω = 0} = pStart) (ξ lam qInit : ℝ) :
    ∫ ω, nextFuelQ ξ lam qInit (postFuelQ (fuelCount ω .burning) (Kx ω))
        (postFuelH (fuelCount ω .healthy)) (Kx ω) (KNext ω) / η ∂P =
      unobsNextBeliefQ η ξ lam qInit (p.weights .burning) (p.weights .healthy) pBurn pStart := by
  have hIndepKx : fuelCount ⟂ᵢ[P] Kx := hIndep.comp measurable_id measurable_fst
  obtain ⟨hQKxInt, hQKxItg⟩ := integrable_and_integral_fuel_mul_kx hLaw hKxMeas hKxBin hIndepKx
    hpBurn (measurable_fuelCoord .burning)
  have hmQH : Measurable (fun k : FuelCompartment → ℕ ↦ (k .burning : ℝ) * (k .healthy : ℝ)) :=
    (measurable_fuelCoord .burning).mul (measurable_fuelCoord .healthy)
  obtain ⟨hQHKxInt, hQHKxItg⟩ :=
    integrable_and_integral_fuel_mul_kx hLaw hKxMeas hKxBin hIndepKx hpBurn hmQH
  obtain ⟨hStartInt, hStartItg⟩ := integrable_knext_sub_kx_and_integral hKxMeas hKNextMeas hKxBin
    hKNextBin hPers hpStart
  have hfun :
      (fun ω ↦ nextFuelQ ξ lam qInit (postFuelQ (fuelCount ω .burning) (Kx ω))
          (postFuelH (fuelCount ω .healthy)) (Kx ω) (KNext ω) / η) =
        fun ω ↦ ((1 - ξ) * ((fuelCount ω .burning : ℝ) * Kx ω) +
          lam * ((fuelCount ω .burning : ℝ) * (fuelCount ω .healthy : ℝ) * Kx ω) +
          qInit * (KNext ω - Kx ω)) / η := by
    ext ω; rw [nextFuelQ_def, postFuelQ_def, postFuelH_def]; ring
  rw [hfun, integral_div]
  have hnumInt :
      Integrable (fun ω ↦ (1 - ξ) * ((fuelCount ω .burning : ℝ) * Kx ω) +
        lam * ((fuelCount ω .burning : ℝ) * (fuelCount ω .healthy : ℝ) * Kx ω)) P :=
    (hQKxInt.const_mul (1 - ξ)).add (hQHKxInt.const_mul lam)
  rw [integral_add hnumInt (hStartInt.const_mul qInit),
    integral_add (hQKxInt.const_mul (1 - ξ)) (hQHKxInt.const_mul lam),
    integral_const_mul, integral_const_mul, integral_const_mul,
    hQKxItg, hQHKxItg, hStartItg,
    integral_burning_fuelMultinomialMeasure, integral_burning_mul_healthy_fuelMultinomialMeasure]
  have hη0 : (η : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hη.ne'
  rw [unobsNextBeliefQ_def]; field_simp

/-- Multinomial-Bernoulli conditional expectation derivation of the repaired unobserved healthy-fuel
belief update `unobsNextBeliefH`. -/
theorem integral_nextFuelH_div_eq_unobsNextBeliefH {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {η : ℕ} (hη : 0 < η)
    (p : StdSimplex NNReal FuelCompartment) (fuelCount : Ω → FuelCompartment → ℕ)
    (hLaw : HasLaw fuelCount (fuelMultinomialMeasure η p) P) (Kx KNext : Ω → ℝ)
    (hKxMeas : Measurable Kx) (hKNextMeas : Measurable KNext)
    (hKxBin : ∀ ω, Kx ω = 0 ∨ Kx ω = 1) (hKNextBin : ∀ ω, KNext ω = 0 ∨ KNext ω = 1)
    (hIndep : fuelCount ⟂ᵢ[P] (fun ω ↦ (Kx ω, KNext ω)))
    (hPers : ∀ᵐ ω ∂P, KNext ω = 0 → Kx ω = 0)
    {pBurn pStart : ℝ} (hpBurn : P.real {ω | Kx ω = 1} = pBurn)
    (hpStart : P.real {ω | KNext ω = 1 ∧ Kx ω = 0} = pStart) (lam qInit : ℝ) :
    ∫ ω, nextFuelH lam qInit (postFuelQ (fuelCount ω .burning) (Kx ω))
        (postFuelH (fuelCount ω .healthy)) (Kx ω) (KNext ω) / η ∂P =
      unobsNextBeliefH η lam qInit (p.weights .burning) (p.weights .healthy) pBurn pStart := by
  have hIndepKx : fuelCount ⟂ᵢ[P] Kx := hIndep.comp measurable_id measurable_fst
  have hmH := measurable_fuelCoord .healthy
  have hHInt : Integrable (fun ω ↦ (fuelCount ω .healthy : ℝ)) P :=
    integrable_fuelCount_comp hLaw (fun k : FuelCompartment → ℕ ↦ (k .healthy : ℝ))
  have hmQH : Measurable (fun k : FuelCompartment → ℕ ↦ (k .burning : ℝ) * (k .healthy : ℝ)) :=
    (measurable_fuelCoord .burning).mul hmH
  obtain ⟨hQHKxInt, hQHKxItg⟩ :=
    integrable_and_integral_fuel_mul_kx hLaw hKxMeas hKxBin hIndepKx hpBurn hmQH
  obtain ⟨hStartInt, hStartItg⟩ := integrable_knext_sub_kx_and_integral hKxMeas hKNextMeas hKxBin
    hKNextBin hPers hpStart
  have hfun :
      (fun ω ↦ nextFuelH lam qInit (postFuelQ (fuelCount ω .burning) (Kx ω))
          (postFuelH (fuelCount ω .healthy)) (Kx ω) (KNext ω) / η) =
        fun ω ↦ ((fuelCount ω .healthy : ℝ) -
          lam * ((fuelCount ω .burning : ℝ) * (fuelCount ω .healthy : ℝ) * Kx ω) -
          qInit * (KNext ω - Kx ω)) / η := by
    ext ω; rw [nextFuelH_def, postFuelQ_def, postFuelH_def]; ring
  rw [hfun, integral_div]
  have hsubInt :
      Integrable (fun ω ↦ (fuelCount ω .healthy : ℝ) -
        lam * ((fuelCount ω .burning : ℝ) * (fuelCount ω .healthy : ℝ) * Kx ω)) P :=
    hHInt.sub (hQHKxInt.const_mul lam)
  rw [integral_sub hsubInt (hStartInt.const_mul qInit),
    integral_sub hHInt (hQHKxInt.const_mul lam),
    integral_const_mul, integral_const_mul,
    ← Function.comp_def (fun k : FuelCompartment → ℕ ↦ (k .healthy : ℝ)) fuelCount,
    hLaw.integral_comp hmH.aestronglyMeasurable, hQHKxItg, hStartItg,
    integral_healthy_fuelMultinomialMeasure, integral_burning_mul_healthy_fuelMultinomialMeasure]
  have hη0 : (η : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hη.ne'
  rw [unobsNextBeliefH_def]; field_simp

/-- Multinomial-Bernoulli conditional expectation derivation of the unobserved dead-fuel belief
update `unobsNextBeliefD`. -/
theorem integral_nextFuelD_div_eq_unobsNextBeliefD {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {η : ℕ} (hη : 0 < η)
    (p : StdSimplex NNReal FuelCompartment) (fuelCount : Ω → FuelCompartment → ℕ)
    (hLaw : HasLaw fuelCount (fuelMultinomialMeasure η p) P) (Kx : Ω → ℝ)
    (hKxMeas : Measurable Kx) (hKxBin : ∀ ω, Kx ω = 0 ∨ Kx ω = 1)
    (hIndep : fuelCount ⟂ᵢ[P] Kx) {pBurn : ℝ} (hpBurn : P.real {ω | Kx ω = 1} = pBurn)
    (ξ : ℝ) :
    ∫ ω, nextFuelD ξ (postFuelD (fuelCount ω .dead) (fuelCount ω .burning) (Kx ω))
        (postFuelQ (fuelCount ω .burning) (Kx ω)) / η ∂P =
      unobsNextBeliefD (p.weights .dead) (p.weights .burning) ξ pBurn := by
  have hmD := measurable_fuelCoord .dead
  have hmQ := measurable_fuelCoord .burning
  have hDInt : Integrable (fun ω ↦ (fuelCount ω .dead : ℝ)) P :=
    integrable_fuelCount_comp hLaw (fun k : FuelCompartment → ℕ ↦ (k .dead : ℝ))
  have hQInt : Integrable (fun ω ↦ (fuelCount ω .burning : ℝ)) P :=
    integrable_fuelCount_comp hLaw (fun k : FuelCompartment → ℕ ↦ (k .burning : ℝ))
  obtain ⟨hQKxInt, hQKxItg⟩ :=
    integrable_and_integral_fuel_mul_kx hLaw hKxMeas hKxBin hIndep hpBurn hmQ
  have hfun :
      (fun ω ↦ nextFuelD ξ (postFuelD (fuelCount ω .dead) (fuelCount ω .burning) (Kx ω))
          (postFuelQ (fuelCount ω .burning) (Kx ω)) / η) =
        fun ω ↦ ((fuelCount ω .dead : ℝ) + (fuelCount ω .burning : ℝ) +
          (ξ - 1) * ((fuelCount ω .burning : ℝ) * Kx ω)) / η := by
    ext ω; rw [nextFuelD_def, postFuelD_def, postFuelQ_def]; ring
  have hsumInt :
      Integrable (fun ω ↦ (fuelCount ω .dead : ℝ) + (fuelCount ω .burning : ℝ)) P :=
    hDInt.add hQInt
  rw [hfun, integral_div, integral_add hsumInt (hQKxInt.const_mul (ξ - 1)),
    integral_add hDInt hQInt, integral_const_mul,
    ← Function.comp_def (fun k : FuelCompartment → ℕ ↦ (k .dead : ℝ)) fuelCount,
    hLaw.integral_comp hmD.aestronglyMeasurable,
    ← Function.comp_def (fun k : FuelCompartment → ℕ ↦ (k .burning : ℝ)) fuelCount,
    hLaw.integral_comp hmQ.aestronglyMeasurable,
    hQKxItg, integral_dead_fuelMultinomialMeasure, integral_burning_fuelMultinomialMeasure]
  have hη0 : (η : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hη.ne'
  rw [unobsNextBeliefD_def]; field_simp; ring

/-- Full belief-state update combining the GPC posterior ignition belief `gpcPosteriorBelief` with
the observed and unobserved fuel-level updates. -/
noncomputable def updateBeliefState {Z : Type*} (zp : Z → ZoneParams) (b : BeliefState Z)
    (extSet obsSet : Finset Z) (fK kHat gBar postVar qHat : Z → ℝ) : BeliefState Z where
  pK := gpcPosteriorBelief obsSet kHat gBar postVar
  pQ z :=
    let _ := Classical.propDecidable
    let pKx := postIgnitionBelief b.pK extSet z
    let pKNext := gpcPosteriorBelief obsSet kHat gBar postVar z
    if z ∈ obsSet then obsNextBeliefQ (zp z).eta (qHat z)
    else unobsNextBeliefQ (zp z).eta (zp z).extinguishRate (zp z).burnRate (zp z).initBurn
      (b.pQ z) (b.pH z) (postBurnProb pKNext pKx (fK z)) (postStartProb pKNext pKx (fK z))
  pH z :=
    let _ := Classical.propDecidable
    let pKx := postIgnitionBelief b.pK extSet z
    let pKNext := gpcPosteriorBelief obsSet kHat gBar postVar z
    if z ∈ obsSet then obsNextBeliefH (zp z).eta (qHat z)
    else unobsNextBeliefH (zp z).eta (zp z).burnRate (zp z).initBurn (b.pQ z) (b.pH z)
      (postBurnProb pKNext pKx (fK z)) (postStartProb pKNext pKx (fK z))
  pD z :=
    let _ := Classical.propDecidable
    let pKx := postIgnitionBelief b.pK extSet z
    let pKNext := gpcPosteriorBelief obsSet kHat gBar postVar z
    if z ∈ obsSet then obsNextBeliefD
    else unobsNextBeliefD (b.pD z) (b.pQ z) (zp z).extinguishRate
      (postBurnProb pKNext pKx (fK z))

/-- Definitional unfolding of `updateBeliefState` on the ignition belief field. -/
@[simp, grind =]
theorem updateBeliefState_pK {Z : Type*} (zp : Z → ZoneParams) (b : BeliefState Z)
    (extSet obsSet : Finset Z) (fK kHat gBar postVar qHat : Z → ℝ) (z : Z) :
    (updateBeliefState zp b extSet obsSet fK kHat gBar postVar qHat).pK z =
      gpcPosteriorBelief obsSet kHat gBar postVar z := rfl

/-- Evaluation of `updateBeliefState` burning-fuel belief on an observed zone. -/
@[simp, grind =]
theorem updateBeliefState_pQ_of_mem {Z : Type*} (zp : Z → ZoneParams) (b : BeliefState Z)
    (extSet obsSet : Finset Z) (fK kHat gBar postVar qHat : Z → ℝ) {z : Z} (hz : z ∈ obsSet) :
    (updateBeliefState zp b extSet obsSet fK kHat gBar postVar qHat).pQ z =
      obsNextBeliefQ (zp z).eta (qHat z) :=
  ite_eq_left hz

/-- Evaluation of `updateBeliefState` burning-fuel belief on an unobserved zone. -/
@[simp, grind =]
theorem updateBeliefState_pQ_of_notMem {Z : Type*} (zp : Z → ZoneParams) (b : BeliefState Z)
    (extSet obsSet : Finset Z) (fK kHat gBar postVar qHat : Z → ℝ) {z : Z} (hz : z ∉ obsSet) :
    (updateBeliefState zp b extSet obsSet fK kHat gBar postVar qHat).pQ z =
      unobsNextBeliefQ (zp z).eta (zp z).extinguishRate (zp z).burnRate (zp z).initBurn
        (b.pQ z) (b.pH z)
        (postBurnProb (gpcPosteriorBelief obsSet kHat gBar postVar z)
          (postIgnitionBelief b.pK extSet z) (fK z))
        (postStartProb (gpcPosteriorBelief obsSet kHat gBar postVar z)
          (postIgnitionBelief b.pK extSet z) (fK z)) :=
  ite_eq_right hz

/-- Evaluation of `updateBeliefState` healthy-fuel belief on an observed zone. -/
@[simp, grind =]
theorem updateBeliefState_pH_of_mem {Z : Type*} (zp : Z → ZoneParams) (b : BeliefState Z)
    (extSet obsSet : Finset Z) (fK kHat gBar postVar qHat : Z → ℝ) {z : Z} (hz : z ∈ obsSet) :
    (updateBeliefState zp b extSet obsSet fK kHat gBar postVar qHat).pH z =
      obsNextBeliefH (zp z).eta (qHat z) :=
  ite_eq_left hz

/-- Evaluation of `updateBeliefState` healthy-fuel belief on an unobserved zone. -/
@[simp, grind =]
theorem updateBeliefState_pH_of_notMem {Z : Type*} (zp : Z → ZoneParams) (b : BeliefState Z)
    (extSet obsSet : Finset Z) (fK kHat gBar postVar qHat : Z → ℝ) {z : Z} (hz : z ∉ obsSet) :
    (updateBeliefState zp b extSet obsSet fK kHat gBar postVar qHat).pH z =
      unobsNextBeliefH (zp z).eta (zp z).burnRate (zp z).initBurn (b.pQ z) (b.pH z)
        (postBurnProb (gpcPosteriorBelief obsSet kHat gBar postVar z)
          (postIgnitionBelief b.pK extSet z) (fK z))
        (postStartProb (gpcPosteriorBelief obsSet kHat gBar postVar z)
          (postIgnitionBelief b.pK extSet z) (fK z)) :=
  ite_eq_right hz

/-- Evaluation of `updateBeliefState` dead-fuel belief on an observed zone. -/
@[simp, grind =]
theorem updateBeliefState_pD_of_mem {Z : Type*} (zp : Z → ZoneParams) (b : BeliefState Z)
    (extSet obsSet : Finset Z) (fK kHat gBar postVar qHat : Z → ℝ) {z : Z} (hz : z ∈ obsSet) :
    (updateBeliefState zp b extSet obsSet fK kHat gBar postVar qHat).pD z = obsNextBeliefD :=
  ite_eq_left hz

/-- Evaluation of `updateBeliefState` dead-fuel belief on an unobserved zone. -/
@[simp, grind =]
theorem updateBeliefState_pD_of_notMem {Z : Type*} (zp : Z → ZoneParams) (b : BeliefState Z)
    (extSet obsSet : Finset Z) (fK kHat gBar postVar qHat : Z → ℝ) {z : Z} (hz : z ∉ obsSet) :
    (updateBeliefState zp b extSet obsSet fK kHat gBar postVar qHat).pD z =
      unobsNextBeliefD (b.pD z) (b.pQ z) (zp z).extinguishRate
        (postBurnProb (gpcPosteriorBelief obsSet kHat gBar postVar z)
          (postIgnitionBelief b.pK extSet z) (fK z)) :=
  ite_eq_right hz

/-- Updated fuel belief fractions in `updateBeliefState` sum to `1` at every zone `z`, provided
observed zones have nonzero capacity and unobserved zones have prior fuel fractions summing to `1`.
-/
theorem updateBeliefState_fuel_sum_eq_one {Z : Type*} (zp : Z → ZoneParams) (b : BeliefState Z)
    (extSet obsSet : Finset Z) (fK kHat gBar postVar qHat : Z → ℝ) {z : Z}
    (hEta : z ∈ obsSet → (zp z).eta ≠ 0)
    (hPriorSum : z ∉ obsSet → b.pQ z + b.pH z + b.pD z = 1) :
    let b' := updateBeliefState zp b extSet obsSet fK kHat gBar postVar qHat
    b'.pQ z + b'.pH z + b'.pD z = 1 := by
  by_cases hz : z ∈ obsSet
  · simp only [updateBeliefState_pQ_of_mem _ _ _ _ _ _ _ _ _ hz,
      updateBeliefState_pH_of_mem _ _ _ _ _ _ _ _ _ hz,
      updateBeliefState_pD_of_mem _ _ _ _ _ _ _ _ _ hz]
    exact obsNextBelief_sum_eq_one (hEta hz) (qHat z)
  · simp only [updateBeliefState_pQ_of_notMem _ _ _ _ _ _ _ _ _ hz,
      updateBeliefState_pH_of_notMem _ _ _ _ _ _ _ _ _ hz,
      updateBeliefState_pD_of_notMem _ _ _ _ _ _ _ _ _ hz]
    rw [unobsNextBelief_sum_eq]; exact hPriorSum hz

/-- Under `[0, 1]` observed classifications, the updated ignition belief in `updateBeliefState`
lies in `[0, 1]`. -/
theorem updateBeliefState_pK_mem_Icc {Z : Type*} (zp : Z → ZoneParams) (b : BeliefState Z)
    (extSet obsSet : Finset Z) (fK kHat gBar postVar qHat : Z → ℝ) (z : Z)
    (hk : ∀ z' ∈ obsSet, kHat z' ∈ Set.Icc 0 1) :
    (updateBeliefState zp b extSet obsSet fK kHat gBar postVar qHat).pK z ∈ Set.Icc 0 1 := by
  rw [updateBeliefState_pK]; exact gpcPosteriorBelief_mem_Icc gBar postVar z hk

end UnobservedUpdates

/-! ### 5. Product probability-space witness and source-formula discrepancy counterexample -/

section WitnessAndCounterexample

/-- Non-vacuous product probability-space witness on `(FuelCompartment → ℕ) × Fin 3` inhabiting
every hypothesis of the multinomial-Bernoulli conditional expectation theorems simultaneously
with strictly positive continuing-burn (`pBurn = 1 / 2`) and fresh-ignition (`pStart = 1 / 4`)
probabilities, and instantiating all three unobserved fuel-belief expectation identities. -/
theorem fuelBelief_product_witness :
    let p := mkFuelSimplex (1 / 5) (3 / 5) (1 / 5) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)
    let ν : Measure (Fin 3) :=
      ENNReal.ofReal (1 / 4) • Measure.dirac 0 +
        ENNReal.ofReal (1 / 4) • Measure.dirac 1 +
        ENNReal.ofReal (1 / 2) • Measure.dirac 2
    let μ : Measure ((FuelCompartment → ℕ) × Fin 3) := (fuelMultinomialMeasure 10 p).prod ν
    let fuelCount : (FuelCompartment → ℕ) × Fin 3 → FuelCompartment → ℕ := Prod.fst
    let Kx : (FuelCompartment → ℕ) × Fin 3 → ℝ := fun ω ↦ if ω.2 = 2 then 1 else 0
    let KNext : (FuelCompartment → ℕ) × Fin 3 → ℝ := fun ω ↦ if ω.2 = 0 then 0 else 1
    IsProbabilityMeasure μ ∧
      HasLaw fuelCount (fuelMultinomialMeasure 10 p) μ ∧
      Measurable Kx ∧ Measurable KNext ∧
      (∀ ω, Kx ω = 0 ∨ Kx ω = 1) ∧ (∀ ω, KNext ω = 0 ∨ KNext ω = 1) ∧
      (fuelCount ⟂ᵢ[μ] fun ω ↦ (Kx ω, KNext ω)) ∧
      (∀ᵐ ω ∂μ, KNext ω = 0 → Kx ω = 0) ∧
      μ.real {ω | Kx ω = 1} = 1 / 2 ∧
      μ.real {ω | KNext ω = 1 ∧ Kx ω = 0} = 1 / 4 ∧
      (∫ ω, nextFuelQ 0.2 0.1 1 (postFuelQ (fuelCount ω .burning) (Kx ω))
            (postFuelH (fuelCount ω .healthy)) (Kx ω) (KNext ω) / 10 ∂μ =
          unobsNextBeliefQ 10 0.2 0.1 1 (p.weights .burning) (p.weights .healthy)
            (1 / 2) (1 / 4)) ∧
      (∫ ω, nextFuelH 0.1 1 (postFuelQ (fuelCount ω .burning) (Kx ω))
            (postFuelH (fuelCount ω .healthy)) (Kx ω) (KNext ω) / 10 ∂μ =
          unobsNextBeliefH 10 0.1 1 (p.weights .burning) (p.weights .healthy)
            (1 / 2) (1 / 4)) ∧
      (∫ ω, nextFuelD 0.2 (postFuelD (fuelCount ω .dead) (fuelCount ω .burning) (Kx ω))
            (postFuelQ (fuelCount ω .burning) (Kx ω)) / 10 ∂μ =
          unobsNextBeliefD (p.weights .dead) (p.weights .burning) 0.2 (1 / 2)) := by
  intro p ν μ fuelCount Kx KNext
  have hνProb : IsProbabilityMeasure ν := by
    refine ⟨?_⟩
    simp only [ν, add_apply, smul_apply, smul_eq_mul,
      Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, mul_one]
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num),
      ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num
  have hProb : IsProbabilityMeasure μ := by dsimp only [μ]; infer_instance
  have hLaw : HasLaw fuelCount (fuelMultinomialMeasure 10 p) μ := by
    dsimp only [fuelCount, μ]; exact measurePreserving_fst.hasLaw
  have hKxMeas : Measurable Kx :=
    (Measurable.of_discrete (f := fun s : Fin 3 ↦ if s = 2 then (1 : ℝ) else 0)).comp
      measurable_snd
  have hKNextMeas : Measurable KNext :=
    (Measurable.of_discrete (f := fun s : Fin 3 ↦ if s = 0 then (0 : ℝ) else 1)).comp
      measurable_snd
  have hKxBin : ∀ ω, Kx ω = 0 ∨ Kx ω = 1 := fun ω ↦ by
    dsimp only [Kx]; split_ifs <;> simp
  have hKNextBin : ∀ ω, KNext ω = 0 ∨ KNext ω = 1 := fun ω ↦ by
    dsimp only [KNext]; split_ifs <;> simp
  have hIndep : fuelCount ⟂ᵢ[μ] fun ω ↦ (Kx ω, KNext ω) :=
    ProbabilityTheory.indepFun_prod measurable_id
      (Measurable.of_discrete
        (f := fun s : Fin 3 ↦ (if s = 2 then (1 : ℝ) else 0, if s = 0 then (0 : ℝ) else 1)))
  have hIndepKx : fuelCount ⟂ᵢ[μ] Kx :=
    ProbabilityTheory.indepFun_prod measurable_id
      (Measurable.of_discrete (f := fun s : Fin 3 ↦ if s = 2 then (1 : ℝ) else 0))
  have hPers : ∀ᵐ ω ∂μ, KNext ω = 0 → Kx ω = 0 := by
    refine Filter.Eventually.of_forall fun ω h ↦ ?_
    rcases ω with ⟨_, s⟩
    fin_cases s <;> simp [Kx, KNext] at h ⊢
  have hpBurn : μ.real {ω | Kx ω = 1} = 1 / 2 := by
    have hset : {ω : (FuelCompartment → ℕ) × Fin 3 | Kx ω = 1} = Set.univ ×ˢ {2} := by
      ext ⟨_, s⟩
      fin_cases s <;> simp [Kx]
    rw [hset]
    dsimp only [μ]
    rw [Measure.real, Measure.prod_prod, measure_univ, one_mul]
    simp only [ν, add_apply, smul_apply, smul_eq_mul,
      Measure.dirac_apply' _ (measurableSet_singleton _), Set.indicator_apply,
      Set.mem_singleton_iff]
    norm_num
  have hpStart : μ.real {ω | KNext ω = 1 ∧ Kx ω = 0} = 1 / 4 := by
    have hset : {ω : (FuelCompartment → ℕ) × Fin 3 | KNext ω = 1 ∧ Kx ω = 0} =
        Set.univ ×ˢ {1} := by
      ext ⟨_, s⟩
      fin_cases s <;> simp [Kx, KNext]
    rw [hset]
    dsimp only [μ]
    rw [Measure.real, Measure.prod_prod, measure_univ, one_mul]
    simp only [ν, add_apply, smul_apply, smul_eq_mul,
      Measure.dirac_apply' _ (measurableSet_singleton _), Set.indicator_apply,
      Set.mem_singleton_iff]
    norm_num
  have hEqQ := integral_nextFuelQ_div_eq_unobsNextBeliefQ (by norm_num) p fuelCount hLaw
    Kx KNext hKxMeas hKNextMeas hKxBin hKNextBin hIndep hPers hpBurn hpStart 0.2 0.1 1
  have hEqH := integral_nextFuelH_div_eq_unobsNextBeliefH (by norm_num) p fuelCount hLaw
    Kx KNext hKxMeas hKNextMeas hKxBin hKNextBin hIndep hPers hpBurn hpStart 0.1 1
  have hEqD := integral_nextFuelD_div_eq_unobsNextBeliefD (by norm_num) p fuelCount hLaw
    Kx hKxMeas hKxBin hIndepKx hpBurn 0.2
  exact ⟨hProb, hLaw, hKxMeas, hKNextMeas, hKxBin, hKNextBin, hIndep, hPers, hpBurn, hpStart,
    by simpa only [Nat.cast_ofNat] using hEqQ,
    by simpa only [Nat.cast_ofNat] using hEqH,
    by simpa only [Nat.cast_ofNat] using hEqD⟩

/-- Explicit counterexample on the `10`-particulate three-state product probability space
(`pBurn = 1 / 2`, `pStart = 1 / 4`) showing that the literal healthy-fuel update formula breaks
simplex conservation (`sum ≠ 1`) and disagrees with the actual conditional expectation
`E[H_{t+1} / 10]`, whereas the repaired update `unobsNextBeliefH` recovers both. -/
theorem unobsNextBelief_paperLiteral_counterexample :
    let p := mkFuelSimplex (1 / 5) (3 / 5) (1 / 5) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)
    let ν : Measure (Fin 3) :=
      ENNReal.ofReal (1 / 4) • Measure.dirac 0 +
        ENNReal.ofReal (1 / 4) • Measure.dirac 1 +
        ENNReal.ofReal (1 / 2) • Measure.dirac 2
    let μ : Measure ((FuelCompartment → ℕ) × Fin 3) := (fuelMultinomialMeasure 10 p).prod ν
    let fuelCount : (FuelCompartment → ℕ) × Fin 3 → FuelCompartment → ℕ := Prod.fst
    let Kx : (FuelCompartment → ℕ) × Fin 3 → ℝ := fun ω ↦ if ω.2 = 2 then 1 else 0
    let KNext : (FuelCompartment → ℕ) × Fin 3 → ℝ := fun ω ↦ if ω.2 = 0 then 0 else 1
    unobsNextBeliefQ 10 0.2 0.1 1 (p.weights .burning) (p.weights .healthy) (1 / 2) (1 / 4) +
        unobsNextBeliefHPaperLiteral 10 0.1 1 (p.weights .burning) (p.weights .healthy)
          (1 / 2) (1 / 4) +
        unobsNextBeliefD (p.weights .dead) (p.weights .burning) 0.2 (1 / 2) ≠ 1 ∧
      unobsNextBeliefHPaperLiteral 10 0.1 1 (p.weights .burning) (p.weights .healthy)
          (1 / 2) (1 / 4) ≠
        ∫ ω, nextFuelH 0.1 1 (postFuelQ (fuelCount ω .burning) (Kx ω))
            (postFuelH (fuelCount ω .healthy)) (Kx ω) (KNext ω) / 10 ∂μ ∧
      unobsNextBeliefQ 10 0.2 0.1 1 (p.weights .burning) (p.weights .healthy) (1 / 2) (1 / 4) +
        unobsNextBeliefH 10 0.1 1 (p.weights .burning) (p.weights .healthy) (1 / 2) (1 / 4) +
        unobsNextBeliefD (p.weights .dead) (p.weights .burning) 0.2 (1 / 2) = 1 ∧
      unobsNextBeliefH 10 0.1 1 (p.weights .burning) (p.weights .healthy) (1 / 2) (1 / 4) =
        ∫ ω, nextFuelH 0.1 1 (postFuelQ (fuelCount ω .burning) (Kx ω))
            (postFuelH (fuelCount ω .healthy)) (Kx ω) (KNext ω) / 10 ∂μ := by
  intro p ν μ fuelCount Kx KNext
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hitg, _⟩ := fuelBelief_product_witness
  have hb : (p.weights .burning : ℝ) = 1 / 5 := by rw [mkFuelSimplex_weights_burning]; rfl
  have hh : (p.weights .healthy : ℝ) = 3 / 5 := by rw [mkFuelSimplex_weights_healthy]; rfl
  have hd : (p.weights .dead : ℝ) = 1 / 5 := by rw [mkFuelSimplex_weights_dead]; rfl
  rw [hitg]
  refine ⟨?_, ?_, ?_, rfl⟩
  · rw [hb, hh, hd, unobsNextBeliefQ_def, unobsNextBeliefHPaperLiteral_def, unobsNextBeliefD_def]
    norm_num
  · rw [hb, hh, unobsNextBeliefHPaperLiteral_def, unobsNextBeliefH_def]; norm_num
  · rw [unobsNextBelief_sum_eq, sum_fuelSimplex_weights]

end WitnessAndCounterexample

end Papers.arxiv_2301_07013
