module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maher Boudabra, Binghao Wu, "A note on a
   deterministic property to obtain the long run behavior of the range of a stochastic process",
   arXiv:2308.11109, https://arxiv.org/abs/2308.11109. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.BrownianMotion.BesselProcess
public import PaperLib.Probability.BrownianMotion.ReflectionHitting.FirstPassage
public import PaperLib.Probability.BrownianMotion.ReflectionHitting.TimeInversion
public import PaperLib.Probability.Ergodic.StationaryProcess
public import Mathlib.Probability.Distributions.Bernoulli
public import Papers.arxiv_2308_11109.DeterministicRange
public import Papers.arxiv_2308_11109.GeneralizedInverse

import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Probability.Distributions.Gaussian.Real
import TauCeti.Probability.Ergodic.BernoulliShift

/-!
# Stochastic Applications of Deterministic Range and Generalized Inverse Asymptotics

This module formalizes all probabilistic applications in Boudabra and Wu's note in Lean with
standard axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Continuous-time process range and first range time**: `processRange` and `firstRangeTime`,
   their sign-symmetry, monotonicity, continuity, and duality relations, together with the repair
   and compiling counterexamples for the strict-duality equivalence stated on line 149 of the
   source.
2. **Drifted and standard Brownian motion**: pathwise asymptotic equivalence between the process,
   its range, and its first range time, yielding the almost-sure scaled range limits
   `processRange (driftedBrownian η 1 B) t ω / t → |η|` and
   `processRange B t ω / t → 0`, almost-sure finiteness of `firstRangeTime B a` for every real
   level `a`, and the first-range-time asymptotics
   `firstRangeTime (driftedBrownian η 1 B) a / a → |η|⁻¹` (for `η ≠ 0`) and
   `firstRangeTime B a / a → +∞` (for `η = 0`).
3. **Multidimensional Brownian motion and Bessel processes**: the `ℓ^p` norm process
   `lpProcessNorm p W` for `0 < p ≤ ∞`, its identification with `besselProcess 0 W` at `p = 2`,
   and almost-sure vanishing of `processRange (lpProcessNorm p W) t / t` and
   `processRange (besselProcess x W) t / t` for every starting point `x`.
4. **Running maximum asymptotics**: identification of `processRunningMax` with `nnRunningSup`,
   the drifted Brownian running-maximum ratio and range limits (`η` for `η ≥ 0` and `0` for
   `η ≤ 0`), and the standard Brownian running-maximum corollary.
5. **Ergodic and Rademacher random walks**: almost-sure speed `|𝔼[ξ_0]|` for the discrete range
   of any nearest-neighbor walk driven by an ergodic integer process, and the `p`-biased i.i.d.
   Rademacher speed `|2p - 1|`.
6. **Non-vacuity instantiations**: concrete `[Nontrivial]` instantiations on canonical glued
   Wiener space (`stdWienerInfinitePi`), product glued Wiener space (`piGluedWienerMeasure`), and
   infinite coin-flip Bernoulli space.

## Main declarations

* `Papers.«arxiv-2308.11109».processRange`, `Papers.«arxiv-2308.11109».firstRangeTime`:
  continuous-time process range and right-continuous first range time.
* `Papers.«arxiv-2308.11109».le_firstRangeTime_processRange`,
  `Papers.«arxiv-2308.11109».lt_processRange_of_firstRangeTime_lt`,
  `Papers.«arxiv-2308.11109».lt_firstRangeTime_of_processRange_lt`,
  `Papers.«arxiv-2308.11109».counterexample_firstRangeTime_linear_path`,
  `Papers.«arxiv-2308.11109».counterexample_firstRangeTime_driftedBrownian`,
  `Papers.«arxiv-2308.11109».counterexample_firstRangeTime_driftedBrownian_rev`:
  duality relations and line-149 erratum counterexamples.
* `Papers.«arxiv-2308.11109».ae_tendsto_processRange_driftedBrownian_div`,
  `Papers.«arxiv-2308.11109».ae_tendsto_processRange_brownian_div_zero`,
  `Papers.«arxiv-2308.11109».ae_forall_firstRangeTime_lt_top_brownian`,
  `Papers.«arxiv-2308.11109».ae_tendsto_firstRangeTime_driftedBrownian_div`,
  `Papers.«arxiv-2308.11109».ae_tendsto_firstRangeTime_driftedBrownian_div_of_pos`,
  `Papers.«arxiv-2308.11109».ae_tendsto_firstRangeTime_brownian_div_nhds_top`,
  `Papers.«arxiv-2308.11109».ae_tendsto_firstRangeTime_brownian_div_atTop`:
  drifted and standard Brownian range and first-range-time laws.
* `Papers.«arxiv-2308.11109».lpProcessNorm`,
  `Papers.«arxiv-2308.11109».ae_tendsto_processRange_lpProcessNorm_div_zero`,
  `Papers.«arxiv-2308.11109».ae_tendsto_processRange_besselProcess_div_zero`,
  `Papers.«arxiv-2308.11109».ae_tendsto_processRange_besselProcess_div_zero_of_start`:
  multidimensional Brownian `ℓ^p` norm and Bessel process range laws.
* `Papers.«arxiv-2308.11109».processRunningMax_eq_nnRunningSup`,
  `Papers.«arxiv-2308.11109».ae_tendsto_processRunningMax_driftedBrownian_div_of_nonneg`,
  `Papers.«arxiv-2308.11109».ae_tendsto_processRunningMax_driftedBrownian_div_of_pos`,
  `Papers.«arxiv-2308.11109».ae_tendsto_processRunningMax_driftedBrownian_div_of_neg`,
  `Papers.«arxiv-2308.11109».ae_tendsto_processRunningMax_brownian_div_zero`:
  drifted and standard Brownian running-maximum asymptotics.
* `Papers.«arxiv-2308.11109».ae_tendsto_discreteRange_walk_div`,
  `Papers.«arxiv-2308.11109».rademacherWalk_ae_tendsto_discreteRange_div`:
  ergodic nearest-neighbor random walk range speed and `p`-biased Rademacher specialization.
* `Papers.«arxiv-2308.11109».gluedWienerProcess_ae_tendsto_range_and_firstRangeTime`,
  `Papers.«arxiv-2308.11109».piGluedWienerProcess_ae_tendsto_bessel_range`,
  `Papers.«arxiv-2308.11109».coinFlipWalk_ae_tendsto_discreteRange_div`:
  non-vacuity instantiations on canonical probability spaces.

## Source correspondence

Corresponds to `Continuous_Range.tex` (`arXiv:2308.11109`):
* Equations `\ref{range X_n}` and `\ref{range limit}` (lines 99–106, 126–131):
  `ae_tendsto_discreteRange_walk_div`, `rademacherWalk_ae_tendsto_discreteRange_div`,
  `coinFlipWalk_ae_tendsto_discreteRange_div`.
* Equation `\ref{range of X_t}` and duality bullets (lines 134–151): `processRange`,
  `firstRangeTime`, `le_firstRangeTime_processRange`, and the repaired duality lemmas.
* Corollary `\ref{Brownian drift}` (lines 273–296): `ae_tendsto_processRange_driftedBrownian_div`,
  `ae_tendsto_processRange_brownian_div_zero`.
* Proposition 7 and Figure 1 (lines 372–400): pathwise equivalences and
  `ae_tendsto_firstRangeTime_driftedBrownian_div`,
  `ae_tendsto_firstRangeTime_driftedBrownian_div_of_pos`,
  `ae_tendsto_firstRangeTime_brownian_div_atTop`.
* Proposition 8 and Corollary 9 (lines 439–505): `lpProcessNorm`,
  `ae_tendsto_processRange_lpProcessNorm_div_zero`,
  `ae_tendsto_processRange_besselProcess_div_zero`,
  `ae_tendsto_processRange_besselProcess_div_zero_of_start`.
* Proposition `\ref{sup}` and standard Brownian corollary (lines 564–578):
  `ae_tendsto_processRunningMax_driftedBrownian_div_of_nonneg`,
  `ae_tendsto_processRunningMax_driftedBrownian_div_of_pos`,
  `ae_tendsto_processRunningMax_brownian_div_zero`.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2308_11109

section ProcessRangeAndFirstRangeTime

variable {Ω : Type*}

/-- Continuous-time range `sup_{0 ≤ s ≤ t} X_s(ω) - inf_{0 ≤ s ≤ t} X_s(ω)` of a stochastic
process `X : ℝ≥0 → Ω → ℝ` up to time `t : ℝ≥0`. -/
noncomputable def processRange (X : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  nnRange (fun s ↦ X s ω) t

/-- Definitional unfolding of `processRange`. -/
theorem processRange_def (X : ℝ≥0 → Ω → ℝ) :
    processRange X = fun t ω ↦ nnRange (fun s ↦ X s ω) t :=
  rfl

/-- Pointwise evaluation of `processRange`. -/
theorem processRange_apply (X : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) :
    processRange X t ω = nnRange (fun s ↦ X s ω) t :=
  rfl

/-- At `t = 0`, `processRange X 0 ω` vanishes. -/
@[simp, grind =]
theorem processRange_zero (X : ℝ≥0 → Ω → ℝ) (ω : Ω) :
    processRange X 0 ω = 0 := by
  rw [processRange_apply, nnRange_zero]

/-- Sign symmetry of `processRange`: `processRange (-X) t ω = processRange X t ω`. -/
@[simp]
theorem processRange_neg (X : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) :
    processRange (-X) t ω = processRange X t ω := by
  rw [processRange_apply, processRange_apply]
  exact nnRange_neg (fun s ↦ X s ω) t

/-- Sign symmetry of `processRange` in lambda form. -/
theorem processRange_neg' (X : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) :
    processRange (fun s ω' ↦ -X s ω') t ω = processRange X t ω :=
  processRange_neg X t ω

/-- Nonnegativity of `processRange X t ω` when the path `s ↦ X s ω` is bounded on `[0, t]`. -/
theorem processRange_nonneg {X : ℝ≥0 → Ω → ℝ} {t : ℝ≥0} {ω : Ω}
    (hbdd : BddAbove ((fun s ↦ X s ω) '' Icc 0 t) ∧ BddBelow ((fun s ↦ X s ω) '' Icc 0 t)) :
    0 ≤ processRange X t ω := by
  rw [processRange_apply]
  exact nnRange_nonneg hbdd.1 hbdd.2

/-- Monotonicity of `t ↦ processRange X t ω` when `s ↦ X s ω` is bounded on every `[0, T]`. -/
theorem monotone_processRange {X : ℝ≥0 → Ω → ℝ} {ω : Ω}
    (hbdd : ∀ T : ℝ≥0,
      BddAbove ((fun s ↦ X s ω) '' Icc 0 T) ∧ BddBelow ((fun s ↦ X s ω) '' Icc 0 T)) :
    Monotone (fun t ↦ processRange X t ω) := by
  intro s t hst
  exact monotone_nnRange hbdd hst

/-- Monotonicity of `t ↦ processRange X t ω` along a continuous sample path. -/
theorem monotone_processRange_of_continuous {X : ℝ≥0 → Ω → ℝ} {ω : Ω}
    (hcont : Continuous (fun s ↦ X s ω)) :
    Monotone (fun t ↦ processRange X t ω) :=
  monotone_processRange (bddAbove_bddBelow_nnIcc_of_continuous hcont)

/-- Continuity of `t ↦ processRange X t ω` along a continuous sample path. -/
theorem continuous_processRange {X : ℝ≥0 → Ω → ℝ} {ω : Ω}
    (hcont : Continuous (fun s ↦ X s ω)) :
    Continuous (fun t ↦ processRange X t ω) := by
  simpa only [processRange_def] using continuous_nnRange hcont

/-- Absolute increment bound `|X t ω - X 0 ω| ≤ processRange X t ω` when `s ↦ X s ω` is bounded
on `[0, t]`. -/
theorem abs_sub_zero_le_processRange {X : ℝ≥0 → Ω → ℝ} {t : ℝ≥0} {ω : Ω}
    (hbdd : BddAbove ((fun s ↦ X s ω) '' Icc 0 t) ∧ BddBelow ((fun s ↦ X s ω) '' Icc 0 t)) :
    |X t ω - X 0 ω| ≤ processRange X t ω := by
  rw [processRange_apply, nnRange_def]
  have ht_mem : X t ω ∈ (fun s ↦ X s ω) '' Icc 0 t := ⟨t, ⟨bot_le, le_rfl⟩, rfl⟩
  have h0_mem : X 0 ω ∈ (fun s ↦ X s ω) '' Icc 0 t := ⟨0, ⟨le_rfl, bot_le⟩, rfl⟩
  have hsup_t : X t ω ≤ sSup ((fun s ↦ X s ω) '' Icc 0 t) := le_csSup hbdd.1 ht_mem
  have hsup_0 : X 0 ω ≤ sSup ((fun s ↦ X s ω) '' Icc 0 t) := le_csSup hbdd.1 h0_mem
  have hinf_t : sInf ((fun s ↦ X s ω) '' Icc 0 t) ≤ X t ω := csInf_le hbdd.2 ht_mem
  have hinf_0 : sInf ((fun s ↦ X s ω) '' Icc 0 t) ≤ X 0 ω := csInf_le hbdd.2 h0_mem
  rw [abs_sub_le_iff]
  constructor <;> linarith

/-- Right-continuous first range time `θ_X(a)(ω) = inf {t ≥ 0 | R_t(X)(ω) > a}` taking values in
`ℝ≥0∞`. -/
noncomputable def firstRangeTime (X : ℝ≥0 → Ω → ℝ) (a : ℝ) (ω : Ω) : ℝ≥0∞ :=
  rightGenInv (fun t : ℝ ↦ nnRange (fun s ↦ X s ω) t.toNNReal) a

/-- Definitional unfolding of `firstRangeTime`. -/
theorem firstRangeTime_def (X : ℝ≥0 → Ω → ℝ) :
    firstRangeTime X =
      fun a ω ↦ rightGenInv (fun t : ℝ ↦ nnRange (fun s ↦ X s ω) t.toNNReal) a :=
  rfl

/-- Pointwise evaluation of `firstRangeTime`. -/
theorem firstRangeTime_apply (X : ℝ≥0 → Ω → ℝ) (a : ℝ) (ω : Ω) :
    firstRangeTime X a ω =
      rightGenInv (fun t : ℝ ↦ nnRange (fun s ↦ X s ω) t.toNNReal) a :=
  rfl

/-- Representation of `firstRangeTime` as `rightGenInv` applied to `processRange`. -/
theorem firstRangeTime_eq_rightGenInv (X : ℝ≥0 → Ω → ℝ) (a : ℝ) (ω : Ω) :
    firstRangeTime X a ω = rightGenInv (fun t : ℝ ↦ processRange X t.toNNReal ω) a :=
  rfl

/-- Monotonicity of `a ↦ firstRangeTime X a ω`. -/
theorem monotone_firstRangeTime (X : ℝ≥0 → Ω → ℝ) (ω : Ω) :
    Monotone (fun a ↦ firstRangeTime X a ω) :=
  monotone_rightGenInv (fun t : ℝ ↦ nnRange (fun s ↦ X s ω) t.toNNReal)

/-- Finiteness characterization: `firstRangeTime X a ω < ⊤` iff `a < processRange X t ω` for some
`t : ℝ≥0`. -/
theorem firstRangeTime_lt_top_iff (X : ℝ≥0 → Ω → ℝ) (a : ℝ) (ω : Ω) :
    firstRangeTime X a ω < ⊤ ↔ ∃ t : ℝ≥0, a < processRange X t ω := by
  rw [firstRangeTime_eq_rightGenInv, rightGenInv_lt_top_iff]
  simp only [Real.toNNReal_coe]

/-- Sign symmetry of `firstRangeTime`: `firstRangeTime (-X) a ω = firstRangeTime X a ω`. -/
@[simp]
theorem firstRangeTime_neg (X : ℝ≥0 → Ω → ℝ) (a : ℝ) (ω : Ω) :
    firstRangeTime (-X) a ω = firstRangeTime X a ω := by
  rw [firstRangeTime_eq_rightGenInv, firstRangeTime_eq_rightGenInv]
  congr 1
  ext t
  exact processRange_neg X t.toNNReal ω

/-- Duality lower bound: whenever `s ↦ processRange X s ω` is nondecreasing up to `t`, we have
`(t : ℝ≥0∞) ≤ firstRangeTime X (processRange X t ω) ω`. -/
theorem le_firstRangeTime_processRange_of_mono {X : ℝ≥0 → Ω → ℝ} {t : ℝ≥0} {ω : Ω}
    (hmono : ∀ s ≤ t, processRange X s ω ≤ processRange X t ω) :
    (t : ℝ≥0∞) ≤ firstRangeTime X (processRange X t ω) ω := by
  rw [firstRangeTime_eq_rightGenInv, rightGenInv_apply]
  refine le_sInf ?_
  rintro _ ⟨s, hs, rfl⟩
  rw [mem_ofPred_eq, Real.toNNReal_coe] at hs
  refine ENNReal.coe_le_coe.mpr ?_
  by_contra hst
  push Not at hst
  exact hs.not_ge (hmono s hst.le)

/-- Duality lower bound `(t : ℝ≥0∞) ≤ firstRangeTime X (processRange X t ω) ω` when the path
`s ↦ X s ω` is bounded on `[0, t]`. -/
theorem le_firstRangeTime_processRange {X : ℝ≥0 → Ω → ℝ} {t : ℝ≥0} {ω : Ω}
    (hbdd : BddAbove ((fun s ↦ X s ω) '' Icc 0 t) ∧ BddBelow ((fun s ↦ X s ω) '' Icc 0 t)) :
    (t : ℝ≥0∞) ≤ firstRangeTime X (processRange X t ω) ω := by
  refine le_firstRangeTime_processRange_of_mono fun s hst ↦ ?_
  have hsub : (fun u ↦ X u ω) '' Icc 0 s ⊆ (fun u ↦ X u ω) '' Icc 0 t :=
    image_mono (Icc_subset_Icc_right hst)
  have hne : ((fun u ↦ X u ω) '' Icc 0 s).Nonempty := ⟨X 0 ω, 0, ⟨le_rfl, bot_le⟩, rfl⟩
  rw [processRange_apply, nnRange_def, processRange_apply, nnRange_def]
  have hsup := csSup_le_csSup hbdd.1 hne hsub
  have hinf := csInf_le_csInf hbdd.2 hne hsub
  linarith

/-- Duality lower bound `(t : ℝ≥0∞) ≤ firstRangeTime X (processRange X t ω) ω` along a continuous
sample path. -/
theorem le_firstRangeTime_processRange_of_continuous {X : ℝ≥0 → Ω → ℝ} {t : ℝ≥0} {ω : Ω}
    (hcont : Continuous (fun s ↦ X s ω)) :
    (t : ℝ≥0∞) ≤ firstRangeTime X (processRange X t ω) ω :=
  le_firstRangeTime_processRange (bddAbove_bddBelow_nnIcc_of_continuous hcont t)

/-- Unconditional upper bound: `a < processRange X t ω` implies
`firstRangeTime X a ω ≤ (t : ℝ≥0∞)`. -/
theorem firstRangeTime_le_of_lt_processRange {X : ℝ≥0 → Ω → ℝ} {t : ℝ≥0} {a : ℝ} {ω : Ω}
    (h : a < processRange X t ω) :
    firstRangeTime X a ω ≤ (t : ℝ≥0∞) := by
  rw [firstRangeTime_eq_rightGenInv, rightGenInv_apply]
  refine sInf_le ⟨t, ?_, rfl⟩
  simpa only [mem_ofPred_eq, Real.toNNReal_coe] using h

/-- Contrapositive duality: `(t : ℝ≥0∞) < firstRangeTime X a ω` unconditionally implies
`processRange X t ω ≤ a`. -/
theorem processRange_le_of_lt_firstRangeTime {X : ℝ≥0 → Ω → ℝ} {t : ℝ≥0} {a : ℝ} {ω : Ω}
    (h : (t : ℝ≥0∞) < firstRangeTime X a ω) :
    processRange X t ω ≤ a := by
  by_contra hlt
  push Not at hlt
  exact h.not_ge (firstRangeTime_le_of_lt_processRange hlt)

/-- Strict duality from first range time to range: when `s ↦ X s ω` is bounded on `[0, t]`,
`firstRangeTime X a ω < (t : ℝ≥0∞)` implies `a < processRange X t ω`. -/
theorem lt_processRange_of_firstRangeTime_lt {X : ℝ≥0 → Ω → ℝ} {t : ℝ≥0} {a : ℝ} {ω : Ω}
    (hbdd : BddAbove ((fun s ↦ X s ω) '' Icc 0 t) ∧ BddBelow ((fun s ↦ X s ω) '' Icc 0 t))
    (h : firstRangeTime X a ω < (t : ℝ≥0∞)) :
    a < processRange X t ω := by
  rw [firstRangeTime_eq_rightGenInv, rightGenInv_apply] at h
  have hex : ∃ s : ℝ≥0, a < processRange X s ω ∧ (s : ℝ≥0∞) < (t : ℝ≥0∞) := by
    by_contra hno
    push Not at hno
    have hle : (t : ℝ≥0∞) ≤
        sInf ((fun s : ℝ≥0 ↦ (s : ℝ≥0∞)) ''
          {s : ℝ≥0 | a < processRange X (s : ℝ).toNNReal ω}) := by
      refine le_sInf ?_
      rintro _ ⟨s, hs, rfl⟩
      rw [mem_ofPred_eq, Real.toNNReal_coe] at hs
      exact hno s hs
    exact h.not_ge hle
  obtain ⟨s, hsa, hst⟩ := hex
  have hst' : s ≤ t := (ENNReal.coe_lt_coe.mp hst).le
  have hsub : (fun u ↦ X u ω) '' Icc 0 s ⊆ (fun u ↦ X u ω) '' Icc 0 t :=
    image_mono (Icc_subset_Icc_right hst')
  have hne : ((fun u ↦ X u ω) '' Icc 0 s).Nonempty := ⟨X 0 ω, 0, ⟨le_rfl, bot_le⟩, rfl⟩
  have hmono : processRange X s ω ≤ processRange X t ω := by
    rw [processRange_apply, nnRange_def, processRange_apply, nnRange_def]
    have hsup := csSup_le_csSup hbdd.1 hne hsub
    have hinf := csInf_le_csInf hbdd.2 hne hsub
    linarith
  exact hsa.trans_le hmono

/-- Continuous-path specialization of `lt_processRange_of_firstRangeTime_lt`. -/
theorem lt_processRange_of_firstRangeTime_lt_of_continuous {X : ℝ≥0 → Ω → ℝ} {t : ℝ≥0} {a : ℝ}
    {ω : Ω} (hcont : Continuous (fun s ↦ X s ω)) (h : firstRangeTime X a ω < (t : ℝ≥0∞)) :
    a < processRange X t ω :=
  lt_processRange_of_firstRangeTime_lt (bddAbove_bddBelow_nnIcc_of_continuous hcont t) h

/-- Weak contrapositive duality: when `s ↦ X s ω` is bounded on `[0, t]`,
`processRange X t ω ≤ a` implies `(t : ℝ≥0∞) ≤ firstRangeTime X a ω`. -/
theorem le_firstRangeTime_of_processRange_le {X : ℝ≥0 → Ω → ℝ} {t : ℝ≥0} {a : ℝ} {ω : Ω}
    (hbdd : BddAbove ((fun s ↦ X s ω) '' Icc 0 t) ∧ BddBelow ((fun s ↦ X s ω) '' Icc 0 t))
    (h : processRange X t ω ≤ a) :
    (t : ℝ≥0∞) ≤ firstRangeTime X a ω := by
  by_contra hlt
  push Not at hlt
  exact h.not_gt (lt_processRange_of_firstRangeTime_lt hbdd hlt)

/-- Continuous-path strict duality: along a continuous sample path, `processRange X t ω < a`
implies `(t : ℝ≥0∞) < firstRangeTime X a ω`. -/
theorem lt_firstRangeTime_of_processRange_lt {X : ℝ≥0 → Ω → ℝ} {t : ℝ≥0} {a : ℝ} {ω : Ω}
    (hcont : Continuous (fun s ↦ X s ω)) (h : processRange X t ω < a) :
    (t : ℝ≥0∞) < firstRangeTime X a ω := by
  have hr_cont : Continuous (fun s ↦ processRange X s ω) := continuous_processRange hcont
  let ε : ℝ := (a - processRange X t ω) / 2
  have hε : 0 < ε := by dsimp [ε]; linarith
  obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.continuousAt_iff.mp (hr_cont.continuousAt (x := t)) ε hε
  let u : ℝ≥0 := t + ⟨δ / 2, by positivity⟩
  have htu : t < u := lt_add_of_pos_right t (by exact_mod_cast half_pos hδ_pos)
  have hdist : dist u t < δ := by
    rw [NNReal.dist_eq]
    have hsub : (u : ℝ) - (t : ℝ) = δ / 2 := by
      change ((t : ℝ) + δ / 2) - (t : ℝ) = δ / 2
      ring
    rw [hsub, abs_of_pos (half_pos hδ_pos)]
    exact half_lt_self hδ_pos
  have hr_dist : dist (processRange X u ω) (processRange X t ω) < ε := hδ_ball hdist
  have hu_le_a : processRange X u ω ≤ a := by
    rw [Real.dist_eq] at hr_dist
    have h1 := (abs_lt.mp hr_dist).2
    dsimp [ε] at h1
    linarith
  have h_le : (u : ℝ≥0∞) ≤ firstRangeTime X a ω :=
    le_firstRangeTime_of_processRange_le (bddAbove_bddBelow_nnIcc_of_continuous hcont u) hu_le_a
  exact (ENNReal.coe_lt_coe.mpr htu).trans_le h_le

/-- Exact equivalence for continuous sample paths at positive times `0 < t`:
`firstRangeTime X a ω < (t : ℝ≥0∞) ↔ a < processRange X t ω`. -/
theorem firstRangeTime_lt_iff_lt_processRange_of_pos {X : ℝ≥0 → Ω → ℝ} {t : ℝ≥0} {a : ℝ} {ω : Ω}
    (ht : 0 < t) (hcont : Continuous (fun s ↦ X s ω)) :
    firstRangeTime X a ω < (t : ℝ≥0∞) ↔ a < processRange X t ω := by
  constructor
  · exact lt_processRange_of_firstRangeTime_lt_of_continuous hcont
  · intro ha
    have hr_cont : Continuous (fun s ↦ processRange X s ω) := continuous_processRange hcont
    let ε : ℝ := (processRange X t ω - a) / 2
    have hε : 0 < ε := by dsimp [ε]; linarith
    obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.continuousAt_iff.mp (hr_cont.continuousAt (x := t)) ε hε
    let d : ℝ := min ((t : ℝ) / 2) (δ / 2)
    have hd_pos : 0 < d := lt_min (half_pos (NNReal.coe_pos.mpr ht)) (half_pos hδ_pos)
    have hd_lt_t : d < (t : ℝ) := (min_le_left _ _).trans_lt (half_lt_self (NNReal.coe_pos.mpr ht))
    let s : ℝ≥0 := ⟨(t : ℝ) - d, sub_nonneg.mpr hd_lt_t.le⟩
    have hst : s < t := NNReal.coe_lt_coe.mp (sub_lt_self (t : ℝ) hd_pos)
    have hdist : dist s t < δ := by
      rw [NNReal.dist_eq]
      have hsub : (s : ℝ) - (t : ℝ) = -d := by
        change ((t : ℝ) - d) - (t : ℝ) = -d
        ring
      rw [hsub, abs_neg, abs_of_pos hd_pos]
      exact (min_le_right _ _).trans_lt (half_lt_self hδ_pos)
    have hr_dist : dist (processRange X s ω) (processRange X t ω) < ε := hδ_ball hdist
    have hs_gt_a : a < processRange X s ω := by
      rw [Real.dist_eq] at hr_dist
      have h1 := (abs_lt.mp hr_dist).1
      dsimp [ε] at h1
      linarith
    exact (firstRangeTime_le_of_lt_processRange hs_gt_a).trans_lt (ENNReal.coe_lt_coe.mpr hst)

end ProcessRangeAndFirstRangeTime

section Line149ErratumCounterexamples

private lemma processRange_linear_unit (t : ℝ≥0) :
    processRange (fun s (_ : Unit) ↦ (s : ℝ)) t () = (t : ℝ) := by
  rw [processRange_apply, nnRange_def]
  have him : (fun s : ℝ≥0 ↦ (s : ℝ)) '' Icc 0 t = Icc (0 : ℝ) (t : ℝ) := by
    ext y
    constructor
    · rintro ⟨s, ⟨hs0, hst⟩, rfl⟩
      exact ⟨s.coe_nonneg, NNReal.coe_le_coe.mpr hst⟩
    · rintro ⟨hy0, hyt⟩
      exact ⟨⟨y, hy0⟩, ⟨bot_le, NNReal.coe_le_coe.mp hyt⟩, rfl⟩
  rw [him, csSup_Icc (NNReal.coe_nonneg t), csInf_Icc (NNReal.coe_nonneg t), sub_zero]

private lemma firstRangeTime_linear_unit {a : ℝ} (ha : 0 ≤ a) :
    firstRangeTime (fun s (_ : Unit) ↦ (s : ℝ)) a () = ENNReal.ofReal a := by
  rw [firstRangeTime_eq_rightGenInv, rightGenInv_apply]
  have hset : ((fun x : ℝ≥0 ↦ (x : ℝ≥0∞)) ''
      {x : ℝ≥0 | a < processRange (fun s (_ : Unit) ↦ (s : ℝ)) (x : ℝ).toNNReal ()}) =
      Ioi (ENNReal.ofReal a) \ {⊤} := by
    ext z
    constructor
    · rintro ⟨x, hx, rfl⟩
      rw [mem_ofPred_eq, Real.toNNReal_coe, processRange_linear_unit] at hx
      refine ⟨?_, ENNReal.coe_ne_top⟩
      simpa only [mem_Ioi, ← ENNReal.ofReal_coe_nnreal] using
        (ENNReal.ofReal_lt_ofReal_iff (ha.trans_lt hx)).mpr hx
    · rintro ⟨hz_gt, hz_top⟩
      lift z to ℝ≥0 using hz_top
      refine ⟨z, ?_, rfl⟩
      rw [mem_ofPred_eq, Real.toNNReal_coe, processRange_linear_unit]
      rw [mem_Ioi, ← ENNReal.ofReal_coe_nnreal] at hz_gt
      have hpos : 0 < (z : ℝ) := by
        by_contra hle
        push Not at hle
        have hz0 : z = 0 := NNReal.coe_injective (le_antisymm hle z.coe_nonneg)
        rw [hz0, NNReal.coe_zero, ENNReal.ofReal_zero] at hz_gt
        exact not_lt_of_ge zero_le hz_gt
      exact (ENNReal.ofReal_lt_ofReal_iff hpos).mp hz_gt
  rw [hset]
  refine le_antisymm ?_ ?_
  · refine le_of_forall_gt_imp_ge_of_dense fun b hb ↦ ?_
    rcases eq_or_ne b ⊤ with rfl | hb_top
    · exact le_top
    refine sInf_le ⟨hb, hb_top⟩
  · refine le_sInf ?_
    rintro z ⟨hz, _⟩
    exact hz.le

/-- Deterministic continuous counterexample to both directions of the equivalence
`processRange X t ω < a ↔ firstRangeTime X a ω < t` using `X s () = (s : ℝ)`:
- at `t = 1, a = 2`, `processRange X 1 () = 1 < 2` holds while `firstRangeTime X 2 () = 2` is
  not `< 1`;
- at `t = 2, a = 1`, `firstRangeTime X 1 () = 1 < 2` holds while `processRange X 2 () = 2` is
  not `< 1`;
- at `t = 1, a = 1`, `firstRangeTime X 1 () = 1 ≤ 1` holds while `processRange X 1 () = 1` is
  not `< 1`. -/
theorem counterexample_firstRangeTime_linear_path :
    let X : ℝ≥0 → Unit → ℝ := fun s _ ↦ (s : ℝ)
    Continuous (fun s ↦ X s ()) ∧
      (processRange X 1 () < 2 ∧ ¬ firstRangeTime X 2 () < (1 : ℝ≥0∞)) ∧
      (firstRangeTime X 1 () < (2 : ℝ≥0∞) ∧ ¬ processRange X 2 () < 1) ∧
      (firstRangeTime X 1 () ≤ (1 : ℝ≥0∞) ∧ ¬ processRange X 1 () < 1) := by
  intro X
  have h1 : processRange X 1 () = 1 := by
    simpa [X] using processRange_linear_unit 1
  have h2 : processRange X 2 () = 2 := by
    simpa [X] using processRange_linear_unit 2
  have hf1 : firstRangeTime X 1 () = 1 := by
    simpa [X] using firstRangeTime_linear_unit (a := 1) zero_le_one
  have hf2 : firstRangeTime X 2 () = 2 := by
    simpa [X] using firstRangeTime_linear_unit (a := 2) (by norm_num)
  refine ⟨NNReal.continuous_coe, ?_, ?_, ?_⟩
  · refine ⟨by rw [h1]; norm_num, ?_⟩
    rw [hf2]
    norm_num
  · refine ⟨by rw [hf1]; norm_num, ?_⟩
    rw [h2]
    norm_num
  · refine ⟨by rw [hf1], ?_⟩
    rw [h1]
    norm_num

/-- Counterexample on canonical Wiener space (`gluedWienerProcess` with drift `η`) falsifying the
forward implication `processRange V t ω < a → firstRangeTime V a ω < t` for every sample path `ω`,
both at `t = 0, a = 1` and at every `t : ℝ≥0` with `a = processRange V t ω + 1`. -/
theorem counterexample_firstRangeTime_driftedBrownian (η : ℝ) (ω : ℕ → C(unitInterval, ℝ)) :
    let V := driftedBrownian η 1 gluedWienerProcess
    Continuous (fun s ↦ V s ω) ∧
      (processRange V 0 ω < 1 ∧ ¬ firstRangeTime V 1 ω < (0 : ℝ≥0∞)) ∧
      ∀ t : ℝ≥0,
        processRange V t ω < processRange V t ω + 1 ∧
          ¬ firstRangeTime V (processRange V t ω + 1) ω < (t : ℝ≥0∞) := by
  intro V
  have hcont : Continuous (fun s ↦ V s ω) :=
    continuous_driftedBrownian η 1 (continuous_gluedWienerProcess ω)
  refine ⟨hcont, ⟨?_, not_lt_bot⟩, fun t ↦ ⟨lt_add_one _, ?_⟩⟩
  · rw [processRange_zero]
    exact zero_lt_one
  · exact (lt_firstRangeTime_of_processRange_lt hcont (lt_add_one _)).not_gt

end Line149ErratumCounterexamples

section BrownianRangeAndFirstRangeTime

private lemma tendsto_processRange_toNNReal_iff {Ω : Type*} {X : ℝ≥0 → Ω → ℝ} {ω : Ω} {L : ℝ} :
    Tendsto (fun t : ℝ≥0 ↦ processRange X t ω / (t : ℝ)) atTop (𝓝 L) ↔
      Tendsto (fun t : ℝ ↦ processRange X t.toNNReal ω / t) atTop (𝓝 L) := by
  constructor
  · intro h
    refine (h.comp (Real.tendsto_toNNReal_atTop_iff.mpr tendsto_id)).congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    simp [Function.comp_apply, Real.coe_toNNReal t ht.le]
  · intro h
    refine (h.comp (NNReal.tendsto_coe_atTop.mpr tendsto_id)).congr ?_
    intro t
    simp [Function.comp_apply]

/-- Pathwise deterministic range limit for a locally bounded process path `X · ω`:
`X t ω / t → η` implies `processRange X t ω / t → |η|`. -/
theorem tendsto_processRange_div_of_tendsto {Ω : Type*} {X : ℝ≥0 → Ω → ℝ} {ω : Ω} {η : ℝ}
    (hbdd : ∀ T : ℝ≥0,
      BddAbove ((fun s ↦ X s ω) '' Icc 0 T) ∧ BddBelow ((fun s ↦ X s ω) '' Icc 0 T))
    (htend : Tendsto (fun t : ℝ≥0 ↦ X t ω / (t : ℝ)) atTop (𝓝 η)) :
    Tendsto (fun t : ℝ≥0 ↦ processRange X t ω / (t : ℝ)) atTop (𝓝 |η|) := by
  simpa only [processRange_def] using tendsto_nnRange_div_id_of_tendsto hbdd htend

/-- Pathwise bidirectional equivalence between the scaled range limit `processRange X t ω / t → |η|`
and the scaled first range time limit `(firstRangeTime X a ω).toReal / a → |η|⁻¹` for `η ≠ 0`. -/
theorem tendsto_processRange_div_iff_tendsto_firstRangeTime_div {Ω : Type*}
    {X : ℝ≥0 → Ω → ℝ} {ω : Ω} {η : ℝ} (hη : η ≠ 0)
    (hbdd : ∀ T : ℝ≥0,
      BddAbove ((fun s ↦ X s ω) '' Icc 0 T) ∧ BddBelow ((fun s ↦ X s ω) '' Icc 0 T)) :
    Tendsto (fun t : ℝ≥0 ↦ processRange X t ω / (t : ℝ)) atTop (𝓝 |η|) ↔
      (∀ a : ℝ, firstRangeTime X a ω < ⊤) ∧
        Tendsto (fun a : ℝ ↦ (firstRangeTime X a ω).toReal / a) atTop (𝓝 |η|⁻¹) := by
  have hmono : MonotoneOn (fun t : ℝ ↦ processRange X t.toNNReal ω) (Ici 0) :=
    fun s hs t ht hst ↦
      monotone_processRange hbdd (Real.toNNReal_le_toNNReal hst)
  have hpos : 0 < |η| := abs_pos.mpr hη
  rw [tendsto_processRange_toNNReal_iff]
  constructor
  · intro h
    simpa only [firstRangeTime_eq_rightGenInv] using
      tendsto_rightGenInv_div_of_tendsto hmono hpos h
  · rintro ⟨hfin, hlim⟩
    have hconv := tendsto_div_of_tendsto_rightGenInv_div hmono
      (by simpa only [firstRangeTime_eq_rightGenInv] using hfin)
      (inv_pos.mpr hpos)
      (by simpa only [firstRangeTime_eq_rightGenInv] using hlim)
    simpa only [inv_inv] using hconv

/-- Pathwise bidirectional equivalence in the zero-limit case (`ℝ≥0∞` ratio):
`processRange X t ω / t → 0` iff `firstRangeTime X a ω / ENNReal.ofReal a → ⊤`. -/
theorem tendsto_processRange_div_zero_iff_tendsto_firstRangeTime_div_nhds_top {Ω : Type*}
    {X : ℝ≥0 → Ω → ℝ} {ω : Ω}
    (hbdd : ∀ T : ℝ≥0,
      BddAbove ((fun s ↦ X s ω) '' Icc 0 T) ∧ BddBelow ((fun s ↦ X s ω) '' Icc 0 T)) :
    Tendsto (fun t : ℝ≥0 ↦ processRange X t ω / (t : ℝ)) atTop (𝓝 0) ↔
      Tendsto (fun a : ℝ ↦ firstRangeTime X a ω / ENNReal.ofReal a) atTop (𝓝 ⊤) := by
  have hmono : MonotoneOn (fun t : ℝ ↦ processRange X t.toNNReal ω) (Ici 0) :=
    fun s hs t ht hst ↦
      monotone_processRange hbdd (Real.toNNReal_le_toNNReal hst)
  rw [tendsto_processRange_toNNReal_iff]
  constructor
  · intro h
    simpa only [firstRangeTime_eq_rightGenInv] using
      tendsto_rightGenInv_div_atTop_of_tendsto_zero hmono h
  · intro h
    exact tendsto_div_zero_of_tendsto_rightGenInv_div_nhds_top hmono
      (by simpa only [firstRangeTime_eq_rightGenInv] using h)

/-- Pathwise bidirectional equivalence in the zero-limit case (`toReal` ratio) when every
threshold `a` has finite first range time. -/
theorem tendsto_processRange_div_zero_iff_tendsto_firstRangeTime_toReal_div_atTop {Ω : Type*}
    {X : ℝ≥0 → Ω → ℝ} {ω : Ω}
    (hbdd : ∀ T : ℝ≥0,
      BddAbove ((fun s ↦ X s ω) '' Icc 0 T) ∧ BddBelow ((fun s ↦ X s ω) '' Icc 0 T))
    (hfin : ∀ a : ℝ, firstRangeTime X a ω < ⊤) :
    Tendsto (fun t : ℝ≥0 ↦ processRange X t ω / (t : ℝ)) atTop (𝓝 0) ↔
      Tendsto (fun a : ℝ ↦ (firstRangeTime X a ω).toReal / a) atTop atTop := by
  have hmono : MonotoneOn (fun t : ℝ ↦ processRange X t.toNNReal ω) (Ici 0) :=
    fun s hs t ht hst ↦
      monotone_processRange hbdd (Real.toNNReal_le_toNNReal hst)
  rw [tendsto_processRange_toNNReal_iff]
  constructor
  · intro h
    have hunbdd : ∀ y : ℝ, ∃ x : ℝ≥0, y < processRange X (x : ℝ).toNNReal ω := fun y ↦ by
      obtain ⟨x, hx⟩ := (firstRangeTime_lt_top_iff X y ω).mp (hfin y)
      exact ⟨x, by simpa only [Real.toNNReal_coe] using hx⟩
    simpa only [firstRangeTime_eq_rightGenInv] using
      tendsto_rightGenInv_toReal_div_atTop_of_tendsto_zero hmono h hunbdd
  · intro h
    exact tendsto_div_zero_of_tendsto_rightGenInv_toReal_div_atTop hmono
      (by simpa only [firstRangeTime_eq_rightGenInv] using hfin)
      (by simpa only [firstRangeTime_eq_rightGenInv] using h)

section BrownianApplications

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}

private lemma ae_tendsto_driftedBrownian_div (hB : IsBrownianReal B P)
    (hmeas : ∀ t, StronglyMeasurable (B t)) (η : ℝ) :
    ∀ᵐ ω ∂P, Tendsto (fun t : ℝ≥0 ↦ driftedBrownian η 1 B t ω / (t : ℝ)) atTop (𝓝 η) := by
  filter_upwards [hB.ae_tendsto_div_atTop_zero hmeas] with ω hω
  have hadd : Tendsto (fun t : ℝ≥0 ↦ η + B t ω / (t : ℝ)) atTop (𝓝 (η + 0)) :=
    tendsto_const_nhds.add hω
  rw [add_zero] at hadd
  refine hadd.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ≥0)] with t ht
  have ht_ne : (t : ℝ) ≠ 0 := (NNReal.coe_pos.mpr ht).ne'
  rw [driftedBrownian_apply, one_mul, add_div, mul_div_cancel_right₀ _ ht_ne]

/-- **Range asymptotics for drifted Brownian motion**: for any Brownian motion `B` with strongly
measurable coordinates and any real drift `η`, almost surely
`processRange (driftedBrownian η 1 B) t ω / t → |η|` as `t → ∞`. -/
theorem ae_tendsto_processRange_driftedBrownian_div (hB : IsBrownianReal B P)
    (hmeas : ∀ t, StronglyMeasurable (B t)) (η : ℝ) :
    ∀ᵐ ω ∂P,
      Tendsto (fun t : ℝ≥0 ↦ processRange (driftedBrownian η 1 B) t ω / (t : ℝ))
        atTop (𝓝 |η|) := by
  filter_upwards [hB.cont, ae_tendsto_driftedBrownian_div hB hmeas η] with ω hcont htend
  have hbdd := bddAbove_bddBelow_nnIcc_of_continuous (continuous_driftedBrownian η 1 hcont)
  exact tendsto_processRange_div_of_tendsto hbdd htend

/-- **Range asymptotics for standard Brownian motion**: almost surely
`processRange B t ω / t → 0` as `t → ∞`. -/
theorem ae_tendsto_processRange_brownian_div_zero (hB : IsBrownianReal B P)
    (hmeas : ∀ t, StronglyMeasurable (B t)) :
    ∀ᵐ ω ∂P, Tendsto (fun t : ℝ≥0 ↦ processRange B t ω / (t : ℝ)) atTop (𝓝 0) := by
  simpa only [driftedBrownian_zero_one, abs_zero] using
    ae_tendsto_processRange_driftedBrownian_div hB hmeas 0

private lemma gaussianReal_Icc_le (m : ℝ) {n : ℕ} (hn : 0 < n) :
    gaussianReal 0 (n : ℝ≥0) (Icc (-m) m) ≤
      ENNReal.ofReal ((2 * max m 0) * (√(2 * π * (n : ℝ)))⁻¹) := by
  have hn_ne : (n : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hM_nonneg : 0 ≤ max m 0 := le_max_right m 0
  have hsub : Icc (-m) m ⊆ Icc (-(max m 0)) (max m 0) :=
    Icc_subset_Icc (neg_le_neg (le_max_left m 0)) (le_max_left m 0)
  refine (measure_mono hsub).trans ?_
  rw [gaussianReal_apply_eq_integral 0 hn_ne (Icc (-(max m 0)) (max m 0))]
  refine ENNReal.ofReal_le_ofReal ?_
  let M : ℝ := max m 0
  have hbound : ∀ x ∈ Icc (-M) M,
      gaussianPDFReal 0 (n : ℝ≥0) x ≤ (√(2 * π * (n : ℝ)))⁻¹ := by
    intro x _
    rw [gaussianPDFReal_def]
    simp only [sub_zero, NNReal.coe_natCast]
    have hle1 : rexp (-x ^ 2 / (2 * (n : ℝ))) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg x)) (by positivity)
    exact mul_le_of_le_one_right (by positivity) hle1
  have hint_const : IntegrableOn (fun _ : ℝ ↦ (√(2 * π * (n : ℝ)))⁻¹)
      (Icc (-M) M) volume :=
    integrableOn_const (by simp)
  have hint_pdf : IntegrableOn (gaussianPDFReal 0 (n : ℝ≥0)) (Icc (-M) M) volume :=
    (integrable_gaussianPDFReal 0 (n : ℝ≥0)).integrableOn
  calc ∫ x in Icc (-M) M, gaussianPDFReal 0 (n : ℝ≥0) x
      ≤ ∫ _ in Icc (-M) M, (√(2 * π * (n : ℝ)))⁻¹ :=
        setIntegral_mono_on hint_pdf hint_const measurableSet_Icc hbound
    _ = (volume.real (Icc (-M) M)) * (√(2 * π * (n : ℝ)))⁻¹ := by
        rw [setIntegral_const, smul_eq_mul]
    _ = (2 * M) * (√(2 * π * (n : ℝ)))⁻¹ := by
        rw [Real.volume_real_Icc_of_le (by linarith)]
        ring

/-- **Almost-sure finiteness of first range times for Brownian motion**: for any Brownian motion
`B` under `P`, almost surely `firstRangeTime B a ω < ⊤` simultaneously for every threshold
`a : ℝ`. -/
theorem ae_forall_firstRangeTime_lt_top_brownian (hB : IsBrownianReal B P) :
    ∀ᵐ ω ∂P, ∀ a : ℝ, firstRangeTime B a ω < ⊤ := by
  have hm_ae : ∀ m : ℕ, ∀ᵐ ω ∂P, firstRangeTime B (m : ℝ) ω < ⊤ := by
    intro m
    let S : Set Ω := {ω | Continuous (fun s ↦ B s ω) ∧ firstRangeTime B (m : ℝ) ω = ⊤}
    have hS_null : P S = 0 := by
      have hle_n : ∀ n : ℕ, 0 < n →
          P S ≤ ENNReal.ofReal ((2 * max (m : ℝ) 0) * (√(2 * π * (n : ℝ)))⁻¹) := by
        intro n hn
        have hsub : S ⊆ {ω | (B (n : ℝ≥0) - B 0) ω ∈ Icc (-(m : ℝ)) (m : ℝ)} := by
          intro ω ⟨hcont, htop⟩
          have hbdd := bddAbove_bddBelow_nnIcc_of_continuous hcont (n : ℝ≥0)
          have hle_r : |B (n : ℝ≥0) ω - B 0 ω| ≤ processRange B (n : ℝ≥0) ω :=
            abs_sub_zero_le_processRange hbdd
          have hr_le : processRange B (n : ℝ≥0) ω ≤ (m : ℝ) := by
            by_contra hlt
            push Not at hlt
            exact htop.not_lt ((firstRangeTime_lt_top_iff B (m : ℝ) ω).mpr ⟨(n : ℝ≥0), hlt⟩)
          exact abs_le.mp (hle_r.trans hr_le)
        have hlaw : HasLaw (B (n : ℝ≥0) - B 0) (gaussianReal 0 (n : ℝ≥0)) P := by
          simpa only [tsub_zero] using
            hB.toIsPreBrownianReal.hasLaw_sub_of_le (zero_le (a := (n : ℝ≥0)))
        have heq := hlaw.measure_eq (p := fun x ↦ x ∈ Icc (-(m : ℝ)) (m : ℝ)) measurableSet_Icc
        exact (measure_mono hsub).trans (heq ▸ gaussianReal_Icc_le (m : ℝ) hn)
      have htend_zero :
          Tendsto (fun n : ℕ ↦ ENNReal.ofReal ((2 * max (m : ℝ) 0) * (√(2 * π * (n : ℝ)))⁻¹))
            atTop (𝓝 0) := by
        rw [← ENNReal.ofReal_zero]
        refine ENNReal.tendsto_ofReal ?_
        have hsqrt : Tendsto (fun n : ℕ ↦ √(2 * π * (n : ℝ))) atTop atTop :=
          tendsto_sqrt_atTop.comp
            (tendsto_natCast_atTop_atTop.const_mul_atTop (by positivity))
        have hinv := tendsto_inv_atTop_zero.comp hsqrt
        simpa only [Function.comp_def, mul_zero] using hinv.const_mul (2 * max (m : ℝ) 0)
      have hle0 : P S ≤ 0 :=
        ge_of_tendsto htend_zero (eventually_atTop.mpr ⟨1, fun n hn ↦ hle_n n hn⟩)
      exact le_antisymm hle0 bot_le
    have hsub_null : {ω | ¬ firstRangeTime B (m : ℝ) ω < ⊤} ⊆
        {ω | ¬ Continuous (fun s ↦ B s ω)} ∪ S := by
      intro ω hω
      by_cases hc : Continuous (fun s ↦ B s ω)
      · exact Or.inr ⟨hc, top_le_iff.mp (not_lt.mp hω)⟩
      · exact Or.inl hc
    rw [ae_iff]
    refine measure_mono_null hsub_null (measure_union_null ?_ hS_null)
    exact ae_iff.mp hB.cont
  filter_upwards [ae_all_iff.mpr hm_ae] with ω hω a
  exact (monotone_firstRangeTime B ω (Nat.le_ceil a)).trans_lt (hω ⌈a⌉₊)

/-- **First-range-time asymptotics for drifted Brownian motion** (`η ≠ 0`): almost surely,
`firstRangeTime (driftedBrownian η 1 B) a ω < ⊤` for all `a` and
`(firstRangeTime (driftedBrownian η 1 B) a ω).toReal / a → |η|⁻¹`. -/
theorem ae_tendsto_firstRangeTime_driftedBrownian_div (hB : IsBrownianReal B P)
    (hmeas : ∀ t, StronglyMeasurable (B t)) {η : ℝ} (hη : η ≠ 0) :
    ∀ᵐ ω ∂P,
      (∀ a : ℝ, firstRangeTime (driftedBrownian η 1 B) a ω < ⊤) ∧
        Tendsto (fun a : ℝ ↦ (firstRangeTime (driftedBrownian η 1 B) a ω).toReal / a)
          atTop (𝓝 |η|⁻¹) := by
  filter_upwards [hB.cont, ae_tendsto_processRange_driftedBrownian_div hB hmeas η] with
    ω hcont hrange
  have hbdd := bddAbove_bddBelow_nnIcc_of_continuous (continuous_driftedBrownian η 1 hcont)
  exact (tendsto_processRange_div_iff_tendsto_firstRangeTime_div hη hbdd).mp hrange

/-- Positive-drift specialization (`0 < η`): almost surely,
`firstRangeTime (driftedBrownian η 1 B) a ω < ⊤` for all `a` and
`(firstRangeTime (driftedBrownian η 1 B) a ω).toReal / a → η⁻¹`. -/
theorem ae_tendsto_firstRangeTime_driftedBrownian_div_of_pos (hB : IsBrownianReal B P)
    (hmeas : ∀ t, StronglyMeasurable (B t)) {η : ℝ} (hη : 0 < η) :
    ∀ᵐ ω ∂P,
      (∀ a : ℝ, firstRangeTime (driftedBrownian η 1 B) a ω < ⊤) ∧
        Tendsto (fun a : ℝ ↦ (firstRangeTime (driftedBrownian η 1 B) a ω).toReal / a)
          atTop (𝓝 η⁻¹) := by
  simpa only [abs_of_pos hη] using
    ae_tendsto_firstRangeTime_driftedBrownian_div hB hmeas hη.ne'

/-- Extended-real first-range-time asymptotics for standard Brownian motion (`η = 0`):
almost surely `firstRangeTime B a ω / ENNReal.ofReal a → ⊤` in `ℝ≥0∞`. -/
theorem ae_tendsto_firstRangeTime_brownian_div_nhds_top (hB : IsBrownianReal B P)
    (hmeas : ∀ t, StronglyMeasurable (B t)) :
    ∀ᵐ ω ∂P,
      Tendsto (fun a : ℝ ↦ firstRangeTime B a ω / ENNReal.ofReal a) atTop (𝓝 ⊤) := by
  filter_upwards [hB.cont, ae_tendsto_processRange_brownian_div_zero hB hmeas] with
    ω hcont hrange
  have hbdd := bddAbove_bddBelow_nnIcc_of_continuous hcont
  exact (tendsto_processRange_div_zero_iff_tendsto_firstRangeTime_div_nhds_top hbdd).mp hrange

/-- Real-valued first-range-time asymptotics for standard Brownian motion (`η = 0`):
almost surely `firstRangeTime B a ω < ⊤` for all `a` and
`(firstRangeTime B a ω).toReal / a → +∞`. -/
theorem ae_tendsto_firstRangeTime_brownian_div_atTop (hB : IsBrownianReal B P)
    (hmeas : ∀ t, StronglyMeasurable (B t)) :
    ∀ᵐ ω ∂P,
      (∀ a : ℝ, firstRangeTime B a ω < ⊤) ∧
        Tendsto (fun a : ℝ ↦ (firstRangeTime B a ω).toReal / a) atTop atTop := by
  filter_upwards [hB.cont, ae_forall_firstRangeTime_lt_top_brownian hB,
    ae_tendsto_processRange_brownian_div_zero hB hmeas] with ω hcont hfin hrange
  have hbdd := bddAbove_bddBelow_nnIcc_of_continuous hcont
  exact ⟨hfin,
    (tendsto_processRange_div_zero_iff_tendsto_firstRangeTime_toReal_div_atTop hbdd hfin).mp
      hrange⟩

/-- Almost-sure positive-time counterexample on canonical Wiener space to the converse
implication `firstRangeTime V a ω < t → processRange V t ω < a` of the strict-duality claim. -/
theorem counterexample_firstRangeTime_driftedBrownian_rev (η a : ℝ) :
    let V := driftedBrownian η 1 gluedWienerProcess
    ∀ᵐ ω ∂stdWienerInfinitePi, ∃ t : ℝ≥0,
      0 < t ∧ firstRangeTime V a ω < (t : ℝ≥0∞) ∧ ¬ processRange V t ω < a := by
  intro V
  have hmeas : ∀ t, StronglyMeasurable (gluedWienerProcess t) :=
    fun t ↦ (measurable_gluedWienerProcess t).stronglyMeasurable
  have hfin_ae : ∀ᵐ ω ∂stdWienerInfinitePi, firstRangeTime V a ω < ⊤ := by
    rcases eq_or_ne η 0 with rfl | hη
    · have h0 := ae_forall_firstRangeTime_lt_top_brownian isBrownianReal_gluedWienerProcess
      filter_upwards [h0] with ω hω
      simpa only [V, driftedBrownian_zero_one] using hω a
    · have h1 := ae_tendsto_firstRangeTime_driftedBrownian_div
        isBrownianReal_gluedWienerProcess hmeas hη
      filter_upwards [h1] with ω hω
      exact hω.1 a
  filter_upwards [hfin_ae] with ω hfin
  let t : ℝ≥0 := (firstRangeTime V a ω).toNNReal + 1
  have ht_pos : 0 < t := add_pos_of_nonneg_of_pos bot_le zero_lt_one
  have ht_gt : firstRangeTime V a ω < (t : ℝ≥0∞) := by
    have hlt : (firstRangeTime V a ω).toNNReal < t := lt_add_one _
    have hcoe := ENNReal.coe_lt_coe.mpr hlt
    rwa [ENNReal.coe_toNNReal hfin.ne] at hcoe
  have hcont : Continuous (fun s ↦ V s ω) :=
    continuous_driftedBrownian η 1 (continuous_gluedWienerProcess ω)
  exact ⟨t, ht_pos, ht_gt,
    (lt_processRange_of_firstRangeTime_lt_of_continuous hcont ht_gt).not_gt⟩

end BrownianApplications

end BrownianRangeAndFirstRangeTime

section LpProcessNormAndBessel

variable {ι Ω : Type*} [Fintype ι]

/-- Multidimensional `ℓ^p` norm (for `1 ≤ p ≤ ∞`) or `p`-quasinorm (for `0 < p < 1`) of a
process `W : ι → ℝ≥0 → Ω → ℝ`:
`‖W_t(ω)‖_p = (∑ i, |W i t ω|^p)^{1/p}` for `p < ∞`, and `max_i |W i t ω|` for `p = ∞`. -/
noncomputable def lpProcessNorm (p : ℝ≥0∞) (W : ι → ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  if p = ⊤ then ((Finset.univ.sup fun i ↦ Real.nnabs (W i t ω) : ℝ≥0) : ℝ)
  else (∑ i : ι, |W i t ω| ^ p.toReal) ^ (1 / p.toReal)

/-- Definitional unfolding of `lpProcessNorm`. -/
theorem lpProcessNorm_def (p : ℝ≥0∞) (W : ι → ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) :
    lpProcessNorm p W t ω =
      if p = ⊤ then ((Finset.univ.sup fun i ↦ Real.nnabs (W i t ω) : ℝ≥0) : ℝ)
      else (∑ i : ι, |W i t ω| ^ p.toReal) ^ (1 / p.toReal) :=
  rfl

/-- Evaluation of `lpProcessNorm` at `p = ⊤`. -/
@[simp, grind =]
theorem lpProcessNorm_top (W : ι → ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) :
    lpProcessNorm ⊤ W t ω = ((Finset.univ.sup fun i ↦ Real.nnabs (W i t ω) : ℝ≥0) : ℝ) := by
  simp [lpProcessNorm_def]

/-- Evaluation of `lpProcessNorm` for finite `p < ⊤`. -/
theorem lpProcessNorm_of_lt_top {p : ℝ≥0∞} (hp : p < ⊤) (W : ι → ℝ≥0 → Ω → ℝ)
    (t : ℝ≥0) (ω : Ω) :
    lpProcessNorm p W t ω = (∑ i : ι, |W i t ω| ^ p.toReal) ^ (1 / p.toReal) := by
  simp [lpProcessNorm_def, hp.ne]

/-- Nonnegativity of `lpProcessNorm`. -/
theorem lpProcessNorm_nonneg (p : ℝ≥0∞) (W : ι → ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) :
    0 ≤ lpProcessNorm p W t ω := by
  by_cases hp : p = ⊤
  · subst hp
    rw [lpProcessNorm_top]
    exact NNReal.coe_nonneg _
  · rw [lpProcessNorm_of_lt_top (lt_top_iff_ne_top.mpr hp)]
    exact Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _) _

/-- At `p = 2`, `lpProcessNorm 2 W` equals the Bessel process `besselProcess 0 W` started at the
origin. -/
theorem lpProcessNorm_two_eq_besselProcess (W : ι → ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) :
    lpProcessNorm 2 W t ω = besselProcess 0 W t ω := by
  rw [lpProcessNorm_of_lt_top (by simp), besselProcess_apply, squaredBesselProcess_apply]
  have h2 : (2 : ℝ≥0∞).toReal = 2 := rfl
  rw [h2, Real.sqrt_eq_rpow]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [PiLp.zero_apply, zero_add, Real.rpow_two, sq_abs]

/-- Sample-path continuity of `t ↦ lpProcessNorm p W t ω` for `0 < p` when all coordinates are
continuous. -/
theorem continuous_lpProcessNorm {p : ℝ≥0∞} (hp : 0 < p) {W : ι → ℝ≥0 → Ω → ℝ} {ω : Ω}
    (hcont : ∀ i : ι, Continuous (fun t ↦ W i t ω)) :
    Continuous (fun t ↦ lpProcessNorm p W t ω) := by
  by_cases htop : p = ⊤
  · subst htop
    simp_rw [lpProcessNorm_top]
    refine NNReal.continuous_coe.comp ?_
    refine Continuous.finset_sup_apply fun i _ ↦ ?_
    refine (continuous_real_toNNReal.comp (hcont i).abs).congr fun t ↦ ?_
    exact NNReal.eq (by simp [Real.coe_nnabs])
  · have hlt : p < ⊤ := lt_top_iff_ne_top.mpr htop
    simp_rw [lpProcessNorm_of_lt_top hlt]
    have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp.ne' htop
    refine Continuous.rpow_const ?_ (fun _ ↦ Or.inr (by positivity))
    refine continuous_finsetSum Finset.univ fun i _ ↦ ?_
    exact (hcont i).abs.rpow_const (fun _ ↦ Or.inr hp_pos.le)

/-- **Multidimensional Brownian `ℓ^p`-norm range limit**: for any `ι`-dimensional independent
Brownian motion `W` (`[Fintype ι]`) with strongly measurable coordinates and any `0 < p ≤ ∞`,
almost surely `processRange (lpProcessNorm p W) t ω / t → 0` as `t → ∞`. -/
theorem ae_tendsto_processRange_lpProcessNorm_div_zero {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {W : ι → ℝ≥0 → Ω → ℝ} (hW : IsIndepBrownian W P)
    (hmeas : ∀ i t, StronglyMeasurable (W i t)) {p : ℝ≥0∞} (hp : 0 < p) :
    ∀ᵐ ω ∂P, Tendsto (fun t : ℝ≥0 ↦ processRange (lpProcessNorm p W) t ω / (t : ℝ))
      atTop (𝓝 0) := by
  have hcont_all : ∀ᵐ ω ∂P, ∀ i : ι, Continuous (fun t ↦ W i t ω) :=
    ae_all_iff.mpr fun i ↦ (hW.coord_isBrownianReal i).cont
  have hslln_all : ∀ᵐ ω ∂P, ∀ i : ι, Tendsto (fun t : ℝ≥0 ↦ W i t ω / (t : ℝ)) atTop (𝓝 0) :=
    ae_all_iff.mpr fun i ↦ (hW.coord_isBrownianReal i).ae_tendsto_div_atTop_zero (hmeas i)
  filter_upwards [hcont_all, hslln_all] with ω hcont hslln
  have hcont_norm : Continuous (fun t ↦ lpProcessNorm p W t ω) :=
    continuous_lpProcessNorm hp hcont
  have hbdd := bddAbove_bddBelow_nnIcc_of_continuous hcont_norm
  have habs_tend : ∀ i : ι,
      Tendsto (fun t : ℝ≥0 ↦ |W i t ω| / (t : ℝ)) atTop (𝓝 0) := fun i ↦ by
    have h0 := (hslln i).abs
    rw [abs_zero] at h0
    refine h0.congr ?_
    intro t
    rw [abs_div, abs_of_nonneg t.coe_nonneg]
  have hnorm_tend : Tendsto (fun t : ℝ≥0 ↦ lpProcessNorm p W t ω / (t : ℝ)) atTop (𝓝 0) := by
    by_cases htop : p = ⊤
    · subst htop
      have hsum_tend : Tendsto (fun t : ℝ≥0 ↦ ∑ i : ι, |W i t ω| / (t : ℝ)) atTop (𝓝 0) := by
        simpa using tendsto_finsetSum Finset.univ fun i _ ↦ habs_tend i
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum_tend ?_ ?_
      · filter_upwards with t
        exact div_nonneg (lpProcessNorm_nonneg ⊤ W t ω) t.coe_nonneg
      · filter_upwards with t
        rw [lpProcessNorm_top, ← Finset.sum_div]
        refine div_le_div_of_nonneg_right ?_ t.coe_nonneg
        have hsup_le : (Finset.univ.sup fun i : ι ↦ Real.nnabs (W i t ω)) ≤
            ∑ i : ι, Real.nnabs (W i t ω) :=
          Finset.sup_le fun i _ ↦
            Finset.single_le_sum (f := fun j : ι ↦ Real.nnabs (W j t ω))
              (fun _ _ ↦ zero_le) (Finset.mem_univ i)
        simpa using NNReal.coe_le_coe.mpr hsup_le
    · have hlt : p < ⊤ := lt_top_iff_ne_top.mpr htop
      have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp.ne' htop
      have hinv_pos : 0 < 1 / p.toReal := one_div_pos.mpr hp_pos
      have hsum_tend :
          Tendsto (fun t : ℝ≥0 ↦
            (∑ i : ι, (|W i t ω| / (t : ℝ)) ^ p.toReal) ^ (1 / p.toReal)) atTop (𝓝 0) := by
        have hterm : ∀ i : ι,
            Tendsto (fun t : ℝ≥0 ↦ (|W i t ω| / (t : ℝ)) ^ p.toReal) atTop (𝓝 0) := fun i ↦ by
          have hc : Continuous (fun x : ℝ ↦ x ^ p.toReal) :=
            continuous_id.rpow_const (fun _ ↦ Or.inr hp_pos.le)
          simpa only [Function.comp_def, Real.zero_rpow hp_pos.ne'] using
            (hc.tendsto 0).comp (habs_tend i)
        have hsum := tendsto_finsetSum Finset.univ fun i _ ↦ hterm i
        simp only [Finset.sum_const_zero] at hsum
        have hc2 : Continuous (fun x : ℝ ↦ x ^ (1 / p.toReal)) :=
          continuous_id.rpow_const (fun _ ↦ Or.inr hinv_pos.le)
        simpa only [Function.comp_def, Real.zero_rpow hinv_pos.ne'] using
          (hc2.tendsto 0).comp hsum
      refine hsum_tend.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ≥0)] with t ht
      have ht_pos : (0 : ℝ) < t := NNReal.coe_pos.mpr ht
      rw [lpProcessNorm_of_lt_top hlt]
      have hdiv_rpow : (∑ i : ι, |W i t ω| ^ p.toReal) ^ (1 / p.toReal) / (t : ℝ) =
          ((∑ i : ι, |W i t ω| ^ p.toReal) / (t : ℝ) ^ p.toReal) ^ (1 / p.toReal) := by
        have ht_eq : (t : ℝ) = ((t : ℝ) ^ p.toReal) ^ (1 / p.toReal) := by
          rw [← Real.rpow_mul ht_pos.le, mul_one_div_cancel hp_pos.ne', Real.rpow_one]
        conv_lhs => rw [ht_eq]
        rw [← Real.div_rpow (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
          (Real.rpow_nonneg ht_pos.le _)]
      rw [hdiv_rpow]
      congr 1
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      exact Real.div_rpow (abs_nonneg _) ht_pos.le p.toReal
  simpa only [abs_zero] using tendsto_processRange_div_of_tendsto hbdd hnorm_tend

/-- **Bessel process range limit**: for any `ι`-dimensional independent Brownian motion `W`
(`Fintype ι`) with strongly measurable coordinates, almost surely
`processRange (besselProcess 0 W) t ω / t → 0` as `t → ∞`. -/
theorem ae_tendsto_processRange_besselProcess_div_zero {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {W : ι → ℝ≥0 → Ω → ℝ} (hW : IsIndepBrownian W P)
    (hmeas : ∀ i t, StronglyMeasurable (W i t)) :
    ∀ᵐ ω ∂P, Tendsto (fun t : ℝ≥0 ↦ processRange (besselProcess 0 W) t ω / (t : ℝ))
      atTop (𝓝 0) := by
  have h2 : (0 : ℝ≥0∞) < 2 := by norm_num
  have heq : lpProcessNorm 2 W = besselProcess 0 W := by
    ext t ω
    exact lpProcessNorm_two_eq_besselProcess W t ω
  simpa only [heq] using ae_tendsto_processRange_lpProcessNorm_div_zero hW hmeas h2

/-- **Bessel process range limit from an arbitrary starting point `x`**: almost surely
`processRange (besselProcess x W) t ω / t → 0` as `t → ∞`. -/
theorem ae_tendsto_processRange_besselProcess_div_zero_of_start {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {W : ι → ℝ≥0 → Ω → ℝ} (hW : IsIndepBrownian W P)
    (hmeas : ∀ i t, StronglyMeasurable (W i t)) (x : EuclideanSpace ℝ ι) :
    ∀ᵐ ω ∂P, Tendsto (fun t : ℝ≥0 ↦ processRange (besselProcess x W) t ω / (t : ℝ))
      atTop (𝓝 0) := by
  have hcont_all : ∀ᵐ ω ∂P, ∀ i : ι, Continuous (fun t ↦ W i t ω) :=
    ae_all_iff.mpr fun i ↦ (hW.coord_isBrownianReal i).cont
  have hslln_all : ∀ᵐ ω ∂P, ∀ i : ι, Tendsto (fun t : ℝ≥0 ↦ W i t ω / (t : ℝ)) atTop (𝓝 0) :=
    ae_all_iff.mpr fun i ↦ (hW.coord_isBrownianReal i).ae_tendsto_div_atTop_zero (hmeas i)
  filter_upwards [hcont_all, hslln_all] with ω hcont hslln
  have hcont_sq : Continuous (fun t ↦ squaredBesselProcess x W t ω) := by
    simp_rw [squaredBesselProcess_apply]
    exact continuous_finsetSum Finset.univ fun i _ ↦ (continuous_const.add (hcont i)).pow 2
  have hcont_bes : Continuous (fun t ↦ besselProcess x W t ω) := by
    simp_rw [besselProcess_apply]
    exact hcont_sq.sqrt
  have hbdd := bddAbove_bddBelow_nnIcc_of_continuous hcont_bes
  have hb0_tend : Tendsto (fun t : ℝ≥0 ↦ besselProcess 0 W t ω / (t : ℝ)) atTop (𝓝 0) := by
    have hsum : Tendsto (fun t : ℝ≥0 ↦ ∑ i : ι, (W i t ω / (t : ℝ)) ^ 2) atTop (𝓝 0) := by
      have hterm : ∀ i : ι, Tendsto (fun t : ℝ≥0 ↦ (W i t ω / (t : ℝ)) ^ 2) atTop (𝓝 0) :=
        fun i ↦ by simpa only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] using
          (hslln i).pow 2
      have h0 := tendsto_finsetSum Finset.univ fun i _ ↦ hterm i
      simpa only [Finset.sum_const_zero] using h0
    have hsqrt : Tendsto (fun t : ℝ≥0 ↦ √(∑ i : ι, (W i t ω / (t : ℝ)) ^ 2)) atTop (𝓝 0) := by
      simpa only [sqrt_zero] using hsum.sqrt
    refine hsqrt.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ≥0)] with t ht
    have ht_pos : (0 : ℝ) < t := NNReal.coe_pos.mpr ht
    rw [besselProcess_apply, squaredBesselProcess_apply]
    simp_rw [PiLp.zero_apply, zero_add, div_pow, ← Finset.sum_div]
    rw [Real.sqrt_div (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _), Real.sqrt_sq ht_pos.le]
  have hupper : Tendsto (fun t : ℝ≥0 ↦ ‖x‖ / (t : ℝ) + besselProcess 0 W t ω / (t : ℝ))
      atTop (𝓝 0) := by
    have hconst : Tendsto (fun t : ℝ≥0 ↦ ‖x‖ / (t : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (NNReal.tendsto_coe_atTop.mpr tendsto_id)
    simpa only [add_zero] using hconst.add hb0_tend
  have hbes_tend : Tendsto (fun t : ℝ≥0 ↦ besselProcess x W t ω / (t : ℝ)) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
    · filter_upwards with t
      exact div_nonneg (besselProcess_nonneg x W t ω) t.coe_nonneg
    · filter_upwards with t
      rw [← add_div]
      refine div_le_div_of_nonneg_right ?_ t.coe_nonneg
      rw [← norm_euclideanDisplacedProcess, ← norm_euclideanDisplacedProcess]
      have hadd : euclideanDisplacedProcess x W t ω = x + euclideanDisplacedProcess 0 W t ω := by
        ext i
        simp [euclideanDisplacedProcess_apply]
      rw [hadd]
      exact norm_add_le x (euclideanDisplacedProcess 0 W t ω)
  simpa only [abs_zero] using tendsto_processRange_div_of_tendsto hbdd hbes_tend

end LpProcessNormAndBessel

section RunningMaxAndSupremum

variable {Ω : Type*}

/-- Identification of `processRunningMax` with `nnRunningSup`. -/
theorem processRunningMax_eq_nnRunningSup (X : ℝ≥0 → Ω → ℝ) (T : ℝ≥0) (ω : Ω) :
    processRunningMax X T ω = nnRunningSup (fun t ↦ X t ω) T := by
  rw [processRunningMax_def, nnRunningSup_def]

section BrownianRunningMax

variable [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}

/-- **Drifted Brownian running-maximum asymptotics for nonnegative drift (`0 ≤ η`)**:
almost surely `processRunningMax (driftedBrownian η 1 B) t ω / t → η` and
`processRange (processRunningMax (driftedBrownian η 1 B)) t ω / t → η`. -/
theorem ae_tendsto_processRunningMax_driftedBrownian_div_of_nonneg (hB : IsBrownianReal B P)
    (hmeas : ∀ t, StronglyMeasurable (B t)) {η : ℝ} (hη : 0 ≤ η) :
    ∀ᵐ ω ∂P,
      Tendsto (fun t : ℝ≥0 ↦ processRunningMax (driftedBrownian η 1 B) t ω / (t : ℝ))
          atTop (𝓝 η) ∧
        Tendsto
          (fun t : ℝ≥0 ↦ processRange (processRunningMax (driftedBrownian η 1 B)) t ω / (t : ℝ))
          atTop (𝓝 η) := by
  filter_upwards [hB.cont, ae_tendsto_driftedBrownian_div hB hmeas η] with ω hcont htend
  have hcont_V : Continuous (fun s ↦ driftedBrownian η 1 B s ω) :=
    continuous_driftedBrownian η 1 hcont
  have hbdd_above : ∀ T : ℝ≥0, BddAbove ((fun s ↦ driftedBrownian η 1 B s ω) '' Icc 0 T) :=
    fun T ↦ (bddAbove_bddBelow_nnIcc_of_continuous hcont_V T).1
  have hsup := tendsto_nnRunningSup_div_psi hbdd_above (fun _ _ h ↦ h)
    (fun _ ht ↦ NNReal.coe_pos.mpr ht) (NNReal.tendsto_coe_atTop.mpr tendsto_id) hη htend
  have hrange := tendsto_nnRange_nnRunningSup_div_psi hbdd_above (fun _ _ h ↦ h)
    (fun _ ht ↦ NNReal.coe_pos.mpr ht) (NNReal.tendsto_coe_atTop.mpr tendsto_id) hη htend
  refine ⟨hsup.congr fun t ↦ ?_, hrange.congr fun t ↦ ?_⟩
  · rw [processRunningMax_eq_nnRunningSup]
    rfl
  · rw [processRange_apply]
    congr 2

/-- **Drifted Brownian running-maximum ratio limit for positive drift (`0 < η`)**:
almost surely `processRunningMax (driftedBrownian η 1 B) t ω / driftedBrownian η 1 B t ω → 1`,
and both scaled running maximum and its range converge to `η`. -/
theorem ae_tendsto_processRunningMax_driftedBrownian_div_of_pos (hB : IsBrownianReal B P)
    (hmeas : ∀ t, StronglyMeasurable (B t)) {η : ℝ} (hη : 0 < η) :
    ∀ᵐ ω ∂P,
      Tendsto
          (fun t : ℝ≥0 ↦
            processRunningMax (driftedBrownian η 1 B) t ω / driftedBrownian η 1 B t ω)
          atTop (𝓝 1) ∧
        Tendsto (fun t : ℝ≥0 ↦ processRunningMax (driftedBrownian η 1 B) t ω / (t : ℝ))
          atTop (𝓝 η) ∧
        Tendsto
          (fun t : ℝ≥0 ↦ processRange (processRunningMax (driftedBrownian η 1 B)) t ω / (t : ℝ))
          atTop (𝓝 η) := by
  filter_upwards [hB.cont, ae_tendsto_driftedBrownian_div hB hmeas η,
    ae_tendsto_processRunningMax_driftedBrownian_div_of_nonneg hB hmeas hη.le] with
    ω hcont htend hmax
  have hcont_V : Continuous (fun s ↦ driftedBrownian η 1 B s ω) :=
    continuous_driftedBrownian η 1 hcont
  have hbdd_above : ∀ T : ℝ≥0, BddAbove ((fun s ↦ driftedBrownian η 1 B s ω) '' Icc 0 T) :=
    fun T ↦ (bddAbove_bddBelow_nnIcc_of_continuous hcont_V T).1
  have hself := tendsto_nnRunningSup_div_self hbdd_above (fun _ _ h ↦ h)
    (fun _ ht ↦ NNReal.coe_pos.mpr ht) (NNReal.tendsto_coe_atTop.mpr tendsto_id) hη htend
  exact ⟨by simpa only [processRunningMax_eq_nnRunningSup] using hself, hmax.1, hmax.2⟩

/-- **Drifted Brownian running-maximum asymptotics for negative drift (`η < 0`)**:
since `V_t / t → η < 0` and `V_0 = 0`, the running maximum stabilizes in finite time almost surely,
so both `processRunningMax (driftedBrownian η 1 B) t ω / t` and its scaled range converge to `0`. -/
theorem ae_tendsto_processRunningMax_driftedBrownian_div_of_neg (hB : IsBrownianReal B P)
    (hmeas : ∀ t, StronglyMeasurable (B t)) {η : ℝ} (hη : η < 0) :
    ∀ᵐ ω ∂P,
      Tendsto (fun t : ℝ≥0 ↦ processRunningMax (driftedBrownian η 1 B) t ω / (t : ℝ))
          atTop (𝓝 0) ∧
        Tendsto
          (fun t : ℝ≥0 ↦ processRange (processRunningMax (driftedBrownian η 1 B)) t ω / (t : ℝ))
          atTop (𝓝 0) := by
  filter_upwards [hB.cont, hB.eval_zero_ae_eq_zero,
    ae_tendsto_driftedBrownian_div hB hmeas η] with ω hcont h0 htend
  let V : ℝ≥0 → ℝ := fun s ↦ driftedBrownian η 1 B s ω
  have hcont_V : Continuous V := continuous_driftedBrownian η 1 hcont
  have hV0 : V 0 = 0 := by simp [V, driftedBrownian_apply, h0]
  have hev_neg : ∀ᶠ s : ℝ≥0 in atTop, V s < 0 := by
    have hlt : ∀ᶠ s : ℝ≥0 in atTop, V s / (s : ℝ) < η / 2 :=
      htend (Iio_mem_nhds (by linarith))
    filter_upwards [hlt, eventually_gt_atTop (0 : ℝ≥0)] with s hs_lt hs_pos
    have hcoe_pos : (0 : ℝ) < s := NNReal.coe_pos.mpr hs_pos
    have h1 : V s < (η / 2) * (s : ℝ) := (div_lt_iff₀ hcoe_pos).mp hs_lt
    have h2 : (η / 2) * (s : ℝ) < 0 :=
      mul_neg_of_neg_of_pos (div_neg_of_neg_of_pos hη two_pos) hcoe_pos
    exact h1.trans h2
  obtain ⟨T, hT⟩ := eventually_atTop.mp hev_neg
  have hstab : ∀ t : ℝ≥0, T ≤ t →
      processRunningMax (driftedBrownian η 1 B) t ω =
        processRunningMax (driftedBrownian η 1 B) T ω := by
    intro t ht
    have h0_le : 0 ≤ processRunningMax (driftedBrownian η 1 B) T ω := by
      rw [← hV0]
      exact le_processRunningMax_of_mem_Icc hcont_V ⟨le_rfl, bot_le⟩
    refine le_antisymm ?_ ?_
    · rw [processRunningMax_le_iff hcont_V t]
      intro s hs
      by_cases hsT : s ≤ T
      · exact le_processRunningMax_of_mem_Icc hcont_V ⟨hs.1, hsT⟩
      · push Not at hsT
        exact (hT s hsT.le).le.trans h0_le
    · rw [processRunningMax_le_iff hcont_V T]
      intro s hs
      exact le_processRunningMax_of_mem_Icc hcont_V ⟨hs.1, hs.2.trans ht⟩
  have hdiv_M : Tendsto (fun t : ℝ≥0 ↦ processRunningMax (driftedBrownian η 1 B) t ω / (t : ℝ))
      atTop (𝓝 0) := by
    have hconst : Tendsto (fun t : ℝ≥0 ↦
        processRunningMax (driftedBrownian η 1 B) T ω / (t : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (NNReal.tendsto_coe_atTop.mpr tendsto_id)
    refine hconst.congr' ?_
    filter_upwards [eventually_ge_atTop T] with t ht
    rw [hstab t ht]
  have hbdd_max : ∀ S : ℝ≥0,
      BddAbove ((fun s ↦ processRunningMax (driftedBrownian η 1 B) s ω) '' Icc 0 S) ∧
        BddBelow ((fun s ↦ processRunningMax (driftedBrownian η 1 B) s ω) '' Icc 0 S) := by
    intro S
    have hcont_max : Continuous (fun s ↦ processRunningMax (driftedBrownian η 1 B) s ω) := by
      simpa only [processRunningMax_eq_nnRunningSup] using continuous_nnRunningSup hcont_V
    exact bddAbove_bddBelow_nnIcc_of_continuous hcont_max S
  exact ⟨hdiv_M, by simpa only [abs_zero] using tendsto_processRange_div_of_tendsto hbdd_max hdiv_M⟩

/-- **Unified drifted Brownian running-maximum asymptotics** for arbitrary real drift `η`:
both `processRunningMax (driftedBrownian η 1 B) t ω / t` and its scaled range converge almost
surely to `max η 0`. -/
theorem ae_tendsto_processRunningMax_driftedBrownian_div (hB : IsBrownianReal B P)
    (hmeas : ∀ t, StronglyMeasurable (B t)) (η : ℝ) :
    ∀ᵐ ω ∂P,
      Tendsto (fun t : ℝ≥0 ↦ processRunningMax (driftedBrownian η 1 B) t ω / (t : ℝ))
          atTop (𝓝 (max η 0)) ∧
        Tendsto
          (fun t : ℝ≥0 ↦ processRange (processRunningMax (driftedBrownian η 1 B)) t ω / (t : ℝ))
          atTop (𝓝 (max η 0)) := by
  rcases le_or_gt 0 η with hη | hη
  · simpa only [max_eq_left hη] using
      ae_tendsto_processRunningMax_driftedBrownian_div_of_nonneg hB hmeas hη
  · simpa only [max_eq_right hη.le] using
      ae_tendsto_processRunningMax_driftedBrownian_div_of_neg hB hmeas hη

/-- **Running-maximum asymptotics for standard Brownian motion**: almost surely both
`processRunningMax B t ω / t → 0` and `processRange (processRunningMax B) t ω / t → 0`. -/
theorem ae_tendsto_processRunningMax_brownian_div_zero (hB : IsBrownianReal B P)
    (hmeas : ∀ t, StronglyMeasurable (B t)) :
    ∀ᵐ ω ∂P,
      Tendsto (fun t : ℝ≥0 ↦ processRunningMax B t ω / (t : ℝ)) atTop (𝓝 0) ∧
        Tendsto (fun t : ℝ≥0 ↦ processRange (processRunningMax B) t ω / (t : ℝ)) atTop (𝓝 0) := by
  simpa only [driftedBrownian_zero_one] using
    ae_tendsto_processRunningMax_driftedBrownian_div_of_nonneg hB hmeas le_rfl

end BrownianRunningMax

end RunningMaxAndSupremum

section ErgodicRandomWalkRange

/-- **Ergodic nearest-neighbor random walk range speed**: if `ξ : ℕ → Ω → ℤ` is an ergodic
process on a probability space `(Ω, P)` with `|ξ n ω| ≤ 1` for all `n, ω`, then almost surely
the discrete range of the partial sums `m ↦ ∑ k ∈ Finset.range m, ξ k ω` satisfies
`discreteRange ... n / n → |∫ ω', (ξ 0 ω' : ℝ) ∂P|` as `n → ∞`. -/
theorem ae_tendsto_discreteRange_walk_div {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ξ : ℕ → Ω → ℤ} (hξ : IsErgodicProcess ξ P)
    (hstep : ∀ n ω, |ξ n ω| ≤ 1) :
    ∀ᵐ ω ∂P,
      Tendsto
        (fun n : ℕ ↦ (discreteRange (fun m ↦ ∑ k ∈ Finset.range m, ξ k ω) n : ℝ) / (n : ℝ))
        atTop (𝓝 |∫ ω', (ξ 0 ω' : ℝ) ∂P|) := by
  have hmeas : Measurable (fun z : ℤ ↦ (z : ℝ)) := measurable_from_top
  have hint : Integrable (fun ω ↦ (ξ 0 ω : ℝ)) P := by
    refine Integrable.of_bound
      ((hmeas.comp_aemeasurable (hξ.aemeasurable 0)).aestronglyMeasurable) 1 ?_
    filter_upwards with ω
    rw [Real.norm_eq_abs]
    exact_mod_cast hstep 0 ω
  have hces := hξ.ae_tendsto_cesaro_integral hmeas hint
  filter_upwards [hces] with ω hω
  have hstep_walk : ∀ n : ℕ,
      |(∑ k ∈ Finset.range (n + 1), ξ k ω) - (∑ k ∈ Finset.range n, ξ k ω)| ≤ 1 := by
    intro n
    rw [Finset.sum_range_succ, add_sub_cancel_left]
    exact hstep n ω
  have hwalk_tend :
      Tendsto (fun n : ℕ ↦ ((∑ k ∈ Finset.range n, ξ k ω : ℤ) : ℝ) / (n : ℝ))
        atTop (𝓝 (∫ ω', (ξ 0 ω' : ℝ) ∂P)) := by
    refine hω.congr fun n ↦ ?_
    push_cast
    rw [div_eq_inv_mul]
  exact tendsto_discreteRange_div_of_tendsto hstep_walk hwalk_tend

end ErgodicRandomWalkRange

section Witnesses

/-- **Canonical Wiener-space non-vacuity instantiation**: on the nontrivial path space
`ℕ → C(unitInterval, ℝ)` equipped with `stdWienerInfinitePi` and `gluedWienerProcess`, every
drift `η : ℝ` satisfies the drifted Brownian range limit `|η|`, the running-maximum limit
`max η 0`, and the first-range-time asymptotics (`|η|⁻¹` for `η ≠ 0`, and both `ℝ≥0∞`-top and
`+∞` divergence at `η = 0`). -/
theorem gluedWienerProcess_ae_tendsto_range_and_firstRangeTime :
    Nontrivial (ℕ → C(unitInterval, ℝ)) ∧
      (∀ η : ℝ,
        ∀ᵐ ω ∂stdWienerInfinitePi,
          Tendsto (fun t : ℝ≥0 ↦
            processRange (driftedBrownian η 1 gluedWienerProcess) t ω / (t : ℝ))
            atTop (𝓝 |η|) ∧
          Tendsto (fun t : ℝ≥0 ↦
            processRunningMax (driftedBrownian η 1 gluedWienerProcess) t ω / (t : ℝ))
            atTop (𝓝 (max η 0)) ∧
          Tendsto (fun t : ℝ≥0 ↦
            processRange (processRunningMax (driftedBrownian η 1 gluedWienerProcess)) t ω /
              (t : ℝ))
            atTop (𝓝 (max η 0))) ∧
      (∀ {η : ℝ}, η ≠ 0 →
        ∀ᵐ ω ∂stdWienerInfinitePi,
          (∀ a : ℝ, firstRangeTime (driftedBrownian η 1 gluedWienerProcess) a ω < ⊤) ∧
            Tendsto (fun a : ℝ ↦
              (firstRangeTime (driftedBrownian η 1 gluedWienerProcess) a ω).toReal / a)
              atTop (𝓝 |η|⁻¹)) ∧
      (∀ᵐ ω ∂stdWienerInfinitePi,
        (∀ a : ℝ, firstRangeTime gluedWienerProcess a ω < ⊤) ∧
          Tendsto (fun a : ℝ ↦
            firstRangeTime gluedWienerProcess a ω / ENNReal.ofReal a) atTop (𝓝 ⊤) ∧
          Tendsto (fun a : ℝ ↦
            (firstRangeTime gluedWienerProcess a ω).toReal / a) atTop atTop) := by
  have hmeas : ∀ t, StronglyMeasurable (gluedWienerProcess t) :=
    fun t ↦ (measurable_gluedWienerProcess t).stronglyMeasurable
  have hB := isBrownianReal_gluedWienerProcess
  refine ⟨inferInstance, fun η ↦ ?_, fun hη ↦ ?_, ?_⟩
  · filter_upwards [ae_tendsto_processRange_driftedBrownian_div hB hmeas η,
      ae_tendsto_processRunningMax_driftedBrownian_div hB hmeas η] with ω hr hm
    exact ⟨hr, hm.1, hm.2⟩
  · exact ae_tendsto_firstRangeTime_driftedBrownian_div hB hmeas hη
  · filter_upwards [ae_tendsto_firstRangeTime_brownian_div_nhds_top hB hmeas,
      ae_tendsto_firstRangeTime_brownian_div_atTop hB hmeas] with ω htop ⟨hfin, hat⟩
    exact ⟨hfin, htop, hat⟩

/-- **Canonical planar Wiener-space non-vacuity instantiation**: on the nontrivial two-dimensional
path space `Fin 2 → ℕ → C(unitInterval, ℝ)` equipped with `piGluedWienerMeasure (Fin 2)` and
`piGluedWienerProcess (Fin 2)`, the range of `lpProcessNorm p` (for every `0 < p ≤ ∞`) and of
`besselProcess x` (for every starting point `x`) is almost surely `o(t)`. -/
theorem piGluedWienerProcess_ae_tendsto_bessel_range :
    Nontrivial (Fin 2 → ℕ → C(unitInterval, ℝ)) ∧
      (∀ {p : ℝ≥0∞}, 0 < p →
        ∀ᵐ ω ∂piGluedWienerMeasure (Fin 2),
          Tendsto (fun t : ℝ≥0 ↦
            processRange (lpProcessNorm p (piGluedWienerProcess (Fin 2))) t ω / (t : ℝ))
            atTop (𝓝 0)) ∧
      (∀ x : EuclideanSpace ℝ (Fin 2),
        ∀ᵐ ω ∂piGluedWienerMeasure (Fin 2),
          Tendsto (fun t : ℝ≥0 ↦
            processRange (besselProcess x (piGluedWienerProcess (Fin 2))) t ω / (t : ℝ))
            atTop (𝓝 0)) := by
  have hW := isIndepBrownian_piGluedWienerProcess (Fin 2)
  have hmeas : ∀ (i : Fin 2) (t : ℝ≥0),
      StronglyMeasurable (piGluedWienerProcess (Fin 2) i t) := fun i t ↦ by
    have hm : Measurable (piGluedWienerProcess (Fin 2) i t) := by
      rw [piGluedWienerProcess_def]
      exact (measurable_gluedWienerProcess t).comp (measurable_pi_apply i)
    exact hm.stronglyMeasurable
  refine ⟨inferInstance, fun hp ↦ ?_, fun x ↦ ?_⟩
  · exact ae_tendsto_processRange_lpProcessNorm_div_zero hW hmeas hp
  · exact ae_tendsto_processRange_besselProcess_div_zero_of_start hW hmeas x

/-- **Canonical coin-flip ergodic walk non-vacuity instantiation**: on the nontrivial sequence
space `ℕ → Bool` equipped with the fair infinite product measure, the `{0, 1}`-step ergodic walk
has asymptotic range speed `1 / 2`, while the `±1` Rademacher walk has speed `0`. -/
theorem coinFlipWalk_ae_tendsto_discreteRange_div :
    let P : Measure (ℕ → Bool) := Measure.infinitePi fun _ ↦ uniformBoolMeasure
    Nontrivial (ℕ → Bool) ∧
      (∀ᵐ ω ∂P,
        Tendsto (fun n : ℕ ↦
          (discreteRange (fun m ↦ ∑ k ∈ Finset.range m, if ω k then (1 : ℤ) else 0) n : ℝ) /
            (n : ℝ))
          atTop (𝓝 (1 / 2 : ℝ))) ∧
      (∀ᵐ ω ∂P,
        Tendsto (fun n : ℕ ↦
          (discreteRange (fun m ↦ ∑ k ∈ Finset.range m, if ω k then (1 : ℤ) else -1) n : ℝ) /
            (n : ℝ))
          atTop (𝓝 (0 : ℝ))) := by
  intro P
  let φ₁ : Bool → ℤ := fun b ↦ if b then 1 else 0
  let φ₂ : Bool → ℤ := fun b ↦ if b then 1 else -1
  have hφ₁ : Measurable φ₁ := measurable_from_top
  have hφ₂ : Measurable φ₂ := measurable_from_top
  have herg₁ : IsErgodicProcess (fun n ω ↦ φ₁ (ω n)) P :=
    isErgodicProcess_coinFlip.comp_measurable hφ₁
  have herg₂ : IsErgodicProcess (fun n ω ↦ φ₂ (ω n)) P :=
    isErgodicProcess_coinFlip.comp_measurable hφ₂
  have hstep₁ : ∀ (n : ℕ) (ω : ℕ → Bool), |φ₁ (ω n)| ≤ 1 := fun n ω ↦ by
    by_cases h : ω n <;> simp [φ₁, h]
  have hstep₂ : ∀ (n : ℕ) (ω : ℕ → Bool), |φ₂ (ω n)| ≤ 1 := fun n ω ↦ by
    by_cases h : ω n <;> simp [φ₂, h]
  have hw₁ := ae_tendsto_discreteRange_walk_div herg₁ hstep₁
  have hw₂ := ae_tendsto_discreteRange_walk_div herg₂ hstep₂
  have hmp0 : MeasurePreserving (fun ω : ℕ → Bool ↦ ω 0) P uniformBoolMeasure :=
    measurePreserving_eval_infinitePi (fun _ : ℕ ↦ uniformBoolMeasure) 0
  have hint₁ : |∫ ω', (φ₁ (ω' 0) : ℝ) ∂P| = (1 / 2 : ℝ) := by
    have heq : ∫ ω', (φ₁ (ω' 0) : ℝ) ∂P = ∫ b : Bool, (φ₁ b : ℝ) ∂uniformBoolMeasure := by
      rw [← hmp0.map_eq,
        integral_map (measurable_pi_apply 0).aemeasurable measurable_from_top.aestronglyMeasurable]
    rw [heq, integral_fintype .of_finite]
    simp [φ₁, Measure.real, uniformBoolMeasure_singleton]
  have hint₂ : |∫ ω', (φ₂ (ω' 0) : ℝ) ∂P| = (0 : ℝ) := by
    have heq : ∫ ω', (φ₂ (ω' 0) : ℝ) ∂P = ∫ b : Bool, (φ₂ b : ℝ) ∂uniformBoolMeasure := by
      rw [← hmp0.map_eq,
        integral_map (measurable_pi_apply 0).aemeasurable measurable_from_top.aestronglyMeasurable]
    rw [heq, integral_fintype .of_finite]
    simp [φ₂, Measure.real, uniformBoolMeasure_singleton]
  rw [hint₁] at hw₁
  rw [hint₂] at hw₂
  exact ⟨inferInstance, hw₁, hw₂⟩

/-- **Biased Rademacher random walk range speed**: on `ℕ → Bool` equipped with the i.i.d.
`bernoulliMeasure true false p` product measure (`p : unitInterval`), the `±1`-step random walk
`m ↦ ∑ k ∈ Finset.range m, (if ω k then 1 else -1)` almost surely has discrete range speed
`|2 * (p : ℝ) - 1|`. -/
theorem rademacherWalk_ae_tendsto_discreteRange_div (p : unitInterval) :
    let μ : Measure Bool := bernoulliMeasure true false p
    let P : Measure (ℕ → Bool) := Measure.infinitePi fun _ ↦ μ
    Nontrivial (ℕ → Bool) ∧
      ∀ᵐ ω ∂P,
        Tendsto (fun n : ℕ ↦
          (discreteRange (fun m ↦ ∑ k ∈ Finset.range m, if ω k then (1 : ℤ) else -1) n : ℝ) /
            (n : ℝ))
          atTop (𝓝 |2 * (p : ℝ) - 1|) := by
  intro μ P
  let φ : Bool → ℤ := fun b ↦ if b then 1 else -1
  have herg_coord : IsErgodicProcess (fun n (ω : ℕ → Bool) ↦ ω n) P := by
    refine ⟨fun n ↦ (measurable_pi_apply n).aemeasurable, ?_⟩
    rw [TauCeti.Probability.pathLaw_coord]
    exact Measure.ergodic_shift_infinitePi_const μ
  have herg : IsErgodicProcess (fun n ω ↦ φ (ω n)) P :=
    herg_coord.comp_measurable measurable_from_top
  have hstep : ∀ (n : ℕ) (ω : ℕ → Bool), |φ (ω n)| ≤ 1 := fun n ω ↦ by
    by_cases h : ω n <;> simp [φ, h]
  have hw := ae_tendsto_discreteRange_walk_div herg hstep
  have hmp0 : MeasurePreserving (fun ω : ℕ → Bool ↦ ω 0) P μ :=
    measurePreserving_eval_infinitePi (fun _ : ℕ ↦ μ) 0
  have hint : |∫ ω', (φ (ω' 0) : ℝ) ∂P| = |2 * (p : ℝ) - 1| := by
    have heq : ∫ ω', (φ (ω' 0) : ℝ) ∂P = ∫ b : Bool, (φ b : ℝ) ∂μ := by
      rw [← hmp0.map_eq,
        integral_map (measurable_pi_apply 0).aemeasurable measurable_from_top.aestronglyMeasurable]
    rw [heq, show μ = bernoulliMeasure true false p from rfl, integral_bernoulliMeasure]
    simp only [φ, ↓reduceIte, Bool.false_eq_true, Int.cast_one, Int.cast_neg, smul_eq_mul]
    ring_nf
  rw [hint] at hw
  exact ⟨inferInstance, hw⟩

end Witnesses

end Papers.arxiv_2308_11109
