module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lingyi Chen, Shitong Wu, Wenhao Ye, Huihui
   Wu, Wenyi Zhang, Hao Wu, Bo Bai, "A Constrained BA Algorithm for Rate-Distortion and
   Distortion-Rate Functions", arXiv:2305.02650 (v1), https://arxiv.org/abs/2305.02650. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_02650.Defs
public import Papers.arxiv_2305_02650.AlgorithmRD
public import Papers.arxiv_2305_02650.AlgorithmDR
public import PaperLib.InformationTheory.RateDistortion.Defs
public import PaperLib.InformationTheory.RateDistortion.Duality
public import PaperLib.InformationTheory.RateDistortion.DistortionRate
public import PaperLib.InformationTheory.RateDistortion.Geometry

import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Canonical Rate-Distortion Bridges, Thresholds, and Lagrangian Stationarity

This module establishes the exact bridges between the finite-alphabet matrix formulations of
`Papers.arxiv_2305_02650.Defs` and the canonical `InformationTheory` rate-distortion and
distortion-rate theory in `PaperLib.InformationTheory.RateDistortion`, proves attainment of
global optimizers and convex subgradient existence, establishes the Section 2 threshold properties
and Remark 1 marginal relaxation, and derives the exact first-order partial derivatives and
stationarity conditions for the RD and DR Lagrangians from Chen et al. (`arXiv:2305.02650v1`).

## Main declarations

- `Papers.arxiv_2305_02650.expectedDistortion_eq_infoTheory`,
  `Papers.arxiv_2305_02650.rdObjective_eq_channelMutualInfoNat`,
  `Papers.arxiv_2305_02650.minDistortion_eq_minExpectedDistortion`,
  `Papers.arxiv_2305_02650.maxDistortion_eq_distortionRateNat_zero`,
  `Papers.arxiv_2305_02650.rateDistortionFn_eq_rateDistortion`,
  `Papers.arxiv_2305_02650.distortionRateFn_eq_distortionRateNat`:
  canonical bridges to `InformationTheory`.
- `Papers.arxiv_2305_02650.rateDistortionFn_attained`,
  `Papers.arxiv_2305_02650.distortionRateFn_attained`,
  `Papers.arxiv_2305_02650.exists_subgradient_rateDistortionFn`:
  attainment of global RD/DR minimizers and existence of convex subgradients.
- `Papers.arxiv_2305_02650.infeasible_of_lt_minDistortion`,
  `Papers.arxiv_2305_02650.rateDistortionFn_eq_zero_of_maxDistortion_le`,
  `Papers.arxiv_2305_02650.rateDistortionFn_pos_of_lt_maxDistortion`,
  `Papers.arxiv_2305_02650.expectedDistortion_eq_of_isMin_rateDistortionFn`,
  `Papers.arxiv_2305_02650.rdRootFn_pos_at_minDistortion`,
  `Papers.arxiv_2305_02650.sum_mul_sup'_pos_of_lt_rateDistortionFn_min`,
  `Papers.arxiv_2305_02650.rdObjective_relaxed_inf_eq_rateDistortionFn`,
  `Papers.arxiv_2305_02650.expectedDistortion_relaxed_inf_eq_distortionRateFn`:
  Section 2 threshold properties, active-distortion equality, and Remark 1 marginal relaxation.
- `Papers.arxiv_2305_02650.hasDerivAt_rdLagrangian_w`,
  `Papers.arxiv_2305_02650.rdLagrangian_w_stationarity_iff`,
  `Papers.arxiv_2305_02650.rdLagrangian_w_stationary_eq_gibbsChannel`,
  `Papers.arxiv_2305_02650.hasDerivAt_rdLagrangian_r`,
  `Papers.arxiv_2305_02650.rdLagrangian_r_stationarity_iff`,
  `Papers.arxiv_2305_02650.hasDerivAt_drLagrangian_w`,
  `Papers.arxiv_2305_02650.drLagrangian_w_stationarity_iff`,
  `Papers.arxiv_2305_02650.drLagrangian_w_stationary_eq_gibbsChannel`,
  `Papers.arxiv_2305_02650.hasDerivAt_drLagrangian_r`,
  `Papers.arxiv_2305_02650.drLagrangian_r_stationarity_iff`:
  first-order partial derivatives and stationarity characterizations for `rdLagrangian` and
  `drLagrangian`.

## Source correspondence

In `csiam_main.tex` (`arXiv:2305.02650v1`):
- Section 2 (`\label{Sec_2_CBA}`, line 245): threshold properties and active distortion constraint.
- Remark 1 (`\label{remark_1}`, line 285): relaxation of the marginal constraint
  $\sum_i w_{ij} p_i = r_j$.
- Section 2.1 (lines 429–538): first-order stationarity of `rdLagrangian` with respect to
  $\mathbf{w}$ and $\mathbf{r}$.
- Section 2.2 (lines 625–720): first-order stationarity of `drLagrangian` with respect to
  $\mathbf{w}$ and $\mathbf{r}$.

## Formalization notes

See `## Formalization Notes` in `Papers/arxiv_2305_02650/README.md`: threshold statements use the
minimal achievable expected distortion `minDistortion p d` ($\sum_x p(x) \min_y d(x, y)$).
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open ProbabilityTheory Set Finset

namespace Papers.arxiv_2305_02650

section CanonicalBridges

variable {X Y : Type*}

private def fromDiscreteChannel (W : InformationTheory.DiscreteChannel X Y) : X → Y → ℝ :=
  fun x y ↦ (W x y).toReal

private lemma isCondChannel_fromDiscreteChannel [Fintype Y]
    (W : InformationTheory.DiscreteChannel X Y) :
    IsCondChannel (fromDiscreteChannel W) :=
  fun x ↦ (W x).isProbDist_toProbDist

private lemma toDiscreteChannel_fromDiscreteChannel [Fintype Y]
    (W : InformationTheory.DiscreteChannel X Y) :
    toDiscreteChannel (isCondChannel_fromDiscreteChannel W) = W :=
  funext fun x ↦ (W x).toPMF_toProbDist

private lemma fromDiscreteChannel_toDiscreteChannel [Fintype Y]
    {w : X → Y → ℝ} (hw : IsCondChannel w) :
    fromDiscreteChannel (toDiscreteChannel hw) = w :=
  funext fun x ↦ (hw x).toProbDist_toPMF

variable [Fintype X] [Fintype Y]

/-- `expectedDistortion` coincides with `InformationTheory.expectedDistortion` under the canonical
`PMF` and `DiscreteChannel` conversions. -/
theorem expectedDistortion_eq_infoTheory {p : X → ℝ} {w : X → Y → ℝ}
    (hp : IsProbDist p) (hw : IsCondChannel w) (d : X → Y → ℝ) :
    expectedDistortion p w d =
      InformationTheory.expectedDistortion hp.toPMF (toDiscreteChannel hw) d := by
  rw [expectedDistortion_def, InformationTheory.expectedDistortion_def]
  refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
  rw [hp.toReal_toPMF_apply, toDiscreteChannel_apply, (hw x).toReal_toPMF_apply]

/-- When `r = marginalOutput p w`, `rdObjective` coincides with the base-$e$ mutual information
`InformationTheory.channelMutualInfoNat`. -/
theorem rdObjective_eq_channelMutualInfoNat {p : X → ℝ} {w : X → Y → ℝ}
    (hp : IsProbDist p) (hw : IsCondChannel w) :
    rdObjective p w (marginalOutput p w) =
      InformationTheory.channelMutualInfoNat hp.toPMF (toDiscreteChannel hw) := by
  rw [rdObjective_eq_log_two_mul_channelMutualInfo hp hw,
    InformationTheory.channelMutualInfoNat_eq_log_two_mul_channelMutualInfo]

/-- `minDistortion` coincides with `InformationTheory.minExpectedDistortion`. -/
theorem minDistortion_eq_minExpectedDistortion [Nonempty Y] {p : X → ℝ}
    (hp : IsProbDist p) (d : X → Y → ℝ) :
    minDistortion p d = InformationTheory.minExpectedDistortion hp.toPMF d := by
  rw [minDistortion_def, InformationTheory.minExpectedDistortion_def]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [hp.toReal_toPMF_apply]

/-- `maxDistortion` coincides with `InformationTheory.distortionRateNat` at zero rate. -/
theorem maxDistortion_eq_distortionRateNat_zero [Nonempty Y] {p : X → ℝ}
    (hp : IsProbDist p) (d : X → Y → ℝ) :
    maxDistortion p d = InformationTheory.distortionRateNat hp.toPMF d 0 := by
  rw [InformationTheory.distortionRateNat_zero, maxDistortion_def]
  have hrange : (fun y : Y ↦ ∑ x : X, (hp.toPMF x).toReal * d x y) =
      fun y : Y ↦ ∑ x : X, p x * d x y := by
    ext y
    exact Finset.sum_congr rfl fun x _ ↦ by rw [hp.toReal_toPMF_apply]
  rw [hrange]
  refine (IsLeast.csInf_eq ?_).symm
  refine ⟨?_, ?_⟩
  · obtain ⟨y₀, _, hy₀⟩ :=
      Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun y : Y ↦ ∑ x : X, p x * d x y)
    exact ⟨y₀, hy₀.symm⟩
  · rintro _ ⟨y, rfl⟩
    exact Finset.inf'_le (fun y : Y ↦ ∑ x : X, p x * d x y) (Finset.mem_univ y)

/-- The operational rate-distortion function `rateDistortionFn` coincides with
`InformationTheory.rateDistortion`. -/
theorem rateDistortionFn_eq_rateDistortion {p : X → ℝ} (hp : IsProbDist p)
    (d : X → Y → ℝ) (D : ℝ) :
    rateDistortionFn p d D = InformationTheory.rateDistortion hp.toPMF d D := by
  rw [rateDistortionFn_def, InformationTheory.rateDistortion_def]
  congr 1
  ext v
  constructor
  · rintro ⟨w, hw, hdist, rfl⟩
    refine ⟨toDiscreteChannel hw, ?_, (rdObjective_eq_channelMutualInfoNat hp hw).symm⟩
    rw [InformationTheory.mem_rdFeasibleChannels_iff, ← expectedDistortion_eq_infoTheory hp hw d]
    exact hdist
  · rintro ⟨W, hW, rfl⟩
    have hw := isCondChannel_fromDiscreteChannel W
    refine ⟨fromDiscreteChannel W, hw, ?_, ?_⟩
    · rw [expectedDistortion_eq_infoTheory hp hw d, toDiscreteChannel_fromDiscreteChannel W]
      exact (InformationTheory.mem_rdFeasibleChannels_iff).mp hW
    · rw [rdObjective_eq_channelMutualInfoNat hp hw, toDiscreteChannel_fromDiscreteChannel W]

/-- The operational distortion-rate function `distortionRateFn` coincides with
`InformationTheory.distortionRateNat`. -/
theorem distortionRateFn_eq_distortionRateNat {p : X → ℝ} (hp : IsProbDist p)
    (d : X → Y → ℝ) (R : ℝ) :
    distortionRateFn p d R = InformationTheory.distortionRateNat hp.toPMF d R := by
  rw [distortionRateFn_def, InformationTheory.distortionRateNat_def]
  congr 1
  ext v
  constructor
  · rintro ⟨w, hw, hrate, rfl⟩
    refine ⟨toDiscreteChannel hw, ?_, (expectedDistortion_eq_infoTheory hp hw d).symm⟩
    rw [InformationTheory.mem_drFeasibleChannelsNat_iff,
      ← rdObjective_eq_channelMutualInfoNat hp hw]
    exact hrate
  · rintro ⟨W, hW, rfl⟩
    have hw := isCondChannel_fromDiscreteChannel W
    refine ⟨fromDiscreteChannel W, hw, ?_, ?_⟩
    · rw [rdObjective_eq_channelMutualInfoNat hp hw, toDiscreteChannel_fromDiscreteChannel W]
      exact (InformationTheory.mem_drFeasibleChannelsNat_iff).mp hW
    · rw [expectedDistortion_eq_infoTheory hp hw d, toDiscreteChannel_fromDiscreteChannel W]

end CanonicalBridges

section AttainmentAndSubgradient

variable {X Y : Type*} [Fintype X] [Fintype Y]

/-- Attainment of a global minimizer for `rateDistortionFn p d D` whenever
`minDistortion p d ≤ D`. -/
theorem rateDistortionFn_attained [Nonempty Y] {p : X → ℝ} (hp : IsProbDist p)
    (d : X → Y → ℝ) {D : ℝ} (hD : minDistortion p d ≤ D) :
    ∃ wStar : X → Y → ℝ, IsCondChannel wStar ∧ expectedDistortion p wStar d ≤ D ∧
      rdObjective p wStar (marginalOutput p wStar) = rateDistortionFn p d D ∧
      ∀ w : X → Y → ℝ, IsCondChannel w → expectedDistortion p w d ≤ D →
        rdObjective p wStar (marginalOutput p wStar) ≤ rdObjective p w (marginalOutput p w) := by
  have hne : (InformationTheory.rdFeasibleChannels hp.toPMF d D).Nonempty := by
    rw [InformationTheory.rdFeasibleChannels_nonempty_iff, ← minDistortion_eq_minExpectedDistortion]
    exact hD
  obtain ⟨W, hW_mem, hW_eq⟩ := InformationTheory.rateDistortion_attained hne
  have hwStar := isCondChannel_fromDiscreteChannel W
  refine ⟨fromDiscreteChannel W, hwStar, ?_, ?_, ?_⟩
  · rw [expectedDistortion_eq_infoTheory hp hwStar d, toDiscreteChannel_fromDiscreteChannel W]
    exact (InformationTheory.mem_rdFeasibleChannels_iff).mp hW_mem
  · rw [rdObjective_eq_channelMutualInfoNat hp hwStar, toDiscreteChannel_fromDiscreteChannel W,
      hW_eq, rateDistortionFn_eq_rateDistortion hp d D]
  · intro w hw hdist
    rw [rdObjective_eq_channelMutualInfoNat hp hwStar, toDiscreteChannel_fromDiscreteChannel W,
      hW_eq, ← rateDistortionFn_eq_rateDistortion hp d D]
    exact rateDistortionFn_le_of_feasible hp hw hdist

/-- Attainment of a global minimizer for `distortionRateFn p d R` whenever `0 ≤ R`. -/
theorem distortionRateFn_attained [Nonempty Y] {p : X → ℝ} (hp : IsProbDist p)
    (d : X → Y → ℝ) {R : ℝ} (hR : 0 ≤ R) :
    ∃ wStar : X → Y → ℝ, IsCondChannel wStar ∧
      rdObjective p wStar (marginalOutput p wStar) ≤ R ∧
      expectedDistortion p wStar d = distortionRateFn p d R ∧
      ∀ w : X → Y → ℝ, IsCondChannel w → rdObjective p w (marginalOutput p w) ≤ R →
        expectedDistortion p wStar d ≤ expectedDistortion p w d := by
  obtain ⟨W, hW_mem, hW_eq⟩ := InformationTheory.distortionRateNat_attained hp.toPMF d hR
  have hwStar := isCondChannel_fromDiscreteChannel W
  refine ⟨fromDiscreteChannel W, hwStar, ?_, ?_, ?_⟩
  · rw [rdObjective_eq_channelMutualInfoNat hp hwStar, toDiscreteChannel_fromDiscreteChannel W]
    exact (InformationTheory.mem_drFeasibleChannelsNat_iff).mp hW_mem
  · rw [expectedDistortion_eq_infoTheory hp hwStar d, toDiscreteChannel_fromDiscreteChannel W,
      hW_eq, distortionRateFn_eq_distortionRateNat hp d R]
  · intro w hw hrate
    rw [expectedDistortion_eq_infoTheory hp hwStar d, toDiscreteChannel_fromDiscreteChannel W,
      hW_eq, expectedDistortion_eq_infoTheory hp hw d]
    refine InformationTheory.distortionRateNat_le_of_mem_drFeasibleChannelsNat ?_
    rw [InformationTheory.mem_drFeasibleChannelsNat_iff,
      ← rdObjective_eq_channelMutualInfoNat hp hw]
    exact hrate

/-- Existence of a nonnegative supporting slope (subgradient) `-β` for `rateDistortionFn p d` at
any interior distortion level `D > minDistortion p d`. -/
theorem exists_subgradient_rateDistortionFn [Nonempty Y] {p : X → ℝ} (hp : IsProbDist p)
    (d : X → Y → ℝ) {D : ℝ} (hD : minDistortion p d < D) :
    ∃ β : ℝ, 0 ≤ β ∧ ∀ D' : ℝ, minDistortion p d ≤ D' →
      rateDistortionFn p d D + β * D ≤ rateDistortionFn p d D' + β * D' := by
  have hD' : InformationTheory.minExpectedDistortion hp.toPMF d < D := by
    rwa [← minDistortion_eq_minExpectedDistortion hp d]
  obtain ⟨β, hβ_nn, hsub⟩ := InformationTheory.exists_subgradient_rateDistortion hp.toPMF d hD'
  refine ⟨β, hβ_nn, fun D' hD'_ge ↦ ?_⟩
  rw [rateDistortionFn_eq_rateDistortion hp d D, rateDistortionFn_eq_rateDistortion hp d D']
  exact hsub D' (minDistortion_eq_minExpectedDistortion hp d ▸ hD'_ge)

end AttainmentAndSubgradient

section ThresholdsAndRelaxation

variable {X Y : Type*} [Fintype X] [Fintype Y]

/-- Every conditional channel violates any distortion target strictly below `minDistortion p d`. -/
theorem infeasible_of_lt_minDistortion [Nonempty Y] {p : X → ℝ} (hp : IsProbDist p)
    {d : X → Y → ℝ} {D : ℝ} (hD : D < minDistortion p d) :
    ∀ w : X → Y → ℝ, IsCondChannel w → D < expectedDistortion p w d :=
  fun _ hw ↦ lt_of_lt_of_le hD (minDistortion_le_expectedDistortion hp hw)

/-- The rate-distortion function vanishes for every target distortion `D ≥ maxDistortion p d`. -/
theorem rateDistortionFn_eq_zero_of_maxDistortion_le [Nonempty Y] {p : X → ℝ}
    (hp : IsProbDist p) {d : X → Y → ℝ} {D : ℝ} (hD : maxDistortion p d ≤ D) :
    rateDistortionFn p d D = 0 := by
  obtain ⟨y₀, _, hy₀⟩ :=
    Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun y : Y ↦ ∑ x : X, p x * d x y)
  rw [rateDistortionFn_eq_rateDistortion hp d D]
  refine InformationTheory.rateDistortion_eq_zero_of_const_le hp.toPMF d y₀ ?_
  have hsum : (∑ x : X, (hp.toPMF x).toReal * d x y₀) = maxDistortion p d := by
    rw [maxDistortion_def, hy₀]
    exact Finset.sum_congr rfl fun x _ ↦ by rw [hp.toReal_toPMF_apply]
  linarith

/-- The rate-distortion function is strictly positive on
`[minDistortion p d, maxDistortion p d)`. -/
theorem rateDistortionFn_pos_of_lt_maxDistortion [Nonempty Y] {p : X → ℝ}
    (hp : IsProbDist p) {d : X → Y → ℝ} {D : ℝ}
    (hD_min : minDistortion p d ≤ D) (hD_max : D < maxDistortion p d) :
    0 < rateDistortionFn p d D := by
  obtain ⟨wStar, hwStar, hdist, hopt, _⟩ := rateDistortionFn_attained hp d hD_min
  have hnn : 0 ≤ rateDistortionFn p d D :=
    hopt ▸ rdObjective_nonneg hp hwStar (isProbDist_marginalOutput hp hwStar) fun _ h ↦ h
  refine lt_of_le_of_ne hnn fun h0 ↦ ?_
  have hmi0 : InformationTheory.channelMutualInfoNat hp.toPMF (toDiscreteChannel hwStar) = 0 := by
    rw [← rdObjective_eq_channelMutualInfoNat hp hwStar, hopt, ← h0]
  have hconst :=
    (InformationTheory.channelMutualInfoNat_eq_zero_iff hp.toPMF (toDiscreteChannel hwStar)).mp hmi0
  have heq_dist : expectedDistortion p wStar d =
      expectedDistortion p (fun _ ↦ marginalOutput p wStar) d := by
    rw [expectedDistortion_def, expectedDistortion_def]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rcases (hp.nonneg x).eq_or_lt with hp0 | hp_pos
    · simp [← hp0]
    · have hpmf_ne : hp.toPMF x ≠ 0 := by
        intro hzero
        have : (hp.toPMF x).toReal = 0 := by simp [hzero]
        rw [hp.toReal_toPMF_apply] at this
        linarith
      have hrow := hconst x hpmf_ne
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      have hwy : wStar x y = marginalOutput p wStar y := by
        have h1 : (toDiscreteChannel hwStar x y).toReal =
            (InformationTheory.channelOutputPMF hp.toPMF (toDiscreteChannel hwStar) y).toReal :=
          congrArg (fun q : PMF Y ↦ (q y).toReal) hrow
        rw [toDiscreteChannel_apply, (hwStar x).toReal_toPMF_apply,
          toReal_channelOutputPMF_eq_marginalOutput hp hwStar y] at h1
        exact h1
      rw [hwy]
  have hge := maxDistortion_le_expectedDistortion_const (p := p) (d := d)
    (isProbDist_marginalOutput hp hwStar)
  linarith

/-- Active distortion constraint: for `D ∈ [minDistortion p d, maxDistortion p d]`, every optimal
RD channel attains the distortion bound with equality. -/
theorem expectedDistortion_eq_of_isMin_rateDistortionFn [Nonempty Y] {p : X → ℝ}
    (hp : IsProbDist p) {d : X → Y → ℝ} {D : ℝ}
    (hD_min : minDistortion p d ≤ D) (hD_max : D ≤ maxDistortion p d)
    {wStar : X → Y → ℝ} (hwStar : IsCondChannel wStar)
    (hdist : expectedDistortion p wStar d ≤ D)
    (hopt : rdObjective p wStar (marginalOutput p wStar) = rateDistortionFn p d D) :
    expectedDistortion p wStar d = D := by
  refine le_antisymm hdist ?_
  by_contra hlt
  push Not at hlt
  set D' : ℝ := expectedDistortion p wStar d
  have hD'_min : minDistortion p d ≤ D' := minDistortion_le_expectedDistortion hp hwStar
  have hR_le : rateDistortionFn p d D' ≤ rateDistortionFn p d D :=
    hopt ▸ rateDistortionFn_le_of_feasible hp hwStar le_rfl
  have hne' : (InformationTheory.rdFeasibleChannels hp.toPMF d D').Nonempty := by
    rw [InformationTheory.rdFeasibleChannels_nonempty_iff,
      ← minDistortion_eq_minExpectedDistortion hp d]
    exact hD'_min
  have hR_ge : rateDistortionFn p d D ≤ rateDistortionFn p d D' := by
    rw [rateDistortionFn_eq_rateDistortion hp d D, rateDistortionFn_eq_rateDistortion hp d D']
    exact InformationTheory.rateDistortion_anti hp.toPMF d hne' hlt.le
  have hReq : rateDistortionFn p d D' = rateDistortionFn p d D := le_antisymm hR_le hR_ge
  rcases hD_max.eq_or_lt with rfl | hD_lt
  · have hzero : rateDistortionFn p d (maxDistortion p d) = 0 :=
      rateDistortionFn_eq_zero_of_maxDistortion_le hp le_rfl
    have hpos : 0 < rateDistortionFn p d D' :=
      rateDistortionFn_pos_of_lt_maxDistortion hp hD'_min hlt
    linarith
  · have hpos : 0 < rateDistortionFn p d D :=
      rateDistortionFn_pos_of_lt_maxDistortion hp hD_min hD_lt
    have hden_pos : 0 < maxDistortion p d - D' := by linarith
    set a : ℝ := (maxDistortion p d - D) / (maxDistortion p d - D')
    set b : ℝ := (D - D') / (maxDistortion p d - D')
    have ha_pos : 0 < a := div_pos (by linarith) hden_pos
    have hb_pos : 0 < b := div_pos (by linarith) hden_pos
    have hab_real : a + b = 1 := by
      dsimp only [a, b]
      rw [← add_div, sub_add_sub_cancel]
      exact div_self hden_pos.ne'
    have hcomb : a * D' + b * maxDistortion p d = D := by
      dsimp only [a, b]
      field_simp [hden_pos.ne']
      ring
    have hab_nn : (⟨a, ha_pos.le⟩ : ℝ≥0) + ⟨b, hb_pos.le⟩ = 1 := by
      ext
      exact hab_real
    have hne_max :
        (InformationTheory.rdFeasibleChannels hp.toPMF d (maxDistortion p d)).Nonempty := by
      rw [InformationTheory.rdFeasibleChannels_nonempty_iff,
        ← minDistortion_eq_minExpectedDistortion hp d]
      exact minDistortion_le_maxDistortion hp
    have hmix : InformationTheory.rateDistortion hp.toPMF d (a * D' + b * maxDistortion p d) ≤
        a * InformationTheory.rateDistortion hp.toPMF d D' +
          b * InformationTheory.rateDistortion hp.toPMF d (maxDistortion p d) :=
      InformationTheory.rateDistortion_mix_le hp.toPMF d hne' hne_max hab_nn
    rw [hcomb, ← rateDistortionFn_eq_rateDistortion hp d D,
      ← rateDistortionFn_eq_rateDistortion hp d D',
      ← rateDistortionFn_eq_rateDistortion hp d (maxDistortion p d), hReq,
      rateDistortionFn_eq_zero_of_maxDistortion_le hp le_rfl, mul_zero, add_zero] at hmix
    have ha_lt_one : a < 1 := by linarith
    nlinarith

/-- On a non-degenerate problem (`minDistortion p d < maxDistortion p d`) with strictly positive
marginal `r`, `rdRootFn p d (minDistortion p d) r lam` is strictly positive for every `lam : ℝ`. -/
theorem rdRootFn_pos_at_minDistortion [Nonempty Y] {p : X → ℝ} {r : Y → ℝ}
    (hp : IsProbDist p) (hr : IsProbDist r) (hr_pos : ∀ y, 0 < r y)
    {d : X → Y → ℝ} (hdist : minDistortion p d < maxDistortion p d) (lam : ℝ) :
    0 < rdRootFn p d (minDistortion p d) r lam := by
  have hlt := strictAnti_rdRootFn hp hr hr_pos hdist (minDistortion p d) (lt_add_one lam)
  have hnn : 0 ≤ rdRootFn p d (minDistortion p d) r (lam + 1) := by
    rw [rdRootFn_def, sub_nonneg]
    exact minDistortion_le_expectedDistortion hp (isCondChannel_gibbsChannel hr d (lam + 1))
  linarith

/-- Whenever `0 < R < rateDistortionFn p d (minDistortion p d)` and `d ≥ 0`, the source-weighted
rowwise maximum distortion `∑ x, p x * sup' (d x)` is strictly positive. -/
theorem sum_mul_sup'_pos_of_lt_rateDistortionFn_min [Nonempty Y] {p : X → ℝ} {d : X → Y → ℝ}
    {R : ℝ} (hp : IsProbDist p) (hd : ∀ x y, 0 ≤ d x y)
    (hR_pos : 0 < R) (hR_max : R < rateDistortionFn p d (minDistortion p d)) :
    0 < ∑ x : X, p x * Finset.univ.sup' Finset.univ_nonempty (d x) := by
  have hmin_lt_max : minDistortion p d < maxDistortion p d := by
    by_contra hle
    push Not at hle
    have hzero := rateDistortionFn_eq_zero_of_maxDistortion_le hp hle
    linarith
  have hmin_nn : 0 ≤ minDistortion p d := minDistortion_nonneg hp hd
  obtain ⟨y₀⟩ := ‹Nonempty Y›
  have hmax_le : maxDistortion p d ≤ ∑ x : X, p x * Finset.univ.sup' Finset.univ_nonempty (d x) :=
    calc maxDistortion p d
        ≤ ∑ x : X, p x * d x y₀ :=
          Finset.inf'_le (fun y : Y ↦ ∑ x : X, p x * d x y) (Finset.mem_univ y₀)
      _ ≤ ∑ x : X, p x * Finset.univ.sup' Finset.univ_nonempty (d x) :=
          Finset.sum_le_sum fun x _ ↦
            mul_le_mul_of_nonneg_left (Finset.le_sup' (d x) (Finset.mem_univ y₀)) (hp.nonneg x)
  linarith

private lemma rdObjective_marginal_le {p : X → ℝ} {w : X → Y → ℝ} {r : Y → ℝ}
    (hp : IsProbDist p) (hw : IsCondChannel w) (hr : IsProbDist r)
    (hsupp : ∀ y, r y = 0 → marginalOutput p w y = 0) :
    rdObjective p w (marginalOutput p w) ≤ rdObjective p w r := by
  have hkl : 0 ≤ InformationTheory.discreteKLDiv (marginalOutput p w) r :=
    InformationTheory.discreteKLDiv_nonneg
      (isProbDist_marginalOutput hp hw).nonneg hr.nonneg
      (isProbDist_marginalOutput hp hw).sum_eq_one hr.sum_eq_one hsupp
  have hdiff : rdObjective p w r - rdObjective p w (marginalOutput p w) =
      InformationTheory.discreteKLDiv (marginalOutput p w) r := by
    rw [rdObjective_def, rdObjective_def, ← Finset.sum_sub_distrib,
      InformationTheory.discreteKLDiv_eq_sum]
    have hstep :
        (∑ x : X,
          ((∑ y : Y, w x y * p x * (Real.log (w x y) - Real.log (r y))) -
            ∑ y : Y, w x y * p x * (Real.log (w x y) - Real.log (marginalOutput p w y)))) =
        ∑ y : Y, marginalOutput p w y * (Real.log (marginalOutput p w y) - Real.log (r y)) := by
      calc
        (∑ x : X,
          ((∑ y : Y, w x y * p x * (Real.log (w x y) - Real.log (r y))) -
            ∑ y : Y, w x y * p x * (Real.log (w x y) - Real.log (marginalOutput p w y))))
            = ∑ x : X, ∑ y : Y,
                w x y * p x * (Real.log (marginalOutput p w y) - Real.log (r y)) := by
              refine Finset.sum_congr rfl fun x _ ↦ ?_
              rw [← Finset.sum_sub_distrib]
              exact Finset.sum_congr rfl fun y _ ↦ by ring
        _ = ∑ y : Y, ∑ x : X,
              w x y * p x * (Real.log (marginalOutput p w y) - Real.log (r y)) := Finset.sum_comm
        _ = ∑ y : Y, marginalOutput p w y * (Real.log (marginalOutput p w y) - Real.log (r y)) := by
              refine Finset.sum_congr rfl fun y _ ↦ ?_
              rw [← Finset.sum_mul, marginalOutput_apply]
    rw [hstep]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rcases ((isProbDist_marginalOutput hp hw).nonneg y).eq_or_lt with hm0 | hm_pos
    · rw [← hm0]
      simp
    · have hr_ne : r y ≠ 0 := fun hr0 ↦ hm_pos.ne' (hsupp y hr0)
      have hr_pos : 0 < r y := lt_of_le_of_ne (hr.nonneg y) hr_ne.symm
      rw [Real.log_div hm_pos.ne' hr_pos.ne']
  linarith

/-- Remark 1 relaxation: relaxing the output marginal constraint `r = marginalOutput p w` to any
probability distribution `r` dominating `marginalOutput p w` leaves the infimum equal to
`rateDistortionFn p d D`. -/
theorem rdObjective_relaxed_inf_eq_rateDistortionFn {p : X → ℝ} (hp : IsProbDist p)
    (d : X → Y → ℝ) (D : ℝ) :
    sInf { v : ℝ | ∃ (w : X → Y → ℝ) (r : Y → ℝ), IsCondChannel w ∧ IsProbDist r ∧
      (∀ y, r y = 0 → marginalOutput p w y = 0) ∧ expectedDistortion p w d ≤ D ∧
      v = rdObjective p w r } = rateDistortionFn p d D := by
  rw [rateDistortionFn_def]
  set S_rel : Set ℝ :=
    { v : ℝ | ∃ (w : X → Y → ℝ) (r : Y → ℝ), IsCondChannel w ∧ IsProbDist r ∧
      (∀ y, r y = 0 → marginalOutput p w y = 0) ∧ expectedDistortion p w d ≤ D ∧
      v = rdObjective p w r }
  set S_orig : Set ℝ :=
    { v : ℝ | ∃ w : X → Y → ℝ, IsCondChannel w ∧ expectedDistortion p w d ≤ D ∧
      v = rdObjective p w (marginalOutput p w) }
  by_cases hne : S_orig.Nonempty
  · have hsub : S_orig ⊆ S_rel := by
      rintro v ⟨w, hw, hdist, rfl⟩
      exact ⟨w, marginalOutput p w, hw, isProbDist_marginalOutput hp hw, fun _ h ↦ h, hdist, rfl⟩
    have hbdd_rel : BddBelow S_rel := by
      refine ⟨0, ?_⟩
      rintro v ⟨w, r, hw, hr, hsupp, _, rfl⟩
      exact rdObjective_nonneg hp hw hr hsupp
    refine le_antisymm (csInf_le_csInf hbdd_rel hne hsub) ?_
    refine le_csInf (hne.mono hsub) ?_
    rintro v ⟨w, r, hw, hr, hsupp, hdist, rfl⟩
    exact (rateDistortionFn_le_of_feasible hp hw hdist).trans
      (rdObjective_marginal_le hp hw hr hsupp)
  · have hrel_empty : S_rel = ∅ := by
      rw [Set.eq_empty_iff_forall_notMem]
      rintro v ⟨w, _, hw, _, _, hdist, _⟩
      exact hne ⟨rdObjective p w (marginalOutput p w), w, hw, hdist, rfl⟩
    have horig_empty : S_orig = ∅ := Set.not_nonempty_iff_eq_empty.mp hne
    rw [hrel_empty, horig_empty]

/-- Remark 1 relaxation for the DR model: relaxing the output marginal constraint
`r = marginalOutput p w` to any probability distribution `r` dominating `marginalOutput p w` leaves
the infimum of `expectedDistortion p w d` subject to `rdObjective p w r ≤ R` equal to
`distortionRateFn p d R`. -/
theorem expectedDistortion_relaxed_inf_eq_distortionRateFn {p : X → ℝ} (hp : IsProbDist p)
    {d : X → Y → ℝ} (hd : ∀ x y, 0 ≤ d x y) (R : ℝ) :
    sInf { v : ℝ | ∃ (w : X → Y → ℝ) (r : Y → ℝ), IsCondChannel w ∧ IsProbDist r ∧
      (∀ y, r y = 0 → marginalOutput p w y = 0) ∧ rdObjective p w r ≤ R ∧
      v = expectedDistortion p w d } = distortionRateFn p d R := by
  rw [distortionRateFn_def]
  set S_rel : Set ℝ :=
    { v : ℝ | ∃ (w : X → Y → ℝ) (r : Y → ℝ), IsCondChannel w ∧ IsProbDist r ∧
      (∀ y, r y = 0 → marginalOutput p w y = 0) ∧ rdObjective p w r ≤ R ∧
      v = expectedDistortion p w d }
  set S_orig : Set ℝ :=
    { v : ℝ | ∃ w : X → Y → ℝ, IsCondChannel w ∧ rdObjective p w (marginalOutput p w) ≤ R ∧
      v = expectedDistortion p w d }
  by_cases hne : S_orig.Nonempty
  · have hsub : S_orig ⊆ S_rel := by
      rintro v ⟨w, hw, hrate, rfl⟩
      exact ⟨w, marginalOutput p w, hw, isProbDist_marginalOutput hp hw, fun _ h ↦ h, hrate, rfl⟩
    have hbdd_rel : BddBelow S_rel := by
      refine ⟨0, ?_⟩
      rintro v ⟨w, _, hw, _, _, _, rfl⟩
      exact expectedDistortion_nonneg hp hw hd
    refine le_antisymm (csInf_le_csInf hbdd_rel hne hsub) ?_
    refine le_csInf (hne.mono hsub) ?_
    rintro v ⟨w, r, hw, hr, hsupp, hrate, rfl⟩
    exact distortionRateFn_le_of_feasible hp hd hw
      ((rdObjective_marginal_le hp hw hr hsupp).trans hrate)
  · have hrel_empty : S_rel = ∅ := by
      rw [Set.eq_empty_iff_forall_notMem]
      rintro v ⟨w, r, hw, hr, hsupp, hrate, _⟩
      exact hne ⟨expectedDistortion p w d, w, hw,
        (rdObjective_marginal_le hp hw hr hsupp).trans hrate, rfl⟩
    have horig_empty : S_orig = ∅ := Set.not_nonempty_iff_eq_empty.mp hne
    rw [hrel_empty, horig_empty]

end ThresholdsAndRelaxation

section LagrangianStationarity

variable {X Y : Type*}

private lemma hasDerivAt_rdObjective_w [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    (p : X → ℝ) (w : X → Y → ℝ) (r : Y → ℝ) (x₀ : X) (y₀ : Y) (hw₀ : 0 < w x₀ y₀) :
    HasDerivAt
      (fun t ↦ rdObjective p (Function.update w x₀ (Function.update (w x₀) y₀ t)) r)
      (p x₀ * (1 + Real.log (w x₀ y₀) - Real.log (r y₀))) (w x₀ y₀) := by
  simp_rw [rdObjective_def]
  have hterm : ∀ x : X, ∀ y : Y,
      HasDerivAt
        (fun t ↦ Function.update w x₀ (Function.update (w x₀) y₀ t) x y * p x *
          (Real.log (Function.update w x₀ (Function.update (w x₀) y₀ t) x y) - Real.log (r y)))
        (if x = x₀ ∧ y = y₀ then p x₀ * (1 + Real.log (w x₀ y₀) - Real.log (r y₀)) else 0)
        (w x₀ y₀) := by
    intro x y
    by_cases hx : x = x₀
    · subst hx
      by_cases hy : y = y₀
      · subst hy
        simp only [Function.update_self, and_self, ↓reduceIte]
        have h1 : HasDerivAt (fun t : ℝ ↦ t * p x) (p x) (w x y) := by
          simpa using (hasDerivAt_id (w x y)).mul_const (p x)
        have h2 : HasDerivAt (fun t : ℝ ↦ Real.log t - Real.log (r y)) (w x y)⁻¹ (w x y) :=
          (Real.hasDerivAt_log hw₀.ne').sub_const (Real.log (r y))
        convert h1.fun_mul h2 using 1
        have hne : w x y ≠ 0 := hw₀.ne'
        field_simp [hne]
        ring
      · simp only [Function.update_self, Function.update_of_ne hy, hy, and_false, ↓reduceIte]
        exact hasDerivAt_const (w x y₀) _
    · simp only [Function.update_of_ne hx, hx, false_and, ↓reduceIte]
      exact hasDerivAt_const (w x₀ y₀) _
  have hsum := HasDerivAt.fun_sum (u := Finset.univ) fun x _ ↦
    HasDerivAt.fun_sum (u := Finset.univ) fun y _ ↦ hterm x y
  convert hsum using 1
  rw [Finset.sum_eq_single x₀]
  · rw [Finset.sum_eq_single y₀]
    · simp
    · intro y _ hy
      simp [hy]
    · intro h
      exact absurd (Finset.mem_univ y₀) h
  · intro x _ hx
    exact Finset.sum_eq_zero fun y _ ↦ by simp [hx]
  · intro h
    exact absurd (Finset.mem_univ x₀) h

private lemma hasDerivAt_sum_alpha_w [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    (w : X → Y → ℝ) (alpha : X → ℝ) (x₀ : X) (y₀ : Y) :
    HasDerivAt
      (fun t ↦ ∑ x : X,
        alpha x * ((∑ y : Y, Function.update w x₀ (Function.update (w x₀) y₀ t) x y) - 1))
      (alpha x₀) (w x₀ y₀) := by
  have hrow : ∀ x : X,
      HasDerivAt
        (fun t ↦ alpha x *
          ((∑ y : Y, Function.update w x₀ (Function.update (w x₀) y₀ t) x y) - 1))
        (if x = x₀ then alpha x₀ else 0) (w x₀ y₀) := by
    intro x
    by_cases hx : x = x₀
    · subst hx
      simp only [Function.update_self, ↓reduceIte]
      have hinner : HasDerivAt
          (fun t ↦ ∑ y : Y, Function.update (w x) y₀ t y) 1 (w x y₀) := by
        have h1 := HasDerivAt.fun_sum (u := Finset.univ) fun y _ ↦
          show HasDerivAt (fun t ↦ Function.update (w x) y₀ t y)
              (if y = y₀ then (1 : ℝ) else 0) (w x y₀) by
            by_cases hy : y = y₀
            · subst hy
              simp only [Function.update_self, ↓reduceIte]
              exact hasDerivAt_id (w x y)
            · simp only [Function.update_of_ne hy, hy, ↓reduceIte]
              exact hasDerivAt_const (w x y₀) _
        convert h1 using 1
        simp
      simpa using (hinner.sub_const 1).const_mul (alpha x)
    · simp only [Function.update_of_ne hx, hx, ↓reduceIte]
      exact hasDerivAt_const (w x₀ y₀) _
  convert HasDerivAt.fun_sum (u := Finset.univ) fun x _ ↦ hrow x using 1
  simp

private lemma hasDerivAt_expectedDistortion_w [Fintype X] [Fintype Y]
    [DecidableEq X] [DecidableEq Y]
    (p : X → ℝ) (w : X → Y → ℝ) (d : X → Y → ℝ) (x₀ : X) (y₀ : Y) :
    HasDerivAt
      (fun t ↦ expectedDistortion p (Function.update w x₀ (Function.update (w x₀) y₀ t)) d)
      (p x₀ * d x₀ y₀) (w x₀ y₀) := by
  simp_rw [expectedDistortion_def]
  have hterm : ∀ x : X, ∀ y : Y,
      HasDerivAt
        (fun t ↦ p x * Function.update w x₀ (Function.update (w x₀) y₀ t) x y * d x y)
        (if x = x₀ ∧ y = y₀ then p x₀ * d x₀ y₀ else 0) (w x₀ y₀) := by
    intro x y
    by_cases hx : x = x₀
    · subst hx
      by_cases hy : y = y₀
      · subst hy
        simp only [Function.update_self, and_self, ↓reduceIte]
        have h1 := ((hasDerivAt_id (w x y)).const_mul (p x)).mul_const (d x y)
        simpa using h1
      · simp only [Function.update_self, Function.update_of_ne hy, hy, and_false, ↓reduceIte]
        exact hasDerivAt_const (w x y₀) _
    · simp only [Function.update_of_ne hx, hx, false_and, ↓reduceIte]
      exact hasDerivAt_const (w x₀ y₀) _
  have hsum := HasDerivAt.fun_sum (u := Finset.univ) fun x _ ↦
    HasDerivAt.fun_sum (u := Finset.univ) fun y _ ↦ hterm x y
  convert hsum using 1
  rw [Finset.sum_eq_single x₀]
  · rw [Finset.sum_eq_single y₀]
    · simp
    · intro y _ hy
      simp [hy]
    · intro h
      exact absurd (Finset.mem_univ y₀) h
  · intro x _ hx
    exact Finset.sum_eq_zero fun y _ ↦ by simp [hx]
  · intro h
    exact absurd (Finset.mem_univ x₀) h

private lemma hasDerivAt_rdObjective_r [Fintype X] [Fintype Y] [DecidableEq Y]
    (p : X → ℝ) (w : X → Y → ℝ) (r : Y → ℝ) (y₀ : Y) (hr₀ : 0 < r y₀) :
    HasDerivAt
      (fun t ↦ rdObjective p w (Function.update r y₀ t))
      (-marginalOutput p w y₀ / r y₀) (r y₀) := by
  simp_rw [rdObjective_def]
  have hterm : ∀ x : X, ∀ y : Y,
      HasDerivAt
        (fun t ↦ w x y * p x * (Real.log (w x y) - Real.log (Function.update r y₀ t y)))
        (if y = y₀ then -(w x y₀ * p x) / r y₀ else 0) (r y₀) := by
    intro x y
    by_cases hy : y = y₀
    · subst hy
      simp only [Function.update_self, ↓reduceIte]
      have h1 : HasDerivAt (fun t : ℝ ↦ Real.log (w x y) - Real.log t) (-(r y)⁻¹) (r y) := by
        simpa using
          (hasDerivAt_const (r y) (Real.log (w x y))).fun_sub (Real.hasDerivAt_log hr₀.ne')
      convert h1.const_mul (w x y * p x) using 1
      ring
    · simp only [Function.update_of_ne hy, hy, ↓reduceIte]
      exact hasDerivAt_const (r y₀) _
  have hsum := HasDerivAt.fun_sum (u := Finset.univ) fun x _ ↦
    HasDerivAt.fun_sum (u := Finset.univ) fun y _ ↦ hterm x y
  convert hsum using 1
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [marginalOutput_apply, ← Finset.sum_div, ← Finset.sum_neg_distrib]

private lemma hasDerivAt_sum_eta_r [Fintype Y] [DecidableEq Y]
    (r : Y → ℝ) (eta : ℝ) (y₀ : Y) :
    HasDerivAt (fun t ↦ eta * ((∑ y : Y, Function.update r y₀ t y) - 1)) eta (r y₀) := by
  have hinner : HasDerivAt (fun t ↦ ∑ y : Y, Function.update r y₀ t y) 1 (r y₀) := by
    have h1 := HasDerivAt.fun_sum (u := Finset.univ) fun y _ ↦
      show HasDerivAt (fun t ↦ Function.update r y₀ t y)
          (if y = y₀ then (1 : ℝ) else 0) (r y₀) by
        by_cases hy : y = y₀
        · subst hy
          simp only [Function.update_self, ↓reduceIte]
          exact hasDerivAt_id (r y)
        · simp only [Function.update_of_ne hy, hy, ↓reduceIte]
          exact hasDerivAt_const (r y₀) _
    convert h1 using 1
    simp
  simpa using (hinner.sub_const 1).const_mul eta

/-- Partial derivative of the RD Lagrangian `rdLagrangian` with respect to entry `w x₀ y₀`. -/
theorem hasDerivAt_rdLagrangian_w [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    (p : X → ℝ) (d : X → Y → ℝ) (D : ℝ) (w : X → Y → ℝ) (r : Y → ℝ)
    (eta : ℝ) (alpha : X → ℝ) (lam : ℝ) (x₀ : X) (y₀ : Y) (hw₀ : 0 < w x₀ y₀) :
    HasDerivAt
      (fun t ↦ rdLagrangian p d D (Function.update w x₀ (Function.update (w x₀) y₀ t))
        r eta alpha lam)
      (p x₀ * (1 + Real.log (w x₀ y₀) - Real.log (r y₀)) + alpha x₀ + lam * p x₀ * d x₀ y₀)
      (w x₀ y₀) := by
  simp_rw [rdLagrangian_def]
  have h1 := hasDerivAt_rdObjective_w p w r x₀ y₀ hw₀
  have h2 := hasDerivAt_const (w x₀ y₀) (eta * ((∑ y : Y, r y) - 1))
  have h3 := hasDerivAt_sum_alpha_w w alpha x₀ y₀
  have h4 := ((hasDerivAt_expectedDistortion_w p w d x₀ y₀).sub_const D).const_mul lam
  convert ((h1.fun_add h2).fun_add h3).fun_add h4 using 1
  ring

/-- Characterization of first-order `w`-stationarity for the RD Lagrangian. -/
theorem rdLagrangian_w_stationarity_iff {p : X → ℝ} {d : X → Y → ℝ} {w : X → Y → ℝ}
    {r : Y → ℝ} {alpha : X → ℝ} {lam : ℝ} {x₀ : X} {y₀ : Y}
    (hp₀ : 0 < p x₀) (hr₀ : 0 < r y₀) (hw₀ : 0 < w x₀ y₀) :
    p x₀ * (1 + Real.log (w x₀ y₀) - Real.log (r y₀)) + alpha x₀ + lam * p x₀ * d x₀ y₀ = 0 ↔
      w x₀ y₀ = Real.exp (-alpha x₀ / p x₀ - 1) * Real.exp (-lam * d x₀ y₀) * r y₀ := by
  have hlog_iff :
      p x₀ * (1 + Real.log (w x₀ y₀) - Real.log (r y₀)) + alpha x₀ + lam * p x₀ * d x₀ y₀ = 0 ↔
        Real.log (w x₀ y₀) = (-alpha x₀ / p x₀ - 1) + (-lam * d x₀ y₀) + Real.log (r y₀) := by
    have hne : p x₀ ≠ 0 := hp₀.ne'
    constructor <;> intro h
    · field_simp [hne]
      linarith
    · have hmul : p x₀ * Real.log (w x₀ y₀) =
          p x₀ * ((-alpha x₀ / p x₀ - 1) + (-lam * d x₀ y₀) + Real.log (r y₀)) :=
        congrArg (p x₀ * ·) h
      have hdiv : p x₀ * (-alpha x₀ / p x₀) = -alpha x₀ := mul_div_cancel₀ _ hne
      linarith
  rw [hlog_iff, ← Real.exp_eq_exp, Real.exp_log hw₀, Real.exp_add, Real.exp_add, Real.exp_log hr₀]

/-- Any strictly positive conditional channel satisfying the RD Lagrangian `w`-stationarity
equations everywhere equals `gibbsChannel r d lam`. -/
theorem rdLagrangian_w_stationary_eq_gibbsChannel [Fintype Y]
    {p : X → ℝ} {d : X → Y → ℝ} {w : X → Y → ℝ}
    {r : Y → ℝ} {alpha : X → ℝ} {lam : ℝ}
    (hp_pos : ∀ x, 0 < p x) (hr_pos : ∀ y, 0 < r y)
    (hw : IsCondChannel w) (hw_pos : ∀ x y, 0 < w x y)
    (hstat : ∀ x y,
      p x * (1 + Real.log (w x y) - Real.log (r y)) + alpha x + lam * p x * d x y = 0) :
    w = gibbsChannel r d lam := by
  funext x y
  have hform : ∀ k : Y,
      w x k = Real.exp (-alpha x / p x - 1) * (Real.exp (-lam * d x k) * r k) := fun k ↦ by
    have h := (rdLagrangian_w_stationarity_iff (hp_pos x) (hr_pos k) (hw_pos x k)).mp (hstat x k)
    linarith
  have hsum : Real.exp (-alpha x / p x - 1) * (∑ k : Y, Real.exp (-lam * d x k) * r k) = 1 := by
    calc Real.exp (-alpha x / p x - 1) * (∑ k : Y, Real.exp (-lam * d x k) * r k)
        = ∑ k : Y, Real.exp (-alpha x / p x - 1) * (Real.exp (-lam * d x k) * r k) :=
          Finset.mul_sum ..
      _ = ∑ k : Y, w x k := Finset.sum_congr rfl fun k _ ↦ (hform k).symm
      _ = 1 := (hw x).sum_eq_one
  have hcoeff : Real.exp (-alpha x / p x - 1) =
      (∑ k : Y, Real.exp (-lam * d x k) * r k)⁻¹ :=
    eq_inv_of_mul_eq_one_left hsum
  rw [hform y, hcoeff, gibbsChannel_apply, inv_mul_eq_div]

/-- Partial derivative of the RD Lagrangian `rdLagrangian` with respect to entry `r y₀`. -/
theorem hasDerivAt_rdLagrangian_r [Fintype X] [Fintype Y] [DecidableEq Y]
    (p : X → ℝ) (d : X → Y → ℝ) (D : ℝ) (w : X → Y → ℝ) (r : Y → ℝ)
    (eta : ℝ) (alpha : X → ℝ) (lam : ℝ) (y₀ : Y) (hr₀ : 0 < r y₀) :
    HasDerivAt
      (fun t ↦ rdLagrangian p d D w (Function.update r y₀ t) eta alpha lam)
      (-marginalOutput p w y₀ / r y₀ + eta) (r y₀) := by
  simp_rw [rdLagrangian_def]
  have h1 := hasDerivAt_rdObjective_r p w r y₀ hr₀
  have h2 := hasDerivAt_sum_eta_r r eta y₀
  have h3 := hasDerivAt_const (r y₀) (∑ x : X, alpha x * ((∑ y : Y, w x y) - 1))
  have h4 := hasDerivAt_const (r y₀) (lam * (expectedDistortion p w d - D))
  convert ((h1.fun_add h2).fun_add h3).fun_add h4 using 1
  ring

/-- Characterization of first-order `r`-stationarity for the RD Lagrangian. -/
theorem rdLagrangian_r_stationarity_iff [Fintype X] {p : X → ℝ} {w : X → Y → ℝ} {r : Y → ℝ}
    {eta : ℝ} {y₀ : Y} (hr₀ : 0 < r y₀) (heta : eta ≠ 0) :
    -marginalOutput p w y₀ / r y₀ + eta = 0 ↔ r y₀ = marginalOutput p w y₀ / eta := by
  have hr_ne : r y₀ ≠ 0 := hr₀.ne'
  rw [neg_div]
  constructor <;> intro h
  · have h1 : marginalOutput p w y₀ / r y₀ = eta := by linarith
    have hm : marginalOutput p w y₀ = eta * r y₀ := (div_eq_iff hr_ne).mp h1
    exact (eq_div_iff heta).mpr (by linarith)
  · have hm : marginalOutput p w y₀ = r y₀ * eta := ((eq_div_iff heta).mp h).symm
    rw [hm, mul_div_cancel_left₀ _ hr_ne]
    ring

/-- Partial derivative of the DR Lagrangian `drLagrangian` with respect to entry `w x₀ y₀`. -/
theorem hasDerivAt_drLagrangian_w [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    (p : X → ℝ) (d : X → Y → ℝ) (R : ℝ) (w : X → Y → ℝ) (r : Y → ℝ)
    (eta : ℝ) (alpha : X → ℝ) (zeta : ℝ) (x₀ : X) (y₀ : Y) (hw₀ : 0 < w x₀ y₀) :
    HasDerivAt
      (fun t ↦ drLagrangian p d R (Function.update w x₀ (Function.update (w x₀) y₀ t))
        r eta alpha zeta)
      (zeta * p x₀ * (1 + Real.log (w x₀ y₀) - Real.log (r y₀)) + alpha x₀ + p x₀ * d x₀ y₀)
      (w x₀ y₀) := by
  simp_rw [drLagrangian_def]
  have h1 := ((hasDerivAt_rdObjective_w p w r x₀ y₀ hw₀).sub_const R).const_mul zeta
  have h2 := hasDerivAt_const (w x₀ y₀) (eta * ((∑ y : Y, r y) - 1))
  have h3 := hasDerivAt_sum_alpha_w w alpha x₀ y₀
  have h4 := hasDerivAt_expectedDistortion_w p w d x₀ y₀
  convert ((h1.fun_add h2).fun_add h3).fun_add h4 using 1
  ring

/-- Characterization of first-order `w`-stationarity for the DR Lagrangian. -/
theorem drLagrangian_w_stationarity_iff {p : X → ℝ} {d : X → Y → ℝ} {w : X → Y → ℝ}
    {r : Y → ℝ} {alpha : X → ℝ} {zeta : ℝ} {x₀ : X} {y₀ : Y}
    (hzeta : 0 < zeta) (hp₀ : 0 < p x₀) (hr₀ : 0 < r y₀) (hw₀ : 0 < w x₀ y₀) :
    zeta * p x₀ * (1 + Real.log (w x₀ y₀) - Real.log (r y₀)) + alpha x₀ + p x₀ * d x₀ y₀ = 0 ↔
      w x₀ y₀ =
        Real.exp (-alpha x₀ / (zeta * p x₀) - 1) * Real.exp (-(1 / zeta) * d x₀ y₀) * r y₀ := by
  have hzp_pos : 0 < zeta * p x₀ := mul_pos hzeta hp₀
  have hzp_ne : zeta * p x₀ ≠ 0 := hzp_pos.ne'
  have hz_ne : zeta ≠ 0 := hzeta.ne'
  have hlog_iff :
      zeta * p x₀ * (1 + Real.log (w x₀ y₀) - Real.log (r y₀)) + alpha x₀ + p x₀ * d x₀ y₀ = 0 ↔
        Real.log (w x₀ y₀) =
          (-alpha x₀ / (zeta * p x₀) - 1) + (-(1 / zeta) * d x₀ y₀) + Real.log (r y₀) := by
    constructor <;> intro h
    · field_simp [hzp_ne, hz_ne]
      linarith
    · have hmul : (zeta * p x₀) * Real.log (w x₀ y₀) =
          (zeta * p x₀) *
            ((-alpha x₀ / (zeta * p x₀) - 1) + (-(1 / zeta) * d x₀ y₀) + Real.log (r y₀)) :=
        congrArg ((zeta * p x₀) * ·) h
      have hdiv1 : (zeta * p x₀) * (-alpha x₀ / (zeta * p x₀)) = -alpha x₀ :=
        mul_div_cancel₀ _ hzp_ne
      have hdiv2 : (zeta * p x₀) * (-(1 / zeta) * d x₀ y₀) = -(p x₀ * d x₀ y₀) := by
        field_simp [hz_ne]
      linarith
  rw [hlog_iff, ← Real.exp_eq_exp, Real.exp_log hw₀, Real.exp_add, Real.exp_add, Real.exp_log hr₀]

/-- Any strictly positive conditional channel satisfying the DR Lagrangian `w`-stationarity
equations everywhere equals `gibbsChannel r d (1 / zeta)`. -/
theorem drLagrangian_w_stationary_eq_gibbsChannel [Fintype Y]
    {p : X → ℝ} {d : X → Y → ℝ} {w : X → Y → ℝ}
    {r : Y → ℝ} {alpha : X → ℝ} {zeta : ℝ}
    (hzeta : 0 < zeta) (hp_pos : ∀ x, 0 < p x) (hr_pos : ∀ y, 0 < r y)
    (hw : IsCondChannel w) (hw_pos : ∀ x y, 0 < w x y)
    (hstat : ∀ x y,
      zeta * p x * (1 + Real.log (w x y) - Real.log (r y)) + alpha x + p x * d x y = 0) :
    w = gibbsChannel r d (1 / zeta) := by
  funext x y
  have hform : ∀ k : Y,
      w x k =
        Real.exp (-alpha x / (zeta * p x) - 1) * (Real.exp (-(1 / zeta) * d x k) * r k) :=
    fun k ↦ by
      have h := (drLagrangian_w_stationarity_iff hzeta (hp_pos x) (hr_pos k) (hw_pos x k)).mp
        (hstat x k)
      linarith
  have hsum :
      Real.exp (-alpha x / (zeta * p x) - 1) *
        (∑ k : Y, Real.exp (-(1 / zeta) * d x k) * r k) = 1 := by
    calc Real.exp (-alpha x / (zeta * p x) - 1) *
            (∑ k : Y, Real.exp (-(1 / zeta) * d x k) * r k)
        = ∑ k : Y,
            Real.exp (-alpha x / (zeta * p x) - 1) * (Real.exp (-(1 / zeta) * d x k) * r k) :=
          Finset.mul_sum ..
      _ = ∑ k : Y, w x k := Finset.sum_congr rfl fun k _ ↦ (hform k).symm
      _ = 1 := (hw x).sum_eq_one
  have hcoeff : Real.exp (-alpha x / (zeta * p x) - 1) =
      (∑ k : Y, Real.exp (-(1 / zeta) * d x k) * r k)⁻¹ :=
    eq_inv_of_mul_eq_one_left hsum
  rw [hform y, hcoeff, gibbsChannel_apply, inv_mul_eq_div]

/-- Partial derivative of the DR Lagrangian `drLagrangian` with respect to entry `r y₀`. -/
theorem hasDerivAt_drLagrangian_r [Fintype X] [Fintype Y] [DecidableEq Y]
    (p : X → ℝ) (d : X → Y → ℝ) (R : ℝ) (w : X → Y → ℝ) (r : Y → ℝ)
    (eta : ℝ) (alpha : X → ℝ) (zeta : ℝ) (y₀ : Y) (hr₀ : 0 < r y₀) :
    HasDerivAt
      (fun t ↦ drLagrangian p d R w (Function.update r y₀ t) eta alpha zeta)
      (-zeta * marginalOutput p w y₀ / r y₀ + eta) (r y₀) := by
  simp_rw [drLagrangian_def]
  have h1 := ((hasDerivAt_rdObjective_r p w r y₀ hr₀).sub_const R).const_mul zeta
  have h2 := hasDerivAt_sum_eta_r r eta y₀
  have h3 := hasDerivAt_const (r y₀) (∑ x : X, alpha x * ((∑ y : Y, w x y) - 1))
  have h4 := hasDerivAt_const (r y₀) (expectedDistortion p w d)
  convert ((h1.fun_add h2).fun_add h3).fun_add h4 using 1
  ring

/-- Characterization of first-order `r`-stationarity for the DR Lagrangian. -/
theorem drLagrangian_r_stationarity_iff [Fintype X] {p : X → ℝ} {w : X → Y → ℝ} {r : Y → ℝ}
    {eta zeta : ℝ} {y₀ : Y} (hr₀ : 0 < r y₀) (heta : eta ≠ 0) :
    -zeta * marginalOutput p w y₀ / r y₀ + eta = 0 ↔
      r y₀ = zeta * marginalOutput p w y₀ / eta := by
  have hr_ne : r y₀ ≠ 0 := hr₀.ne'
  have hneg : -zeta * marginalOutput p w y₀ / r y₀ =
      -(zeta * marginalOutput p w y₀ / r y₀) := by ring
  rw [hneg]
  constructor <;> intro h
  · have h1 : zeta * marginalOutput p w y₀ / r y₀ = eta := by linarith
    have hm : zeta * marginalOutput p w y₀ = eta * r y₀ := (div_eq_iff hr_ne).mp h1
    exact (eq_div_iff heta).mpr (by linarith)
  · have hm : zeta * marginalOutput p w y₀ = r y₀ * eta := ((eq_div_iff heta).mp h).symm
    rw [hm, mul_div_cancel_left₀ _ hr_ne]
    ring

end LagrangianStationarity

end Papers.arxiv_2305_02650

end
