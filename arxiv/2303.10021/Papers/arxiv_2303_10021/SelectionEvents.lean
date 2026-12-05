module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Zhengying Lou, Baha Eddine Youcef Belmekki, and Mohamed-Slim Alouini, "Coverage Analysis of
Hybrid RF/THz Networks With Best Relay Selection", arXiv:2303.10021 (v1),
https://arxiv.org/abs/2303.10021. Original paper copyright (c) 2023 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2303_10021.Association
public import TauCeti.Analysis.SpecialFunctions.Exp.Negative

import PaperLib.Probability.StochasticGeometry.CampbellMecke.Basic
import PaperLib.Probability.StochasticGeometry.CampbellMecke.Mecke
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.MeasureTheory.Measure.IntegerValued.Selection
import TauCeti.Probability.PointProcess.Poisson.IntegerValued

/-!
# HRS Selection Exclusivity, Branch Integrability, and Point-Process Counting Lemmas

This module establishes `[0, 1]` bounds for the relay-to-destination link success probabilities,
proves improper integrability of the whole-plane and finite-disc HRS coverage integrands on
`(0, ∞)`, proves mutual exclusivity of the RF-selected and THz-selected coverage events
`hrsRFCoveredOn` and `hrsTHzCoveredOn`, and provides the measurable ball-counting and bivariate
Slivnyak--Mecke indicator identities used to evaluate the branch selection probabilities.

## Main declarations

- `Papers.«arxiv-2303.10021».rfLinkSuccessProb_nonneg`,
  `Papers.«arxiv-2303.10021».rfLinkSuccessProb_le_one`,
  `Papers.«arxiv-2303.10021».thzLinkSuccessProb_nonneg`,
  `Papers.«arxiv-2303.10021».thzLinkSuccessProb_le_one`: `[0, 1]` bounds for relay-to-$D$ link
  success probabilities.
- `Papers.«arxiv-2303.10021».integrableOn_rfCoverageBranch_Ioi`,
  `Papers.«arxiv-2303.10021».integrableOn_thzCoverageBranch_Ioi`,
  `Papers.«arxiv-2303.10021».integrableOn_rfCoverageDiscBranch_Ioi`,
  `Papers.«arxiv-2303.10021».integrableOn_thzCoverageDiscBranch_Ioi`: improper integrability of
  the RF and THz coverage branches on `(0, ∞)`.
- `Papers.«arxiv-2303.10021».disjoint_hrsRFCoveredOn_hrsTHzCoveredOn`: mutual exclusivity of the
  RF-selected and THz-selected HRS coverage events.
- `Papers.«arxiv-2303.10021».closedBallCountAt`,
  `Papers.«arxiv-2303.10021».ballCountAtRadius`,
  `Papers.«arxiv-2303.10021».indicator_hrsCovered_eq_lintegral`,
  `Papers.«arxiv-2303.10021».lintegral_mecke_pair_indicator`: measurable ball-counting functionals
  and bivariate Slivnyak--Mecke indicator evaluation.

## Source correspondence

- `main.tex` (`arXiv:2303.10021v1`), Section II.C
  (`\label{section2}`) and Section III (`\label{theorem}`, Eqs. (21)--(22)).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal NNReal Real Topology

namespace Papers.arxiv_2303_10021

/-! ### Link success bounds and improper integrability of coverage branches -/

/-- Nonnegativity of `rfLinkSuccessProb net ρ` for all `ρ : ℝ`. -/
theorem rfLinkSuccessProb_nonneg (net : HybridRelayNetwork) (ρ : ℝ) :
    0 ≤ rfLinkSuccessProb net ρ := by
  rw [rfLinkSuccessProb_def]
  exact Real.exp_nonneg _

/-- Upper bound `rfLinkSuccessProb net ρ ≤ 1` for `0 ≤ ρ`. -/
theorem rfLinkSuccessProb_le_one (net : HybridRelayNetwork) (hpos : net.Positive) {ρ : ℝ}
    (hρ : 0 ≤ ρ) : rfLinkSuccessProb net ρ ≤ 1 := by
  rcases (HybridRelayNetwork.positive_iff net).mp hpos with ⟨hrf, _, _, _, hyTh⟩
  rcases (RFParams.positive_iff net.rf).mp hrf with ⟨heps, hgain, _, _, hbw, hnoise, _⟩
  have hgam : 0 < net.rf.gamma := net.rf.gamma_pos hrf
  have hτ : 0 < rateThreshold net.rf.bw net.yTh := rateThreshold_pos hbw hyTh
  rw [rfLinkSuccessProb_def, Real.exp_le_one_iff]
  have hnum : 0 ≤ rateThreshold net.rf.bw net.yTh * ρ ^ net.rf.beta * net.rf.noise :=
    mul_nonneg (mul_nonneg hτ.le (Real.rpow_nonneg hρ _)) hnoise.le
  have hden : 0 < net.rf.eps * net.rf.gain * net.rf.gamma := by positivity
  rw [neg_mul, neg_mul, neg_div, neg_nonpos]
  exact div_nonneg hnum hden.le

/-- Nonnegativity of `thzLinkSuccessProb net ρ` for all `ρ : ℝ`. -/
theorem thzLinkSuccessProb_nonneg (net : HybridRelayNetwork) (ρ : ℝ) :
    0 ≤ thzLinkSuccessProb net ρ := by
  rw [thzLinkSuccessProb_def]
  exact Real.regularizedUpperGamma_nonneg _ _

/-- Upper bound `thzLinkSuccessProb net ρ ≤ 1` for all `ρ : ℝ`. -/
theorem thzLinkSuccessProb_le_one (net : HybridRelayNetwork) (ρ : ℝ) :
    thzLinkSuccessProb net ρ ≤ 1 := by
  rw [thzLinkSuccessProb_def]
  exact Real.regularizedUpperGamma_le_one _ _

private lemma continuousOn_rfLinkSuccessProb (net : HybridRelayNetwork) (hpos : net.Positive) :
    ContinuousOn (rfLinkSuccessProb net) (Ioi 0) := by
  have hβ : 0 < net.rf.beta :=
    (RFParams.positive_iff net.rf).mp ((HybridRelayNetwork.positive_iff net).mp hpos).1 |>.2.2.2.1
  rw [funext (rfLinkSuccessProb_def net)]
  refine Real.continuous_exp.continuousOn.comp ?_ (mapsTo_univ _ _)
  refine ContinuousOn.div_const ?_ _
  refine ContinuousOn.mul ?_ continuousOn_const
  exact continuousOn_const.mul (continuousOn_id.rpow_const fun _ _ ↦ Or.inr hβ.le)

private lemma continuousOn_thzLinkSuccessProb (net : HybridRelayNetwork) (hpos : net.Positive) :
    ContinuousOn (thzLinkSuccessProb net) (Ioi 0) := by
  have hα : 0 < net.thz.alpha :=
    (THzParams.positive_iff net.thz).mp ((HybridRelayNetwork.positive_iff net).mp hpos).2.1
      |>.2.2.2.2.1
  rw [funext (thzLinkSuccessProb_def net)]
  refine (Real.continuous_regularizedUpperGamma net.thz.mu).continuousOn.comp ?_ (mapsTo_univ _ _)
  refine continuousOn_const.mul (ContinuousOn.rpow_const ?_ fun _ _ ↦ Or.inr (half_pos hα).le)
  refine ((continuousOn_const.mul (continuousOn_id.pow 2)).mul continuousOn_const).div ?_ ?_
  · exact continuousOn_const.mul
      (Real.continuous_exp.continuousOn.comp (continuousOn_const.mul continuousOn_id)
        (mapsTo_univ _ _))
  · intro ρ _
    rcases (HybridRelayNetwork.positive_iff net).mp hpos with ⟨_, hthz, _, _, _⟩
    rcases (THzParams.positive_iff net.thz).mp hthz with ⟨heps, hgain, _, _, _, _, _, _, _⟩
    have hgam : 0 < net.thz.gamma := net.thz.gamma_pos hthz
    positivity

private lemma prod_le_one_of_bounds {a b : ℝ} (ha : a ≤ 1) (hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
    a * b ≤ 1 :=
  calc a * b ≤ 1 * b := mul_le_mul_of_nonneg_right ha hb0
    _ = b := one_mul b
    _ ≤ 1 := hb1

/-- Improper integrability of the whole-plane RF coverage branch on `(0, ∞)`. -/
theorem integrableOn_rfCoverageBranch_Ioi (net : HybridRelayNetwork) (hpos : net.Positive) :
    IntegrableOn
      (fun ρ ↦ rfDistPDF net ρ * rfLinkSuccessProb net ρ * rfAssocProb net ρ) (Ioi 0) := by
  have heq : (fun ρ ↦ rfDistPDF net ρ * rfLinkSuccessProb net ρ * rfAssocProb net ρ) =
      fun ρ ↦ (rfLinkSuccessProb net ρ * rfAssocProb net ρ) * rfDistPDF net ρ := by
    ext ρ; ring
  rw [heq]
  refine (integrableOn_rfDistPDF_Ioi net hpos).bdd_mul (c := 1) ?_ ?_
  · exact ((continuousOn_rfLinkSuccessProb net hpos).mul
      (continuousOn_rfAssocProb net hpos)).aestronglyMeasurable measurableSet_Ioi
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with ρ hρ
    rw [Real.norm_of_nonneg (mul_nonneg (rfLinkSuccessProb_nonneg net ρ)
      (rfAssocProb_nonneg net hpos ρ))]
    exact prod_le_one_of_bounds (rfLinkSuccessProb_le_one net hpos hρ.out.le)
      (rfAssocProb_nonneg net hpos ρ) (rfAssocProb_le_one net hpos hρ.out)

/-- Improper integrability of the whole-plane THz coverage branch on `(0, ∞)`. -/
theorem integrableOn_thzCoverageBranch_Ioi (net : HybridRelayNetwork) (hpos : net.Positive) :
    IntegrableOn
      (fun ρ ↦ thzDistPDF net ρ * thzAssocProb net ρ * thzLinkSuccessProb net ρ) (Ioi 0) := by
  have heq : (fun ρ ↦ thzDistPDF net ρ * thzAssocProb net ρ * thzLinkSuccessProb net ρ) =
      fun ρ ↦ (thzAssocProb net ρ * thzLinkSuccessProb net ρ) * thzDistPDF net ρ := by
    ext ρ; ring
  rw [heq]
  refine (integrableOn_thzDistPDF_Ioi net hpos).bdd_mul (c := 1) ?_ ?_
  · exact ((continuousOn_thzAssocProb net hpos).mul
      (continuousOn_thzLinkSuccessProb net hpos)).aestronglyMeasurable measurableSet_Ioi
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with ρ hρ
    rw [Real.norm_of_nonneg (mul_nonneg (thzAssocProb_nonneg net hpos ρ)
      (thzLinkSuccessProb_nonneg net ρ))]
    exact prod_le_one_of_bounds (thzAssocProb_le_one net hpos hρ.out)
      (thzLinkSuccessProb_nonneg net ρ) (thzLinkSuccessProb_le_one net ρ)

/-- Improper integrability of the finite-disc RF coverage branch on `(0, ∞)`. -/
theorem integrableOn_rfCoverageDiscBranch_Ioi (net : HybridRelayNetwork) (hpos : net.Positive) :
    IntegrableOn
      (fun ρ ↦ rfDistPDF net ρ * rfLinkSuccessProb net ρ * rfAssocProbDisc net ρ) (Ioi 0) := by
  have heq : (fun ρ ↦ rfDistPDF net ρ * rfLinkSuccessProb net ρ * rfAssocProbDisc net ρ) =
      fun ρ ↦ (rfLinkSuccessProb net ρ * rfAssocProbDisc net ρ) * rfDistPDF net ρ := by
    ext ρ; ring
  rw [heq]
  refine (integrableOn_rfDistPDF_Ioi net hpos).bdd_mul (c := 1) ?_ ?_
  · exact ((continuousOn_rfLinkSuccessProb net hpos).mul
      (continuousOn_rfAssocProbDisc net hpos)).aestronglyMeasurable measurableSet_Ioi
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with ρ hρ
    rw [Real.norm_of_nonneg (mul_nonneg (rfLinkSuccessProb_nonneg net ρ)
      (rfAssocProbDisc_nonneg net hpos ρ))]
    exact prod_le_one_of_bounds (rfLinkSuccessProb_le_one net hpos hρ.out.le)
      (rfAssocProbDisc_nonneg net hpos ρ) (rfAssocProbDisc_le_one net hpos hρ.out)

/-- Improper integrability of the finite-disc THz coverage branch on `(0, ∞)`. -/
theorem integrableOn_thzCoverageDiscBranch_Ioi (net : HybridRelayNetwork) (hpos : net.Positive) :
    IntegrableOn
      (fun ρ ↦ thzDistPDF net ρ * thzAssocProbDisc net ρ * thzLinkSuccessProb net ρ) (Ioi 0) := by
  have heq : (fun ρ ↦ thzDistPDF net ρ * thzAssocProbDisc net ρ * thzLinkSuccessProb net ρ) =
      fun ρ ↦ (thzAssocProbDisc net ρ * thzLinkSuccessProb net ρ) * thzDistPDF net ρ := by
    ext ρ; ring
  rw [heq]
  refine (integrableOn_thzDistPDF_Ioi net hpos).bdd_mul (c := 1) ?_ ?_
  · exact ((continuousOn_thzAssocProbDisc net hpos).mul
      (continuousOn_thzLinkSuccessProb net hpos)).aestronglyMeasurable measurableSet_Ioi
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with ρ hρ
    rw [Real.norm_of_nonneg (mul_nonneg (thzAssocProbDisc_nonneg net hpos ρ)
      (thzLinkSuccessProb_nonneg net ρ))]
    exact prod_le_one_of_bounds (thzAssocProbDisc_le_one net hpos hρ.out)
      (thzLinkSuccessProb_nonneg net ρ) (thzLinkSuccessProb_le_one net ρ)

/-! ### Mutual exclusivity of RF and THz selection events -/

private lemma le_of_edist_le_ofReal_nearestRelayDist {Φ : Measure (EuclideanSpace ℝ (Fin 2))}
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ Φ.support) {r : ℝ} (hr : 0 < r)
    (hlt : ENNReal.ofReal r < nearestRelayDist Φ) : r < ‖x‖ := by
  have hle : nearestRelayDist Φ ≤ edist x 0 := by
    rw [nearestRelayDist_def]
    exact sInf_le ⟨x, hx, rfl⟩
  have hlt' : ENNReal.ofReal r < ENNReal.ofReal ‖x‖ := by
    rw [← dist_zero_right, ← edist_dist]
    exact hlt.trans_le hle
  exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hr.le).mp hlt'

private lemma mem_support_reliableLocations_of_dirac
    {n : Measure (EuclideanSpace ℝ (Fin 2) × ℝ)} {p : EuclideanSpace ℝ (Fin 2) × ℝ}
    (hdir : n.restrict (Metric.closedBall 0 ‖p.1‖ ×ˢ Set.univ) = Measure.dirac p) :
    p.1 ∈ (reliableLocations n).support := by
  have hp_meas : n {p} ≠ 0 := by
    intro h0
    have h1 : (n.restrict (Metric.closedBall 0 ‖p.1‖ ×ˢ Set.univ)) {p} = 0 :=
      le_antisymm ((Measure.restrict_apply_le _ _).trans h0.le) bot_le
    rw [hdir, Measure.dirac_apply_of_mem (mem_singleton p)] at h1
    exact one_ne_zero h1
  by_contra hnot
  obtain ⟨U, hU_nhds, hU0⟩ := Measure.notMem_support_iff_exists.mp hnot
  have hloc0 : reliableLocations n {p.1} = 0 :=
    measure_mono_null (singleton_subset_iff.mpr (mem_of_mem_nhds hU_nhds)) hU0
  rw [reliableLocations_def,
    Measure.map_apply measurable_fst (measurableSet_singleton p.1)] at hloc0
  exact hp_meas (measure_mono_null (fun q hq ↦ by rw [mem_singleton_iff.mp hq]; rfl) hloc0)

/-- Mutual exclusivity of the RF-selected and THz-selected HRS coverage events:
`hrsRFCoveredOn net A nRF nTHz` and `hrsTHzCoveredOn net A nRF nTHz` cannot hold simultaneously. -/
theorem disjoint_hrsRFCoveredOn_hrsTHzCoveredOn (net : HybridRelayNetwork) (hpos : net.Positive)
    (A : Set (EuclideanSpace ℝ (Fin 2))) (nRF nTHz : Measure (EuclideanSpace ℝ (Fin 2) × ℝ)) :
    ¬(hrsRFCoveredOn net A nRF nTHz ∧ hrsTHzCoveredOn net A nRF nTHz) := by
  intro h
  obtain ⟨p, hp_dir, hp_pos, _, hp_rR2T, _⟩ := (hrsRFCoveredOn_def _ _ _ _).mp h.1
  obtain ⟨q, hq_dir, hq_pos, _, hq_rT2R, _⟩ := (hrsTHzCoveredOn_def _ _ _ _).mp h.2
  have hp_supp : p.1 ∈ (reliableLocations nRF).support :=
    mem_support_reliableLocations_of_dirac hp_dir
  have hq_supp : q.1 ∈ (reliableLocations nTHz).support :=
    mem_support_reliableLocations_of_dirac hq_dir
  have h1 : rR2T net ‖p.1‖ < ‖q.1‖ :=
    le_of_edist_le_ofReal_nearestRelayDist hq_supp (rR2T_pos net hpos hp_pos) hp_rR2T
  have h2 : rT2R net ‖q.1‖ < ‖p.1‖ :=
    le_of_edist_le_ofReal_nearestRelayDist hp_supp (rT2R_pos net hpos hq_pos) hq_rT2R
  have h3 : ‖q.1‖ < rR2T net ‖p.1‖ := by
    calc ‖q.1‖ = rR2T net (rT2R net ‖q.1‖) := (rR2T_rT2R net hpos hq_pos).symm
      _ < rR2T net ‖p.1‖ :=
        rR2T_strictMonoOn net hpos (rT2R_pos net hpos hq_pos) hp_pos h2
  linarith

/-! ### Measurable ball-counting functionals and bivariate Mecke evaluation -/

/-- Rational outer approximation to the number of marked points in `closedBall 0 ‖p.1‖ × univ`. -/
def closedBallCountAt (p : EuclideanSpace ℝ (Fin 2) × ℝ)
    (μ : Measure (EuclideanSpace ℝ (Fin 2) × ℝ)) : ℝ≥0∞ :=
  ⨅ q : ℚ, if ‖p.1‖ < (q : ℝ) then μ (Metric.closedBall 0 (q : ℝ) ×ˢ Set.univ) else ∞

/-- Unfolding lemma for `closedBallCountAt`. -/
theorem closedBallCountAt_def (p : EuclideanSpace ℝ (Fin 2) × ℝ)
    (μ : Measure (EuclideanSpace ℝ (Fin 2) × ℝ)) :
    closedBallCountAt p μ =
      ⨅ q : ℚ, if ‖p.1‖ < (q : ℝ) then μ (Metric.closedBall 0 (q : ℝ) ×ˢ Set.univ) else ∞ := by
  rfl

/-- Joint measurability of `closedBallCountAt` in `(p, μ)`. -/
theorem measurable_closedBallCountAt :
    Measurable fun x : (EuclideanSpace ℝ (Fin 2) × ℝ) × Measure (EuclideanSpace ℝ (Fin 2) × ℝ) ↦
      closedBallCountAt x.1 x.2 := by
  simp_rw [closedBallCountAt_def]
  refine Measurable.iInf fun q : ℚ ↦ ?_
  have hnorm : Measurable fun x : (EuclideanSpace ℝ (Fin 2) × ℝ) ×
      Measure (EuclideanSpace ℝ (Fin 2) × ℝ) ↦ ‖x.1.1‖ :=
    (continuous_norm.comp continuous_fst).measurable.comp measurable_fst
  have hset : MeasurableSet
      {x : (EuclideanSpace ℝ (Fin 2) × ℝ) × Measure (EuclideanSpace ℝ (Fin 2) × ℝ) |
        ‖x.1.1‖ < (q : ℝ)} :=
    measurableSet_lt hnorm measurable_const
  have hfun : Measurable fun x :
      (EuclideanSpace ℝ (Fin 2) × ℝ) × Measure (EuclideanSpace ℝ (Fin 2) × ℝ) ↦
      x.2 (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) (q : ℝ) ×ˢ Set.univ) :=
    (Measure.measurable_coe (measurableSet_closedBall.prod MeasurableSet.univ)).comp measurable_snd
  exact Measurable.ite hset hfun measurable_const

/-- Evaluation of `closedBallCountAt p μ` when `reliableLocations μ` is locally finite. -/
theorem closedBallCountAt_eq (p : EuclideanSpace ℝ (Fin 2) × ℝ)
    {μ : Measure (EuclideanSpace ℝ (Fin 2) × ℝ)}
    (hlf : IsLocallyFiniteMeasure (reliableLocations μ)) :
    closedBallCountAt p μ = μ (Metric.closedBall 0 ‖p.1‖ ×ˢ Set.univ) := by
  apply le_antisymm
  · obtain ⟨q₀, hq₀_gt, _⟩ := exists_rat_btwn (lt_add_one ‖p.1‖)
    have hrat (n : ℕ) : ∃ q : ℚ, ‖p.1‖ < (q : ℝ) ∧ (q : ℝ) < ‖p.1‖ + (1 : ℝ) / (n + 1) :=
      exists_rat_btwn (by linarith [show (0 : ℝ) < 1 / (n + 1) by positivity])
    let u₀ : ℕ → ℚ := fun n ↦ Classical.choose (hrat n)
    have hu₀_gt : ∀ n, ‖p.1‖ < (u₀ n : ℝ) := fun n ↦ (Classical.choose_spec (hrat n)).1
    have hu₀_lt : ∀ n, (u₀ n : ℝ) < ‖p.1‖ + (1 : ℝ) / (n + 1) := fun n ↦
      (Classical.choose_spec (hrat n)).2
    let u : ℕ → ℚ := fun n ↦ (Finset.Iic n).inf' Finset.nonempty_Iic u₀
    have hu_gt : ∀ n, ‖p.1‖ < (u n : ℝ) := fun n ↦ by
      obtain ⟨k, _, hkeq⟩ := (Finset.Iic n).exists_mem_eq_inf' Finset.nonempty_Iic u₀
      change ‖p.1‖ < (((Finset.Iic n).inf' Finset.nonempty_Iic u₀ : ℚ) : ℝ)
      rw [hkeq]
      exact hu₀_gt k
    have hu_le_u₀ : ∀ n, u n ≤ u₀ n := fun n ↦
      Finset.inf'_le u₀ (Finset.mem_Iic.mpr le_rfl)
    have hu_lt : ∀ n, (u n : ℝ) < ‖p.1‖ + (1 : ℝ) / (n + 1) := fun n ↦
      lt_of_le_of_lt (Rat.cast_mono (hu_le_u₀ n)) (hu₀_lt n)
    have hu_anti : Antitone u := fun m n hmn ↦
      Finset.inf'_mono u₀ (Finset.Iic_subset_Iic.mpr hmn) Finset.nonempty_Iic
    let B : ℕ → Set (EuclideanSpace ℝ (Fin 2) × ℝ) := fun n ↦
      Metric.closedBall 0 (u n : ℝ) ×ˢ Set.univ
    have hB_meas : ∀ n, MeasurableSet (B n) := fun _ ↦
      measurableSet_closedBall.prod MeasurableSet.univ
    have hB_anti : Antitone B := fun m n hmn ↦
      Set.prod_mono (Metric.closedBall_subset_closedBall (Rat.cast_mono (hu_anti hmn))) Subset.rfl
    have hB_fin : ∃ n, μ (B n) ≠ ∞ := by
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hq₀_gt)
      refine ⟨n, ?_⟩
      have hsub : B n ⊆ Metric.closedBall 0 (q₀ : ℝ) ×ˢ Set.univ :=
        Set.prod_mono (Metric.closedBall_subset_closedBall (by linarith [hu_lt n])) Subset.rfl
      have hpre : Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) (q₀ : ℝ) ×ˢ
          (Set.univ : Set ℝ) = Prod.fst ⁻¹' Metric.closedBall 0 (q₀ : ℝ) := by ext y; simp
      have hq₀_fin : μ (Metric.closedBall 0 (q₀ : ℝ) ×ˢ Set.univ) < ∞ := by
        rw [hpre, ← Measure.map_apply measurable_fst measurableSet_closedBall,
          ← reliableLocations_def]
        exact (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) (q₀ : ℝ)).measure_lt_top
      exact ((measure_mono hsub).trans_lt hq₀_fin).ne
    have hiInter : ⋂ n, B n = Metric.closedBall 0 ‖p.1‖ ×ˢ Set.univ := by
      ext ⟨x, z⟩
      simp only [mem_iInter, B, mem_prod, mem_univ, and_true, Metric.mem_closedBall,
        dist_zero_right]
      refine ⟨fun hx ↦ le_of_forall_pos_le_add fun ε hε ↦ ?_, fun hx n ↦ hx.trans (hu_gt n).le⟩
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
      linarith [hx n, hu_lt n]
    have htend := tendsto_measure_iInter_atTop
      (fun n ↦ (hB_meas n).nullMeasurableSet) hB_anti hB_fin
    rw [hiInter] at htend
    have hinf_le : (⨅ n : ℕ, μ (B n)) ≤ μ (Metric.closedBall 0 ‖p.1‖ ×ˢ Set.univ) :=
      ge_of_tendsto' htend fun n ↦ iInf_le_of_le n le_rfl
    rw [closedBallCountAt_def]
    calc
      (⨅ q : ℚ, if ‖p.1‖ < (q : ℝ) then μ (Metric.closedBall 0 (q : ℝ) ×ˢ Set.univ) else ∞)
        ≤ ⨅ n : ℕ, μ (B n) := by
          refine le_iInf fun n ↦ (iInf_le _ (u n)).trans ?_
          simp [B, hu_gt n]
      _ ≤ μ (Metric.closedBall 0 ‖p.1‖ ×ˢ Set.univ) := hinf_le
  · rw [closedBallCountAt_def]
    refine le_iInf fun q ↦ ?_
    split_ifs with hq
    · exact measure_mono (Set.prod_mono (Metric.closedBall_subset_closedBall hq.le) Subset.rfl)
    · exact le_top

/-- Evaluation of `closedBallCountAt p (μ + Measure.dirac p)`. -/
theorem closedBallCountAt_add_dirac (p : EuclideanSpace ℝ (Fin 2) × ℝ)
    {μ : Measure (EuclideanSpace ℝ (Fin 2) × ℝ)}
    (hlf : IsLocallyFiniteMeasure (reliableLocations μ)) :
    closedBallCountAt p (μ + Measure.dirac p) =
      μ (Metric.closedBall 0 ‖p.1‖ ×ˢ Set.univ) + 1 := by
  have hlf' : IsLocallyFiniteMeasure (reliableLocations (μ + Measure.dirac p)) :=
    ⟨fun x ↦ ⟨Metric.ball x 1, Metric.ball_mem_nhds x zero_lt_one, by
      rw [reliableLocations_def, Measure.map_add _ _ measurable_fst, add_apply,
        ← reliableLocations_def, Measure.map_apply measurable_fst measurableSet_ball]
      exact ENNReal.add_lt_top.mpr ⟨measure_ball_lt_top,
        (measure_mono (Set.subset_univ _)).trans_lt (by simp)⟩⟩⟩
  rw [closedBallCountAt_eq p hlf', add_apply,
    Measure.dirac_apply_of_mem (by simp [Metric.mem_closedBall])]

private lemma restrict_closedBall_eq_dirac_iff_of_atom
    {μ : Measure (EuclideanSpace ℝ (Fin 2) × ℝ)}
    {p : EuclideanSpace ℝ (Fin 2) × ℝ} (hp : 1 ≤ μ {p}) :
    μ.restrict (Metric.closedBall 0 ‖p.1‖ ×ˢ Set.univ) = Measure.dirac p ↔
      μ (Metric.closedBall 0 ‖p.1‖ ×ˢ Set.univ) ≤ 1 := by
  let B : Set (EuclideanSpace ℝ (Fin 2) × ℝ) := Metric.closedBall 0 ‖p.1‖ ×ˢ Set.univ
  have hpB : p ∈ B := by simp [B, Metric.mem_closedBall]
  constructor
  · intro hdir
    rw [← Measure.restrict_apply_univ, hdir, Measure.dirac_apply_of_mem (mem_univ p)]
  · intro hle
    have h1 : μ B = 1 := le_antisymm hle (hp.trans (measure_mono (singleton_subset_iff.mpr hpB)))
    have hp1 : μ {p} = 1 := le_antisymm ((measure_mono (singleton_subset_iff.mpr hpB)).trans hle) hp
    have hdiff : μ (B \ {p}) = 0 := by
      have hsum : μ (B \ {p}) + μ {p} = μ B := by
        rw [← measure_sdiff_add_inter B (measurableSet_singleton p),
          inter_eq_right.mpr (singleton_subset_iff.mpr hpB)]
      rw [hp1, h1] at hsum
      exact WithTop.add_right_cancel ENNReal.one_ne_top (hsum.trans (zero_add 1).symm)
    ext s hs
    rw [Measure.restrict_apply hs, Measure.dirac_apply' p hs]
    by_cases hps : p ∈ s
    · rw [indicator_of_mem hps]
      have hsub1 : {p} ⊆ s ∩ B := singleton_subset_iff.mpr ⟨hps, hpB⟩
      exact le_antisymm ((measure_mono inter_subset_right).trans h1.le)
        (hp1.symm.le.trans (measure_mono hsub1))
    · rw [indicator_of_notMem hps]
      have hsub : s ∩ B ⊆ B \ {p} := fun y hy ↦ ⟨hy.2, fun h ↦ hps (mem_singleton_iff.mp h ▸ hy.1)⟩
      exact measure_mono_null hsub hdiff

private lemma exists_unique_atom_of_closedBall_le_one
    {μ : Measure (EuclideanSpace ℝ (Fin 2) × ℝ)}
    {p₁ p₂ : EuclideanSpace ℝ (Fin 2) × ℝ} (hp₁ : 1 ≤ μ {p₁}) (hp₂ : 1 ≤ μ {p₂})
    (hle₁ : μ (Metric.closedBall 0 ‖p₁.1‖ ×ˢ Set.univ) ≤ 1)
    (hle₂ : μ (Metric.closedBall 0 ‖p₂.1‖ ×ˢ Set.univ) ≤ 1) :
    p₁ = p₂ := by
  by_contra hne
  have hdisj : Disjoint ({p₁} : Set (EuclideanSpace ℝ (Fin 2) × ℝ)) {p₂} :=
    disjoint_singleton.mpr hne
  rcases le_total ‖p₁.1‖ ‖p₂.1‖ with h12 | h21
  · have hsub : ({p₁} : Set _) ∪ {p₂} ⊆ Metric.closedBall 0 ‖p₂.1‖ ×ˢ Set.univ := by
      rintro y (rfl | rfl) <;> simp [Metric.mem_closedBall, h12]
    have h2 : (2 : ℝ≥0∞) ≤ μ (Metric.closedBall 0 ‖p₂.1‖ ×ˢ Set.univ) := by
      calc (2 : ℝ≥0∞) = 1 + 1 := by norm_num
        _ ≤ μ {p₁} + μ {p₂} := add_le_add hp₁ hp₂
        _ = μ ({p₁} ∪ {p₂}) := (measure_union hdisj (measurableSet_singleton p₂)).symm
        _ ≤ μ (Metric.closedBall 0 ‖p₂.1‖ ×ˢ Set.univ) := measure_mono hsub
    exact not_lt_of_ge hle₂ (lt_of_lt_of_le (by norm_num) h2)
  · have hsub : ({p₁} : Set _) ∪ {p₂} ⊆ Metric.closedBall 0 ‖p₁.1‖ ×ˢ Set.univ := by
      rintro y (rfl | rfl) <;> simp [Metric.mem_closedBall, h21]
    have h2 : (2 : ℝ≥0∞) ≤ μ (Metric.closedBall 0 ‖p₁.1‖ ×ˢ Set.univ) := by
      calc (2 : ℝ≥0∞) = 1 + 1 := by norm_num
        _ ≤ μ {p₁} + μ {p₂} := add_le_add hp₁ hp₂
        _ = μ ({p₁} ∪ {p₂}) := (measure_union hdisj (measurableSet_singleton p₂)).symm
        _ ≤ μ (Metric.closedBall 0 ‖p₁.1‖ ×ˢ Set.univ) := measure_mono hsub
    exact not_lt_of_ge hle₁ (lt_of_lt_of_le (by norm_num) h2)

private lemma atom_weight_one_of_closedBall_le_one
    {μ : Measure (EuclideanSpace ℝ (Fin 2) × ℝ)}
    {p : EuclideanSpace ℝ (Fin 2) × ℝ} (hp : 1 ≤ μ {p})
    (hle : μ (Metric.closedBall 0 ‖p.1‖ ×ˢ Set.univ) ≤ 1) :
    μ {p} = 1 :=
  le_antisymm
    ((measure_mono (singleton_subset_iff.mpr (by simp [Metric.mem_closedBall]))).trans hle) hp

private lemma exists_atom_mem_of_ne_zero
    {μ : Measure (EuclideanSpace ℝ (Fin 2) × ℝ)} (hint : μ.IsIntegerValued)
    (hlf : IsLocallyFiniteMeasure (reliableLocations μ))
    {E : Set (EuclideanSpace ℝ (Fin 2) × ℝ)} (hne : μ E ≠ 0) :
    ∃ p₀ ∈ E, 1 ≤ μ {p₀} := by
  let B : ℕ → Set (EuclideanSpace ℝ (Fin 2) × ℝ) := fun n ↦
    Metric.closedBall 0 (n + 1 : ℝ) ×ˢ Set.univ
  have hB_union : ⋃ n, B n = Set.univ := by
    ext ⟨x, z⟩
    simp only [mem_iUnion, mem_univ, iff_true]
    obtain ⟨n, hn⟩ := exists_nat_gt ‖x‖
    refine ⟨n, ?_⟩
    simp only [B, mem_prod, mem_univ, and_true, Metric.mem_closedBall, dist_zero_right]
    linarith
  have hE_union : E = ⋃ n, E ∩ B n := by
    rw [← inter_iUnion, hB_union, inter_univ]
  have hex_n : ∃ n, μ (E ∩ B n) ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hne
    rw [hE_union]
    exact measure_iUnion_null hall
  obtain ⟨n, hn⟩ := hex_n
  have hBn_fin : μ (B n) < ∞ := by
    have hpre : B n = Prod.fst ⁻¹' Metric.closedBall 0 (n + 1 : ℝ) := by ext y; simp [B]
    rw [hpre, ← Measure.map_apply measurable_fst measurableSet_closedBall,
      ← reliableLocations_def]
    exact (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) (n + 1 : ℝ)).measure_lt_top
  let ν : Measure (EuclideanSpace ℝ (Fin 2) × ℝ) := μ.restrict (E ∩ B n)
  have hν_fin : IsFiniteMeasure ν := ⟨by
    rw [Measure.restrict_apply_univ]
    exact (measure_mono inter_subset_right).trans_lt hBn_fin⟩
  have hν_ne : ν ≠ 0 := fun h0 ↦ hn (by
    have h1 : ν univ = 0 := by simp [h0]
    rwa [Measure.restrict_apply_univ] at h1)
  obtain ⟨f, _, hf⟩ := Measurable.exists_one_le_singleton (α := Unit)
    measurable_const (fun _ ↦ hν_fin) (fun _ ↦ hint.restrict) (fun _ ↦ hν_ne)
  let p₀ := f ()
  have hp₀_one : 1 ≤ ν {p₀} := hf ()
  have hp₀_mem : p₀ ∈ E ∩ B n := by
    by_contra hnot
    have h0 : ν {p₀} = 0 := by
      rw [Measure.restrict_apply (measurableSet_singleton p₀),
        singleton_inter_of_notMem hnot, measure_empty]
    rw [h0] at hp₀_one
    exact not_le_of_gt zero_lt_one hp₀_one
  refine ⟨p₀, hp₀_mem.1, hp₀_one.trans ?_⟩
  exact Measure.restrict_apply_le _ _

private lemma measurable_closedBallCountAt_left (μ : Measure (EuclideanSpace ℝ (Fin 2) × ℝ)) :
    Measurable fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦ closedBallCountAt p μ := by
  simp_rw [closedBallCountAt_def]
  refine Measurable.iInf fun q : ℚ ↦ ?_
  exact Measurable.ite
    (measurableSet_lt (continuous_norm.comp continuous_fst).measurable measurable_const)
    measurable_const measurable_const

/-- Indicator identity turning existential nearest-relay selection into a `lintegral` over `μ`. -/
theorem indicator_hrsCovered_eq_lintegral
    {f : EuclideanSpace ℝ (Fin 2) × ℝ → Prop}
    (hf_meas : MeasurableSet {p : EuclideanSpace ℝ (Fin 2) × ℝ | f p})
    {μ : Measure (EuclideanSpace ℝ (Fin 2) × ℝ)} (hint : μ.IsIntegerValued)
    (hlf : IsLocallyFiniteMeasure (reliableLocations μ)) :
    (∫⁻ p, ({p : EuclideanSpace ℝ (Fin 2) × ℝ |
        closedBallCountAt p μ ≤ 1 ∧ f p}).indicator 1 p ∂μ) =
      by
        classical
        exact if ∃ p, μ.restrict (Metric.closedBall 0 ‖p.1‖ ×ˢ Set.univ) =
          Measure.dirac p ∧ f p then 1 else 0 := by
  classical
  let E : Set (EuclideanSpace ℝ (Fin 2) × ℝ) := {p | closedBallCountAt p μ ≤ 1 ∧ f p}
  have h1 : MeasurableSet {p : EuclideanSpace ℝ (Fin 2) × ℝ | closedBallCountAt p μ ≤ 1} :=
    measurableSet_le (measurable_closedBallCountAt_left μ) measurable_const
  have hE_meas : MeasurableSet E := h1.inter hf_meas
  have hatom : ∀ p, μ {p} ≠ 0 → 1 ≤ μ {p} := fun _ hp0 ↦ hint.one_le_apply hp0
  set Pcov : Prop :=
    ∃ p, μ.restrict (Metric.closedBall 0 ‖p.1‖ ×ˢ Set.univ) = Measure.dirac p ∧ f p
  by_cases hcov : Pcov
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hcov h]
    rcases hcov with ⟨p₀, hp₀_dir, hp₀_f⟩
    have hp₀_atom : 1 ≤ μ {p₀} := by
      have hne : μ {p₀} ≠ 0 := fun h0 ↦ by
        have h1' : (μ.restrict (Metric.closedBall 0 ‖p₀.1‖ ×ˢ Set.univ)) {p₀} = 0 :=
          le_antisymm ((Measure.restrict_apply_le _ _).trans h0.le) bot_le
        rw [hp₀_dir, Measure.dirac_apply_of_mem (mem_singleton p₀)] at h1'
        exact one_ne_zero h1'
      exact hatom p₀ hne
    have hp₀_le1 : μ (Metric.closedBall 0 ‖p₀.1‖ ×ˢ Set.univ) ≤ 1 :=
      (restrict_closedBall_eq_dirac_iff_of_atom hp₀_atom).mp hp₀_dir
    have hp₀E : p₀ ∈ E := ⟨by rw [closedBallCountAt_eq p₀ hlf]; exact hp₀_le1, hp₀_f⟩
    have hsplit : ∫⁻ p, E.indicator 1 p ∂μ =
        (∫⁻ p in {p₀}, E.indicator 1 p ∂μ) + (∫⁻ p in ({p₀} : Set _)ᶜ, E.indicator 1 p ∂μ) :=
      (lintegral_add_compl _ (measurableSet_singleton p₀)).symm
    rw [hsplit, Measure.restrict_singleton,
      lintegral_smul_measure, lintegral_dirac' _ (measurable_one.indicator hE_meas),
      indicator_of_mem hp₀E, Pi.one_apply,
      atom_weight_one_of_closedBall_le_one hp₀_atom hp₀_le1, one_smul]
    have hzero : ∫⁻ p in ({p₀} : Set _)ᶜ, E.indicator 1 p ∂μ = 0 := by
      rw [setLIntegral_indicator hE_meas]
      have hnull : (μ.restrict ({p₀} : Set _)ᶜ) E = 0 := by
        rw [Measure.restrict_apply hE_meas]
        by_contra hne
        obtain ⟨q, hqE, hq_atom⟩ := exists_atom_mem_of_ne_zero hint hlf hne
        have hq_le1 : μ (Metric.closedBall 0 ‖q.1‖ ×ˢ Set.univ) ≤ 1 := by
          rw [← closedBallCountAt_eq q hlf]
          exact hqE.1.1
        have heq := exists_unique_atom_of_closedBall_le_one hp₀_atom hq_atom hp₀_le1 hq_le1
        exact hqE.2 (mem_singleton_iff.mpr heq.symm)
      rw [Measure.restrict_apply hE_meas] at hnull
      simp only [Pi.one_apply, setLIntegral_const, hnull, mul_zero]
    rw [hzero, add_zero]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hcov,
      lintegral_indicator hE_meas]
    simp only [Pi.one_apply, setLIntegral_const, one_mul]
    by_contra hne
    obtain ⟨p₀, hp₀E, hp₀_atom⟩ := exists_atom_mem_of_ne_zero hint hlf hne
    have hp₀_le1 : μ (Metric.closedBall 0 ‖p₀.1‖ ×ˢ Set.univ) ≤ 1 := by
      rw [← closedBallCountAt_eq p₀ hlf]
      exact hp₀E.1
    have hp₀_dir := (restrict_closedBall_eq_dirac_iff_of_atom hp₀_atom).mpr hp₀_le1
    exact hcov ⟨p₀, hp₀_dir, hp₀E.2⟩

/-- Rational outer approximation to the number of marked points in `closedBall 0 r × univ`. -/
def ballCountAtRadius (r : ℝ)
    (ν : Measure (EuclideanSpace ℝ (Fin 2) × ℝ)) : ℝ≥0∞ :=
  ⨅ q : ℚ, if r < (q : ℝ) then ν (Metric.closedBall 0 (q : ℝ) ×ˢ Set.univ) else ∞

/-- Unfolding lemma for `ballCountAtRadius`. -/
theorem ballCountAtRadius_def (r : ℝ)
    (ν : Measure (EuclideanSpace ℝ (Fin 2) × ℝ)) :
    ballCountAtRadius r ν =
      ⨅ q : ℚ, if r < (q : ℝ) then ν (Metric.closedBall 0 (q : ℝ) ×ˢ Set.univ) else ∞ := by
  rfl

/-- Joint measurability of `ballCountAtRadius` in `(r, ν)`. -/
theorem measurable_ballCountAtRadius :
    Measurable fun x : ℝ × Measure (EuclideanSpace ℝ (Fin 2) × ℝ) ↦
      ballCountAtRadius x.1 x.2 := by
  simp_rw [ballCountAtRadius_def]
  refine Measurable.iInf fun q : ℚ ↦ ?_
  have hset : MeasurableSet
      {x : ℝ × Measure (EuclideanSpace ℝ (Fin 2) × ℝ) | x.1 < (q : ℝ)} :=
    measurableSet_lt measurable_fst measurable_const
  have hfun : Measurable fun x : ℝ × Measure (EuclideanSpace ℝ (Fin 2) × ℝ) ↦
      x.2 (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) (q : ℝ) ×ˢ Set.univ) :=
    (Measure.measurable_coe (measurableSet_closedBall.prod MeasurableSet.univ)).comp measurable_snd
  exact Measurable.ite hset hfun measurable_const

/-- Evaluation of `ballCountAtRadius r ν` when `reliableLocations ν` is locally finite. -/
theorem ballCountAtRadius_eq (r : ℝ)
    {ν : Measure (EuclideanSpace ℝ (Fin 2) × ℝ)}
    (hlf : IsLocallyFiniteMeasure (reliableLocations ν)) :
    ballCountAtRadius r ν = ν (Metric.closedBall 0 r ×ˢ Set.univ) := by
  by_cases hr : 0 ≤ r
  · have hnorm : ‖(WithLp.toLp 2 ![r, 0] : EuclideanSpace ℝ (Fin 2))‖ = r := by
      have hsq : ‖(WithLp.toLp 2 ![r, 0] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = r ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        simp [sq_abs]
      exact (Real.sqrt_sq (norm_nonneg _)).symm.trans
        (hsq ▸ (Real.sqrt_sq_eq_abs r).trans (abs_of_nonneg hr))
    have hrel : ballCountAtRadius r ν = closedBallCountAt (WithLp.toLp 2 ![r, 0], 0) ν := by
      rw [ballCountAtRadius_def, closedBallCountAt_def]
      simp_rw [hnorm]
    rw [hrel, closedBallCountAt_eq _ hlf, hnorm]
  · push Not at hr
    obtain ⟨q, hqr, hq0⟩ := exists_rat_btwn hr
    have hemp_r : Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) r = ∅ :=
      Metric.closedBall_eq_empty.mpr hr
    have hemp_q : Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) (q : ℝ) = ∅ :=
      Metric.closedBall_eq_empty.mpr hq0
    rw [hemp_r, empty_prod, measure_empty, ballCountAtRadius_def]
    refine le_antisymm ((iInf_le _ q).trans ?_) bot_le
    simp [hqr, hemp_q]

/-- Void ball count characterization `ballCountAtRadius r ν = 0 ↔ ofReal r < nearestRelayDist`. -/
theorem ballCountAtRadius_eq_zero_iff_lt_nearestRelayDist
    {ν : Measure (EuclideanSpace ℝ (Fin 2) × ℝ)}
    (hlf : IsLocallyFiniteMeasure (reliableLocations ν))
    (hint : (reliableLocations ν).IsIntegerValued) {r : ℝ} (hr : 0 ≤ r) :
    ballCountAtRadius r ν = 0 ↔
      ENNReal.ofReal r < nearestRelayDist (reliableLocations ν) := by
  have hpre : Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) r ×ˢ (Set.univ : Set ℝ) =
      Prod.fst ⁻¹' Metric.closedBall 0 r := by ext y; simp
  rw [ballCountAtRadius_eq r hlf, ofReal_lt_nearestRelayDist_iff hint hr,
    reliableLocations_def, Measure.map_apply measurable_fst measurableSet_closedBall, hpre]

/-- Bivariate Slivnyak--Mecke evaluation for independent point processes `NRF` and `NTHz`. -/
theorem lintegral_mecke_pair_indicator
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {NRF NTHz : Ω → Measure (EuclideanSpace ℝ (Fin 2) × ℝ)}
    {ΛRF : Measure (EuclideanSpace ℝ (Fin 2))} {νRF : Measure ℝ}
    {ΛTHz : Measure (EuclideanSpace ℝ (Fin 2) × ℝ)}
    [SigmaFinite ΛRF] [IsProbabilityMeasure νRF]
    (hNRF : IsPoissonRandomMeasure P NRF (ΛRF.prod νRF))
    (hNTHz : IsPoissonRandomMeasure P NTHz ΛTHz)
    (hindN : IndepFun NRF NTHz P)
    (hlocRF : ∀ᵐ ω ∂P, IsLocallyFiniteMeasure (reliableLocations (NRF ω)))
    (hlocTHz_lf : ∀ᵐ ω ∂P, IsLocallyFiniteMeasure (reliableLocations (NTHz ω)))
    (hlocTHz_int : ∀ᵐ ω ∂P, (reliableLocations (NTHz ω)).IsIntegerValued)
    {E₀ E₁ : Set ((EuclideanSpace ℝ (Fin 2) × ℝ) × Measure (EuclideanSpace ℝ (Fin 2) × ℝ))}
    (hE₀ : MeasurableSet E₀) (hE₁ : MeasurableSet E₁)
    {cov : Measure (EuclideanSpace ℝ (Fin 2) × ℝ) → Measure (EuclideanSpace ℝ (Fin 2) × ℝ) → Prop}
    (hcov_iff : ∀ μ ν, μ.IsIntegerValued → IsLocallyFiniteMeasure (reliableLocations μ) →
      (reliableLocations ν).IsIntegerValued → IsLocallyFiniteMeasure (reliableLocations ν) →
      ((∫⁻ p, E₀.indicator 1 (p, μ) * E₁.indicator 1 (p, ν) ∂μ) =
        by classical exact if cov μ ν then 1 else 0)) :
    NullMeasurableSet {ω | cov (NRF ω) (NTHz ω)} P ∧
    P {ω | cov (NRF ω) (NTHz ω)} =
      ∫⁻ p, (∫⁻ ω, E₀.indicator 1 (p, NRF ω + Measure.dirac p) ∂P) *
        (∫⁻ ω', E₁.indicator 1 (p, NTHz ω') ∂P) ∂(ΛRF.prod νRF) := by
  classical
  let B : ℕ → Set (EuclideanSpace ℝ (Fin 2) × ℝ) := fun n ↦
    Metric.closedBall 0 (n + 1 : ℝ) ×ˢ Set.univ
  have hB_meas : ∀ n, MeasurableSet (B n) := fun _ ↦
    measurableSet_closedBall.prod MeasurableSet.univ
  have hB_mono : Monotone B := fun _ _ hmn ↦
    Set.prod_mono
      (Metric.closedBall_subset_closedBall (by exact_mod_cast Nat.add_le_add_right hmn 1))
      Subset.rfl
  have hB_union : ⋃ n, B n = Set.univ := by
    ext ⟨x, z⟩
    simp only [mem_iUnion, mem_univ, iff_true]
    obtain ⟨n, hn⟩ := exists_nat_gt ‖x‖
    refine ⟨n, ?_⟩
    simp only [B, mem_prod, mem_univ, and_true, Metric.mem_closedBall, dist_zero_right]
    linarith
  let g : (EuclideanSpace ℝ (Fin 2) × ℝ) ×
      Measure (EuclideanSpace ℝ (Fin 2) × ℝ) × Measure (EuclideanSpace ℝ (Fin 2) × ℝ) → ℝ≥0∞ :=
    fun t ↦ E₀.indicator 1 (t.1, t.2.2) * E₁.indicator 1 (t.1, t.2.1)
  have hg : Measurable g :=
    ((measurable_one.indicator hE₀).comp (measurable_fst.prodMk
      (measurable_snd.comp measurable_snd))).mul
      ((measurable_one.indicator hE₁).comp (measurable_fst.prodMk
        (measurable_fst.comp measurable_snd)))
  let g' : Measure (EuclideanSpace ℝ (Fin 2) × ℝ) ×
      (EuclideanSpace ℝ (Fin 2) × ℝ) × Measure (EuclideanSpace ℝ (Fin 2) × ℝ) → ℝ≥0∞ :=
    fun t ↦ g (t.2.1, t.1, t.2.2)
  have hg' : Measurable g' :=
    hg.comp ((measurable_fst.comp measurable_snd).prodMk
      (measurable_fst.prodMk (measurable_snd.comp measurable_snd)))
  let Φ : Measure (EuclideanSpace ℝ (Fin 2) × ℝ) × Measure (EuclideanSpace ℝ (Fin 2) × ℝ) →
      ℝ≥0∞ := fun pair ↦ ⨆ n : ℕ,
    {q : Measure (EuclideanSpace ℝ (Fin 2) × ℝ) × Measure (EuclideanSpace ℝ (Fin 2) × ℝ) |
      q.2 (B n) < ∞}.indicator (fun q ↦ ∫⁻ p in B n, g' (q.1, p, q.2) ∂q.2) (pair.2, pair.1)
  have hΦ_meas : Measurable Φ := by
    dsimp [Φ]
    refine Measurable.iSup fun n ↦ ?_
    exact (Measure.measurable_indicator_lt_top_setLIntegral_param (hB_meas n) hg').comp
      (measurable_snd.prodMk measurable_fst)
  have hΦ_eq_of_lf : ∀ μ ν, IsLocallyFiniteMeasure (reliableLocations μ) →
      Φ (μ, ν) = ∫⁻ p, E₀.indicator 1 (p, μ) * E₁.indicator 1 (p, ν) ∂μ := by
    intro μ ν hlf
    have hfin : ∀ n, μ (B n) < ∞ := by
      intro n
      have hpre : B n = Prod.fst ⁻¹' Metric.closedBall 0 (n + 1 : ℝ) := by ext y; simp [B]
      rw [hpre, ← Measure.map_apply measurable_fst measurableSet_closedBall,
        ← reliableLocations_def]
      exact (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) (n + 1 : ℝ)).measure_lt_top
    have hterm : ∀ n,
        {q : Measure (EuclideanSpace ℝ (Fin 2) × ℝ) × Measure (EuclideanSpace ℝ (Fin 2) × ℝ) |
          q.2 (B n) < ∞}.indicator (fun q ↦ ∫⁻ p in B n, g' (q.1, p, q.2) ∂q.2) (ν, μ) =
        ∫⁻ p, (B n).indicator (fun p ↦ E₀.indicator 1 (p, μ) * E₁.indicator 1 (p, ν)) p ∂μ := by
      intro n
      rw [indicator_of_mem (hfin n), lintegral_indicator (hB_meas n)]
    dsimp [Φ]
    simp_rw [hterm]
    let oneFn : (EuclideanSpace ℝ (Fin 2) × ℝ) × Measure (EuclideanSpace ℝ (Fin 2) × ℝ) → ℝ≥0∞ := 1
    have hmon : Monotone fun n : ℕ ↦ fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦
        (B n).indicator (fun p ↦ E₀.indicator oneFn (p, μ) * E₁.indicator oneFn (p, ν)) p := by
      intro m n hmn p
      dsimp only
      by_cases hp : p ∈ B m
      · rw [indicator_of_mem hp, indicator_of_mem (hB_mono hmn hp)]
      · rw [indicator_of_notMem hp]
        exact zero_le
    have hm0 : Measurable fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦ E₀.indicator oneFn (p, μ) :=
      ((measurable_const (a := (1 : ℝ≥0∞))).indicator hE₀).comp
        (measurable_id.prodMk measurable_const)
    have hm1 : Measurable fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦ E₁.indicator oneFn (p, ν) :=
      ((measurable_const (a := (1 : ℝ≥0∞))).indicator hE₁).comp
        (measurable_id.prodMk measurable_const)
    have hmeas_n : ∀ n, Measurable fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦
        (B n).indicator (fun p ↦ E₀.indicator oneFn (p, μ) * E₁.indicator oneFn (p, ν)) p :=
      fun n ↦ (hm0.mul hm1).indicator (hB_meas n)
    change ⨆ n, ∫⁻ p, (B n).indicator
      (fun p ↦ E₀.indicator oneFn (p, μ) * E₁.indicator oneFn (p, ν)) p ∂μ = _
    rw [← lintegral_iSup hmeas_n hmon]
    refine lintegral_congr fun p ↦ ?_
    have hp_mem : p ∈ ⋃ n, B n := hB_union ▸ mem_univ p
    obtain ⟨n₀, hn₀⟩ := mem_iUnion.mp hp_mem
    refine le_antisymm (iSup_le fun n ↦ indicator_le_self _ _ p) ?_
    exact le_iSup_of_le n₀ (by rw [indicator_of_mem hn₀])
  have hae_P : (fun ω ↦ ({ω | cov (NRF ω) (NTHz ω)}.indicator (1 : Ω → ℝ≥0∞) ω)) =ᵐ[P]
      fun ω ↦ Φ (NRF ω, NTHz ω) := by
    filter_upwards [hNRF.ae_isIntegerValued, hlocRF, hlocTHz_int, hlocTHz_lf] with
      ω h1 h2 h3 h4
    rw [hΦ_eq_of_lf _ _ h2, hcov_iff _ _ h1 h2 h3 h4]
    by_cases hc : cov (NRF ω) (NTHz ω) <;> simp [hc]
  have hS_meas : MeasurableSet {ω | Φ (NRF ω, NTHz ω) = 1} :=
    measurableSet_eq_fun (hΦ_meas.comp (hNRF.measurable.prodMk hNTHz.measurable)) measurable_const
  have hae_set : {ω | cov (NRF ω) (NTHz ω)} =ᵐ[P] {ω | Φ (NRF ω, NTHz ω) = 1} := by
    rw [ae_eq_set]
    refine ⟨?_, ?_⟩
    · refine measure_mono_null (fun ω hmem ↦ ?_) (ae_iff.mp hae_P)
      rcases hmem with ⟨hc, hne1⟩
      simp only [mem_ofPred_eq]
      rw [indicator_of_mem hc, Pi.one_apply]
      exact fun h ↦ hne1 h.symm
    · refine measure_mono_null (fun ω hmem ↦ ?_) (ae_iff.mp hae_P)
      rcases hmem with ⟨heq1, hnc⟩
      simp only [mem_ofPred_eq]
      rw [indicator_of_notMem hnc]
      exact fun h ↦ zero_ne_one (h.trans heq1)
  refine ⟨hS_meas.nullMeasurableSet.congr hae_set.symm, ?_⟩
  have hP_eq : P {ω | cov (NRF ω) (NTHz ω)} = ∫⁻ ω, Φ (NRF ω, NTHz ω) ∂P := by
    rw [measure_congr hae_set, ← lintegral_indicator_one hS_meas]
    refine lintegral_congr_ae ?_
    filter_upwards [hae_P] with ω hω
    by_cases hc : cov (NRF ω) (NTHz ω)
    · have hphi : ω ∈ {ω | Φ (NRF ω, NTHz ω) = 1} := by
        simp only [mem_ofPred_eq, indicator_apply, Pi.one_apply, hc, ↓reduceIte] at hω
        exact hω.symm
      rw [indicator_of_mem hphi, Pi.one_apply, hphi]
    · have hphi : ω ∉ {ω | Φ (NRF ω, NTHz ω) = 1} := fun h ↦ by
        simp only [mem_ofPred_eq, indicator_apply, hc, ↓reduceIte] at hω
        exact one_ne_zero (h.symm.trans hω.symm)
      rw [indicator_of_notMem hphi]
      simp only [mem_ofPred_eq, indicator_apply, hc, ↓reduceIte] at hω
      exact hω
  let _ := hNRF.isProbabilityMeasure
  let _ := hNTHz.isProbabilityMeasure
  have hprod_map : P.map (fun ω ↦ (NRF ω, NTHz ω)) = (P.map NRF).prod (P.map NTHz) :=
    (indepFun_iff_map_prod_eq_prod_map_map hNRF.measurable.aemeasurable
      hNTHz.measurable.aemeasurable).mp hindN
  rw [hP_eq, ← lintegral_map hΦ_meas (hNRF.measurable.prodMk hNTHz.measurable), hprod_map,
    lintegral_prod_symm Φ hΦ_meas.aemeasurable]
  have hinner_ν : ∀ ν, (∫⁻ μ, Φ (μ, ν) ∂(P.map NRF)) =
      ∫⁻ p, (∫⁻ ω, E₀.indicator 1 (p, NRF ω + Measure.dirac p) ∂P) *
        E₁.indicator 1 (p, ν) ∂(ΛRF.prod νRF) := by
    intro ν
    have hΦν : Measurable fun μ ↦ Φ (μ, ν) := hΦ_meas.comp (measurable_id.prodMk measurable_const)
    rw [lintegral_map hΦν hNRF.measurable]
    have hae_μ : (fun ω ↦ Φ (NRF ω, ν)) =ᵐ[P]
        fun ω ↦ ∫⁻ p, E₀.indicator 1 (p, NRF ω) * E₁.indicator 1 (p, ν) ∂(NRF ω) :=
      hlocRF.mono fun ω hlf ↦ hΦ_eq_of_lf (NRF ω) ν hlf
    rw [lintegral_congr_ae hae_μ]
    let gν : (EuclideanSpace ℝ (Fin 2) × ℝ) × Measure (EuclideanSpace ℝ (Fin 2) × ℝ) → ℝ≥0∞ :=
      fun q ↦ E₀.indicator 1 q * E₁.indicator 1 (q.1, ν)
    have hgν : Measurable gν :=
      (measurable_one.indicator hE₀).mul
        ((measurable_one.indicator hE₁).comp (measurable_fst.prodMk measurable_const))
    rw [hNRF.lintegral_mecke hgν]
    refine lintegral_congr fun p ↦ ?_
    have hm_p : Measurable fun ω ↦ E₀.indicator
        (1 : (EuclideanSpace ℝ (Fin 2) × ℝ) × Measure (EuclideanSpace ℝ (Fin 2) × ℝ) → ℝ≥0∞)
        (p, NRF ω + Measure.dirac p) :=
      (measurable_one.indicator hE₀).comp
        (measurable_const.prodMk (hNRF.measurable.add measurable_const))
    dsimp [gν]
    exact lintegral_mul_const _ hm_p
  simp_rw [hinner_ν]
  have hΨ_meas : Measurable fun ν : Measure (EuclideanSpace ℝ (Fin 2) × ℝ) ↦
      ∫⁻ p, (∫⁻ ω, E₀.indicator 1 (p, NRF ω + Measure.dirac p) ∂P) *
        E₁.indicator 1 (p, ν) ∂(ΛRF.prod νRF) := by
    have hjoint : Measurable fun q : Measure (EuclideanSpace ℝ (Fin 2) × ℝ) ×
        (EuclideanSpace ℝ (Fin 2) × ℝ) ↦
        (∫⁻ ω, E₀.indicator 1 (q.2, NRF ω + Measure.dirac q.2) ∂P) *
          E₁.indicator 1 (q.2, q.1) := by
      have hm1 : Measurable fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦
          ∫⁻ ω, E₀.indicator 1 (p, NRF ω + Measure.dirac p) ∂P :=
        Measurable.lintegral_prod_right' ((measurable_one.indicator hE₀).comp
          ((measurable_fst.prodMk ((hNRF.measurable.comp measurable_snd).add
            (Measure.measurable_dirac.comp measurable_fst)))))
      exact (hm1.comp measurable_snd).mul
        ((measurable_one.indicator hE₁).comp (measurable_snd.prodMk measurable_fst))
    exact Measurable.lintegral_prod_right' hjoint
  rw [lintegral_map hΨ_meas hNTHz.measurable]
  have hswap_meas : Measurable fun q : Ω × (EuclideanSpace ℝ (Fin 2) × ℝ) ↦
      (∫⁻ ω, E₀.indicator 1 (q.2, NRF ω + Measure.dirac q.2) ∂P) *
        E₁.indicator 1 (q.2, NTHz q.1) := by
    have hm1 : Measurable fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦
        ∫⁻ ω, E₀.indicator 1 (p, NRF ω + Measure.dirac p) ∂P :=
      Measurable.lintegral_prod_right' ((measurable_one.indicator hE₀).comp
        ((measurable_fst.prodMk ((hNRF.measurable.comp measurable_snd).add
          (Measure.measurable_dirac.comp measurable_fst)))))
    exact (hm1.comp measurable_snd).mul ((measurable_one.indicator hE₁).comp
      (measurable_snd.prodMk (hNTHz.measurable.comp measurable_fst)))
  rw [lintegral_lintegral_swap hswap_meas.aemeasurable]
  refine lintegral_congr fun p ↦ ?_
  have hm2 : Measurable fun ω' ↦ E₁.indicator
      (1 : (EuclideanSpace ℝ (Fin 2) × ℝ) × Measure (EuclideanSpace ℝ (Fin 2) × ℝ) → ℝ≥0∞)
      (p, NTHz ω') :=
    (measurable_one.indicator hE₁).comp (measurable_const.prodMk hNTHz.measurable)
  exact lintegral_const_mul _ hm2

end Papers.arxiv_2303_10021
