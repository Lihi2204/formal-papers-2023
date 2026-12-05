module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chongjun Ouyang, Yuanwei Liu, Xingqi Zhang,
   "Revealing the Impact of Beamforming in ISAC", arXiv:2307.15023 (v1),
   https://arxiv.org/abs/2307.15023. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2307_15023/README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Probability.Distributions.Gamma
public import TauCeti.Analysis.SpecialFunctions.Gamma.Real
public import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Basic

import PaperLib.Probability.RandomMatrix.ComplexGaussianConcentration
import PaperLib.Probability.RandomMatrix.TensorCovariance.GramLevy
import Mathlib.Analysis.Complex.Arg
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Probability.Distributions.Exponential
import Mathlib.Probability.HasLaw
import TauCeti.Probability.Distributions.Gamma.Basic
import TauCeti.Probability.Distributions.Gamma.Sum
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Affine
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Modulus

/-!
# System Model, Rates, Beamformers, and Rayleigh Channel Laws

Core definitions for the downlink multiple-antenna integrated sensing and communications (ISAC)
and frequency-division sensing and communications (FDSAC) systems studied in Ouyang, Liu, and
Zhang, *Revealing the Impact of Beamforming in ISAC* (`arXiv:2307.15023v1`), together with the
exact Rayleigh fading distribution laws from `TauCeti.Probability.properComplexGaussianMeasure`.

## Main declarations

- `rayleighChannelMeasure`: Rayleigh fading channel law `CN(0, αc · I_M)` on
  `EuclideanSpace ℂ (Fin M)`.
- `commSNR`, `commRate`, `sensingRate`: instantaneous received SNR, communication rate, and
  sensing rate for a beamforming vector `w`.
- `ccBeamformer`, `scBeamformer`, `ccInstCommRate`, `ccErgodicCommRate`, `ccOutageProb`,
  `ccInstSensingRate`, `ccAvgSensingRate`, `scSensingRate`, `scInstCommRate`,
  `scErgodicCommRate`, `scOutageProb`: C-C and S-C designs and performance metrics.
- `IsParetoFeasible`, `paretoOptRate`, `paretoBeamformer`, `subspaceBeamformer`: rate-profile
  Pareto optimization problem, optimal beamforming vector, and subspace linear-combination family.
- `fdsacInstCommRate`, `fdsacErgodicCommRate`, `fdsacOutageProb`, `fdsacSensingRate`: FDSAC
  baseline rates and outage probability.
- `instISACRateRegion`, `instFDSACRateRegion`, `ergodicFDSACRateRegion`,
  `ergodicISACConstAlphaRateRegion`, `ergodicISACAchievableRateRegion`: instantaneous and ergodic
  ISAC/FDSAC achievable rate regions.
- `hasLaw_norm_sq_rayleighChannel`, `hasLaw_norm_inner_sq_rayleighChannel`,
  `indepFun_proj_orth_rayleighChannel`, `hasLaw_orth_norm_sq_single_rayleighChannel`: Gamma and
  independence laws of Rayleigh fading channels.

## Source correspondence

- `Manuscript.tex`, Section II (`System Model`), Section III
  (`Performance of ISAC`), and Section IV (`Performance of FDSAC`).

## Formalization notes

See `Papers/arxiv_2307_15023/README.md` (`## Formalization Notes`) for Theorem 8
(`theorem_Rate_Region_Comparision`) under Remark 11 (`Rate_Regio_ISAC`).
-/

namespace Papers.arxiv_2307_15023

open MeasureTheory ProbabilityTheory Real
open scoped InnerProductSpace Matrix ComplexOrder

public section

/-! ### Rayleigh Fading Channel Measure -/

/-- The Rayleigh fading communication channel law `h_c ~ CN(0, αc · I_M)` on
`EuclideanSpace ℂ (Fin M)`, defined as the pushforward of the canonical proper complex Gaussian
measure `TauCeti.Probability.properComplexGaussianMeasure 0 ((αc : ℂ) • 1)`. -/
noncomputable def rayleighChannelMeasure (M : ℕ) (αc : ℝ) : Measure (EuclideanSpace ℂ (Fin M)) :=
  (TauCeti.Probability.properComplexGaussianMeasure (0 : Fin M → ℂ)
    ((αc : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ))).map (WithLp.toLp 2)

lemma rayleighChannelMeasure_def (M : ℕ) (αc : ℝ) :
    rayleighChannelMeasure M αc =
      (TauCeti.Probability.properComplexGaussianMeasure (0 : Fin M → ℂ)
        ((αc : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ))).map (WithLp.toLp 2) := by
  rfl

private lemma measurable_toLp_fin (M : ℕ) :
    Measurable (WithLp.toLp 2 : (Fin M → ℂ) → EuclideanSpace ℂ (Fin M)) :=
  (PiLp.continuous_toLp 2 (fun _ : Fin M ↦ ℂ)).measurable

instance isProbabilityMeasure_rayleighChannelMeasure (M : ℕ) (αc : ℝ) :
    IsProbabilityMeasure (rayleighChannelMeasure M αc) := by
  rw [rayleighChannelMeasure_def]
  refine ⟨?_⟩
  rw [Measure.map_apply_of_aemeasurable (measurable_toLp_fin M).aemeasurable MeasurableSet.univ,
    Set.preimage_univ, measure_univ]

/-! ### Instantaneous Communication and Sensing Rates -/

/-- The instantaneous received communication SNR `γ_c = p |w^H h_c|^2`. -/
noncomputable def commSNR {M : ℕ} (p : ℝ) (hc w : EuclideanSpace ℂ (Fin M)) : ℝ :=
  p * ‖inner ℂ w hc‖ ^ 2

lemma commSNR_def {M : ℕ} (p : ℝ) (hc w : EuclideanSpace ℂ (Fin M)) :
    commSNR p hc w = p * ‖inner ℂ w hc‖ ^ 2 := by
  rfl

@[simp]
lemma commSNR_apply {M : ℕ} (p : ℝ) (hc w : EuclideanSpace ℂ (Fin M)) :
    commSNR p hc w = p * ‖inner ℂ w hc‖ ^ 2 := by
  rfl

/-- The instantaneous communication rate `R_c = log_2(1 + p |w^H h_c|^2)`. -/
noncomputable def commRate {M : ℕ} (p : ℝ) (hc w : EuclideanSpace ℂ (Fin M)) : ℝ :=
  Real.logb 2 (1 + commSNR p hc w)

lemma commRate_def {M : ℕ} (p : ℝ) (hc w : EuclideanSpace ℂ (Fin M)) :
    commRate p hc w = Real.logb 2 (1 + p * ‖inner ℂ w hc‖ ^ 2) := by
  rfl

@[simp]
lemma commRate_apply {M : ℕ} (p : ℝ) (hc w : EuclideanSpace ℂ (Fin M)) :
    commRate p hc w = Real.logb 2 (1 + p * ‖inner ℂ w hc‖ ^ 2) := by
  rfl

/-- The sensing rate `R_s = L⁻¹ log_2(1 + p N L α_s |w^H h_s|^2)` from Lemma 1. -/
noncomputable def sensingRate {M : ℕ} (N L : ℕ) (p αs : ℝ)
    (hs w : EuclideanSpace ℂ (Fin M)) : ℝ :=
  ((L : ℝ)⁻¹) * Real.logb 2 (1 + p * (N : ℝ) * (L : ℝ) * αs * ‖inner ℂ w hs‖ ^ 2)

lemma sensingRate_def {M : ℕ} (N L : ℕ) (p αs : ℝ) (hs w : EuclideanSpace ℂ (Fin M)) :
    sensingRate N L p αs hs w =
      ((L : ℝ)⁻¹) * Real.logb 2 (1 + p * (N : ℝ) * (L : ℝ) * αs * ‖inner ℂ w hs‖ ^ 2) := by
  rfl

@[simp]
lemma sensingRate_apply {M : ℕ} (N L : ℕ) (p αs : ℝ) (hs w : EuclideanSpace ℂ (Fin M)) :
    sensingRate N L p αs hs w =
      ((L : ℝ)⁻¹) * Real.logb 2 (1 + p * (N : ℝ) * (L : ℝ) * αs * ‖inner ℂ w hs‖ ^ 2) := by
  rfl

/-! ### Communications-Centric (C-C) and Sensing-Centric (S-C) Designs -/

/-- The communications-centric (C-C) beamforming vector `w_c = ‖h_c‖⁻¹ h_c`. -/
noncomputable def ccBeamformer {M : ℕ} (hc : EuclideanSpace ℂ (Fin M)) :
    EuclideanSpace ℂ (Fin M) :=
  (‖hc‖⁻¹ : ℝ) • hc

lemma ccBeamformer_def {M : ℕ} (hc : EuclideanSpace ℂ (Fin M)) :
    ccBeamformer hc = (‖hc‖⁻¹ : ℝ) • hc := by
  rfl

@[simp]
lemma ccBeamformer_apply {M : ℕ} (hc : EuclideanSpace ℂ (Fin M)) :
    ccBeamformer hc = (‖hc‖⁻¹ : ℝ) • hc := by
  rfl

/-- The sensing-centric (S-C) beamforming vector `w_s = ‖h_s‖⁻¹ h_s`. -/
noncomputable def scBeamformer {M : ℕ} (hs : EuclideanSpace ℂ (Fin M)) :
    EuclideanSpace ℂ (Fin M) :=
  (‖hs‖⁻¹ : ℝ) • hs

lemma scBeamformer_def {M : ℕ} (hs : EuclideanSpace ℂ (Fin M)) :
    scBeamformer hs = (‖hs‖⁻¹ : ℝ) • hs := by
  rfl

@[simp]
lemma scBeamformer_apply {M : ℕ} (hs : EuclideanSpace ℂ (Fin M)) :
    scBeamformer hs = (‖hs‖⁻¹ : ℝ) • hs := by
  rfl

/-- Instantaneous communication rate in the C-C design: `log_2(1 + p ‖h_c‖^2)`. -/
noncomputable def ccInstCommRate {M : ℕ} (p : ℝ) (hc : EuclideanSpace ℂ (Fin M)) : ℝ :=
  Real.logb 2 (1 + p * ‖hc‖ ^ 2)

lemma ccInstCommRate_def {M : ℕ} (p : ℝ) (hc : EuclideanSpace ℂ (Fin M)) :
    ccInstCommRate p hc = Real.logb 2 (1 + p * ‖hc‖ ^ 2) := by
  rfl

@[simp]
lemma ccInstCommRate_apply {M : ℕ} (p : ℝ) (hc : EuclideanSpace ℂ (Fin M)) :
    ccInstCommRate p hc = Real.logb 2 (1 + p * ‖hc‖ ^ 2) := by
  rfl

/-- Ergodic communication rate (ECR) in the C-C design: `E[ccInstCommRate p h_c]`. -/
noncomputable def ccErgodicCommRate (M : ℕ) (p αc : ℝ) : ℝ :=
  ∫ hc, ccInstCommRate p hc ∂(rayleighChannelMeasure M αc)

lemma ccErgodicCommRate_def (M : ℕ) (p αc : ℝ) :
    ccErgodicCommRate M p αc = ∫ hc, ccInstCommRate p hc ∂(rayleighChannelMeasure M αc) := by
  rfl

/-- Outage probability (OP) in the C-C design: `Pr(ccInstCommRate p h_c < R_0)`. -/
noncomputable def ccOutageProb (M : ℕ) (p αc R0 : ℝ) : ℝ :=
  (rayleighChannelMeasure M αc).real {hc | ccInstCommRate p hc < R0}

lemma ccOutageProb_def (M : ℕ) (p αc R0 : ℝ) :
    ccOutageProb M p αc R0 =
      (rayleighChannelMeasure M αc).real {hc | ccInstCommRate p hc < R0} := by
  rfl

/-- Instantaneous sensing rate in the C-C design: `sensingRate N L p α_s h_s (ccBeamformer h_c)`. -/
noncomputable def ccInstSensingRate {M : ℕ} (N L : ℕ) (p αs : ℝ)
    (hs hc : EuclideanSpace ℂ (Fin M)) : ℝ :=
  sensingRate N L p αs hs (ccBeamformer hc)

lemma ccInstSensingRate_def {M : ℕ} (N L : ℕ) (p αs : ℝ) (hs hc : EuclideanSpace ℂ (Fin M)) :
    ccInstSensingRate N L p αs hs hc = sensingRate N L p αs hs (ccBeamformer hc) := by
  rfl

/-- Average sensing rate in the C-C design: `E[ccInstSensingRate N L p α_s h_s h_c]`. -/
noncomputable def ccAvgSensingRate {M : ℕ} (N L : ℕ) (p αc αs : ℝ)
    (hs : EuclideanSpace ℂ (Fin M)) : ℝ :=
  ∫ hc, ccInstSensingRate N L p αs hs hc ∂(rayleighChannelMeasure M αc)

lemma ccAvgSensingRate_def {M : ℕ} (N L : ℕ) (p αc αs : ℝ) (hs : EuclideanSpace ℂ (Fin M)) :
    ccAvgSensingRate N L p αc αs hs =
      ∫ hc, ccInstSensingRate N L p αs hs hc ∂(rayleighChannelMeasure M αc) := by
  rfl

/-- Sensing rate in the S-C design: `sensingRate N L p α_s h_s (scBeamformer h_s)`. -/
noncomputable def scSensingRate {M : ℕ} (N L : ℕ) (p αs : ℝ)
    (hs : EuclideanSpace ℂ (Fin M)) : ℝ :=
  sensingRate N L p αs hs (scBeamformer hs)

lemma scSensingRate_def {M : ℕ} (N L : ℕ) (p αs : ℝ) (hs : EuclideanSpace ℂ (Fin M)) :
    scSensingRate N L p αs hs = sensingRate N L p αs hs (scBeamformer hs) := by
  rfl

/-- Instantaneous communication rate in the S-C design: `commRate p h_c (scBeamformer h_s)`. -/
noncomputable def scInstCommRate {M : ℕ} (p : ℝ) (hs hc : EuclideanSpace ℂ (Fin M)) : ℝ :=
  commRate p hc (scBeamformer hs)

lemma scInstCommRate_def {M : ℕ} (p : ℝ) (hs hc : EuclideanSpace ℂ (Fin M)) :
    scInstCommRate p hs hc = commRate p hc (scBeamformer hs) := by
  rfl

/-- Ergodic communication rate (ECR) in the S-C design: `E[scInstCommRate p h_s h_c]`. -/
noncomputable def scErgodicCommRate {M : ℕ} (p αc : ℝ) (hs : EuclideanSpace ℂ (Fin M)) : ℝ :=
  ∫ hc, scInstCommRate p hs hc ∂(rayleighChannelMeasure M αc)

lemma scErgodicCommRate_def {M : ℕ} (p αc : ℝ) (hs : EuclideanSpace ℂ (Fin M)) :
    scErgodicCommRate p αc hs =
      ∫ hc, scInstCommRate p hs hc ∂(rayleighChannelMeasure M αc) := by
  rfl

/-- Outage probability (OP) in the S-C design: `Pr(scInstCommRate p h_s h_c < R_0)`. -/
noncomputable def scOutageProb {M : ℕ} (p αc R0 : ℝ) (hs : EuclideanSpace ℂ (Fin M)) : ℝ :=
  (rayleighChannelMeasure M αc).real {hc | scInstCommRate p hs hc < R0}

lemma scOutageProb_def {M : ℕ} (p αc R0 : ℝ) (hs : EuclideanSpace ℂ (Fin M)) :
    scOutageProb p αc R0 hs =
      (rayleighChannelMeasure M αc).real {hc | scInstCommRate p hs hc < R0} := by
  rfl

/-! ### High-SNR Power Offsets (Remarks 1, 3, 4, 6) -/

/-- High-SNR power offset of the C-C ergodic communication rate:
`L_c^c = -log_2(α_c) - ψ(M) / ln 2`. -/
noncomputable def ccCommPowerOffset (M : ℕ) (αc : ℝ) : ℝ :=
  -Real.logb 2 αc - Real.digamma (M : ℝ) / Real.log 2

lemma ccCommPowerOffset_def (M : ℕ) (αc : ℝ) :
    ccCommPowerOffset M αc = -Real.logb 2 αc - Real.digamma (M : ℝ) / Real.log 2 := by
  rfl

/-- High-SNR power offset of the C-C average sensing rate:
`L_s^c = -log_2(L N α_s ‖h_s‖^2) + ∑_{i=1}^{M-1} 1 / (i ln 2)`. -/
noncomputable def ccSensingPowerOffset {M : ℕ} (N L : ℕ) (αs : ℝ)
    (hs : EuclideanSpace ℂ (Fin M)) : ℝ :=
  -Real.logb 2 ((L : ℝ) * (N : ℝ) * αs * ‖hs‖ ^ 2) +
    ∑ i ∈ Finset.Icc 1 (M - 1), (1 : ℝ) / ((i : ℝ) * Real.log 2)

lemma ccSensingPowerOffset_def {M : ℕ} (N L : ℕ) (αs : ℝ) (hs : EuclideanSpace ℂ (Fin M)) :
    ccSensingPowerOffset N L αs hs =
      -Real.logb 2 ((L : ℝ) * (N : ℝ) * αs * ‖hs‖ ^ 2) +
        ∑ i ∈ Finset.Icc 1 (M - 1), (1 : ℝ) / ((i : ℝ) * Real.log 2) := by
  rfl

/-- High-SNR power offset of the S-C sensing rate: `L_s^s = -log_2(L N α_s ‖h_s‖^2)`. -/
noncomputable def scSensingPowerOffset {M : ℕ} (N L : ℕ) (αs : ℝ)
    (hs : EuclideanSpace ℂ (Fin M)) : ℝ :=
  -Real.logb 2 ((L : ℝ) * (N : ℝ) * αs * ‖hs‖ ^ 2)

lemma scSensingPowerOffset_def {M : ℕ} (N L : ℕ) (αs : ℝ) (hs : EuclideanSpace ℂ (Fin M)) :
    scSensingPowerOffset N L αs hs = -Real.logb 2 ((L : ℝ) * (N : ℝ) * αs * ‖hs‖ ^ 2) := by
  rfl

/-- High-SNR power offset of the S-C ergodic communication rate:
`L_c^s = -log_2(α_c) - ψ(1) / ln 2`. -/
noncomputable def scCommPowerOffset (αc : ℝ) : ℝ :=
  -Real.logb 2 αc - Real.digamma 1 / Real.log 2

lemma scCommPowerOffset_def (αc : ℝ) :
    scCommPowerOffset αc = -Real.logb 2 αc - Real.digamma 1 / Real.log 2 := by
  rfl

/-! ### Pareto-Optimal Rate-Profile Design (§III-C) -/

/-- Feasibility predicate for the rate-profile optimization problem (12):
`‖w‖ = 1`, `R_s(w) ≥ α R`, and `R_c(w) ≥ (1 - α) R`. -/
def IsParetoFeasible {M : ℕ} (N L : ℕ) (p αs α : ℝ)
    (hc hs w : EuclideanSpace ℂ (Fin M)) (R : ℝ) : Prop :=
  ‖w‖ = 1 ∧ α * R ≤ sensingRate N L p αs hs w ∧ (1 - α) * R ≤ commRate p hc w

lemma isParetoFeasible_iff {M : ℕ} (N L : ℕ) (p αs α : ℝ)
    (hc hs w : EuclideanSpace ℂ (Fin M)) (R : ℝ) :
    IsParetoFeasible N L p αs α hc hs w R ↔
      ‖w‖ = 1 ∧ α * R ≤ sensingRate N L p αs hs w ∧ (1 - α) * R ≤ commRate p hc w := by
  rfl

/-- Optimal objective value `R^⋆` of the rate-profile problem (12). -/
noncomputable def paretoOptRate {M : ℕ} (N L : ℕ) (p αs α : ℝ)
    (hc hs : EuclideanSpace ℂ (Fin M)) : ℝ :=
  sSup {R : ℝ | ∃ w, IsParetoFeasible N L p αs α hc hs w R}

lemma paretoOptRate_def {M : ℕ} (N L : ℕ) (p αs α : ℝ)
    (hc hs : EuclideanSpace ℂ (Fin M)) :
    paretoOptRate N L p αs α hc hs =
      sSup {R : ℝ | ∃ w, IsParetoFeasible N L p αs α hc hs w R} := by
  rfl

/-- The parameter `β_1 = (1 - α) ln 2` in Theorem 7. -/
noncomputable def paretoBeta1 (α : ℝ) : ℝ :=
  (1 - α) * Real.log 2

lemma paretoBeta1_def (α : ℝ) : paretoBeta1 α = (1 - α) * Real.log 2 := by rfl

/-- The parameter `β_2 = L α ln 2` in Theorem 7. -/
noncomputable def paretoBeta2 (L : ℕ) (α : ℝ) : ℝ :=
  (L : ℝ) * α * Real.log 2

lemma paretoBeta2_def (L : ℕ) (α : ℝ) : paretoBeta2 L α = (L : ℝ) * α * Real.log 2 := by rfl

/-- The scaled communication channel `h_1 = √p h_c` in Theorem 7. -/
noncomputable def paretoH1 {M : ℕ} (p : ℝ) (hc : EuclideanSpace ℂ (Fin M)) :
    EuclideanSpace ℂ (Fin M) :=
  (Real.sqrt p : ℝ) • hc

lemma paretoH1_def {M : ℕ} (p : ℝ) (hc : EuclideanSpace ℂ (Fin M)) :
    paretoH1 p hc = (Real.sqrt p : ℝ) • hc := by rfl

/-- The scaled sensing channel `h_2 = √(p N L α_s) h_s` in Theorem 7. -/
noncomputable def paretoH2 {M : ℕ} (N L : ℕ) (p αs : ℝ) (hs : EuclideanSpace ℂ (Fin M)) :
    EuclideanSpace ℂ (Fin M) :=
  (Real.sqrt (p * (N : ℝ) * (L : ℝ) * αs) : ℝ) • hs

lemma paretoH2_def {M : ℕ} (N L : ℕ) (p αs : ℝ) (hs : EuclideanSpace ℂ (Fin M)) :
    paretoH2 N L p αs hs = (Real.sqrt (p * (N : ℝ) * (L : ℝ) * αs) : ℝ) • hs := by rfl

/-- Gram entry `α_{11} = p ‖h_c‖^2` in Theorem 7. -/
noncomputable def paretoAlpha11 {M : ℕ} (p : ℝ) (hc : EuclideanSpace ℂ (Fin M)) : ℝ :=
  p * ‖hc‖ ^ 2

lemma paretoAlpha11_def {M : ℕ} (p : ℝ) (hc : EuclideanSpace ℂ (Fin M)) :
    paretoAlpha11 p hc = p * ‖hc‖ ^ 2 := by rfl

/-- Gram entry `α_{22} = p N L α_s ‖h_s‖^2` in Theorem 7. -/
noncomputable def paretoAlpha22 {M : ℕ} (N L : ℕ) (p αs : ℝ)
    (hs : EuclideanSpace ℂ (Fin M)) : ℝ :=
  p * (N : ℝ) * (L : ℝ) * αs * ‖hs‖ ^ 2

lemma paretoAlpha22_def {M : ℕ} (N L : ℕ) (p αs : ℝ) (hs : EuclideanSpace ℂ (Fin M)) :
    paretoAlpha22 N L p αs hs = p * (N : ℝ) * (L : ℝ) * αs * ‖hs‖ ^ 2 := by rfl

/-- Cross Gram entry `α_{12} = p √(N L α_s) (h_c^H h_s)` in Theorem 7. -/
noncomputable def paretoAlpha12 {M : ℕ} (N L : ℕ) (p αs : ℝ)
    (hc hs : EuclideanSpace ℂ (Fin M)) : ℂ :=
  ((p * Real.sqrt ((N : ℝ) * (L : ℝ) * αs)) : ℂ) * inner ℂ hc hs

lemma paretoAlpha12_def {M : ℕ} (N L : ℕ) (p αs : ℝ) (hc hs : EuclideanSpace ℂ (Fin M)) :
    paretoAlpha12 N L p αs hc hs =
      ((p * Real.sqrt ((N : ℝ) * (L : ℝ) * αs)) : ℂ) * inner ℂ hc hs := by rfl

/-- The phase factor `e^{-j ∠α_{12}}` aligning `h_s` with `h_c`. -/
noncomputable def phaseAlign {M : ℕ} (N L : ℕ) (p αs : ℝ)
    (hc hs : EuclideanSpace ℂ (Fin M)) : ℂ :=
  Complex.exp (-(Complex.I * (Complex.arg (paretoAlpha12 N L p αs hc hs) : ℂ)))

lemma phaseAlign_def {M : ℕ} (N L : ℕ) (p αs : ℝ) (hc hs : EuclideanSpace ℂ (Fin M)) :
    phaseAlign N L p αs hc hs =
      Complex.exp (-(Complex.I * (Complex.arg (paretoAlpha12 N L p αs hc hs) : ℂ))) := by rfl

/-- Ratio `δ(R) = √((e^{β_2 R} - 1) / (e^{β_1 R} - 1))` in Theorem 7. -/
noncomputable def paretoDelta (L : ℕ) (α R : ℝ) : ℝ :=
  Real.sqrt ((Real.exp (paretoBeta2 L α * R) - 1) / (Real.exp (paretoBeta1 α * R) - 1))

lemma paretoDelta_def (L : ℕ) (α R : ℝ) :
    paretoDelta L α R =
      Real.sqrt ((Real.exp (paretoBeta2 L α * R) - 1) / (Real.exp (paretoBeta1 α * R) - 1)) := by
  rfl

/-- Auxiliary quantity `ϱ_1(R) = α_{22} - δ(R) |α_{12}|` in Theorem 7. -/
noncomputable def paretoRho1 {M : ℕ} (N L : ℕ) (p αs α R : ℝ)
    (hc hs : EuclideanSpace ℂ (Fin M)) : ℝ :=
  paretoAlpha22 N L p αs hs - paretoDelta L α R * ‖paretoAlpha12 N L p αs hc hs‖

lemma paretoRho1_def {M : ℕ} (N L : ℕ) (p αs α R : ℝ) (hc hs : EuclideanSpace ℂ (Fin M)) :
    paretoRho1 N L p αs α R hc hs =
      paretoAlpha22 N L p αs hs - paretoDelta L α R * ‖paretoAlpha12 N L p αs hc hs‖ := by rfl

/-- Auxiliary quantity `ϱ_2(R) = α_{11} - δ(R)⁻¹ |α_{12}|` in Theorem 7. -/
noncomputable def paretoRho2 {M : ℕ} (N L : ℕ) (p αs α R : ℝ)
    (hc hs : EuclideanSpace ℂ (Fin M)) : ℝ :=
  paretoAlpha11 p hc - (paretoDelta L α R)⁻¹ * ‖paretoAlpha12 N L p αs hc hs‖

lemma paretoRho2_def {M : ℕ} (N L : ℕ) (p αs α R : ℝ) (hc hs : EuclideanSpace ℂ (Fin M)) :
    paretoRho2 N L p αs α R hc hs =
      paretoAlpha11 p hc - (paretoDelta L α R)⁻¹ * ‖paretoAlpha12 N L p αs hc hs‖ := by rfl

/-- Denominator `χ(R) = ϱ_1 β_1 e^{β_1 R} + ϱ_2 β_2 e^{β_2 R}` in Theorem 7. -/
noncomputable def paretoChi {M : ℕ} (N L : ℕ) (p αs α R : ℝ)
    (hc hs : EuclideanSpace ℂ (Fin M)) : ℝ :=
  paretoRho1 N L p αs α R hc hs * paretoBeta1 α * Real.exp (paretoBeta1 α * R) +
    paretoRho2 N L p αs α R hc hs * paretoBeta2 L α * Real.exp (paretoBeta2 L α * R)

lemma paretoChi_def {M : ℕ} (N L : ℕ) (p αs α R : ℝ) (hc hs : EuclideanSpace ℂ (Fin M)) :
    paretoChi N L p αs α R hc hs =
      paretoRho1 N L p αs α R hc hs * paretoBeta1 α * Real.exp (paretoBeta1 α * R) +
        paretoRho2 N L p αs α R hc hs * paretoBeta2 L α * Real.exp (paretoBeta2 L α * R) := by rfl

/-- KKT multiplier `μ_1(R) = ϱ_1(R) / χ(R)` in the interior regime of Theorem 7. -/
noncomputable def paretoMu1 {M : ℕ} (N L : ℕ) (p αs α R : ℝ)
    (hc hs : EuclideanSpace ℂ (Fin M)) : ℝ :=
  paretoRho1 N L p αs α R hc hs / paretoChi N L p αs α R hc hs

lemma paretoMu1_def {M : ℕ} (N L : ℕ) (p αs α R : ℝ) (hc hs : EuclideanSpace ℂ (Fin M)) :
    paretoMu1 N L p αs α R hc hs =
      paretoRho1 N L p αs α R hc hs / paretoChi N L p αs α R hc hs := by rfl

/-- KKT multiplier `μ_2(R) = ϱ_2(R) / χ(R)` in the interior regime of Theorem 7. -/
noncomputable def paretoMu2 {M : ℕ} (N L : ℕ) (p αs α R : ℝ)
    (hc hs : EuclideanSpace ℂ (Fin M)) : ℝ :=
  paretoRho2 N L p αs α R hc hs / paretoChi N L p αs α R hc hs

lemma paretoMu2_def {M : ℕ} (N L : ℕ) (p αs α R : ℝ) (hc hs : EuclideanSpace ℂ (Fin M)) :
    paretoMu2 N L p αs α R hc hs =
      paretoRho2 N L p αs α R hc hs / paretoChi N L p αs α R hc hs := by rfl

/-- The closed-form optimal beamforming vector `w_α^⋆` from Theorem 7 (Eq. (13)). -/
noncomputable def paretoBeamformer {M : ℕ} (N L : ℕ) (p αs α : ℝ)
    (hc hs : EuclideanSpace ℂ (Fin M)) : EuclideanSpace ℂ (Fin M) :=
  let _ := Classical.propDecidable
  if α ≤ 0 then ccBeamformer hc
  else if 1 ≤ α then scBeamformer hs
  else
    let R1max := Real.logb 2 (1 + paretoAlpha11 p hc) / (1 - α)
    let R2max := Real.logb 2 (1 + paretoAlpha22 N L p αs hs) / ((L : ℝ) * α)
    if α * R1max ≤ ccInstSensingRate N L p αs hs hc then ccBeamformer hc
    else if (1 - α) * R2max ≤ scInstCommRate p hs hc then scBeamformer hs
    else
      let Rstar := paretoOptRate N L p αs α hc hs
      let μ1 := paretoMu1 N L p αs α Rstar hc hs
      let μ2 := paretoMu2 N L p αs α Rstar hc hs
      let v :=
        ((μ1 * Real.sqrt (Real.exp (paretoBeta1 α * Rstar) - 1)) : ℂ) • paretoH1 p hc +
        ((μ2 * Real.sqrt (Real.exp (paretoBeta2 L α * Rstar) - 1)) : ℂ) •
          (phaseAlign N L p αs hc hs • paretoH2 N L p αs hs)
      (‖v‖⁻¹ : ℝ) • v

lemma paretoBeamformer_def {M : ℕ} (N L : ℕ) (p αs α : ℝ)
    (hc hs : EuclideanSpace ℂ (Fin M)) :
    paretoBeamformer N L p αs α hc hs =
      let _ := Classical.propDecidable
      if α ≤ 0 then ccBeamformer hc
      else if 1 ≤ α then scBeamformer hs
      else
        let R1max := Real.logb 2 (1 + paretoAlpha11 p hc) / (1 - α)
        let R2max := Real.logb 2 (1 + paretoAlpha22 N L p αs hs) / ((L : ℝ) * α)
        if α * R1max ≤ ccInstSensingRate N L p αs hs hc then ccBeamformer hc
        else if (1 - α) * R2max ≤ scInstCommRate p hs hc then scBeamformer hs
        else
          let Rstar := paretoOptRate N L p αs α hc hs
          let μ1 := paretoMu1 N L p αs α Rstar hc hs
          let μ2 := paretoMu2 N L p αs α Rstar hc hs
          let v :=
            ((μ1 * Real.sqrt (Real.exp (paretoBeta1 α * Rstar) - 1)) : ℂ) • paretoH1 p hc +
            ((μ2 * Real.sqrt (Real.exp (paretoBeta2 L α * Rstar) - 1)) : ℂ) •
              (phaseAlign N L p αs hc hs • paretoH2 N L p αs hs)
          (‖v‖⁻¹ : ℝ) • v := by
  rfl

/-- The simplified subspace beamforming vector `w_ξ` from Corollary 1 (Eq. (14)):
`w_ξ = (ξ h_c + (1 - ξ) h_s e^{-j ∠α_{12}}) / ‖ξ h_c + (1 - ξ) h_s e^{-j ∠α_{12}}‖`. -/
noncomputable def subspaceBeamformer {M : ℕ} (N L : ℕ) (p αs ξ : ℝ)
    (hc hs : EuclideanSpace ℂ (Fin M)) : EuclideanSpace ℂ (Fin M) :=
  let v := (ξ : ℂ) • hc + ((1 - ξ : ℝ) : ℂ) • (phaseAlign N L p αs hc hs • hs)
  (‖v‖⁻¹ : ℝ) • v

lemma subspaceBeamformer_def {M : ℕ} (N L : ℕ) (p αs ξ : ℝ)
    (hc hs : EuclideanSpace ℂ (Fin M)) :
    subspaceBeamformer N L p αs ξ hc hs =
      let v := (ξ : ℂ) • hc + ((1 - ξ : ℝ) : ℂ) • (phaseAlign N L p αs hc hs • hs)
      (‖v‖⁻¹ : ℝ) • v := by
  rfl

/-- Instantaneous communication rate achieved by `paretoBeamformer`. -/
noncomputable def paretoInstCommRate {M : ℕ} (N L : ℕ) (p αs α : ℝ)
    (hs hc : EuclideanSpace ℂ (Fin M)) : ℝ :=
  commRate p hc (paretoBeamformer N L p αs α hc hs)

lemma paretoInstCommRate_def {M : ℕ} (N L : ℕ) (p αs α : ℝ)
    (hs hc : EuclideanSpace ℂ (Fin M)) :
    paretoInstCommRate N L p αs α hs hc =
      commRate p hc (paretoBeamformer N L p αs α hc hs) := by rfl

/-- Instantaneous sensing rate achieved by `paretoBeamformer`. -/
noncomputable def paretoInstSensingRate {M : ℕ} (N L : ℕ) (p αs α : ℝ)
    (hs hc : EuclideanSpace ℂ (Fin M)) : ℝ :=
  sensingRate N L p αs hs (paretoBeamformer N L p αs α hc hs)

lemma paretoInstSensingRate_def {M : ℕ} (N L : ℕ) (p αs α : ℝ)
    (hs hc : EuclideanSpace ℂ (Fin M)) :
    paretoInstSensingRate N L p αs α hs hc =
      sensingRate N L p αs hs (paretoBeamformer N L p αs α hc hs) := by rfl

/-- Ergodic communication rate `R_c^α = E[paretoInstCommRate]` for fixed `α`. -/
noncomputable def paretoErgodicCommRate {M : ℕ} (N L : ℕ) (p αc αs α : ℝ)
    (hs : EuclideanSpace ℂ (Fin M)) : ℝ :=
  ∫ hc, paretoInstCommRate N L p αs α hs hc ∂(rayleighChannelMeasure M αc)

lemma paretoErgodicCommRate_def {M : ℕ} (N L : ℕ) (p αc αs α : ℝ)
    (hs : EuclideanSpace ℂ (Fin M)) :
    paretoErgodicCommRate N L p αc αs α hs =
      ∫ hc, paretoInstCommRate N L p αs α hs hc ∂(rayleighChannelMeasure M αc) := by rfl

/-- Average sensing rate `R_s^α = E[paretoInstSensingRate]` for fixed `α`. -/
noncomputable def paretoAvgSensingRate {M : ℕ} (N L : ℕ) (p αc αs α : ℝ)
    (hs : EuclideanSpace ℂ (Fin M)) : ℝ :=
  ∫ hc, paretoInstSensingRate N L p αs α hs hc ∂(rayleighChannelMeasure M αc)

lemma paretoAvgSensingRate_def {M : ℕ} (N L : ℕ) (p αc αs α : ℝ)
    (hs : EuclideanSpace ℂ (Fin M)) :
    paretoAvgSensingRate N L p αc αs α hs =
      ∫ hc, paretoInstSensingRate N L p αs α hs hc ∂(rayleighChannelMeasure M αc) := by rfl

/-- Outage probability `Pr(paretoInstCommRate < R_0)` for fixed `α`. -/
noncomputable def paretoOutageProb {M : ℕ} (N L : ℕ) (p αc αs α R0 : ℝ)
    (hs : EuclideanSpace ℂ (Fin M)) : ℝ :=
  (rayleighChannelMeasure M αc).real {hc | paretoInstCommRate N L p αs α hs hc < R0}

lemma paretoOutageProb_def {M : ℕ} (N L : ℕ) (p αc αs α R0 : ℝ)
    (hs : EuclideanSpace ℂ (Fin M)) :
    paretoOutageProb N L p αc αs α R0 hs =
      (rayleighChannelMeasure M αc).real {hc | paretoInstCommRate N L p αs α hs hc < R0} := by rfl

/-! ### Frequency-Division Sensing and Communications (FDSAC, §IV) -/

/-- Instantaneous FDSAC communication rate:
`κ log_2(1 + (μ / κ) p ‖h_c‖^2)` (continuously extended by `0` at `κ = 0`). -/
noncomputable def fdsacInstCommRate {M : ℕ} (p κ μ : ℝ)
    (hc : EuclideanSpace ℂ (Fin M)) : ℝ :=
  let _ := Classical.propDecidable
  if κ = 0 then 0 else κ * Real.logb 2 (1 + (μ / κ) * p * ‖hc‖ ^ 2)

lemma fdsacInstCommRate_def {M : ℕ} (p κ μ : ℝ) (hc : EuclideanSpace ℂ (Fin M)) :
    fdsacInstCommRate p κ μ hc =
      let _ := Classical.propDecidable
      if κ = 0 then 0 else κ * Real.logb 2 (1 + (μ / κ) * p * ‖hc‖ ^ 2) := by rfl

/-- Ergodic FDSAC communication rate `R_c^f = E[fdsacInstCommRate]`. -/
noncomputable def fdsacErgodicCommRate (M : ℕ) (p αc κ μ : ℝ) : ℝ :=
  ∫ hc, fdsacInstCommRate p κ μ hc ∂(rayleighChannelMeasure M αc)

lemma fdsacErgodicCommRate_def (M : ℕ) (p αc κ μ : ℝ) :
    fdsacErgodicCommRate M p αc κ μ =
      ∫ hc, fdsacInstCommRate p κ μ hc ∂(rayleighChannelMeasure M αc) := by rfl

/-- FDSAC outage probability `Pr(fdsacInstCommRate < R_0)`. -/
noncomputable def fdsacOutageProb (M : ℕ) (p αc κ μ R0 : ℝ) : ℝ :=
  (rayleighChannelMeasure M αc).real {hc | fdsacInstCommRate p κ μ hc < R0}

lemma fdsacOutageProb_def (M : ℕ) (p αc κ μ R0 : ℝ) :
    fdsacOutageProb M p αc κ μ R0 =
      (rayleighChannelMeasure M αc).real {hc | fdsacInstCommRate p κ μ hc < R0} := by rfl

/-- FDSAC sensing rate:
`((1 - κ) / L) log_2(1 + ((1 - μ) / (1 - κ)) p N L α_s ‖h_s‖^2)`
(continuously extended by `0` at `κ = 1`). -/
noncomputable def fdsacSensingRate {M : ℕ} (N L : ℕ) (p αs κ μ : ℝ)
    (hs : EuclideanSpace ℂ (Fin M)) : ℝ :=
  let _ := Classical.propDecidable
  if κ = 1 then 0
  else ((1 - κ) / (L : ℝ)) *
    Real.logb 2 (1 + ((1 - μ) / (1 - κ)) * p * (N : ℝ) * (L : ℝ) * αs * ‖hs‖ ^ 2)

lemma fdsacSensingRate_def {M : ℕ} (N L : ℕ) (p αs κ μ : ℝ)
    (hs : EuclideanSpace ℂ (Fin M)) :
    fdsacSensingRate N L p αs κ μ hs =
      let _ := Classical.propDecidable
      if κ = 1 then 0
      else ((1 - κ) / (L : ℝ)) *
        Real.logb 2 (1 + ((1 - μ) / (1 - κ)) * p * (N : ℝ) * (L : ℝ) * αs * ‖hs‖ ^ 2) := by rfl

/-! ### Instantaneous and Ergodic Achievable Rate Regions -/

/-- Instantaneous ISAC achievable rate region for fixed channels `(h_c, h_s)`:
all pairs `(R^s, R^c) ≥ (0, 0)` dominated by `(sensingRate w, commRate w)` for some unit `w`. -/
def instISACRateRegion {M : ℕ} (N L : ℕ) (p αs : ℝ)
    (hc hs : EuclideanSpace ℂ (Fin M)) : Set (ℝ × ℝ) :=
  {q | ∃ w : EuclideanSpace ℂ (Fin M), ‖w‖ = 1 ∧
    q.1 ∈ Set.Icc 0 (sensingRate N L p αs hs w) ∧ q.2 ∈ Set.Icc 0 (commRate p hc w)}

lemma mem_instISACRateRegion_iff {M : ℕ} (N L : ℕ) (p αs : ℝ)
    (hc hs : EuclideanSpace ℂ (Fin M)) (q : ℝ × ℝ) :
    q ∈ instISACRateRegion N L p αs hc hs ↔
      ∃ w : EuclideanSpace ℂ (Fin M), ‖w‖ = 1 ∧
        q.1 ∈ Set.Icc 0 (sensingRate N L p αs hs w) ∧ q.2 ∈ Set.Icc 0 (commRate p hc w) := by
  rfl

/-- Instantaneous FDSAC rate region for fixed channels `(h_c, h_s)`. -/
def instFDSACRateRegion {M : ℕ} (N L : ℕ) (p αs : ℝ)
    (hc hs : EuclideanSpace ℂ (Fin M)) : Set (ℝ × ℝ) :=
  {q | ∃ κ ∈ Set.Icc (0 : ℝ) 1, ∃ μ ∈ Set.Icc (0 : ℝ) 1,
    q.1 ∈ Set.Icc 0 (fdsacSensingRate N L p αs κ μ hs) ∧
    q.2 ∈ Set.Icc 0 (fdsacInstCommRate p κ μ hc)}

lemma mem_instFDSACRateRegion_iff {M : ℕ} (N L : ℕ) (p αs : ℝ)
    (hc hs : EuclideanSpace ℂ (Fin M)) (q : ℝ × ℝ) :
    q ∈ instFDSACRateRegion N L p αs hc hs ↔
      ∃ κ ∈ Set.Icc (0 : ℝ) 1, ∃ μ ∈ Set.Icc (0 : ℝ) 1,
        q.1 ∈ Set.Icc 0 (fdsacSensingRate N L p αs κ μ hs) ∧
        q.2 ∈ Set.Icc 0 (fdsacInstCommRate p κ μ hc) := by
  rfl

/-- Ergodic FDSAC rate region `C_f` (Corollary 4, Eq. (16)). -/
def ergodicFDSACRateRegion {M : ℕ} (N L : ℕ) (p αc αs : ℝ)
    (hs : EuclideanSpace ℂ (Fin M)) : Set (ℝ × ℝ) :=
  {q | ∃ κ ∈ Set.Icc (0 : ℝ) 1, ∃ μ ∈ Set.Icc (0 : ℝ) 1,
    q.1 ∈ Set.Icc 0 (fdsacSensingRate N L p αs κ μ hs) ∧
    q.2 ∈ Set.Icc 0 (fdsacErgodicCommRate M p αc κ μ)}

lemma mem_ergodicFDSACRateRegion_iff {M : ℕ} (N L : ℕ) (p αc αs : ℝ)
    (hs : EuclideanSpace ℂ (Fin M)) (q : ℝ × ℝ) :
    q ∈ ergodicFDSACRateRegion N L p αc αs hs ↔
      ∃ κ ∈ Set.Icc (0 : ℝ) 1, ∃ μ ∈ Set.Icc (0 : ℝ) 1,
        q.1 ∈ Set.Icc 0 (fdsacSensingRate N L p αs κ μ hs) ∧
        q.2 ∈ Set.Icc 0 (fdsacErgodicCommRate M p αc κ μ) := by
  rfl

/-- Literal constant-`α` ergodic ISAC rate region from Remark 11 (Eq. (15)):
`C_i = {(R^s, R^c) | R^s ∈ [0, R_s^α], R^c ∈ [0, R_c^α], α ∈ [0, 1]}`. -/
def ergodicISACConstAlphaRateRegion {M : ℕ} (N L : ℕ) (p αc αs : ℝ)
    (hs : EuclideanSpace ℂ (Fin M)) : Set (ℝ × ℝ) :=
  {q | ∃ α ∈ Set.Icc (0 : ℝ) 1,
    q.1 ∈ Set.Icc 0 (paretoAvgSensingRate N L p αc αs α hs) ∧
    q.2 ∈ Set.Icc 0 (paretoErgodicCommRate N L p αc αs α hs)}

lemma mem_ergodicISACConstAlphaRateRegion_iff {M : ℕ} (N L : ℕ) (p αc αs : ℝ)
    (hs : EuclideanSpace ℂ (Fin M)) (q : ℝ × ℝ) :
    q ∈ ergodicISACConstAlphaRateRegion N L p αc αs hs ↔
      ∃ α ∈ Set.Icc (0 : ℝ) 1,
        q.1 ∈ Set.Icc 0 (paretoAvgSensingRate N L p αc αs α hs) ∧
        q.2 ∈ Set.Icc 0 (paretoErgodicCommRate N L p αc αs α hs) := by
  rfl

/-- Full ergodic achievable ISAC rate region over all measurable unit-norm beamforming
policies `w : EuclideanSpace ℂ (Fin M) → EuclideanSpace ℂ (Fin M)`. -/
def ergodicISACAchievableRateRegion {M : ℕ} (N L : ℕ) (p αc αs : ℝ)
    (hs : EuclideanSpace ℂ (Fin M)) : Set (ℝ × ℝ) :=
  {q | ∃ w : EuclideanSpace ℂ (Fin M) → EuclideanSpace ℂ (Fin M),
    Measurable w ∧ (∀ hc, hc ≠ 0 → ‖w hc‖ = 1) ∧
    q.1 ∈ Set.Icc 0 (∫ hc, sensingRate N L p αs hs (w hc) ∂(rayleighChannelMeasure M αc)) ∧
    q.2 ∈ Set.Icc 0 (∫ hc, commRate p hc (w hc) ∂(rayleighChannelMeasure M αc))}

lemma mem_ergodicISACAchievableRateRegion_iff {M : ℕ} (N L : ℕ) (p αc αs : ℝ)
    (hs : EuclideanSpace ℂ (Fin M)) (q : ℝ × ℝ) :
    q ∈ ergodicISACAchievableRateRegion N L p αc αs hs ↔
      ∃ w : EuclideanSpace ℂ (Fin M) → EuclideanSpace ℂ (Fin M),
        Measurable w ∧ (∀ hc, hc ≠ 0 → ‖w hc‖ = 1) ∧
        q.1 ∈ Set.Icc 0 (∫ hc, sensingRate N L p αs hs (w hc) ∂(rayleighChannelMeasure M αc)) ∧
        q.2 ∈ Set.Icc 0 (∫ hc, commRate p hc (w hc) ∂(rayleighChannelMeasure M αc)) := by
  rfl

/-! ### Foundational Rayleigh Channel Distribution Laws -/

private lemma posSemidef_smul_one {M : ℕ} {αc : ℝ} (hα : 0 ≤ αc) :
    ((αc : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ)).PosSemidef := by
  have h1 : (1 : Matrix (Fin M) (Fin M) ℂ).PosSemidef := Matrix.PosSemidef.one
  simpa [Complex.real_smul] using h1.smul hα

private lemma expMeasure_eq_gammaMeasure_one {r : ℝ} :
    expMeasure r = gammaMeasure 1 r := by
  simp [expMeasure, gammaMeasure]

private lemma map_const_mul_expMeasure_one {c : ℝ} (hc : 0 < c) :
    (expMeasure 1).map (fun x ↦ c * x) = gammaMeasure 1 c⁻¹ := by
  rw [expMeasure_eq_gammaMeasure_one]
  simpa [one_div] using TauCeti.Probability.gammaMeasure_map_const_mul (a := 1) (r := 1) hc

private lemma map_scale_properComplexGaussian {M : ℕ} {αc : ℝ} (hα : 0 < αc) :
    (TauCeti.Probability.properComplexGaussianMeasure (0 : Fin M → ℂ)
      (1 : Matrix (Fin M) (Fin M) ℂ)).map (fun z : Fin M → ℂ ↦ (Real.sqrt αc : ℂ) • z) =
      TauCeti.Probability.properComplexGaussianMeasure (0 : Fin M → ℂ)
        ((αc : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ)) := by
  have h1 : (1 : Matrix (Fin M) (Fin M) ℂ).PosSemidef := Matrix.PosSemidef.one
  have haff := TauCeti.Probability.map_affine_properComplexGaussianMeasure (0 : Fin M → ℂ) h1
    ((Real.sqrt αc : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ)) 0
  have hsqrt : (Real.sqrt αc : ℂ) * (Real.sqrt αc : ℂ) = (αc : ℂ) := by
    exact_mod_cast Real.mul_self_sqrt hα.le
  have hcov : ((Real.sqrt αc : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ)) * 1 *
      ((Real.sqrt αc : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ))ᴴ =
      (αc : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ) := by
    rw [Matrix.mul_one, Matrix.conjTranspose_smul, Matrix.conjTranspose_one, Complex.star_def,
      Complex.conj_ofReal, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul, hsqrt]
  have hfn : (fun z : Fin M → ℂ ↦
      ((Real.sqrt αc : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ)) *ᵥ z + 0) =
      fun z : Fin M → ℂ ↦ (Real.sqrt αc : ℂ) • z := by
    ext z i
    simp [Matrix.smul_mulVec]
  rw [hfn, hcov, Matrix.mulVec_zero, add_zero] at haff
  exact haff

/-- Under `rayleighChannelMeasure M αc` (`M ≥ 1`, `αc > 0`), the squared channel norm `‖h_c‖^2`
follows the Gamma distribution `gammaMeasure M αc⁻¹`. -/
theorem hasLaw_norm_sq_rayleighChannel {M : ℕ} (hM : 0 < M) {αc : ℝ} (hα : 0 < αc) :
    HasLaw (fun hc : EuclideanSpace ℂ (Fin M) ↦ ‖hc‖ ^ 2)
      (gammaMeasure (M : ℝ) αc⁻¹) (rayleighChannelMeasure M αc) := by
  classical
  set P₀ : Measure (Fin M → ℂ) :=
    TauCeti.Probability.properComplexGaussianMeasure (0 : Fin M → ℂ)
      (1 : Matrix (Fin M) (Fin M) ℂ)
  set P : Measure (Fin M → ℂ) :=
    TauCeti.Probability.properComplexGaussianMeasure (0 : Fin M → ℂ)
      ((αc : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ))
  have hscale : P₀.map (fun z : Fin M → ℂ ↦ (Real.sqrt αc : ℂ) • z) = P :=
    map_scale_properComplexGaussian hα
  have hind_coord : iIndepFun (fun (i : Fin M) (z : Fin M → ℂ) ↦ z i) P₀ :=
    PaperLib.ProbabilityTheory.iIndepFun_eval_properComplexGaussianMeasure_one
  have hind_sq : iIndepFun (fun (i : Fin M) (z : Fin M → ℂ) ↦ ‖z i‖ ^ 2) P₀ :=
    hind_coord.comp (fun _ z ↦ ‖z‖ ^ 2) (fun _ ↦ (continuous_norm.pow 2).measurable)
  have hlaw_coord : ∀ i : Fin M, HasLaw (fun z : Fin M → ℂ ↦ ‖z i‖ ^ 2) (gammaMeasure 1 1) P₀ := by
    intro i
    refine ⟨(continuous_norm.comp (continuous_apply i)).pow 2 |>.measurable.aemeasurable, ?_⟩
    have h := TauCeti.Probability.map_norm_sq_sub_eval_properComplexGaussianMeasure
      (0 : Fin M → ℂ) (C := (1 : Matrix (Fin M) (Fin M) ℂ)) Matrix.PosSemidef.one i
    simpa [P₀, expMeasure_eq_gammaMeasure_one] using h
  have hsum_P0 :
      HasLaw (fun z : Fin M → ℂ ↦ ∑ i : Fin M, ‖z i‖ ^ 2) (gammaMeasure (M : ℝ) 1) P₀ := by
    have hs : (Finset.univ : Finset (Fin M)).Nonempty :=
      ⟨⟨0, hM⟩, Finset.mem_univ _⟩
    have h := ProbabilityTheory.iIndepFun.hasLaw_sum_gammaMeasure
      (s := Finset.univ) (a := fun _ : Fin M ↦ (1 : ℝ)) (r := 1)
      hind_sq zero_lt_one hs (fun _ _ ↦ zero_lt_one) (fun i _ ↦ hlaw_coord i)
    simpa [Finset.sum_const, Finset.card_univ, Fintype.card_fin] using h
  have hmeas_sum : Measurable (fun z : Fin M → ℂ ↦ ∑ i : Fin M, ‖z i‖ ^ 2) :=
    Finset.measurable_sum _ fun i _ ↦
      (continuous_norm.comp (continuous_apply i)).pow 2 |>.measurable
  have hsum_P :
      HasLaw (fun z : Fin M → ℂ ↦ ∑ i : Fin M, ‖z i‖ ^ 2) (gammaMeasure (M : ℝ) αc⁻¹) P := by
    refine ⟨hmeas_sum.aemeasurable, ?_⟩
    rw [← hscale]
    have hmeas_smul : Measurable (fun z : Fin M → ℂ ↦ (Real.sqrt αc : ℂ) • z) :=
      (continuous_id.const_smul (Real.sqrt αc : ℂ)).measurable
    rw [Measure.map_map hmeas_sum hmeas_smul]
    have hcomp :
        ((fun z : Fin M → ℂ ↦ ∑ i : Fin M, ‖z i‖ ^ 2) ∘
          fun z : Fin M → ℂ ↦ (Real.sqrt αc : ℂ) • z) =
          (fun x : ℝ ↦ αc * x) ∘ (fun z : Fin M → ℂ ↦ ∑ i : Fin M, ‖z i‖ ^ 2) := by
      ext z
      simp only [Function.comp_apply, Pi.smul_apply, smul_eq_mul, norm_mul,
        Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg αc), mul_pow,
        Real.sq_sqrt hα.le, Finset.mul_sum]
    rw [hcomp, ← Measure.map_map (measurable_const_mul αc) hmeas_sum, hsum_P0.map_eq]
    simpa [one_div] using TauCeti.Probability.gammaMeasure_map_const_mul (a := (M : ℝ)) (r := 1) hα
  have hmeas_normSq : Measurable (fun hc : EuclideanSpace ℂ (Fin M) ↦ ‖hc‖ ^ 2) :=
    (continuous_norm.pow 2).measurable
  refine ⟨hmeas_normSq.aemeasurable, ?_⟩
  rw [rayleighChannelMeasure_def]
  rw [Measure.map_map hmeas_normSq (measurable_toLp_fin M)]
  have hnorm :
      ((fun hc : EuclideanSpace ℂ (Fin M) ↦ ‖hc‖ ^ 2) ∘ WithLp.toLp 2) =
        fun z : Fin M → ℂ ↦ ∑ i : Fin M, ‖z i‖ ^ 2 := by
    ext z
    simp [EuclideanSpace.norm_sq_eq]
  rw [hnorm]
  exact hsum_P.map_eq

/-- Under `rayleighChannelMeasure M αc` (`αc > 0`), for any nonzero vector `w`, the squared inner
product `‖inner ℂ w h_c‖^2` follows `gammaMeasure 1 (αc * ‖w‖^2)⁻¹`. -/
theorem hasLaw_norm_inner_sq_rayleighChannel {M : ℕ} {αc : ℝ} (hα : 0 < αc)
    {w : EuclideanSpace ℂ (Fin M)} (hw : w ≠ 0) :
    HasLaw (fun hc : EuclideanSpace ℂ (Fin M) ↦ ‖inner ℂ w hc‖ ^ 2)
      (gammaMeasure 1 (αc * ‖w‖ ^ 2)⁻¹) (rayleighChannelMeasure M αc) := by
  classical
  have hwnorm_pos : 0 < ‖w‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hw)
  have hvar_pos : 0 < αc * ‖w‖ ^ 2 := mul_pos hα hwnorm_pos
  set Lmat : Matrix (Fin 1) (Fin M) ℂ := Matrix.of (fun _ j ↦ star (w.ofLp j))
  set C : Matrix (Fin M) (Fin M) ℂ := (αc : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ)
  have hC : C.PosSemidef := posSemidef_smul_one hα.le
  set P : Measure (Fin M → ℂ) := TauCeti.Probability.properComplexGaussianMeasure 0 C
  have haff := TauCeti.Probability.map_affine_properComplexGaussianMeasure (0 : Fin M → ℂ) hC Lmat 0
  have hLCL : (Lmat * C * Lmatᴴ) 0 0 = ((αc * ‖w‖ ^ 2 : ℝ) : ℂ) := by
    have hnorm : ∑ j : Fin M, (star (w.ofLp j)) * w.ofLp j = ((‖w‖ ^ 2 : ℝ) : ℂ) := by
      rw [EuclideanSpace.norm_sq_eq]
      push_cast
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      push_cast
      rfl
    simp only [C, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_apply, smul_eq_mul,
      Matrix.mul_apply, Matrix.conjTranspose_apply, Lmat, Matrix.of_apply, star_star]
    simp_rw [mul_assoc]
    rw [← Finset.mul_sum, hnorm]
    push_cast
    ring
  have hLCL_psd : (Lmat * C * Lmatᴴ).PosSemidef := hC.mul_mul_conjTranspose_same Lmat
  have hmod := TauCeti.Probability.map_norm_sq_sub_eval_properComplexGaussianMeasure
    (0 : Fin 1 → ℂ) hLCL_psd (0 : Fin 1)
  have hmeas_aff : Measurable (fun z : Fin M → ℂ ↦ Lmat *ᵥ z + (0 : Fin 1 → ℂ)) := by
    refine Measurable.of_eval fun i ↦ ?_
    simp only [Pi.add_apply, Pi.zero_apply, add_zero, Matrix.mulVec, dotProduct]
    exact Finset.measurable_sum _ fun j _ ↦ measurable_const.mul (measurable_pi_apply j)
  have hmeas_sq0 : Measurable (fun y : Fin 1 → ℂ ↦ ‖y 0 - (0 : Fin 1 → ℂ) 0‖ ^ 2) :=
    ((continuous_norm.comp ((continuous_apply 0).sub continuous_const)).pow 2).measurable
  have hmap_P : P.map (fun z : Fin M → ℂ ↦ ‖inner ℂ w (WithLp.toLp 2 z)‖ ^ 2) =
      gammaMeasure 1 (αc * ‖w‖ ^ 2)⁻¹ := by
    have heq :
        (fun z : Fin M → ℂ ↦ ‖inner ℂ w (WithLp.toLp 2 z)‖ ^ 2) =
          (fun y : Fin 1 → ℂ ↦ ‖y 0 - (0 : Fin 1 → ℂ) 0‖ ^ 2) ∘
            (fun z : Fin M → ℂ ↦ Lmat *ᵥ z + 0) := by
      ext z
      simp only [Function.comp_apply, Pi.zero_apply, add_zero, sub_zero,
        Matrix.mulVec, dotProduct, Lmat, Matrix.of_apply, EuclideanSpace.inner_eq_star_dotProduct,
        Pi.star_apply, mul_comm]
    rw [heq, ← Measure.map_map hmeas_sq0 hmeas_aff]
    have haff0 : P.map (fun z ↦ Lmat *ᵥ z + 0) =
        TauCeti.Probability.properComplexGaussianMeasure 0 (Lmat * C * Lmatᴴ) := by
      simpa [P] using haff
    rw [haff0, hmod, hLCL, Complex.ofReal_re, map_const_mul_expMeasure_one hvar_pos]
  have hmeas_inner : Measurable (fun hc : EuclideanSpace ℂ (Fin M) ↦ ‖inner ℂ w hc‖ ^ 2) :=
    ((continuous_norm.comp (continuous_const.inner continuous_id)).pow 2).measurable
  refine ⟨hmeas_inner.aemeasurable, ?_⟩
  rw [rayleighChannelMeasure_def]
  rw [Measure.map_map hmeas_inner (measurable_toLp_fin M)]
  exact hmap_P

/-- Under `rayleighChannelMeasure M αc` (`M ≥ 1`, `αc > 0`), the channel `h_c` is almost surely
nonzero. -/
theorem ae_ne_zero_rayleighChannel {M : ℕ} (hM : 0 < M) {αc : ℝ} (hα : 0 < αc) :
    ∀ᵐ hc ∂(rayleighChannelMeasure M αc), hc ≠ 0 := by
  have hlaw := hasLaw_norm_sq_rayleighChannel hM hα
  have hpos : ∀ᵐ x ∂gammaMeasure (M : ℝ) αc⁻¹, 0 < x :=
    TauCeti.Probability.ae_pos_gammaMeasure (M : ℝ) αc⁻¹
  rw [← hlaw.map_eq] at hpos
  have hae := ae_of_ae_map hlaw.aemeasurable hpos
  filter_upwards [hae] with hc hhc
  intro h0
  simp [h0] at hhc

/-- Under `rayleighChannelMeasure M αc` (`αc > 0`), for any nonzero vector `w`, `inner ℂ w h_c ≠ 0`
almost surely. -/
theorem ae_inner_ne_zero_rayleighChannel {M : ℕ} {αc : ℝ} (hα : 0 < αc)
    {w : EuclideanSpace ℂ (Fin M)} (hw : w ≠ 0) :
    ∀ᵐ hc ∂(rayleighChannelMeasure M αc), inner ℂ w hc ≠ 0 := by
  have hlaw := hasLaw_norm_inner_sq_rayleighChannel hα hw
  have hpos : ∀ᵐ x ∂gammaMeasure 1 (αc * ‖w‖ ^ 2)⁻¹, 0 < x :=
    TauCeti.Probability.ae_pos_gammaMeasure 1 (αc * ‖w‖ ^ 2)⁻¹
  rw [← hlaw.map_eq] at hpos
  have hae := ae_of_ae_map hlaw.aemeasurable hpos
  filter_upwards [hae] with hc hhc
  intro h0
  simp [h0] at hhc

/-- Under `rayleighChannelMeasure M αc` (`αc > 0`), for any unit vector `w`,
the parallel squared component `‖inner ℂ w h_c‖^2` and orthogonal squared component
`‖h_c‖^2 - ‖inner ℂ w h_c‖^2` are independent. -/
theorem indepFun_proj_orth_rayleighChannel {M : ℕ} {αc : ℝ} (hα : 0 < αc)
    {w : EuclideanSpace ℂ (Fin M)} (hw : ‖w‖ = 1) :
    IndepFun (fun hc : EuclideanSpace ℂ (Fin M) ↦ ‖inner ℂ w hc‖ ^ 2)
      (fun hc : EuclideanSpace ℂ (Fin M) ↦ ‖hc‖ ^ 2 - ‖inner ℂ w hc‖ ^ 2)
      (rayleighChannelMeasure M αc) := by
  classical
  set Pmat : Matrix (Fin M) (Fin M) ℂ := Matrix.of fun i j ↦ w.ofLp i * star (w.ofLp j)
  have hHer : Pmat.IsHermitian := by
    ext i j
    simp [Pmat, Matrix.conjTranspose_apply, mul_comm]
  have hsq : ∑ k : Fin M, ‖w.ofLp k‖ ^ 2 = 1 := by
    rw [← EuclideanSpace.norm_sq_eq, hw, one_pow]
  have hIdem : Pmat * Pmat = Pmat := by
    ext i j
    have hwn : ∑ k : Fin M, star (w.ofLp k) * w.ofLp k = 1 := by
      calc
        ∑ k : Fin M, star (w.ofLp k) * w.ofLp k
            = ∑ k : Fin M, ((‖w.ofLp k‖ ^ 2 : ℝ) : ℂ) := by
              refine Finset.sum_congr rfl fun k _ ↦ ?_
              rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
        _ = ((∑ k : Fin M, ‖w.ofLp k‖ ^ 2 : ℝ) : ℂ) := by push_cast; rfl
        _ = 1 := by rw [hsq]; norm_num
    simp only [Matrix.mul_apply, Pmat, Matrix.of_apply]
    calc
      ∑ k : Fin M, w.ofLp i * star (w.ofLp k) * (w.ofLp k * star (w.ofLp j))
          = w.ofLp i * (∑ k : Fin M, star (w.ofLp k) * w.ofLp k) * star (w.ofLp j) := by
            rw [Finset.mul_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun k _ ↦ by ring
      _ = w.ofLp i * star (w.ofLp j) := by rw [hwn, mul_one]
  have hind_vec :
      IndepFun (fun g : Fin M → ℂ ↦ Pmat *ᵥ g) (fun g : Fin M → ℂ ↦ (1 - Pmat) *ᵥ g)
        (TauCeti.Probability.properComplexGaussianMeasure (0 : Fin M → ℂ)
          ((αc : ℝ) • (1 : Matrix (Fin M) (Fin M) ℂ))) :=
    ProbabilityTheory.indepFun_mulVec_sub_one_properComplexGaussianMeasure_of_isHermitian_idempotent
      hα.le hHer hIdem
  have hind_norm :
      IndepFun (fun g : Fin M → ℂ ↦ ∑ i : Fin M, ‖(Pmat *ᵥ g) i‖ ^ 2)
        (fun g : Fin M → ℂ ↦ ∑ i : Fin M, ‖((1 - Pmat) *ᵥ g) i‖ ^ 2)
        (TauCeti.Probability.properComplexGaussianMeasure (0 : Fin M → ℂ)
          ((αc : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ))) := by
    have hsmul : ((αc : ℝ) • (1 : Matrix (Fin M) (Fin M) ℂ)) =
        ((αc : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ)) := by
      ext i j; simp [Complex.real_smul]
    rw [← hsmul]
    have hmeas_sum : Measurable (fun v : Fin M → ℂ ↦ ∑ i : Fin M, ‖v i‖ ^ 2) :=
      Finset.measurable_sum _ fun i _ ↦
        (continuous_norm.comp (continuous_apply i)).pow 2 |>.measurable
    exact hind_vec.comp hmeas_sum hmeas_sum
  have hP_norm : ∀ g : Fin M → ℂ,
      ∑ i : Fin M, ‖(Pmat *ᵥ g) i‖ ^ 2 = ‖inner ℂ w (WithLp.toLp 2 g)‖ ^ 2 := by
    intro g
    have hinner : ∀ i : Fin M, (Pmat *ᵥ g) i = w.ofLp i * inner ℂ w (WithLp.toLp 2 g) := by
      intro i
      simp only [Matrix.mulVec, dotProduct, Pmat, Matrix.of_apply,
        EuclideanSpace.inner_eq_star_dotProduct, Pi.star_apply]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    calc
      ∑ i : Fin M, ‖(Pmat *ᵥ g) i‖ ^ 2
          = ∑ i : Fin M, ‖w.ofLp i‖ ^ 2 * ‖inner ℂ w (WithLp.toLp 2 g)‖ ^ 2 := by
            refine Finset.sum_congr rfl fun i _ ↦ by rw [hinner i, norm_mul, mul_pow]
      _ = (∑ i : Fin M, ‖w.ofLp i‖ ^ 2) * ‖inner ℂ w (WithLp.toLp 2 g)‖ ^ 2 := by
            rw [← Finset.sum_mul]
      _ = ‖inner ℂ w (WithLp.toLp 2 g)‖ ^ 2 := by rw [hsq, one_mul]
  have hQ_norm : ∀ g : Fin M → ℂ,
      ∑ i : Fin M, ‖((1 - Pmat) *ᵥ g) i‖ ^ 2 =
        ‖WithLp.toLp 2 g‖ ^ 2 - ‖inner ℂ w (WithLp.toLp 2 g)‖ ^ 2 := by
    intro g
    set u : EuclideanSpace ℂ (Fin M) := WithLp.toLp 2 (Pmat *ᵥ g)
    set v : EuclideanSpace ℂ (Fin M) := WithLp.toLp 2 ((1 - Pmat) *ᵥ g)
    have huv : u + v = WithLp.toLp 2 g := by
      ext i
      simp [u, v, Matrix.sub_mulVec]
    have horth : inner ℂ u v = 0 := by
      have hPQ : Pmatᴴ * (1 - Pmat) = 0 := by
        rw [hHer.eq, Matrix.mul_sub, Matrix.mul_one, hIdem, sub_self]
      have hdot : star (Pmat *ᵥ g) ⬝ᵥ ((1 - Pmat) *ᵥ g) = 0 := by
        rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, hPQ,
          Matrix.vecMul_zero, zero_dotProduct]
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
      simpa [u, v] using hdot
    have hpyth : ‖u + v‖ ^ 2 = ‖u‖ ^ 2 + ‖v‖ ^ 2 := by
      simpa [sq] using norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero u v horth
    rw [huv] at hpyth
    have hu_sq : ‖u‖ ^ 2 = ‖inner ℂ w (WithLp.toLp 2 g)‖ ^ 2 := by
      simpa [u, EuclideanSpace.norm_sq_eq] using hP_norm g
    have hv_sq : ‖v‖ ^ 2 = ∑ i : Fin M, ‖((1 - Pmat) *ᵥ g) i‖ ^ 2 := by
      simp [v, EuclideanSpace.norm_sq_eq]
    linarith
  rw [rayleighChannelMeasure_def]
  have hmeas_p : Measurable (fun hc : EuclideanSpace ℂ (Fin M) ↦ ‖inner ℂ w hc‖ ^ 2) :=
    ((continuous_norm.comp (continuous_const.inner continuous_id)).pow 2).measurable
  have hmeas_q : Measurable (fun hc : EuclideanSpace ℂ (Fin M) ↦
      ‖hc‖ ^ 2 - ‖inner ℂ w hc‖ ^ 2) :=
    ((continuous_norm.pow 2).sub
      ((continuous_norm.comp (continuous_const.inner continuous_id)).pow 2)).measurable
  rw [indepFun_iff_measure_inter_preimage_eq_mul]
  intro s t hs ht
  rw [Measure.map_apply (measurable_toLp_fin M) ((hs.preimage hmeas_p).inter (ht.preimage hmeas_q)),
    Measure.map_apply (measurable_toLp_fin M) (hs.preimage hmeas_p),
    Measure.map_apply (measurable_toLp_fin M) (ht.preimage hmeas_q)]
  have h1 :
      (WithLp.toLp 2) ⁻¹' ((fun hc : EuclideanSpace ℂ (Fin M) ↦ ‖inner ℂ w hc‖ ^ 2) ⁻¹' s ∩
        (fun hc : EuclideanSpace ℂ (Fin M) ↦ ‖hc‖ ^ 2 - ‖inner ℂ w hc‖ ^ 2) ⁻¹' t) =
      (fun g : Fin M → ℂ ↦ ∑ i : Fin M, ‖(Pmat *ᵥ g) i‖ ^ 2) ⁻¹' s ∩
        (fun g : Fin M → ℂ ↦ ∑ i : Fin M, ‖((1 - Pmat) *ᵥ g) i‖ ^ 2) ⁻¹' t := by
    ext g; simp [hP_norm g, hQ_norm g]
  have h2 :
      (WithLp.toLp 2) ⁻¹' ((fun hc : EuclideanSpace ℂ (Fin M) ↦ ‖inner ℂ w hc‖ ^ 2) ⁻¹' s) =
      (fun g : Fin M → ℂ ↦ ∑ i : Fin M, ‖(Pmat *ᵥ g) i‖ ^ 2) ⁻¹' s := by
    ext g; simp [hP_norm g]
  have h3 :
      (WithLp.toLp 2) ⁻¹'
        ((fun hc : EuclideanSpace ℂ (Fin M) ↦ ‖hc‖ ^ 2 - ‖inner ℂ w hc‖ ^ 2) ⁻¹' t) =
      (fun g : Fin M → ℂ ↦ ∑ i : Fin M, ‖((1 - Pmat) *ᵥ g) i‖ ^ 2) ⁻¹' t := by
    ext g; simp [hQ_norm g]
  rw [h1, h2, h3]
  exact (indepFun_iff_measure_inter_preimage_eq_mul.mp hind_norm) s t hs ht

/-- Under `rayleighChannelMeasure M αc` (`M ≥ 2`, `αc > 0`), for `e₀ = EuclideanSpace.single 0 1`,
the orthogonal squared norm `‖h_c‖^2 - ‖inner ℂ e₀ h_c‖^2` follows `gammaMeasure (M - 1) αc⁻¹`. -/
theorem hasLaw_orth_norm_sq_single_rayleighChannel {M : ℕ} (hM : 2 ≤ M) {αc : ℝ} (hα : 0 < αc) :
    HasLaw (fun hc : EuclideanSpace ℂ (Fin M) ↦
      ‖hc‖ ^ 2 - ‖inner ℂ (EuclideanSpace.single ⟨0, by omega⟩ (1 : ℂ)) hc‖ ^ 2)
      (gammaMeasure ((M - 1 : ℕ) : ℝ) αc⁻¹) (rayleighChannelMeasure M αc) := by
  classical
  let i0 : Fin M := ⟨0, by omega⟩
  set s : Finset (Fin M) := Finset.univ.erase i0
  have hs_card : s.card = M - 1 := by
    simp [s, Finset.card_erase_of_mem (Finset.mem_univ i0)]
  have hs_ne : s.Nonempty := by
    rw [← Finset.card_pos, hs_card]
    omega
  set P₀ : Measure (Fin M → ℂ) :=
    TauCeti.Probability.properComplexGaussianMeasure (0 : Fin M → ℂ)
      (1 : Matrix (Fin M) (Fin M) ℂ)
  set P : Measure (Fin M → ℂ) :=
    TauCeti.Probability.properComplexGaussianMeasure (0 : Fin M → ℂ)
      ((αc : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ))
  have hscale : P₀.map (fun z : Fin M → ℂ ↦ (Real.sqrt αc : ℂ) • z) = P :=
    map_scale_properComplexGaussian hα
  have hind_sq : iIndepFun (fun (i : Fin M) (z : Fin M → ℂ) ↦ ‖z i‖ ^ 2) P₀ :=
    PaperLib.ProbabilityTheory.iIndepFun_eval_properComplexGaussianMeasure_one.comp
      (fun _ z ↦ ‖z‖ ^ 2) (fun _ ↦ (continuous_norm.pow 2).measurable)
  have hlaw_coord : ∀ i : Fin M, HasLaw (fun z : Fin M → ℂ ↦ ‖z i‖ ^ 2) (gammaMeasure 1 1) P₀ := by
    intro i
    refine ⟨(continuous_norm.comp (continuous_apply i)).pow 2 |>.measurable.aemeasurable, ?_⟩
    have h := TauCeti.Probability.map_norm_sq_sub_eval_properComplexGaussianMeasure
      (0 : Fin M → ℂ) (C := (1 : Matrix (Fin M) (Fin M) ℂ)) Matrix.PosSemidef.one i
    simpa [P₀, expMeasure_eq_gammaMeasure_one] using h
  have hsum_P0 :
      HasLaw (fun z : Fin M → ℂ ↦ ∑ i ∈ s, ‖z i‖ ^ 2)
        (gammaMeasure ((M - 1 : ℕ) : ℝ) 1) P₀ := by
    have h := ProbabilityTheory.iIndepFun.hasLaw_sum_gammaMeasure
      (s := s) (a := fun _ : Fin M ↦ (1 : ℝ)) (r := 1)
      hind_sq zero_lt_one hs_ne (fun _ _ ↦ zero_lt_one) (fun i _ ↦ hlaw_coord i)
    simpa [Finset.sum_const, hs_card] using h
  have hmeas_sum : Measurable (fun z : Fin M → ℂ ↦ ∑ i ∈ s, ‖z i‖ ^ 2) :=
    Finset.measurable_sum _ fun i _ ↦
      (continuous_norm.comp (continuous_apply i)).pow 2 |>.measurable
  have hsum_P :
      HasLaw (fun z : Fin M → ℂ ↦ ∑ i ∈ s, ‖z i‖ ^ 2)
        (gammaMeasure ((M - 1 : ℕ) : ℝ) αc⁻¹) P := by
    refine ⟨hmeas_sum.aemeasurable, ?_⟩
    rw [← hscale]
    have hmeas_smul : Measurable (fun z : Fin M → ℂ ↦ (Real.sqrt αc : ℂ) • z) :=
      (continuous_id.const_smul (Real.sqrt αc : ℂ)).measurable
    rw [Measure.map_map hmeas_sum hmeas_smul]
    have hcomp :
        ((fun z : Fin M → ℂ ↦ ∑ i ∈ s, ‖z i‖ ^ 2) ∘
          fun z : Fin M → ℂ ↦ (Real.sqrt αc : ℂ) • z) =
          (fun x : ℝ ↦ αc * x) ∘ (fun z : Fin M → ℂ ↦ ∑ i ∈ s, ‖z i‖ ^ 2) := by
      ext z
      simp only [Function.comp_apply, Pi.smul_apply, smul_eq_mul, norm_mul,
        Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg αc), mul_pow,
        Real.sq_sqrt hα.le, Finset.mul_sum]
    rw [hcomp, ← Measure.map_map (measurable_const_mul αc) hmeas_sum, hsum_P0.map_eq]
    simpa [one_div] using
      TauCeti.Probability.gammaMeasure_map_const_mul (a := ((M - 1 : ℕ) : ℝ)) (r := 1) hα
  have hmeas_q : Measurable (fun hc : EuclideanSpace ℂ (Fin M) ↦
      ‖hc‖ ^ 2 - ‖inner ℂ (EuclideanSpace.single i0 (1 : ℂ)) hc‖ ^ 2) :=
    ((continuous_norm.pow 2).sub
      ((continuous_norm.comp (continuous_const.inner continuous_id)).pow 2)).measurable
  refine ⟨hmeas_q.aemeasurable, ?_⟩
  rw [rayleighChannelMeasure_def, Measure.map_map hmeas_q (measurable_toLp_fin M)]
  have heq :
      ((fun hc : EuclideanSpace ℂ (Fin M) ↦
        ‖hc‖ ^ 2 - ‖inner ℂ (EuclideanSpace.single i0 (1 : ℂ)) hc‖ ^ 2) ∘ WithLp.toLp 2) =
        fun z : Fin M → ℂ ↦ ∑ i ∈ s, ‖z i‖ ^ 2 := by
    ext z
    simp only [Function.comp_apply, EuclideanSpace.norm_sq_eq, EuclideanSpace.inner_single_left,
      map_one, one_mul]
    have hadd := Finset.add_sum_erase (f := fun i : Fin M ↦ ‖z i‖ ^ 2)
      (s := Finset.univ) (a := i0) (Finset.mem_univ i0)
    linarith
  rw [heq]
  exact hsum_P.map_eq

/-- Unitary invariance of `rayleighChannelMeasure M αc`: for any unitary matrix `U`,
the pushforward by `z ↦ WithLp.toLp 2 (U *ᵥ z.ofLp)` preserves `rayleighChannelMeasure M αc`. -/
theorem map_unitary_rayleighChannelMeasure {M : ℕ} {αc : ℝ} (hα : 0 ≤ αc)
    {U : Matrix (Fin M) (Fin M) ℂ} (hU : U * Uᴴ = 1) :
    (rayleighChannelMeasure M αc).map
      (fun hc : EuclideanSpace ℂ (Fin M) ↦ WithLp.toLp 2 (U *ᵥ hc.ofLp)) =
      rayleighChannelMeasure M αc := by
  classical
  have hmeas_ofLp : Measurable (fun hc : EuclideanSpace ℂ (Fin M) ↦ hc.ofLp) :=
    (PiLp.continuous_ofLp 2 (fun _ : Fin M ↦ ℂ)).measurable
  have hmeas_mulVec : Measurable (fun z : Fin M → ℂ ↦ U *ᵥ z) := by
    refine Measurable.of_eval fun i ↦ ?_
    simp only [Matrix.mulVec, dotProduct]
    exact Finset.measurable_sum _ fun j _ ↦ measurable_const.mul (measurable_pi_apply j)
  have hmeas_aff : Measurable (fun z : Fin M → ℂ ↦ U *ᵥ z + 0) := by
    simpa using hmeas_mulVec
  have hmeas_U : Measurable (fun hc : EuclideanSpace ℂ (Fin M) ↦ WithLp.toLp 2 (U *ᵥ hc.ofLp)) :=
    (measurable_toLp_fin M).comp (hmeas_mulVec.comp hmeas_ofLp)
  rw [rayleighChannelMeasure_def, Measure.map_map hmeas_U (measurable_toLp_fin M)]
  have hcomp :
      ((fun hc : EuclideanSpace ℂ (Fin M) ↦ WithLp.toLp 2 (U *ᵥ hc.ofLp)) ∘ WithLp.toLp 2) =
        WithLp.toLp 2 ∘ (fun z : Fin M → ℂ ↦ U *ᵥ z + 0) := by
    ext z i
    simp
  rw [hcomp, ← Measure.map_map (measurable_toLp_fin M) hmeas_aff]
  have hC : ((αc : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ)).PosSemidef := posSemidef_smul_one hα
  have haff := TauCeti.Probability.map_affine_properComplexGaussianMeasure (0 : Fin M → ℂ) hC U 0
  have hcov : U * ((αc : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ)) * Uᴴ =
      (αc : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ) := by
    rw [Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hU]
  rw [hcov, Matrix.mulVec_zero, add_zero] at haff
  exact congrArg (Measure.map (WithLp.toLp 2)) haff

end

end Papers.arxiv_2307_15023
