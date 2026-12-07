module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yufei Bo, Yiheng Duan, Shuo Shao, Meixia
   Tao, "Joint Coding-Modulation for Digital Semantic Communications via Variational
   Autoencoder", arXiv:2310.06690 (v2), https://arxiv.org/abs/2310.06690. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Entropy.MultivariateGaussian
public import PaperLib.InformationTheory.Entropy.Shannon
public import Papers.arxiv_2310_06690.PosteriorBound
public import Papers.arxiv_2310_06690.SystemModel

import TauCeti.InformationTheory.KullbackLeibler.ChainRule
import TauCeti.Probability.Distributions.Gaussian.Density

/-!
# Variational Inference Lower Bound (VILB) for Joint Coding-Modulation

This module formalizes Section III-A (`Loss Function Design Based on Variational Inference Lower
Bound`, Theorem 1 `\label{th1}`, Eq. (4) `\label{elbo}`, and the posterior-matching equality
condition on line 370) together with Appendix A (`Proof of Theorem 1`, Lemma 1 `\label{lemmaVILB}`,
Eq. (20) `\label{lemma}`, and Eqs. (23)–(24) `\label{pz}`) of `arXiv:2310.06690v2`, under standard
Lean axioms.

## Main declarations

* `Papers.arxiv_2310_06690.entropyConstant`, `vilbSimple`, `generalLoss`,
  `miObj_eq_vilbSimple_add_klDiv`, `vilbSimple_le_miObj`, `generalLoss_eq_vilbSimple`,
  `generalLoss_le_miObj`, `generalLoss_eq_miObj_iff`, `generalLoss_eq_sample_expectation`:
  source-semantic entropy constant $K$, simpler variational lower bound `vilbSimple` (Lemma 1),
  operational loss $\mathcal{L}_{\mathrm{gen}}(\theta, \phi, \psi)$ (Theorem 1, VILB), exact
  conditional KL gap decomposition, posterior-matching equality iff, and sample-level tower
  expectation.
* `Papers.arxiv_2310_06690.decoderDensity_count_eq_real_singleton`,
  `relDiffEntropy_count_eq_shannonEntropyReal`, `toReal_relDiffEntropy_count`,
  `relDiffEntropy_volume_eq_multivariateDiffEntropy`, `jcmGaussianBpsk_generalLoss_lt_and_eq_miObj`:
  discrete `Measure.count` Shannon entropy bridge, continuous `volume` differential entropy bridge,
  and an intended-domain JCM witness on $(\mathrm{Bool}, \mathbb{R}^1, \mathbb{C}^1, \mathbb{C}^1)$
  exhibiting both strict inequality (`<`) and equality (`=`).

## Source correspondence

* Section III-A, Theorem 1, Eq. (4), and line 370
  (`conference_101719.tex`, lines 338–379, 416–421): `entropyConstant`, `generalLoss`,
  `generalLoss_le_miObj`, `generalLoss_eq_miObj_iff`, `generalLoss_eq_sample_expectation`.
* Appendix A, Lemma 1, Eq. (20), and Eqs. (23)–(24)
  (`conference_101719.tex`, lines 1355–1364, 1414–1430): `vilbSimple`,
  `miObj_eq_vilbSimple_add_klDiv`, `vilbSimple_le_miObj`, `generalLoss_eq_vilbSimple`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2310_06690

open MeasureTheory ProbabilityTheory InformationTheory TauCeti.Probability
open scoped ENNReal NNReal

noncomputable section

/-! ### Simpler Variational Bound (`vilbSimple`) and General Loss (`generalLoss`, VILB) -/

section JCMVariationalBound

/-- Source-and-semantic entropy constant $K = h_{m_S}((\mu_{SX})_1) + \lambda \cdot
h_{m_X}((\mu_{SX})_2)$ independent of encoder and decoder parameters. -/
def entropyConstant {S X : Type*} [MeasurableSpace S] [MeasurableSpace X]
    (mS : Measure S) (mX : Measure X) (μSX : Measure (S × X)) (lam : ℝ) : ℝ :=
  (relDiffEntropy mS μSX.fst).toReal + lam * (relDiffEntropy mX μSX.snd).toReal

/-- Definitional unfolding of `entropyConstant`. -/
theorem entropyConstant_def {S X : Type*} [MeasurableSpace S] [MeasurableSpace X]
    (mS : Measure S) (mX : Measure X) (μSX : Measure (S × X)) (lam : ℝ) :
    entropyConstant mS mX μSX lam =
      (relDiffEntropy mS μSX.fst).toReal + lam * (relDiffEntropy mX μSX.snd).toReal := (rfl)

@[simp, grind =]
theorem entropyConstant_zero_lam {S X : Type*} [MeasurableSpace S] [MeasurableSpace X]
    (mS : Measure S) (mX : Measure X) (μSX : Measure (S × X)) :
    entropyConstant mS mX μSX 0 = (relDiffEntropy mS μSX.fst).toReal := by simp [entropyConstant]

variable {S X Z ZHat : Type*} [MeasurableSpace S] [StandardBorelSpace S] [Nonempty S]
  [MeasurableSpace X] [StandardBorelSpace X] [Nonempty X]
  [MeasurableSpace Z] [MeasurableSpace ZHat]

/-- Simpler variational lower bound of `miObj` integrating the semantic and source posterior
cross-entropy scores directly over `jcmReceivedLaw μSX κEn κCh`. -/
def vilbSimple (mS : Measure S) (mX : Measure X) (μSX : Measure (S × X)) [IsProbabilityMeasure μSX]
    (κEn : Kernel X Z) [IsMarkovKernel κEn] (κCh : Kernel Z ZHat) [IsMarkovKernel κCh]
    (qDeS : Kernel ZHat S) (qDeO : Kernel ZHat X) (lam : ℝ) : ℝ :=
  (∫ zHat,
    ((∫ s, Real.log (decoderDensity mS qDeS zHat s)
        ∂posteriorKernel (jcmSemanticReceivedLaw μSX κEn κCh) zHat) +
      lam * ∫ x, Real.log (decoderDensity mX qDeO zHat x)
        ∂posteriorKernel (jcmSourceReceivedLaw μSX κEn κCh) zHat)
    ∂jcmReceivedLaw μSX κEn κCh) + entropyConstant mS mX μSX lam

/-- Definitional unfolding of `vilbSimple`. -/
theorem vilbSimple_def (mS : Measure S) (mX : Measure X) (μSX : Measure (S × X))
    [IsProbabilityMeasure μSX] (κEn : Kernel X Z) [IsMarkovKernel κEn]
    (κCh : Kernel Z ZHat) [IsMarkovKernel κCh]
    (qDeS : Kernel ZHat S) (qDeO : Kernel ZHat X) (lam : ℝ) :
    vilbSimple mS mX μSX κEn κCh qDeS qDeO lam =
      (∫ zHat,
        ((∫ s, Real.log (decoderDensity mS qDeS zHat s)
            ∂posteriorKernel (jcmSemanticReceivedLaw μSX κEn κCh) zHat) +
          lam * ∫ x, Real.log (decoderDensity mX qDeO zHat x)
            ∂posteriorKernel (jcmSourceReceivedLaw μSX κEn κCh) zHat)
        ∂jcmReceivedLaw μSX κEn κCh) + entropyConstant mS mX μSX lam := (rfl)

/-- General variational inference lower bound loss $\mathcal{L}_{\mathrm{gen}}(\theta, \phi, \psi)$
expanding the outer expectation along $\mathbf{S}, \mathbf{X} \to \mathbf{Z} \to \hat{\mathbf{Z}}$.
-/
def generalLoss (mS : Measure S) (mX : Measure X) (μSX : Measure (S × X))
    [IsProbabilityMeasure μSX] (κEn : Kernel X Z) [IsMarkovKernel κEn]
    (κCh : Kernel Z ZHat) [IsMarkovKernel κCh]
    (qDeS : Kernel ZHat S) (qDeO : Kernel ZHat X) (lam : ℝ) : ℝ :=
  (∫ sx, ∫ z, ∫ zHat,
    ((∫ s, Real.log (decoderDensity mS qDeS zHat s)
        ∂posteriorKernel (jcmSemanticReceivedLaw μSX κEn κCh) zHat) +
      lam * ∫ x, Real.log (decoderDensity mX qDeO zHat x)
        ∂posteriorKernel (jcmSourceReceivedLaw μSX κEn κCh) zHat)
    ∂(κCh z) ∂(κEn sx.2) ∂μSX) + entropyConstant mS mX μSX lam

/-- Definitional unfolding of `generalLoss`. -/
theorem generalLoss_def (mS : Measure S) (mX : Measure X) (μSX : Measure (S × X))
    [IsProbabilityMeasure μSX] (κEn : Kernel X Z) [IsMarkovKernel κEn]
    (κCh : Kernel Z ZHat) [IsMarkovKernel κCh]
    (qDeS : Kernel ZHat S) (qDeO : Kernel ZHat X) (lam : ℝ) :
    generalLoss mS mX μSX κEn κCh qDeS qDeO lam =
      (∫ sx, ∫ z, ∫ zHat,
        ((∫ s, Real.log (decoderDensity mS qDeS zHat s)
            ∂posteriorKernel (jcmSemanticReceivedLaw μSX κEn κCh) zHat) +
          lam * ∫ x, Real.log (decoderDensity mX qDeO zHat x)
            ∂posteriorKernel (jcmSourceReceivedLaw μSX κEn κCh) zHat)
        ∂(κCh z) ∂(κEn sx.2) ∂μSX) + entropyConstant mS mX μSX lam := (rfl)

section Regularity

variable {mS : Measure S} [SigmaFinite mS] {mX : Measure X} [SigmaFinite mX]
  {μSX : Measure (S × X)} [IsProbabilityMeasure μSX]
  {κEn : Kernel X Z} [IsMarkovKernel κEn] {κCh : Kernel Z ZHat} [IsMarkovKernel κCh]
  {qDeS : Kernel ZHat S} [IsMarkovKernel qDeS] {qDeO : Kernel ZHat X} [IsMarkovKernel qDeO]
  (hAC_S : μSX.fst ≪ mS)
  (hInt_S : Integrable
    (fun s ↦ (μSX.fst.rnDeriv mS s).toReal * Real.log ((μSX.fst.rnDeriv mS s).toReal)) mS)
  (hAC_qS : ∀ᵐ zHat ∂jcmReceivedLaw μSX κEn κCh, qDeS zHat ≪ mS)
  (hKL_S : klDiv ((jcmSemanticReceivedLaw μSX κEn κCh).map Prod.swap)
    (jcmReceivedLaw μSX κEn κCh ⊗ₘ qDeS) ≠ ⊤)
  (hInt_qS : Integrable (fun sz : S × ZHat ↦ Real.log (decoderDensity mS qDeS sz.2 sz.1))
    (jcmSemanticReceivedLaw μSX κEn κCh))
  (hAC_X : μSX.snd ≪ mX)
  (hInt_X : Integrable
    (fun x ↦ (μSX.snd.rnDeriv mX x).toReal * Real.log ((μSX.snd.rnDeriv mX x).toReal)) mX)
  (hAC_qO : ∀ᵐ zHat ∂jcmReceivedLaw μSX κEn κCh, qDeO zHat ≪ mX)
  (hKL_O : klDiv ((jcmSourceReceivedLaw μSX κEn κCh).map Prod.swap)
    (jcmReceivedLaw μSX κEn κCh ⊗ₘ qDeO) ≠ ⊤)
  (hInt_qO : Integrable (fun xz : X × ZHat ↦ Real.log (decoderDensity mX qDeO xz.2 xz.1))
    (jcmSourceReceivedLaw μSX κEn κCh))
include hAC_S hInt_S hAC_qS hKL_S hInt_qS hAC_X hInt_X hAC_qO hKL_O hInt_qO

private lemma jcm_kl_gap_and_eq (lam : ℝ) :
    generalLoss mS mX μSX κEn κCh qDeS qDeO lam = vilbSimple mS mX μSX κEn κCh qDeS qDeO lam ∧
      miObj μSX κEn κCh lam =
        vilbSimple mS mX μSX κEn κCh qDeS qDeO lam +
          (∫⁻ zHat, klDiv (posteriorKernel (jcmSemanticReceivedLaw μSX κEn κCh) zHat)
            (qDeS zHat) ∂jcmReceivedLaw μSX κEn κCh).toReal +
          lam * (∫⁻ zHat, klDiv (posteriorKernel (jcmSourceReceivedLaw μSX κEn κCh) zHat)
            (qDeO zHat) ∂jcmReceivedLaw μSX κEn κCh).toReal := by
  let ρS := jcmSemanticReceivedLaw μSX κEn κCh
  let ρX := jcmSourceReceivedLaw μSX κEn κCh
  have hfstS : ρS.fst = μSX.fst := fst_jcmSemanticReceivedLaw μSX κEn κCh
  have hsndS : ρS.snd = jcmReceivedLaw μSX κEn κCh := snd_jcmSemanticReceivedLaw μSX κEn κCh
  have hfstX : ρX.fst = μSX.snd := fst_jcmSourceReceivedLaw μSX κEn κCh
  have hsndX : ρX.snd = jcmReceivedLaw μSX κEn κCh := snd_jcmSourceReceivedLaw μSX κEn κCh
  have hintS_out : Integrable
      (fun zHat ↦ ∫ s, Real.log (decoderDensity mS qDeS zHat s) ∂posteriorKernel ρS zHat)
      (jcmReceivedLaw μSX κEn κCh) :=
    hsndS ▸ integrable_posteriorKernel_log_decoderDensity hInt_qS
  have hintO_out : Integrable
      (fun zHat ↦ ∫ x, Real.log (decoderDensity mX qDeO zHat x) ∂posteriorKernel ρX zHat)
      (jcmReceivedLaw μSX κEn κCh) :=
    hsndX ▸ integrable_posteriorKernel_log_decoderDensity hInt_qO
  have hmiS := toReal_mutualInfo_eq_klDiv_add_variational (ρ := ρS) (mU := mS) (qDe := qDeS)
    (hfstS ▸ hAC_S) (hfstS ▸ hInt_S) (hsndS ▸ hAC_qS) (hsndS ▸ hKL_S) hInt_qS
  have hmiO := toReal_mutualInfo_eq_klDiv_add_variational (ρ := ρX) (mU := mX) (qDe := qDeO)
    (hfstX ▸ hAC_X) (hfstX ▸ hInt_X) (hsndX ▸ hAC_qO) (hsndX ▸ hKL_O) hInt_qO
  rw [hfstS, hsndS] at hmiS
  rw [hfstX, hsndX] at hmiO
  have hcomb : Integrable
      (fun zHat ↦
        (∫ s, Real.log (decoderDensity mS qDeS zHat s) ∂posteriorKernel ρS zHat) +
          lam * ∫ x, Real.log (decoderDensity mX qDeO zHat x) ∂posteriorKernel ρX zHat)
      (jcmReceivedLaw μSX κEn κCh) := hintS_out.add (hintO_out.const_mul lam)
  refine ⟨by rw [generalLoss_def, vilbSimple_def,
      ← integral_jcmReceivedLaw μSX κEn κCh (g := fun zHat ↦
        (∫ s, Real.log (decoderDensity mS qDeS zHat s) ∂posteriorKernel ρS zHat) +
          lam * ∫ x, Real.log (decoderDensity mX qDeO zHat x) ∂posteriorKernel ρX zHat) hcomb], ?_⟩
  rw [miObj_def, hmiS, hmiO, vilbSimple_def, entropyConstant_def,
    integral_add hintS_out (hintO_out.const_mul lam), integral_const_mul]
  ring

/-- **Exact JCM variational KL gap decomposition** expressing `miObj` as `vilbSimple` plus the
weighted semantic and source conditional KL divergences. -/
theorem miObj_eq_vilbSimple_add_klDiv (lam : ℝ) :
    miObj μSX κEn κCh lam =
      vilbSimple mS mX μSX κEn κCh qDeS qDeO lam +
        (∫⁻ zHat, klDiv (posteriorKernel (jcmSemanticReceivedLaw μSX κEn κCh) zHat)
           (qDeS zHat) ∂jcmReceivedLaw μSX κEn κCh).toReal +
        lam * (∫⁻ zHat, klDiv (posteriorKernel (jcmSourceReceivedLaw μSX κEn κCh) zHat)
          (qDeO zHat) ∂jcmReceivedLaw μSX κEn κCh).toReal :=
  (jcm_kl_gap_and_eq hAC_S hInt_S hAC_qS hKL_S hInt_qS hAC_X hInt_X hAC_qO hKL_O hInt_qO lam).2

/-- **Simpler variational lower bound** (`vilbSimple ≤ miObj`) for $\lambda \ge 0$. -/
theorem vilbSimple_le_miObj {lam : ℝ} (hlam : 0 ≤ lam) :
    vilbSimple mS mX μSX κEn κCh qDeS qDeO lam ≤ miObj μSX κEn κCh lam := by
  rw [miObj_eq_vilbSimple_add_klDiv hAC_S hInt_S hAC_qS hKL_S hInt_qS
    hAC_X hInt_X hAC_qO hKL_O hInt_qO lam]
  linarith [ENNReal.toReal_nonneg
      (a := ∫⁻ zHat, klDiv (posteriorKernel (jcmSemanticReceivedLaw μSX κEn κCh) zHat)
        (qDeS zHat) ∂jcmReceivedLaw μSX κEn κCh),
    mul_nonneg hlam (ENNReal.toReal_nonneg
      (a := ∫⁻ zHat, klDiv (posteriorKernel (jcmSourceReceivedLaw μSX κEn κCh) zHat)
        (qDeO zHat) ∂jcmReceivedLaw μSX κEn κCh))]

/-- **Markov received-law expansion**: `generalLoss` equals `vilbSimple` by unfolding the outer
expectation over `jcmReceivedLaw μSX κEn κCh`. -/
theorem generalLoss_eq_vilbSimple (lam : ℝ) :
    generalLoss mS mX μSX κEn κCh qDeS qDeO lam = vilbSimple mS mX μSX κEn κCh qDeS qDeO lam :=
  (jcm_kl_gap_and_eq hAC_S hInt_S hAC_qS hKL_S hInt_qS hAC_X hInt_X hAC_qO hKL_O hInt_qO lam).1

/-- **Variational Inference Lower Bound (VILB)**: for $\lambda \ge 0$, the operational loss
$\mathcal{L}_{\mathrm{gen}}(\theta, \phi, \psi)$ lower-bounds `miObj`. -/
theorem generalLoss_le_miObj {lam : ℝ} (hlam : 0 ≤ lam) :
    generalLoss mS mX μSX κEn κCh qDeS qDeO lam ≤ miObj μSX κEn κCh lam := by
  rw [generalLoss_eq_vilbSimple hAC_S hInt_S hAC_qS hKL_S hInt_qS hAC_X hInt_X hAC_qO hKL_O
    hInt_qO lam]
  exact vilbSimple_le_miObj hAC_S hInt_S hAC_qS hKL_S hInt_qS hAC_X hInt_X hAC_qO hKL_O hInt_qO hlam

/-- **Sharp VILB equality attainment**: for $\lambda > 0$, `generalLoss` attains `miObj` iff both
variational decoders agree with their true Bayesian posteriors a.e. under `jcmReceivedLaw`. -/
theorem generalLoss_eq_miObj_iff {lam : ℝ} (hlam : 0 < lam) :
    generalLoss mS mX μSX κEn κCh qDeS qDeO lam = miObj μSX κEn κCh lam ↔
      (∀ᵐ zHat ∂jcmReceivedLaw μSX κEn κCh,
          posteriorKernel (jcmSemanticReceivedLaw μSX κEn κCh) zHat = qDeS zHat) ∧
        (∀ᵐ zHat ∂jcmReceivedLaw μSX κEn κCh,
          posteriorKernel (jcmSourceReceivedLaw μSX κEn κCh) zHat = qDeO zHat) := by
  obtain ⟨hgen, hgap⟩ := jcm_kl_gap_and_eq hAC_S hInt_S hAC_qS hKL_S hInt_qS
    hAC_X hInt_X hAC_qO hKL_O hInt_qO lam
  rw [hgen, hgap]
  set DS : ℝ≥0∞ := ∫⁻ zHat, klDiv (posteriorKernel (jcmSemanticReceivedLaw μSX κEn κCh) zHat)
    (qDeS zHat) ∂jcmReceivedLaw μSX κEn κCh
  set DO : ℝ≥0∞ := ∫⁻ zHat, klDiv (posteriorKernel (jcmSourceReceivedLaw μSX κEn κCh) zHat)
    (qDeO zHat) ∂jcmReceivedLaw μSX κEn κCh
  have hDS_fin : DS ≠ ⊤ := by
    have h := klDiv_map_swap_compProd_eq_lintegral (jcmSemanticReceivedLaw μSX κEn κCh) qDeS
    rw [snd_jcmSemanticReceivedLaw] at h
    dsimp only [DS]; rw [← h]; exact hKL_S
  have hDO_fin : DO ≠ ⊤ := by
    have h := klDiv_map_swap_compProd_eq_lintegral (jcmSourceReceivedLaw μSX κEn κCh) qDeO
    rw [snd_jcmSourceReceivedLaw] at h
    dsimp only [DO]; rw [← h]; exact hKL_O
  have hzero : ∀ {v : ℝ}, v = v + DS.toReal + lam * DO.toReal ↔
      DS.toReal = 0 ∧ DO.toReal = 0 := fun {_} ↦
    ⟨fun h ↦ ⟨by nlinarith [ENNReal.toReal_nonneg (a := DS), ENNReal.toReal_nonneg (a := DO)],
      by nlinarith [ENNReal.toReal_nonneg (a := DS), ENNReal.toReal_nonneg (a := DO)]⟩,
     fun ⟨h1, h2⟩ ↦ by simp [h1, h2]⟩
  rw [hzero, ENNReal.toReal_eq_zero_iff, ENNReal.toReal_eq_zero_iff,
    or_iff_left hDS_fin, or_iff_left hDO_fin,
    lintegral_eq_zero_iff
      (Kernel.measurable_klDiv (posteriorKernel (jcmSemanticReceivedLaw μSX κEn κCh)) qDeS),
    lintegral_eq_zero_iff
      (Kernel.measurable_klDiv (posteriorKernel (jcmSourceReceivedLaw μSX κEn κCh)) qDeO)]
  simp only [Filter.EventuallyEq, Pi.zero_apply, klDiv_eq_zero_iff]

/-- **Sample-level tower representation of `generalLoss`**: posterior expectations inside
`generalLoss` collapse to direct sample log-likelihood evaluations along $\mathbf{S}, \mathbf{X}
\to \mathbf{Z} \to \hat{\mathbf{Z}}$. -/
theorem generalLoss_eq_sample_expectation (lam : ℝ) :
    generalLoss mS mX μSX κEn κCh qDeS qDeO lam =
      (∫ sx, ∫ z, ∫ zHat,
        (Real.log (decoderDensity mS qDeS zHat sx.1) +
          lam * Real.log (decoderDensity mX qDeO zHat sx.2))
        ∂(κCh z) ∂(κEn sx.2) ∂μSX) + entropyConstant mS mX μSX lam := by
  let ρS := jcmSemanticReceivedLaw μSX κEn κCh
  let ρX := jcmSourceReceivedLaw μSX κEn κCh
  have hintS_out : Integrable
      (fun zHat ↦ ∫ s, Real.log (decoderDensity mS qDeS zHat s) ∂posteriorKernel ρS zHat)
      (jcmReceivedLaw μSX κEn κCh) :=
    snd_jcmSemanticReceivedLaw μSX κEn κCh ▸ integrable_posteriorKernel_log_decoderDensity hInt_qS
  have hintO_out : Integrable
      (fun zHat ↦ ∫ x, Real.log (decoderDensity mX qDeO zHat x) ∂posteriorKernel ρX zHat)
      (jcmReceivedLaw μSX κEn κCh) :=
    snd_jcmSourceReceivedLaw μSX κEn κCh ▸ integrable_posteriorKernel_log_decoderDensity hInt_qO
  rw [generalLoss_eq_vilbSimple hAC_S hInt_S hAC_qS hKL_S hInt_qS hAC_X hInt_X hAC_qO hKL_O
    hInt_qO lam, vilbSimple_def, integral_add hintS_out (hintO_out.const_mul lam),
    integral_const_mul]
  have hS_t := integral_posteriorKernel_log_decoderDensity hInt_qS
  have hX_t := integral_posteriorKernel_log_decoderDensity hInt_qO
  rw [snd_jcmSemanticReceivedLaw] at hS_t; rw [snd_jcmSourceReceivedLaw] at hX_t
  have hpS : Measurable (fun p : ((S × X) × Z) × ZHat ↦ (p.1.1.1, p.2)) := by fun_prop
  have hpX : Measurable (fun p : ((S × X) × Z) × ZHat ↦ (p.1.1.2, p.2)) := by fun_prop
  have hJ_S : Integrable (fun p : ((S × X) × Z) × ZHat ↦
      Real.log (decoderDensity mS qDeS p.2 p.1.1.1)) (jcmJointLaw μSX κEn κCh) :=
    (integrable_map_measure hInt_qS.aestronglyMeasurable hpS.aemeasurable).mp hInt_qS
  have hJ_X : Integrable (fun p : ((S × X) × Z) × ZHat ↦
      Real.log (decoderDensity mX qDeO p.2 p.1.1.2)) (jcmJointLaw μSX κEn κCh) :=
    (integrable_map_measure hInt_qO.aestronglyMeasurable hpX.aemeasurable).mp hInt_qO
  rw [hS_t, hX_t, jcmSemanticReceivedLaw_def, jcmSourceReceivedLaw_def,
    integral_map hpS.aemeasurable hInt_qS.aestronglyMeasurable,
    integral_map hpX.aemeasurable hInt_qO.aestronglyMeasurable,
    ← integral_const_mul, ← integral_add hJ_S (hJ_X.const_mul lam)]
  exact congrArg (· + _) (integral_jcmJointLaw μSX κEn κCh
    (g := fun p ↦ Real.log (decoderDensity mS qDeS p.2 p.1.1.1) +
      lam * Real.log (decoderDensity mX qDeO p.2 p.1.1.2))
    (hJ_S.add (hJ_X.const_mul lam)))

end Regularity

end JCMVariationalBound

/-! ### Discrete `Measure.count` & Continuous `volume` Bridges and Non-Vacuity Witness -/

section BridgesAndWitness

/-- Relative to `Measure.count` on a countable measurable singleton space, `decoderDensity` equals
the probability mass `(qDeS zHat).real {s}`. -/
@[simp]
theorem decoderDensity_count_eq_real_singleton {S ZHat : Type*} [Countable S] [MeasurableSpace S]
    [MeasurableSingletonClass S] [MeasurableSpace ZHat]
    (qDeS : Kernel ZHat S) [IsFiniteKernel qDeS] (zHat : ZHat) (s : S) :
    decoderDensity Measure.count qDeS zHat s = (qDeS zHat).real {s} := by
  have h1 : (Measure.count : Measure S) {s} = 1 := Measure.count_singleton s
  rw [decoderDensity_def, Measure.rnDeriv_eq_measure_singleton_div (by simp [h1]) (by simp [h1]),
    h1, div_one, measureReal_def]

/-- Relative differential entropy on a finite measurable singleton space against `Measure.count`
equals `shannonEntropyReal` in `EReal`. -/
theorem relDiffEntropy_count_eq_shannonEntropyReal {S : Type*} [Fintype S] [MeasurableSpace S]
    [MeasurableSingletonClass S] (μS : Measure S) :
    relDiffEntropy Measure.count μS = (shannonEntropyReal μS : EReal) := by
  have hac : μS ≪ Measure.count := fun A hA ↦ by rw [Measure.count_eq_zero_iff.mp hA, measure_empty]
  rw [relDiffEntropy_of_integrable hac Integrable.of_finite, shannonEntropyReal_def]
  congr 1
  rw [integral_fintype]
  · simp only [measureReal_def, Measure.count_singleton, ENNReal.toReal_one, one_smul,
      ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    have h1 : (Measure.count : Measure S) {s} = 1 := Measure.count_singleton s
    rw [Measure.rnDeriv_eq_measure_singleton_div (by simp [h1]) (by simp [h1]),
      h1, div_one, ← measureReal_def, Real.negMulLog]
    ring
  · exact Integrable.of_finite

/-- Real-valued specialization of `relDiffEntropy_count_eq_shannonEntropyReal`. -/
theorem toReal_relDiffEntropy_count {S : Type*} [Fintype S] [MeasurableSpace S]
    [MeasurableSingletonClass S] (μS : Measure S) :
    (relDiffEntropy Measure.count μS).toReal = shannonEntropyReal μS := by
  rw [relDiffEntropy_count_eq_shannonEntropyReal, EReal.toReal_coe]

/-- Relative differential entropy on `EuclideanSpace ℝ (Fin k)` against Lebesgue `volume` is
definitionally `multivariateDiffEntropy`. -/
theorem relDiffEntropy_volume_eq_multivariateDiffEntropy {k : ℕ}
    (μX : Measure (EuclideanSpace ℝ (Fin k))) :
    relDiffEntropy volume μX = multivariateDiffEntropy μX := (rfl)

/-- Real-valued specialization of `relDiffEntropy_volume_eq_multivariateDiffEntropy`. -/
theorem toReal_relDiffEntropy_volume {k : ℕ} (μX : Measure (EuclideanSpace ℝ (Fin k))) :
    (relDiffEntropy volume μX).toReal = (multivariateDiffEntropy μX).toReal := (rfl)

/-- Joint semantic-source law on `Bool × EuclideanSpace ℝ (Fin 1)` pairing $X \sim \mathcal{N}(0,1)$
with its binary sign label $\mathbf{1}_{X_0 \ge 0}$. -/
def jcmGaussianBpskSourceLaw : Measure (Bool × EuclideanSpace ℝ (Fin 1)) :=
  (multivariateGaussian (0 : EuclideanSpace ℝ (Fin 1)) 1).map fun x ↦ (decide (0 ≤ x 0), x)

instance isProbabilityMeasure_jcmGaussianBpskSourceLaw :
    IsProbabilityMeasure jcmGaussianBpskSourceLaw := by
  have hc : Continuous fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0 :=
    ContinuousLinearMap.continuous (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1))
  have hd : Measurable fun x : EuclideanSpace ℝ (Fin 1) ↦ decide (0 ≤ x 0) := by
    have heq : (fun x : EuclideanSpace ℝ (Fin 1) ↦ decide (0 ≤ x 0)) =
        fun x ↦ if 0 ≤ x 0 then true else false := by ext x; by_cases h : 0 ≤ x 0 <;> simp [h]
    rw [heq]
    exact Measurable.ite (measurableSet_Ici.preimage hc.measurable)
      measurable_const measurable_const
  exact ⟨by rw [jcmGaussianBpskSourceLaw, Measure.map_apply (hd.prodMk measurable_id') .univ,
    Set.preimage_univ, measure_univ]⟩

/-- Deterministic 1-symbol BPSK modulator kernel mapping $X \in \mathbb{R}^1$ to $\pm 1 \in
\mathbb{C}^1$ according to the sign of $X_0$. -/
def jcmGaussianBpskEncoder : Kernel (EuclideanSpace ℝ (Fin 1)) (Fin 1 → ℂ) :=
  Kernel.deterministic
    (fun x : EuclideanSpace ℝ (Fin 1) ↦
      if 0 ≤ x 0 then (fun _ ↦ (1 : ℂ)) else (fun _ ↦ (-1 : ℂ)))
    (Measurable.ite
      (measurableSet_Ici.preimage
        (ContinuousLinearMap.continuous (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1))).measurable)
      measurable_const measurable_const)

instance isMarkovKernel_jcmGaussianBpskEncoder : IsMarkovKernel jcmGaussianBpskEncoder := by
  rw [jcmGaussianBpskEncoder]; infer_instance

private lemma map_restrict_split {α : Type*} [MeasurableSpace α]
    {G : Measure (EuclideanSpace ℝ (Fin 1))} {A : Set (EuclideanSpace ℝ (Fin 1))}
    (hA : MeasurableSet A) {f f₁ f₂ : EuclideanSpace ℝ (Fin 1) → α}
    (hf : Measurable f) (hf₁ : Measurable f₁) (hf₂ : Measurable f₂)
    (h1 : ∀ x ∈ A, f x = f₁ x) (h2 : ∀ x ∈ Aᶜ, f x = f₂ x) :
    G.map f = (G.restrict A).map f₁ + (G.restrict Aᶜ).map f₂ := by
  refine Measure.ext_of_lintegral _ fun g hg ↦ ?_
  rw [lintegral_map hg hf, ← lintegral_add_compl _ hA, lintegral_add_measure,
    lintegral_map hg hf₁, lintegral_map hg hf₂]
  exact congrArg₂ (· + ·)
    (setLIntegral_congr_fun hA fun x hx ↦ congrArg g (h1 x hx))
    (setLIntegral_congr_fun hA.compl fun x hx ↦ congrArg g (h2 x hx))

private lemma jcmWitGaussian_halfspace_pos :
    let G₀ : Measure (EuclideanSpace ℝ (Fin 1)) := multivariateGaussian 0 1
    G₀ {x | 0 ≤ x 0} ≠ 0 ∧ G₀ {x | 0 ≤ x 0}ᶜ ≠ 0 := by
  intro G₀
  have hc : Continuous fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0 :=
    ContinuousLinearMap.continuous (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1))
  have hopen : ∀ {U : Set (EuclideanSpace ℝ (Fin 1))}, IsOpen U → U.Nonempty → G₀ U ≠ 0 := by
    intro U hU hne h0
    rw [show G₀ = volume.withDensity (multivariateGaussianPDF 0 1) from
      multivariateGaussian_eq_withDensity Matrix.PosDef.one 0,
      withDensity_apply _ hU.measurableSet,
      lintegral_eq_zero_iff (measurable_multivariateGaussianPDF 0 1)] at h0
    exact IsOpen.measure_ne_zero volume hU hne
      (compl_mem_ae_iff.mp (((ae_restrict_iff' hU.measurableSet).mp h0).mono fun y hy hyU ↦ by
        have hy0 : ENNReal.ofReal (multivariateGaussianPDFReal 0 1 y) = 0 := by
          simpa [multivariateGaussianPDF_def] using hy hyU
        exact (ENNReal.ofReal_pos.mpr
          (multivariateGaussianPDFReal_pos Matrix.PosDef.one.det_pos 0 y)).ne' hy0))
  have hcompl : ({x : EuclideanSpace ℝ (Fin 1) | 0 ≤ x 0})ᶜ = {x | x 0 < 0} := by
    ext x; simp [not_le]
  refine ⟨fun h0 ↦ hopen (isOpen_Ioi.preimage hc) ⟨EuclideanSpace.single 0 1, by simp⟩
    (measure_mono_null (fun x (hx : 0 < x 0) ↦ hx.le) h0), ?_⟩
  rw [hcompl]; exact hopen (isOpen_Iio.preimage hc) ⟨EuclideanSpace.single 0 (-1), by simp⟩

private lemma smul_restrict_eq_withDensity {X : Type*} [MeasurableSpace X] (μ : Measure X)
    {A : Set X} (hA : MeasurableSet A) (hA_ne : μ A ≠ 0) :
    (μ A)⁻¹ • μ.restrict A =
      μ.withDensity (A.indicator fun _ ↦ ((((μ A)⁻¹).toNNReal : ℝ≥0) : ℝ≥0∞)) := by
  have hc : ((((μ A)⁻¹).toNNReal : ℝ≥0) : ℝ≥0∞) = (μ A)⁻¹ :=
    ENNReal.coe_toNNReal (ENNReal.inv_ne_top.mpr hA_ne)
  ext E hE
  rw [smul_apply, smul_eq_mul, Measure.restrict_apply hE, withDensity_apply _ hE,
    lintegral_indicator hA, Measure.restrict_restrict hA, lintegral_const,
    Measure.restrict_apply_univ, Set.inter_comm A E, hc, mul_comm]

private lemma klDiv_and_llr_smul_restrict
    {A : Set (EuclideanSpace ℝ (Fin 1))} (hA : MeasurableSet A)
    (hA_ne : (multivariateGaussian (0 : EuclideanSpace ℝ (Fin 1)) 1) A ≠ 0)
    (hac_G : multivariateGaussian (0 : EuclideanSpace ℝ (Fin 1)) 1 ≪ volume)
    (hint_llr : Integrable (llr (multivariateGaussian (0 : EuclideanSpace ℝ (Fin 1)) 1) volume)
      (multivariateGaussian (0 : EuclideanSpace ℝ (Fin 1)) 1)) :
    let G₀ : Measure (EuclideanSpace ℝ (Fin 1)) := multivariateGaussian 0 1
    klDiv ((G₀ A)⁻¹ • G₀.restrict A) G₀ ≠ ⊤ ∧
      Integrable (fun x ↦ Real.log ((((G₀ A)⁻¹ • G₀.restrict A).rnDeriv volume x).toReal))
        (G₀.restrict A) := by
  intro G₀
  let c : ℝ≥0 := ((G₀ A)⁻¹).toNNReal
  have hc_coe : (c : ℝ≥0∞) = (G₀ A)⁻¹ := ENNReal.coe_toNNReal (ENNReal.inv_ne_top.mpr hA_ne)
  have hc_ne : c ≠ 0 := fun h0 ↦ measure_ne_top G₀ A <| ENNReal.inv_eq_zero.mp <| by
    rw [← hc_coe, h0, ENNReal.coe_zero]
  let ν : Measure (EuclideanSpace ℝ (Fin 1)) := (G₀ A)⁻¹ • G₀.restrict A
  have hν_prob : IsProbabilityMeasure ν := ⟨by
    rw [smul_apply, smul_eq_mul, Measure.restrict_apply_univ,
      ENNReal.inv_mul_cancel hA_ne (measure_ne_top G₀ A)]⟩
  have hwd := smul_restrict_eq_withDensity G₀ hA hA_ne
  have hν_ac : ν ≪ G₀ := by
    rw [show ν = _ from hwd]; exact withDensity_absolutelyContinuous _ _
  have hrn : ν.rnDeriv G₀ =ᵐ[G₀] A.indicator fun _ ↦ (c : ℝ≥0∞) := by
    rw [show ν = _ from hwd]
    exact Measure.rnDeriv_withDensity G₀ (measurable_const.indicator hA)
  refine ⟨klDiv_ne_top hν_ac ?_, ?_⟩
  · refine Integrable.of_bound (measurable_llr _ _).aestronglyMeasurable |Real.log c| ?_
    have hae_A : ∀ᵐ x ∂ν, x ∈ A := by
      rw [ae_iff, show {a | a ∉ A} = Aᶜ from rfl, smul_apply, smul_eq_mul,
        Measure.restrict_apply hA.compl, Set.compl_inter_self, measure_empty, mul_zero]
    filter_upwards [hν_ac.ae_le hrn, hae_A] with x hx hxA
    change |Real.log ((ν.rnDeriv G₀ x).toReal)| ≤ |Real.log c|
    rw [hx, Set.indicator_of_mem hxA, ENNReal.coe_toReal]
  · have h_ac_res : G₀.restrict A ≪ volume :=
      Measure.restrict_le_self.absolutelyContinuous.trans hac_G
    have hae_res : ∀ᵐ x ∂G₀.restrict A,
        Real.log ((ν.rnDeriv volume x).toReal) = Real.log c + llr G₀ volume x := by
      filter_upwards [ae_restrict_mem hA, Measure.restrict_le_self.absolutelyContinuous.ae_le hrn,
        h_ac_res.ae_le (Measure.rnDeriv_mul_rnDeriv hν_ac),
        Measure.restrict_le_self.absolutelyContinuous.ae_le (Measure.rnDeriv_pos hac_G),
        h_ac_res.ae_le (Measure.rnDeriv_lt_top G₀ volume)] with x hxA h1 h2 hpos hlt
      rw [← h2, Pi.mul_apply, h1, Set.indicator_of_mem hxA, ENNReal.toReal_mul, ENNReal.coe_toReal,
        Real.log_mul (NNReal.coe_ne_zero.mpr hc_ne) (ENNReal.toReal_pos hpos.ne' hlt.ne).ne',
        llr_def]
    exact (integrable_congr hae_res).mpr ((integrable_const (Real.log c)).add hint_llr.restrict)

/-- **Intended-domain non-vacuity witness** on $(S = \mathrm{Bool}, X = \mathbb{R}^1, Z =
\mathbb{C}^1, \hat{Z} = \mathbb{C}^1)$ with counting reference measure on $S$, Lebesgue `volume` on
$X$, BPSK modulation, and complex AWGN channel at $\sigma^2 = 0$: for every $\lambda > 0$,
`generalLoss` is **strictly less** than `miObj` under mismatched uniform/prior decoders and
**attains equality** `generalLoss = miObj` at the true Bayesian posterior kernels. -/
theorem jcmGaussianBpsk_generalLoss_lt_and_eq_miObj {lam : ℝ} (hlam : 0 < lam) :
    let μSX := jcmGaussianBpskSourceLaw
    let κEn := jcmGaussianBpskEncoder
    let κCh := awgnChannelKernel 1 0
    let ρS := jcmSemanticReceivedLaw μSX κEn κCh
    let ρX := jcmSourceReceivedLaw μSX κEn κCh
    generalLoss Measure.count volume μSX κEn κCh
        (Kernel.const (Fin 1 → ℂ) uniformBoolMeasure)
        (Kernel.const (Fin 1 → ℂ) (multivariateGaussian 0 1)) lam <
      miObj μSX κEn κCh lam ∧
    generalLoss Measure.count volume μSX κEn κCh
        (posteriorKernel ρS) (posteriorKernel ρX) lam =
      miObj μSX κEn κCh lam := by
  intro μSX κEn κCh ρS ρX
  let G₀ : Measure (EuclideanSpace ℝ (Fin 1)) := multivariateGaussian 0 1
  let cPlus : Fin 1 → ℂ := fun _ ↦ 1
  let cMinus : Fin 1 → ℂ := fun _ ↦ -1
  have hc_ne : cPlus ≠ cMinus := fun h ↦ by have := congrFun h 0; norm_num [cPlus, cMinus] at this
  let A : Set (EuclideanSpace ℝ (Fin 1)) := {x | 0 ≤ x 0}
  have hc0 : Continuous fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0 :=
    ContinuousLinearMap.continuous (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1))
  have hA : MeasurableSet A := measurableSet_Ici.preimage hc0.measurable
  let enc : EuclideanSpace ℝ (Fin 1) → (Fin 1 → ℂ) := fun x ↦ if 0 ≤ x 0 then cPlus else cMinus
  have henc : Measurable enc := Measurable.ite hA measurable_const measurable_const
  have hdec_meas : Measurable fun x : EuclideanSpace ℝ (Fin 1) ↦ decide (0 ≤ x 0) := by
    have heq : (fun x : EuclideanSpace ℝ (Fin 1) ↦ decide (0 ≤ x 0)) =
        fun x ↦ if 0 ≤ x 0 then true else false := by ext x; by_cases h : 0 ≤ x 0 <;> simp [h]
    rw [heq]; exact Measurable.ite hA measurable_const measurable_const
  have hm_sx : Measurable fun x : EuclideanSpace ℝ (Fin 1) ↦ (decide (0 ≤ x 0), x) :=
    hdec_meas.prodMk measurable_id
  have hF_meas : Measurable fun x : EuclideanSpace ℝ (Fin 1) ↦
      (((decide (0 ≤ x 0), x), enc x), enc x) := (hm_sx.prodMk henc).prodMk henc
  obtain ⟨hA_ne, hAc_ne⟩ := jcmWitGaussian_halfspace_pos
  have hJoint : jcmJointLaw μSX κEn κCh =
      G₀.map fun x ↦ (((decide (0 ≤ x 0), x), enc x), enc x) := by
    refine Measure.ext_of_lintegral _ fun f hf ↦ ?_
    rw [lintegral_jcmJointLaw μSX κEn κCh hf, lintegral_map hf hF_meas]
    have hinner : ∀ sx : Bool × EuclideanSpace ℝ (Fin 1),
        (∫⁻ z, ∫⁻ zHat, f ((sx, z), zHat) ∂κCh z ∂κEn sx.2) = f ((sx, enc sx.2), enc sx.2) :=
      fun sx ↦ by
        have hz : ∀ z : Fin 1 → ℂ, (∫⁻ zHat, f ((sx, z), zHat) ∂κCh z) = f ((sx, z), z) :=
          fun z ↦ by
            change ∫⁻ zHat, f ((sx, z), zHat) ∂awgnChannelKernel 1 0 z = _
            rw [awgnChannelKernel_zero]
            exact lintegral_dirac' _ (hf.comp (measurable_const.prodMk measurable_id))
        simp_rw [hz]
        change ∫⁻ z, f ((sx, z), z) ∂jcmGaussianBpskEncoder sx.2 = _
        rw [jcmGaussianBpskEncoder, Kernel.deterministic_apply]
        exact lintegral_dirac' _
          (hf.comp ((measurable_const.prodMk measurable_id).prodMk measurable_id))
    simp_rw [hinner]
    let gSX : Bool × EuclideanSpace ℝ (Fin 1) → ℝ≥0∞ := fun sx ↦ f ((sx, enc sx.2), enc sx.2)
    have hgSX : Measurable gSX :=
      hf.comp ((measurable_id.prodMk (henc.comp measurable_snd)).prodMk
        (henc.comp measurable_snd))
    change ∫⁻ sx, gSX sx ∂jcmGaussianBpskSourceLaw = _
    rw [jcmGaussianBpskSourceLaw, lintegral_map hgSX hm_sx]
  have hrec : jcmReceivedLaw μSX κEn κCh = G₀ A • Measure.dirac cPlus +
      G₀ Aᶜ • Measure.dirac cMinus := by
    rw [jcmReceivedLaw_def, Measure.snd, hJoint, Measure.map_map measurable_snd hF_meas]
    change G₀.map enc = _
    rw [map_restrict_split (G := G₀) hA (f := enc) (f₁ := fun _ ↦ cPlus) (f₂ := fun _ ↦ cMinus)
        henc measurable_const measurable_const
        (fun x (hx : 0 ≤ x 0) ↦ by simp only [enc, hx, ↓reduceIte])
        (fun x (hx : ¬ 0 ≤ x 0) ↦ by simp only [enc, hx, ↓reduceIte])]
    simp [Measure.map_const]
  have hsem : ρS = G₀ A • Measure.dirac (true, cPlus) + G₀ Aᶜ • Measure.dirac (false, cMinus) := by
    change jcmSemanticReceivedLaw μSX κEn κCh = _
    rw [jcmSemanticReceivedLaw_def, hJoint, Measure.map_map (by fun_prop) hF_meas]
    change G₀.map (fun x ↦ (decide (0 ≤ x 0), enc x)) = _
    rw [map_restrict_split (G := G₀) hA
        (f := fun x ↦ (decide (0 ≤ x 0), enc x))
        (f₁ := fun _ ↦ (true, cPlus)) (f₂ := fun _ ↦ (false, cMinus))
        (hdec_meas.prodMk henc) measurable_const measurable_const
        (fun x (hx : 0 ≤ x 0) ↦ Prod.ext (decide_eq_true hx) (by simp only [enc, hx, ↓reduceIte]))
        (fun x (hx : ¬ 0 ≤ x 0) ↦
          Prod.ext (decide_eq_false hx) (by simp only [enc, hx, ↓reduceIte]))]
    simp [Measure.map_const]
  have hmP : Measurable fun x : EuclideanSpace ℝ (Fin 1) ↦ (x, cPlus) := by fun_prop
  have hmM : Measurable fun x : EuclideanSpace ℝ (Fin 1) ↦ (x, cMinus) := by fun_prop
  have hsrc : ρX = (G₀.restrict A).map (fun x ↦ (x, cPlus)) +
      (G₀.restrict Aᶜ).map (fun x ↦ (x, cMinus)) := by
    change jcmSourceReceivedLaw μSX κEn κCh = _
    rw [jcmSourceReceivedLaw_def, hJoint, Measure.map_map (by fun_prop) hF_meas]
    change G₀.map (fun x ↦ (x, enc x)) = _
    exact map_restrict_split (G := G₀) hA
      (f := fun x ↦ (x, enc x)) (f₁ := fun x ↦ (x, cPlus)) (f₂ := fun x ↦ (x, cMinus))
      (measurable_id.prodMk henc) hmP hmM
      (fun x (hx : 0 ≤ x 0) ↦ Prod.ext rfl (by simp only [enc, hx, ↓reduceIte]))
      (fun x (hx : ¬ 0 ≤ x 0) ↦ Prod.ext rfl (by simp only [enc, hx, ↓reduceIte]))
  have hpostX : posteriorKernel ρX cPlus = (G₀ A)⁻¹ • G₀.restrict A ∧
      posteriorKernel ρX cMinus = (G₀ Aᶜ)⁻¹ • G₀.restrict Aᶜ := by
    have hfst_sw : (ρX.map Prod.swap).fst = jcmReceivedLaw μSX κEn κCh :=
      Measure.fst_map_swap.trans (snd_jcmSourceReceivedLaw μSX κEn κCh)
    have hcP : (ρX.map Prod.swap).fst {cPlus} = G₀ A := by simp [hfst_sw, hrec, hc_ne.symm]
    have hcM : (ρX.map Prod.swap).fst {cMinus} = G₀ Aᶜ := by simp [hfst_sw, hrec, hc_ne]
    refine ⟨Measure.ext fun E hE ↦ ?_, Measure.ext fun E hE ↦ ?_⟩
    · have hp : Prod.swap ⁻¹' ({cPlus} ×ˢ E) = E ×ˢ {cPlus} := by ext ⟨x, z⟩; simp [and_comm]
      rw [posteriorKernel_def, Measure.condKernel_apply_of_ne_zero (hcP ▸ hA_ne), hcP,
        Measure.map_apply measurable_swap ((measurableSet_singleton _).prod hE), hp, hsrc,
        add_apply, Measure.map_apply hmP (hE.prod (measurableSet_singleton _)),
        Measure.map_apply hmM (hE.prod (measurableSet_singleton _))]
      simp [Set.preimage, hc_ne.symm]
    · have hp : Prod.swap ⁻¹' ({cMinus} ×ˢ E) = E ×ˢ {cMinus} := by ext ⟨x, z⟩; simp [and_comm]
      rw [posteriorKernel_def, Measure.condKernel_apply_of_ne_zero (hcM ▸ hAc_ne), hcM,
        Measure.map_apply measurable_swap ((measurableSet_singleton _).prod hE), hp, hsrc,
        add_apply, Measure.map_apply hmP (hE.prod (measurableSet_singleton _)),
        Measure.map_apply hmM (hE.prod (measurableSet_singleton _))]
      simp [Set.preimage, hc_ne]
  have hAC_S : μSX.fst ≪ Measure.count := fun E hE ↦ by
    rw [Measure.count_eq_zero_iff.mp hE, measure_empty]
  have hInt_S : Integrable (fun s ↦ (μSX.fst.rnDeriv Measure.count s).toReal *
      Real.log ((μSX.fst.rnDeriv Measure.count s).toReal)) Measure.count := Integrable.of_finite
  have hsnd_μ : μSX.snd = G₀ := by
    rw [show μSX = jcmGaussianBpskSourceLaw from rfl, jcmGaussianBpskSourceLaw, Measure.snd,
      Measure.map_map measurable_snd hm_sx]; exact Measure.map_id
  have hAC_G : G₀ ≪ volume := multivariateGaussian_absolutelyContinuous_volume 0 Matrix.PosDef.one
  have hAC_X : μSX.snd ≪ volume := hsnd_μ ▸ hAC_G
  have hInt_G : Integrable (fun x ↦ (G₀.rnDeriv volume x).toReal *
      Real.log ((G₀.rnDeriv volume x).toReal)) volume := by
    have hent := multivariateDiffEntropy_multivariateGaussian
      (m := (0 : EuclideanSpace ℝ (Fin 1))) (S := (1 : Matrix (Fin 1) (Fin 1) ℝ)) Matrix.PosDef.one
    rw [multivariateDiffEntropy_def, relDiffEntropy_def] at hent
    have hb := congrArg Neg.neg hent
    simp only [neg_neg, ← EReal.coe_neg] at hb
    exact (TauCeti.integrable_mul_log_iff_boltzmannEntropy_ne_top_and_ne_bot hAC_G).mpr
      (hb ▸ ⟨EReal.coe_ne_top _, EReal.coe_ne_bot _⟩)
  have hInt_X : Integrable (fun x ↦ (μSX.snd.rnDeriv volume x).toReal *
      Real.log ((μSX.snd.rnDeriv volume x).toReal)) volume := hsnd_μ ▸ hInt_G
  have hint_llr_G : Integrable (llr G₀ volume) G₀ :=
    (integrable_rnDeriv_mul_log_iff hAC_G).mp hInt_G
  obtain ⟨hkl_A, hint_A⟩ := klDiv_and_llr_smul_restrict hA hA_ne hAC_G hint_llr_G
  obtain ⟨hkl_Ac, hint_Ac⟩ := klDiv_and_llr_smul_restrict hA.compl hAc_ne hAC_G hint_llr_G
  let qDeS_u := Kernel.const (Fin 1 → ℂ) uniformBoolMeasure
  let qDeO_p := Kernel.const (Fin 1 → ℂ) G₀
  have hAC_count : ∀ q : Kernel (Fin 1 → ℂ) Bool,
      ∀ᵐ zHat ∂jcmReceivedLaw μSX κEn κCh, q zHat ≪ Measure.count := fun q ↦
    ae_of_all _ fun _ E hE ↦ by rw [Measure.count_eq_zero_iff.mp hE, measure_empty]
  have hkl_bool : ∀ μ : Measure Bool, [IsFiniteMeasure μ] → klDiv μ uniformBoolMeasure ≠ ⊤ :=
    fun μ _ ↦ klDiv_ne_top (fun E hE ↦ by
      have he : E = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun b hb ↦ by
        have hle := measure_mono (μ := uniformBoolMeasure) (Set.singleton_subset_iff.mpr hb)
        rw [hE, uniformBoolMeasure_singleton] at hle; norm_num at hle
      rw [he, measure_empty]) Integrable.of_finite
  have hKL_Su : klDiv (ρS.map Prod.swap) (jcmReceivedLaw μSX κEn κCh ⊗ₘ qDeS_u) ≠ ⊤ := by
    have h1 := klDiv_map_swap_compProd_eq_lintegral ρS qDeS_u
    rw [snd_jcmSemanticReceivedLaw] at h1
    rw [h1, hrec, lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure,
      lintegral_dirac' _ (Kernel.measurable_klDiv (posteriorKernel ρS) qDeS_u),
      lintegral_dirac' _ (Kernel.measurable_klDiv (posteriorKernel ρS) qDeS_u)]
    exact ENNReal.add_ne_top.mpr
      ⟨ENNReal.mul_ne_top (measure_ne_top _ _) (hkl_bool (posteriorKernel ρS cPlus)),
       ENNReal.mul_ne_top (measure_ne_top _ _) (hkl_bool (posteriorKernel ρS cMinus))⟩
  have hInt_qSu : Integrable
      (fun sz : Bool × (Fin 1 → ℂ) ↦ Real.log (decoderDensity Measure.count qDeS_u sz.2 sz.1))
      ρS := by
    have hc : (fun sz : Bool × (Fin 1 → ℂ) ↦
        Real.log (decoderDensity Measure.count qDeS_u sz.2 sz.1)) = fun _ ↦ Real.log 2⁻¹ := by
      ext ⟨b, z⟩; simp [qDeS_u, decoderDensity_count_eq_real_singleton, measureReal_def]
    exact hc ▸ integrable_const _
  have hKL_Op : klDiv (ρX.map Prod.swap) (jcmReceivedLaw μSX κEn κCh ⊗ₘ qDeO_p) ≠ ⊤ := by
    have h1 := klDiv_map_swap_compProd_eq_lintegral ρX qDeO_p
    rw [snd_jcmSourceReceivedLaw] at h1
    rw [h1, hrec, lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure,
      lintegral_dirac' _ (Kernel.measurable_klDiv (posteriorKernel ρX) qDeO_p),
      lintegral_dirac' _ (Kernel.measurable_klDiv (posteriorKernel ρX) qDeO_p)]
    exact ENNReal.add_ne_top.mpr
      ⟨ENNReal.mul_ne_top (measure_ne_top _ _) (by change klDiv _ G₀ ≠ ⊤; rwa [hpostX.1]),
       ENNReal.mul_ne_top (measure_ne_top _ _) (by change klDiv _ G₀ ≠ ⊤; rwa [hpostX.2])⟩
  have hInt_qOp : Integrable (fun xz : EuclideanSpace ℝ (Fin 1) × (Fin 1 → ℂ) ↦
      Real.log (decoderDensity volume qDeO_p xz.2 xz.1)) ρX := by
    have hfstX : ρX.map Prod.fst = G₀ := by rw [← Measure.fst, fst_jcmSourceReceivedLaw, hsnd_μ]
    exact (integrable_map_measure (measurable_llr G₀ volume).aestronglyMeasurable
      measurable_fst.aemeasurable).mp (hfstX ▸ hint_llr_G)
  have hle_m := generalLoss_le_miObj hAC_S hInt_S (hAC_count qDeS_u) hKL_Su hInt_qSu
    hAC_X hInt_X (ae_of_all _ fun _ ↦ hAC_G) hKL_Op hInt_qOp hlam.le
  have hne_m : generalLoss Measure.count volume μSX κEn κCh qDeS_u qDeO_p lam ≠
      miObj μSX κEn κCh lam := by
    intro heq
    obtain ⟨haeS, -⟩ := (generalLoss_eq_miObj_iff hAC_S hInt_S (hAC_count qDeS_u) hKL_Su hInt_qSu
      hAC_X hInt_X (ae_of_all _ fun _ ↦ hAC_G) hKL_Op hInt_qOp hlam).mp heq
    have hcP_S : (ρS.map Prod.swap).fst {cPlus} = G₀ A := by
      rw [Measure.fst_map_swap, snd_jcmSemanticReceivedLaw, hrec]; simp [hc_ne.symm]
    have hpostS_false : posteriorKernel ρS cPlus {false} = 0 := by
      have hp : Prod.swap ⁻¹' ({cPlus} ×ˢ ({false} : Set Bool)) = {(false, cPlus)} := by
        ext ⟨b, z⟩; simp [and_comm]
      rw [posteriorKernel_def, Measure.condKernel_apply_of_ne_zero (hcP_S ▸ hA_ne),
        Measure.map_apply measurable_swap
          ((measurableSet_singleton _).prod (measurableSet_singleton _)), hp, hsem]
      simp [hc_ne.symm]
    have hmem : posteriorKernel ρS cPlus = qDeS_u cPlus := by
      by_contra hnot
      have hnull := measure_mono_null (Set.singleton_subset_iff.mpr hnot) (ae_iff.mp haeS)
      have hle : G₀ A ≤ (G₀ A • Measure.dirac cPlus + G₀ Aᶜ • Measure.dirac cMinus) {cPlus} := by
        simp
      exact hA_ne (le_antisymm (hle.trans (hrec ▸ hnull).le) zero_le)
    have heq_f := congrArg (fun ν : Measure Bool ↦ ν {false}) hmem.symm
    simp [qDeS_u, hpostS_false] at heq_f
  have hKL_So : klDiv (ρS.map Prod.swap)
      (jcmReceivedLaw μSX κEn κCh ⊗ₘ posteriorKernel ρS) ≠ ⊤ := by
    rw [← snd_jcmSemanticReceivedLaw μSX κEn κCh, compProd_snd_posteriorKernel, klDiv_self]
    exact ENNReal.zero_ne_top
  let fSo : Bool × (Fin 1 → ℂ) → ℝ :=
    fun sz ↦ Real.log (decoderDensity Measure.count (posteriorKernel ρS) sz.2 sz.1)
  have hInt_qSo : Integrable fSo ρS := by
    rw [hsem]
    exact ((integrable_dirac (by simp [fSo])).smul_measure (measure_ne_top _ _)).add_measure
      ((integrable_dirac (by simp [fSo])).smul_measure (measure_ne_top _ _))
  have hae_two : ∀ᵐ zHat ∂jcmReceivedLaw μSX κEn κCh, zHat = cPlus ∨ zHat = cMinus := by
    rw [ae_iff, hrec]; simp
  have hAC_qOo : ∀ᵐ zHat ∂jcmReceivedLaw μSX κEn κCh, posteriorKernel ρX zHat ≪ volume := by
    filter_upwards [hae_two] with zHat hz
    rcases hz with rfl | rfl
    · exact hpostX.1 ▸ (Measure.restrict_le_self.absolutelyContinuous.trans hAC_G).smul_left _
    · exact hpostX.2 ▸ (Measure.restrict_le_self.absolutelyContinuous.trans hAC_G).smul_left _
  have hKL_Oo : klDiv (ρX.map Prod.swap)
      (jcmReceivedLaw μSX κEn κCh ⊗ₘ posteriorKernel ρX) ≠ ⊤ := by
    rw [← snd_jcmSourceReceivedLaw μSX κEn κCh, compProd_snd_posteriorKernel, klDiv_self]
    exact ENNReal.zero_ne_top
  let gOo : EuclideanSpace ℝ (Fin 1) × (Fin 1 → ℂ) → ℝ :=
    fun xz ↦ Real.log (decoderDensity volume (posteriorKernel ρX) xz.2 xz.1)
  have hInt_qOo : Integrable gOo ρX := by
    rw [hsrc]
    have hcP_c : Continuous fun x : EuclideanSpace ℝ (Fin 1) ↦ (x, cPlus) := by fun_prop
    have hcM_c : Continuous fun x : EuclideanSpace ℝ (Fin 1) ↦ (x, cMinus) := by fun_prop
    refine Integrable.add_measure ?_ ?_
    · rw [(hcP_c.measurableEmbedding fun _ _ h ↦ (Prod.mk.inj h).1).integrable_map_iff]
      change Integrable (fun x ↦ Real.log (((posteriorKernel ρX cPlus).rnDeriv volume x).toReal))
        (G₀.restrict A)
      exact hpostX.1 ▸ hint_A
    · rw [(hcM_c.measurableEmbedding fun _ _ h ↦ (Prod.mk.inj h).1).integrable_map_iff]
      change Integrable (fun x ↦ Real.log (((posteriorKernel ρX cMinus).rnDeriv volume x).toReal))
        (G₀.restrict Aᶜ)
      exact hpostX.2 ▸ hint_Ac
  have heq_opt : generalLoss Measure.count volume μSX κEn κCh
      (posteriorKernel ρS) (posteriorKernel ρX) lam = miObj μSX κEn κCh lam :=
    (generalLoss_eq_miObj_iff hAC_S hInt_S (hAC_count (posteriorKernel ρS))
      hKL_So hInt_qSo hAC_X hInt_X hAC_qOo hKL_Oo hInt_qOo hlam).mpr
      ⟨ae_of_all _ fun _ ↦ rfl, ae_of_all _ fun _ ↦ rfl⟩
  exact ⟨lt_of_le_of_ne hle_m hne_m, heq_opt⟩

end BridgesAndWitness

end

end Papers.arxiv_2310_06690
