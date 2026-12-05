module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guillaume Quétant, Yury Belousov, Vitaliy
   Kinakh, Slava Voloshynovskiy, "TURBO: The Swiss Knife of Auto-Encoders", arXiv:2311.06527
   (v1), https://arxiv.org/abs/2311.06527v1, DOI: https://doi.org/10.3390/e25101471. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_06527.Defs

/-!
# Information Bottleneck, BIB-AE Derivations, and Auto-Encoder Specializations

This module formalizes Section 3 (`sec:background`) and Appendix B (`app:bibae`) of Quétant,
Belousov, Kinakh, and Voloshynovskiy (`arXiv:2311.06527v1`), establishing the evolving mutual
information decompositions for the BIB-AE variational information bottleneck objective and deriving
its specializations to $\beta$-VAE / VAE, InfoVAE, GAN, VAE/GAN, and CLUB.

## Main declarations

* `Papers.arxiv_2311_06527.evolvingMutualInfoEncoder`,
  `Papers.arxiv_2311_06527.evolvingMutualInfoDecoder`: evolving mutual information functionals
  $I_\phi(\mathbf{X};\tilde{\mathbf{Z}})$ and $I_\theta(\tilde{\mathbf{X}};\mathbf{Z})$.
* `Papers.arxiv_2311_06527.bibaeMinimisedDecomposition`: exact decomposition of
  $I_\phi(\mathbf{X};\tilde{\mathbf{Z}})$ into $\mathbb{E}_{p(\mathbf{x})}[D_{\mathrm{KL}}
  (q_\phi(\mathbf{z}\mid\mathbf{x})\Vert p(\mathbf{z}))] -
  D_{\mathrm{KL}}(\tilde{q}_\phi(\mathbf{z})\Vert p(\mathbf{z}))$ (`app:bibae` §B.1).
* `Papers.arxiv_2311_06527.bibaeDirectDecoderDecomposition`,
  `Papers.arxiv_2311_06527.bibaeDirectDecoderBound`,
  `Papers.arxiv_2311_06527.directDecoderMutualInfoBound`: exact decomposition and variational
  lower bound $\mathcal{I}_{\phi,\theta}^{\mathrm{x}}(\mathbf{X};\tilde{\mathbf{Z}}) \le
  I_\phi(\mathbf{X};\tilde{\mathbf{Z}})$ (`app:bibae` §B.2, `app:turbo_direct_decoder`).
* `Papers.arxiv_2311_06527.bibaeLoss`, `Papers.arxiv_2311_06527.bibaeLoss_eq_expanded`:
  BIB-AE objective (`eq:loss_bibae`) and four-term expansion (`eq:loss_bibae_expanded`).
* `Papers.arxiv_2311_06527.weightedBibaeLoss`,
  `Papers.arxiv_2311_06527.weightedBibaeLoss_eq_bibaeLoss`,
  `Papers.arxiv_2311_06527.vaeLoss`, `Papers.arxiv_2311_06527.weightedBibaeLoss_restrict_vae`,
  `Papers.arxiv_2311_06527.infovaeLoss`, `Papers.arxiv_2311_06527.infovaeLoss_eq_vaeLoss_sub`,
  `Papers.arxiv_2311_06527.infovaeLoss_reparam_zhao`,
  `Papers.arxiv_2311_06527.ganBibaeLoss`,
  `Papers.arxiv_2311_06527.ganBibaeLoss_eq_reverse_of_exact_encoder`,
  `Papers.arxiv_2311_06527.vaeganLoss`,
  `Papers.arxiv_2311_06527.weightedBibaeLoss_restrict_vaegan`,
  `Papers.arxiv_2311_06527.sensitiveLatentJoint`,
  `Papers.arxiv_2311_06527.evolvingMutualInfoSensitive`,
  `Papers.arxiv_2311_06527.clubSensitiveInfoBound`,
  `Papers.arxiv_2311_06527.clubSensitiveInfoBound_sub_evolvingMutualInfoSensitive_eq_sub_klDiv`,
  `Papers.arxiv_2311_06527.evolvingMutualInfoSensitive_le_clubSensitiveInfoBound`,
  `Papers.arxiv_2311_06527.clubLoss`,
  `Papers.arxiv_2311_06527.bibaeLoss_add_evolvingMutualInfoSensitive_le_clubLoss`:
  connections between BIB-AE and $\beta$-VAE / VAE (`eq:loss_vae`), InfoVAE (`eq:infovae`),
  GAN (`eq:loss_gan_convoluted`), VAE/GAN (`eq:vaegan`), and CLUB (`eq:club`).

## Source correspondence

* `\label{sec:background}` (`tex/background.tex`): BIB-AE,
  $\beta$-VAE / VAE, InfoVAE, GAN, VAE/GAN, and CLUB objectives.
* `\label{app:bibae}` (`tex/appendix/bibae.tex`) and
  `\label{app:turbo_direct_decoder}` (`tex/appendix/turbo.tex`):
  full derivation of the minimised and maximised BIB-AE terms.

## Formalization Notes

None.
-/

public section

open MeasureTheory InformationTheory

namespace Papers.arxiv_2311_06527

section EvolvingMutualInfo

variable {X Z : Type*}

/-- Evolving mutual information between $\mathbf{X}$ and the encoded latent variable
$\tilde{\mathbf{Z}}$ (`sec:notations`):
$I_\phi(\mathbf{X};\tilde{\mathbf{Z}}) = \mathbb{E}_{q_\phi(\mathbf{x},\mathbf{z})}\left[
\log\frac{q_\phi(\mathbf{x},\mathbf{z})}{p(\mathbf{x})\tilde{q}_\phi(\mathbf{z})}\right]$. -/
@[expose] noncomputable def evolvingMutualInfoEncoder [MeasurableSpace X] [MeasurableSpace Z]
    (μX : Measure X) (μZ : Measure Z) (pX : X → ℝ) (qZGivenX : X → Z → ℝ) : ℝ :=
  densityMutualInfo μX μZ (encoderJoint pX qZGivenX) pX (encoderLatentMarginal μX pX qZGivenX)

/-- Definitional unfolding of `evolvingMutualInfoEncoder`. -/
theorem evolvingMutualInfoEncoder_def [MeasurableSpace X] [MeasurableSpace Z]
    (μX : Measure X) (μZ : Measure Z) (pX : X → ℝ) (qZGivenX : X → Z → ℝ) :
    evolvingMutualInfoEncoder μX μZ pX qZGivenX =
      densityMutualInfo μX μZ (encoderJoint pX qZGivenX) pX
        (encoderLatentMarginal μX pX qZGivenX) :=
  rfl

/-- Evolving mutual information between the decoded variable $\tilde{\mathbf{X}}$ and
$\mathbf{Z}$ (`sec:notations`):
$I_\theta(\tilde{\mathbf{X}};\mathbf{Z}) = \mathbb{E}_{p_\theta(\mathbf{x},\mathbf{z})}\left[
\log\frac{p_\theta(\mathbf{x},\mathbf{z})}{\tilde{p}_\theta(\mathbf{x})p(\mathbf{z})}\right]$. -/
@[expose] noncomputable def evolvingMutualInfoDecoder [MeasurableSpace X] [MeasurableSpace Z]
    (μX : Measure X) (μZ : Measure Z) (pZ : Z → ℝ) (pXGivenZ : Z → X → ℝ) : ℝ :=
  densityMutualInfo μX μZ (decoderJoint pZ pXGivenZ) (decoderDataMarginal μZ pZ pXGivenZ) pZ

/-- Definitional unfolding of `evolvingMutualInfoDecoder`. -/
theorem evolvingMutualInfoDecoder_def [MeasurableSpace X] [MeasurableSpace Z]
    (μX : Measure X) (μZ : Measure Z) (pZ : Z → ℝ) (pXGivenZ : Z → X → ℝ) :
    evolvingMutualInfoDecoder μX μZ pZ pXGivenZ =
      densityMutualInfo μX μZ (decoderJoint pZ pXGivenZ)
        (decoderDataMarginal μZ pZ pXGivenZ) pZ :=
  rfl

end EvolvingMutualInfo

section BIBAEDecomposition

variable {X Z : Type*}

private lemma minimised_integrand_eq {pX : X → ℝ} {pZ : Z → ℝ}
    {qZGivenX : X → Z → ℝ} {qTilde : Z → ℝ}
    (hsupp_qTilde : ∀ x z, qZGivenX x z * pX x ≠ 0 → qTilde z ≠ 0)
    (hsupp_pZ : ∀ x z, qZGivenX x z * pX x ≠ 0 → pZ z ≠ 0) (xz : X × Z) :
    (qZGivenX xz.1 xz.2 * pX xz.1) *
        Real.log ((qZGivenX xz.1 xz.2 * pX xz.1) / (pX xz.1 * qTilde xz.2)) =
      pX xz.1 * (qZGivenX xz.1 xz.2 * Real.log (qZGivenX xz.1 xz.2 / pZ xz.2)) -
        (qZGivenX xz.1 xz.2 * pX xz.1) * Real.log (qTilde xz.2 / pZ xz.2) := by
  by_cases h0 : qZGivenX xz.1 xz.2 * pX xz.1 = 0
  · rcases mul_eq_zero.mp h0 with hq | hp
    · simp [hq]
    · simp [hp]
  · obtain ⟨hq, hp⟩ := mul_ne_zero_iff.mp h0
    have hqT : qTilde xz.2 ≠ 0 := hsupp_qTilde xz.1 xz.2 h0
    have hpZ : pZ xz.2 ≠ 0 := hsupp_pZ xz.1 xz.2 h0
    have hfrac : (qZGivenX xz.1 xz.2 * pX xz.1) / (pX xz.1 * qTilde xz.2) =
        (qZGivenX xz.1 xz.2 / pZ xz.2) / (qTilde xz.2 / pZ xz.2) := by
      field_simp [hp, hqT, hpZ]
    rw [hfrac, Real.log_div (div_ne_zero hq hpZ) (div_ne_zero hqT hpZ)]
    ring

/-- **BIB-AE minimised-term decomposition** (`app:bibae` §B.1, Eqs. 13–28):
$$I_\phi(\mathbf{X};\tilde{\mathbf{Z}}) = \int p(\mathbf{x})\,
D_{\mathrm{KL}}(q_\phi(\mathbf{z}\mid\mathbf{x}) \Vert p(\mathbf{z}))\,d\mu_X(\mathbf{x})
- D_{\mathrm{KL}}(\tilde{q}_\phi(\mathbf{z}) \Vert p(\mathbf{z})).$$ -/
theorem bibaeMinimisedDecomposition [MeasurableSpace X] [MeasurableSpace Z]
    {μX : Measure X} {μZ : Measure Z} [SFinite μX] [SFinite μZ]
    {pX : X → ℝ} {pZ : Z → ℝ} {qZGivenX : X → Z → ℝ}
    (hsupp_qTilde : ∀ x z, encoderJoint pX qZGivenX (x, z) ≠ 0 →
      encoderLatentMarginal μX pX qZGivenX z ≠ 0)
    (hsupp_pZ : ∀ x z, encoderJoint pX qZGivenX (x, z) ≠ 0 → pZ z ≠ 0)
    (hint₁ : Integrable (fun xz : X × Z ↦
      pX xz.1 * (qZGivenX xz.1 xz.2 * Real.log (qZGivenX xz.1 xz.2 / pZ xz.2))) (μX.prod μZ))
    (hint₂ : Integrable (fun xz : X × Z ↦ encoderJoint pX qZGivenX xz *
      Real.log (encoderLatentMarginal μX pX qZGivenX xz.2 / pZ xz.2)) (μX.prod μZ)) :
    evolvingMutualInfoEncoder μX μZ pX qZGivenX =
      (∫ x, pX x * densityKLDiv μZ (qZGivenX x) pZ ∂μX) -
        densityKLDiv μZ (encoderLatentMarginal μX pX qZGivenX) pZ := by
  rw [evolvingMutualInfoEncoder_def, densityMutualInfo_def]
  have hpt :
      (fun xz : X × Z ↦ encoderJoint pX qZGivenX xz *
        Real.log (encoderJoint pX qZGivenX xz /
          (pX xz.1 * encoderLatentMarginal μX pX qZGivenX xz.2))) =
      fun xz : X × Z ↦
        pX xz.1 * (qZGivenX xz.1 xz.2 * Real.log (qZGivenX xz.1 xz.2 / pZ xz.2)) -
          encoderJoint pX qZGivenX xz *
            Real.log (encoderLatentMarginal μX pX qZGivenX xz.2 / pZ xz.2) := by
    ext xz
    simpa only [encoderJoint_apply] using minimised_integrand_eq hsupp_qTilde hsupp_pZ xz
  rw [hpt, integral_sub hint₁ hint₂, integral_prod _ hint₁, integral_prod_symm _ hint₂]
  congr 1
  · refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only
    rw [integral_const_mul, densityKLDiv_def]
  · rw [densityKLDiv_def]
    refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
    dsimp only
    rw [integral_mul_const, encoderLatentMarginal_apply]
    simp only [encoderJoint_apply]

private lemma direct_decoder_integrand_eq {pX : X → ℝ} {qZGivenX : X → Z → ℝ}
    {pXGivenZ : Z → X → ℝ} {qTilde : Z → ℝ} {qRev : Z → X → ℝ} {pHat : X → ℝ}
    (hqRev : ∀ x z, qRev z x = (qZGivenX x z * pX x) / qTilde z)
    (hsupp_qTilde : ∀ x z, qZGivenX x z * pX x ≠ 0 → qTilde z ≠ 0)
    (hsupp_dec : ∀ x z, qZGivenX x z * pX x ≠ 0 → pXGivenZ z x ≠ 0)
    (hsupp_pHat : ∀ x z, qZGivenX x z * pX x ≠ 0 → pHat x ≠ 0) (xz : X × Z) :
    (qZGivenX xz.1 xz.2 * pX xz.1) *
        Real.log ((qZGivenX xz.1 xz.2 * pX xz.1) / (pX xz.1 * qTilde xz.2)) =
      (qZGivenX xz.1 xz.2 * pX xz.1) * Real.log (pXGivenZ xz.2 xz.1) -
        (qZGivenX xz.1 xz.2 * pX xz.1) * Real.log (pX xz.1 / pHat xz.1) -
        (qZGivenX xz.1 xz.2 * pX xz.1) * Real.log (pHat xz.1) +
        qTilde xz.2 * (qRev xz.2 xz.1 * Real.log (qRev xz.2 xz.1 / pXGivenZ xz.2 xz.1)) := by
  by_cases h0 : qZGivenX xz.1 xz.2 * pX xz.1 = 0
  · simp [h0, hqRev]
  · obtain ⟨_, hp⟩ := mul_ne_zero_iff.mp h0
    have hqT : qTilde xz.2 ≠ 0 := hsupp_qTilde xz.1 xz.2 h0
    have hdec : pXGivenZ xz.2 xz.1 ≠ 0 := hsupp_dec xz.1 xz.2 h0
    have hpH : pHat xz.1 ≠ 0 := hsupp_pHat xz.1 xz.2 h0
    have hrev_ne : qRev xz.2 xz.1 ≠ 0 := by rw [hqRev]; exact div_ne_zero h0 hqT
    have hmul_rev : qTilde xz.2 * qRev xz.2 xz.1 = qZGivenX xz.1 xz.2 * pX xz.1 := by
      rw [hqRev]; exact mul_div_cancel₀ _ hqT
    have hfrac : (qZGivenX xz.1 xz.2 * pX xz.1) / (pX xz.1 * qTilde xz.2) =
        qRev xz.2 xz.1 / pX xz.1 := by rw [hqRev]; field_simp [hp, hqT]
    rw [hfrac, Real.log_div hrev_ne hp, Real.log_div hp hpH, Real.log_div hrev_ne hdec]
    calc (qZGivenX xz.1 xz.2 * pX xz.1) * (Real.log (qRev xz.2 xz.1) - Real.log (pX xz.1))
        = (qZGivenX xz.1 xz.2 * pX xz.1) * Real.log (pXGivenZ xz.2 xz.1) -
            (qZGivenX xz.1 xz.2 * pX xz.1) * (Real.log (pX xz.1) - Real.log (pHat xz.1)) -
            (qZGivenX xz.1 xz.2 * pX xz.1) * Real.log (pHat xz.1) +
            (qTilde xz.2 * qRev xz.2 xz.1) *
              (Real.log (qRev xz.2 xz.1) - Real.log (pXGivenZ xz.2 xz.1)) := by
          rw [hmul_rev]; ring
      _ = _ := by ring

/-- **Exact decoder-space decomposition of evolving mutual information**
(`app:bibae` §B.2, `app:turbo_direct_decoder`, Eqs. 93–128):
$$I_\phi(\mathbf{X};\tilde{\mathbf{Z}}) = \iint q_\phi(\mathbf{x},\mathbf{z})\log
p_\theta(\mathbf{x}\mid\mathbf{z})\,d\mu_Z\,d\mu_X - D_{\mathrm{KL}}(p\Vert\hat{p}_\theta) +
H(p ; \hat{p}_\theta) + \int \tilde{q}_\phi(\mathbf{z})\,
D_{\mathrm{KL}}(q_\phi(\cdot\mid\mathbf{z})\Vert p_\theta(\cdot\mid\mathbf{z}))\,d\mu_Z.$$ -/
theorem bibaeDirectDecoderDecomposition [MeasurableSpace X] [MeasurableSpace Z]
    {μX : Measure X} {μZ : Measure Z} [SFinite μX] [SFinite μZ]
    {pX : X → ℝ} {qZGivenX : X → Z → ℝ} {pXGivenZ : Z → X → ℝ}
    (hq_norm : ∀ x, ∫ z, qZGivenX x z ∂μZ = 1)
    (hsupp_qTilde : ∀ x z, encoderJoint pX qZGivenX (x, z) ≠ 0 →
      encoderLatentMarginal μX pX qZGivenX z ≠ 0)
    (hsupp_dec : ∀ x z, encoderJoint pX qZGivenX (x, z) ≠ 0 → pXGivenZ z x ≠ 0)
    (hsupp_pHat : ∀ x z, encoderJoint pX qZGivenX (x, z) ≠ 0 →
      decoderReconMarginal μX μZ pX qZGivenX pXGivenZ x ≠ 0)
    (hint₁ : Integrable (fun xz : X × Z ↦
      encoderJoint pX qZGivenX xz * Real.log (pXGivenZ xz.2 xz.1)) (μX.prod μZ))
    (hint₂ : Integrable (fun xz : X × Z ↦ encoderJoint pX qZGivenX xz *
      Real.log (pX xz.1 / decoderReconMarginal μX μZ pX qZGivenX pXGivenZ xz.1)) (μX.prod μZ))
    (hint₃ : Integrable (fun xz : X × Z ↦ encoderJoint pX qZGivenX xz *
      Real.log (decoderReconMarginal μX μZ pX qZGivenX pXGivenZ xz.1)) (μX.prod μZ))
    (hint₄ : Integrable (fun xz : X × Z ↦ encoderLatentMarginal μX pX qZGivenX xz.2 *
      (encoderReverseCond μX pX qZGivenX xz.2 xz.1 *
        Real.log (encoderReverseCond μX pX qZGivenX xz.2 xz.1 / pXGivenZ xz.2 xz.1)))
      (μX.prod μZ)) :
    evolvingMutualInfoEncoder μX μZ pX qZGivenX =
      (∫ x, ∫ z, encoderJoint pX qZGivenX (x, z) * Real.log (pXGivenZ z x) ∂μZ ∂μX) -
        densityKLDiv μX pX (decoderReconMarginal μX μZ pX qZGivenX pXGivenZ) +
        densityCrossEntropy μX pX (decoderReconMarginal μX μZ pX qZGivenX pXGivenZ) +
        ∫ z, encoderLatentMarginal μX pX qZGivenX z *
          densityKLDiv μX (encoderReverseCond μX pX qZGivenX z) (pXGivenZ z) ∂μZ := by
  rw [evolvingMutualInfoEncoder_def, densityMutualInfo_def]
  let g₁ := fun xz : X × Z ↦ encoderJoint pX qZGivenX xz * Real.log (pXGivenZ xz.2 xz.1)
  let g₂ := fun xz : X × Z ↦ encoderJoint pX qZGivenX xz *
    Real.log (pX xz.1 / decoderReconMarginal μX μZ pX qZGivenX pXGivenZ xz.1)
  let g₃ := fun xz : X × Z ↦ encoderJoint pX qZGivenX xz *
    Real.log (decoderReconMarginal μX μZ pX qZGivenX pXGivenZ xz.1)
  let g₄ := fun xz : X × Z ↦ encoderLatentMarginal μX pX qZGivenX xz.2 *
    (encoderReverseCond μX pX qZGivenX xz.2 xz.1 *
      Real.log (encoderReverseCond μX pX qZGivenX xz.2 xz.1 / pXGivenZ xz.2 xz.1))
  have hpt :
      (fun xz : X × Z ↦ encoderJoint pX qZGivenX xz *
        Real.log (encoderJoint pX qZGivenX xz /
          (pX xz.1 * encoderLatentMarginal μX pX qZGivenX xz.2))) =
      fun xz : X × Z ↦ g₁ xz - g₂ xz - g₃ xz + g₄ xz := by
    ext xz
    dsimp only [g₁, g₂, g₃, g₄]
    simpa only [encoderJoint_apply] using
      direct_decoder_integrand_eq (fun x z ↦ encoderReverseCond_apply μX pX qZGivenX z x)
        hsupp_qTilde hsupp_dec hsupp_pHat xz
  rw [hpt, integral_add (f := fun xz ↦ g₁ xz - g₂ xz - g₃ xz) (g := g₄)
      ((hint₁.sub hint₂).sub hint₃) hint₄,
    integral_sub (f := fun xz ↦ g₁ xz - g₂ xz) (g := g₃) (hint₁.sub hint₂) hint₃,
    integral_sub (f := g₁) (g := g₂) hint₁ hint₂,
    integral_prod g₁ hint₁, integral_prod g₂ hint₂, integral_prod g₃ hint₃,
    integral_prod_symm g₄ hint₄]
  dsimp only [g₁, g₂, g₃, g₄]
  congr 1
  · congr 1
    · congr 1
      rw [densityKLDiv_def]
      refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
      dsimp only
      have hmul :
          (fun z ↦ encoderJoint pX qZGivenX (x, z) *
            Real.log (pX x / decoderReconMarginal μX μZ pX qZGivenX pXGivenZ x)) =
          fun z ↦ qZGivenX x z * (pX x *
            Real.log (pX x / decoderReconMarginal μX μZ pX qZGivenX pXGivenZ x)) := by
        ext z; rw [encoderJoint_apply]; ring
      rw [hmul, integral_mul_const, hq_norm x, one_mul]
    · refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
      dsimp only
      have hinner :
          (fun z ↦ encoderJoint pX qZGivenX (x, z) *
            Real.log (decoderReconMarginal μX μZ pX qZGivenX pXGivenZ x)) =
          fun z ↦ qZGivenX x z *
            (pX x * Real.log (decoderReconMarginal μX μZ pX qZGivenX pXGivenZ x)) := by
        ext z; rw [encoderJoint_apply]; ring
      rw [hinner, integral_mul_const, hq_norm x, one_mul]
  · refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
    dsimp only
    rw [integral_const_mul, densityKLDiv_def]

/-- **BIB-AE maximised-term variational lower bound** (`app:bibae` §B.2, Eqs. 39–45):
$$I_\phi(\mathbf{X};\tilde{\mathbf{Z}}) \ge \iint q_\phi(\mathbf{x},\mathbf{z})\log
p_\theta(\mathbf{x}\mid\mathbf{z})\,d\mu_Z\,d\mu_X - D_{\mathrm{KL}}(p\Vert\hat{p}_\theta)$$
whenever $0 \le H(p ; \hat{p}_\theta)$ and the conditional KL divergences are integrable. -/
theorem bibaeDirectDecoderBound [MeasurableSpace X] [MeasurableSpace Z]
    {μX : Measure X} {μZ : Measure Z} [SFinite μX] [SFinite μZ]
    {pX : X → ℝ} {qZGivenX : X → Z → ℝ} {pXGivenZ : Z → X → ℝ}
    (hpX₀ : ∀ x, 0 ≤ pX x) (hqenc₀ : ∀ x z, 0 ≤ qZGivenX x z) (hpdec₀ : ∀ z x, 0 ≤ pXGivenZ z x)
    (hq_norm : ∀ x, ∫ z, qZGivenX x z ∂μZ = 1) (hpdec_norm : ∀ z, ∫ x, pXGivenZ z x ∂μX = 1)
    (hqjoint_int_x : ∀ z, Integrable (fun x ↦ encoderJoint pX qZGivenX (x, z)) μX)
    (hpdec_int_x : ∀ z, Integrable (pXGivenZ z) μX)
    (hrev_log_int : ∀ z, Integrable (fun x ↦ encoderReverseCond μX pX qZGivenX z x *
      Real.log (encoderReverseCond μX pX qZGivenX z x / pXGivenZ z x)) μX)
    (hsupp_qTilde : ∀ x z, encoderJoint pX qZGivenX (x, z) ≠ 0 →
      encoderLatentMarginal μX pX qZGivenX z ≠ 0)
    (hsupp_dec : ∀ x z, encoderJoint pX qZGivenX (x, z) ≠ 0 → pXGivenZ z x ≠ 0)
    (hsupp_pHat : ∀ x z, encoderJoint pX qZGivenX (x, z) ≠ 0 →
      decoderReconMarginal μX μZ pX qZGivenX pXGivenZ x ≠ 0)
    (hint₁ : Integrable (fun xz : X × Z ↦
      encoderJoint pX qZGivenX xz * Real.log (pXGivenZ xz.2 xz.1)) (μX.prod μZ))
    (hint₂ : Integrable (fun xz : X × Z ↦ encoderJoint pX qZGivenX xz *
      Real.log (pX xz.1 / decoderReconMarginal μX μZ pX qZGivenX pXGivenZ xz.1)) (μX.prod μZ))
    (hint₃ : Integrable (fun xz : X × Z ↦ encoderJoint pX qZGivenX xz *
      Real.log (decoderReconMarginal μX μZ pX qZGivenX pXGivenZ xz.1)) (μX.prod μZ))
    (hint₄ : Integrable (fun xz : X × Z ↦ encoderLatentMarginal μX pX qZGivenX xz.2 *
      (encoderReverseCond μX pX qZGivenX xz.2 xz.1 *
        Real.log (encoderReverseCond μX pX qZGivenX xz.2 xz.1 / pXGivenZ xz.2 xz.1)))
      (μX.prod μZ))
    (hce_nonneg : 0 ≤ densityCrossEntropy μX pX (decoderReconMarginal μX μZ pX qZGivenX pXGivenZ)) :
    (∫ x, ∫ z, encoderJoint pX qZGivenX (x, z) * Real.log (pXGivenZ z x) ∂μZ ∂μX) -
        densityKLDiv μX pX (decoderReconMarginal μX μZ pX qZGivenX pXGivenZ) ≤
      evolvingMutualInfoEncoder μX μZ pX qZGivenX := by
  have hdecomp := bibaeDirectDecoderDecomposition hq_norm hsupp_qTilde hsupp_dec hsupp_pHat
    hint₁ hint₂ hint₃ hint₄
  have hkld_int_nonneg : 0 ≤ ∫ z, encoderLatentMarginal μX pX qZGivenX z *
      densityKLDiv μX (encoderReverseCond μX pX qZGivenX z) (pXGivenZ z) ∂μZ := by
    refine integral_nonneg fun z ↦ ?_
    dsimp only
    by_cases hqT0 : encoderLatentMarginal μX pX qZGivenX z = 0
    · rw [hqT0]; simp
    · have hqT_nonneg : 0 ≤ encoderLatentMarginal μX pX qZGivenX z := by
        rw [encoderLatentMarginal_apply]
        exact integral_nonneg fun x ↦ mul_nonneg (hqenc₀ x z) (hpX₀ x)
      have hrev_eq : encoderReverseCond μX pX qZGivenX z =
          fun x ↦ encoderJoint pX qZGivenX (x, z) / encoderLatentMarginal μX pX qZGivenX z := by
        ext x; rw [encoderReverseCond_apply, encoderJoint_apply]
      have hrev_nonneg : ∀ x, 0 ≤ encoderReverseCond μX pX qZGivenX z x := fun x ↦ by
        rw [encoderReverseCond_apply]
        exact div_nonneg (mul_nonneg (hqenc₀ x z) (hpX₀ x)) hqT_nonneg
      have hrev_int : Integrable (encoderReverseCond μX pX qZGivenX z) μX := by
        rw [hrev_eq]; exact (hqjoint_int_x z).div_const (encoderLatentMarginal μX pX qZGivenX z)
      have hrev_norm : ∫ x, encoderReverseCond μX pX qZGivenX z x ∂μX = 1 := by
        rw [hrev_eq, integral_div]
        have hmarg : ∫ x, encoderJoint pX qZGivenX (x, z) ∂μX =
            encoderLatentMarginal μX pX qZGivenX z := by
          rw [encoderLatentMarginal_apply]; rfl
        rw [hmarg, div_self hqT0]
      have hrev_supp : ∀ x, encoderReverseCond μX pX qZGivenX z x ≠ 0 → pXGivenZ z x ≠ 0 := by
        intro x hx; rw [encoderReverseCond_apply] at hx
        exact hsupp_dec x z (div_ne_zero_iff.mp hx).1
      exact mul_nonneg hqT_nonneg (densityKLDiv_nonneg_of_support hrev_nonneg (hpdec₀ z)
        hrev_int (hpdec_int_x z) hrev_norm (hpdec_norm z) hrev_supp (hrev_log_int z))
  linarith

/-- Parametrised decoder-space variational lower bound (`app:bibae`, Eq. 44):
$\mathcal{I}_{\phi,\theta}^{\mathrm{x}}(\mathbf{X};\tilde{\mathbf{Z}}) :=
\mathbb{E}_{q_\phi(\mathbf{x},\mathbf{z})}[\log p_\theta(\mathbf{x}\mid\mathbf{z})] -
D_{\mathrm{KL}}(p(\mathbf{x})\Vert\hat{p}_\theta(\mathbf{x}))$. -/
@[expose] noncomputable def directDecoderMutualInfoBound [MeasurableSpace X] [MeasurableSpace Z]
    (μX : Measure X) (μZ : Measure Z)
    (pX : X → ℝ) (qZGivenX : X → Z → ℝ) (pXGivenZ : Z → X → ℝ) : ℝ :=
  (∫ x, ∫ z, encoderJoint pX qZGivenX (x, z) * Real.log (pXGivenZ z x) ∂μZ ∂μX) -
    densityKLDiv μX pX (decoderReconMarginal μX μZ pX qZGivenX pXGivenZ)

/-- Definitional unfolding of `directDecoderMutualInfoBound`. -/
theorem directDecoderMutualInfoBound_def [MeasurableSpace X] [MeasurableSpace Z]
    (μX : Measure X) (μZ : Measure Z)
    (pX : X → ℝ) (qZGivenX : X → Z → ℝ) (pXGivenZ : Z → X → ℝ) :
    directDecoderMutualInfoBound μX μZ pX qZGivenX pXGivenZ =
      (∫ x, ∫ z, encoderJoint pX qZGivenX (x, z) * Real.log (pXGivenZ z x) ∂μZ ∂μX) -
        densityKLDiv μX pX (decoderReconMarginal μX μZ pX qZGivenX pXGivenZ) :=
  rfl

/-- **BIB-AE loss function** (`eq:loss_bibae`):
$\mathcal{L}^{\mathrm{BIB\text{-}AE}}(\phi,\theta) = I_\phi(\mathbf{X};\tilde{\mathbf{Z}}) -
\lambda_B\,\mathcal{I}_{\phi,\theta}^{\mathrm{x}}(\mathbf{X};\tilde{\mathbf{Z}})$. -/
@[expose] noncomputable def bibaeLoss [MeasurableSpace X] [MeasurableSpace Z]
    (μX : Measure X) (μZ : Measure Z)
    (pX : X → ℝ) (qZGivenX : X → Z → ℝ) (pXGivenZ : Z → X → ℝ) (lambdaB : ℝ) : ℝ :=
  evolvingMutualInfoEncoder μX μZ pX qZGivenX -
    lambdaB * directDecoderMutualInfoBound μX μZ pX qZGivenX pXGivenZ

/-- Definitional unfolding of `bibaeLoss`. -/
theorem bibaeLoss_def [MeasurableSpace X] [MeasurableSpace Z]
    (μX : Measure X) (μZ : Measure Z)
    (pX : X → ℝ) (qZGivenX : X → Z → ℝ) (pXGivenZ : Z → X → ℝ) (lambdaB : ℝ) :
    bibaeLoss μX μZ pX qZGivenX pXGivenZ lambdaB =
      evolvingMutualInfoEncoder μX μZ pX qZGivenX -
        lambdaB * directDecoderMutualInfoBound μX μZ pX qZGivenX pXGivenZ :=
  rfl

/-- **Four-term expanded BIB-AE loss** (`eq:loss_bibae_expanded`):
$$\mathcal{L}^{\mathrm{BIB\text{-}AE}}(\phi,\theta) = \mathbb{E}_{p(\mathbf{x})}\left[
D_{\mathrm{KL}}(q_\phi(\mathbf{z}\mid\mathbf{x})\Vert p(\mathbf{z}))\right] -
D_{\mathrm{KL}}(\tilde{q}_\phi(\mathbf{z})\Vert p(\mathbf{z})) -
\lambda_B\,\mathbb{E}_{q_\phi(\mathbf{x},\mathbf{z})}[\log p_\theta(\mathbf{x}\mid\mathbf{z})] +
\lambda_B\,D_{\mathrm{KL}}(p(\mathbf{x})\Vert\hat{p}_\theta(\mathbf{x})).$$ -/
theorem bibaeLoss_eq_expanded [MeasurableSpace X] [MeasurableSpace Z]
    {μX : Measure X} {μZ : Measure Z} [SFinite μX] [SFinite μZ]
    {pX : X → ℝ} {pZ : Z → ℝ} {qZGivenX : X → Z → ℝ} {pXGivenZ : Z → X → ℝ} (lambdaB : ℝ)
    (hsupp_qTilde : ∀ x z, encoderJoint pX qZGivenX (x, z) ≠ 0 →
      encoderLatentMarginal μX pX qZGivenX z ≠ 0)
    (hsupp_pZ : ∀ x z, encoderJoint pX qZGivenX (x, z) ≠ 0 → pZ z ≠ 0)
    (hint₁ : Integrable (fun xz : X × Z ↦
      pX xz.1 * (qZGivenX xz.1 xz.2 * Real.log (qZGivenX xz.1 xz.2 / pZ xz.2))) (μX.prod μZ))
    (hint₂ : Integrable (fun xz : X × Z ↦ encoderJoint pX qZGivenX xz *
      Real.log (encoderLatentMarginal μX pX qZGivenX xz.2 / pZ xz.2)) (μX.prod μZ)) :
    bibaeLoss μX μZ pX qZGivenX pXGivenZ lambdaB =
      (∫ x, pX x * densityKLDiv μZ (qZGivenX x) pZ ∂μX) -
        densityKLDiv μZ (encoderLatentMarginal μX pX qZGivenX) pZ -
        lambdaB * (∫ x, ∫ z, encoderJoint pX qZGivenX (x, z) * Real.log (pXGivenZ z x) ∂μZ ∂μX) +
        lambdaB * densityKLDiv μX pX (decoderReconMarginal μX μZ pX qZGivenX pXGivenZ) := by
  rw [bibaeLoss_def, directDecoderMutualInfoBound_def,
    bibaeMinimisedDecomposition hsupp_qTilde hsupp_pZ hint₁ hint₂]
  ring

end BIBAEDecomposition

section Specializations

variable {X Z : Type*}

/-- **$\beta$-VAE / VAE loss** (`eq:loss_vae`):
$\mathcal{L}^{\mathrm{VAE}}(\phi,\theta) = \mathbb{E}_{p(\mathbf{x})}\left[
D_{\mathrm{KL}}(q_\phi(\mathbf{z}\mid\mathbf{x})\Vert p(\mathbf{z}))\right] -
\lambda_B\,\mathbb{E}_{q_\phi(\mathbf{x},\mathbf{z})}[\log p_\theta(\mathbf{x}\mid\mathbf{z})]$,
reducing to the standard VAE loss at $\lambda_B = 1$. -/
@[expose] noncomputable def vaeLoss [MeasurableSpace X] [MeasurableSpace Z]
    (μX : Measure X) (μZ : Measure Z)
    (pX : X → ℝ) (pZ : Z → ℝ) (qZGivenX : X → Z → ℝ) (pXGivenZ : Z → X → ℝ)
    (lambdaB : ℝ) : ℝ :=
  (∫ x, pX x * densityKLDiv μZ (qZGivenX x) pZ ∂μX) -
    lambdaB * (∫ x, ∫ z, encoderJoint pX qZGivenX (x, z) * Real.log (pXGivenZ z x) ∂μZ ∂μX)

/-- Definitional unfolding of `vaeLoss`. -/
theorem vaeLoss_def [MeasurableSpace X] [MeasurableSpace Z]
    (μX : Measure X) (μZ : Measure Z)
    (pX : X → ℝ) (pZ : Z → ℝ) (qZGivenX : X → Z → ℝ) (pXGivenZ : Z → X → ℝ)
    (lambdaB : ℝ) :
    vaeLoss μX μZ pX pZ qZGivenX pXGivenZ lambdaB =
      (∫ x, pX x * densityKLDiv μZ (qZGivenX x) pZ ∂μX) -
        lambdaB * (∫ x, ∫ z, encoderJoint pX qZGivenX (x, z) * Real.log (pXGivenZ z x) ∂μZ ∂μX) :=
  rfl

/-- Standard VAE loss at $\lambda_B = 1$ (`sec:background` §3.1.1). -/
theorem vaeLoss_one_eq [MeasurableSpace X] [MeasurableSpace Z]
    (μX : Measure X) (μZ : Measure Z)
    (pX : X → ℝ) (pZ : Z → ℝ) (qZGivenX : X → Z → ℝ) (pXGivenZ : Z → X → ℝ) :
    vaeLoss μX μZ pX pZ qZGivenX pXGivenZ 1 =
      (∫ x, pX x * densityKLDiv μZ (qZGivenX x) pZ ∂μX) -
        ∫ x, ∫ z, encoderJoint pX qZGivenX (x, z) * Real.log (pXGivenZ z x) ∂μZ ∂μX := by
  rw [vaeLoss_def, one_mul]

/-- **BIB-AE decomposition relative to $\beta$-VAE**: `bibaeLoss` differs from `vaeLoss` by the
marginal latent KLD and weighted reconstructed data KLD terms. -/
theorem bibaeLoss_eq_vaeLoss_sub_add [MeasurableSpace X] [MeasurableSpace Z]
    {μX : Measure X} {μZ : Measure Z} [SFinite μX] [SFinite μZ]
    {pX : X → ℝ} {pZ : Z → ℝ} {qZGivenX : X → Z → ℝ} {pXGivenZ : Z → X → ℝ} (lambdaB : ℝ)
    (hsupp_qTilde : ∀ x z, encoderJoint pX qZGivenX (x, z) ≠ 0 →
      encoderLatentMarginal μX pX qZGivenX z ≠ 0)
    (hsupp_pZ : ∀ x z, encoderJoint pX qZGivenX (x, z) ≠ 0 → pZ z ≠ 0)
    (hint₁ : Integrable (fun xz : X × Z ↦
      pX xz.1 * (qZGivenX xz.1 xz.2 * Real.log (qZGivenX xz.1 xz.2 / pZ xz.2))) (μX.prod μZ))
    (hint₂ : Integrable (fun xz : X × Z ↦ encoderJoint pX qZGivenX xz *
      Real.log (encoderLatentMarginal μX pX qZGivenX xz.2 / pZ xz.2)) (μX.prod μZ)) :
    bibaeLoss μX μZ pX qZGivenX pXGivenZ lambdaB =
      vaeLoss μX μZ pX pZ qZGivenX pXGivenZ lambdaB -
        densityKLDiv μZ (encoderLatentMarginal μX pX qZGivenX) pZ +
        lambdaB * densityKLDiv μX pX (decoderReconMarginal μX μZ pX qZGivenX pXGivenZ) := by
  rw [bibaeLoss_eq_expanded lambdaB hsupp_qTilde hsupp_pZ hint₁ hint₂, vaeLoss_def]
  ring

/-- **Weighted BIB-AE objective** (`eq:loss_bibae_expanded`, `sec:background` §3.1): parametric
term-switching extension of `bibaeLoss` with explicit weights `(w₁, w₂, w₃, w₄)` for turning
individual loss terms on or off. -/
@[expose] noncomputable def weightedBibaeLoss [MeasurableSpace X] [MeasurableSpace Z]
    (μX : Measure X) (μZ : Measure Z)
    (pX : X → ℝ) (pZ : Z → ℝ) (qZGivenX : X → Z → ℝ) (pXGivenZ : Z → X → ℝ)
    (w₁ w₂ w₃ w₄ : ℝ) : ℝ :=
  w₁ * (∫ x, pX x * densityKLDiv μZ (qZGivenX x) pZ ∂μX) -
    w₂ * densityKLDiv μZ (encoderLatentMarginal μX pX qZGivenX) pZ -
    w₃ * (∫ x, ∫ z, encoderJoint pX qZGivenX (x, z) * Real.log (pXGivenZ z x) ∂μZ ∂μX) +
    w₄ * densityKLDiv μX pX (decoderReconMarginal μX μZ pX qZGivenX pXGivenZ)

/-- Definitional unfolding of `weightedBibaeLoss`. -/
theorem weightedBibaeLoss_def [MeasurableSpace X] [MeasurableSpace Z]
    (μX : Measure X) (μZ : Measure Z)
    (pX : X → ℝ) (pZ : Z → ℝ) (qZGivenX : X → Z → ℝ) (pXGivenZ : Z → X → ℝ)
    (w₁ w₂ w₃ w₄ : ℝ) :
    weightedBibaeLoss μX μZ pX pZ qZGivenX pXGivenZ w₁ w₂ w₃ w₄ =
      w₁ * (∫ x, pX x * densityKLDiv μZ (qZGivenX x) pZ ∂μX) -
        w₂ * densityKLDiv μZ (encoderLatentMarginal μX pX qZGivenX) pZ -
        w₃ * (∫ x, ∫ z, encoderJoint pX qZGivenX (x, z) * Real.log (pXGivenZ z x) ∂μZ ∂μX) +
        w₄ * densityKLDiv μX pX (decoderReconMarginal μX μZ pX qZGivenX pXGivenZ) :=
  rfl

/-- At weights `(1, 1, λ_B, λ_B)`, `weightedBibaeLoss` recovers `bibaeLoss`. -/
theorem weightedBibaeLoss_eq_bibaeLoss [MeasurableSpace X] [MeasurableSpace Z]
    {μX : Measure X} {μZ : Measure Z} [SFinite μX] [SFinite μZ]
    {pX : X → ℝ} {pZ : Z → ℝ} {qZGivenX : X → Z → ℝ} {pXGivenZ : Z → X → ℝ} (lambdaB : ℝ)
    (hsupp_qTilde : ∀ x z, encoderJoint pX qZGivenX (x, z) ≠ 0 →
      encoderLatentMarginal μX pX qZGivenX z ≠ 0)
    (hsupp_pZ : ∀ x z, encoderJoint pX qZGivenX (x, z) ≠ 0 → pZ z ≠ 0)
    (hint₁ : Integrable (fun xz : X × Z ↦
      pX xz.1 * (qZGivenX xz.1 xz.2 * Real.log (qZGivenX xz.1 xz.2 / pZ xz.2))) (μX.prod μZ))
    (hint₂ : Integrable (fun xz : X × Z ↦ encoderJoint pX qZGivenX xz *
      Real.log (encoderLatentMarginal μX pX qZGivenX xz.2 / pZ xz.2)) (μX.prod μZ)) :
    weightedBibaeLoss μX μZ pX pZ qZGivenX pXGivenZ 1 1 lambdaB lambdaB =
      bibaeLoss μX μZ pX qZGivenX pXGivenZ lambdaB := by
  rw [weightedBibaeLoss_def, one_mul, one_mul,
    bibaeLoss_eq_expanded lambdaB hsupp_qTilde hsupp_pZ hint₁ hint₂]

/-- **Restriction of `weightedBibaeLoss` to $\beta$-VAE / VAE** (`eq:loss_vae`): keeping only the
first and third terms (`w₁ = 1, w₂ = 0, w₃ = λ_B, w₄ = 0`) recovers `vaeLoss`. -/
theorem weightedBibaeLoss_restrict_vae [MeasurableSpace X] [MeasurableSpace Z]
    (μX : Measure X) (μZ : Measure Z)
    (pX : X → ℝ) (pZ : Z → ℝ) (qZGivenX : X → Z → ℝ) (pXGivenZ : Z → X → ℝ) (lambdaB : ℝ) :
    weightedBibaeLoss μX μZ pX pZ qZGivenX pXGivenZ 1 0 lambdaB 0 =
      vaeLoss μX μZ pX pZ qZGivenX pXGivenZ lambdaB := by
  rw [weightedBibaeLoss_def, vaeLoss_def]
  ring

/-- **InfoVAE loss** (`eq:infovae`):
$$\mathcal{L}^{\mathrm{InfoVAE}}(\phi,\theta) = \mathbb{E}_{p(\mathbf{x})}\left[
D_{\mathrm{KL}}(q_\phi(\mathbf{z}\mid\mathbf{x})\Vert p(\mathbf{z}))\right] -
(1-\lambda_B\lambda_{\mathrm{Info}})
D_{\mathrm{KL}}(\tilde{q}_\phi(\mathbf{z})\Vert p(\mathbf{z})) -
\lambda_B\,\mathbb{E}_{q_\phi(\mathbf{x},\mathbf{z})}[\log p_\theta(\mathbf{x}\mid\mathbf{z})].$$ -/
@[expose] noncomputable def infovaeLoss [MeasurableSpace X] [MeasurableSpace Z]
    (μX : Measure X) (μZ : Measure Z)
    (pX : X → ℝ) (pZ : Z → ℝ) (qZGivenX : X → Z → ℝ) (pXGivenZ : Z → X → ℝ)
    (lambdaB lambdaInfo : ℝ) : ℝ :=
  (∫ x, pX x * densityKLDiv μZ (qZGivenX x) pZ ∂μX) -
    (1 - lambdaB * lambdaInfo) * densityKLDiv μZ (encoderLatentMarginal μX pX qZGivenX) pZ -
    lambdaB * (∫ x, ∫ z, encoderJoint pX qZGivenX (x, z) * Real.log (pXGivenZ z x) ∂μZ ∂μX)

/-- Definitional unfolding of `infovaeLoss`. -/
theorem infovaeLoss_def [MeasurableSpace X] [MeasurableSpace Z]
    (μX : Measure X) (μZ : Measure Z)
    (pX : X → ℝ) (pZ : Z → ℝ) (qZGivenX : X → Z → ℝ) (pXGivenZ : Z → X → ℝ)
    (lambdaB lambdaInfo : ℝ) :
    infovaeLoss μX μZ pX pZ qZGivenX pXGivenZ lambdaB lambdaInfo =
      (∫ x, pX x * densityKLDiv μZ (qZGivenX x) pZ ∂μX) -
        (1 - lambdaB * lambdaInfo) * densityKLDiv μZ (encoderLatentMarginal μX pX qZGivenX) pZ -
        lambdaB * (∫ x, ∫ z, encoderJoint pX qZGivenX (x, z) * Real.log (pXGivenZ z x) ∂μZ ∂μX) :=
  rfl

/-- **InfoVAE as $\beta$-VAE minus weighted latent marginal KLD** (`eq:infovae`):
$\mathcal{L}^{\mathrm{InfoVAE}}(\phi,\theta) = \mathcal{L}^{\mathrm{VAE}}(\phi,\theta) -
(1-\lambda_B\lambda_{\mathrm{Info}}) D_{\mathrm{KL}}(\tilde{q}_\phi(\mathbf{z})\Vert
p(\mathbf{z}))$. -/
theorem infovaeLoss_eq_vaeLoss_sub [MeasurableSpace X] [MeasurableSpace Z]
    (μX : Measure X) (μZ : Measure Z)
    (pX : X → ℝ) (pZ : Z → ℝ) (qZGivenX : X → Z → ℝ) (pXGivenZ : Z → X → ℝ)
    (lambdaB lambdaInfo : ℝ) :
    infovaeLoss μX μZ pX pZ qZGivenX pXGivenZ lambdaB lambdaInfo =
      vaeLoss μX μZ pX pZ qZGivenX pXGivenZ lambdaB -
        (1 - lambdaB * lambdaInfo) * densityKLDiv μZ (encoderLatentMarginal μX pX qZGivenX) pZ := by
  rw [infovaeLoss_def, vaeLoss_def]
  ring

/-- Standard VAE recovery from InfoVAE at $\lambda_B = \lambda_{\mathrm{Info}} = 1$. -/
theorem infovaeLoss_one_one_eq [MeasurableSpace X] [MeasurableSpace Z]
    (μX : Measure X) (μZ : Measure Z)
    (pX : X → ℝ) (pZ : Z → ℝ) (qZGivenX : X → Z → ℝ) (pXGivenZ : Z → X → ℝ) :
    infovaeLoss μX μZ pX pZ qZGivenX pXGivenZ 1 1 =
      vaeLoss μX μZ pX pZ qZGivenX pXGivenZ 1 := by
  rw [infovaeLoss_eq_vaeLoss_sub]
  ring

/-- **Zhao et al. reparametrisation of InfoVAE** (`sec:background` §3.1.1): setting
$\lambda_B = (1-\alpha)^{-1}$ and $\lambda_{\mathrm{Info}} = \lambda$ for $\alpha \ne 1$. -/
theorem infovaeLoss_reparam_zhao [MeasurableSpace X] [MeasurableSpace Z]
    (μX : Measure X) (μZ : Measure Z)
    (pX : X → ℝ) (pZ : Z → ℝ) (qZGivenX : X → Z → ℝ) (pXGivenZ : Z → X → ℝ)
    {α lambda : ℝ} (hα : α ≠ 1) :
    infovaeLoss μX μZ pX pZ qZGivenX pXGivenZ (1 - α)⁻¹ lambda =
      (∫ x, pX x * densityKLDiv μZ (qZGivenX x) pZ ∂μX) -
        ((1 - α - lambda) / (1 - α)) *
          densityKLDiv μZ (encoderLatentMarginal μX pX qZGivenX) pZ -
        (1 - α)⁻¹ *
          (∫ x, ∫ z, encoderJoint pX qZGivenX (x, z) * Real.log (pXGivenZ z x) ∂μZ ∂μX) := by
  have hne : (1 : ℝ) - α ≠ 0 := sub_ne_zero.mpr (Ne.symm hα)
  rw [infovaeLoss_def]
  field_simp [hne]

/-- **GAN objective in BIB-AE notation** (`eq:loss_gan_convoluted`):
$\mathcal{L}^{\mathrm{GAN}}(\theta) = D_{\mathrm{KL}}(p(\mathbf{x})\Vert
\hat{p}_\theta(\mathbf{x}))$. -/
@[expose] noncomputable def ganBibaeLoss [MeasurableSpace X] [MeasurableSpace Z]
    (μX : Measure X) (μZ : Measure Z)
    (pX : X → ℝ) (qZGivenX : X → Z → ℝ) (pXGivenZ : Z → X → ℝ) : ℝ :=
  densityKLDiv μX pX (decoderReconMarginal μX μZ pX qZGivenX pXGivenZ)

/-- Definitional unfolding of `ganBibaeLoss`. -/
theorem ganBibaeLoss_def [MeasurableSpace X] [MeasurableSpace Z]
    (μX : Measure X) (μZ : Measure Z)
    (pX : X → ℝ) (qZGivenX : X → Z → ℝ) (pXGivenZ : Z → X → ℝ) :
    ganBibaeLoss μX μZ pX qZGivenX pXGivenZ =
      densityKLDiv μX pX (decoderReconMarginal μX μZ pX qZGivenX pXGivenZ) :=
  rfl

/-- When $\tilde{q}_\phi(\mathbf{z}) = p(\mathbf{z})$, the reconstructed data marginal equals the
synthetic data marginal $\hat{p}_\theta(\mathbf{x}) = \tilde{p}_\theta(\mathbf{x})$
(`sec:background` §3.1.2). -/
theorem decoderReconMarginal_eq_decoderDataMarginal [MeasurableSpace X] [MeasurableSpace Z]
    (μX : Measure X) (μZ : Measure Z)
    (pX : X → ℝ) (pZ : Z → ℝ) (qZGivenX : X → Z → ℝ) (pXGivenZ : Z → X → ℝ)
    (hqT : ∀ z, encoderLatentMarginal μX pX qZGivenX z = pZ z) :
    decoderReconMarginal μX μZ pX qZGivenX pXGivenZ = decoderDataMarginal μZ pZ pXGivenZ := by
  ext x
  rw [decoderReconMarginal_apply, decoderDataMarginal_apply]
  congr 1 with z
  rw [hqT z, mul_comm]

/-- **GAN loss reduction under exact encoder marginal** (`sec:background` §3.1.2): when
$\tilde{q}_\phi(\mathbf{z}) = p(\mathbf{z})$, $\hat{p}_\theta = \tilde{p}_\theta$ and
$\mathcal{L}^{\mathrm{GAN}}(\theta) = D_{\mathrm{KL}}(p(\mathbf{x})\Vert
\tilde{p}_\theta(\mathbf{x}))$. -/
theorem ganBibaeLoss_eq_reverse_of_exact_encoder [MeasurableSpace X] [MeasurableSpace Z]
    (μX : Measure X) (μZ : Measure Z)
    (pX : X → ℝ) (pZ : Z → ℝ) (qZGivenX : X → Z → ℝ) (pXGivenZ : Z → X → ℝ)
    (hqT : ∀ z, encoderLatentMarginal μX pX qZGivenX z = pZ z) :
    ganBibaeLoss μX μZ pX qZGivenX pXGivenZ =
      densityKLDiv μX pX (decoderDataMarginal μZ pZ pXGivenZ) := by
  rw [ganBibaeLoss_def,
    decoderReconMarginal_eq_decoderDataMarginal μX μZ pX pZ qZGivenX pXGivenZ hqT]

/-- **Hybrid VAE/GAN loss** (`eq:vaegan`):
$$\mathcal{L}^{\mathrm{VAE/GAN}}(\phi,\theta) = \mathbb{E}_{p(\mathbf{x})}\left[
D_{\mathrm{KL}}(q_\phi(\mathbf{z}\mid\mathbf{x})\Vert p(\mathbf{z}))\right] -
\lambda_B\,\mathbb{E}_{q_\phi(\mathbf{x},\mathbf{z})}[\log p_\theta(\mathbf{x}\mid\mathbf{z})] +
\lambda_B\,D_{\mathrm{KL}}(p(\mathbf{x})\Vert\hat{p}_\theta(\mathbf{x})).$$ -/
@[expose] noncomputable def vaeganLoss [MeasurableSpace X] [MeasurableSpace Z]
    (μX : Measure X) (μZ : Measure Z)
    (pX : X → ℝ) (pZ : Z → ℝ) (qZGivenX : X → Z → ℝ) (pXGivenZ : Z → X → ℝ)
    (lambdaB : ℝ) : ℝ :=
  (∫ x, pX x * densityKLDiv μZ (qZGivenX x) pZ ∂μX) -
    lambdaB * (∫ x, ∫ z, encoderJoint pX qZGivenX (x, z) * Real.log (pXGivenZ z x) ∂μZ ∂μX) +
    lambdaB * densityKLDiv μX pX (decoderReconMarginal μX μZ pX qZGivenX pXGivenZ)

/-- Definitional unfolding of `vaeganLoss`. -/
theorem vaeganLoss_def [MeasurableSpace X] [MeasurableSpace Z]
    (μX : Measure X) (μZ : Measure Z)
    (pX : X → ℝ) (pZ : Z → ℝ) (qZGivenX : X → Z → ℝ) (pXGivenZ : Z → X → ℝ)
    (lambdaB : ℝ) :
    vaeganLoss μX μZ pX pZ qZGivenX pXGivenZ lambdaB =
      (∫ x, pX x * densityKLDiv μZ (qZGivenX x) pZ ∂μX) -
        lambdaB * (∫ x, ∫ z, encoderJoint pX qZGivenX (x, z) * Real.log (pXGivenZ z x) ∂μZ ∂μX) +
        lambdaB * densityKLDiv μX pX (decoderReconMarginal μX μZ pX qZGivenX pXGivenZ) :=
  rfl

/-- **BIB-AE decomposition relative to VAE/GAN**: `bibaeLoss` equals `vaeganLoss` minus
$D_{\mathrm{KL}}(\tilde{q}_\phi(\mathbf{z})\Vert p(\mathbf{z}))$. -/
theorem bibaeLoss_eq_vaeganLoss_sub [MeasurableSpace X] [MeasurableSpace Z]
    {μX : Measure X} {μZ : Measure Z} [SFinite μX] [SFinite μZ]
    {pX : X → ℝ} {pZ : Z → ℝ} {qZGivenX : X → Z → ℝ} {pXGivenZ : Z → X → ℝ} (lambdaB : ℝ)
    (hsupp_qTilde : ∀ x z, encoderJoint pX qZGivenX (x, z) ≠ 0 →
      encoderLatentMarginal μX pX qZGivenX z ≠ 0)
    (hsupp_pZ : ∀ x z, encoderJoint pX qZGivenX (x, z) ≠ 0 → pZ z ≠ 0)
    (hint₁ : Integrable (fun xz : X × Z ↦
      pX xz.1 * (qZGivenX xz.1 xz.2 * Real.log (qZGivenX xz.1 xz.2 / pZ xz.2))) (μX.prod μZ))
    (hint₂ : Integrable (fun xz : X × Z ↦ encoderJoint pX qZGivenX xz *
      Real.log (encoderLatentMarginal μX pX qZGivenX xz.2 / pZ xz.2)) (μX.prod μZ)) :
    bibaeLoss μX μZ pX qZGivenX pXGivenZ lambdaB =
      vaeganLoss μX μZ pX pZ qZGivenX pXGivenZ lambdaB -
        densityKLDiv μZ (encoderLatentMarginal μX pX qZGivenX) pZ := by
  rw [bibaeLoss_eq_expanded lambdaB hsupp_qTilde hsupp_pZ hint₁ hint₂, vaeganLoss_def]
  ring

/-- **Restriction of `weightedBibaeLoss` to InfoVAE** (`eq:infovae`). -/
theorem weightedBibaeLoss_restrict_infovae [MeasurableSpace X] [MeasurableSpace Z]
    (μX : Measure X) (μZ : Measure Z)
    (pX : X → ℝ) (pZ : Z → ℝ) (qZGivenX : X → Z → ℝ) (pXGivenZ : Z → X → ℝ)
    (lambdaB lambdaInfo : ℝ) :
    weightedBibaeLoss μX μZ pX pZ qZGivenX pXGivenZ 1 (1 - lambdaB * lambdaInfo) lambdaB 0 =
      infovaeLoss μX μZ pX pZ qZGivenX pXGivenZ lambdaB lambdaInfo := by
  rw [weightedBibaeLoss_def, infovaeLoss_def]
  ring

/-- **Restriction of `weightedBibaeLoss` to GAN** (`eq:loss_gan_convoluted`): keeping only the
fourth term (`w₁ = w₂ = w₃ = 0, w₄ = 1`) recovers `ganBibaeLoss`. -/
theorem weightedBibaeLoss_restrict_gan [MeasurableSpace X] [MeasurableSpace Z]
    (μX : Measure X) (μZ : Measure Z)
    (pX : X → ℝ) (pZ : Z → ℝ) (qZGivenX : X → Z → ℝ) (pXGivenZ : Z → X → ℝ) :
    weightedBibaeLoss μX μZ pX pZ qZGivenX pXGivenZ 0 0 0 1 =
      ganBibaeLoss μX μZ pX qZGivenX pXGivenZ := by
  rw [weightedBibaeLoss_def, ganBibaeLoss_def]
  ring

/-- **Restriction of `weightedBibaeLoss` to VAE/GAN** (`eq:vaegan`): keeping the first, third, and
fourth terms (`w₁ = 1, w₂ = 0, w₃ = λ_B, w₄ = λ_B`) recovers `vaeganLoss`. -/
theorem weightedBibaeLoss_restrict_vaegan [MeasurableSpace X] [MeasurableSpace Z]
    (μX : Measure X) (μZ : Measure Z)
    (pX : X → ℝ) (pZ : Z → ℝ) (qZGivenX : X → Z → ℝ) (pXGivenZ : Z → X → ℝ) (lambdaB : ℝ) :
    weightedBibaeLoss μX μZ pX pZ qZGivenX pXGivenZ 1 0 lambdaB lambdaB =
      vaeganLoss μX μZ pX pZ qZGivenX pXGivenZ lambdaB := by
  rw [weightedBibaeLoss_def, vaeganLoss_def]
  ring

end Specializations

section CLUB

variable {X S Z : Type*}

/-- Induced joint density between sensitive attribute $\mathbf{S}$ and encoded latent variable
$\tilde{\mathbf{Z}}$ under the Markov chain $\mathbf{S} - \mathbf{X} - \tilde{\mathbf{Z}}$
(`sec:background` §3.1.3):
$q_\phi(\mathbf{s},\mathbf{z}) := \int p(\mathbf{x},\mathbf{s})\,
q_\phi(\mathbf{z}\mid\mathbf{x})\,d\mu_X(\mathbf{x})$. -/
@[expose] noncomputable def sensitiveLatentJoint [MeasurableSpace X]
    (μX : Measure X) (pXS : X × S → ℝ) (qZGivenX : X → Z → ℝ) (sz : S × Z) : ℝ :=
  ∫ x, pXS (x, sz.1) * qZGivenX x sz.2 ∂μX

/-- Evaluation lemma for `sensitiveLatentJoint`. -/
@[simp, grind =]
theorem sensitiveLatentJoint_apply [MeasurableSpace X]
    (μX : Measure X) (pXS : X × S → ℝ) (qZGivenX : X → Z → ℝ) (s : S) (z : Z) :
    sensitiveLatentJoint μX pXS qZGivenX (s, z) = ∫ x, pXS (x, s) * qZGivenX x z ∂μX :=
  rfl

/-- Marginal of `sensitiveLatentJoint` over $\mathbf{Z}$ recovers the sensitive marginal
$p(\mathbf{s})$. -/
theorem sensitiveLatentJoint_marginalS [MeasurableSpace X] [MeasurableSpace Z]
    {μX : Measure X} {μZ : Measure Z} [SFinite μX] [SFinite μZ]
    {pS : S → ℝ} {pXS : X × S → ℝ} {qZGivenX : X → Z → ℝ}
    (hp_margS : ∀ s, ∫ x, pXS (x, s) ∂μX = pS s)
    (hq_norm : ∀ x, ∫ z, qZGivenX x z ∂μZ = 1)
    (hint : ∀ s, Integrable (fun xz : X × Z ↦ pXS (xz.1, s) * qZGivenX xz.1 xz.2)
      (μX.prod μZ)) (s : S) :
    ∫ z, sensitiveLatentJoint μX pXS qZGivenX (s, z) ∂μZ = pS s := by
  simp only [sensitiveLatentJoint_apply]
  rw [← integral_prod_symm _ (hint s), integral_prod _ (hint s)]
  have hpt : (fun x ↦ ∫ z, pXS (x, s) * qZGivenX x z ∂μZ) = fun x ↦ pXS (x, s) := by
    ext x
    rw [integral_const_mul, hq_norm x, mul_one]
  rw [hpt, hp_margS s]

/-- Marginal of `sensitiveLatentJoint` over $\mathbf{S}$ recovers $\tilde{q}_\phi(\mathbf{z})$. -/
theorem sensitiveLatentJoint_marginalZ [MeasurableSpace X] [MeasurableSpace S]
    {μX : Measure X} {μS : Measure S} [SFinite μX] [SFinite μS]
    {pX : X → ℝ} {pXS : X × S → ℝ} {qZGivenX : X → Z → ℝ}
    (hp_margX : ∀ x, ∫ s, pXS (x, s) ∂μS = pX x)
    (hint : ∀ z, Integrable (fun xs : X × S ↦ pXS xs * qZGivenX xs.1 z) (μX.prod μS)) (z : Z) :
    ∫ s, sensitiveLatentJoint μX pXS qZGivenX (s, z) ∂μS =
      encoderLatentMarginal μX pX qZGivenX z := by
  simp only [sensitiveLatentJoint_apply, encoderLatentMarginal_apply]
  rw [← integral_prod_symm _ (hint z), integral_prod _ (hint z)]
  have hpt : (fun x ↦ ∫ s, pXS (x, s) * qZGivenX x z ∂μS) = fun x ↦ qZGivenX x z * pX x := by
    ext x
    rw [integral_mul_const, hp_margX x, mul_comm]
  rw [hpt]

/-- Evolving mutual information $I_\phi(\mathbf{S};\tilde{\mathbf{Z}})$ between the sensitive
attribute $\mathbf{S}$ and the encoded latent representation $\tilde{\mathbf{Z}}$ (`eq:club`). -/
@[expose] noncomputable def evolvingMutualInfoSensitive [MeasurableSpace X] [MeasurableSpace S]
    [MeasurableSpace Z] (μX : Measure X) (μS : Measure S) (μZ : Measure Z)
    (pX : X → ℝ) (pS : S → ℝ) (pXS : X × S → ℝ) (qZGivenX : X → Z → ℝ) : ℝ :=
  densityMutualInfo μS μZ (sensitiveLatentJoint μX pXS qZGivenX) pS
    (encoderLatentMarginal μX pX qZGivenX)

/-- Definitional unfolding of `evolvingMutualInfoSensitive`. -/
theorem evolvingMutualInfoSensitive_def [MeasurableSpace X] [MeasurableSpace S] [MeasurableSpace Z]
    (μX : Measure X) (μS : Measure S) (μZ : Measure Z)
    (pX : X → ℝ) (pS : S → ℝ) (pXS : X × S → ℝ) (qZGivenX : X → Z → ℝ) :
    evolvingMutualInfoSensitive μX μS μZ pX pS pXS qZGivenX =
      densityMutualInfo μS μZ (sensitiveLatentJoint μX pXS qZGivenX) pS
        (encoderLatentMarginal μX pX qZGivenX) :=
  rfl

/-- Contrastive log-ratio upper bound functional
$\mathcal{I}_{\phi,\theta_s}^{\mathrm{s}}(\mathbf{S};\tilde{\mathbf{Z}}) =
\mathbb{E}_{q_\phi(\mathbf{s},\mathbf{z})}[\log q_{\theta_s}(\mathbf{s}\mid\mathbf{z})] -
\mathbb{E}_{p(\mathbf{s})\tilde{q}_\phi(\mathbf{z})}[\log q_{\theta_s}(\mathbf{s}\mid\mathbf{z})]$
for a sensitive-attribute attacker conditional $q_{\theta_s}(\mathbf{s}\mid\mathbf{z})$
(`eq:club`, Razeghi et al. 2023). -/
@[expose] noncomputable def clubSensitiveInfoBound [MeasurableSpace X] [MeasurableSpace S]
    [MeasurableSpace Z] (μX : Measure X) (μS : Measure S) (μZ : Measure Z)
    (pX : X → ℝ) (pS : S → ℝ) (pXS : X × S → ℝ)
    (qZGivenX : X → Z → ℝ) (qSGivenZ : Z → S → ℝ) : ℝ :=
  (∫ sz, sensitiveLatentJoint μX pXS qZGivenX sz *
      Real.log (qSGivenZ sz.2 sz.1) ∂(μS.prod μZ)) -
    ∫ sz, (pS sz.1 * encoderLatentMarginal μX pX qZGivenX sz.2) *
      Real.log (qSGivenZ sz.2 sz.1) ∂(μS.prod μZ)

/-- Definitional unfolding of `clubSensitiveInfoBound`. -/
theorem clubSensitiveInfoBound_def [MeasurableSpace X] [MeasurableSpace S] [MeasurableSpace Z]
    (μX : Measure X) (μS : Measure S) (μZ : Measure Z)
    (pX : X → ℝ) (pS : S → ℝ) (pXS : X × S → ℝ)
    (qZGivenX : X → Z → ℝ) (qSGivenZ : Z → S → ℝ) :
    clubSensitiveInfoBound μX μS μZ pX pS pXS qZGivenX qSGivenZ =
      (∫ sz, sensitiveLatentJoint μX pXS qZGivenX sz *
          Real.log (qSGivenZ sz.2 sz.1) ∂(μS.prod μZ)) -
        ∫ sz, (pS sz.1 * encoderLatentMarginal μX pX qZGivenX sz.2) *
          Real.log (qSGivenZ sz.2 sz.1) ∂(μS.prod μZ) :=
  rfl

/-- **Exact CLUB variational gap identity**:
$$\mathcal{I}_{\phi,\theta_s}^{\mathrm{s}}(\mathbf{S};\tilde{\mathbf{Z}}) -
I_\phi(\mathbf{S};\tilde{\mathbf{Z}}) =
D_{\mathrm{KL}}\!\left(p(\mathbf{s})\tilde{q}_\phi(\mathbf{z}) \;\middle\Vert\;
q_{\theta_s}(\mathbf{s}\mid\mathbf{z})\tilde{q}_\phi(\mathbf{z})\right) -
D_{\mathrm{KL}}\!\left(q_\phi(\mathbf{s},\mathbf{z}) \;\middle\Vert\;
q_{\theta_s}(\mathbf{s}\mid\mathbf{z})\tilde{q}_\phi(\mathbf{z})\right).$$ -/
theorem clubSensitiveInfoBound_sub_evolvingMutualInfoSensitive_eq_sub_klDiv
    [MeasurableSpace X] [MeasurableSpace S] [MeasurableSpace Z]
    {μX : Measure X} {μS : Measure S} {μZ : Measure Z} [SFinite μS] [SFinite μZ]
    {pX : X → ℝ} {pS : S → ℝ} {pXS : X × S → ℝ}
    {qZGivenX : X → Z → ℝ} {qSGivenZ : Z → S → ℝ}
    (hmargS : ∀ s, ∫ z, sensitiveLatentJoint μX pXS qZGivenX (s, z) ∂μZ = pS s)
    (hqTil_one : ∫ z, encoderLatentMarginal μX pX qZGivenX z ∂μZ = 1)
    (hsupp_marg : ∀ sz, sensitiveLatentJoint μX pXS qZGivenX sz ≠ 0 →
      pS sz.1 * encoderLatentMarginal μX pX qZGivenX sz.2 ≠ 0)
    (hsupp_att_joint : ∀ sz, sensitiveLatentJoint μX pXS qZGivenX sz ≠ 0 →
      qSGivenZ sz.2 sz.1 * encoderLatentMarginal μX pX qZGivenX sz.2 ≠ 0)
    (hsupp_att_prod : ∀ sz : S × Z, pS sz.1 * encoderLatentMarginal μX pX qZGivenX sz.2 ≠ 0 →
      qSGivenZ sz.2 sz.1 * encoderLatentMarginal μX pX qZGivenX sz.2 ≠ 0)
    (hint_qSZ_log_qSZ : Integrable (fun sz ↦
      sensitiveLatentJoint μX pXS qZGivenX sz *
        Real.log (sensitiveLatentJoint μX pXS qZGivenX sz)) (μS.prod μZ))
    (hint_qSZ_log_pS : Integrable (fun sz ↦
      sensitiveLatentJoint μX pXS qZGivenX sz * Real.log (pS sz.1)) (μS.prod μZ))
    (hint_qSZ_log_qTil : Integrable (fun sz ↦
      sensitiveLatentJoint μX pXS qZGivenX sz *
        Real.log (encoderLatentMarginal μX pX qZGivenX sz.2)) (μS.prod μZ))
    (hint_qSZ_log_att : Integrable (fun sz ↦
      sensitiveLatentJoint μX pXS qZGivenX sz * Real.log (qSGivenZ sz.2 sz.1)) (μS.prod μZ))
    (hint_prod_log_pS : Integrable (fun sz ↦
      (pS sz.1 * encoderLatentMarginal μX pX qZGivenX sz.2) * Real.log (pS sz.1)) (μS.prod μZ))
    (hint_prod_log_att : Integrable (fun sz ↦
      (pS sz.1 * encoderLatentMarginal μX pX qZGivenX sz.2) *
        Real.log (qSGivenZ sz.2 sz.1)) (μS.prod μZ)) :
    clubSensitiveInfoBound μX μS μZ pX pS pXS qZGivenX qSGivenZ -
        evolvingMutualInfoSensitive μX μS μZ pX pS pXS qZGivenX =
      densityKLDiv (μS.prod μZ)
          (fun sz ↦ pS sz.1 * encoderLatentMarginal μX pX qZGivenX sz.2)
          (fun sz ↦ qSGivenZ sz.2 sz.1 * encoderLatentMarginal μX pX qZGivenX sz.2) -
        densityKLDiv (μS.prod μZ) (sensitiveLatentJoint μX pXS qZGivenX)
          (fun sz ↦ qSGivenZ sz.2 sz.1 * encoderLatentMarginal μX pX qZGivenX sz.2) := by
  let qSZ := sensitiveLatentJoint μX pXS qZGivenX
  let qTil := encoderLatentMarginal μX pX qZGivenX
  have hpt_mi : (fun sz : S × Z ↦ qSZ sz * Real.log (qSZ sz / (pS sz.1 * qTil sz.2))) =
      fun sz ↦ (qSZ sz * Real.log (qSZ sz) - qSZ sz * Real.log (pS sz.1)) -
        qSZ sz * Real.log (qTil sz.2) := by
    ext sz
    by_cases h0 : qSZ sz = 0
    · simp [h0]
    · have hm := hsupp_marg sz h0
      obtain ⟨hpS, hqT⟩ := mul_ne_zero_iff.mp hm
      rw [Real.log_div h0 hm, Real.log_mul hpS hqT]
      ring
  have hpt_prod : (fun sz : S × Z ↦ (pS sz.1 * qTil sz.2) *
      Real.log ((pS sz.1 * qTil sz.2) / (qSGivenZ sz.2 sz.1 * qTil sz.2))) =
      fun sz ↦ (pS sz.1 * qTil sz.2) * Real.log (pS sz.1) -
        (pS sz.1 * qTil sz.2) * Real.log (qSGivenZ sz.2 sz.1) := by
    ext sz
    by_cases h0 : pS sz.1 * qTil sz.2 = 0
    · simp [h0]
    · obtain ⟨hpS, hqT⟩ := mul_ne_zero_iff.mp h0
      obtain ⟨hqS, _⟩ := mul_ne_zero_iff.mp (hsupp_att_prod sz h0)
      have hdiv : (pS sz.1 * qTil sz.2) / (qSGivenZ sz.2 sz.1 * qTil sz.2) =
          pS sz.1 / qSGivenZ sz.2 sz.1 := by
        field_simp [hqT, hqS]
      rw [hdiv, Real.log_div hpS hqS, mul_sub]
  have hpt_joint : (fun sz : S × Z ↦
      qSZ sz * Real.log (qSZ sz / (qSGivenZ sz.2 sz.1 * qTil sz.2))) =
      fun sz ↦ (qSZ sz * Real.log (qSZ sz) - qSZ sz * Real.log (qSGivenZ sz.2 sz.1)) -
        qSZ sz * Real.log (qTil sz.2) := by
    ext sz
    by_cases h0 : qSZ sz = 0
    · simp [h0]
    · have ha := hsupp_att_joint sz h0
      obtain ⟨hqS, hqT⟩ := mul_ne_zero_iff.mp ha
      rw [Real.log_div h0 ha, Real.log_mul hqS hqT]
      ring
  have hfub_pS : (∫ sz, qSZ sz * Real.log (pS sz.1) ∂(μS.prod μZ)) =
      ∫ sz, (pS sz.1 * qTil sz.2) * Real.log (pS sz.1) ∂(μS.prod μZ) := by
    rw [integral_prod _ hint_qSZ_log_pS, integral_prod _ hint_prod_log_pS]
    refine integral_congr_ae (ae_of_all _ fun s ↦ ?_)
    dsimp only
    rw [integral_mul_const, hmargS s]
    have hmul : (fun z ↦ (pS s * qTil z) * Real.log (pS s)) =
        fun z ↦ qTil z * (pS s * Real.log (pS s)) := by
      ext z
      ring
    rw [hmul, integral_mul_const, hqTil_one, one_mul]
  rw [clubSensitiveInfoBound_def, evolvingMutualInfoSensitive_def, densityMutualInfo_def,
    densityKLDiv_def, densityKLDiv_def]
  change (∫ sz, qSZ sz * Real.log (qSGivenZ sz.2 sz.1) ∂(μS.prod μZ)) -
      (∫ sz, (pS sz.1 * qTil sz.2) * Real.log (qSGivenZ sz.2 sz.1) ∂(μS.prod μZ)) -
      (∫ sz, qSZ sz * Real.log (qSZ sz / (pS sz.1 * qTil sz.2)) ∂(μS.prod μZ)) =
    (∫ sz, (pS sz.1 * qTil sz.2) *
        Real.log ((pS sz.1 * qTil sz.2) / (qSGivenZ sz.2 sz.1 * qTil sz.2)) ∂(μS.prod μZ)) -
      ∫ sz, qSZ sz * Real.log (qSZ sz / (qSGivenZ sz.2 sz.1 * qTil sz.2)) ∂(μS.prod μZ)
  dsimp only [qSZ, qTil] at hpt_mi hpt_prod hpt_joint hfub_pS ⊢
  have hi_mi : ∫ sz : S × Z,
      (sensitiveLatentJoint μX pXS qZGivenX sz *
          Real.log (sensitiveLatentJoint μX pXS qZGivenX sz) -
        sensitiveLatentJoint μX pXS qZGivenX sz * Real.log (pS sz.1)) -
      sensitiveLatentJoint μX pXS qZGivenX sz *
        Real.log (encoderLatentMarginal μX pX qZGivenX sz.2) ∂(μS.prod μZ) =
      (∫ sz, sensitiveLatentJoint μX pXS qZGivenX sz *
          Real.log (sensitiveLatentJoint μX pXS qZGivenX sz) ∂(μS.prod μZ) -
        ∫ sz, sensitiveLatentJoint μX pXS qZGivenX sz * Real.log (pS sz.1) ∂(μS.prod μZ)) -
        ∫ sz, sensitiveLatentJoint μX pXS qZGivenX sz *
          Real.log (encoderLatentMarginal μX pX qZGivenX sz.2) ∂(μS.prod μZ) := by
    rw [integral_sub (f := fun sz ↦
      sensitiveLatentJoint μX pXS qZGivenX sz *
        Real.log (sensitiveLatentJoint μX pXS qZGivenX sz) -
      sensitiveLatentJoint μX pXS qZGivenX sz * Real.log (pS sz.1))
      (hint_qSZ_log_qSZ.sub hint_qSZ_log_pS) hint_qSZ_log_qTil,
      integral_sub hint_qSZ_log_qSZ hint_qSZ_log_pS]
  have hi_joint : ∫ sz : S × Z,
      (sensitiveLatentJoint μX pXS qZGivenX sz *
          Real.log (sensitiveLatentJoint μX pXS qZGivenX sz) -
        sensitiveLatentJoint μX pXS qZGivenX sz * Real.log (qSGivenZ sz.2 sz.1)) -
      sensitiveLatentJoint μX pXS qZGivenX sz *
        Real.log (encoderLatentMarginal μX pX qZGivenX sz.2) ∂(μS.prod μZ) =
      (∫ sz, sensitiveLatentJoint μX pXS qZGivenX sz *
          Real.log (sensitiveLatentJoint μX pXS qZGivenX sz) ∂(μS.prod μZ) -
        ∫ sz, sensitiveLatentJoint μX pXS qZGivenX sz *
          Real.log (qSGivenZ sz.2 sz.1) ∂(μS.prod μZ)) -
        ∫ sz, sensitiveLatentJoint μX pXS qZGivenX sz *
          Real.log (encoderLatentMarginal μX pX qZGivenX sz.2) ∂(μS.prod μZ) := by
    rw [integral_sub (f := fun sz ↦
      sensitiveLatentJoint μX pXS qZGivenX sz *
        Real.log (sensitiveLatentJoint μX pXS qZGivenX sz) -
      sensitiveLatentJoint μX pXS qZGivenX sz * Real.log (qSGivenZ sz.2 sz.1))
      (hint_qSZ_log_qSZ.sub hint_qSZ_log_att) hint_qSZ_log_qTil,
      integral_sub hint_qSZ_log_qSZ hint_qSZ_log_att]
  rw [hpt_mi, hpt_prod, hpt_joint, hi_mi, hi_joint,
    integral_sub hint_prod_log_pS hint_prod_log_att, hfub_pS]
  ring

/-- **Variational CLUB upper bound** (`eq:club`): whenever the attacker joint divergence satisfies
$D_{\mathrm{KL}}(q_\phi(\mathbf{s},\mathbf{z}) \Vert q_{\theta_s}(\mathbf{s}\mid\mathbf{z})
\tilde{q}_\phi(\mathbf{z})) \le D_{\mathrm{KL}}(p(\mathbf{s})\tilde{q}_\phi(\mathbf{z}) \Vert
q_{\theta_s}(\mathbf{s}\mid\mathbf{z})\tilde{q}_\phi(\mathbf{z}))$,
$\mathcal{I}_{\phi,\theta_s}^{\mathrm{s}}(\mathbf{S};\tilde{\mathbf{Z}})$ upper-bounds
$I_\phi(\mathbf{S};\tilde{\mathbf{Z}})$. -/
theorem evolvingMutualInfoSensitive_le_clubSensitiveInfoBound
    [MeasurableSpace X] [MeasurableSpace S] [MeasurableSpace Z]
    {μX : Measure X} {μS : Measure S} {μZ : Measure Z} [SFinite μS] [SFinite μZ]
    {pX : X → ℝ} {pS : S → ℝ} {pXS : X × S → ℝ}
    {qZGivenX : X → Z → ℝ} {qSGivenZ : Z → S → ℝ}
    (hmargS : ∀ s, ∫ z, sensitiveLatentJoint μX pXS qZGivenX (s, z) ∂μZ = pS s)
    (hqTil_one : ∫ z, encoderLatentMarginal μX pX qZGivenX z ∂μZ = 1)
    (hsupp_marg : ∀ sz, sensitiveLatentJoint μX pXS qZGivenX sz ≠ 0 →
      pS sz.1 * encoderLatentMarginal μX pX qZGivenX sz.2 ≠ 0)
    (hsupp_att_joint : ∀ sz, sensitiveLatentJoint μX pXS qZGivenX sz ≠ 0 →
      qSGivenZ sz.2 sz.1 * encoderLatentMarginal μX pX qZGivenX sz.2 ≠ 0)
    (hsupp_att_prod : ∀ sz : S × Z, pS sz.1 * encoderLatentMarginal μX pX qZGivenX sz.2 ≠ 0 →
      qSGivenZ sz.2 sz.1 * encoderLatentMarginal μX pX qZGivenX sz.2 ≠ 0)
    (hint_qSZ_log_qSZ : Integrable (fun sz ↦
      sensitiveLatentJoint μX pXS qZGivenX sz *
        Real.log (sensitiveLatentJoint μX pXS qZGivenX sz)) (μS.prod μZ))
    (hint_qSZ_log_pS : Integrable (fun sz ↦
      sensitiveLatentJoint μX pXS qZGivenX sz * Real.log (pS sz.1)) (μS.prod μZ))
    (hint_qSZ_log_qTil : Integrable (fun sz ↦
      sensitiveLatentJoint μX pXS qZGivenX sz *
        Real.log (encoderLatentMarginal μX pX qZGivenX sz.2)) (μS.prod μZ))
    (hint_qSZ_log_att : Integrable (fun sz ↦
      sensitiveLatentJoint μX pXS qZGivenX sz * Real.log (qSGivenZ sz.2 sz.1)) (μS.prod μZ))
    (hint_prod_log_pS : Integrable (fun sz ↦
      (pS sz.1 * encoderLatentMarginal μX pX qZGivenX sz.2) * Real.log (pS sz.1)) (μS.prod μZ))
    (hint_prod_log_att : Integrable (fun sz ↦
      (pS sz.1 * encoderLatentMarginal μX pX qZGivenX sz.2) *
        Real.log (qSGivenZ sz.2 sz.1)) (μS.prod μZ))
    (hkld_le : densityKLDiv (μS.prod μZ) (sensitiveLatentJoint μX pXS qZGivenX)
        (fun sz ↦ qSGivenZ sz.2 sz.1 * encoderLatentMarginal μX pX qZGivenX sz.2) ≤
      densityKLDiv (μS.prod μZ)
        (fun sz ↦ pS sz.1 * encoderLatentMarginal μX pX qZGivenX sz.2)
        (fun sz ↦ qSGivenZ sz.2 sz.1 * encoderLatentMarginal μX pX qZGivenX sz.2)) :
    evolvingMutualInfoSensitive μX μS μZ pX pS pXS qZGivenX ≤
      clubSensitiveInfoBound μX μS μZ pX pS pXS qZGivenX qSGivenZ := by
  have hgap := clubSensitiveInfoBound_sub_evolvingMutualInfoSensitive_eq_sub_klDiv
    hmargS hqTil_one hsupp_marg hsupp_att_joint hsupp_att_prod
    hint_qSZ_log_qSZ hint_qSZ_log_pS hint_qSZ_log_qTil hint_qSZ_log_att
    hint_prod_log_pS hint_prod_log_att
  linarith

/-- **Unconditional CLUB upper bound for an exact attacker**: when
$q_{\theta_s}(\mathbf{s}\mid\mathbf{z})\tilde{q}_\phi(\mathbf{z}) = q_\phi(\mathbf{s},\mathbf{z})$,
$I_\phi(\mathbf{S};\tilde{\mathbf{Z}}) \le
\mathcal{I}_{\phi,\theta_s}^{\mathrm{s}}(\mathbf{S};\tilde{\mathbf{Z}})$ holds by Gibbs'
inequality with no variational discrepancy assumption. -/
theorem evolvingMutualInfoSensitive_le_clubSensitiveInfoBound_of_exact_attacker
    [MeasurableSpace X] [MeasurableSpace S] [MeasurableSpace Z]
    {μX : Measure X} {μS : Measure S} {μZ : Measure Z} [SFinite μS] [SFinite μZ]
    {pX : X → ℝ} {pS : S → ℝ} {pXS : X × S → ℝ}
    {qZGivenX : X → Z → ℝ} {qSGivenZ : Z → S → ℝ}
    (hpS₀ : ∀ s, 0 ≤ pS s) (hqTil₀ : ∀ z, 0 ≤ encoderLatentMarginal μX pX qZGivenX z)
    (hqSZ₀ : ∀ sz, 0 ≤ sensitiveLatentJoint μX pXS qZGivenX sz)
    (hpS_int : Integrable pS μS)
    (hqTil_int : Integrable (encoderLatentMarginal μX pX qZGivenX) μZ)
    (hqSZ_int : Integrable (sensitiveLatentJoint μX pXS qZGivenX) (μS.prod μZ))
    (hpS_one : ∫ s, pS s ∂μS = 1) (hqTil_one : ∫ z, encoderLatentMarginal μX pX qZGivenX z ∂μZ = 1)
    (hmargS : ∀ s, ∫ z, sensitiveLatentJoint μX pXS qZGivenX (s, z) ∂μZ = pS s)
    (hexact : ∀ s z, qSGivenZ z s * encoderLatentMarginal μX pX qZGivenX z =
      sensitiveLatentJoint μX pXS qZGivenX (s, z))
    (hsupp_marg : ∀ sz, sensitiveLatentJoint μX pXS qZGivenX sz ≠ 0 →
      pS sz.1 * encoderLatentMarginal μX pX qZGivenX sz.2 ≠ 0)
    (hsupp_qSZ : ∀ sz, pS sz.1 * encoderLatentMarginal μX pX qZGivenX sz.2 ≠ 0 →
      sensitiveLatentJoint μX pXS qZGivenX sz ≠ 0)
    (hint_qSZ_log_qSZ : Integrable (fun sz ↦
      sensitiveLatentJoint μX pXS qZGivenX sz *
        Real.log (sensitiveLatentJoint μX pXS qZGivenX sz)) (μS.prod μZ))
    (hint_qSZ_log_pS : Integrable (fun sz ↦
      sensitiveLatentJoint μX pXS qZGivenX sz * Real.log (pS sz.1)) (μS.prod μZ))
    (hint_qSZ_log_qTil : Integrable (fun sz ↦
      sensitiveLatentJoint μX pXS qZGivenX sz *
        Real.log (encoderLatentMarginal μX pX qZGivenX sz.2)) (μS.prod μZ))
    (hint_qSZ_log_att : Integrable (fun sz ↦
      sensitiveLatentJoint μX pXS qZGivenX sz * Real.log (qSGivenZ sz.2 sz.1)) (μS.prod μZ))
    (hint_prod_log_pS : Integrable (fun sz ↦
      (pS sz.1 * encoderLatentMarginal μX pX qZGivenX sz.2) * Real.log (pS sz.1)) (μS.prod μZ))
    (hint_prod_log_att : Integrable (fun sz ↦
      (pS sz.1 * encoderLatentMarginal μX pX qZGivenX sz.2) *
        Real.log (qSGivenZ sz.2 sz.1)) (μS.prod μZ)) :
    evolvingMutualInfoSensitive μX μS μZ pX pS pXS qZGivenX ≤
      clubSensitiveInfoBound μX μS μZ pX pS pXS qZGivenX qSGivenZ := by
  have hatt_eq : (fun sz : S × Z ↦ qSGivenZ sz.2 sz.1 *
      encoderLatentMarginal μX pX qZGivenX sz.2) = sensitiveLatentJoint μX pXS qZGivenX := by
    ext ⟨s, z⟩
    exact hexact s z
  have hqSZ_one : ∫ sz, sensitiveLatentJoint μX pXS qZGivenX sz ∂(μS.prod μZ) = 1 := by
    rw [integral_prod _ hqSZ_int]
    simp_rw [hmargS]
    exact hpS_one
  have hprod_one : ∫ sz : S × Z,
      pS sz.1 * encoderLatentMarginal μX pX qZGivenX sz.2 ∂(μS.prod μZ) = 1 := by
    rw [integral_prod_mul, hpS_one, hqTil_one, mul_one]
  have hlog_prod_int : Integrable (fun sz : S × Z ↦
      (pS sz.1 * encoderLatentMarginal μX pX qZGivenX sz.2) *
        Real.log ((pS sz.1 * encoderLatentMarginal μX pX qZGivenX sz.2) /
          (qSGivenZ sz.2 sz.1 * encoderLatentMarginal μX pX qZGivenX sz.2))) (μS.prod μZ) := by
    have hpt : (fun sz : S × Z ↦ (pS sz.1 * encoderLatentMarginal μX pX qZGivenX sz.2) *
        Real.log ((pS sz.1 * encoderLatentMarginal μX pX qZGivenX sz.2) /
          (qSGivenZ sz.2 sz.1 * encoderLatentMarginal μX pX qZGivenX sz.2))) =
        fun sz ↦ (pS sz.1 * encoderLatentMarginal μX pX qZGivenX sz.2) * Real.log (pS sz.1) -
          (pS sz.1 * encoderLatentMarginal μX pX qZGivenX sz.2) *
            Real.log (qSGivenZ sz.2 sz.1) := by
      ext sz
      by_cases h0 : pS sz.1 * encoderLatentMarginal μX pX qZGivenX sz.2 = 0
      · rw [h0]
        simp only [zero_mul, zero_div, Real.log_zero, mul_zero, sub_self]
      · obtain ⟨hpS, hqT⟩ := mul_ne_zero_iff.mp h0
        have hqSZ_ne := hsupp_qSZ sz h0
        rw [← hatt_eq] at hqSZ_ne
        obtain ⟨hqS, _⟩ := mul_ne_zero_iff.mp hqSZ_ne
        have hdiv : (pS sz.1 * encoderLatentMarginal μX pX qZGivenX sz.2) /
            (qSGivenZ sz.2 sz.1 * encoderLatentMarginal μX pX qZGivenX sz.2) =
            pS sz.1 / qSGivenZ sz.2 sz.1 := by
          field_simp [hqT, hqS]
        rw [hdiv, Real.log_div hpS hqS, mul_sub]
    exact hpt ▸ hint_prod_log_pS.sub hint_prod_log_att
  have hkl_nonneg : 0 ≤ densityKLDiv (μS.prod μZ)
      (fun sz ↦ pS sz.1 * encoderLatentMarginal μX pX qZGivenX sz.2)
      (fun sz ↦ qSGivenZ sz.2 sz.1 * encoderLatentMarginal μX pX qZGivenX sz.2) :=
    densityKLDiv_nonneg_of_support
      (fun sz ↦ mul_nonneg (hpS₀ sz.1) (hqTil₀ sz.2))
      (fun sz ↦ by rw [hexact sz.1 sz.2]; exact hqSZ₀ sz)
      (hpS_int.mul_prod hqTil_int)
      (hatt_eq ▸ hqSZ_int)
      hprod_one (hatt_eq ▸ hqSZ_one)
      (fun sz h0 ↦ by rw [hexact sz.1 sz.2]; exact hsupp_qSZ sz h0)
      hlog_prod_int
  have hkl_zero : densityKLDiv (μS.prod μZ) (sensitiveLatentJoint μX pXS qZGivenX)
      (fun sz ↦ qSGivenZ sz.2 sz.1 * encoderLatentMarginal μX pX qZGivenX sz.2) = 0 := by
    rw [hatt_eq, densityKLDiv_self]
  exact evolvingMutualInfoSensitive_le_clubSensitiveInfoBound
    hmargS hqTil_one hsupp_marg
    (fun sz h0 ↦ by rw [hexact sz.1 sz.2]; exact h0)
    (fun sz h0 ↦ by rw [hexact sz.1 sz.2]; exact hsupp_qSZ sz h0)
    hint_qSZ_log_qSZ hint_qSZ_log_pS hint_qSZ_log_qTil hint_qSZ_log_att
    hint_prod_log_pS hint_prod_log_att (hkl_zero ▸ hkl_nonneg)

/-- **CLUB objective** (`eq:club`):
$\mathcal{L}^{\mathrm{CLUB}}(\phi,\theta,\theta_s) = I_\phi(\mathbf{X};\tilde{\mathbf{Z}}) -
\lambda_B\,\mathcal{I}_{\phi,\theta}^{\mathrm{x}}(\mathbf{X};\tilde{\mathbf{Z}}) +
\lambda_S\,\mathcal{I}_{\phi,\theta_s}^{\mathrm{s}}(\mathbf{S};\tilde{\mathbf{Z}})$. -/
@[expose] noncomputable def clubLoss [MeasurableSpace X] [MeasurableSpace S] [MeasurableSpace Z]
    (μX : Measure X) (μS : Measure S) (μZ : Measure Z)
    (pX : X → ℝ) (pS : S → ℝ) (pXS : X × S → ℝ)
    (qZGivenX : X → Z → ℝ) (pXGivenZ : Z → X → ℝ) (qSGivenZ : Z → S → ℝ)
    (lambdaB lambdaS : ℝ) : ℝ :=
  evolvingMutualInfoEncoder μX μZ pX qZGivenX -
    lambdaB * directDecoderMutualInfoBound μX μZ pX qZGivenX pXGivenZ +
    lambdaS * clubSensitiveInfoBound μX μS μZ pX pS pXS qZGivenX qSGivenZ

/-- Definitional unfolding of `clubLoss`. -/
theorem clubLoss_def [MeasurableSpace X] [MeasurableSpace S] [MeasurableSpace Z]
    (μX : Measure X) (μS : Measure S) (μZ : Measure Z)
    (pX : X → ℝ) (pS : S → ℝ) (pXS : X × S → ℝ)
    (qZGivenX : X → Z → ℝ) (pXGivenZ : Z → X → ℝ) (qSGivenZ : Z → S → ℝ)
    (lambdaB lambdaS : ℝ) :
    clubLoss μX μS μZ pX pS pXS qZGivenX pXGivenZ qSGivenZ lambdaB lambdaS =
      evolvingMutualInfoEncoder μX μZ pX qZGivenX -
        lambdaB * directDecoderMutualInfoBound μX μZ pX qZGivenX pXGivenZ +
        lambdaS * clubSensitiveInfoBound μX μS μZ pX pS pXS qZGivenX qSGivenZ :=
  rfl

/-- **CLUB as BIB-AE plus weighted sensitive-attribute mutual information bound** (`eq:club`):
$\mathcal{L}^{\mathrm{CLUB}}(\phi,\theta,\theta_s) =
\mathcal{L}^{\mathrm{BIB\text{-}AE}}(\phi,\theta) +
\lambda_S\,\mathcal{I}_{\phi,\theta_s}^{\mathrm{s}}(\mathbf{S};\tilde{\mathbf{Z}})$. -/
theorem clubLoss_eq_bibaeLoss_add [MeasurableSpace X] [MeasurableSpace S] [MeasurableSpace Z]
    (μX : Measure X) (μS : Measure S) (μZ : Measure Z)
    (pX : X → ℝ) (pS : S → ℝ) (pXS : X × S → ℝ)
    (qZGivenX : X → Z → ℝ) (pXGivenZ : Z → X → ℝ) (qSGivenZ : Z → S → ℝ)
    (lambdaB lambdaS : ℝ) :
    clubLoss μX μS μZ pX pS pXS qZGivenX pXGivenZ qSGivenZ lambdaB lambdaS =
      bibaeLoss μX μZ pX qZGivenX pXGivenZ lambdaB +
        lambdaS * clubSensitiveInfoBound μX μS μZ pX pS pXS qZGivenX qSGivenZ := by
  rw [clubLoss_def, bibaeLoss_def]

/-- **Privacy-bottleneck lower bound on the CLUB loss** (`eq:club`): for $\lambda_S \ge 0$ and any
attacker satisfying the variational CLUB upper bound,
$\mathcal{L}^{\mathrm{BIB\text{-}AE}}(\phi,\theta) +
\lambda_S\,I_\phi(\mathbf{S};\tilde{\mathbf{Z}}) \le
\mathcal{L}^{\mathrm{CLUB}}(\phi,\theta,\theta_s)$. -/
theorem bibaeLoss_add_evolvingMutualInfoSensitive_le_clubLoss
    [MeasurableSpace X] [MeasurableSpace S] [MeasurableSpace Z]
    {μX : Measure X} {μS : Measure S} {μZ : Measure Z} [SFinite μS] [SFinite μZ]
    {pX : X → ℝ} {pS : S → ℝ} {pXS : X × S → ℝ}
    {qZGivenX : X → Z → ℝ} (pXGivenZ : Z → X → ℝ) {qSGivenZ : Z → S → ℝ}
    (lambdaB : ℝ) {lambdaS : ℝ} (hS : 0 ≤ lambdaS)
    (hmargS : ∀ s, ∫ z, sensitiveLatentJoint μX pXS qZGivenX (s, z) ∂μZ = pS s)
    (hqTil_one : ∫ z, encoderLatentMarginal μX pX qZGivenX z ∂μZ = 1)
    (hsupp_marg : ∀ sz, sensitiveLatentJoint μX pXS qZGivenX sz ≠ 0 →
      pS sz.1 * encoderLatentMarginal μX pX qZGivenX sz.2 ≠ 0)
    (hsupp_att_joint : ∀ sz, sensitiveLatentJoint μX pXS qZGivenX sz ≠ 0 →
      qSGivenZ sz.2 sz.1 * encoderLatentMarginal μX pX qZGivenX sz.2 ≠ 0)
    (hsupp_att_prod : ∀ sz : S × Z, pS sz.1 * encoderLatentMarginal μX pX qZGivenX sz.2 ≠ 0 →
      qSGivenZ sz.2 sz.1 * encoderLatentMarginal μX pX qZGivenX sz.2 ≠ 0)
    (hint_qSZ_log_qSZ : Integrable (fun sz ↦
      sensitiveLatentJoint μX pXS qZGivenX sz *
        Real.log (sensitiveLatentJoint μX pXS qZGivenX sz)) (μS.prod μZ))
    (hint_qSZ_log_pS : Integrable (fun sz ↦
      sensitiveLatentJoint μX pXS qZGivenX sz * Real.log (pS sz.1)) (μS.prod μZ))
    (hint_qSZ_log_qTil : Integrable (fun sz ↦
      sensitiveLatentJoint μX pXS qZGivenX sz *
        Real.log (encoderLatentMarginal μX pX qZGivenX sz.2)) (μS.prod μZ))
    (hint_qSZ_log_att : Integrable (fun sz ↦
      sensitiveLatentJoint μX pXS qZGivenX sz * Real.log (qSGivenZ sz.2 sz.1)) (μS.prod μZ))
    (hint_prod_log_pS : Integrable (fun sz ↦
      (pS sz.1 * encoderLatentMarginal μX pX qZGivenX sz.2) * Real.log (pS sz.1)) (μS.prod μZ))
    (hint_prod_log_att : Integrable (fun sz ↦
      (pS sz.1 * encoderLatentMarginal μX pX qZGivenX sz.2) *
        Real.log (qSGivenZ sz.2 sz.1)) (μS.prod μZ))
    (hkld_le : densityKLDiv (μS.prod μZ) (sensitiveLatentJoint μX pXS qZGivenX)
        (fun sz ↦ qSGivenZ sz.2 sz.1 * encoderLatentMarginal μX pX qZGivenX sz.2) ≤
      densityKLDiv (μS.prod μZ)
        (fun sz ↦ pS sz.1 * encoderLatentMarginal μX pX qZGivenX sz.2)
        (fun sz ↦ qSGivenZ sz.2 sz.1 * encoderLatentMarginal μX pX qZGivenX sz.2)) :
    bibaeLoss μX μZ pX qZGivenX pXGivenZ lambdaB +
        lambdaS * evolvingMutualInfoSensitive μX μS μZ pX pS pXS qZGivenX ≤
      clubLoss μX μS μZ pX pS pXS qZGivenX pXGivenZ qSGivenZ lambdaB lambdaS := by
  have hmi := evolvingMutualInfoSensitive_le_clubSensitiveInfoBound
    hmargS hqTil_one hsupp_marg hsupp_att_joint hsupp_att_prod
    hint_qSZ_log_qSZ hint_qSZ_log_pS hint_qSZ_log_qTil hint_qSZ_log_att
    hint_prod_log_pS hint_prod_log_att hkld_le
  rw [clubLoss_eq_bibaeLoss_add]
  linarith [mul_le_mul_of_nonneg_left hmi hS]

end CLUB

end Papers.arxiv_2311_06527
