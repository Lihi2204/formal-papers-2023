module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tong Wu, Zhiyong Chen, Dazhi He, Liang
   Qian, Yin Xu, Meixia Tao, Wenjun Zhang, "CDDM: Channel Denoising Diffusion Models for
   Wireless Communications", arXiv:2305.09161 (v1), https://arxiv.org/abs/2305.09161. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_09161.ReverseSampling
public import Papers.arxiv_2305_09161.MarkovPosterior
public import PaperLib.InformationTheory.KullbackLeibler.MultivariateGaussian
public import TauCeti.Probability.Distributions.Gaussian.Density

/-!
# Joint Source-Channel Coding (JSCC) + CDDM Semantic Communication System

This module formalizes Section III and Algorithm 3 (`\label{trainCDESC}`) of Tong Wu, Zhiyong
Chen, Dazhi He, Liang Qian, Yin Xu, Meixia Tao, and Wenjun Zhang, *CDDM: Channel Denoising
Diffusion Models for Wireless Communications* (`arXiv:2305.09161v1`), including the variational
autoencoder (VAE) JSCC encoder reparameterization $\mathbf{x} = \boldsymbol{\mu}_\phi +
\boldsymbol{\sigma}_\phi \odot \boldsymbol{\xi}$, the closed-form Kullback–Leibler divergence
regularization penalty $D_{\mathrm{KL}}(p(\mathbf{x} \mid \mathbf{s}) \,\|\,
\mathcal{N}(0, \mathbf{I}_{2k}))$, the three-stage training objectives $L_1(\boldsymbol{\phi},
\boldsymbol{\varphi})$ and $L_3(\boldsymbol{\varphi})$, the end-to-end JSCC + MMSE + CDDM
decoding pipeline, and concrete counterexamples documenting minor formula discrepancies in
`CDESC-v6.tex`.

## Main declarations

* `Papers.arxiv_2305_09161.jsccEncodeReparam` / `jsccConditionalLaw`: VAE JSCC encoder
  reparameterization (`eq. (32)`) and induced Gaussian latent law.
* `Papers.arxiv_2305_09161.map_jsccEncodeReparam_stdGaussian`: pushforward of
  $\boldsymbol{\xi} \sim \mathcal{N}(0, \mathbf{I})$ along `jsccEncodeReparam`.
* `Papers.arxiv_2305_09161.toReal_klDiv_jsccConditionalLaw`: closed-form evaluation of
  $D_{\mathrm{KL}}(\mathcal{N}(\boldsymbol{\mu}, \mathrm{diag}(\boldsymbol{\sigma}^2))
  \,\|\, \mathcal{N}(0, \mathbf{I}))$.
* `Papers.arxiv_2305_09161.stage1SampleLoss` / `stage3SampleLoss`: Stage 1 and Stage 3 sample
  objectives (`eqs. (33)–(34)`).
* `Papers.arxiv_2305_09161.jointJSCCCDDMDecode` / `jointJSCCCDDMDecode_exact_of_exact_denoiser`:
  end-to-end Rayleigh JSCC + MMSE + CDDM pipeline and exact recovery guarantee.
* `Papers.arxiv_2305_09161.trainCDESCStep`: single three-stage training update of Algorithm 3
  (`\label{trainCDESC}`).
* `Papers.arxiv_2305_09161.erratum_eq20_summation_range_counterexample` /
  `erratum_eq21_step_selection_counterexample` /
  `erratum_eq26_zero_posterior_variance_counterexample`: verified counterexamples documenting
  minor source formula discrepancies.

## Source correspondence

* `CDESC-v6.tex`, Section III.A (`eq. (32)`), Section III.B
  (`eqs. (33)–(34)`), Section IV Algorithm 3 (`\label{trainCDESC}`), and Section II.B/C
  (`\label{var-bound}`, `\label{selectm}`, `eq. (26)`).

## Source Discrepancies

* `erratum_eq20_summation_range_counterexample` exhibits the index-range double-counting of `L_0`
  in `\label{var-bound}` (`CDESC-v6.tex:284-286`).
* `erratum_eq21_step_selection_counterexample` exhibits that `2\sigma^2 - (1 - \bar{\alpha}_m) /
  \bar{\alpha}_m` in `\label{selectm}` (`CDESC-v6.tex:290`) is not minimized at
  `\bar{\alpha}_m = (1 + \sigma^2)^{-1}` without an absolute value and factor-of-2 correction.
* `erratum_eq26_zero_posterior_variance_counterexample` exhibits the strictly positive Markov
  Bayes posterior variance `\tilde{\beta}_2 > 0` omitted in `eq. (26)` (`CDESC-v6.tex:349-353`).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory InformationTheory
open scoped NNReal ENNReal BigOperators RealInnerProductSpace

namespace Papers.arxiv_2305_09161

section VariationalJSCC

/-- Variational JSCC encoder reparameterization (`eq. (32)`):
`\mathbf{x} = \mathbf{\mu_\phi} + \mathbf{\sigma_\phi} \odot \mathbf{\xi}`. -/
def jsccEncodeReparam {κ : Type*} (μ σ_vec ξ : EuclideanSpace ℝ κ) : EuclideanSpace ℝ κ :=
  WithLp.toLp 2 (fun i ↦ μ i + σ_vec i * ξ i)

theorem jsccEncodeReparam_def {κ : Type*} (μ σ_vec ξ : EuclideanSpace ℝ κ) :
    jsccEncodeReparam μ σ_vec ξ = WithLp.toLp 2 (fun i ↦ μ i + σ_vec i * ξ i) := by
  dsimp [jsccEncodeReparam]

/-- Conditional Gaussian distribution `p(\mathbf{x} \mid \mathbf{s}) =
\mathcal{N}(\mathbf{\mu_\phi}, \mathrm{diag}(\mathbf{\sigma_\phi}^2))` of the JSCC
encoder output. -/
def jsccConditionalLaw {κ : Type*} [Fintype κ] [DecidableEq κ]
    (μ σ_vec : EuclideanSpace ℝ κ) : Measure (EuclideanSpace ℝ κ) :=
  multivariateGaussian μ (Matrix.diagonal (fun i ↦ σ_vec i ^ 2))

theorem jsccConditionalLaw_def {κ : Type*} [Fintype κ] [DecidableEq κ]
    (μ σ_vec : EuclideanSpace ℝ κ) :
    jsccConditionalLaw μ σ_vec =
      multivariateGaussian μ (Matrix.diagonal (fun i ↦ σ_vec i ^ 2)) := by
  dsimp [jsccConditionalLaw]

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- Pushing forward `\mathbf{\xi} \sim \mathcal{N}(0, \mathbf{I})` along `jsccEncodeReparam`
produces `jsccConditionalLaw`. -/
theorem map_jsccEncodeReparam_stdGaussian (μ σ_vec : EuclideanSpace ℝ κ) :
    (multivariateGaussian 0 (1 : Matrix κ κ ℝ)).map (jsccEncodeReparam μ σ_vec) =
      jsccConditionalLaw μ σ_vec := by
  let D : Matrix κ κ ℝ := Matrix.diagonal (fun i ↦ σ_vec i)
  have hfun : jsccEncodeReparam μ σ_vec = fun ξ ↦ D.toEuclideanLin ξ + μ := by
    ext ξ i
    simp [jsccEncodeReparam, D, Matrix.mulVec, dotProduct, Matrix.diagonal_apply, add_comm]
  rw [hfun, TauCeti.Probability.map_affine_multivariateGaussian _ Matrix.PosSemidef.one]
  simp only [map_zero, zero_add, jsccConditionalLaw]
  congr 1
  simp only [D, Matrix.mul_one, Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal, sq]

/-- Finiteness guard (`klDiv ≠ ⊤`) ensuring `toReal_klDiv_jsccConditionalLaw` and
`stage1SampleLoss` never evaluate a degenerate `⊤.toReal = 0` divergence when all encoder
standard deviations are nonzero. -/
theorem klDiv_jsccConditionalLaw_ne_top (μ σ_vec : EuclideanSpace ℝ κ)
    (hσ : ∀ i, σ_vec i ≠ 0) :
    klDiv (jsccConditionalLaw μ σ_vec)
      (multivariateGaussian 0 (1 : Matrix κ κ ℝ)) ≠ ∞ := by
  have hS₁ : (Matrix.diagonal (fun i ↦ σ_vec i ^ 2)).PosDef := by
    have hS_eq :
        Matrix.diagonal (fun i ↦ σ_vec i ^ 2) =
          Matrix.diagonal (fun i ↦ σ_vec i) * (1 : Matrix κ κ ℝ) *
            Matrix.diagonal (fun i ↦ σ_vec i) := by
      rw [Matrix.mul_one, Matrix.diagonal_mul_diagonal]
      ext i j; simp [Matrix.diagonal_apply, sq]
    rw [hS_eq]
    exact (Matrix.posDef_diagonal_mul_mul_diagonal_iff hσ).mpr Matrix.PosDef.one
  exact klDiv_multivariateGaussian_ne_top hS₁ Matrix.PosDef.one

/-- Closed-form Kullback–Leibler divergence between `p(\mathbf{x} \mid \mathbf{s}) =
\mathcal{N}(\mathbf{\mu}, \mathrm{diag}(\mathbf{\sigma}^2))` and `\mathcal{N}(0, \mathbf{I})`
(`eq. (33)`):
`D_{\mathrm{KL}}(p(\mathbf{x} \mid \mathbf{s}) \,\|\, \mathcal{N}(0, \mathbf{I})) =
\frac{1}{2} \sum_i \left(\mu_i^2 + \sigma_i^2 - 1 - \log(\sigma_i^2)\right)`. -/
theorem toReal_klDiv_jsccConditionalLaw (μ σ_vec : EuclideanSpace ℝ κ)
    (hσ : ∀ i, σ_vec i ≠ 0) :
    (klDiv (jsccConditionalLaw μ σ_vec)
      (multivariateGaussian 0 (1 : Matrix κ κ ℝ))).toReal =
      2⁻¹ * ∑ i, (μ i ^ 2 + σ_vec i ^ 2 - 1 - Real.log (σ_vec i ^ 2)) := by
  have hS₁ : (Matrix.diagonal (fun i ↦ σ_vec i ^ 2)).PosDef := by
    have hS_eq :
        Matrix.diagonal (fun i ↦ σ_vec i ^ 2) =
          Matrix.diagonal (fun i ↦ σ_vec i) * (1 : Matrix κ κ ℝ) *
            Matrix.diagonal (fun i ↦ σ_vec i) := by
      rw [Matrix.mul_one, Matrix.diagonal_mul_diagonal]
      ext i j; simp [Matrix.diagonal_apply, sq]
    rw [hS_eq]
    exact (Matrix.posDef_diagonal_mul_mul_diagonal_iff hσ).mpr Matrix.PosDef.one
  have hS₂ : (1 : Matrix κ κ ℝ).PosDef := Matrix.PosDef.one
  have hdet : (Matrix.diagonal (fun i ↦ σ_vec i ^ 2)).det = ∏ i, σ_vec i ^ 2 :=
    Matrix.det_diagonal
  have hlog :
      Real.log ((1 : Matrix κ κ ℝ).det / (Matrix.diagonal (fun i ↦ σ_vec i ^ 2)).det) =
        -(∑ i, Real.log (σ_vec i ^ 2)) := by
    rw [Matrix.det_one, hdet, one_div, Real.log_inv,
      Real.log_prod fun i _ ↦ (sq_pos_of_ne_zero (hσ i)).ne']
  have htrace :
      ((1 : Matrix κ κ ℝ)⁻¹ * Matrix.diagonal (fun i ↦ σ_vec i ^ 2)).trace =
        ∑ i, σ_vec i ^ 2 := by
    simp [Matrix.trace, Matrix.diag]
  have hinner :
      ⟪(0 : EuclideanSpace ℝ κ) - μ,
        (1 : Matrix κ κ ℝ)⁻¹.toEuclideanLin ((0 : EuclideanSpace ℝ κ) - μ)⟫ =
        ∑ i, μ i ^ 2 := by
    have h1 :
        ⟪(0 : EuclideanSpace ℝ κ) - μ,
          (1 : Matrix κ κ ℝ)⁻¹.toEuclideanLin ((0 : EuclideanSpace ℝ κ) - μ)⟫ =
          ‖μ‖ ^ 2 := by
      simp
    rw [h1, EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [Real.norm_eq_abs, sq_abs]
  rw [jsccConditionalLaw, toReal_klDiv_multivariateGaussian _ _ hS₁ hS₂,
    hlog, htrace, hinner]
  have hcard : (Fintype.card κ : ℝ) = ∑ _i : κ, (1 : ℝ) := by simp
  rw [hcard]
  congr 1
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib]
  ring

end VariationalJSCC

section JointPipelineAndTraining

variable {S ι Φ Ψ Θ : Type*} [Fintype ι] [DecidableEq ι]

/-- Stage 1 sample objective (`eq. (33)`): reconstruction MSE plus `\lambda`-weighted KL
regularization penalty (`\lambda = 5 \times 10^{-5}` in Section IV). -/
def stage1SampleLoss [Norm S] [Sub S]
    (s s_hat : S) (lam : ℝ)
    (μ σ_vec : EuclideanSpace ℝ (ι ⊕ ι)) : ℝ :=
  ‖s - s_hat‖ ^ 2 +
    lam * (klDiv (jsccConditionalLaw μ σ_vec)
      (multivariateGaussian 0 (1 : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ))).toReal

theorem stage1SampleLoss_def [Norm S] [Sub S]
    (s s_hat : S) (lam : ℝ)
    (μ σ_vec : EuclideanSpace ℝ (ι ⊕ ι)) :
    stage1SampleLoss s s_hat lam μ σ_vec =
      ‖s - s_hat‖ ^ 2 +
        lam * (klDiv (jsccConditionalLaw μ σ_vec)
          (multivariateGaussian 0 (1 : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ))).toReal := by
  dsimp [stage1SampleLoss]

/-- Closed-form evaluation of `stage1SampleLoss` when `\sigma_{\phi,i} \neq 0`. -/
theorem stage1SampleLoss_eq [Norm S] [Sub S]
    (s s_hat : S) (lam : ℝ)
    (μ σ_vec : EuclideanSpace ℝ (ι ⊕ ι))
    (hσ : ∀ i, σ_vec i ≠ 0) :
    stage1SampleLoss s s_hat lam μ σ_vec =
      ‖s - s_hat‖ ^ 2 +
        lam * (2⁻¹ * ∑ i, (μ i ^ 2 + σ_vec i ^ 2 - 1 - Real.log (σ_vec i ^ 2))) := by
  rw [stage1SampleLoss, toReal_klDiv_jsccConditionalLaw μ σ_vec hσ]

/-- Stage 3 end-to-end sample reconstruction loss (`eq. (34)`):
`\|\mathbf{s} - \hat{\mathbf{s}}\|_2^2`. -/
def stage3SampleLoss [Norm S] [Sub S] (s s_hat : S) : ℝ :=
  ‖s - s_hat‖ ^ 2

theorem stage3SampleLoss_def [Norm S] [Sub S] (s s_hat : S) :
    stage3SampleLoss s s_hat = ‖s - s_hat‖ ^ 2 := by
  dsimp [stage3SampleLoss]

/-- End-to-end JSCC + Rayleigh channel + MMSE equalization + CDDM reverse sampling + JSCC
decoder pipeline (Section III.A and Fig. 2). -/
def jointJSCCCDDMDecode
    (μ_φ : Φ → S → EuclideanSpace ℝ (ι ⊕ ι))
    (σ_φ : Φ → S → EuclideanSpace ℝ (ι ⊕ ι))
    (dec : Ψ → EuclideanSpace ℝ (ι ⊕ ι) → S)
    (ε_θ : Θ → EuclideanSpace ℝ (ι ⊕ ι) → EuclideanSpace ℝ (ι ⊕ ι) → ℕ →
      EuclideanSpace ℝ (ι ⊕ ι))
    (α : ℕ → ℝ) (h_c : ι → ℂ) (σ : ℝ) (m : ℕ)
    (φ : Φ) (ψ : Ψ) (θ : Θ)
    (s : S) (ξ : EuclideanSpace ℝ (ι ⊕ ι)) (n_c : ι → ℂ) : S :=
  let x := jsccEncodeReparam (μ_φ φ s) (σ_φ φ s) ξ
  let y_c := rayleighChannel h_c (toComplexSymbol x) n_c
  let y_r := normalizeReshape σ (mmseEqualize h_c σ y_c)
  let h_r : EuclideanSpace ℝ (ι ⊕ ι) := WithLp.toLp 2 (channelModulusVec h_c)
  let y := sampleCDDM α (noiseWeightMatrix h_c σ) (ε_θ θ) h_r m y_r
  dec ψ y

theorem jointJSCCCDDMDecode_def
    (μ_φ : Φ → S → EuclideanSpace ℝ (ι ⊕ ι))
    (σ_φ : Φ → S → EuclideanSpace ℝ (ι ⊕ ι))
    (dec : Ψ → EuclideanSpace ℝ (ι ⊕ ι) → S)
    (ε_θ : Θ → EuclideanSpace ℝ (ι ⊕ ι) → EuclideanSpace ℝ (ι ⊕ ι) → ℕ →
      EuclideanSpace ℝ (ι ⊕ ι))
    (α : ℕ → ℝ) (h_c : ι → ℂ) (σ : ℝ) (m : ℕ)
    (φ : Φ) (ψ : Ψ) (θ : Θ)
    (s : S) (ξ : EuclideanSpace ℝ (ι ⊕ ι)) (n_c : ι → ℂ) :
    jointJSCCCDDMDecode μ_φ σ_φ dec ε_θ α h_c σ m φ ψ θ s ξ n_c =
      dec ψ
        (sampleCDDM α (noiseWeightMatrix h_c σ) (ε_θ θ)
          (WithLp.toLp 2 (channelModulusVec h_c)) m
          (normalizeReshape σ
            (mmseEqualize h_c σ
              (rayleighChannel h_c
                (toComplexSymbol (jsccEncodeReparam (μ_φ φ s) (σ_φ φ s) ξ)) n_c)))) := by
  dsimp [jointJSCCCDDMDecode]

/-- End-to-end JSCC + AWGN channel + CDDM reverse sampling + JSCC decoder pipeline
(Section II.A Proposition 2, Section III.A, and Fig. 2 AWGN switch branch without MMSE
equalization, `\mathbf{W_s} = \mathbf{I}_{2k}`, `\mathbf{W_n} = \mathbf{I}_{2k}`). -/
def jointJSCCCDDMAWGNDecode
    (μ_φ : Φ → S → EuclideanSpace ℝ (ι ⊕ ι))
    (σ_φ : Φ → S → EuclideanSpace ℝ (ι ⊕ ι))
    (dec : Ψ → EuclideanSpace ℝ (ι ⊕ ι) → S)
    (ε_θ : Θ → EuclideanSpace ℝ (ι ⊕ ι) → EuclideanSpace ℝ (ι ⊕ ι) → ℕ →
      EuclideanSpace ℝ (ι ⊕ ι))
    (α : ℕ → ℝ) (σ : ℝ) (m : ℕ)
    (φ : Φ) (ψ : Ψ) (θ : Θ)
    (s : S) (ξ : EuclideanSpace ℝ (ι ⊕ ι)) (n_c : ι → ℂ) : S :=
  let x := jsccEncodeReparam (μ_φ φ s) (σ_φ φ s) ξ
  let y_c := awgnChannel (toComplexSymbol x) n_c
  let y_r := normalizeReshape σ y_c
  let h_r : EuclideanSpace ℝ (ι ⊕ ι) := WithLp.toLp 2 (channelModulusVec (1 : ι → ℂ))
  let y := sampleCDDM α 1 (ε_θ θ) h_r m y_r
  dec ψ y

theorem jointJSCCCDDMAWGNDecode_def
    (μ_φ : Φ → S → EuclideanSpace ℝ (ι ⊕ ι))
    (σ_φ : Φ → S → EuclideanSpace ℝ (ι ⊕ ι))
    (dec : Ψ → EuclideanSpace ℝ (ι ⊕ ι) → S)
    (ε_θ : Θ → EuclideanSpace ℝ (ι ⊕ ι) → EuclideanSpace ℝ (ι ⊕ ι) → ℕ →
      EuclideanSpace ℝ (ι ⊕ ι))
    (α : ℕ → ℝ) (σ : ℝ) (m : ℕ)
    (φ : Φ) (ψ : Ψ) (θ : Θ)
    (s : S) (ξ : EuclideanSpace ℝ (ι ⊕ ι)) (n_c : ι → ℂ) :
    jointJSCCCDDMAWGNDecode μ_φ σ_φ dec ε_θ α σ m φ ψ θ s ξ n_c =
      dec ψ
        (sampleCDDM α 1 (ε_θ θ) (WithLp.toLp 2 (channelModulusVec (1 : ι → ℂ))) m
          (normalizeReshape σ
            (awgnChannel (toComplexSymbol (jsccEncodeReparam (μ_φ φ s) (σ_φ φ s) ξ)) n_c))) := by
  dsimp [jointJSCCCDDMAWGNDecode]

/-- **End-to-End Exact Recovery Theorem**: when the diffusion step `m = k + 1` matches the
channel noise variance (`\bar{\alpha}_m = (1 + \sigma^2)^{-1}`), the complex channel noise
`n_{c,i} = \sigma (h_{c,i} / |h_{c,i}|)(\epsilon_{\mathrm{re},i} + j\epsilon_{\mathrm{im},i})`
realizes the whitened noise `\epsilon`, and the trained CDDM predictor `\epsilon_\theta` recovers
`\epsilon` along the trajectory, the CDDM receiver eliminates the fading and AWGN distortion
identically so `jointJSCCCDDMDecode` reconstructs `dec \psi (\mathbf{W_s}\mathbf{x})`. -/
theorem jointJSCCCDDMDecode_exact_of_exact_denoiser
    (μ_φ : Φ → S → EuclideanSpace ℝ (ι ⊕ ι))
    (σ_φ : Φ → S → EuclideanSpace ℝ (ι ⊕ ι))
    (dec : Ψ → EuclideanSpace ℝ (ι ⊕ ι) → S)
    (ε_θ : Θ → EuclideanSpace ℝ (ι ⊕ ι) → EuclideanSpace ℝ (ι ⊕ ι) → ℕ →
      EuclideanSpace ℝ (ι ⊕ ι))
    (α : ℕ → ℝ) (h_c : ι → ℂ) (hh : ∀ i, h_c i ≠ 0) (σ : ℝ) (hσ : 0 ≤ σ) (k : ℕ)
    (hm : alphaBar α (k + 1) = 1 / (1 + σ ^ 2))
    (hpos : ∀ t ∈ Finset.Icc 1 (k + 1), 0 < alphaBar α t)
    (φ : Φ) (ψ : Ψ) (θ : Θ)
    (s : S) (ξ ε : EuclideanSpace ℝ (ι ⊕ ι))
    (hpred :
      let x := jsccEncodeReparam (μ_φ φ s) (σ_φ φ s) ξ
      let x_0 := cddmInitialState (signalWeightMatrix h_c σ) x
      let h_r : EuclideanSpace ℝ (ι ⊕ ι) := WithLp.toLp 2 (channelModulusVec h_c)
      ∀ t ∈ Finset.Icc 1 (k + 1),
        ε_θ θ (forwardDirect α (noiseWeightMatrix h_c σ) t x_0 ε) h_r t = ε) :
    let x := jsccEncodeReparam (μ_φ φ s) (σ_φ φ s) ξ
    let n_c : ι → ℂ := fun i ↦ (σ : ℂ) * (h_c i / (‖h_c i‖ : ℂ)) * toComplexSymbol ε i
    jointJSCCCDDMDecode μ_φ σ_φ dec ε_θ α h_c σ (k + 1) φ ψ θ s ξ n_c =
      dec ψ (cddmInitialState (signalWeightMatrix h_c σ) x) := by
  intro x n_c
  let x_0 := cddmInitialState (signalWeightMatrix h_c σ) x
  let W_n := noiseWeightMatrix h_c σ
  have hsqrt_a : Real.sqrt (alphaBar α (k + 1)) = (Real.sqrt (1 + σ ^ 2))⁻¹ := by
    rw [hm, one_div, Real.sqrt_inv]
  have hsqrt_1m : Real.sqrt (1 - alphaBar α (k + 1)) = σ / Real.sqrt (1 + σ ^ 2) := by
    have hsub : 1 - alphaBar α (k + 1) = σ ^ 2 / (1 + σ ^ 2) := by
      rw [hm]
      have hne : 1 + σ ^ 2 ≠ 0 := by positivity
      field_simp
      ring
    rw [hsub, Real.sqrt_div (sq_nonneg σ), Real.sqrt_sq hσ]
  have hyr :
      normalizeReshape σ (mmseEqualize h_c σ (rayleighChannel h_c (toComplexSymbol x) n_c)) =
        forwardDirect α W_n (k + 1) x_0 ε := by
    rw [normalizeReshape_mmseEqualize_rayleighChannel_reparam h_c hh σ x ε,
      reparameterizedReceived_def, forwardDirect_def]
    dsimp [x_0, W_n]
    rw [cddmInitialState_def, hsqrt_a, hsqrt_1m]
  dsimp [jointJSCCCDDMDecode]
  rw [hyr]
  congr 1
  exact sampleCDDM_exact_of_exact_denoiser α W_n (ε_θ θ)
    (WithLp.toLp 2 (channelModulusVec h_c)) x_0 ε k hpos hpred

/-- **End-to-End AWGN Exact Recovery Theorem**: under the AWGN branch (without MMSE
equalization), when `\bar{\alpha}_{k+1} = (1 + \sigma^2)^{-1}` and `n_{c,i} = \sigma
(\epsilon_{\mathrm{re},i} + j\epsilon_{\mathrm{im},i})`, `jointJSCCCDDMAWGNDecode` recovers
`dec \psi \mathbf{x}` identically. -/
theorem jointJSCCCDDMAWGNDecode_exact_of_exact_denoiser
    (μ_φ : Φ → S → EuclideanSpace ℝ (ι ⊕ ι))
    (σ_φ : Φ → S → EuclideanSpace ℝ (ι ⊕ ι))
    (dec : Ψ → EuclideanSpace ℝ (ι ⊕ ι) → S)
    (ε_θ : Θ → EuclideanSpace ℝ (ι ⊕ ι) → EuclideanSpace ℝ (ι ⊕ ι) → ℕ →
      EuclideanSpace ℝ (ι ⊕ ι))
    (α : ℕ → ℝ) (σ : ℝ) (hσ : 0 ≤ σ) (k : ℕ)
    (hm : alphaBar α (k + 1) = 1 / (1 + σ ^ 2))
    (hpos : ∀ t ∈ Finset.Icc 1 (k + 1), 0 < alphaBar α t)
    (φ : Φ) (ψ : Ψ) (θ : Θ)
    (s : S) (ξ ε : EuclideanSpace ℝ (ι ⊕ ι))
    (hpred :
      let x := jsccEncodeReparam (μ_φ φ s) (σ_φ φ s) ξ
      let h_r : EuclideanSpace ℝ (ι ⊕ ι) := WithLp.toLp 2 (channelModulusVec (1 : ι → ℂ))
      ∀ t ∈ Finset.Icc 1 (k + 1),
        ε_θ θ (forwardDirect α 1 t x ε) h_r t = ε) :
    let x := jsccEncodeReparam (μ_φ φ s) (σ_φ φ s) ξ
    let n_c : ι → ℂ := fun i ↦ (σ : ℂ) * toComplexSymbol ε i
    jointJSCCCDDMAWGNDecode μ_φ σ_φ dec ε_θ α σ (k + 1) φ ψ θ s ξ n_c = dec ψ x := by
  intro x n_c
  have hsqrt_a : Real.sqrt (alphaBar α (k + 1)) = (Real.sqrt (1 + σ ^ 2))⁻¹ := by
    rw [hm, one_div, Real.sqrt_inv]
  have hsqrt_1m : Real.sqrt (1 - alphaBar α (k + 1)) = σ / Real.sqrt (1 + σ ^ 2) := by
    have hsub : 1 - alphaBar α (k + 1) = σ ^ 2 / (1 + σ ^ 2) := by
      rw [hm]; have hne : 1 + σ ^ 2 ≠ 0 := by positivity
      field_simp; ring
    rw [hsub, Real.sqrt_div (sq_nonneg σ), Real.sqrt_sq hσ]
  have hyr :
      normalizeReshape σ (awgnChannel (toComplexSymbol x) n_c) = forwardDirect α 1 (k + 1) x ε := by
    have hlin : ofComplexSymbol (awgnChannel (toComplexSymbol x) n_c) = x + σ • ε := by
      ext u
      rcases u with i | i
      · rw [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, ofComplexSymbol_apply_inl,
          awgnChannel_apply, Complex.add_re, toComplexSymbol_apply]
        simp [n_c]
      · rw [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, ofComplexSymbol_apply_inr,
          awgnChannel_apply, Complex.add_im, toComplexSymbol_apply]
        simp [n_c]
    rw [normalizeReshape_def, forwardDirect_def, hlin, smul_add, smul_smul,
      hsqrt_a, hsqrt_1m, div_eq_inv_mul]
    congr 2
    ext i
    simp [Matrix.toEuclideanLin]
  dsimp [jointJSCCCDDMAWGNDecode]
  rw [hyr]
  congr 1
  exact sampleCDDM_exact_of_exact_denoiser α 1 (ε_θ θ)
    (WithLp.toLp 2 (channelModulusVec (1 : ι → ℂ))) x ε k hpos hpred

/-- Stage 1 end-to-end sample loss through the channel without CDDM (Algorithm 3 lines 2–4):
encodes `\mathbf{s}` via `jsccEncodeReparam`, passes through `rayleighChannel` and
`mmseEqualize`, decodes `\hat{\mathbf{s}} = \mathrm{dec}_\psi(\mathbf{y_r})`, and evaluates
`stage1SampleLoss`. -/
def stage1EndToEndSampleLoss [Norm S] [Sub S]
    (μ_φ : Φ → S → EuclideanSpace ℝ (ι ⊕ ι))
    (σ_φ : Φ → S → EuclideanSpace ℝ (ι ⊕ ι))
    (dec : Ψ → EuclideanSpace ℝ (ι ⊕ ι) → S)
    (h_c : ι → ℂ) (σ lam : ℝ)
    (φ : Φ) (ψ : Ψ)
    (s : S) (ξ : EuclideanSpace ℝ (ι ⊕ ι)) (n_c : ι → ℂ) : ℝ :=
  let x := jsccEncodeReparam (μ_φ φ s) (σ_φ φ s) ξ
  let y_r :=
    normalizeReshape σ (mmseEqualize h_c σ (rayleighChannel h_c (toComplexSymbol x) n_c))
  stage1SampleLoss s (dec ψ y_r) lam (μ_φ φ s) (σ_φ φ s)

theorem stage1EndToEndSampleLoss_def [Norm S] [Sub S]
    (μ_φ : Φ → S → EuclideanSpace ℝ (ι ⊕ ι))
    (σ_φ : Φ → S → EuclideanSpace ℝ (ι ⊕ ι))
    (dec : Ψ → EuclideanSpace ℝ (ι ⊕ ι) → S)
    (h_c : ι → ℂ) (σ lam : ℝ)
    (φ : Φ) (ψ : Ψ)
    (s : S) (ξ : EuclideanSpace ℝ (ι ⊕ ι)) (n_c : ι → ℂ) :
    stage1EndToEndSampleLoss μ_φ σ_φ dec h_c σ lam φ ψ s ξ n_c =
      stage1SampleLoss s
        (dec ψ (normalizeReshape σ
          (mmseEqualize h_c σ
            (rayleighChannel h_c
              (toComplexSymbol (jsccEncodeReparam (μ_φ φ s) (σ_φ φ s) ξ)) n_c))))
        lam (μ_φ φ s) (σ_φ φ s) := by
  dsimp [stage1EndToEndSampleLoss]

/-- Expected Stage 1 training objective `L_1(\boldsymbol{\phi}, \boldsymbol{\varphi})`
(`eq. (33)`) integrating `stage1EndToEndSampleLoss` over source distribution `P_s`,
latent Gaussian noise `\boldsymbol{\xi} \sim \mathcal{N}(0, \mathbf{I}_{2k})`, and complex AWGN
`\mathbf{n_c} \sim \mathbb{CN}(0, 2\sigma^2 \mathbf{I}_k)`. -/
def stage1ExpectedLoss [MeasurableSpace S] [Norm S] [Sub S]
    (P_s : Measure S)
    (μ_φ : Φ → S → EuclideanSpace ℝ (ι ⊕ ι))
    (σ_φ : Φ → S → EuclideanSpace ℝ (ι ⊕ ι))
    (dec : Ψ → EuclideanSpace ℝ (ι ⊕ ι) → S)
    (h_c : ι → ℂ) (σ lam : ℝ)
    (φ : Φ) (ψ : Ψ) : ℝ :=
  ∫ s, ∫ ξ, ∫ n_c,
    stage1EndToEndSampleLoss μ_φ σ_φ dec h_c σ lam φ ψ s ξ n_c
      ∂(complexAWGNLaw σ) ∂(multivariateGaussian 0 (1 : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ)) ∂P_s

theorem stage1ExpectedLoss_def [MeasurableSpace S] [Norm S] [Sub S]
    (P_s : Measure S)
    (μ_φ : Φ → S → EuclideanSpace ℝ (ι ⊕ ι))
    (σ_φ : Φ → S → EuclideanSpace ℝ (ι ⊕ ι))
    (dec : Ψ → EuclideanSpace ℝ (ι ⊕ ι) → S)
    (h_c : ι → ℂ) (σ lam : ℝ)
    (φ : Φ) (ψ : Ψ) :
    stage1ExpectedLoss P_s μ_φ σ_φ dec h_c σ lam φ ψ =
      ∫ s, ∫ ξ, ∫ n_c,
        stage1EndToEndSampleLoss μ_φ σ_φ dec h_c σ lam φ ψ s ξ n_c
          ∂(complexAWGNLaw σ) ∂(multivariateGaussian 0 (1 : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ)) ∂P_s := by
  dsimp [stage1ExpectedLoss]

/-- Expected Stage 3 end-to-end reconstruction objective `L_3(\boldsymbol{\varphi})` (`eq. (34)`)
integrating `stage3SampleLoss` through `jointJSCCCDDMDecode` over `P_s`, `\boldsymbol{\xi}`,
and `\mathbf{n_c}`. -/
def stage3ExpectedLoss [MeasurableSpace S] [Norm S] [Sub S]
    (P_s : Measure S)
    (μ_φ : Φ → S → EuclideanSpace ℝ (ι ⊕ ι))
    (σ_φ : Φ → S → EuclideanSpace ℝ (ι ⊕ ι))
    (dec : Ψ → EuclideanSpace ℝ (ι ⊕ ι) → S)
    (ε_θ : Θ → EuclideanSpace ℝ (ι ⊕ ι) → EuclideanSpace ℝ (ι ⊕ ι) → ℕ →
      EuclideanSpace ℝ (ι ⊕ ι))
    (α : ℕ → ℝ) (h_c : ι → ℂ) (σ : ℝ) (m : ℕ)
    (φ : Φ) (ψ : Ψ) (θ : Θ) : ℝ :=
  ∫ s, ∫ ξ, ∫ n_c,
    stage3SampleLoss s (jointJSCCCDDMDecode μ_φ σ_φ dec ε_θ α h_c σ m φ ψ θ s ξ n_c)
      ∂(complexAWGNLaw σ) ∂(multivariateGaussian 0 (1 : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ)) ∂P_s

theorem stage3ExpectedLoss_def [MeasurableSpace S] [Norm S] [Sub S]
    (P_s : Measure S)
    (μ_φ : Φ → S → EuclideanSpace ℝ (ι ⊕ ι))
    (σ_φ : Φ → S → EuclideanSpace ℝ (ι ⊕ ι))
    (dec : Ψ → EuclideanSpace ℝ (ι ⊕ ι) → S)
    (ε_θ : Θ → EuclideanSpace ℝ (ι ⊕ ι) → EuclideanSpace ℝ (ι ⊕ ι) → ℕ →
      EuclideanSpace ℝ (ι ⊕ ι))
    (α : ℕ → ℝ) (h_c : ι → ℂ) (σ : ℝ) (m : ℕ)
    (φ : Φ) (ψ : Ψ) (θ : Θ) :
    stage3ExpectedLoss P_s μ_φ σ_φ dec ε_θ α h_c σ m φ ψ θ =
      ∫ s, ∫ ξ, ∫ n_c,
        stage3SampleLoss s (jointJSCCCDDMDecode μ_φ σ_φ dec ε_θ α h_c σ m φ ψ θ s ξ n_c)
          ∂(complexAWGNLaw σ) ∂(multivariateGaussian 0 (1 : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ)) ∂P_s := by
  dsimp [stage3ExpectedLoss]

omit [DecidableEq ι] in
private lemma measurable_rayleighReceivedMap (h_c : ι → ℂ) (σ : ℝ)
    (x : EuclideanSpace ℝ (ι ⊕ ι)) :
    Measurable (fun n_c : ι → ℂ ↦
      normalizeReshape σ (mmseEqualize h_c σ (rayleighChannel h_c (toComplexSymbol x) n_c))) := by
  have h1 : Continuous (fun n_c : ι → ℂ ↦ fun i : ι ↦
      (star (h_c i) / ((‖h_c i‖ ^ 2 + 2 * σ ^ 2 : ℝ) : ℂ)) *
        (h_c i * toComplexSymbol x i + n_c i)) :=
    continuous_pi fun i ↦
      (continuous_const (X := ι → ℂ) (Y := ℂ)).mul
        ((continuous_const (X := ι → ℂ) (Y := ℂ)).add (continuous_apply i))
  have h2 : Continuous (fun n_c : ι → ℂ ↦
      normalizeReshape σ (mmseEqualize h_c σ (rayleighChannel h_c (toComplexSymbol x) n_c))) := by
    simp only [normalizeReshape_def, ofComplexSymbol_def, mmseEqualize_def, rayleighChannel_def]
    exact ((TauCeti.complexToRealEuclidean ι).continuous.comp h1).const_smul
      ((Real.sqrt (1 + σ ^ 2))⁻¹ : ℝ)
  exact h2.measurable

/-- Distributional form of the Stage 1 expected training objective `L_1(\boldsymbol{\phi},
\boldsymbol{\varphi})` (`eq. (33)`): pushing forward complex AWGN `\mathbf{n_c}` along the
MMSE + normalization-reshape channel to `rayleighReceivedLaw` (`Proposition 1`) and latent
Gaussian noise `\boldsymbol{\xi}` along `jsccEncodeReparam` to `jsccConditionalLaw` separates
the expected reconstruction MSE from the `\lambda`-weighted KL regularization penalty. -/
theorem stage1ExpectedLoss_eq [MeasurableSpace S] [Norm S] [Sub S]
    (P_s : Measure S)
    (μ_φ : Φ → S → EuclideanSpace ℝ (ι ⊕ ι))
    (σ_φ : Φ → S → EuclideanSpace ℝ (ι ⊕ ι))
    (dec : Ψ → EuclideanSpace ℝ (ι ⊕ ι) → S)
    (h_c : ι → ℂ) (σ lam : ℝ) (φ : Φ) (ψ : Ψ)
    (hmeas : ∀ s, Measurable (fun y_r : EuclideanSpace ℝ (ι ⊕ ι) ↦ ‖s - dec ψ y_r‖ ^ 2))
    (hint_y : ∀ s x, Integrable (fun y_r : EuclideanSpace ℝ (ι ⊕ ι) ↦ ‖s - dec ψ y_r‖ ^ 2)
      (rayleighReceivedLaw h_c σ x))
    (hint_x : ∀ s, Integrable
      (fun x ↦ ∫ y_r, ‖s - dec ψ y_r‖ ^ 2 ∂(rayleighReceivedLaw h_c σ x))
      (jsccConditionalLaw (μ_φ φ s) (σ_φ φ s))) :
    stage1ExpectedLoss P_s μ_φ σ_φ dec h_c σ lam φ ψ =
      ∫ s, ((∫ x, ∫ y_r, ‖s - dec ψ y_r‖ ^ 2
        ∂(rayleighReceivedLaw h_c σ x) ∂(jsccConditionalLaw (μ_φ φ s) (σ_φ φ s))) +
        lam * (klDiv (jsccConditionalLaw (μ_φ φ s) (σ_φ φ s))
          (multivariateGaussian 0 (1 : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ))).toReal) ∂P_s := by
  rw [stage1ExpectedLoss_def]
  refine integral_congr_ae (ae_of_all _ fun s ↦ ?_)
  let C : ℝ := lam * (klDiv (jsccConditionalLaw (μ_φ φ s) (σ_φ φ s))
    (multivariateGaussian 0 (1 : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ))).toReal
  have hinner : ∀ x : EuclideanSpace ℝ (ι ⊕ ι),
      (∫ n_c, stage1SampleLoss s
          (dec ψ (normalizeReshape σ (mmseEqualize h_c σ
            (rayleighChannel h_c (toComplexSymbol x) n_c))))
          lam (μ_φ φ s) (σ_φ φ s) ∂(complexAWGNLaw σ)) =
        (∫ y_r, ‖s - dec ψ y_r‖ ^ 2 ∂(rayleighReceivedLaw h_c σ x)) + C := by
    intro x
    have hf_meas : Measurable (fun y_r : EuclideanSpace ℝ (ι ⊕ ι) ↦
        stage1SampleLoss s (dec ψ y_r) lam (μ_φ φ s) (σ_φ φ s)) := by
      simp only [stage1SampleLoss_def]
      exact (hmeas s).add measurable_const
    have himap := MeasureTheory.integral_map
      (μ := complexAWGNLaw σ)
      (f := fun y_r : EuclideanSpace ℝ (ι ⊕ ι) ↦
        stage1SampleLoss s (dec ψ y_r) lam (μ_φ φ s) (σ_φ φ s))
      (measurable_rayleighReceivedMap h_c σ x).aemeasurable hf_meas.aestronglyMeasurable
    rw [← himap, rayleigh_mmse_conditional_law h_c σ x]
    simp only [stage1SampleLoss_def]
    have _hprob : IsProbabilityMeasure (rayleighReceivedLaw h_c σ x) := by
      rw [rayleighReceivedLaw_def]; infer_instance
    rw [integral_add (hint_y s x) (integrable_const C), integral_const]
    simp [C]
  simp_rw [stage1EndToEndSampleLoss_def, hinner]
  have _hprob_x : IsProbabilityMeasure (jsccConditionalLaw (μ_φ φ s) (σ_φ φ s)) := by
    rw [jsccConditionalLaw_def]; infer_instance
  have hint_sum : Integrable
      (fun x ↦ (∫ y_r, ‖s - dec ψ y_r‖ ^ 2 ∂(rayleighReceivedLaw h_c σ x)) + C)
      (jsccConditionalLaw (μ_φ φ s) (σ_φ φ s)) :=
    (hint_x s).add (integrable_const C)
  have hmeas_enc : Measurable (jsccEncodeReparam (μ_φ φ s) (σ_φ φ s)) := by
    let D : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ := Matrix.diagonal (fun i ↦ σ_φ φ s i)
    have hfun : jsccEncodeReparam (μ_φ φ s) (σ_φ φ s) = fun ξ ↦ D.toEuclideanLin ξ + μ_φ φ s := by
      ext ξ i
      simp [jsccEncodeReparam, D, Matrix.mulVec, dotProduct, Matrix.diagonal_apply, add_comm]
    rw [hfun]
    exact (D.toEuclideanLin.continuous_of_finiteDimensional.add continuous_const).measurable
  have himap_x := MeasureTheory.integral_map
    (μ := multivariateGaussian 0 (1 : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ))
    (f := fun x ↦ (∫ y_r, ‖s - dec ψ y_r‖ ^ 2 ∂(rayleighReceivedLaw h_c σ x)) + C)
    hmeas_enc.aemeasurable
    (by rw [map_jsccEncodeReparam_stdGaussian]; exact hint_sum.aestronglyMeasurable)
  rw [← himap_x, map_jsccEncodeReparam_stdGaussian,
    integral_add (hint_x s) (integrable_const C), integral_const]
  simp [C]

/-- Distributional form of the Stage 3 expected reconstruction objective `L_3(\boldsymbol{\varphi})`
(`eq. (34)`): pushing forward complex AWGN `\mathbf{n_c}` along the MMSE + normalization-reshape
channel to `rayleighReceivedLaw` (`Proposition 1`) and `\boldsymbol{\xi}` along
`jsccEncodeReparam` to `jsccConditionalLaw` expresses `stage3ExpectedLoss` directly as the
expectation of `stage3SampleLoss` through `sampleCDDM`. -/
theorem stage3ExpectedLoss_eq [MeasurableSpace S] [Norm S] [Sub S]
    (P_s : Measure S)
    (μ_φ : Φ → S → EuclideanSpace ℝ (ι ⊕ ι))
    (σ_φ : Φ → S → EuclideanSpace ℝ (ι ⊕ ι))
    (dec : Ψ → EuclideanSpace ℝ (ι ⊕ ι) → S)
    (ε_θ : Θ → EuclideanSpace ℝ (ι ⊕ ι) → EuclideanSpace ℝ (ι ⊕ ι) → ℕ →
      EuclideanSpace ℝ (ι ⊕ ι))
    (α : ℕ → ℝ) (h_c : ι → ℂ) (σ : ℝ) (m : ℕ)
    (φ : Φ) (ψ : Ψ) (θ : Θ)
    (hmeas : ∀ s, Measurable (fun y_r : EuclideanSpace ℝ (ι ⊕ ι) ↦
      stage3SampleLoss s (dec ψ (sampleCDDM α (noiseWeightMatrix h_c σ) (ε_θ θ)
        (WithLp.toLp 2 (channelModulusVec h_c)) m y_r))))
    (hint_x : ∀ s, AEStronglyMeasurable
      (fun x ↦ ∫ y_r, stage3SampleLoss s (dec ψ (sampleCDDM α (noiseWeightMatrix h_c σ) (ε_θ θ)
        (WithLp.toLp 2 (channelModulusVec h_c)) m y_r)) ∂(rayleighReceivedLaw h_c σ x))
      (jsccConditionalLaw (μ_φ φ s) (σ_φ φ s))) :
    stage3ExpectedLoss P_s μ_φ σ_φ dec ε_θ α h_c σ m φ ψ θ =
      ∫ s, ∫ x, ∫ y_r,
        stage3SampleLoss s (dec ψ (sampleCDDM α (noiseWeightMatrix h_c σ) (ε_θ θ)
          (WithLp.toLp 2 (channelModulusVec h_c)) m y_r))
        ∂(rayleighReceivedLaw h_c σ x) ∂(jsccConditionalLaw (μ_φ φ s) (σ_φ φ s)) ∂P_s := by
  rw [stage3ExpectedLoss_def]
  refine integral_congr_ae (ae_of_all _ fun s ↦ ?_)
  have hinner : ∀ x : EuclideanSpace ℝ (ι ⊕ ι),
      (∫ n_c, stage3SampleLoss s (dec ψ (sampleCDDM α (noiseWeightMatrix h_c σ) (ε_θ θ)
          (WithLp.toLp 2 (channelModulusVec h_c)) m
          (normalizeReshape σ (mmseEqualize h_c σ
            (rayleighChannel h_c (toComplexSymbol x) n_c))))) ∂(complexAWGNLaw σ)) =
        ∫ y_r, stage3SampleLoss s (dec ψ (sampleCDDM α (noiseWeightMatrix h_c σ) (ε_θ θ)
          (WithLp.toLp 2 (channelModulusVec h_c)) m y_r)) ∂(rayleighReceivedLaw h_c σ x) := by
    intro x
    have himap := MeasureTheory.integral_map
      (μ := complexAWGNLaw σ)
      (f := fun y_r : EuclideanSpace ℝ (ι ⊕ ι) ↦
        stage3SampleLoss s (dec ψ (sampleCDDM α (noiseWeightMatrix h_c σ) (ε_θ θ)
          (WithLp.toLp 2 (channelModulusVec h_c)) m y_r)))
      (measurable_rayleighReceivedMap h_c σ x).aemeasurable
      (hmeas s).aestronglyMeasurable
    rw [← himap, rayleigh_mmse_conditional_law h_c σ x]
  simp_rw [jointJSCCCDDMDecode_def, hinner]
  have hmeas_enc : Measurable (jsccEncodeReparam (μ_φ φ s) (σ_φ φ s)) := by
    let D : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ := Matrix.diagonal (fun i ↦ σ_φ φ s i)
    have hfun : jsccEncodeReparam (μ_φ φ s) (σ_φ φ s) = fun ξ ↦ D.toEuclideanLin ξ + μ_φ φ s := by
      ext ξ i
      simp [jsccEncodeReparam, D, Matrix.mulVec, dotProduct, Matrix.diagonal_apply, add_comm]
    rw [hfun]
    exact (D.toEuclideanLin.continuous_of_finiteDimensional.add continuous_const).measurable
  have himap_x := MeasureTheory.integral_map
    (μ := multivariateGaussian 0 (1 : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ))
    (f := fun x ↦ ∫ y_r, stage3SampleLoss s (dec ψ (sampleCDDM α (noiseWeightMatrix h_c σ)
      (ε_θ θ) (WithLp.toLp 2 (channelModulusVec h_c)) m y_r)) ∂(rayleighReceivedLaw h_c σ x))
    hmeas_enc.aemeasurable
    (by rw [map_jsccEncodeReparam_stdGaussian]; exact hint_x s)
  rw [← himap_x, map_jsccEncodeReparam_stdGaussian]

/-- Single three-stage training cycle of Algorithm 3 (`\label{trainCDESC}`):
1. Stage 1 updates encoder `\phi` and decoder `\psi` jointly on `L_1` without CDDM;
2. Stage 2 freezes `\phi` and updates CDDM `\theta` via `trainCDDMStep` on `x_1`;
3. Stage 3 freezes `\phi` and `\theta` and updates decoder `\psi` on `L_3` through the full
   channel + CDDM pipeline `jointJSCCCDDMDecode`. -/
def trainCDESCStep
    [Norm S] [Sub S]
    [NormedAddCommGroup Φ] [InnerProductSpace ℝ Φ] [CompleteSpace Φ]
    [NormedAddCommGroup Ψ] [InnerProductSpace ℝ Ψ] [CompleteSpace Ψ]
    [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [CompleteSpace Θ]
    (μ_φ : Φ → S → EuclideanSpace ℝ (ι ⊕ ι))
    (σ_φ : Φ → S → EuclideanSpace ℝ (ι ⊕ ι))
    (dec : Ψ → EuclideanSpace ℝ (ι ⊕ ι) → S)
    (ε_θ : Θ → EuclideanSpace ℝ (ι ⊕ ι) → EuclideanSpace ℝ (ι ⊕ ι) → ℕ →
      EuclideanSpace ℝ (ι ⊕ ι))
    (α : ℕ → ℝ) (lam η₁ η₂ η₃ : ℝ)
    (φ : Φ) (ψ : Ψ) (θ : Θ)
    (s : S) (ξ ε : EuclideanSpace ℝ (ι ⊕ ι)) (n_c : ι → ℂ)
    (h_c : ι → ℂ) (σ : ℝ) (t m : ℕ) : Φ × Ψ × Θ :=
  let φ₁ := φ - η₁ • gradient
    (fun φ' ↦ stage1EndToEndSampleLoss μ_φ σ_φ dec h_c σ lam φ' ψ s ξ n_c) φ
  let ψ₁ := ψ - η₁ • gradient
    (fun ψ' ↦ stage1EndToEndSampleLoss μ_φ σ_φ dec h_c σ lam φ ψ' s ξ n_c) ψ
  let x₁ := jsccEncodeReparam (μ_φ φ₁ s) (σ_φ φ₁ s) ξ
  let θ₁ := trainCDDMStep α ε_θ η₂ θ x₁ h_c σ ε t
  let ψ₂ := ψ₁ - η₃ • gradient
    (fun ψ' ↦ stage3SampleLoss s
      (jointJSCCCDDMDecode μ_φ σ_φ dec ε_θ α h_c σ m φ₁ ψ' θ₁ s ξ n_c)) ψ₁
  (φ₁, ψ₂, θ₁)

theorem trainCDESCStep_def
    [Norm S] [Sub S]
    [NormedAddCommGroup Φ] [InnerProductSpace ℝ Φ] [CompleteSpace Φ]
    [NormedAddCommGroup Ψ] [InnerProductSpace ℝ Ψ] [CompleteSpace Ψ]
    [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [CompleteSpace Θ]
    (μ_φ : Φ → S → EuclideanSpace ℝ (ι ⊕ ι))
    (σ_φ : Φ → S → EuclideanSpace ℝ (ι ⊕ ι))
    (dec : Ψ → EuclideanSpace ℝ (ι ⊕ ι) → S)
    (ε_θ : Θ → EuclideanSpace ℝ (ι ⊕ ι) → EuclideanSpace ℝ (ι ⊕ ι) → ℕ →
      EuclideanSpace ℝ (ι ⊕ ι))
    (α : ℕ → ℝ) (lam η₁ η₂ η₃ : ℝ)
    (φ : Φ) (ψ : Ψ) (θ : Θ)
    (s : S) (ξ ε : EuclideanSpace ℝ (ι ⊕ ι)) (n_c : ι → ℂ)
    (h_c : ι → ℂ) (σ : ℝ) (t m : ℕ) :
    trainCDESCStep μ_φ σ_φ dec ε_θ α lam η₁ η₂ η₃ φ ψ θ s ξ ε n_c h_c σ t m =
      (let φ₁ := φ - η₁ • gradient
        (fun φ' ↦ stage1EndToEndSampleLoss μ_φ σ_φ dec h_c σ lam φ' ψ s ξ n_c) φ
       let ψ₁ := ψ - η₁ • gradient
        (fun ψ' ↦ stage1EndToEndSampleLoss μ_φ σ_φ dec h_c σ lam φ ψ' s ξ n_c) ψ
       let x₁ := jsccEncodeReparam (μ_φ φ₁ s) (σ_φ φ₁ s) ξ
       let θ₁ := trainCDDMStep α ε_θ η₂ θ x₁ h_c σ ε t
       let ψ₂ := ψ₁ - η₃ • gradient
        (fun ψ' ↦ stage3SampleLoss s
          (jointJSCCCDDMDecode μ_φ σ_φ dec ε_θ α h_c σ m φ₁ ψ' θ₁ s ξ n_c)) ψ₁
       (φ₁, ψ₂, θ₁)) := by
  dsimp [trainCDESCStep]

theorem trainCDESCStep_fixed_of_hasGradientAt_zero
    [Norm S] [Sub S]
    [NormedAddCommGroup Φ] [InnerProductSpace ℝ Φ] [CompleteSpace Φ]
    [NormedAddCommGroup Ψ] [InnerProductSpace ℝ Ψ] [CompleteSpace Ψ]
    [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [CompleteSpace Θ]
    (μ_φ : Φ → S → EuclideanSpace ℝ (ι ⊕ ι))
    (σ_φ : Φ → S → EuclideanSpace ℝ (ι ⊕ ι))
    (dec : Ψ → EuclideanSpace ℝ (ι ⊕ ι) → S)
    (ε_θ : Θ → EuclideanSpace ℝ (ι ⊕ ι) → EuclideanSpace ℝ (ι ⊕ ι) → ℕ →
      EuclideanSpace ℝ (ι ⊕ ι))
    (α : ℕ → ℝ) (lam η₁ η₂ η₃ : ℝ)
    (φ : Φ) (ψ : Ψ) (θ : Θ)
    (s : S) (ξ ε : EuclideanSpace ℝ (ι ⊕ ι)) (n_c : ι → ℂ)
    (h_c : ι → ℂ) (σ : ℝ) (t m : ℕ)
    (hgrad1Φ : HasGradientAt
      (fun φ' ↦ stage1EndToEndSampleLoss μ_φ σ_φ dec h_c σ lam φ' ψ s ξ n_c) 0 φ)
    (hgrad1Ψ : HasGradientAt
      (fun ψ' ↦ stage1EndToEndSampleLoss μ_φ σ_φ dec h_c σ lam φ ψ' s ξ n_c) 0 ψ)
    (hgrad2Θ : HasGradientAt
      (fun θ' ↦ cddmSampleLoss α (noiseWeightMatrix h_c σ) ε_θ θ'
        (cddmInitialState (signalWeightMatrix h_c σ)
          (jsccEncodeReparam (μ_φ φ s) (σ_φ φ s) ξ))
        (WithLp.toLp 2 (channelModulusVec h_c)) ε t) 0 θ)
    (hgrad3Ψ : HasGradientAt
      (fun ψ' ↦ stage3SampleLoss s
        (jointJSCCCDDMDecode μ_φ σ_φ dec ε_θ α h_c σ m φ ψ' θ s ξ n_c)) 0 ψ) :
    trainCDESCStep μ_φ σ_φ dec ε_θ α lam η₁ η₂ η₃ φ ψ θ s ξ ε n_c h_c σ t m =
      (φ, ψ, θ) := by
  dsimp [trainCDESCStep]
  rw [hgrad1Φ.gradient, smul_zero, sub_zero,
    hgrad1Ψ.gradient, smul_zero, sub_zero,
    trainCDDMStep_fixed_of_hasGradientAt_zero α ε_θ η₂ θ _ h_c σ ε t hgrad2Θ,
    hgrad3Ψ.gradient, smul_zero, sub_zero]

/-- Intended-domain non-vacuity witness for `jointJSCCCDDMDecode_exact_of_exact_denoiser`:
constructs a concrete nontrivial 2-subcarrier Rayleigh fading channel (`Fin 2`), distinct complex
fading gains, nonzero noise variance `\sigma = 1/3`, valid schedule `\bar{\alpha}_1 = 9/10 =
(1 + \sigma^2)^{-1}`, nonzero source `s`, nonzero encoder parameters `(\mu_\phi, \sigma_\phi)`,
nonzero latent noise `\xi, \epsilon`, and nontrivial decoder `dec`, verifying exact end-to-end
reconstruction of `dec \psi (\mathbf{W_s}\mathbf{x})`. -/
theorem jointJSCCCDDMDecode_domain_nonvacuity :
    ∃ (μ_φ : ℝ → EuclideanSpace ℝ (Fin 2 ⊕ Fin 2) → EuclideanSpace ℝ (Fin 2 ⊕ Fin 2))
      (σ_φ : ℝ → EuclideanSpace ℝ (Fin 2 ⊕ Fin 2) → EuclideanSpace ℝ (Fin 2 ⊕ Fin 2))
      (dec : ℝ → EuclideanSpace ℝ (Fin 2 ⊕ Fin 2) → EuclideanSpace ℝ (Fin 2 ⊕ Fin 2))
      (ε_θ : ℝ → EuclideanSpace ℝ (Fin 2 ⊕ Fin 2) → EuclideanSpace ℝ (Fin 2 ⊕ Fin 2) → ℕ →
        EuclideanSpace ℝ (Fin 2 ⊕ Fin 2))
      (α : ℕ → ℝ) (h_c : Fin 2 → ℂ) (σ : ℝ)
      (φ ψ θ : ℝ)
      (s ξ ε : EuclideanSpace ℝ (Fin 2 ⊕ Fin 2)),
      (∀ i, h_c i ≠ 0) ∧ h_c 0 ≠ h_c 1 ∧ 0 < σ ∧
      IsValidNoiseSchedule α 2 ∧
      alphaBar α 1 = 1 / (1 + σ ^ 2) ∧
      (∀ i, σ_φ φ s i ≠ 0) ∧
      (let x := jsccEncodeReparam (μ_φ φ s) (σ_φ φ s) ξ
       let n_c : Fin 2 → ℂ := fun i ↦ (σ : ℂ) * (h_c i / (‖h_c i‖ : ℂ)) * toComplexSymbol ε i
       x ≠ 0 ∧
       jointJSCCCDDMDecode μ_φ σ_φ dec ε_θ α h_c σ 1 φ ψ θ s ξ n_c ≠ 0 ∧
       jointJSCCCDDMDecode μ_φ σ_φ dec ε_θ α h_c σ 1 φ ψ θ s ξ n_c =
         dec ψ (cddmInitialState (signalWeightMatrix h_c σ) x)) := by
  let μ_φ : ℝ → EuclideanSpace ℝ (Fin 2 ⊕ Fin 2) → EuclideanSpace ℝ (Fin 2 ⊕ Fin 2) :=
    fun φ s ↦ φ • s
  let σ_φ : ℝ → EuclideanSpace ℝ (Fin 2 ⊕ Fin 2) → EuclideanSpace ℝ (Fin 2 ⊕ Fin 2) :=
    fun _ _ ↦ WithLp.toLp 2 (fun _ ↦ 1 / 2)
  let dec : ℝ → EuclideanSpace ℝ (Fin 2 ⊕ Fin 2) → EuclideanSpace ℝ (Fin 2 ⊕ Fin 2) :=
    fun ψ y ↦ ψ • y
  let ε_θ : ℝ → EuclideanSpace ℝ (Fin 2 ⊕ Fin 2) → EuclideanSpace ℝ (Fin 2 ⊕ Fin 2) → ℕ →
      EuclideanSpace ℝ (Fin 2 ⊕ Fin 2) :=
    fun _ _ _ _ ↦ WithLp.toLp 2 (fun _ ↦ 1)
  let α : ℕ → ℝ := fun t ↦ if t = 1 then 9 / 10 else 4 / 5
  let h_c : Fin 2 → ℂ := fun i ↦ if i = 0 then 1 + Complex.I else 2 + Complex.I
  let σ : ℝ := 1 / 3
  let s : EuclideanSpace ℝ (Fin 2 ⊕ Fin 2) := WithLp.toLp 2 (fun _ ↦ 2)
  let ξ : EuclideanSpace ℝ (Fin 2 ⊕ Fin 2) := WithLp.toLp 2 (fun _ ↦ 1)
  let ε : EuclideanSpace ℝ (Fin 2 ⊕ Fin 2) := WithLp.toLp 2 (fun _ ↦ 1)
  have hh : ∀ i, h_c i ≠ 0 := by
    intro i; fin_cases i
    · intro h; have hre := congrArg Complex.re h; simp [h_c] at hre
    · intro h; have hre := congrArg Complex.re h; simp [h_c] at hre
  have hh_ne : h_c 0 ≠ h_c 1 := by
    intro h; have hre := congrArg Complex.re h; simp [h_c] at hre
  have hvalid : IsValidNoiseSchedule α 2 := by
    rw [isValidNoiseSchedule_def]
    intro t ht; rw [Finset.mem_Icc] at ht
    by_cases ht1 : t = 1 <;> simp [α, ht1] <;> norm_num
  have hm : alphaBar α 1 = 1 / (1 + σ ^ 2) := by
    rw [alphaBar_one]; norm_num [α, σ]
  have hσ_ne : ∀ i, σ_φ (1 : ℝ) s i ≠ 0 := by intro i; simp [σ_φ]
  let x := jsccEncodeReparam (μ_φ 1 s) (σ_φ 1 s) ξ
  let n_c : Fin 2 → ℂ := fun i ↦ (σ : ℂ) * (h_c i / (‖h_c i‖ : ℂ)) * toComplexSymbol ε i
  have hexact : jointJSCCCDDMDecode μ_φ σ_φ dec ε_θ α h_c σ 1 1 1 1 s ξ n_c =
      dec 1 (cddmInitialState (signalWeightMatrix h_c σ) x) :=
    jointJSCCCDDMDecode_exact_of_exact_denoiser μ_φ σ_φ dec ε_θ α h_c hh σ (by norm_num) 0 hm
      (fun t ht ↦ alphaBar_pos hvalid (le_trans (Finset.mem_Icc.mp ht).2 (by decide)))
      1 1 1 s ξ ε (fun t ht ↦ by simp [ε_θ, ε])
  have hx_ne : x ≠ 0 := by
    intro h
    have h0 := congrFun (congrArg WithLp.ofLp h) (Sum.inl 0)
    simp [x, jsccEncodeReparam, μ_φ, σ_φ, s, ξ] at h0
    norm_num at h0
  have hdec_ne : dec 1 (cddmInitialState (signalWeightMatrix h_c σ) x) ≠ 0 := by
    intro h
    have h0 := congrFun (congrArg WithLp.ofLp h) (Sum.inl 0)
    have h0' : signalWeightVec h_c σ (Sum.inl 0) * x (Sum.inl 0) = 0 := by
      simpa [dec, cddmInitialState_def, signalWeightMatrix_def, Matrix.toEuclideanLin,
        Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
        Matrix.diagonal_apply] using h0
    have hws0 : signalWeightVec h_c σ (Sum.inl 0) ≠ 0 := by
      rw [signalWeightVec_inl]
      exact div_ne_zero (pow_ne_zero 2 (norm_ne_zero_iff.mpr (hh 0))) (by positivity)
    have hx0 : x (Sum.inl 0) ≠ 0 := by
      simp [x, jsccEncodeReparam, μ_φ, σ_φ, s, ξ]; norm_num
    rcases mul_eq_zero.mp h0' with h0' | h0'
    · exact hws0 h0'
    · exact hx0 h0'
  exact ⟨μ_φ, σ_φ, dec, ε_θ, α, h_c, σ, 1, 1, 1, s, ξ, ε,
    hh, hh_ne, by norm_num, hvalid, hm, hσ_ne, hx_ne, by rw [hexact]; exact hdec_ne, hexact⟩

end JointPipelineAndTraining

section SourceDiscrepancyCounterexamples

/-- Counterexample for `CDESC-v6.tex:282-287` (`\label{var-bound}`): writing both
`L_0 = \mathbb{E}[-\log p_\theta(\mathbf{x}_0 \mid \mathbf{x}_1, \mathbf{h_r})]` and
`\sum_{t=1}^m L_{t-1}` double-counts `L_0` whenever `L_0 \neq 0`. Concretely, on `Fin 1`
with `m = 2`, standard Gaussian reverse density `p_\theta(\mathbf{x}_0 \mid \mathbf{x}_1) =
\mathcal{N}(\mathbf{x}_1, I)` giving `L_0 = -\log p_\theta(0 \mid 0) = \frac{1}{2}\log(2\pi) > 0`,
and transition KL divergence `L_1 = D_{\mathrm{KL}}(\mathcal{N}(1, 1) \,\|\, \mathcal{N}(0, 1))`,
the written sum `\sum_{t=1}^2 L_{t-1}` strictly differs from the exact ELBO transition sum
`\sum_{t=2}^2 L_{t-1}`. -/
theorem erratum_eq20_summation_range_counterexample :
    let m : ℕ := 2
    let p_0 : EuclideanSpace ℝ (Fin 1) → ℝ :=
      TauCeti.Probability.multivariateGaussianPDFReal (0 : EuclideanSpace ℝ (Fin 1)) 1
    let q_1 : Measure (EuclideanSpace ℝ (Fin 1)) :=
      multivariateGaussian (WithLp.toLp 2 (fun _ ↦ 1)) 1
    let p_1 : Measure (EuclideanSpace ℝ (Fin 1)) := multivariateGaussian 0 1
    let L : ℕ → ℝ := fun k ↦
      if k = 0 then -Real.log (p_0 0) else (klDiv q_1 p_1).toReal
    0 < L 0 ∧
    (∑ t ∈ Finset.Icc 1 m, L (t - 1)) ≠ ∑ t ∈ Finset.Icc 2 m, L (t - 1) := by
  intro m p_0 q_1 p_1 L
  have hp0_val : p_0 0 = (2 * Real.pi) ^ (-(1 : ℝ) / 2) := by
    simp [p_0, TauCeti.Probability.multivariateGaussianPDFReal_def]
  have hpi_gt : (1 : ℝ) < 2 * Real.pi := by linarith [Real.two_le_pi]
  have hlog_neg : Real.log ((2 * Real.pi) ^ (-(1 : ℝ) / 2)) < 0 := by
    rw [Real.log_rpow (by positivity)]
    have hlog_pos : 0 < Real.log (2 * Real.pi) := Real.log_pos hpi_gt
    linarith
  have hL0_pos : 0 < L 0 := by
    simp only [L, ↓reduceIte, hp0_val]
    linarith
  have hL0 : L 0 ≠ 0 := hL0_pos.ne'
  refine ⟨hL0_pos, ?_⟩
  have h12 : Finset.Icc 1 2 = {1, 2} := by decide
  have h22 : Finset.Icc 2 2 = {2} := by decide
  dsimp only [m]
  rw [h12, h22]
  simp only [Finset.sum_insert, Finset.mem_singleton, OfNat.one_ne_ofNat, not_false_eq_true,
    Finset.sum_singleton, Nat.sub_self, Nat.add_one_sub_one]
  intro h
  exact hL0 (add_right_cancel (h.trans (zero_add (L 1)).symm))

/-- Counterexample for `CDESC-v6.tex:289-291` (`\label{selectm}`): under the paper's linear
schedule `α = linearNoiseSchedule 1000 0.9999 0.98`, we prove non-vacuously that there exists a
channel noise level `σ` (`0 < σ`) and a matching step `m^* ∈ {1, ..., 1000}` with
`\bar{\alpha}_{m^*} = (1 + \sigma^2)^{-1}` (`m^* = 259`), where `stepSelectionDiscrepancy α σ m^*
= 0`, `|2σ² - (1 - \bar{\alpha}_{m^*})/\bar{\alpha}_{m^*}| = σ² > 0`, and the written objective
`2σ² - (1 - \bar{\alpha}_m)/\bar{\alpha}_m` takes a strictly smaller value at `m = 1000` than at
every matching step `m` satisfying `\bar{\alpha}_m = (1 + \sigma^2)^{-1}`. -/
theorem erratum_eq21_step_selection_counterexample :
    ∃ (σ : ℝ) (m_star : ℕ),
      0 < σ ∧ m_star ∈ Finset.Icc 1 1000 ∧
      let α := linearNoiseSchedule 1000 0.9999 0.98
      alphaBar α m_star = 1 / (1 + σ ^ 2) ∧
      stepSelectionDiscrepancy α σ m_star = 0 ∧
      |2 * σ ^ 2 - noiseToSignalRatio α m_star| = σ ^ 2 ∧
      (∀ m : ℕ, alphaBar α m = 1 / (1 + σ ^ 2) →
        2 * σ ^ 2 - noiseToSignalRatio α 1000 <
          2 * σ ^ 2 - noiseToSignalRatio α m) := by
  let α := linearNoiseSchedule 1000 0.9999 0.98
  let σ : ℝ := Real.sqrt (noiseToSignalRatio α 259)
  have hvalid : IsValidNoiseSchedule α 1000 := isValidNoiseSchedule_paper_default
  have h259_lt1 : alphaBar α 259 < 1 := alphaBar_lt_one hvalid (by omega) (by omega)
  have h259_pos : 0 < alphaBar α 259 := alphaBar_pos hvalid (by omega)
  have hnts_pos : 0 < noiseToSignalRatio α 259 := by
    rw [noiseToSignalRatio_def]
    exact div_pos (sub_pos.mpr h259_lt1) h259_pos
  have hσ_pos : 0 < σ := Real.sqrt_pos.mpr hnts_pos
  have hσ_sq : σ ^ 2 = noiseToSignalRatio α 259 := Real.sq_sqrt hnts_pos.le
  have hm_star : alphaBar α 259 = 1 / (1 + σ ^ 2) := by
    rw [hσ_sq, noiseToSignalRatio_def]
    have hne : alphaBar α 259 ≠ 0 := h259_pos.ne'
    field_simp
    ring
  have hdisc : stepSelectionDiscrepancy α σ 259 = 0 :=
    (stepSelectionDiscrepancy_eq_zero_iff α σ 259 h259_pos).mpr hm_star
  have habs : |2 * σ ^ 2 - noiseToSignalRatio α 259| = σ ^ 2 := by
    rw [← hσ_sq, show 2 * σ ^ 2 - σ ^ 2 = σ ^ 2 by ring, abs_of_nonneg (sq_nonneg σ)]
  refine ⟨σ, 259, hσ_pos, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hm_star, hdisc, habs, ?_⟩
  intro m hm
  change alphaBar α m = 1 / (1 + σ ^ 2) at hm
  have hnts_m : noiseToSignalRatio α m = noiseToSignalRatio α 259 := by
    rw [noiseToSignalRatio_def, hm, ← hσ_sq]
    have hne : 1 + σ ^ 2 ≠ 0 := by positivity
    field_simp
    ring
  have hstrict : noiseToSignalRatio α 259 < noiseToSignalRatio α 1000 :=
    noiseToSignalRatio_strictMono hvalid (by omega) (by omega)
  change 2 * σ ^ 2 - noiseToSignalRatio α 1000 < 2 * σ ^ 2 - noiseToSignalRatio α m
  linarith

/-- Counterexample for `CDESC-v6.tex:349-353` (`eq. (26)`): the paper writes
`q(\mathbf{x}_{t-1} \mid \mathbf{x}_t, \mathbf{x}_0, \mathbf{h_r}) \sim \mathcal{N}(\dots, 0)`
with zero covariance for all `t`, whereas the true Markov Bayes posterior covariance factor
`\tilde{\beta}_t = \frac{1 - \bar{\alpha}_{t-1}}{1 - \bar{\alpha}_t}(1 - \alpha_t)` is strictly
positive for all `2 \le t \le T` (in particular for the paper's linear schedule at `t = 2`), so
the zero-covariance DDIM kernel `ddimReverseKernel` disagrees with `markovPosteriorKernel` on any
nontrivial channel (`W_n = I`). -/
theorem erratum_eq26_zero_posterior_variance_counterexample :
    let α := linearNoiseSchedule 1000 0.9999 0.98
    0 < markovPosteriorVar α 2 ∧
    ddimReverseKernel (κ := Fin 1 ⊕ Fin 1) α 2 0 0 ≠
      markovPosteriorKernel (κ := Fin 1 ⊕ Fin 1) α 1 2 0 0 := by
  intro α
  have hpos : 0 < markovPosteriorVar α 2 :=
    markovPosteriorVar_pos isValidNoiseSchedule_paper_default le_rfl (by omega)
  refine ⟨hpos, ?_⟩
  intro heq
  rw [ddimReverseKernel_apply, markovPosteriorKernel_apply] at heq
  have hpm0 : posteriorMean α 2 (0 : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1)) 0 = 0 := by
    rw [posteriorMean_def]; simp
  have hmpm0 : markovPosteriorMean α 2 (0 : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1)) 0 = 0 := by
    rw [markovPosteriorMean_def]; simp
  rw [hpm0, hmpm0, one_pow] at heq
  have hcov := congrArg TauCeti.covMatrix heq
  rw [TauCeti.Probability.covMatrix_multivariateGaussian 0 Matrix.PosSemidef.zero,
    TauCeti.Probability.covMatrix_multivariateGaussian 0
      (Matrix.PosSemidef.one.smul hpos.le)] at hcov
  have h00 := congrFun (congrFun hcov (Sum.inl 0)) (Sum.inl 0)
  simp [hpos.ne] at h00

end SourceDiscrepancyCounterexamples

end Papers.arxiv_2305_09161
