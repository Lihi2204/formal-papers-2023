module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amin Radbord, Italo Atzeni, Antti Tölli,
   "Enhanced Uplink Data Detection for Massive MIMO with 1-Bit ADCs: Analysis and Joint
   Detection", arXiv:2312.04183 (v3), https://arxiv.org/abs/2312.04183. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Papers.arxiv_2312_04183.ConstellationAndReceivers
public import Papers.arxiv_2312_04183.SystemModel

import PaperLib.Probability.Distributions.GaussianSign
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Trace
import TauCeti.MeasureTheory.Function.Sign
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Affine

/-!
# Expected Soft-Estimated Symbols with MRC, Proposition 1, and Appendix A

Formalizes Section III-A (Theorem 1 `\label{thm:main}`, Eqs. `\eqref{eq:Ex MRC}`,
`\eqref{eq:Crrp}`), quantized pilot covariance (Eq. `\eqref{eq:Crp}` and i.i.d. Rayleigh form
`\eqref{eq:Phi}`), and Appendix A (`\label{sec:App A}`, Proposition 1 `\label{prop1}` / Eq.
`\eqref{Prepos}`, channel whitening, and sign cross-correlation symmetries) of Amin Radbord,
Italo Atzeni, and Antti Tölli, *"Enhanced Uplink Data Detection for Massive MIMO with 1-Bit ADCs:
Analysis and Joint Detection"* (`arXiv:2312.04183v3`).

## Main declarations

* `Papers.«arxiv-2312.04183».ae_dotProduct_ne_zero_multivariateGaussian`,
  `Papers.«arxiv-2312.04183».integrable_sign_dotProduct_mul_sign_dotProduct_multivariateGaussian`,
  `Papers.«arxiv-2312.04183».integral_sign_dotProduct_mul_sign_dotProduct_multivariateGaussian`:
  almost-sure nonvanishing, integrability, and Proposition 1 (`\label{prop1}`, Eq.
  `\eqref{Prepos}`).
* `Papers.«arxiv-2312.04183».ChannelNoiseIdx`,
  `Papers.«arxiv-2312.04183».map_whitened_properComplexGaussianMeasure_eq_channelNoiseLaw`:
  joint $\mathcal{CN}(\mathbf{0}, \mathbf{I})$ whitening via $\mathbf{C}_{\mathbf{h}}^{1/2}$.
* `Papers.«arxiv-2312.04183».integral_sign_data_re_mul_pilot_re_eq_im_mul_im`,
  `Papers.«arxiv-2312.04183».integral_sign_data_im_mul_pilot_re_eq_neg_re_mul_im`,
  `Papers.«arxiv-2312.04183».integral_sign_pilot_re_mul_pilot_re_eq_im_mul_im`,
  `Papers.«arxiv-2312.04183».integral_sign_pilot_re_mul_pilot_im_eq_neg_im_mul_re`:
  Appendix A sign cross-correlation symmetries (`\eqref{eq:Er_m rp_n,u (1)}`,
  `\eqref{eq:Erp_mu rp_nv (1)}`).
* `Papers.«arxiv-2312.04183».integrable_quantizedPilotVec_mul_star`,
  `Papers.«arxiv-2312.04183».integral_quantizedPilotVec_mul_star_eq_closedForm`,
  `Papers.«arxiv-2312.04183».integral_quantizedPilotVec_mul_star_iidRayleigh`,
  `Papers.«arxiv-2312.04183».integrable_quantizedDataVec_mul_star_quantizedPilotVec`,
  `Papers.«arxiv-2312.04183».integral_quantizedDataVec_mul_star_quantizedPilotVec_eq_closedForm`:
  closed-form covariance identities for $\mathbf{C}_{\mathbf{r}_{\mathrm{p}}}$ and
  $\mathbf{C}_{\mathbf{r}\mathbf{r}_{\mathrm{p}}}$.
* `Papers.«arxiv-2312.04183».expectedSoftSymbolMRC`,
  `Papers.«arxiv-2312.04183».expectedSoftSymbolMRC_eq_formula`,
  `Papers.«arxiv-2312.04183».expectedSoftSymbolMRC_canonical_eq_formula`:
  Theorem 1 (`\label{thm:main}`, Eq. `\eqref{eq:Ex MRC}`).
* `Papers.«arxiv-2312.04183».witnessChannelCov`, `Papers.«arxiv-2312.04183».witnessPilotMat`,
  `Papers.«arxiv-2312.04183».witnessTransmitVec`,
  `Papers.«arxiv-2312.04183».mrcExpectation_nonvacuity_witness`:
  intended-domain non-vacuity witness on $K = M = \tau = 2$.
-/

public section

noncomputable section

namespace Papers.arxiv_2312_04183

open scoped Matrix ComplexConjugate Real ComplexOrder MatrixOrder
open Matrix Complex Real MeasureTheory ProbabilityTheory TauCeti TauCeti.Probability

/-! ### Proposition 1: Real Multivariate Gaussian Sign Correlation -/

private lemma abs_sign_le_one (r : ℝ) : |Real.sign r| ≤ 1 := by
  rcases Real.sign_apply_eq r with h | h | h <;> simp [h]

private lemma sign_mul_of_pos {c r : ℝ} (hc : 0 < c) : Real.sign (c * r) = Real.sign r := by
  rcases lt_trichotomy r 0 with hr | rfl | hr
  · rw [Real.sign_of_neg (mul_neg_of_pos_of_neg hc hr), Real.sign_of_neg hr]
  · simp
  · rw [Real.sign_of_pos (mul_pos hc hr), Real.sign_of_pos hr]

private lemma dotProduct_ofLp_eq_inner {ι : Type*} [Fintype ι] (a : ι → ℝ)
    (z : EuclideanSpace ℝ ι) : a ⬝ᵥ z.ofLp = inner ℝ (WithLp.toLp 2 a) z := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]; simp

private lemma measurable_dotProduct_ofLp {ι : Type*} [Fintype ι] (a : ι → ℝ) :
    Measurable fun z : EuclideanSpace ℝ ι ↦ a ⬝ᵥ z.ofLp :=
  Finset.measurable_sum _ fun i _ ↦
    measurable_const.mul (PiLp.continuous_apply 2 (fun _ : ι ↦ ℝ) i).measurable

private lemma norm_toLp_eq_sqrt_dotProduct {ι : Type*} [Fintype ι] (a : ι → ℝ) :
    ‖WithLp.toLp 2 a‖ = √(a ⬝ᵥ a) := by
  have hsq : ‖WithLp.toLp 2 a‖ ^ 2 = a ⬝ᵥ a := by
    rw [EuclideanSpace.norm_sq_eq]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [Real.norm_eq_abs, sq]
  rw [← Real.sqrt_sq (norm_nonneg _), hsq]

private lemma toLp_ne_zero_of_ne_zero {ι : Type*} {a : ι → ℝ} (ha : a ≠ 0) :
    WithLp.toLp 2 a ≠ 0 :=
  fun h ↦ ha (funext fun i ↦ congrArg (fun v : EuclideanSpace ℝ ι ↦ v i) h)

/-- For $\gamma > 0$ and $\mathbf{a} \neq \mathbf{0}$, $\mathbf{a}^{\mathrm{T}} \boldsymbol{\zeta}
\neq 0$ almost surely under $\boldsymbol{\zeta} \sim \mathcal{N}(\mathbf{0}, \gamma \mathbf{I})$.
-/
theorem ae_dotProduct_ne_zero_multivariateGaussian {ι : Type*} [Fintype ι] [DecidableEq ι]
    {γ : ℝ} (hγ : 0 < γ) {a : ι → ℝ} (ha : a ≠ 0) :
    ∀ᵐ z ∂multivariateGaussian 0 (γ • (1 : Matrix ι ι ℝ)), a ⬝ᵥ z.ofLp ≠ 0 := by
  rw [← map_smul_stdGaussian_eq_multivariateGaussian hγ.le]
  have hm : Measurable (fun g : EuclideanSpace ℝ ι ↦ √γ • g) := by fun_prop
  have hs : MeasurableSet {z : EuclideanSpace ℝ ι | a ⬝ᵥ z.ofLp ≠ 0} :=
    ((measurableSet_singleton (0 : ℝ)).preimage (measurable_dotProduct_ofLp a)).compl
  refine (ae_map_iff hm.aemeasurable hs).mpr ?_
  filter_upwards [ae_inner_ne_zero_stdGaussian (toLp_ne_zero_of_ne_zero ha)] with g hg
  rw [dotProduct_ofLp_eq_inner, real_inner_smul_right]
  exact mul_ne_zero (Real.sqrt_ne_zero'.mpr hγ) hg

/-- For any $\gamma \in \mathbb{R}$ and $\mathbf{a}_1, \mathbf{a}_2 \in \mathbb{R}^N$,
$\mathrm{sgn}(\mathbf{a}_1^{\mathrm{T}} \mathbf{z})\,\mathrm{sgn}(\mathbf{a}_2^{\mathrm{T}}
\mathbf{z})$ is Bochner integrable under $\mathcal{N}(\mathbf{0}, \gamma \mathbf{I})$. -/
theorem integrable_sign_dotProduct_mul_sign_dotProduct_multivariateGaussian
    {ι : Type*} [Fintype ι] [DecidableEq ι] (γ : ℝ) (a₁ a₂ : ι → ℝ) :
    Integrable
      (fun z : EuclideanSpace ℝ ι ↦ Real.sign (a₁ ⬝ᵥ z.ofLp) * Real.sign (a₂ ⬝ᵥ z.ofLp))
      (multivariateGaussian 0 (γ • (1 : Matrix ι ι ℝ))) := by
  refine Integrable.of_bound ?_ 1 (Filter.Eventually.of_forall fun z ↦ ?_)
  · exact ((TauCeti.measurable_real_sign.comp (measurable_dotProduct_ofLp a₁)).mul
      (TauCeti.measurable_real_sign.comp (measurable_dotProduct_ofLp a₂))).aestronglyMeasurable
  · rw [Real.norm_eq_abs, abs_mul]
    nlinarith [abs_sign_le_one (a₁ ⬝ᵥ z.ofLp), abs_sign_le_one (a₂ ⬝ᵥ z.ofLp),
      abs_nonneg (Real.sign (a₁ ⬝ᵥ z.ofLp)), abs_nonneg (Real.sign (a₂ ⬝ᵥ z.ofLp))]

/-- **Proposition 1 (`\label{prop1}`, Eq. `\eqref{Prepos}`)**: for
$\boldsymbol{\zeta} \sim \mathcal{N}(\mathbf{0}, \gamma \mathbf{I})$ with $\gamma > 0$ and
nonzero $\mathbf{a}_1, \mathbf{a}_2 \in \mathbb{R}^N$,
$\mathbb{E}[\mathrm{sgn}(\mathbf{a}_1^{\mathrm{T}} \boldsymbol{\zeta})\,
\mathrm{sgn}(\mathbf{a}_2^{\mathrm{T}} \boldsymbol{\zeta})] =
\Omega\Big(\frac{\mathbf{a}_1^{\mathrm{T}} \mathbf{a}_2}{\|\mathbf{a}_1\|\,\|\mathbf{a}_2\|}\Big)$.
-/
theorem integral_sign_dotProduct_mul_sign_dotProduct_multivariateGaussian
    {ι : Type*} [Fintype ι] [DecidableEq ι] {γ : ℝ} (hγ : 0 < γ)
    {a₁ a₂ : ι → ℝ} (ha₁ : a₁ ≠ 0) (ha₂ : a₂ ≠ 0) :
    ∫ z : EuclideanSpace ℝ ι, Real.sign (a₁ ⬝ᵥ z.ofLp) * Real.sign (a₂ ⬝ᵥ z.ofLp)
        ∂multivariateGaussian 0 (γ • (1 : Matrix ι ι ℝ)) =
      omegaArcsin ((a₁ ⬝ᵥ a₂) / (√(a₁ ⬝ᵥ a₁) * √(a₂ ⬝ᵥ a₂))) := by
  have hm_tgt : AEStronglyMeasurable
      (fun z : EuclideanSpace ℝ ι ↦ Real.sign (a₁ ⬝ᵥ z.ofLp) * Real.sign (a₂ ⬝ᵥ z.ofLp))
      ((stdGaussian (EuclideanSpace ℝ ι)).map (fun g ↦ √γ • g)) := by
    rw [map_smul_stdGaussian_eq_multivariateGaussian hγ.le]
    exact (integrable_sign_dotProduct_mul_sign_dotProduct_multivariateGaussian γ a₁ a₂).1
  rw [← map_smul_stdGaussian_eq_multivariateGaussian hγ.le,
    integral_map (by fun_prop : Measurable (fun g : EuclideanSpace ℝ ι ↦ √γ • g)).aemeasurable
      hm_tgt]
  have hfun : (fun g : EuclideanSpace ℝ ι ↦
      Real.sign (a₁ ⬝ᵥ (√γ • g).ofLp) * Real.sign (a₂ ⬝ᵥ (√γ • g).ofLp)) =
      fun g ↦ Real.sign (inner ℝ (WithLp.toLp 2 a₁) g) *
        Real.sign (inner ℝ (WithLp.toLp 2 a₂) g) := funext fun g ↦ by
    rw [dotProduct_ofLp_eq_inner a₁, dotProduct_ofLp_eq_inner a₂, real_inner_smul_right,
      real_inner_smul_right, sign_mul_of_pos (Real.sqrt_pos.mpr hγ),
      sign_mul_of_pos (Real.sqrt_pos.mpr hγ)]
  rw [hfun, integral_sign_inner_mul_sign_inner_stdGaussian
      (toLp_ne_zero_of_ne_zero ha₁) (toLp_ne_zero_of_ne_zero ha₂),
    ← omegaArcsin_def, ← dotProduct_ofLp_eq_inner, norm_toLp_eq_sqrt_dotProduct,
    norm_toLp_eq_sqrt_dotProduct]

/-! ### Boundedness, Measurability, and Integrability of Quantized Products -/

/-- Magnitude bound $|Q(z)| \le 2 \sqrt{\frac{\rho K + 1}{2}}$ for the 1-bit scalar quantizer. -/
theorem norm_oneBitQuantizeScalar_le (ρ : ℝ) (K : ℕ) (z : ℂ) :
    ‖oneBitQuantizeScalar ρ K z‖ ≤ 2 * oneBitScale ρ K := by
  have hs : ∀ r : ℝ, |oneBitScale ρ K * Real.sign r| ≤ oneBitScale ρ K := fun r ↦ by
    rw [abs_mul, abs_of_nonneg (oneBitScale_nonneg ρ K)]
    exact mul_le_of_le_one_right (oneBitScale_nonneg ρ K) (abs_sign_le_one r)
  calc ‖oneBitQuantizeScalar ρ K z‖
      ≤ |(oneBitQuantizeScalar ρ K z).re| + |(oneBitQuantizeScalar ρ K z).im| :=
        Complex.norm_le_abs_re_add_abs_im _
    _ = |oneBitScale ρ K * Real.sign z.re| + |oneBitScale ρ K * Real.sign z.im| := by
        rw [oneBitQuantizeScalar_re, oneBitQuantizeScalar_im]
    _ ≤ oneBitScale ρ K + oneBitScale ρ K := add_le_add (hs z.re) (hs z.im)
    _ = 2 * oneBitScale ρ K := by ring

/-- Measurability of the complex 1-bit scalar quantizer `oneBitQuantizeScalar ρ K`. -/
theorem measurable_oneBitQuantizeScalar (ρ : ℝ) (K : ℕ) :
    Measurable (oneBitQuantizeScalar ρ K) := by
  have hfun : oneBitQuantizeScalar ρ K = fun z ↦ (oneBitScale ρ K : ℂ) *
      ((Real.sign z.re : ℂ) + (Real.sign z.im : ℂ) * Complex.I) :=
    funext fun z ↦ by rw [oneBitQuantizeScalar_def]; congr 1; exact Complex.ext (by simp) (by simp)
  rw [hfun]
  exact measurable_const.mul ((Complex.continuous_ofReal.measurable.comp
      (TauCeti.measurable_real_sign.comp Complex.continuous_re.measurable)).add
    ((Complex.continuous_ofReal.measurable.comp
      (TauCeti.measurable_real_sign.comp Complex.continuous_im.measurable)).mul measurable_const))

private lemma measurable_receivedPilotVec_apply (ρ : ℝ) {M_idx K_idx τ_idx : Type*}
    [Fintype K_idx] [Fintype M_idx] [DecidableEq M_idx] (P : Matrix τ_idx K_idx ℂ)
    (p : τ_idx × M_idx) :
    Measurable fun ω : (K_idx × M_idx → ℂ) × (τ_idx × M_idx → ℂ) × (M_idx → ℂ) ↦
      receivedPilotVec ρ P ω.1 ω.2.1 p := by
  have hfun : (fun ω : (K_idx × M_idx → ℂ) × (τ_idx × M_idx → ℂ) × (M_idx → ℂ) ↦
      receivedPilotVec ρ P ω.1 ω.2.1 p) = fun ω ↦ (√ρ : ℂ) * (∑ q : K_idx × M_idx,
        (kroneckerPilot M_idx P).map star p q * ω.1 q) + ω.2.1 p :=
    funext fun ω ↦ by rw [receivedPilotVec_def]; simp [Matrix.mulVec, dotProduct]
  rw [hfun]
  exact (measurable_const.mul (Finset.measurable_sum _ fun q _ ↦
    measurable_const.mul ((measurable_pi_apply q).comp measurable_fst))).add
    ((measurable_pi_apply p).comp (measurable_fst.comp measurable_snd))

private lemma measurable_receivedDataVec_apply (ρ : ℝ) {M_idx K_idx τ_idx : Type*}
    [Fintype K_idx] (x : K_idx → ℂ) (m : M_idx) :
    Measurable fun ω : (K_idx × M_idx → ℂ) × (τ_idx × M_idx → ℂ) × (M_idx → ℂ) ↦
      receivedDataVec ρ (vecInv ω.1) x ω.2.2 m := by
  have hfun : (fun ω : (K_idx × M_idx → ℂ) × (τ_idx × M_idx → ℂ) × (M_idx → ℂ) ↦
      receivedDataVec ρ (vecInv ω.1) x ω.2.2 m) =
      fun ω ↦ (√ρ : ℂ) * (∑ k : K_idx, ω.1 (k, m) * x k) + ω.2.2 m :=
    funext fun ω ↦ by rw [receivedDataVec_apply]; simp [Matrix.mulVec, dotProduct, vecInv_apply]
  rw [hfun]
  exact (measurable_const.mul (Finset.measurable_sum _ fun k _ ↦
    ((measurable_pi_apply (k, m)).comp measurable_fst).mul measurable_const)).add
    ((measurable_pi_apply m).comp (measurable_snd.comp measurable_snd))

private lemma measurable_quantized_pair {α : Type*} [MeasurableSpace α] (ρ : ℝ) (K : ℕ)
    {f₁ f₂ : α → ℂ} (hf₁ : Measurable f₁) (hf₂ : Measurable f₂) :
    Measurable fun a ↦ oneBitQuantizeScalar ρ K (f₁ a) * star (oneBitQuantizeScalar ρ K (f₂ a)) :=
  ((measurable_oneBitQuantizeScalar ρ K).comp hf₁).mul
    (continuous_star.measurable.comp ((measurable_oneBitQuantizeScalar ρ K).comp hf₂))

private lemma integrable_quantized_pair {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsFiniteMeasure μ] (ρ : ℝ) (K : ℕ) {f₁ f₂ : α → ℂ}
    (hf₁ : Measurable f₁) (hf₂ : Measurable f₂) :
    Integrable (fun a ↦ oneBitQuantizeScalar ρ K (f₁ a) * star (oneBitQuantizeScalar ρ K (f₂ a)))
      μ := by
  refine Integrable.of_bound (measurable_quantized_pair ρ K hf₁ hf₂).aestronglyMeasurable
    ((2 * oneBitScale ρ K) ^ 2) (Filter.Eventually.of_forall fun a ↦ ?_)
  rw [norm_mul, norm_star, sq]
  exact mul_le_mul (norm_oneBitQuantizeScalar_le ρ K _) (norm_oneBitQuantizeScalar_le ρ K _)
    (norm_nonneg _) (by positivity [oneBitScale_nonneg ρ K])

/-- Bochner integrability of each entry $r_{\mathrm{p}, p} r_{\mathrm{p}, q}^*$ under
`channelNoiseLaw C_h`. -/
theorem integrable_quantizedPilotVec_mul_star (ρ : ℝ) (K : ℕ) {M_idx K_idx τ_idx : Type*}
    [Fintype K_idx] [Fintype M_idx] [Fintype τ_idx]
    [DecidableEq K_idx] [DecidableEq M_idx] [DecidableEq τ_idx]
    (C_h : K_idx → Matrix M_idx M_idx ℂ) (P : Matrix τ_idx K_idx ℂ) (p q : τ_idx × M_idx) :
    Integrable
      (fun ω : (K_idx × M_idx → ℂ) × (τ_idx × M_idx → ℂ) × (M_idx → ℂ) ↦
        quantizedPilotVec ρ K (receivedPilotVec ρ P ω.1 ω.2.1) p *
          star (quantizedPilotVec ρ K (receivedPilotVec ρ P ω.1 ω.2.1) q))
      (channelNoiseLaw C_h) := by
  simp_rw [quantizedPilotVec_apply]
  exact integrable_quantized_pair (channelNoiseLaw C_h) ρ K
    (measurable_receivedPilotVec_apply ρ P p) (measurable_receivedPilotVec_apply ρ P q)

/-- Bochner integrability of each cross-covariance entry $r_m r_{\mathrm{p}, p}^*$ under
`channelNoiseLaw C_h`. -/
theorem integrable_quantizedDataVec_mul_star_quantizedPilotVec (ρ : ℝ) (K : ℕ)
    {M_idx K_idx τ_idx : Type*} [Fintype K_idx] [Fintype M_idx] [Fintype τ_idx]
    [DecidableEq K_idx] [DecidableEq M_idx] [DecidableEq τ_idx]
    (C_h : K_idx → Matrix M_idx M_idx ℂ) (P : Matrix τ_idx K_idx ℂ) (x : K_idx → ℂ)
    (m : M_idx) (p : τ_idx × M_idx) :
    Integrable
      (fun ω : (K_idx × M_idx → ℂ) × (τ_idx × M_idx → ℂ) × (M_idx → ℂ) ↦
        quantizedDataVec ρ K (receivedDataVec ρ (vecInv ω.1) x ω.2.2) m *
          star (quantizedPilotVec ρ K (receivedPilotVec ρ P ω.1 ω.2.1) p))
      (channelNoiseLaw C_h) := by
  simp_rw [quantizedDataVec_apply, quantizedPilotVec_apply]
  exact integrable_quantized_pair (channelNoiseLaw C_h) ρ K
    (measurable_receivedDataVec_apply (τ_idx := τ_idx) ρ x m)
    (measurable_receivedPilotVec_apply ρ P p)

/-! ### Appendix A Channel Whitening and Linear Gaussian Form -/

/-- Stacked index type for the whitened channel $\bar{\mathbf{h}}$, pilot AWGN
$\mathbf{z}_{\mathrm{p}}$, and data AWGN $\mathbf{z}$ on a single standard proper complex Gaussian
vector. -/
abbrev ChannelNoiseIdx (K_idx M_idx τ_idx : Type*) :=
  (K_idx × M_idx) ⊕ ((τ_idx × M_idx) ⊕ M_idx)

private lemma measurable_whitening_map {K_idx M_idx τ_idx : Type*}
    [Fintype K_idx] [Fintype M_idx] [DecidableEq K_idx] (S : K_idx → Matrix M_idx M_idx ℂ) :
    Measurable fun w : ChannelNoiseIdx K_idx M_idx τ_idx → ℂ ↦
      (channelBlockCov S *ᵥ (w ∘ Sum.inl), w ∘ Sum.inr ∘ Sum.inl, w ∘ Sum.inr ∘ Sum.inr) :=
  (Measurable.of_eval fun _ ↦ Finset.measurable_sum _ fun q _ ↦
    measurable_const.mul (measurable_pi_apply (Sum.inl q))).prodMk
    ((Measurable.of_eval fun p ↦ measurable_pi_apply (Sum.inr (Sum.inl p))).prodMk
      (Measurable.of_eval fun m ↦ measurable_pi_apply (Sum.inr (Sum.inr m))))

private lemma map_prod_map_sigmaFinite {α β γ δ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] [MeasurableSpace δ] {f : α → β} {g : γ → δ}
    (μa : Measure α) (μc : Measure γ) [SigmaFinite μc] (hf : Measurable f) (hg : Measurable g) :
    (μa.map f).prod (μc.map g) = (μa.prod μc).map (Prod.map f g) :=
  Measure.map_prod_map μa μc hf hg

/-- **Appendix A whitening**: pushing $\mathcal{CN}(\mathbf{0}, \mathbf{I})$ on
`ChannelNoiseIdx K_idx M_idx τ_idx → ℂ` forward by the block-diagonal `CFC.sqrt` whitening map
recovers `channelNoiseLaw C_h` when each $\mathbf{C}_{\mathbf{h}_k}$ is positive semidefinite. -/
theorem map_whitened_properComplexGaussianMeasure_eq_channelNoiseLaw
    {K_idx M_idx τ_idx : Type*} [Fintype K_idx] [Fintype M_idx] [Fintype τ_idx]
    [DecidableEq K_idx] [DecidableEq M_idx] [DecidableEq τ_idx]
    {C_h : K_idx → Matrix M_idx M_idx ℂ} (hC : ∀ k, (C_h k).PosSemidef) :
    (properComplexGaussianMeasure (0 : ChannelNoiseIdx K_idx M_idx τ_idx → ℂ) 1).map
        (fun w ↦ (channelBlockCov (fun k ↦ CFC.sqrt (C_h k)) *ᵥ (w ∘ Sum.inl),
          w ∘ Sum.inr ∘ Sum.inl, w ∘ Sum.inr ∘ Sum.inr)) =
      channelNoiseLaw C_h := by
  let f₁ : (K_idx × M_idx → ℂ) → (K_idx × M_idx → ℂ) :=
    fun h_bar ↦ channelBlockCov (fun k ↦ CFC.sqrt (C_h k)) *ᵥ h_bar
  let f₂ : ((τ_idx × M_idx) ⊕ M_idx → ℂ) → (τ_idx × M_idx → ℂ) × (M_idx → ℂ) :=
    fun u ↦ (u ∘ Sum.inl, u ∘ Sum.inr)
  have hm_split : Measurable (fun w : ChannelNoiseIdx K_idx M_idx τ_idx → ℂ ↦
      (w ∘ Sum.inl, w ∘ Sum.inr)) :=
    (Measurable.of_eval fun p ↦ measurable_pi_apply (Sum.inl p)).prodMk
      (Measurable.of_eval fun q ↦ measurable_pi_apply (Sum.inr q))
  have hm_f₁ : Measurable f₁ := Measurable.of_eval fun _ ↦
    Finset.measurable_sum _ fun q _ ↦ measurable_const.mul (measurable_pi_apply q)
  have hm_f₂ : Measurable f₂ := (Measurable.of_eval fun p ↦ measurable_pi_apply (Sum.inl p)).prodMk
    (Measurable.of_eval fun m ↦ measurable_pi_apply (Sum.inr m))
  rw [show (fun w : ChannelNoiseIdx K_idx M_idx τ_idx → ℂ ↦
      (channelBlockCov (fun k ↦ CFC.sqrt (C_h k)) *ᵥ (w ∘ Sum.inl),
        w ∘ Sum.inr ∘ Sum.inl, w ∘ Sum.inr ∘ Sum.inr)) =
      (Prod.map f₁ f₂) ∘ (fun w ↦ (w ∘ Sum.inl, w ∘ Sum.inr)) from rfl,
    ← Measure.map_map (hm_f₁.prodMap hm_f₂) hm_split, map_sumSplit_properComplexGaussianMeasure_one,
    ← map_prod_map_sigmaFinite (properComplexGaussianMeasure (0 : K_idx × M_idx → ℂ) 1)
      (properComplexGaussianMeasure (0 : (τ_idx × M_idx) ⊕ M_idx → ℂ) 1) hm_f₁ hm_f₂,
    map_channelBlockSqrt_properComplexGaussianMeasure hC,
    map_sumSplit_properComplexGaussianMeasure_one,
    ← pilotNoiseLaw_def, ← dataNoiseLaw_def, ← channelNoiseLaw_def]

private def linPart (b : Bool) (z : ℂ) : ℝ := if b then z.im else z.re

private def linCoeffVec {K_idx M_idx τ_idx : Type*} (c : K_idx × M_idx → ℂ)
    (j₀ : (τ_idx × M_idx) ⊕ M_idx) (b : Bool) [DecidableEq τ_idx] [DecidableEq M_idx] :
    ChannelNoiseIdx K_idx M_idx τ_idx ⊕ ChannelNoiseIdx K_idx M_idx τ_idx → ℝ :=
  if b then Sum.elim (Sum.elim (fun p ↦ (c p).im) (fun _ ↦ 0))
      (Sum.elim (fun p ↦ (c p).re) (fun j ↦ if j = j₀ then 1 else 0))
  else Sum.elim (Sum.elim (fun p ↦ (c p).re) (fun j ↦ if j = j₀ then 1 else 0))
      (Sum.elim (fun p ↦ -(c p).im) (fun _ ↦ 0))

private def linSignal {K_idx M_idx τ_idx : Type*} [Fintype K_idx] [Fintype M_idx]
    (c : K_idx × M_idx → ℂ) (j₀ : (τ_idx × M_idx) ⊕ M_idx)
    (w : ChannelNoiseIdx K_idx M_idx τ_idx → ℂ) : ℂ :=
  ∑ p : K_idx × M_idx, c p * w (Sum.inl p) + w (Sum.inr j₀)

private lemma linCoeffVec_ne_zero {K_idx M_idx τ_idx : Type*} [DecidableEq τ_idx]
    [DecidableEq M_idx] (c : K_idx × M_idx → ℂ) (j₀ : (τ_idx × M_idx) ⊕ M_idx) (b : Bool) :
    linCoeffVec c j₀ b ≠ 0 := fun h ↦ by
  cases b
  · have h1 := congrFun h (Sum.inl (Sum.inr j₀)); simp [linCoeffVec] at h1
  · have h1 := congrFun h (Sum.inr (Sum.inr j₀)); simp [linCoeffVec] at h1

private lemma sum_channelNoiseIdx_pair {K_idx M_idx τ_idx : Type*}
    [Fintype K_idx] [Fintype M_idx] [Fintype τ_idx]
    (f : ChannelNoiseIdx K_idx M_idx τ_idx ⊕ ChannelNoiseIdx K_idx M_idx τ_idx → ℝ) :
    ∑ x, f x = ((∑ p : K_idx × M_idx, f (Sum.inl (Sum.inl p))) +
        (∑ j : (τ_idx × M_idx) ⊕ M_idx, f (Sum.inl (Sum.inr j)))) +
      ((∑ p : K_idx × M_idx, f (Sum.inr (Sum.inl p))) +
        (∑ j : (τ_idx × M_idx) ⊕ M_idx, f (Sum.inr (Sum.inr j)))) := by
  rw [Fintype.sum_sum_type]; congr 1 <;> exact Fintype.sum_sum_type _

private lemma linPart_linSignal_eq_dotProduct {K_idx M_idx τ_idx : Type*} [Fintype K_idx]
    [Fintype M_idx] [Fintype τ_idx] [DecidableEq τ_idx] [DecidableEq M_idx] (b : Bool)
    (c : K_idx × M_idx → ℂ) (j₀ : (τ_idx × M_idx) ⊕ M_idx)
    (w : ChannelNoiseIdx K_idx M_idx τ_idx → ℂ) :
    linPart b (linSignal c j₀ w) = linCoeffVec c j₀ b ⬝ᵥ
      (complexToRealEuclidean (ChannelNoiseIdx K_idx M_idx τ_idx) w).ofLp := by
  rw [dotProduct, sum_channelNoiseIdx_pair]
  cases b
  · rw [linPart, ite_eq_right Bool.false_ne_true, linSignal, Complex.add_re, Complex.re_sum]
    simp only [ofLp_complexToRealEuclidean, complexToRealPi_apply, Sum.elim_inl, Sum.elim_inr,
      linCoeffVec, Bool.false_eq_true, ↓reduceIte, Complex.mul_re, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, Finset.sum_const_zero, add_zero]
    simp_rw [sub_eq_add_neg, Finset.sum_add_distrib, ← neg_mul]; ring
  · rw [linPart, ite_eq_left rfl, linSignal, Complex.add_im, Complex.im_sum]
    simp only [ofLp_complexToRealEuclidean, complexToRealPi_apply, Sum.elim_inl, Sum.elim_inr,
      linCoeffVec, ↓reduceIte, Complex.mul_im, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
      Finset.mem_univ, Finset.sum_const_zero, add_zero, Finset.sum_add_distrib]; ring

private lemma sum_ite_delta_eq {α : Type*} [Fintype α] [DecidableEq α] (j₁ j₂ : α) :
    (∑ j : α, (if j = j₁ then (1 : ℝ) else 0) * (if j = j₂ then 1 else 0)) =
      if j₁ = j₂ then 1 else 0 := by
  by_cases h : j₁ = j₂ <;> simp [h, Ne.symm]

private lemma dotProduct_linCoeffVec_self {K_idx M_idx τ_idx : Type*} [Fintype K_idx]
    [Fintype M_idx] [Fintype τ_idx] [DecidableEq τ_idx] [DecidableEq M_idx]
    (c : K_idx × M_idx → ℂ) (j : (τ_idx × M_idx) ⊕ M_idx) (b : Bool) :
    linCoeffVec c j b ⬝ᵥ linCoeffVec c j b = ∑ p : K_idx × M_idx, Complex.normSq (c p) + 1 := by
  rw [dotProduct, sum_channelNoiseIdx_pair]
  cases b <;> simp only [linCoeffVec, Bool.false_eq_true, ↓reduceIte, Sum.elim_inl, Sum.elim_inr,
      mul_zero, Finset.sum_const_zero, add_zero, sum_ite_delta_eq, neg_mul_neg] <;>
    · have hsum : (∑ p : K_idx × M_idx, (c p).re * (c p).re) +
          ∑ p : K_idx × M_idx, (c p).im * (c p).im = ∑ p : K_idx × M_idx, Complex.normSq (c p) := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun p _ ↦ by rw [Complex.normSq_apply]
      linarith [hsum]

private lemma dotProduct_linCoeffVec {K_idx M_idx τ_idx : Type*} [Fintype K_idx]
    [Fintype M_idx] [Fintype τ_idx] [DecidableEq τ_idx] [DecidableEq M_idx]
    (b₁ b₂ : Bool) (c₁ c₂ : K_idx × M_idx → ℂ) (j₁ j₂ : (τ_idx × M_idx) ⊕ M_idx) :
    linCoeffVec c₁ j₁ b₁ ⬝ᵥ linCoeffVec c₂ j₂ b₂ =
      let z := ∑ p : K_idx × M_idx, c₁ p * star (c₂ p) + if j₁ = j₂ then (1 : ℂ) else 0
      match b₁, b₂ with
      | false, false => z.re | true, true => z.re
      | true, false => z.im | false, true => -z.im := by
  have hre : ((if j₁ = j₂ then (1 : ℂ) else 0)).re = if j₁ = j₂ then 1 else 0 := by
    by_cases h : j₁ = j₂ <;> simp [h]
  have him : ((if j₁ = j₂ then (1 : ℂ) else 0)).im = 0 := by
    by_cases h : j₁ = j₂ <;> simp [h]
  rw [dotProduct, sum_channelNoiseIdx_pair]
  cases b₁ <;> cases b₂ <;>
    simp only [linCoeffVec, Bool.false_eq_true, ↓reduceIte, Sum.elim_inl, Sum.elim_inr,
      zero_mul, mul_zero, Finset.sum_const_zero, add_zero, sum_ite_delta_eq,
      Complex.add_re, Complex.add_im, Complex.re_sum, Complex.im_sum, Complex.mul_re,
      Complex.mul_im, Complex.star_def, Complex.conj_re, Complex.conj_im, mul_neg, neg_mul,
      neg_neg, sub_neg_eq_add, Finset.sum_add_distrib, Finset.sum_neg_distrib, hre, him] <;> ring

private lemma integral_sign_dot_channelNoiseIdx {K_idx M_idx τ_idx : Type*}
    [Fintype K_idx] [Fintype M_idx] [Fintype τ_idx]
    [DecidableEq K_idx] [DecidableEq M_idx] [DecidableEq τ_idx]
    (a₁ a₂ : ChannelNoiseIdx K_idx M_idx τ_idx ⊕ ChannelNoiseIdx K_idx M_idx τ_idx → ℝ)
    (ha₁ : a₁ ≠ 0) (ha₂ : a₂ ≠ 0) :
    ∫ w : ChannelNoiseIdx K_idx M_idx τ_idx → ℂ,
        Real.sign (a₁ ⬝ᵥ (complexToRealEuclidean (ChannelNoiseIdx K_idx M_idx τ_idx) w).ofLp) *
          Real.sign (a₂ ⬝ᵥ (complexToRealEuclidean (ChannelNoiseIdx K_idx M_idx τ_idx) w).ofLp)
        ∂properComplexGaussianMeasure (0 : ChannelNoiseIdx K_idx M_idx τ_idx → ℂ) 1 =
      omegaArcsin ((a₁ ⬝ᵥ a₂) / (√(a₁ ⬝ᵥ a₁) * √(a₂ ⬝ᵥ a₂))) := by
  let e := complexToRealEuclidean (ChannelNoiseIdx K_idx M_idx τ_idx)
  have he : (properComplexGaussianMeasure (0 : ChannelNoiseIdx K_idx M_idx τ_idx → ℂ) 1).map e =
      multivariateGaussian 0 ((2⁻¹ : ℝ) • 1) := by
    rw [map_complexToRealEuclidean_properComplexGaussianMeasure_one,
      map_smul_stdGaussian_eq_multivariateGaussian (by norm_num), one_div]
  have hm_tgt : AEStronglyMeasurable
      (fun z : EuclideanSpace ℝ
          (ChannelNoiseIdx K_idx M_idx τ_idx ⊕ ChannelNoiseIdx K_idx M_idx τ_idx) ↦
        Real.sign (a₁ ⬝ᵥ z.ofLp) * Real.sign (a₂ ⬝ᵥ z.ofLp))
      ((properComplexGaussianMeasure (0 : ChannelNoiseIdx K_idx M_idx τ_idx → ℂ) 1).map e) := by
    rw [he]
    exact (integrable_sign_dotProduct_mul_sign_dotProduct_multivariateGaussian (2⁻¹) a₁ a₂).1
  have hmap := integral_map e.continuous.measurable.aemeasurable hm_tgt
  rw [he, integral_sign_dotProduct_mul_sign_dotProduct_multivariateGaussian (by norm_num) ha₁ ha₂]
    at hmap
  exact hmap.symm

private lemma measurable_linSignal {K_idx M_idx τ_idx : Type*} [Fintype K_idx] [Fintype M_idx]
    (c : K_idx × M_idx → ℂ) (j₀ : (τ_idx × M_idx) ⊕ M_idx) :
    Measurable (linSignal (τ_idx := τ_idx) c j₀) :=
  (Finset.measurable_sum _ fun p _ ↦
    measurable_const.mul (measurable_pi_apply (Sum.inl p))).add (measurable_pi_apply (Sum.inr j₀))

private lemma measurable_sign_re {α : Type*} [MeasurableSpace α] {f : α → ℂ} (hf : Measurable f) :
    Measurable fun a ↦ Real.sign (f a).re :=
  TauCeti.measurable_real_sign.comp (Complex.continuous_re.measurable.comp hf)

private lemma measurable_sign_im {α : Type*} [MeasurableSpace α] {f : α → ℂ} (hf : Measurable f) :
    Measurable fun a ↦ Real.sign (f a).im :=
  TauCeti.measurable_real_sign.comp (Complex.continuous_im.measurable.comp hf)

private lemma integrable_sign_linSignal_mul {K_idx M_idx τ_idx : Type*}
    [Fintype K_idx] [Fintype M_idx] [Fintype τ_idx]
    [DecidableEq K_idx] [DecidableEq M_idx] [DecidableEq τ_idx]
    {f₁ f₂ : (ChannelNoiseIdx K_idx M_idx τ_idx → ℂ) → ℝ}
    (hf₁ : Measurable f₁) (hf₂ : Measurable f₂) :
    Integrable (fun w ↦ Real.sign (f₁ w) * Real.sign (f₂ w))
      (properComplexGaussianMeasure (0 : ChannelNoiseIdx K_idx M_idx τ_idx → ℂ) 1) := by
  refine Integrable.of_bound ((TauCeti.measurable_real_sign.comp hf₁).mul
    (TauCeti.measurable_real_sign.comp hf₂)).aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun w ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul]
  nlinarith [abs_sign_le_one (f₁ w), abs_sign_le_one (f₂ w),
    abs_nonneg (Real.sign (f₁ w)), abs_nonneg (Real.sign (f₂ w))]

private lemma integral_sign_linSignal_part {K_idx M_idx τ_idx : Type*}
    [Fintype K_idx] [Fintype M_idx] [Fintype τ_idx]
    [DecidableEq K_idx] [DecidableEq M_idx] [DecidableEq τ_idx]
    (b₁ b₂ : Bool) (c₁ c₂ : K_idx × M_idx → ℂ) (j₁ j₂ : (τ_idx × M_idx) ⊕ M_idx) :
    ∫ w : ChannelNoiseIdx K_idx M_idx τ_idx → ℂ,
        Real.sign (linPart b₁ (linSignal c₁ j₁ w)) * Real.sign (linPart b₂ (linSignal c₂ j₂ w))
        ∂properComplexGaussianMeasure (0 : ChannelNoiseIdx K_idx M_idx τ_idx → ℂ) 1 =
      let z := ∑ p : K_idx × M_idx, c₁ p * star (c₂ p) + if j₁ = j₂ then (1 : ℂ) else 0
      let d := √(∑ p : K_idx × M_idx, Complex.normSq (c₁ p) + 1) *
        √(∑ p : K_idx × M_idx, Complex.normSq (c₂ p) + 1)
      match b₁, b₂ with
      | false, false => omegaArcsin (z.re / d) | true, true => omegaArcsin (z.re / d)
      | true, false => omegaArcsin (z.im / d) | false, true => -omegaArcsin (z.im / d) := by
  simp_rw [linPart_linSignal_eq_dotProduct]
  rw [integral_sign_dot_channelNoiseIdx _ _ (linCoeffVec_ne_zero c₁ j₁ b₁)
      (linCoeffVec_ne_zero c₂ j₂ b₂),
    dotProduct_linCoeffVec, dotProduct_linCoeffVec_self, dotProduct_linCoeffVec_self]
  cases b₁ <;> cases b₂
  · rfl
  · dsimp only; rw [neg_div, omegaArcsin_neg]
  · rfl
  · rfl

private lemma integral_oneBitQuantizeScalar_linSignal_mul_star {K_idx M_idx τ_idx : Type*}
    [Fintype K_idx] [Fintype M_idx] [Fintype τ_idx]
    [DecidableEq K_idx] [DecidableEq M_idx] [DecidableEq τ_idx]
    {ρ : ℝ} (hρ : 0 ≤ ρ) (K : ℕ) (c₁ c₂ : K_idx × M_idx → ℂ) (j₁ j₂ : (τ_idx × M_idx) ⊕ M_idx) :
    ∫ w : ChannelNoiseIdx K_idx M_idx τ_idx → ℂ,
        oneBitQuantizeScalar ρ K (linSignal c₁ j₁ w) *
          star (oneBitQuantizeScalar ρ K (linSignal c₂ j₂ w))
        ∂properComplexGaussianMeasure (0 : ChannelNoiseIdx K_idx M_idx τ_idx → ℂ) 1 =
      ((ρ * (K : ℝ) + 1 : ℝ) : ℂ) *
        ⟨omegaArcsin ((∑ p : K_idx × M_idx, c₁ p * star (c₂ p) +
              if j₁ = j₂ then (1 : ℂ) else 0).re /
            (√(∑ p : K_idx × M_idx, Complex.normSq (c₁ p) + 1) *
              √(∑ p : K_idx × M_idx, Complex.normSq (c₂ p) + 1))),
          omegaArcsin ((∑ p : K_idx × M_idx, c₁ p * star (c₂ p) +
              if j₁ = j₂ then (1 : ℂ) else 0).im /
            (√(∑ p : K_idx × M_idx, Complex.normSq (c₁ p) + 1) *
              √(∑ p : K_idx × M_idx, Complex.normSq (c₂ p) + 1)))⟩ := by
  let μ₀ := properComplexGaussianMeasure (0 : ChannelNoiseIdx K_idx M_idx τ_idx → ℂ) 1
  let f : (ChannelNoiseIdx K_idx M_idx τ_idx → ℂ) → ℂ := fun w ↦
    oneBitQuantizeScalar ρ K (linSignal c₁ j₁ w) *
      star (oneBitQuantizeScalar ρ K (linSignal c₂ j₂ w))
  have hm₁ := measurable_linSignal c₁ j₁
  have hm₂ := measurable_linSignal c₂ j₂
  have hm₁r : Measurable fun w ↦ (linSignal c₁ j₁ w).re :=
    Complex.continuous_re.measurable.comp hm₁
  have hm₁i : Measurable fun w ↦ (linSignal c₁ j₁ w).im :=
    Complex.continuous_im.measurable.comp hm₁
  have hm₂r : Measurable fun w ↦ (linSignal c₂ j₂ w).re :=
    Complex.continuous_re.measurable.comp hm₂
  have hm₂i : Measurable fun w ↦ (linSignal c₂ j₂ w).im :=
    Complex.continuous_im.measurable.comp hm₂
  have hf_int : Integrable f μ₀ := integrable_quantized_pair μ₀ ρ K hm₁ hm₂
  have hrr := integral_sign_linSignal_part false false c₁ c₂ j₁ j₂
  have hii := integral_sign_linSignal_part true true c₁ c₂ j₁ j₂
  have hir := integral_sign_linSignal_part true false c₁ c₂ j₁ j₂
  have hri := integral_sign_linSignal_part false true c₁ c₂ j₁ j₂
  dsimp [linPart] at hrr hii hir hri
  apply Complex.ext
  · rw [← RCLike.re_eq_complex_re, ← integral_re hf_int, RCLike.re_eq_complex_re]
    have hre : (fun w ↦ (f w).re) = fun w ↦ oneBitScale ρ K ^ 2 *
        (Real.sign (linSignal c₁ j₁ w).re * Real.sign (linSignal c₂ j₂ w).re +
          Real.sign (linSignal c₁ j₁ w).im * Real.sign (linSignal c₂ j₂ w).im) := funext fun w ↦ by
      simp only [f, Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im,
        oneBitQuantizeScalar_re, oneBitQuantizeScalar_im]; ring
    dsimp only [μ₀]
    rw [hre, integral_const_mul, integral_add (integrable_sign_linSignal_mul hm₁r hm₂r)
        (integrable_sign_linSignal_mul hm₁i hm₂i), hrr, hii, sq_oneBitScale hρ K]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      Complex.add_re, Complex.star_def]; ring
  · rw [← RCLike.im_eq_complex_im, ← integral_im hf_int, RCLike.im_eq_complex_im]
    have him : (fun w ↦ (f w).im) = fun w ↦ oneBitScale ρ K ^ 2 *
        (Real.sign (linSignal c₁ j₁ w).im * Real.sign (linSignal c₂ j₂ w).re -
          Real.sign (linSignal c₁ j₁ w).re * Real.sign (linSignal c₂ j₂ w).im) := funext fun w ↦ by
      simp only [f, Complex.mul_im, Complex.star_def, Complex.conj_re, Complex.conj_im,
        oneBitQuantizeScalar_re, oneBitQuantizeScalar_im]; ring
    dsimp only [μ₀]
    rw [him, integral_const_mul, integral_sub (integrable_sign_linSignal_mul hm₁i hm₂r)
        (integrable_sign_linSignal_mul hm₁r hm₂i), hir, hri, sq_oneBitScale hρ K]
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
      Complex.add_im, Complex.star_def]; ring

/-! ### Appendix A Coefficient Reduction, Sign Symmetries, and Closed-Form Covariances -/

private def rowSignalCoeff (ρ : ℝ) {K_idx M_idx : Type*}
    (S : K_idx → Matrix M_idx M_idx ℂ) (v : K_idx → ℂ) (m : M_idx) : K_idx × M_idx → ℂ :=
  fun (k, i) ↦ (√ρ : ℂ) * (S k m i * v k)

private lemma receivedDataVec_whitened_eq_linSignal (ρ : ℝ) {K_idx M_idx τ_idx : Type*}
    [Fintype K_idx] [Fintype M_idx] [DecidableEq K_idx]
    (S : K_idx → Matrix M_idx M_idx ℂ) (x : K_idx → ℂ) (m : M_idx)
    (w : ChannelNoiseIdx K_idx M_idx τ_idx → ℂ) :
    receivedDataVec ρ (vecInv (channelBlockCov S *ᵥ (w ∘ Sum.inl)))
        x (w ∘ Sum.inr ∘ Sum.inr) m =
      linSignal (rowSignalCoeff ρ S x m) (Sum.inr m) w := by
  rw [receivedDataVec_apply, linSignal, Fintype.sum_prod_type]
  congr 1
  simp only [Matrix.mulVec, dotProduct, vecInv_apply, Function.comp_apply, Fintype.sum_prod_type,
    channelBlockCov_apply, ite_mul, zero_mul, rowSignalCoeff]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.sum_eq_single k]
  · simp only [↓reduceIte, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  · intro k' _ hk'; simp [Ne.symm hk']
  · intro hk; exact (hk (Finset.mem_univ k)).elim

private lemma receivedPilotVec_whitened_eq_linSignal (ρ : ℝ) {K_idx M_idx τ_idx : Type*}
    [Fintype K_idx] [Fintype M_idx] [DecidableEq K_idx] [DecidableEq M_idx]
    (S : K_idx → Matrix M_idx M_idx ℂ) (P : Matrix τ_idx K_idx ℂ) (u : τ_idx) (n : M_idx)
    (w : ChannelNoiseIdx K_idx M_idx τ_idx → ℂ) :
    receivedPilotVec ρ P (channelBlockCov S *ᵥ (w ∘ Sum.inl))
        (w ∘ Sum.inr ∘ Sum.inl) (u, n) =
      linSignal (rowSignalCoeff ρ S (fun k ↦ star (P u k)) n) (Sum.inl (u, n)) w := by
  rw [receivedPilotVec_def, Pi.add_apply, Pi.smul_apply, smul_eq_mul, linSignal,
    Fintype.sum_prod_type]
  congr 1
  simp only [Matrix.mulVec, dotProduct, Function.comp_apply, Fintype.sum_prod_type,
    Matrix.map_apply, kroneckerPilot_apply, channelBlockCov_apply, ite_mul, zero_mul,
    rowSignalCoeff]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.sum_eq_single n]
  · simp only [↓reduceIte]; rw [Finset.sum_eq_single k]
    · simp only [↓reduceIte, Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
    · intro k' _ hk'; simp [Ne.symm hk']
    · intro hk; exact (hk (Finset.mem_univ k)).elim
  · intro m' _ hm'; simp [Ne.symm hm']
  · intro hn; exact (hn (Finset.mem_univ n)).elim

private lemma sum_sqrt_mul_star_eq {M_idx : Type*} [Fintype M_idx]
    {S A : Matrix M_idx M_idx ℂ} (hH : S.IsHermitian) (hSq : S * S = A) (m n : M_idx) :
    ∑ i : M_idx, S m i * star (S n i) = A m n := by
  have heq : ∀ i : M_idx, star (S n i) = S i n := fun i ↦ by
    simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hH.eq i) n
  simp_rw [heq]; simpa [Matrix.mul_apply] using congrFun (congrFun hSq m) n

private lemma sum_normSq_sqrt_eq {M_idx : Type*} [Fintype M_idx]
    {S A : Matrix M_idx M_idx ℂ} (hH : S.IsHermitian) (hSq : S * S = A) (m : M_idx) :
    ∑ i : M_idx, Complex.normSq (S m i) = (A m m).re := by
  have h : ∀ i : M_idx, Complex.normSq (S m i) = (S m i * star (S m i)).re := fun i ↦ by
    rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re]
  simp_rw [h, ← Complex.re_sum, sum_sqrt_mul_star_eq hH hSq m m]

private lemma sum_normSq_rowSignalCoeff {ρ : ℝ} (hρ : 0 ≤ ρ) {K_idx M_idx : Type*}
    [Fintype K_idx] [Fintype M_idx] {S C_h : K_idx → Matrix M_idx M_idx ℂ}
    (hH : ∀ k, (S k).IsHermitian) (hSq : ∀ k, S k * S k = C_h k) (v : K_idx → ℂ) (m : M_idx) :
    ∑ p : K_idx × M_idx, Complex.normSq (rowSignalCoeff ρ S v m p) + 1 =
      ρ * (∑ k : K_idx, (C_h k m m).re * Complex.normSq (v k)) + 1 := by
  rw [Fintype.sum_prod_type]
  congr 1
  simp only [rowSignalCoeff, map_mul, Complex.normSq_ofReal, Real.mul_self_sqrt hρ,
    ← Finset.mul_sum]
  exact congrArg (ρ * ·) (Finset.sum_congr rfl fun k _ ↦ by
    rw [← Finset.sum_mul, sum_normSq_sqrt_eq (hH k) (hSq k) m])

private lemma sum_rowSignalCoeff_mul_star {ρ : ℝ} (hρ : 0 ≤ ρ) {K_idx M_idx : Type*}
    [Fintype K_idx] [Fintype M_idx] {S C_h : K_idx → Matrix M_idx M_idx ℂ}
    (hH : ∀ k, (S k).IsHermitian) (hSq : ∀ k, S k * S k = C_h k)
    (v₁ v₂ : K_idx → ℂ) (m n : M_idx) :
    ∑ p : K_idx × M_idx, rowSignalCoeff ρ S v₁ m p * star (rowSignalCoeff ρ S v₂ n p) =
      (ρ : ℂ) * ∑ k : K_idx, C_h k m n * v₁ k * star (v₂ k) := by
  rw [Fintype.sum_prod_type]
  have hsqrt : (√ρ : ℂ) * star (√ρ : ℂ) = (ρ : ℂ) := by
    rw [show star (√ρ : ℂ) = (√ρ : ℂ) by simp]; exact_mod_cast Real.mul_self_sqrt hρ
  calc ∑ k : K_idx, ∑ i : M_idx,
        rowSignalCoeff ρ S v₁ m (k, i) * star (rowSignalCoeff ρ S v₂ n (k, i))
      = ∑ k : K_idx, ((√ρ : ℂ) * star (√ρ : ℂ)) *
          ((∑ i : M_idx, S k m i * star (S k n i)) * v₁ k * star (v₂ k)) :=
        Finset.sum_congr rfl fun k _ ↦ by
          simp only [rowSignalCoeff, star_mul, Finset.sum_mul, Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ ↦ by ring
    _ = (ρ : ℂ) * ∑ k : K_idx, C_h k m n * v₁ k * star (v₂ k) := by
        rw [hsqrt, Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ ↦ by rw [sum_sqrt_mul_star_eq (hH k) (hSq k) m n]

private lemma integral_channelNoiseLaw_eq_whitened {K_idx M_idx τ_idx : Type*}
    [Fintype K_idx] [Fintype M_idx] [Fintype τ_idx]
    [DecidableEq K_idx] [DecidableEq M_idx] [DecidableEq τ_idx]
    {C_h : K_idx → Matrix M_idx M_idx ℂ} (hC : ∀ k, (C_h k).PosSemidef)
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [MeasurableSpace F] [BorelSpace F]
    [SecondCountableTopology F]
    (f : (K_idx × M_idx → ℂ) × (τ_idx × M_idx → ℂ) × (M_idx → ℂ) → F) (hf : Measurable f) :
    ∫ ω, f ω ∂channelNoiseLaw C_h =
      ∫ w : ChannelNoiseIdx K_idx M_idx τ_idx → ℂ,
        f (channelBlockCov (fun k ↦ CFC.sqrt (C_h k)) *ᵥ (w ∘ Sum.inl),
          w ∘ Sum.inr ∘ Sum.inl, w ∘ Sum.inr ∘ Sum.inr)
        ∂properComplexGaussianMeasure (0 : ChannelNoiseIdx K_idx M_idx τ_idx → ℂ) 1 := by
  rw [← map_whitened_properComplexGaussianMeasure_eq_channelNoiseLaw hC,
    integral_map (measurable_whitening_map _).aemeasurable hf.aestronglyMeasurable]

private lemma integral_channelNoiseLaw_sign_symm {K_idx M_idx τ_idx : Type*}
    [Fintype K_idx] [Fintype M_idx] [Fintype τ_idx]
    [DecidableEq K_idx] [DecidableEq M_idx] [DecidableEq τ_idx]
    {C_h : K_idx → Matrix M_idx M_idx ℂ} (hC : ∀ k, (C_h k).PosSemidef)
    {f₁ f₂ : (K_idx × M_idx → ℂ) × (τ_idx × M_idx → ℂ) × (M_idx → ℂ) → ℂ}
    (hf₁ : Measurable f₁) (hf₂ : Measurable f₂)
    {c₁ c₂ : K_idx × M_idx → ℂ} {j₁ j₂ : (τ_idx × M_idx) ⊕ M_idx}
    (hw₁ : ∀ w, f₁ (channelBlockCov (fun k ↦ CFC.sqrt (C_h k)) *ᵥ (w ∘ Sum.inl),
      w ∘ Sum.inr ∘ Sum.inl, w ∘ Sum.inr ∘ Sum.inr) = linSignal c₁ j₁ w)
    (hw₂ : ∀ w, f₂ (channelBlockCov (fun k ↦ CFC.sqrt (C_h k)) *ᵥ (w ∘ Sum.inl),
      w ∘ Sum.inr ∘ Sum.inl, w ∘ Sum.inr ∘ Sum.inr) = linSignal c₂ j₂ w) :
    ∫ ω, Real.sign (f₁ ω).re * Real.sign (f₂ ω).re ∂channelNoiseLaw C_h =
      ∫ ω, Real.sign (f₁ ω).im * Real.sign (f₂ ω).im ∂channelNoiseLaw C_h := by
  have hm1 : Measurable fun ω ↦ Real.sign (f₁ ω).re * Real.sign (f₂ ω).re :=
    (measurable_sign_re hf₁).mul (measurable_sign_re hf₂)
  have hm2 : Measurable fun ω ↦ Real.sign (f₁ ω).im * Real.sign (f₂ ω).im :=
    (measurable_sign_im hf₁).mul (measurable_sign_im hf₂)
  rw [integral_channelNoiseLaw_eq_whitened hC _ hm1, integral_channelNoiseLaw_eq_whitened hC _ hm2]
  simp_rw [hw₁, hw₂]
  change ∫ w, Real.sign (linPart false (linSignal c₁ j₁ w)) *
      Real.sign (linPart false (linSignal c₂ j₂ w)) ∂_ =
    ∫ w, Real.sign (linPart true (linSignal c₁ j₁ w)) *
      Real.sign (linPart true (linSignal c₂ j₂ w)) ∂_
  rw [integral_sign_linSignal_part false false c₁ c₂ j₁ j₂,
    integral_sign_linSignal_part true true c₁ c₂ j₁ j₂]

private lemma integral_channelNoiseLaw_sign_im_re {K_idx M_idx τ_idx : Type*}
    [Fintype K_idx] [Fintype M_idx] [Fintype τ_idx]
    [DecidableEq K_idx] [DecidableEq M_idx] [DecidableEq τ_idx]
    {C_h : K_idx → Matrix M_idx M_idx ℂ} (hC : ∀ k, (C_h k).PosSemidef)
    {f₁ f₂ : (K_idx × M_idx → ℂ) × (τ_idx × M_idx → ℂ) × (M_idx → ℂ) → ℂ}
    (hf₁ : Measurable f₁) (hf₂ : Measurable f₂)
    {c₁ c₂ : K_idx × M_idx → ℂ} {j₁ j₂ : (τ_idx × M_idx) ⊕ M_idx}
    (hw₁ : ∀ w, f₁ (channelBlockCov (fun k ↦ CFC.sqrt (C_h k)) *ᵥ (w ∘ Sum.inl),
      w ∘ Sum.inr ∘ Sum.inl, w ∘ Sum.inr ∘ Sum.inr) = linSignal c₁ j₁ w)
    (hw₂ : ∀ w, f₂ (channelBlockCov (fun k ↦ CFC.sqrt (C_h k)) *ᵥ (w ∘ Sum.inl),
      w ∘ Sum.inr ∘ Sum.inl, w ∘ Sum.inr ∘ Sum.inr) = linSignal c₂ j₂ w) :
    ∫ ω, Real.sign (f₁ ω).im * Real.sign (f₂ ω).re ∂channelNoiseLaw C_h =
      -∫ ω, Real.sign (f₁ ω).re * Real.sign (f₂ ω).im ∂channelNoiseLaw C_h := by
  have hm1 : Measurable fun ω ↦ Real.sign (f₁ ω).im * Real.sign (f₂ ω).re :=
    (measurable_sign_im hf₁).mul (measurable_sign_re hf₂)
  have hm2 : Measurable fun ω ↦ Real.sign (f₁ ω).re * Real.sign (f₂ ω).im :=
    (measurable_sign_re hf₁).mul (measurable_sign_im hf₂)
  rw [integral_channelNoiseLaw_eq_whitened hC _ hm1, integral_channelNoiseLaw_eq_whitened hC _ hm2]
  simp_rw [hw₁, hw₂]
  change ∫ w, Real.sign (linPart true (linSignal c₁ j₁ w)) *
      Real.sign (linPart false (linSignal c₂ j₂ w)) ∂_ =
    -∫ w, Real.sign (linPart false (linSignal c₁ j₁ w)) *
      Real.sign (linPart true (linSignal c₂ j₂ w)) ∂_
  rw [integral_sign_linSignal_part true false c₁ c₂ j₁ j₂,
    integral_sign_linSignal_part false true c₁ c₂ j₁ j₂, neg_neg]

/-- **Appendix A data–pilot real/imaginary sign symmetry**:
$\mathbb{E}[a_m A_{n,u}] = \mathbb{E}[b_m B_{n,u}]$ under `channelNoiseLaw C_h`. -/
theorem integral_sign_data_re_mul_pilot_re_eq_im_mul_im {K_idx M_idx τ_idx : Type*}
    [Fintype K_idx] [Fintype M_idx] [Fintype τ_idx]
    [DecidableEq K_idx] [DecidableEq M_idx] [DecidableEq τ_idx]
    (ρ : ℝ) {C_h : K_idx → Matrix M_idx M_idx ℂ} (hC : ∀ k, (C_h k).PosSemidef)
    (P : Matrix τ_idx K_idx ℂ) (x : K_idx → ℂ) (m n : M_idx) (u : τ_idx) :
    ∫ ω : (K_idx × M_idx → ℂ) × (τ_idx × M_idx → ℂ) × (M_idx → ℂ),
        Real.sign ((receivedDataVec ρ (vecInv ω.1) x ω.2.2 m).re) *
          Real.sign ((receivedPilotVec ρ P ω.1 ω.2.1 (u, n)).re)
        ∂channelNoiseLaw C_h =
      ∫ ω : (K_idx × M_idx → ℂ) × (τ_idx × M_idx → ℂ) × (M_idx → ℂ),
        Real.sign ((receivedDataVec ρ (vecInv ω.1) x ω.2.2 m).im) *
          Real.sign ((receivedPilotVec ρ P ω.1 ω.2.1 (u, n)).im)
        ∂channelNoiseLaw C_h :=
  integral_channelNoiseLaw_sign_symm hC
    (measurable_receivedDataVec_apply (τ_idx := τ_idx) ρ x m)
    (measurable_receivedPilotVec_apply ρ P (u, n))
    (receivedDataVec_whitened_eq_linSignal ρ _ x m)
    (receivedPilotVec_whitened_eq_linSignal ρ _ P u n)

/-- **Appendix A data–pilot quadrature sign skew-symmetry**:
$\mathbb{E}[b_m A_{n,u}] = -\mathbb{E}[a_m B_{n,u}]$ under `channelNoiseLaw C_h`. -/
theorem integral_sign_data_im_mul_pilot_re_eq_neg_re_mul_im {K_idx M_idx τ_idx : Type*}
    [Fintype K_idx] [Fintype M_idx] [Fintype τ_idx]
    [DecidableEq K_idx] [DecidableEq M_idx] [DecidableEq τ_idx]
    (ρ : ℝ) {C_h : K_idx → Matrix M_idx M_idx ℂ} (hC : ∀ k, (C_h k).PosSemidef)
    (P : Matrix τ_idx K_idx ℂ) (x : K_idx → ℂ) (m n : M_idx) (u : τ_idx) :
    ∫ ω : (K_idx × M_idx → ℂ) × (τ_idx × M_idx → ℂ) × (M_idx → ℂ),
        Real.sign ((receivedDataVec ρ (vecInv ω.1) x ω.2.2 m).im) *
          Real.sign ((receivedPilotVec ρ P ω.1 ω.2.1 (u, n)).re)
        ∂channelNoiseLaw C_h =
      -∫ ω : (K_idx × M_idx → ℂ) × (τ_idx × M_idx → ℂ) × (M_idx → ℂ),
        Real.sign ((receivedDataVec ρ (vecInv ω.1) x ω.2.2 m).re) *
          Real.sign ((receivedPilotVec ρ P ω.1 ω.2.1 (u, n)).im)
        ∂channelNoiseLaw C_h :=
  integral_channelNoiseLaw_sign_im_re hC
    (measurable_receivedDataVec_apply (τ_idx := τ_idx) ρ x m)
    (measurable_receivedPilotVec_apply ρ P (u, n))
    (receivedDataVec_whitened_eq_linSignal ρ _ x m)
    (receivedPilotVec_whitened_eq_linSignal ρ _ P u n)

/-- **Appendix A pilot–pilot real/imaginary sign symmetry**:
$\mathbb{E}[A_{m,u} A_{n,v}] = \mathbb{E}[B_{m,u} B_{n,v}]$ under `channelNoiseLaw C_h`. -/
theorem integral_sign_pilot_re_mul_pilot_re_eq_im_mul_im {K_idx M_idx τ_idx : Type*}
    [Fintype K_idx] [Fintype M_idx] [Fintype τ_idx]
    [DecidableEq K_idx] [DecidableEq M_idx] [DecidableEq τ_idx]
    (ρ : ℝ) {C_h : K_idx → Matrix M_idx M_idx ℂ} (hC : ∀ k, (C_h k).PosSemidef)
    (P : Matrix τ_idx K_idx ℂ) (m n : M_idx) (u v : τ_idx) :
    ∫ ω : (K_idx × M_idx → ℂ) × (τ_idx × M_idx → ℂ) × (M_idx → ℂ),
        Real.sign ((receivedPilotVec ρ P ω.1 ω.2.1 (u, m)).re) *
          Real.sign ((receivedPilotVec ρ P ω.1 ω.2.1 (v, n)).re)
        ∂channelNoiseLaw C_h =
      ∫ ω : (K_idx × M_idx → ℂ) × (τ_idx × M_idx → ℂ) × (M_idx → ℂ),
        Real.sign ((receivedPilotVec ρ P ω.1 ω.2.1 (u, m)).im) *
          Real.sign ((receivedPilotVec ρ P ω.1 ω.2.1 (v, n)).im)
        ∂channelNoiseLaw C_h :=
  integral_channelNoiseLaw_sign_symm hC
    (measurable_receivedPilotVec_apply ρ P (u, m))
    (measurable_receivedPilotVec_apply ρ P (v, n))
    (receivedPilotVec_whitened_eq_linSignal ρ _ P u m)
    (receivedPilotVec_whitened_eq_linSignal ρ _ P v n)

/-- **Appendix A pilot–pilot quadrature sign skew-symmetry**:
$\mathbb{E}[A_{m,u} B_{n,v}] = -\mathbb{E}[B_{m,u} A_{n,v}]$ under `channelNoiseLaw C_h`. -/
theorem integral_sign_pilot_re_mul_pilot_im_eq_neg_im_mul_re {K_idx M_idx τ_idx : Type*}
    [Fintype K_idx] [Fintype M_idx] [Fintype τ_idx]
    [DecidableEq K_idx] [DecidableEq M_idx] [DecidableEq τ_idx]
    (ρ : ℝ) {C_h : K_idx → Matrix M_idx M_idx ℂ} (hC : ∀ k, (C_h k).PosSemidef)
    (P : Matrix τ_idx K_idx ℂ) (m n : M_idx) (u v : τ_idx) :
    ∫ ω : (K_idx × M_idx → ℂ) × (τ_idx × M_idx → ℂ) × (M_idx → ℂ),
        Real.sign ((receivedPilotVec ρ P ω.1 ω.2.1 (u, m)).re) *
          Real.sign ((receivedPilotVec ρ P ω.1 ω.2.1 (v, n)).im)
        ∂channelNoiseLaw C_h =
      -∫ ω : (K_idx × M_idx → ℂ) × (τ_idx × M_idx → ℂ) × (M_idx → ℂ),
        Real.sign ((receivedPilotVec ρ P ω.1 ω.2.1 (u, m)).im) *
          Real.sign ((receivedPilotVec ρ P ω.1 ω.2.1 (v, n)).re)
        ∂channelNoiseLaw C_h := by
  linarith [integral_channelNoiseLaw_sign_im_re hC
    (measurable_receivedPilotVec_apply ρ P (u, m))
    (measurable_receivedPilotVec_apply ρ P (v, n))
    (receivedPilotVec_whitened_eq_linSignal ρ _ P u m)
    (receivedPilotVec_whitened_eq_linSignal ρ _ P v n)]

/-- **Closed-form cross-covariance $\mathbf{C}_{\mathbf{r}\mathbf{r}_{\mathrm{p}}}$** (Eq.
`\eqref{eq:Crrp}`): for $\rho \ge 0$, PSD channel covariances $\mathbf{C}_{\mathbf{h}_k}$, and
unit-modulus pilots $|P_{u,k}|^2 = 1$,
$\mathbb{E}[r_m r_{\mathrm{p}, (u, n)}^*] = (\rho K + 1) (\Omega(\Re[\eta_{m, n, u}]) +
j\,\Omega(\Im[\eta_{m, n, u}]))$. -/
theorem integral_quantizedDataVec_mul_star_quantizedPilotVec_eq_closedForm
    {ρ : ℝ} (hρ : 0 ≤ ρ) (K : ℕ) {M_idx K_idx τ_idx : Type*}
    [Fintype K_idx] [Fintype M_idx] [Fintype τ_idx]
    [DecidableEq K_idx] [DecidableEq M_idx] [DecidableEq τ_idx]
    {C_h : K_idx → Matrix M_idx M_idx ℂ} (hC : ∀ k, (C_h k).PosSemidef)
    {P : Matrix τ_idx K_idx ℂ} (hP : ∀ u k, Complex.normSq (P u k) = 1)
    (x : K_idx → ℂ) (m : M_idx) (p : τ_idx × M_idx) :
    ∫ ω : (K_idx × M_idx → ℂ) × (τ_idx × M_idx → ℂ) × (M_idx → ℂ),
        quantizedDataVec ρ K (receivedDataVec ρ (vecInv ω.1) x ω.2.2) m *
          star (quantizedPilotVec ρ K (receivedPilotVec ρ P ω.1 ω.2.1) p)
        ∂channelNoiseLaw C_h =
      quantizedCrossCovClosedForm ρ K C_h P x m p := by
  let S : K_idx → Matrix M_idx M_idx ℂ := fun k ↦ CFC.sqrt (C_h k)
  have hH : ∀ k, (S k).IsHermitian := fun k ↦
    (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg (C_h k))).isHermitian
  have hSq : ∀ k, S k * S k = C_h k := fun k ↦ CFC.sqrt_mul_sqrt_self (C_h k) (hC k).nonneg
  rcases p with ⟨u, n⟩
  simp_rw [quantizedDataVec_apply, quantizedPilotVec_apply]
  rw [integral_channelNoiseLaw_eq_whitened hC _ (measurable_quantized_pair ρ K
    (measurable_receivedDataVec_apply (τ_idx := τ_idx) ρ x m)
    (measurable_receivedPilotVec_apply ρ P (u, n)))]
  simp_rw [receivedDataVec_whitened_eq_linSignal, receivedPilotVec_whitened_eq_linSignal]
  rw [integral_oneBitQuantizeScalar_linSignal_mul_star hρ, quantizedCrossCovClosedForm_apply]
  have hne : (Sum.inr m : (τ_idx × M_idx) ⊕ M_idx) ≠ Sum.inl (u, n) := by simp
  have hβ := (betaParam_pos hρ x (m := m) fun k ↦ (Complex.nonneg_iff.mp (hC k).diag_nonneg).1).le
  have hv₁ : ∑ q, Complex.normSq (rowSignalCoeff ρ S x m q) + 1 = betaParam ρ C_h x m := by
    rw [sum_normSq_rowSignalCoeff hρ hH hSq, betaParam_def]
  have hv₂ : ∑ q, Complex.normSq (rowSignalCoeff ρ S (fun k ↦ star (P u k)) n q) + 1 =
      alphaParam ρ C_h n := by
    rw [sum_normSq_rowSignalCoeff hρ hH hSq, alphaParam_def]
    simp only [Complex.star_def, Complex.normSq_conj, hP, mul_one]
  have heta :
      ((∑ q : K_idx × M_idx, rowSignalCoeff ρ S x m q *
            star (rowSignalCoeff ρ S (fun k ↦ star (P u k)) n q) +
            if (Sum.inr m : (τ_idx × M_idx) ⊕ M_idx) = Sum.inl (u, n) then (1 : ℂ) else 0) /
          (((√(∑ q : K_idx × M_idx, Complex.normSq (rowSignalCoeff ρ S x m q) + 1) *
              √(∑ q : K_idx × M_idx,
                Complex.normSq (rowSignalCoeff ρ S (fun k ↦ star (P u k)) n q) + 1) : ℝ) : ℂ))) =
        etaParam ρ C_h P x m n u := by
    rw [ite_eq_right hne, add_zero, sum_rowSignalCoeff_mul_star hρ hH hSq, hv₁, hv₂,
      ← Real.sqrt_mul hβ, mul_comm (betaParam ρ C_h x m), etaParam_def, Complex.ofReal_div]
    simp_rw [star_star]; ring
  rw [← heta, Complex.div_ofReal_re, Complex.div_ofReal_im]

/-- **Closed-form quantized pilot covariance $\mathbf{C}_{\mathbf{r}_{\mathrm{p}}}$** (Eq.
`\eqref{eq:Crp}`): for $\rho \ge 0$, PSD channel covariances $\mathbf{C}_{\mathbf{h}_k}$, and
unit-modulus pilots $|P_{u,k}|^2 = 1$,
$\mathbb{E}[r_{\mathrm{p}, p} r_{\mathrm{p}, q}^*] = [\mathbf{C}_{\mathbf{r}_{\mathrm{p}}}]_{p,q}$.
-/
theorem integral_quantizedPilotVec_mul_star_eq_closedForm
    {ρ : ℝ} (hρ : 0 ≤ ρ) (K : ℕ) {M_idx K_idx τ_idx : Type*}
    [Fintype K_idx] [Fintype M_idx] [Fintype τ_idx]
    [DecidableEq K_idx] [DecidableEq M_idx] [DecidableEq τ_idx]
    {C_h : K_idx → Matrix M_idx M_idx ℂ} (hC : ∀ k, (C_h k).PosSemidef)
    {P : Matrix τ_idx K_idx ℂ} (hP : ∀ u k, Complex.normSq (P u k) = 1)
    (p q : τ_idx × M_idx) :
    ∫ ω : (K_idx × M_idx → ℂ) × (τ_idx × M_idx → ℂ) × (M_idx → ℂ),
        quantizedPilotVec ρ K (receivedPilotVec ρ P ω.1 ω.2.1) p *
          star (quantizedPilotVec ρ K (receivedPilotVec ρ P ω.1 ω.2.1) q)
        ∂channelNoiseLaw C_h =
      quantizedPilotCovClosedForm ρ K C_h P p q := by
  let S : K_idx → Matrix M_idx M_idx ℂ := fun k ↦ CFC.sqrt (C_h k)
  have hH : ∀ k, (S k).IsHermitian := fun k ↦
    (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg (C_h k))).isHermitian
  have hSq : ∀ k, S k * S k = C_h k := fun k ↦ CFC.sqrt_mul_sqrt_self (C_h k) (hC k).nonneg
  rcases p with ⟨u, m⟩; rcases q with ⟨v, n⟩
  simp_rw [quantizedPilotVec_apply]
  rw [integral_channelNoiseLaw_eq_whitened hC _ (measurable_quantized_pair ρ K
    (measurable_receivedPilotVec_apply ρ P (u, m))
    (measurable_receivedPilotVec_apply ρ P (v, n)))]
  simp_rw [receivedPilotVec_whitened_eq_linSignal]
  rw [integral_oneBitQuantizeScalar_linSignal_mul_star hρ]
  have hv : ∀ t l, ∑ r : K_idx × M_idx,
      Complex.normSq (rowSignalCoeff ρ S (fun k ↦ star (P t k)) l r) + 1 =
      alphaParam ρ C_h l := fun t l ↦ by
    rw [sum_normSq_rowSignalCoeff hρ hH hSq, alphaParam_def]
    simp only [Complex.star_def, Complex.normSq_conj, hP, mul_one]
  have hαm := alphaParam_pos hρ (m := m) fun k ↦ (Complex.nonneg_iff.mp (hC k).diag_nonneg).1
  by_cases hpq : m = n ∧ u = v
  · rcases hpq with ⟨rfl, rfl⟩
    rw [quantizedPilotCovClosedForm_apply_diag]
    have hdiag_sum : ∑ r : K_idx × M_idx,
        rowSignalCoeff ρ S (fun k ↦ star (P u k)) m r *
          star (rowSignalCoeff ρ S (fun k ↦ star (P u k)) m r) + 1 =
        (alphaParam ρ C_h m : ℂ) := by
      rw [← hv u m, Complex.ofReal_add, Complex.ofReal_one, Complex.ofReal_sum]
      exact congrArg (· + 1) (Finset.sum_congr rfl fun r _ ↦ by
        rw [Complex.star_def, Complex.mul_conj])
    simp only [↓reduceIte]
    rw [hdiag_sum, hv u m, Complex.ofReal_re, Complex.ofReal_im, Real.mul_self_sqrt hαm.le,
      div_self hαm.ne', zero_div, omegaArcsin_one, omegaArcsin_zero]
    simp [Complex.ext_iff]
  · rw [quantizedPilotCovClosedForm_apply_offDiag _ _ _ _ hpq]
    have hne : (Sum.inl (u, m) : (τ_idx × M_idx) ⊕ M_idx) ≠ Sum.inl (v, n) := fun h ↦
      hpq (by cases h; exact ⟨rfl, rfl⟩)
    have hconj_sum : (ρ : ℂ) * ∑ k : K_idx, C_h k m n * star (P u k) * P v k =
        star ((ρ : ℂ) * ∑ k : K_idx, C_h k n m * P u k * star (P v k)) := by
      rw [star_mul, show star (ρ : ℂ) = (ρ : ℂ) by simp, star_sum, mul_comm (ρ : ℂ)]
      refine congrArg (· * (ρ : ℂ)) (Finset.sum_congr rfl fun k _ ↦ ?_)
      have hh : star (C_h k n m) = C_h k m n := by
        simpa [Matrix.conjTranspose_apply] using congrFun (congrFun (hC k).isHermitian.eq m) n
      rw [star_mul, star_mul, star_star, hh]; ring
    have hzeta :
        ((∑ r : K_idx × M_idx, rowSignalCoeff ρ S (fun k ↦ star (P u k)) m r *
              star (rowSignalCoeff ρ S (fun k ↦ star (P v k)) n r) +
              if (Sum.inl (u, m) : (τ_idx × M_idx) ⊕ M_idx) = Sum.inl (v, n) then (1 : ℂ)
              else 0) /
            (((√(∑ r, Complex.normSq (rowSignalCoeff ρ S (fun k ↦ star (P u k)) m r) + 1) *
                √(∑ r, Complex.normSq (rowSignalCoeff ρ S (fun k ↦ star (P v k)) n r) + 1) :
                  ℝ) : ℂ))) =
          star (zetaParam ρ C_h P m n u v) := by
      rw [ite_eq_right hne, add_zero, sum_rowSignalCoeff_mul_star hρ hH hSq]
      simp_rw [star_star]
      rw [hconj_sum, hv u m, hv v n, ← Real.sqrt_mul hαm.le, zetaParam_def]
      simp only [Complex.ofReal_div, star_mul, star_div₀, Complex.star_def, Complex.conj_ofReal]
      ring
    dsimp only [S] at hzeta
    have hre := congrArg Complex.re hzeta
    have him := congrArg Complex.im hzeta
    rw [Complex.div_ofReal_re, show (star (zetaParam ρ C_h P m n u v)).re =
      (zetaParam ρ C_h P m n u v).re by simp] at hre
    rw [Complex.div_ofReal_im, show (star (zetaParam ρ C_h P m n u v)).im =
      -(zetaParam ρ C_h P m n u v).im by simp] at him
    dsimp only; rw [← omegaArcsin_neg, ← hre, ← him]

/-- **i.i.d. Rayleigh quantized pilot covariance** (Appendix B, Eq. `\eqref{eq:Phi}`): when
$\mathbf{C}_{\mathbf{h}_k} = \mathbf{I}_M$, $\rho \ge 0$, and $\sum_k |P_{u,k}|^2 = K$,
$\mathbb{E}[r_{\mathrm{p},(u,m)} r_{\mathrm{p},(v,n)}^*]$ vanishes for $m \neq n$, equals
$\rho K + 1$ for $(u,m) = (v,n)$, and equals $(\rho K + 1)(\Omega(\dots) - j\Omega(\dots))$ for
$m = n, u \neq v$. -/
theorem integral_quantizedPilotVec_mul_star_iidRayleigh
    {ρ : ℝ} (hρ : 0 ≤ ρ) (K : ℕ) {M_idx K_idx τ_idx : Type*}
    [Fintype K_idx] [Fintype M_idx] [Fintype τ_idx]
    [DecidableEq K_idx] [DecidableEq M_idx] [DecidableEq τ_idx]
    {P : Matrix τ_idx K_idx ℂ} (hP : ∀ u, ∑ k : K_idx, Complex.normSq (P u k) = (K : ℝ))
    (p q : τ_idx × M_idx) :
    ∫ ω : (K_idx × M_idx → ℂ) × (τ_idx × M_idx → ℂ) × (M_idx → ℂ),
        quantizedPilotVec ρ K (receivedPilotVec ρ P ω.1 ω.2.1) p *
          star (quantizedPilotVec ρ K (receivedPilotVec ρ P ω.1 ω.2.1) q)
        ∂channelNoiseLaw (fun _ : K_idx ↦ (1 : Matrix M_idx M_idx ℂ)) =
      if p.2 = q.2 then
        if p.1 = q.1 then ((ρ * (K : ℝ) + 1 : ℝ) : ℂ)
        else ((ρ * (K : ℝ) + 1 : ℝ) : ℂ) *
          ⟨omegaArcsin ((ρ * ∑ k : K_idx, (P p.1 k * star (P q.1 k)).re) / (ρ * (K : ℝ) + 1)),
            -omegaArcsin ((ρ * ∑ k : K_idx, (P p.1 k * star (P q.1 k)).im) / (ρ * (K : ℝ) + 1))⟩
      else 0 := by
  let C_id : K_idx → Matrix M_idx M_idx ℂ := fun _ ↦ 1
  let S : K_idx → Matrix M_idx M_idx ℂ := fun k ↦ CFC.sqrt (C_id k)
  have hC : ∀ k, (C_id k).PosSemidef := fun _ ↦ Matrix.PosSemidef.one
  have hH : ∀ k, (S k).IsHermitian := fun k ↦
    (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg (C_id k))).isHermitian
  have hSq : ∀ k, S k * S k = C_id k := fun k ↦ CFC.sqrt_mul_sqrt_self (C_id k) (hC k).nonneg
  rcases p with ⟨u, m⟩; rcases q with ⟨v, n⟩
  simp_rw [quantizedPilotVec_apply]
  rw [integral_channelNoiseLaw_eq_whitened hC _ (measurable_quantized_pair ρ K
    (measurable_receivedPilotVec_apply ρ P (u, m))
    (measurable_receivedPilotVec_apply ρ P (v, n)))]
  simp_rw [receivedPilotVec_whitened_eq_linSignal]
  rw [integral_oneBitQuantizeScalar_linSignal_mul_star hρ]
  have hv : ∀ t l, ∑ r : K_idx × M_idx,
      Complex.normSq (rowSignalCoeff ρ S (fun k ↦ star (P t k)) l r) + 1 =
      ρ * (K : ℝ) + 1 := fun t l ↦ by
    rw [sum_normSq_rowSignalCoeff hρ hH hSq]; simp [C_id, hP t]
  have hden_pos : 0 < ρ * (K : ℝ) + 1 := by positivity
  rw [hv u m, hv v n, Real.mul_self_sqrt hden_pos.le]
  by_cases hmn : m = n
  · subst hmn; rw [ite_eq_left (rfl : (u, m).2 = (v, m).2)]
    by_cases huv : u = v
    · subst huv; rw [ite_eq_left (rfl : (u, m).1 = (u, m).1)]; simp only [↓reduceIte]
      have hdiag_sum : ∑ r : K_idx × M_idx,
          rowSignalCoeff ρ S (fun k ↦ star (P u k)) m r *
            star (rowSignalCoeff ρ S (fun k ↦ star (P u k)) m r) + 1 =
          ((ρ * (K : ℝ) + 1 : ℝ) : ℂ) := by
        rw [← hv u m, Complex.ofReal_add, Complex.ofReal_one, Complex.ofReal_sum]
        exact congrArg (· + 1) (Finset.sum_congr rfl fun r _ ↦ by
          rw [Complex.star_def, Complex.mul_conj])
      rw [hdiag_sum, Complex.ofReal_re, Complex.ofReal_im, div_self hden_pos.ne', zero_div,
        omegaArcsin_one, omegaArcsin_zero]
      simp [Complex.ext_iff]
    · have hne : (Sum.inl (u, m) : (τ_idx × M_idx) ⊕ M_idx) ≠ Sum.inl (v, m) := fun h ↦
        huv (by cases h; rfl)
      rw [ite_eq_right (huv : (u, m).1 ≠ (v, m).1), ite_eq_right hne, add_zero,
        sum_rowSignalCoeff_mul_star hρ hH hSq]
      have hs : (∑ k : K_idx, C_id k m m * star (P u k) * star (star (P v k))) =
          star (∑ k : K_idx, P u k * star (P v k)) := by
        rw [star_sum]; exact Finset.sum_congr rfl fun k _ ↦ by simp [C_id, mul_comm]
      have hre_num : ((ρ : ℂ) * star (∑ k : K_idx, P u k * star (P v k))).re =
          ρ * ∑ k : K_idx, (P u k * star (P v k)).re := by
        rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
          Complex.star_def, Complex.conj_re, Complex.re_sum]
      have him_num : ((ρ : ℂ) * star (∑ k : K_idx, P u k * star (P v k))).im =
          -(ρ * ∑ k : K_idx, (P u k * star (P v k)).im) := by
        rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
          Complex.star_def, Complex.conj_im, mul_neg, Complex.im_sum]
      rw [hs, hre_num, him_num, neg_div, omegaArcsin_neg]
  · have hne : (Sum.inl (u, m) : (τ_idx × M_idx) ⊕ M_idx) ≠ Sum.inl (v, n) := fun h ↦
      hmn (by cases h; rfl)
    rw [ite_eq_right (hmn : (u, m).2 ≠ (v, n).2), ite_eq_right hne, add_zero,
      sum_rowSignalCoeff_mul_star hρ hH hSq]
    have hzero : (ρ : ℂ) * ∑ k : K_idx, C_id k m n * star (P u k) * star (star (P v k)) = 0 := by
      simp [C_id, Matrix.one_apply_ne hmn]
    rw [hzero]; simp [Complex.ext_iff]

/-- Specialization of `integral_quantizedPilotVec_mul_star_iidRayleigh` to unit-modulus pilots
($|P_{u,k}|^2 = 1$) and $|K_{\mathrm{idx}}| = K$. -/
theorem integral_quantizedPilotVec_mul_star_iidRayleigh_of_normSq_eq_one
    {ρ : ℝ} (hρ : 0 ≤ ρ) (K : ℕ) {M_idx K_idx τ_idx : Type*}
    [Fintype K_idx] [Fintype M_idx] [Fintype τ_idx]
    [DecidableEq K_idx] [DecidableEq M_idx] [DecidableEq τ_idx]
    (hK : Fintype.card K_idx = K) {P : Matrix τ_idx K_idx ℂ}
    (hP : ∀ u k, Complex.normSq (P u k) = 1) (p q : τ_idx × M_idx) :
    ∫ ω : (K_idx × M_idx → ℂ) × (τ_idx × M_idx → ℂ) × (M_idx → ℂ),
        quantizedPilotVec ρ K (receivedPilotVec ρ P ω.1 ω.2.1) p *
          star (quantizedPilotVec ρ K (receivedPilotVec ρ P ω.1 ω.2.1) q)
        ∂channelNoiseLaw (fun _ : K_idx ↦ (1 : Matrix M_idx M_idx ℂ)) =
      if p.2 = q.2 then
        if p.1 = q.1 then ((ρ * (K : ℝ) + 1 : ℝ) : ℂ)
        else ((ρ * (K : ℝ) + 1 : ℝ) : ℂ) *
          ⟨omegaArcsin ((ρ * ∑ k : K_idx, (P p.1 k * star (P q.1 k)).re) / (ρ * (K : ℝ) + 1)),
            -omegaArcsin ((ρ * ∑ k : K_idx, (P p.1 k * star (P q.1 k)).im) / (ρ * (K : ℝ) + 1))⟩
      else 0 :=
  integral_quantizedPilotVec_mul_star_iidRayleigh hρ K (fun u ↦ by simp [hP, hK]) p q

/-! ### Theorem 1: Expected Value of Soft-Estimated Symbols with MRC -/

/-- Expected value $\mathsf{E}_k^{(\mathrm{MRC})}(\mathbf{x}, \mathbf{P}) =
\mathbb{E}_{\mathbf{H}, \mathbf{z}, \mathbf{z}_{\mathrm{p}}}[\hat{x}_k^{(\mathrm{MRC})}]$
of the soft-estimated symbol of UE $k$ under the MRC receiver and BLMMSE channel estimator
(Section III-A). -/
def expectedSoftSymbolMRC (ρ : ℝ) (K : ℕ) {M_idx K_idx τ_idx : Type*}
    [Fintype K_idx] [Fintype M_idx] [Fintype τ_idx]
    [DecidableEq K_idx] [DecidableEq M_idx] [DecidableEq τ_idx]
    (C_h : K_idx → Matrix M_idx M_idx ℂ) (P : Matrix τ_idx K_idx ℂ)
    (A_p C_rp : Matrix (τ_idx × M_idx) (τ_idx × M_idx) ℂ) (x : K_idx → ℂ) (k : K_idx) : ℂ :=
  ∫ ω : (K_idx × M_idx → ℂ) × (τ_idx × M_idx → ℂ) × (M_idx → ℂ),
    softEstimatedUE
      (mrcReceiver (blmmseChannelEstMat ρ C_h P A_p C_rp
        (quantizedPilotVec ρ K (receivedPilotVec ρ P ω.1 ω.2.1))))
      (quantizedDataVec ρ K (receivedDataVec ρ (vecInv ω.1) x ω.2.2)) k
    ∂channelNoiseLaw C_h

/-- Unfolding lemma for `expectedSoftSymbolMRC`. -/
theorem expectedSoftSymbolMRC_def (ρ : ℝ) (K : ℕ) {M_idx K_idx τ_idx : Type*}
    [Fintype K_idx] [Fintype M_idx] [Fintype τ_idx]
    [DecidableEq K_idx] [DecidableEq M_idx] [DecidableEq τ_idx]
    (C_h : K_idx → Matrix M_idx M_idx ℂ) (P : Matrix τ_idx K_idx ℂ)
    (A_p C_rp : Matrix (τ_idx × M_idx) (τ_idx × M_idx) ℂ) (x : K_idx → ℂ) (k : K_idx) :
    expectedSoftSymbolMRC ρ K C_h P A_p C_rp x k =
      ∫ ω : (K_idx × M_idx → ℂ) × (τ_idx × M_idx → ℂ) × (M_idx → ℂ),
        softEstimatedUE
          (mrcReceiver (blmmseChannelEstMat ρ C_h P A_p C_rp
            (quantizedPilotVec ρ K (receivedPilotVec ρ P ω.1 ω.2.1))))
          (quantizedDataVec ρ K (receivedDataVec ρ (vecInv ω.1) x ω.2.2)) k
        ∂channelNoiseLaw C_h := (rfl)

private lemma softEstimatedUE_mrc_blmmse_expand (ρ : ℝ) {M_idx K_idx τ_idx : Type*}
    [Fintype M_idx] [Fintype τ_idx] [DecidableEq M_idx] [DecidableEq τ_idx]
    {C_h : K_idx → Matrix M_idx M_idx ℂ} (hC : ∀ k, (C_h k).IsHermitian)
    (P : Matrix τ_idx K_idx ℂ) {A_p C_rp : Matrix (τ_idx × M_idx) (τ_idx × M_idx) ℂ}
    (hA : A_p.IsHermitian) (hCrp : C_rp.IsHermitian)
    (r_p : τ_idx × M_idx → ℂ) (r : M_idx → ℂ) (k : K_idx) :
    softEstimatedUE (mrcReceiver (blmmseChannelEstMat ρ C_h P A_p C_rp r_p)) r k =
      (√ρ : ℂ) * ∑ m : M_idx, ∑ p : τ_idx × M_idx,
        (C_rp⁻¹ * A_p * (kroneckerPilotUE M_idx P k).map star * C_h k) p m *
          (r m * star (r_p p)) := by
  let M_k : Matrix M_idx (τ_idx × M_idx) ℂ :=
    C_h k * (kroneckerPilotUE M_idx P k)ᵀ * A_p * C_rp⁻¹
  have hMk_conj : M_kᴴ = C_rp⁻¹ * A_p * (kroneckerPilotUE M_idx P k).map star * C_h k := by
    have hPT : ((kroneckerPilotUE M_idx P k)ᵀ)ᴴ = (kroneckerPilotUE M_idx P k).map star := by
      ext p m; simp [Matrix.conjTranspose_apply, Matrix.transpose_apply]
    simp only [M_k, Matrix.conjTranspose_mul, Matrix.mul_assoc]
    rw [Matrix.conjTranspose_nonsing_inv, hCrp.eq, hA.eq, hPT, (hC k).eq]
  rw [softEstimatedUE_mrcReceiver]
  have hcol : (fun m : M_idx ↦ blmmseChannelEstMat ρ C_h P A_p C_rp r_p m k) =
      (√ρ : ℂ) • (M_k *ᵥ r_p) := by
    ext m; rw [blmmseChannelEstMat_apply, blmmseChannelEstUE_def]
  rw [hcol, dotProduct]
  have hsqrt_star : star (√ρ : ℂ) = (√ρ : ℂ) := by simp
  calc ∑ m : M_idx, star (((√ρ : ℂ) • (M_k *ᵥ r_p)) m) * r m
      = (√ρ : ℂ) * ∑ m : M_idx, (∑ p : τ_idx × M_idx, star (M_k m p) * star (r_p p)) * r m := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ ↦ ?_
        simp only [Pi.smul_apply, smul_eq_mul, star_mul, hsqrt_star, Matrix.mulVec, dotProduct,
          star_sum, mul_comm (star (r_p _))]; ring
    _ = (√ρ : ℂ) * ∑ m : M_idx, ∑ p : τ_idx × M_idx, M_kᴴ p m * (r m * star (r_p p)) := by
        refine congrArg ((√ρ : ℂ) * ·) (Finset.sum_congr rfl fun m _ ↦ ?_)
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun p _ ↦ by rw [← Matrix.conjTranspose_apply]; ring
    _ = (√ρ : ℂ) * ∑ m : M_idx, ∑ p : τ_idx × M_idx,
          (C_rp⁻¹ * A_p * (kroneckerPilotUE M_idx P k).map star * C_h k) p m *
            (r m * star (r_p p)) := by rw [hMk_conj]

/-- **Theorem 1 (`\label{thm:main}`, Eq. `\eqref{eq:Ex MRC}`)**: for $\rho \ge 0$, PSD channel
covariances $\mathbf{C}_{\mathbf{h}_k}$, unit-modulus pilots $|P_{u,k}|^2 = 1$, and Hermitian
$\mathbf{A}_{\mathrm{p}}, \mathbf{C}_{\mathbf{r}_{\mathrm{p}}}$,
$\mathsf{E}_k^{(\mathrm{MRC})}(\mathbf{x}, \mathbf{P}) =
\sqrt{\rho}\,\mathrm{tr}\big(\mathbf{C}_{\mathbf{r}_{\mathrm{p}}}^{-1}
\mathbf{A}_{\mathrm{p}} \bar{\mathbf{P}}_k^* \mathbf{C}_{\mathbf{h}_k}
\mathbf{C}_{\mathbf{r}\mathbf{r}_{\mathrm{p}}}\big)$. -/
theorem expectedSoftSymbolMRC_eq_formula
    {ρ : ℝ} (hρ : 0 ≤ ρ) (K : ℕ) {M_idx K_idx τ_idx : Type*}
    [Fintype K_idx] [Fintype M_idx] [Fintype τ_idx]
    [DecidableEq K_idx] [DecidableEq M_idx] [DecidableEq τ_idx]
    {C_h : K_idx → Matrix M_idx M_idx ℂ} (hC : ∀ k, (C_h k).PosSemidef)
    {P : Matrix τ_idx K_idx ℂ} (hP : ∀ u k, Complex.normSq (P u k) = 1)
    {A_p C_rp : Matrix (τ_idx × M_idx) (τ_idx × M_idx) ℂ}
    (hA : A_p.IsHermitian) (hCrp : C_rp.IsHermitian) (x : K_idx → ℂ) (k : K_idx) :
    expectedSoftSymbolMRC ρ K C_h P A_p C_rp x k =
      (√ρ : ℂ) * Matrix.trace
        (C_rp⁻¹ * A_p * (kroneckerPilotUE M_idx P k).map star * C_h k *
          quantizedCrossCovClosedForm ρ K C_h P x) := by
  let W : Matrix (τ_idx × M_idx) M_idx ℂ :=
    C_rp⁻¹ * A_p * (kroneckerPilotUE M_idx P k).map star * C_h k
  have hexpand : ∀ ω : (K_idx × M_idx → ℂ) × (τ_idx × M_idx → ℂ) × (M_idx → ℂ),
      softEstimatedUE
          (mrcReceiver (blmmseChannelEstMat ρ C_h P A_p C_rp
            (quantizedPilotVec ρ K (receivedPilotVec ρ P ω.1 ω.2.1))))
          (quantizedDataVec ρ K (receivedDataVec ρ (vecInv ω.1) x ω.2.2)) k =
        (√ρ : ℂ) * ∑ m : M_idx, ∑ p : τ_idx × M_idx, W p m *
          (quantizedDataVec ρ K (receivedDataVec ρ (vecInv ω.1) x ω.2.2) m *
            star (quantizedPilotVec ρ K (receivedPilotVec ρ P ω.1 ω.2.1) p)) := fun ω ↦
    softEstimatedUE_mrc_blmmse_expand ρ (fun j ↦ (hC j).isHermitian) P hA hCrp _ _ k
  have hint_prod : ∀ m : M_idx, ∀ p : τ_idx × M_idx,
      Integrable (fun ω : (K_idx × M_idx → ℂ) × (τ_idx × M_idx → ℂ) × (M_idx → ℂ) ↦
          W p m * (quantizedDataVec ρ K (receivedDataVec ρ (vecInv ω.1) x ω.2.2) m *
            star (quantizedPilotVec ρ K (receivedPilotVec ρ P ω.1 ω.2.1) p)))
        (channelNoiseLaw C_h) := fun m p ↦
    (integrable_quantizedDataVec_mul_star_quantizedPilotVec ρ K C_h P x m p).const_mul (W p m)
  rw [expectedSoftSymbolMRC_def]
  simp_rw [hexpand]
  rw [integral_const_mul, integral_finsetSum _ fun m _ ↦ integrable_finsetSum _ fun p _ ↦
    hint_prod m p]
  refine congrArg ((√ρ : ℂ) * ·) ?_
  calc (∑ m : M_idx, ∫ ω, ∑ p : τ_idx × M_idx, W p m *
          (quantizedDataVec ρ K (receivedDataVec ρ (vecInv ω.1) x ω.2.2) m *
            star (quantizedPilotVec ρ K (receivedPilotVec ρ P ω.1 ω.2.1) p))
        ∂channelNoiseLaw C_h)
      = ∑ m : M_idx, ∑ p : τ_idx × M_idx,
          W p m * quantizedCrossCovClosedForm ρ K C_h P x m p := by
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [integral_finsetSum _ fun p _ ↦ hint_prod m p]
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        rw [integral_const_mul,
          integral_quantizedDataVec_mul_star_quantizedPilotVec_eq_closedForm hρ K hC hP x m p]
    _ = ∑ p : τ_idx × M_idx, ∑ m : M_idx,
          W p m * quantizedCrossCovClosedForm ρ K C_h P x m p := Finset.sum_comm
    _ = Matrix.trace (W * quantizedCrossCovClosedForm ρ K C_h P x) := by
        simp [Matrix.trace, Matrix.diag, Matrix.mul_apply]

/-- Cyclically permuted trace variant of Theorem 1 via `Matrix.trace_mul_comm`. -/
theorem expectedSoftSymbolMRC_eq_formula_trace_comm
    {ρ : ℝ} (hρ : 0 ≤ ρ) (K : ℕ) {M_idx K_idx τ_idx : Type*}
    [Fintype K_idx] [Fintype M_idx] [Fintype τ_idx]
    [DecidableEq K_idx] [DecidableEq M_idx] [DecidableEq τ_idx]
    {C_h : K_idx → Matrix M_idx M_idx ℂ} (hC : ∀ k, (C_h k).PosSemidef)
    {P : Matrix τ_idx K_idx ℂ} (hP : ∀ u k, Complex.normSq (P u k) = 1)
    {A_p C_rp : Matrix (τ_idx × M_idx) (τ_idx × M_idx) ℂ}
    (hA : A_p.IsHermitian) (hCrp : C_rp.IsHermitian) (x : K_idx → ℂ) (k : K_idx) :
    expectedSoftSymbolMRC ρ K C_h P A_p C_rp x k =
      (√ρ : ℂ) * Matrix.trace
        (quantizedCrossCovClosedForm ρ K C_h P x *
          (C_rp⁻¹ * A_p * (kroneckerPilotUE M_idx P k).map star * C_h k)) := by
  rw [expectedSoftSymbolMRC_eq_formula hρ K hC hP hA hCrp x k, Matrix.trace_mul_comm]

/-- Specialization of Theorem 1 (`\label{thm:main}`, Eq. `\eqref{eq:Ex MRC}`) with
`pilotBussgangGain` and `quantizedPilotCovClosedForm`. -/
theorem expectedSoftSymbolMRC_canonical_eq_formula
    {ρ : ℝ} (hρ : 0 ≤ ρ) (K : ℕ) {M_idx K_idx τ_idx : Type*}
    [Fintype K_idx] [Fintype M_idx] [Fintype τ_idx]
    [DecidableEq K_idx] [DecidableEq M_idx] [DecidableEq τ_idx]
    {C_h : K_idx → Matrix M_idx M_idx ℂ} (hC : ∀ k, (C_h k).PosSemidef)
    {P : Matrix τ_idx K_idx ℂ} (hP : ∀ u k, Complex.normSq (P u k) = 1)
    (x : K_idx → ℂ) (k : K_idx) :
    expectedSoftSymbolMRC ρ K C_h P (pilotBussgangGain ρ K C_h P)
        (quantizedPilotCovClosedForm ρ K C_h P) x k =
      (√ρ : ℂ) * Matrix.trace
        ((quantizedPilotCovClosedForm ρ K C_h P)⁻¹ * pilotBussgangGain ρ K C_h P *
          (kroneckerPilotUE M_idx P k).map star * C_h k *
          quantizedCrossCovClosedForm ρ K C_h P x) :=
  expectedSoftSymbolMRC_eq_formula hρ K hC hP (isHermitian_pilotBussgangGain ρ K C_h P)
    (isHermitian_quantizedPilotCovClosedForm ρ K (fun j ↦ (hC j).isHermitian) P) x k

/-! ### Intended-Domain Non-Vacuity Witness ($K = M = \tau = 2$) -/

private lemma posDef_of_isHermitian_strictDiagDominant {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A.IsHermitian)
    (hdom : ∀ i : ι, ∑ j ∈ Finset.univ.erase i, ‖A i j‖ < (A i i).re) : A.PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hA fun v hv ↦ ?_
  have him_zero : 0 = (star v ⬝ᵥ A *ᵥ v).im := by
    have hc : star (star v ⬝ᵥ A *ᵥ v) = star v ⬝ᵥ A *ᵥ v := by
      rw [← star_dotProduct, star_mulVec, hA.eq, dotProduct_mulVec]
    have him := congrArg Complex.im hc
    rw [Complex.star_def, Complex.conj_im] at him; linarith
  let B : ι → ι → ℝ := fun i j ↦ if i = j then 0 else ‖A i j‖
  have hB_sym : ∀ i j, B i j = B j i := fun i j ↦ by
    by_cases h : i = j
    · subst h; rfl
    · simp only [B, ite_eq_right h, ite_eq_right (Ne.symm h)]
      have hji := congrFun (congrFun hA.eq j) i
      rw [Matrix.conjTranspose_apply] at hji; rw [← hji, norm_star]
  have hB_erase : ∀ (i : ι) (g : ι → ℝ),
      (∑ j ∈ Finset.univ.erase i, ‖A i j‖ * g j) = ∑ j, B i j * g j := fun i g ↦ by
    rw [← Finset.sum_erase_add _ (fun j ↦ B i j * g j) (Finset.mem_univ i),
      show B i i * g i = 0 by simp [B], add_zero]
    exact Finset.sum_congr rfl fun j hj ↦ by simp [B, (Finset.ne_of_mem_erase hj).symm]
  have habs_off : |∑ i : ι, ∑ j ∈ Finset.univ.erase i, (star (v i) * A i j * v j).re| ≤
      ∑ i : ι, (∑ j ∈ Finset.univ.erase i, ‖A i j‖) * ‖v i‖ ^ 2 := by
    calc |∑ i : ι, ∑ j ∈ Finset.univ.erase i, (star (v i) * A i j * v j).re|
        ≤ ∑ i : ι, ∑ j ∈ Finset.univ.erase i, ‖star (v i) * A i j * v j‖ :=
          (Finset.abs_sum_le_sum_abs _ _).trans <| Finset.sum_le_sum fun i _ ↦
            (Finset.abs_sum_le_sum_abs _ _).trans <| Finset.sum_le_sum fun j _ ↦
              Complex.abs_re_le_norm _
      _ ≤ ∑ i : ι, ∑ j ∈ Finset.univ.erase i, ‖A i j‖ * ((‖v i‖ ^ 2 + ‖v j‖ ^ 2) / 2) :=
          Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ by
            rw [norm_mul, norm_mul, norm_star]
            nlinarith [sq_nonneg (‖v i‖ - ‖v j‖), norm_nonneg (A i j)]
      _ = ∑ i : ι, (∑ j, B i j) * ‖v i‖ ^ 2 := by
          have h1 : ∀ i, ∑ j ∈ Finset.univ.erase i, ‖A i j‖ * ((‖v i‖ ^ 2 + ‖v j‖ ^ 2) / 2) =
              (1 / 2) * ∑ j, B i j * ‖v i‖ ^ 2 + (1 / 2) * ∑ j, B i j * ‖v j‖ ^ 2 := fun i ↦ by
            rw [hB_erase i (fun j ↦ (‖v i‖ ^ 2 + ‖v j‖ ^ 2) / 2), Finset.mul_sum, Finset.mul_sum,
              ← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun j _ ↦ by ring
          simp_rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum]
          have hswap : (∑ i : ι, ∑ j : ι, B i j * ‖v j‖ ^ 2) =
              ∑ i : ι, ∑ j : ι, B i j * ‖v i‖ ^ 2 := by
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by rw [hB_sym]
          rw [hswap]; simp_rw [← Finset.sum_mul]; ring
      _ = ∑ i : ι, (∑ j ∈ Finset.univ.erase i, ‖A i j‖) * ‖v i‖ ^ 2 :=
          Finset.sum_congr rfl fun i _ ↦
            congrArg (· * ‖v i‖ ^ 2) (by simpa using (hB_erase i (fun _ ↦ 1)).symm)
  have hre_pos : 0 < (star v ⬝ᵥ A *ᵥ v).re := by
    have hdecomp : (star v ⬝ᵥ A *ᵥ v).re = (∑ i : ι, ‖v i‖ ^ 2 * (A i i).re) +
        ∑ i : ι, ∑ j ∈ Finset.univ.erase i, (star (v i) * A i j * v j).re := by
      simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum, Complex.re_sum,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i), add_comm]
      congr 1
      · have hdiag : star (v i) * (A i i * v i) = ((Complex.normSq (v i) : ℝ) : ℂ) * A i i := by
          rw [Complex.star_def, mul_left_comm, mul_comm (conj (v i)) (v i), Complex.mul_conj,
            mul_comm]
        rw [hdiag, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
          Complex.normSq_eq_norm_sq]
      · exact Finset.sum_congr rfl fun j _ ↦ by rw [mul_assoc]
    obtain ⟨i₀, hi₀⟩ : ∃ i₀ : ι, v i₀ ≠ 0 := by
      by_contra hnone; push Not at hnone; exact hv (funext hnone)
    have hsum_pos : 0 < ∑ i : ι, ((A i i).re - ∑ j ∈ Finset.univ.erase i, ‖A i j‖) * ‖v i‖ ^ 2 :=
      Finset.sum_pos' (fun i _ ↦ mul_nonneg (sub_nonneg.mpr (hdom i).le) (sq_nonneg _))
        ⟨i₀, Finset.mem_univ i₀,
          mul_pos (sub_pos.mpr (hdom i₀)) (sq_pos_of_pos (norm_pos_iff.mpr hi₀))⟩
    have hdiff : (∑ i : ι, ((A i i).re - ∑ j ∈ Finset.univ.erase i, ‖A i j‖) * ‖v i‖ ^ 2) =
        (∑ i : ι, ‖v i‖ ^ 2 * (A i i).re) -
          ∑ i : ι, (∑ j ∈ Finset.univ.erase i, ‖A i j‖) * ‖v i‖ ^ 2 := by
      rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun i _ ↦ by ring
    linarith [(abs_le.mp habs_off).1]
  exact Complex.pos_iff.mpr ⟨hre_pos, him_zero⟩

/-- Explicit non-diagonal Hermitian `PosDef` channel covariance matrices on $M = K = 2$:
$\mathbf{C}_{\mathbf{h}_0} = \begin{pmatrix} 1 & 1/10 \\ 1/10 & 1 \end{pmatrix}$ and
$\mathbf{C}_{\mathbf{h}_1} = \begin{pmatrix} 1 & j/10 \\ -j/10 & 1 \end{pmatrix}$. -/
def witnessChannelCov (k : Fin 2) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j ↦
    if i = j then 1 else if k = 0 then (1 / 10 : ℂ)
    else if i = 0 then ⟨0, 1 / 10⟩ else ⟨0, -(1 / 10)⟩

/-- Unfolding lemma for `witnessChannelCov`. -/
theorem witnessChannelCov_def (k : Fin 2) :
    witnessChannelCov k = Matrix.of fun i j ↦
      if i = j then 1 else if k = 0 then (1 / 10 : ℂ)
      else if i = 0 then ⟨0, 1 / 10⟩ else ⟨0, -(1 / 10)⟩ := (rfl)

@[simp]
theorem witnessChannelCov_apply (k i j : Fin 2) :
    witnessChannelCov k i j = if i = j then 1 else if k = 0 then (1 / 10 : ℂ)
      else if i = 0 then ⟨0, 1 / 10⟩ else ⟨0, -(1 / 10)⟩ := (rfl)

/-- Explicit 2×2 Hadamard pilot matrix with unit-modulus entries $|P_{u,k}|^2 = 1$. -/
def witnessPilotMat : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun u k ↦ if u = 1 ∧ k = 1 then (-1 : ℂ) else (1 : ℂ)

/-- Unfolding lemma for `witnessPilotMat`. -/
theorem witnessPilotMat_def :
    witnessPilotMat = Matrix.of fun u k ↦ if u = 1 ∧ k = 1 then (-1 : ℂ) else (1 : ℂ) := (rfl)

@[simp]
theorem witnessPilotMat_apply (u k : Fin 2) :
    witnessPilotMat u k = if u = 1 ∧ k = 1 then (-1 : ℂ) else (1 : ℂ) := (rfl)

/-- Explicit 16-QAM transmit symbol vector $\mathbf{x} \in \mathcal{S}^2$. -/
def witnessTransmitVec : Fin 2 → ℂ :=
  fun k ↦ if k = 0 then qam16Point 1 1 else qam16Point 1 (-3)

/-- Unfolding lemma for `witnessTransmitVec`. -/
theorem witnessTransmitVec_def :
    witnessTransmitVec = fun k ↦ if k = 0 then qam16Point 1 1 else qam16Point 1 (-3) := (rfl)

@[simp]
theorem witnessTransmitVec_apply (k : Fin 2) :
    witnessTransmitVec k = if k = 0 then qam16Point 1 1 else qam16Point 1 (-3) := (rfl)

/-- Both witness channel covariance matrices are Hermitian and positive definite. -/
theorem witnessChannelCov_posDef (k : Fin 2) : (witnessChannelCov k).PosDef := by
  have hh : (witnessChannelCov k).IsHermitian := by
    ext i j; fin_cases k <;> fin_cases i <;> fin_cases j <;>
      simp [Matrix.conjTranspose_apply, Complex.ext_iff]
  refine posDef_of_isHermitian_strictDiagDominant hh fun i ↦ ?_
  fin_cases k <;> fin_cases i <;>
    rw [Finset.sum_erase_eq_sub (Finset.mem_univ _), Fin.sum_univ_two] <;>
    simp [Complex.norm_def, Complex.normSq_mk] <;> norm_num

/-- Every entry of `witnessPilotMat` has unit modulus. -/
theorem witnessPilotMat_normSq_eq_one (u k : Fin 2) :
    Complex.normSq (witnessPilotMat u k) = 1 := by
  fin_cases u <;> fin_cases k <;> simp

/-- Every entry of `witnessTransmitVec` belongs to `qam16Constellation`. -/
theorem witnessTransmitVec_mem_qam16Constellation (k : Fin 2) :
    witnessTransmitVec k ∈ qam16Constellation := by
  rw [qam16Constellation_def, qam16Shell1_def, qam16Shell2_def]
  fin_cases k <;> simp [witnessTransmitVec_apply]

private lemma abs_omegaArcsin_le_third_of_abs_le_half {t : ℝ} (ht : |t| ≤ 1 / 2) :
    |omegaArcsin t| ≤ 1 / 3 := by
  have hpi : 0 ≤ (2 / π : ℝ) := by positivity
  have ha_le : Real.arcsin t ≤ Real.arcsin (1 / 2) := Real.arcsin_le_arcsin (abs_le.mp ht).2
  have ha_ge : -Real.arcsin (1 / 2) ≤ Real.arcsin t := by
    simpa [Real.arcsin_neg] using Real.arcsin_le_arcsin (abs_le.mp ht).1
  have hhalf : 2 / π * Real.arcsin (1 / 2) = 1 / 3 := by rw [← omegaArcsin_def, omegaArcsin_half]
  rw [abs_le, omegaArcsin_def]; constructor <;> nlinarith

/-- Strict diagonal dominance implies positive definiteness (and invertibility) of
$\mathbf{C}_{\mathbf{r}_{\mathrm{p}}}$ at the witness parameters. -/
theorem posDef_quantizedPilotCovClosedForm_witness :
    (quantizedPilotCovClosedForm 1 2 witnessChannelCov witnessPilotMat).PosDef := by
  refine posDef_of_isHermitian_strictDiagDominant (isHermitian_quantizedPilotCovClosedForm 1 2
    (fun k ↦ (witnessChannelCov_posDef k).isHermitian) witnessPilotMat) fun ⟨u, m⟩ ↦ ?_
  rw [quantizedPilotCovClosedForm_apply_diag]
  have hα : ∀ l : Fin 2, alphaParam 1 witnessChannelCov l = 3 := fun l ↦ by
    rw [alphaParam_def, Fin.sum_univ_two]; fin_cases l <;> norm_num
  have hoff_zero : ∀ {m u v : Fin 2}, u ≠ v →
      ‖quantizedPilotCovClosedForm 1 2 witnessChannelCov witnessPilotMat (u, m) (v, m)‖ = 0 := by
    intro m u v huv
    have hz : zetaParam 1 witnessChannelCov witnessPilotMat m m u v = 0 := by
      rw [zetaParam_def, hα m, Fin.sum_univ_two]
      fin_cases m <;> fin_cases u <;> fin_cases v <;> simp_all
    rw [quantizedPilotCovClosedForm_apply_offDiag _ _ _ _ (by simp [huv]), hz]
    simp [Complex.ext_iff]
  have hoff_le_sqrt2 : ∀ {m n u v : Fin 2}, m ≠ n →
      ‖quantizedPilotCovClosedForm 1 2 witnessChannelCov witnessPilotMat (u, m) (v, n)‖ ≤ √2 := by
    intro m n u v hmn
    have hzd : |(zetaParam 1 witnessChannelCov witnessPilotMat m n u v).re| ≤ 1 / 2 ∧
        |(zetaParam 1 witnessChannelCov witnessPilotMat m n u v).im| ≤ 1 / 2 := by
      rw [zetaParam_def, hα m, hα n, Fin.sum_univ_two]
      fin_cases m <;> fin_cases n <;> fin_cases u <;> fin_cases v <;>
        simp_all [Complex.mul_re, Complex.mul_im] <;> norm_num
    have hω₁ := abs_omegaArcsin_le_third_of_abs_le_half hzd.1
    have hω₂ := abs_omegaArcsin_le_third_of_abs_le_half hzd.2
    have hsq_le : ∀ y : ℝ, |y| ≤ 1 / 3 → y ^ 2 ≤ 1 / 9 := fun y hy ↦ by
      nlinarith [sq_abs y, abs_nonneg y]
    have hnorm_z : ‖(⟨omegaArcsin (zetaParam 1 witnessChannelCov witnessPilotMat m n u v).re,
          -omegaArcsin (zetaParam 1 witnessChannelCov witnessPilotMat m n u v).im⟩ : ℂ)‖ ≤
        √2 / 3 := by
      rw [Complex.norm_def, Complex.normSq_mk, ← sq, ← sq]
      calc √((omegaArcsin (zetaParam 1 witnessChannelCov witnessPilotMat m n u v).re) ^ 2 +
            (-omegaArcsin (zetaParam 1 witnessChannelCov witnessPilotMat m n u v).im) ^ 2)
          ≤ √(2 / 9) := Real.sqrt_le_sqrt
            (by linarith [hsq_le _ hω₁, hsq_le _ (by simpa using hω₂)])
        _ = √2 / 3 := by
            rw [Real.sqrt_div (by norm_num),
              show √(9 : ℝ) = 3 by
                rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    rw [quantizedPilotCovClosedForm_apply_offDiag _ _ _ _ (by simp [hmn]), norm_mul,
      show ‖((1 * ((2 : ℕ) : ℝ) + 1 : ℝ) : ℂ)‖ = 3 by norm_num]
    linarith
  have hsplit : ∀ (g : Fin 2 × Fin 2 → ℝ),
      ∑ q ∈ Finset.univ.erase (u, m), g q = g (u + 1, m) + (g (0, m + 1) + g (1, m + 1)) := by
    intro g
    have hsub := Finset.sum_erase_add (Finset.univ : Finset (Fin 2 × Fin 2)) g
      (Finset.mem_univ (u, m))
    rw [Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two] at hsub
    fin_cases u <;> fin_cases m <;> simp at hsub ⊢ <;> linarith
  have h1 := hoff_zero (by fin_cases u <;> decide : u ≠ u + 1) (m := m)
  have hm_ne : m ≠ m + 1 := by fin_cases m <;> decide
  have h2 := hoff_le_sqrt2 (u := u) (v := 0) hm_ne
  have h3 := hoff_le_sqrt2 (u := u) (v := 1) hm_ne
  have hsqrt2_lt : 2 * √2 < 3 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]
  rw [hsplit]; norm_num; linarith

/-- Intended-domain non-vacuity witness for Theorem 1 (`\label{thm:main}`): at $\rho = 1$,
$K = M = \tau = 2$, `witnessChannelCov`, `witnessPilotMat`, and `witnessTransmitVec` jointly satisfy
all hypotheses of Theorem 1 with non-diagonal complex Hermitian covariances,
$\mathbf{C}_{\mathbf{r}_{\mathrm{p}}}$ is positive definite (hence invertible), and the Theorem 1
trace identity holds for every UE. -/
theorem mrcExpectation_nonvacuity_witness :
    (0 : ℝ) ≤ 1 ∧ (∀ k : Fin 2, (witnessChannelCov k).PosDef) ∧
      witnessChannelCov 0 0 1 ≠ 0 ∧ (witnessChannelCov 1 0 1).im ≠ 0 ∧
      (∀ u k : Fin 2, Complex.normSq (witnessPilotMat u k) = 1) ∧
      (∀ k : Fin 2, witnessTransmitVec k ∈ qam16Constellation) ∧
      (pilotBussgangGain 1 2 witnessChannelCov witnessPilotMat).IsHermitian ∧
      (quantizedPilotCovClosedForm 1 2 witnessChannelCov witnessPilotMat).PosDef ∧
      IsUnit (quantizedPilotCovClosedForm 1 2 witnessChannelCov witnessPilotMat) ∧
      (∀ k : Fin 2, expectedSoftSymbolMRC 1 2 witnessChannelCov witnessPilotMat
          (pilotBussgangGain 1 2 witnessChannelCov witnessPilotMat)
          (quantizedPilotCovClosedForm 1 2 witnessChannelCov witnessPilotMat)
          witnessTransmitVec k =
        (√(1 : ℝ) : ℂ) * Matrix.trace
          ((quantizedPilotCovClosedForm 1 2 witnessChannelCov witnessPilotMat)⁻¹ *
            pilotBussgangGain 1 2 witnessChannelCov witnessPilotMat *
            (kroneckerPilotUE (Fin 2) witnessPilotMat k).map star *
            witnessChannelCov k *
            quantizedCrossCovClosedForm 1 2 witnessChannelCov witnessPilotMat
              witnessTransmitVec)) := by
  have hC_pos : ∀ k : Fin 2, (witnessChannelCov k).PosDef := witnessChannelCov_posDef
  have hCrp_pos : (quantizedPilotCovClosedForm 1 2 witnessChannelCov witnessPilotMat).PosDef :=
    posDef_quantizedPilotCovClosedForm_witness
  refine ⟨by norm_num, hC_pos, by simp [witnessChannelCov_apply], by simp [witnessChannelCov_apply],
    witnessPilotMat_normSq_eq_one, witnessTransmitVec_mem_qam16Constellation,
    isHermitian_pilotBussgangGain 1 2 witnessChannelCov witnessPilotMat, hCrp_pos, hCrp_pos.isUnit,
    fun k ↦ expectedSoftSymbolMRC_canonical_eq_formula (by norm_num) 2
      (fun j ↦ (hC_pos j).posSemidef) witnessPilotMat_normSq_eq_one witnessTransmitVec k⟩

end Papers.arxiv_2312_04183
end
