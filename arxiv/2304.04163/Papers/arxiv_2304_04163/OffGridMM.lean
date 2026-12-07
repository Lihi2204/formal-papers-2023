module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Puguang An, Peng Yang, Xianbin Cao, Kun Guo,
Yue Gao, and Tony Q. S. Quek, "Energy-Efficient URLLC Service Provision via a Near-Space
Information Network", arXiv:2304.04163 (v6), https://arxiv.org/abs/2304.04163. Original paper
copyright (c) 2023-2024 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Papers.arxiv_2304_04163.ChannelEstimation
public import TauCeti.Probability.Density
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Matrix.PosDef
import TauCeti.InformationTheory.KullbackLeibler.ChangeOfReference

/-!
# Off-Grid Sparse Channel Estimation via Majorization-Minimization (Theorem 1 & Appendix B)

This module formalizes Theorem 1 (Section III.D, Eq. (21)) and Appendix B Eqs. (46)–(52) of
*Energy-Efficient URLLC Service Provision via a Near-Space Information Network*
(`arXiv:2304.04163v6`), covering:

1. **Measure-theoretic EM/MM surrogate and Kullback-Leibler minorization** (Section III.D &
   Appendix B, Eqs. (46)–(51)): the marginal likelihood
   $p(\bm{y}, \Delta\bm{\phi}) = \int p(\bm{x}, \bm{y}, \Delta\bm{\phi})\,\mathrm{d}\mu(\bm{x})$
   over an arbitrary measurable latent space $(X, \mu)$, the induced posterior probability density
   and measure `posteriorMeasure`, the MM surrogate `mmSurrogate`, the exact KL-divergence
   minorization identity $r(\Delta\bm{\phi}; \Delta\bm{\dot{\phi}}) =
   \ln p(\bm{y}, \Delta\bm{\phi}) - D_{\mathrm{KL}}(p(\cdot \mid \bm{y}, \Delta\bm{\dot{\phi}})
   \parallel p(\cdot \mid \bm{y}, \Delta\bm{\phi}))$ via `InformationTheory.klDiv` and Gibbs'
   inequality, tangency at $\Delta\bm{\dot{\phi}}$, multivariate `HasFDerivAt` and scalar
   `HasDerivAt` gradient matching at $\Delta\bm{\dot{\phi}}$, monotonic log-likelihood ascent,
   and joint non-vacuity witness `exists_mmSurrogate_gaussian_joint_witness` on complex Gaussian
   Lebesgue space.
2. **Gaussian posterior surrogate expectation & Bernoulli-Gaussian prior bridge** (Section III.B
   Eq. (14) & Appendix B, Eq. (52)): exact proof that the expectation of
   $-\frac{1}{\sigma_e^2}\|\bm{y} - \bm{F}\bm{x}\|^2$ under the canonical complex Gaussian law
   `properComplexGaussianMeasure xPostB ((vPostB : ℂ) • 1)` equals `gaussianSurrogateObj`,
   general positive-density bridge `approxMmSurrogate_eq_const_add_gaussianSurrogateObj`, direct
   singular Bernoulli-Gaussian mixture prior formalization (`bgMarginalPriorMeasure`,
   `bgPriorMeasure`, `bgJointMeasure`, `bgApproxMmSurrogate`), unconditional Radon-Nikodym
   derivation `bgApproxMmSurrogate_eq_const_add_gaussianSurrogateObj`, and Frobenius trace identity
   $\mathrm{Re}(\mathrm{tr}(\bm{F}\bm{F}^{\mathrm{H}})) = \sum_{p,n} |F_{p,n}|^2$.

## Source correspondence

* Section III.D, Theorem 1 & Eq. (21) (lines 742–749) and Appendix B,
  Eqs. (46)–(51) (lines 1443–1471):
  `Papers.arxiv_2304_04163.marginalLikelihood`, `Papers.arxiv_2304_04163.posteriorProb`,
  `Papers.arxiv_2304_04163.posteriorMeasure`, `Papers.arxiv_2304_04163.mmSurrogate`,
  `Papers.arxiv_2304_04163.mmSurrogate_self`,
  `Papers.arxiv_2304_04163.mmSurrogate_eq_log_sub_klDiv`,
  `Papers.arxiv_2304_04163.mmSurrogate_le_log_marginalLikelihood`,
  `Papers.arxiv_2304_04163.mmSurrogate_fderiv_eq_log_marginalLikelihood_fderiv`,
  `Papers.arxiv_2304_04163.mmSurrogate_deriv_eq_log_marginalLikelihood_deriv`,
  `Papers.arxiv_2304_04163.log_marginalLikelihood_le_of_mmSurrogate_le`,
  `Papers.arxiv_2304_04163.exists_mmSurrogate_gaussian_joint_witness`.
* Section III.B (lines 590–608) & Appendix B, Eq. (52) (lines 1472–1478):
  `Papers.arxiv_2304_04163.gaussianSurrogateObj`,
  `Papers.arxiv_2304_04163.trace_mul_conjTranspose_re`,
  `Papers.arxiv_2304_04163.integral_gaussianSurrogate_eq_gaussianSurrogateObj`,
  `Papers.arxiv_2304_04163.approxMmSurrogate`,
  `Papers.arxiv_2304_04163.integral_log_vecComplexGaussianPdf_eq_gaussianSurrogateObj`,
  `Papers.arxiv_2304_04163.approxMmSurrogate_eq_const_add_gaussianSurrogateObj`,
  `Papers.arxiv_2304_04163.approxMmSurrogate_le_iff_gaussianSurrogateObj_le`,
  `Papers.arxiv_2304_04163.bgMarginalPriorMeasure`,
  `Papers.arxiv_2304_04163.bgPriorMeasure`,
  `Papers.arxiv_2304_04163.bgJointMeasure`,
  `Papers.arxiv_2304_04163.bgApproxMmSurrogate`,
  `Papers.arxiv_2304_04163.integrable_bgPrior_crossEntropy`,
  `Papers.arxiv_2304_04163.bgApproxMmSurrogate_eq_const_add_gaussianSurrogateObj`,
  `Papers.arxiv_2304_04163.bgApproxMmSurrogate_le_iff_gaussianSurrogateObj_le`.

## Formalization Notes

* In Appendix B (line 1472), the estimated Gaussian posterior density is written
  $\hat{p}(\bm{x}) = \mathcal{CN}(0; \bm{x}_B^{\mathrm{post}}, v_B^{\mathrm{post}}\bm{I})$ with
  argument $0$ instead of $\bm{x}$; in `integral_gaussianSurrogate_eq_gaussianSurrogateObj`,
  `approxMmSurrogate`, and `bgApproxMmSurrogate` we integrate against
  `properComplexGaussianMeasure xPostB ((vPostB : ℂ) • 1)`.
-/

public section

namespace Papers.arxiv_2304_04163

open Matrix MeasureTheory InformationTheory ProbabilityTheory TauCeti.Probability
open scoped BigOperators ComplexConjugate ComplexOrder ENNReal

/-! ### Section III.D & Appendix B: Measure-Theoretic MM Surrogate and KL Minorization -/

/-- Marginal likelihood $p(\bm{y}, \Delta\bm{\phi}) =
\int_X p(\bm{x}, \bm{y}, \Delta\bm{\phi})\,\mathrm{d}\mu(\bm{x})$ with respect to reference
measure `μ` on the latent space `X`. -/ @[nolint defsWithUnderscore]
noncomputable def marginalLikelihood {X Φ : Type*} [MeasurableSpace X] (μ : Measure X)
    (pJoint : X → Φ → ℝ) (φ : Φ) : ℝ :=
  ∫ x : X, pJoint x φ ∂μ

/-- Definitional unfolding of `marginalLikelihood`. -/
theorem marginalLikelihood_def {X Φ : Type*} [MeasurableSpace X] (μ : Measure X)
    (pJoint : X → Φ → ℝ) (φ : Φ) :
    marginalLikelihood μ pJoint φ = ∫ x : X, pJoint x φ ∂μ := by rfl

/-- Under `NeZero μ`, pointwise strict positivity of `pJoint · φ`, and `Integrable`, the marginal
likelihood is strictly positive. -/
theorem marginalLikelihood_pos {X Φ : Type*} [MeasurableSpace X] (μ : Measure X) [NeZero μ]
    (pJoint : X → Φ → ℝ) {φ : Φ} (hInt : Integrable (fun x ↦ pJoint x φ) μ)
    (hpos : ∀ x : X, 0 < pJoint x φ) :
    0 < marginalLikelihood μ pJoint φ := by
  rw [marginalLikelihood_def,
    integral_pos_iff_support_of_nonneg (fun x ↦ (hpos x).le) hInt]
  have hsupp : Function.support (fun x ↦ pJoint x φ) = Set.univ := by
    ext x
    simp [Function.mem_support, (hpos x).ne']
  rw [hsupp]
  exact NeZero.pos _

/-- Posterior density $p(\bm{x} \mid \bm{y}, \Delta\bm{\phi}) =
p(\bm{x}, \bm{y}, \Delta\bm{\phi}) / p(\bm{y}, \Delta\bm{\phi})$ relative to `μ`. -/
@[nolint defsWithUnderscore]
noncomputable def posteriorProb {X Φ : Type*} [MeasurableSpace X] (μ : Measure X)
    (pJoint : X → Φ → ℝ) (x : X) (φ : Φ) : ℝ :=
  pJoint x φ / marginalLikelihood μ pJoint φ

/-- Definitional unfolding of `posteriorProb`. -/
theorem posteriorProb_def {X Φ : Type*} [MeasurableSpace X] (μ : Measure X)
    (pJoint : X → Φ → ℝ) (x : X) (φ : Φ) :
    posteriorProb μ pJoint x φ = pJoint x φ / marginalLikelihood μ pJoint φ := by rfl

/-- For strictly positive integrable `pJoint` on `[NeZero μ]`, the posterior density is strictly
positive everywhere. -/
theorem posteriorProb_pos {X Φ : Type*} [MeasurableSpace X] (μ : Measure X) [NeZero μ]
    (pJoint : X → Φ → ℝ) {φ : Φ} (hInt : Integrable (fun x ↦ pJoint x φ) μ)
    (hpos : ∀ x : X, 0 < pJoint x φ) (x : X) :
    0 < posteriorProb μ pJoint x φ :=
  div_pos (hpos x) (marginalLikelihood_pos μ pJoint hInt hpos)

/-- For strictly positive integrable `pJoint` on `[NeZero μ]`, the posterior density integrates
to `1` against `μ`. -/
theorem integral_posteriorProb_eq_one {X Φ : Type*} [MeasurableSpace X] (μ : Measure X)
    [NeZero μ] (pJoint : X → Φ → ℝ) {φ : Φ} (hInt : Integrable (fun x ↦ pJoint x φ) μ)
    (hpos : ∀ x : X, 0 < pJoint x φ) :
    ∫ x : X, posteriorProb μ pJoint x φ ∂μ = 1 := by
  have hM : 0 < marginalLikelihood μ pJoint φ := marginalLikelihood_pos μ pJoint hInt hpos
  simp_rw [posteriorProb_def, div_eq_mul_inv]
  rw [integral_mul_const, ← marginalLikelihood_def, mul_inv_cancel₀ hM.ne']

/-- Posterior probability measure $p(\cdot \mid \bm{y}, \Delta\bm{\phi})\,\mathrm{d}\mu$ on the
latent space `X`, defined as
`μ.withDensity (fun x ↦ ENNReal.ofReal (posteriorProb μ pJoint x φ))`. -/
@[nolint defsWithUnderscore]
noncomputable def posteriorMeasure {X Φ : Type*} [MeasurableSpace X] (μ : Measure X)
    (pJoint : X → Φ → ℝ) (φ : Φ) : Measure X :=
  μ.withDensity (fun x ↦ ENNReal.ofReal (posteriorProb μ pJoint x φ))

/-- Definitional unfolding of `posteriorMeasure`. -/
theorem posteriorMeasure_def {X Φ : Type*} [MeasurableSpace X] (μ : Measure X)
    (pJoint : X → Φ → ℝ) (φ : Φ) :
    posteriorMeasure μ pJoint φ =
      μ.withDensity (fun x ↦ ENNReal.ofReal (posteriorProb μ pJoint x φ)) := by rfl

/-- For strictly positive, integrable, `AEMeasurable` joint density `pJoint · φ` on `[NeZero μ]`,
`posteriorMeasure μ pJoint φ` is a probability measure (`IsProbabilityMeasure`). -/
theorem isProbabilityMeasure_posteriorMeasure {X Φ : Type*} [MeasurableSpace X] (μ : Measure X)
    [NeZero μ] (pJoint : X → Φ → ℝ) {φ : Φ} (hInt : Integrable (fun x ↦ pJoint x φ) μ)
    (hpos : ∀ x : X, 0 < pJoint x φ) :
    IsProbabilityMeasure (posteriorMeasure μ pJoint φ) := by
  refine ⟨?_⟩
  rw [posteriorMeasure_def, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
  have hIntPost : Integrable (fun x ↦ posteriorProb μ pJoint x φ) μ := by
    have h := hInt.div_const (marginalLikelihood μ pJoint φ)
    simpa only [posteriorProb_def] using h
  have hnn : 0 ≤ᵐ[μ] fun x ↦ posteriorProb μ pJoint x φ :=
    ae_of_all _ (fun x ↦ (posteriorProb_pos μ pJoint hInt hpos x).le)
  rw [← ofReal_integral_eq_lintegral_ofReal hIntPost hnn,
    integral_posteriorProb_eq_one μ pJoint hInt hpos, ENNReal.ofReal_one]

/-- Majorization-minimization (MM) surrogate function (Eq. (49)):
$r(\Delta\bm{\phi}; \Delta\bm{\dot{\phi}}) =
\int_X p(\bm{x} \mid \bm{y}, \Delta\bm{\dot{\phi}})
\ln \frac{p(\bm{x}, \bm{y}, \Delta\bm{\phi})}{p(\bm{x} \mid \bm{y}, \Delta\bm{\dot{\phi}})}
\,\mathrm{d}\mu(\bm{x})$. -/ @[nolint defsWithUnderscore]
noncomputable def mmSurrogate {X Φ : Type*} [MeasurableSpace X] (μ : Measure X)
    (pJoint : X → Φ → ℝ) (φ φDot : Φ) : ℝ :=
  ∫ x : X, posteriorProb μ pJoint x φDot *
    Real.log (pJoint x φ / posteriorProb μ pJoint x φDot) ∂μ

/-- Definitional unfolding of `mmSurrogate`. -/
theorem mmSurrogate_def {X Φ : Type*} [MeasurableSpace X] (μ : Measure X)
    (pJoint : X → Φ → ℝ) (φ φDot : Φ) :
    mmSurrogate μ pJoint φ φDot =
      ∫ x : X, posteriorProb μ pJoint x φDot *
        Real.log (pJoint x φ / posteriorProb μ pJoint x φDot) ∂μ := by rfl

/-- MM surrogate tangency condition (Eq. (47)): at $\Delta\bm{\phi} = \Delta\bm{\dot{\phi}}$,
$r(\Delta\bm{\dot{\phi}}; \Delta\bm{\dot{\phi}}) = \ln p(\bm{y}, \Delta\bm{\dot{\phi}})$. -/
theorem mmSurrogate_self {X Φ : Type*} [MeasurableSpace X] (μ : Measure X) [NeZero μ]
    (pJoint : X → Φ → ℝ) {φDot : Φ} (hInt : Integrable (fun x ↦ pJoint x φDot) μ)
    (hpos : ∀ x : X, 0 < pJoint x φDot) :
    mmSurrogate μ pJoint φDot φDot = Real.log (marginalLikelihood μ pJoint φDot) := by
  rw [mmSurrogate_def]
  have hterm : ∀ x : X,
      pJoint x φDot / posteriorProb μ pJoint x φDot = marginalLikelihood μ pJoint φDot := by
    intro x
    rw [posteriorProb_def, div_div_eq_mul_div, mul_div_cancel_left₀ _ (hpos x).ne']
  simp_rw [hterm]
  rw [integral_mul_const, integral_posteriorProb_eq_one μ pJoint hInt hpos, one_mul]

/-- Exact Kullback-Leibler decomposition of the MM surrogate (Appendix B, Eq. (46)):
$r(\Delta\bm{\phi}; \Delta\bm{\dot{\phi}}) = \ln p(\bm{y}, \Delta\bm{\phi}) -
D_{\mathrm{KL}}(p(\cdot \mid \bm{y}, \Delta\bm{\dot{\phi}}) \parallel
p(\cdot \mid \bm{y}, \Delta\bm{\phi}))$
proved via `InformationTheory.klDiv` and `TauCeti.llr_withDensity_exp`. -/
theorem mmSurrogate_eq_log_sub_klDiv {X Φ : Type*} [MeasurableSpace X] (μ : Measure X)
    [NeZero μ] (pJoint : X → Φ → ℝ) {φ φDot : Φ}
    (hInt : Integrable (fun x ↦ pJoint x φ) μ)
    (hIntDot : Integrable (fun x ↦ pJoint x φDot) μ)
    (hpos : ∀ x : X, 0 < pJoint x φ) (hposDot : ∀ x : X, 0 < pJoint x φDot)
    (hSurrInt : Integrable (fun x ↦ posteriorProb μ pJoint x φDot *
      Real.log (pJoint x φ / posteriorProb μ pJoint x φDot)) μ) :
    mmSurrogate μ pJoint φ φDot =
      Real.log (marginalLikelihood μ pJoint φ) -
        (klDiv (posteriorMeasure μ pJoint φDot) (posteriorMeasure μ pJoint φ)).toReal := by
  let P := posteriorMeasure μ pJoint φDot
  let Q := posteriorMeasure μ pJoint φ
  let _ : IsProbabilityMeasure P := isProbabilityMeasure_posteriorMeasure μ pJoint hIntDot hposDot
  let _ : IsProbabilityMeasure Q := isProbabilityMeasure_posteriorMeasure μ pJoint hInt hpos
  have hM : 0 < marginalLikelihood μ pJoint φ := marginalLikelihood_pos μ pJoint hInt hpos
  have hPostDot : Integrable (fun x ↦ posteriorProb μ pJoint x φDot) μ := by
    simpa only [posteriorProb_def] using hIntDot.div_const (marginalLikelihood μ pJoint φDot)
  have hPost : Integrable (fun x ↦ posteriorProb μ pJoint x φ) μ := by
    simpa only [posteriorProb_def] using hInt.div_const (marginalLikelihood μ pJoint φ)
  have hsplit : ∀ x : X,
      posteriorProb μ pJoint x φDot * Real.log (pJoint x φ / posteriorProb μ pJoint x φDot) =
        posteriorProb μ pJoint x φDot * Real.log (marginalLikelihood μ pJoint φ) +
          posteriorProb μ pJoint x φDot *
            Real.log (posteriorProb μ pJoint x φ / posteriorProb μ pJoint x φDot) := by
    intro x
    have hqDot : 0 < posteriorProb μ pJoint x φDot := posteriorProb_pos μ pJoint hIntDot hposDot x
    have hq : 0 < posteriorProb μ pJoint x φ := posteriorProb_pos μ pJoint hInt hpos x
    have heq : pJoint x φ / posteriorProb μ pJoint x φDot =
        marginalLikelihood μ pJoint φ *
          (posteriorProb μ pJoint x φ / posteriorProb μ pJoint x φDot) := by
      rw [posteriorProb_def (φ := φ)]
      field_simp [hM.ne', hqDot.ne']
    rw [heq, Real.log_mul hM.ne' (div_pos hq hqDot).ne', mul_add]
  have hSurr_eq : mmSurrogate μ pJoint φ φDot =
      Real.log (marginalLikelihood μ pJoint φ) +
        ∫ x : X, posteriorProb μ pJoint x φDot *
          Real.log (posteriorProb μ pJoint x φ / posteriorProb μ pJoint x φDot) ∂μ := by
    have h1 : Integrable (fun x ↦ posteriorProb μ pJoint x φDot *
        Real.log (marginalLikelihood μ pJoint φ)) μ := hPostDot.mul_const _
    have h2 : Integrable (fun x ↦ posteriorProb μ pJoint x φDot *
        Real.log (posteriorProb μ pJoint x φ / posteriorProb μ pJoint x φDot)) μ := by
      have hsub : (fun x ↦ posteriorProb μ pJoint x φDot *
          Real.log (posteriorProb μ pJoint x φ / posteriorProb μ pJoint x φDot)) =
          (fun x ↦ posteriorProb μ pJoint x φDot *
            Real.log (pJoint x φ / posteriorProb μ pJoint x φDot) -
            posteriorProb μ pJoint x φDot * Real.log (marginalLikelihood μ pJoint φ)) := by
        ext x
        linarith [hsplit x]
      rw [hsub]
      exact hSurrInt.sub h1
    rw [mmSurrogate_def]
    simp_rw [hsplit]
    rw [integral_add h1 h2, integral_mul_const,
      integral_posteriorProb_eq_one μ pJoint hIntDot hposDot, one_mul]
  let fLog : X → ℝ := fun x ↦
    Real.log (posteriorProb μ pJoint x φDot / posteriorProb μ pJoint x φ)
  have hP_eq_Q : P = Q.withDensity (fun x ↦ ENNReal.ofReal (Real.exp (fLog x))) := by
    have hg : AEMeasurable (fun x ↦ ENNReal.ofReal (posteriorProb μ pJoint x φ)) μ :=
      hPost.aemeasurable.ennreal_ofReal
    have hh : AEMeasurable (fun x ↦ ENNReal.ofReal (Real.exp (fLog x))) μ := by
      have hratio : AEMeasurable (fun x ↦
          posteriorProb μ pJoint x φDot / posteriorProb μ pJoint x φ) μ :=
        hPostDot.aemeasurable.div hPost.aemeasurable
      have h_eq : (fun x ↦ ENNReal.ofReal (Real.exp (fLog x))) =
          fun x ↦ ENNReal.ofReal (posteriorProb μ pJoint x φDot / posteriorProb μ pJoint x φ) := by
        ext x
        have hqDot : 0 < posteriorProb μ pJoint x φDot :=
          posteriorProb_pos μ pJoint hIntDot hposDot x
        have hq : 0 < posteriorProb μ pJoint x φ := posteriorProb_pos μ pJoint hInt hpos x
        rw [Real.exp_log (div_pos hqDot hq)]
      rw [h_eq]
      exact hratio.ennreal_ofReal
    rw [show Q = posteriorMeasure μ pJoint φ from rfl, posteriorMeasure_def,
      ← withDensity_mul₀ hg hh, show P = posteriorMeasure μ pJoint φDot from rfl,
      posteriorMeasure_def]
    congr 1
    ext x
    have hqDot : 0 < posteriorProb μ pJoint x φDot := posteriorProb_pos μ pJoint hIntDot hposDot x
    have hq : 0 < posteriorProb μ pJoint x φ := posteriorProb_pos μ pJoint hInt hpos x
    rw [Pi.mul_apply, Real.exp_log (div_pos hqDot hq),
      ← ENNReal.ofReal_mul hq.le, mul_div_cancel₀ _ hq.ne']
  have hPQ : P ≪ Q := by
    rw [hP_eq_Q]
    exact withDensity_absolutelyContinuous Q _
  have hllr_ae_Q : llr P Q =ᵐ[Q] fLog := by
    rw [hP_eq_Q]
    have hf : AEMeasurable fLog Q := by
      have hfμ : AEMeasurable fLog μ :=
        (hPostDot.aemeasurable.div hPost.aemeasurable).log
      exact hfμ.mono_ac (withDensity_absolutelyContinuous μ _)
    exact TauCeti.llr_withDensity_exp hf
  have hllr_ae_P : llr P Q =ᵐ[P] fLog := hPQ.ae_eq hllr_ae_Q
  have hkl_toReal : (klDiv P Q).toReal =
      -∫ x : X, posteriorProb μ pJoint x φDot *
        Real.log (posteriorProb μ pJoint x φ / posteriorProb μ pJoint x φDot) ∂μ := by
    have huniv : P Set.univ = Q Set.univ := by simp
    rw [toReal_klDiv_of_measure_eq hPQ huniv, integral_congr_ae hllr_ae_P]
    have hP_dens :
        P = μ.withDensity (fun x ↦ ENNReal.ofReal (posteriorProb μ pJoint x φDot)) := by rfl
    rw [hP_dens, TauCeti.Probability.integral_withDensity_ofReal hPostDot.aemeasurable
      (ae_of_all _ (fun x ↦ (posteriorProb_pos μ pJoint hIntDot hposDot x).le))]
    have hneg : (fun x : X ↦ posteriorProb μ pJoint x φDot • fLog x) =
        fun x ↦ -(posteriorProb μ pJoint x φDot *
          Real.log (posteriorProb μ pJoint x φ / posteriorProb μ pJoint x φDot)) := by
      ext x
      have hqDot : 0 < posteriorProb μ pJoint x φDot :=
        posteriorProb_pos μ pJoint hIntDot hposDot x
      have hq : 0 < posteriorProb μ pJoint x φ := posteriorProb_pos μ pJoint hInt hpos x
      rw [smul_eq_mul]
      dsimp only [fLog]
      rw [Real.log_div hqDot.ne' hq.ne', Real.log_div hq.ne' hqDot.ne']
      ring
    rw [hneg, integral_neg]
  rw [hSurr_eq, hkl_toReal]
  ring

/-- MM surrogate minorization lower bound (Eq. (46)): for every parameter $\Delta\bm{\phi}$,
$r(\Delta\bm{\phi}; \Delta\bm{\dot{\phi}}) \le \ln p(\bm{y}, \Delta\bm{\phi})$. -/
theorem mmSurrogate_le_log_marginalLikelihood {X Φ : Type*} [MeasurableSpace X] (μ : Measure X)
    [NeZero μ] (pJoint : X → Φ → ℝ) {φ φDot : Φ}
    (hInt : Integrable (fun x ↦ pJoint x φ) μ)
    (hIntDot : Integrable (fun x ↦ pJoint x φDot) μ)
    (hpos : ∀ x : X, 0 < pJoint x φ) (hposDot : ∀ x : X, 0 < pJoint x φDot)
    (hSurrInt : Integrable (fun x ↦ posteriorProb μ pJoint x φDot *
      Real.log (pJoint x φ / posteriorProb μ pJoint x φDot)) μ) :
    mmSurrogate μ pJoint φ φDot ≤ Real.log (marginalLikelihood μ pJoint φ) := by
  rw [mmSurrogate_eq_log_sub_klDiv μ pJoint hInt hIntDot hpos hposDot hSurrInt]
  linarith [ENNReal.toReal_nonneg (a := klDiv (posteriorMeasure μ pJoint φDot)
    (posteriorMeasure μ pJoint φ))]

/-- Multivariate MM surrogate gradient matching (Eq. (48)): for any normed real parameter space
`Φ`, at the reference parameter $\Delta\bm{\dot{\phi}}$, the Fréchet derivative (`HasFDerivAt`) of
the surrogate $r(\cdot; \Delta\bm{\dot{\phi}})$ equals the Fréchet derivative of the exact
log-marginal likelihood $\ln p(\bm{y}, \cdot)$. -/
theorem mmSurrogate_fderiv_eq_log_marginalLikelihood_fderiv {X Φ : Type*} [MeasurableSpace X]
    [NormedAddCommGroup Φ] [NormedSpace ℝ Φ] (μ : Measure X) [NeZero μ]
    (pJoint : X → Φ → ℝ) (φDot : Φ) (dSurr dLog : StrongDual ℝ Φ)
    (hInt : ∀ φ : Φ, Integrable (fun x ↦ pJoint x φ) μ)
    (hpos : ∀ (x : X) (φ : Φ), 0 < pJoint x φ)
    (hSurrInt : ∀ φ : Φ, Integrable (fun x ↦ posteriorProb μ pJoint x φDot *
      Real.log (pJoint x φ / posteriorProb μ pJoint x φDot)) μ)
    (hSurr : HasFDerivAt (fun φ ↦ mmSurrogate μ pJoint φ φDot) dSurr φDot)
    (hLog : HasFDerivAt (fun φ ↦ Real.log (marginalLikelihood μ pJoint φ)) dLog φDot) :
    dSurr = dLog := by
  have hSub : HasFDerivAt
      (fun φ ↦ mmSurrogate μ pJoint φ φDot - Real.log (marginalLikelihood μ pJoint φ))
      (dSurr - dLog) φDot :=
    hSurr.sub hLog
  have hLocalMax : IsLocalMax
      (fun φ ↦ mmSurrogate μ pJoint φ φDot - Real.log (marginalLikelihood μ pJoint φ)) φDot := by
    refine Filter.Eventually.of_forall (fun φ ↦ ?_)
    dsimp only
    rw [mmSurrogate_self μ pJoint (hInt φDot) (fun x ↦ hpos x φDot), sub_self]
    exact sub_nonpos.mpr (mmSurrogate_le_log_marginalLikelihood μ pJoint
      (hInt φ) (hInt φDot) (fun x ↦ hpos x φ) (fun x ↦ hpos x φDot) (hSurrInt φ))
  exact sub_eq_zero.mp (hLocalMax.hasFDerivAt_eq_zero hSub)

/-- Scalar MM surrogate derivative matching (Eq. (48)): at the reference parameter
$\Delta\dot{\phi}$, the scalar derivative (`HasDerivAt`) of the surrogate
$r(\cdot; \Delta\dot{\phi})$ matches the derivative of $\ln p(\bm{y}, \cdot)$. -/
theorem mmSurrogate_deriv_eq_log_marginalLikelihood_deriv {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [NeZero μ] (pJoint : X → ℝ → ℝ) (φDot dSurr dLog : ℝ)
    (hInt : ∀ φ : ℝ, Integrable (fun x ↦ pJoint x φ) μ)
    (hpos : ∀ (x : X) (φ : ℝ), 0 < pJoint x φ)
    (hSurrInt : ∀ φ : ℝ, Integrable (fun x ↦ posteriorProb μ pJoint x φDot *
      Real.log (pJoint x φ / posteriorProb μ pJoint x φDot)) μ)
    (hSurr : HasDerivAt (fun φ ↦ mmSurrogate μ pJoint φ φDot) dSurr φDot)
    (hLog : HasDerivAt (fun φ ↦ Real.log (marginalLikelihood μ pJoint φ)) dLog φDot) :
    dSurr = dLog := by
  have hSub : HasDerivAt
      (fun φ ↦ mmSurrogate μ pJoint φ φDot - Real.log (marginalLikelihood μ pJoint φ))
      (dSurr - dLog) φDot :=
    hSurr.sub hLog
  have hLocalMax : IsLocalMax
      (fun φ ↦ mmSurrogate μ pJoint φ φDot - Real.log (marginalLikelihood μ pJoint φ)) φDot := by
    refine Filter.Eventually.of_forall (fun φ ↦ ?_)
    dsimp only
    rw [mmSurrogate_self μ pJoint (hInt φDot) (fun x ↦ hpos x φDot), sub_self]
    exact sub_nonpos.mpr (mmSurrogate_le_log_marginalLikelihood μ pJoint
      (hInt φ) (hInt φDot) (fun x ↦ hpos x φ) (fun x ↦ hpos x φDot) (hSurrInt φ))
  exact sub_eq_zero.mp (hLocalMax.hasDerivAt_eq_zero hSub)

/-- Monotonic log-likelihood ascent property of the MM surrogate: any parameter update `φNext`
that improves the surrogate relative to `φDot` also improves the true log-marginal likelihood. -/
theorem log_marginalLikelihood_le_of_mmSurrogate_le {X Φ : Type*} [MeasurableSpace X]
    (μ : Measure X) [NeZero μ] (pJoint : X → Φ → ℝ) {φNext φDot : Φ}
    (hIntNext : Integrable (fun x ↦ pJoint x φNext) μ)
    (hIntDot : Integrable (fun x ↦ pJoint x φDot) μ)
    (hposNext : ∀ x : X, 0 < pJoint x φNext) (hposDot : ∀ x : X, 0 < pJoint x φDot)
    (hSurrInt : Integrable (fun x ↦ posteriorProb μ pJoint x φDot *
      Real.log (pJoint x φNext / posteriorProb μ pJoint x φDot)) μ)
    (hImprove : mmSurrogate μ pJoint φDot φDot ≤ mmSurrogate μ pJoint φNext φDot) :
    Real.log (marginalLikelihood μ pJoint φDot) ≤ Real.log (marginalLikelihood μ pJoint φNext) := by
  calc
    Real.log (marginalLikelihood μ pJoint φDot) = mmSurrogate μ pJoint φDot φDot :=
      (mmSurrogate_self μ pJoint hIntDot hposDot).symm
    _ ≤ mmSurrogate μ pJoint φNext φDot := hImprove
    _ ≤ Real.log (marginalLikelihood μ pJoint φNext) :=
      mmSurrogate_le_log_marginalLikelihood μ pJoint hIntNext hIntDot hposNext hposDot hSurrInt

/-- Joint non-vacuity witness for the EM/MM surrogate theorems (`mmSurrogate_eq_log_sub_klDiv`,
`mmSurrogate_fderiv_eq_log_marginalLikelihood_fderiv`,
`mmSurrogate_deriv_eq_log_marginalLikelihood_deriv`, and
`log_marginalLikelihood_le_of_mmSurrogate_le`) on $(X, \mu) = (\mathbb{C}, \mathrm{vol})$ with
parameter $\Phi = \mathbb{R}$,
`pJoint z φ = complexGaussianPdf z (φ : ℂ) 1 * complexGaussianPdf z 0 1`, reference
$\dot{\varphi} = 1$, and ascent step $\varphi_{\mathrm{next}} = 1/2$: all positivity, integrability,
and differentiability hypotheses hold jointly across every $\varphi \in \mathbb{R}$, attaining
strict MM surrogate and log-marginal-likelihood improvement. -/
theorem exists_mmSurrogate_gaussian_joint_witness :
    let pJoint : ℂ → ℝ → ℝ := fun z φ ↦
      complexGaussianPdf z (φ : ℂ) 1 * complexGaussianPdf z 0 1
    let φDot : ℝ := 1
    let φNext : ℝ := 1 / 2
    let dLog : ℝ := -1
    let dF : StrongDual ℝ ℝ := ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) dLog
    (∀ (z : ℂ) (φ : ℝ), 0 < pJoint z φ) ∧
    (∀ φ : ℝ, Integrable (fun z : ℂ ↦ pJoint z φ) volume) ∧
    (∀ φ : ℝ, Integrable (fun z : ℂ ↦ posteriorProb volume pJoint z φDot *
      Real.log (pJoint z φ / posteriorProb volume pJoint z φDot)) volume) ∧
    HasDerivAt (fun φ : ℝ ↦ mmSurrogate volume pJoint φ φDot) dLog φDot ∧
    HasDerivAt (fun φ : ℝ ↦ Real.log (marginalLikelihood volume pJoint φ)) dLog φDot ∧
    HasFDerivAt (fun φ : ℝ ↦ mmSurrogate volume pJoint φ φDot) dF φDot ∧
    HasFDerivAt (fun φ : ℝ ↦ Real.log (marginalLikelihood volume pJoint φ)) dF φDot ∧
    mmSurrogate volume pJoint φDot φDot < mmSurrogate volume pJoint φNext φDot ∧
    mmSurrogate volume pJoint φNext φDot =
      Real.log (marginalLikelihood volume pJoint φNext) -
        (klDiv (posteriorMeasure volume pJoint φDot)
          (posteriorMeasure volume pJoint φNext)).toReal ∧
    Real.log (marginalLikelihood volume pJoint φDot) <
      Real.log (marginalLikelihood volume pJoint φNext) := by
  intro pJoint φDot φNext dLog dF
  let m : ℝ → ℂ := fun φ ↦ ((φ / 2 : ℝ) : ℂ)
  have hp_eq : ∀ (z : ℂ) (φ : ℝ),
      pJoint z φ = complexGaussianPdf 0 (φ : ℂ) 2 * complexGaussianPdf z (m φ) (1 / 2) := by
    intro z φ
    dsimp only [pJoint]
    rw [complexGaussianPdf_symm z (φ : ℂ) 1,
      complexGaussianPdf_mul_complexGaussianPdf (φ : ℂ) z 0 one_pos one_pos]
    have hm : bgActiveMean (φ : ℂ) 0 1 1 = m φ := by
      rw [bgActiveMean_def]
      dsimp only [m]
      push_cast
      ring
    rw [sub_zero, show (1 : ℝ) + 1 = 2 by norm_num, one_mul, hm]
  have hpos : ∀ (z : ℂ) (φ : ℝ), 0 < pJoint z φ := fun z φ ↦
    mul_pos (complexGaussianPdf_pos z (φ : ℂ) one_pos) (complexGaussianPdf_pos z 0 one_pos)
  let C : Matrix (Fin 1) (Fin 1) ℂ := ((1 / 2 : ℝ) : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ)
  have hC : C.PosDef := posDef_ofReal_smul_one 1 (by norm_num)
  let e : (Fin 1 → ℂ) ≃ᵐ ℂ := MeasurableEquiv.funUnique (Fin 1) ℂ
  have he : MeasurePreserving e volume volume := volume_preserving_funUnique (Fin 1) ℂ
  have hpdf : ∀ (ζ : ℂ) (w : Fin 1 → ℂ),
      complexGaussianPdf (e w) ζ (1 / 2) =
        properComplexGaussianPDFReal (fun _ : Fin 1 ↦ ζ) C w := by
    intro ζ w
    have hw : w = fun _ : Fin 1 ↦ e w := by
      ext i
      rw [Fin.eq_zero i]
      rfl
    conv_rhs => rw [hw]
    exact complexGaussianPdf_eq_properComplexGaussianPDFReal (e w) ζ (by norm_num)
  have hIntQ : ∀ ζ : ℂ, Integrable (fun z : ℂ ↦ complexGaussianPdf z ζ (1 / 2)) volume := by
    intro ζ
    have hcomp : Integrable (fun w : Fin 1 → ℂ ↦ complexGaussianPdf (e w) ζ (1 / 2)) volume := by
      have hfun : (fun w : Fin 1 → ℂ ↦ complexGaussianPdf (e w) ζ (1 / 2)) =
          properComplexGaussianPDFReal (fun _ : Fin 1 ↦ ζ) C := funext (hpdf ζ)
      rw [hfun]
      exact integrable_properComplexGaussianPDFReal (fun _ : Fin 1 ↦ ζ) C
    exact (he.integrable_comp_emb e.measurableEmbedding).mp hcomp
  have hInt : ∀ φ : ℝ, Integrable (fun z : ℂ ↦ pJoint z φ) volume := by
    intro φ
    have hfun : (fun z : ℂ ↦ pJoint z φ) =
        fun z ↦ complexGaussianPdf 0 (φ : ℂ) 2 * complexGaussianPdf z (m φ) (1 / 2) :=
      funext (fun z ↦ hp_eq z φ)
    rw [hfun]
    exact (hIntQ (m φ)).const_mul _
  have hMarg : ∀ φ : ℝ,
      marginalLikelihood volume pJoint φ = complexGaussianPdf 0 (φ : ℂ) 2 := by
    intro φ
    rw [marginalLikelihood_def]
    simp_rw [hp_eq]
    rw [integral_const_mul, (integral_complexGaussianPdf_moments (m φ) (by norm_num)).1, mul_one]
  have hMarg_val : ∀ φ : ℝ,
      marginalLikelihood volume pJoint φ = (1 / (2 * Real.pi)) * Real.exp (-(φ ^ 2) / 2) := by
    intro φ
    rw [hMarg φ, complexGaussianPdf_def, zero_sub, norm_neg, Complex.norm_real,
      Real.norm_eq_abs, sq_abs]
    ring_nf
  have hLogMarg : ∀ φ : ℝ,
      Real.log (marginalLikelihood volume pJoint φ) = Real.log (1 / (2 * Real.pi)) - φ ^ 2 / 2 := by
    intro φ
    rw [hMarg_val φ, Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp]
    ring
  have hPost : ∀ (z : ℂ) (φ : ℝ),
      posteriorProb volume pJoint z φ = complexGaussianPdf z (m φ) (1 / 2) := by
    intro z φ
    rw [posteriorProb_def, hp_eq z φ, hMarg φ,
      mul_div_cancel_left₀ _ (complexGaussianPdf_pos 0 (φ : ℂ) (by norm_num)).ne']
  let mDotVec : Fin 1 → ℂ := fun _ ↦ m φDot
  let μPost := properComplexGaussianMeasure mDotVec C
  have hμPost : μPost =
      volume.withDensity (fun w ↦ ENNReal.ofReal (properComplexGaussianPDFReal mDotVec C w)) := by
    rw [show μPost = properComplexGaussianMeasure mDotVec C from rfl,
      properComplexGaussianMeasure_eq_withDensity mDotVec hC]
    simp_rw [properComplexGaussianPDF_eq_ofReal]
  let gW : (Fin 1 → ℂ) → ℝ := fun w ↦ (w 0).re - φDot / 2
  have hgW_eq : gW = fun w : Fin 1 → ℂ ↦ (w 0 - mDotVec 0).re := by
    ext w
    simp [gW, mDotVec, m]
  have hint_cW : Integrable (fun w : Fin 1 → ℂ ↦ w 0 - mDotVec 0) μPost :=
    ((memLp_apply_properComplexGaussianMeasure mDotVec C 0 1 (by simp)).integrable le_rfl).sub
      (integrable_const (mDotVec 0))
  have hint_gW : Integrable gW μPost := by
    rw [hgW_eq]
    exact hint_cW.re
  have hInt_lin : Integrable
      (fun z : ℂ ↦ complexGaussianPdf z (m φDot) (1 / 2) * (z.re - φDot / 2)) volume := by
    let fDens : (Fin 1 → ℂ) → NNReal := fun w ↦ (properComplexGaussianPDFReal mDotVec C w).toNNReal
    have hfDens_meas : Measurable fDens :=
      (measurable_properComplexGaussianPDFReal mDotVec C).real_toNNReal
    have hμ_nn : μPost = volume.withDensity (fun w ↦ (fDens w : ENNReal)) := hμPost
    have hg_dens : Integrable gW (volume.withDensity (fun w ↦ (fDens w : ENNReal))) := by
      rwa [← hμ_nn]
    have hsmul := (integrable_withDensity_iff_integrable_smul hfDens_meas).mp hg_dens
    have hcomp : Integrable
        (fun w : Fin 1 → ℂ ↦ complexGaussianPdf (e w) (m φDot) (1 / 2) * ((e w).re - φDot / 2))
        volume := by
      have hfun :
          (fun w : Fin 1 → ℂ ↦
            complexGaussianPdf (e w) (m φDot) (1 / 2) * ((e w).re - φDot / 2)) =
            fun w ↦ fDens w • gW w := by
        ext w
        rw [hpdf (m φDot) w, NNReal.smul_def, smul_eq_mul,
          Real.coe_toNNReal _ (properComplexGaussianPDFReal_nonneg mDotVec C w)]
        rfl
      rw [hfun]
      exact hsmul
    exact (he.integrable_comp_emb e.measurableEmbedding).mp hcomp
  have hZero_lin :
      (∫ z : ℂ, complexGaussianPdf z (m φDot) (1 / 2) * (z.re - φDot / 2)) = 0 := by
    have hcomp_eq :
        (∫ z : ℂ, complexGaussianPdf z (m φDot) (1 / 2) * (z.re - φDot / 2)) =
          ∫ w : Fin 1 → ℂ,
            properComplexGaussianPDFReal mDotVec C w • gW w := by
      rw [← he.integral_comp' (fun z : ℂ ↦
        complexGaussianPdf z (m φDot) (1 / 2) * (z.re - φDot / 2))]
      refine integral_congr_ae (ae_of_all _ (fun w ↦ ?_))
      dsimp only
      rw [hpdf (m φDot) w, smul_eq_mul]
      rfl
    have hmeas : AEMeasurable (properComplexGaussianPDFReal mDotVec C) volume :=
      (measurable_properComplexGaussianPDFReal mDotVec C).aemeasurable
    have hnn : 0 ≤ᵐ[volume] properComplexGaussianPDFReal mDotVec C :=
      ae_of_all _ (properComplexGaussianPDFReal_nonneg mDotVec C)
    have hlin_c : (∫ w : Fin 1 → ℂ, w 0 - mDotVec 0 ∂μPost) = 0 := by
      have hid_int : Integrable (fun w : Fin 1 → ℂ ↦ w) μPost :=
        integrable_pi_iff.mpr (fun i ↦
          (memLp_apply_properComplexGaussianMeasure mDotVec C i 1 (by simp)).integrable le_rfl)
      have heval : ∫ w : Fin 1 → ℂ, w 0 ∂μPost = (∫ w : Fin 1 → ℂ, w ∂μPost) 0 :=
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℂ) 0).integral_comp_comm
          hid_int
      rw [integral_sub
        ((memLp_apply_properComplexGaussianMeasure mDotVec C 0 1 (by simp)).integrable le_rfl)
        (integrable_const (mDotVec 0)), heval, integral_id_properComplexGaussianMeasure]
      simp [mDotVec]
    rw [hcomp_eq, ← integral_withDensity_ofReal hmeas hnn gW, ← hμPost, hgW_eq,
      ← RCLike.re_eq_complex_re, integral_re hint_cW, hlin_c, RCLike.re_eq_complex_re,
      Complex.zero_re]
  have hlog_ratio : ∀ (z : ℂ) (φ : ℝ),
      Real.log (pJoint z φ / posteriorProb volume pJoint z φDot) =
        (Real.log (1 / (2 * Real.pi)) - φ ^ 2 / 2 - (φ - φDot) ^ 2 / 2) +
          2 * (φ - φDot) * (z.re - φDot / 2) := by
    intro z φ
    have hpost_pos : 0 < posteriorProb volume pJoint z φDot :=
      hPost z φDot ▸ complexGaussianPdf_pos z (m φDot) (by norm_num)
    have hlog_Q : ∀ ζ : ℂ, Real.log (complexGaussianPdf z ζ (1 / 2)) =
        Real.log (1 / (Real.pi * (1 / 2))) - 2 * ‖z - ζ‖ ^ 2 := by
      intro ζ
      rw [complexGaussianPdf_def, Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp]
      ring
    have hnorm_diff : -2 * ‖z - m φ‖ ^ 2 + 2 * ‖z - m φDot‖ ^ 2 =
        -(φ - φDot) ^ 2 / 2 + 2 * (φ - φDot) * (z.re - φDot / 2) := by
      rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
        Complex.normSq_apply, Complex.normSq_apply]
      simp only [m, Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, sub_zero]
      ring
    rw [Real.log_div (hpos z φ).ne' hpost_pos.ne', hp_eq z φ, hPost z φDot,
      Real.log_mul (complexGaussianPdf_pos 0 (φ : ℂ) (by norm_num)).ne'
        (complexGaussianPdf_pos z (m φ) (by norm_num)).ne',
      ← hMarg φ, hLogMarg φ, hlog_Q (m φ), hlog_Q (m φDot)]
    linarith [hnorm_diff]
  have hSurr_integrand : ∀ (φ : ℝ) (z : ℂ),
      posteriorProb volume pJoint z φDot *
          Real.log (pJoint z φ / posteriorProb volume pJoint z φDot) =
        (Real.log (1 / (2 * Real.pi)) - φ ^ 2 / 2 - (φ - φDot) ^ 2 / 2) *
            complexGaussianPdf z (m φDot) (1 / 2) +
          (2 * (φ - φDot)) * (complexGaussianPdf z (m φDot) (1 / 2) * (z.re - φDot / 2)) := by
    intro φ z; rw [hlog_ratio z φ, hPost z φDot]; ring
  have hSurrInt : ∀ φ : ℝ, Integrable (fun z : ℂ ↦ posteriorProb volume pJoint z φDot *
      Real.log (pJoint z φ / posteriorProb volume pJoint z φDot)) volume := fun φ ↦ by
    rw [show (fun z : ℂ ↦ posteriorProb volume pJoint z φDot *
        Real.log (pJoint z φ / posteriorProb volume pJoint z φDot)) =
        fun z ↦ (Real.log (1 / (2 * Real.pi)) - φ ^ 2 / 2 - (φ - φDot) ^ 2 / 2) *
            complexGaussianPdf z (m φDot) (1 / 2) +
          (2 * (φ - φDot)) * (complexGaussianPdf z (m φDot) (1 / 2) * (z.re - φDot / 2)) from
      funext (hSurr_integrand φ)]
    exact ((hIntQ (m φDot)).const_mul _).add (hInt_lin.const_mul _)
  have hSurr_val : ∀ φ : ℝ, mmSurrogate volume pJoint φ φDot =
      Real.log (1 / (2 * Real.pi)) - φ ^ 2 / 2 - (φ - φDot) ^ 2 / 2 := fun φ ↦ by
    rw [mmSurrogate_def, show (fun z : ℂ ↦ posteriorProb volume pJoint z φDot *
        Real.log (pJoint z φ / posteriorProb volume pJoint z φDot)) =
        fun z ↦ (Real.log (1 / (2 * Real.pi)) - φ ^ 2 / 2 - (φ - φDot) ^ 2 / 2) *
            complexGaussianPdf z (m φDot) (1 / 2) +
          (2 * (φ - φDot)) * (complexGaussianPdf z (m φDot) (1 / 2) * (z.re - φDot / 2)) from
      funext (hSurr_integrand φ),
      integral_add ((hIntQ (m φDot)).const_mul _) (hInt_lin.const_mul _), integral_const_mul,
      integral_const_mul, (integral_complexGaussianPdf_moments (m φDot) (by norm_num)).1,
      hZero_lin, mul_one, mul_zero, add_zero]
  have h1 : HasDerivAt (fun φ : ℝ ↦ φ ^ 2 / 2) φDot φDot := by
    convert (by simpa using hasDerivAt_pow 2 φDot :
      HasDerivAt (fun φ : ℝ ↦ φ ^ 2) (2 * φDot) φDot).div_const 2 using 1
    dsimp only [φDot]; norm_num
  have hSurrDeriv : HasDerivAt (fun φ : ℝ ↦ mmSurrogate volume pJoint φ φDot) dLog φDot := by
    have h2 : HasDerivAt (fun φ : ℝ ↦ (φ - φDot) ^ 2 / 2) 0 φDot := by
      have hsub : HasDerivAt (fun φ : ℝ ↦ φ - φDot) 1 φDot := (hasDerivAt_id φDot).sub_const φDot
      convert (by simpa using hsub.fun_pow 2 :
        HasDerivAt (fun φ : ℝ ↦ (φ - φDot) ^ 2) (2 * (φDot - φDot) * 1) φDot).div_const 2 using 1
      ring
    rw [show (fun φ : ℝ ↦ mmSurrogate volume pJoint φ φDot) =
        fun φ ↦ Real.log (1 / (2 * Real.pi)) - φ ^ 2 / 2 - (φ - φDot) ^ 2 / 2 from
      funext hSurr_val]
    convert ((hasDerivAt_const φDot (Real.log (1 / (2 * Real.pi)))).sub h1).sub h2 using 1
    dsimp only [dLog, φDot]; ring
  have hLogDeriv' :
      HasDerivAt (fun φ : ℝ ↦ Real.log (marginalLikelihood volume pJoint φ)) (-φDot) φDot := by
    rw [show (fun φ : ℝ ↦ Real.log (marginalLikelihood volume pJoint φ)) =
        fun φ ↦ Real.log (1 / (2 * Real.pi)) - φ ^ 2 / 2 from funext hLogMarg]
    convert (hasDerivAt_const φDot (Real.log (1 / (2 * Real.pi)))).sub h1 using 1; ring
  have hEqD : dLog = -φDot := mmSurrogate_deriv_eq_log_marginalLikelihood_deriv volume pJoint φDot
    dLog (-φDot) hInt hpos hSurrInt hSurrDeriv hLogDeriv'
  have hLogDeriv :
      HasDerivAt (fun φ : ℝ ↦ Real.log (marginalLikelihood volume pJoint φ)) dLog φDot :=
    hEqD ▸ hLogDeriv'
  have hSurrFDeriv := hSurrDeriv.hasFDerivAt
  have hLogFDeriv' := hLogDeriv'.hasFDerivAt
  have hEqF : dF = ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (-φDot) :=
    mmSurrogate_fderiv_eq_log_marginalLikelihood_fderiv volume pJoint φDot dF _
      hInt hpos hSurrInt hSurrFDeriv hLogFDeriv'
  have hLogFDeriv :
      HasFDerivAt (fun φ : ℝ ↦ Real.log (marginalLikelihood volume pJoint φ)) dF φDot :=
    hEqF ▸ hLogFDeriv'
  have hImprove_lt :
      mmSurrogate volume pJoint φDot φDot < mmSurrogate volume pJoint φNext φDot := by
    rw [hSurr_val φDot, hSurr_val φNext]; dsimp only [φDot, φNext]; linarith
  have hKL : mmSurrogate volume pJoint φNext φDot =
      Real.log (marginalLikelihood volume pJoint φNext) -
        (klDiv (posteriorMeasure volume pJoint φDot)
          (posteriorMeasure volume pJoint φNext)).toReal :=
    mmSurrogate_eq_log_sub_klDiv volume pJoint (hInt φNext) (hInt φDot)
      (fun z ↦ hpos z φNext) (fun z ↦ hpos z φDot) (hSurrInt φNext)
  have hLog_lt :
      Real.log (marginalLikelihood volume pJoint φDot) <
        Real.log (marginalLikelihood volume pJoint φNext) := by
    have hself := mmSurrogate_self volume pJoint (hInt φDot) (fun z ↦ hpos z φDot)
    have hmaj := mmSurrogate_le_log_marginalLikelihood volume pJoint (hInt φNext) (hInt φDot)
      (fun z ↦ hpos z φNext) (fun z ↦ hpos z φDot) (hSurrInt φNext)
    linarith
  exact ⟨hpos, hInt, hSurrInt, hSurrDeriv, hLogDeriv, hSurrFDeriv, hLogFDeriv,
    hImprove_lt, hKL, hLog_lt⟩

/-! ### Appendix B Eq. (52): Gaussian Posterior Surrogate Expectation -/

/-- Gaussian posterior surrogate objective (Appendix B, Eq. (52)):
$\hat{r}(\Delta\bm{\phi}; \Delta\bm{\phi}^i) =
-\frac{1}{\sigma_e^2}(\|\bm{y} - \bm{F}(\Delta\bm{\phi})\bm{x}_B^{\mathrm{post}}\|^2 +
v_B^{\mathrm{post}} \mathrm{Re}(\mathrm{tr}(\bm{F}(\Delta\bm{\phi})
\bm{F}(\Delta\bm{\phi})^{\mathrm{H}})))$ evaluated under the R-OAMP Module B posterior
$\mathcal{CN}(\bm{x}; \bm{x}_B^{\mathrm{post}}, v_B^{\mathrm{post}}\bm{I}_N)$. -/
@[nolint defsWithUnderscore]
noncomputable def gaussianSurrogateObj {P N : ℕ} (σeSq : ℝ) (y : Fin P → ℂ)
    (F : Matrix (Fin P) (Fin N) ℂ) (xPostB : Fin N → ℂ) (vPostB : ℝ) : ℝ :=
  -(1 / σeSq) *
    ((∑ p : Fin P, ‖y p - F.mulVec xPostB p‖ ^ 2) +
      vPostB * (Matrix.trace (F * F.conjTranspose)).re)

/-- Definitional unfolding of `gaussianSurrogateObj`. -/
theorem gaussianSurrogateObj_def {P N : ℕ} (σeSq : ℝ) (y : Fin P → ℂ)
    (F : Matrix (Fin P) (Fin N) ℂ) (xPostB : Fin N → ℂ) (vPostB : ℝ) :
    gaussianSurrogateObj σeSq y F xPostB vPostB =
      -(1 / σeSq) *
        ((∑ p : Fin P, ‖y p - F.mulVec xPostB p‖ ^ 2) +
          vPostB * (Matrix.trace (F * F.conjTranspose)).re) := by rfl

/-- The real part of $\mathrm{tr}(\bm{F}\bm{F}^{\mathrm{H}})$ equals the squared Frobenius
norm $\sum_{p=1}^P \sum_{n=1}^N |F_{p,n}|^2$. -/
theorem trace_mul_conjTranspose_re {P N : ℕ} (F : Matrix (Fin P) (Fin N) ℂ) :
    (Matrix.trace (F * F.conjTranspose)).re = ∑ p : Fin P, ∑ n : Fin N, ‖F p n‖ ^ 2 := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Complex.re_sum]
  refine Finset.sum_congr rfl (fun p _ ↦ Finset.sum_congr rfl (fun n _ ↦ ?_))
  rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re, ← Complex.sq_norm]

/-- The real part of $\mathrm{tr}(\bm{F}\bm{F}^{\mathrm{H}})$ is always nonnegative. -/
theorem trace_mul_conjTranspose_re_nonneg {P N : ℕ} (F : Matrix (Fin P) (Fin N) ℂ) :
    0 ≤ (Matrix.trace (F * F.conjTranspose)).re := by
  rw [trace_mul_conjTranspose_re]
  exact Finset.sum_nonneg (fun _ _ ↦ Finset.sum_nonneg (fun _ _ ↦ sq_nonneg _))

/-- For $\sigma_e^2 > 0$ and $v_B^{\mathrm{post}} \ge 0$, `gaussianSurrogateObj` is nonpositive. -/
theorem gaussianSurrogateObj_nonpos {P N : ℕ} {σeSq vPostB : ℝ} (hσ : 0 < σeSq)
    (hv : 0 ≤ vPostB) (y : Fin P → ℂ) (F : Matrix (Fin P) (Fin N) ℂ) (xPostB : Fin N → ℂ) :
    gaussianSurrogateObj σeSq y F xPostB vPostB ≤ 0 := by
  rw [gaussianSurrogateObj_def]
  have h1 : 0 ≤ ∑ p : Fin P, ‖y p - F.mulVec xPostB p‖ ^ 2 :=
    Finset.sum_nonneg (fun _ _ ↦ sq_nonneg _)
  have h2 : 0 ≤ vPostB * (Matrix.trace (F * F.conjTranspose)).re :=
    mul_nonneg hv (trace_mul_conjTranspose_re_nonneg F)
  have h3 : -(1 / σeSq) ≤ 0 := neg_nonpos.mpr (by positivity)
  exact mul_nonpos_of_nonpos_of_nonneg h3 (add_nonneg h1 h2)

private lemma norm_sq_sub_mulVec_eq {P N : ℕ} (y : Fin P → ℂ) (F : Matrix (Fin P) (Fin N) ℂ)
    (xPostB x : Fin N → ℂ) (p : Fin P) :
    ‖y p - F.mulVec x p‖ ^ 2 =
      ‖y p - F.mulVec xPostB p‖ ^ 2 +
        (-2 * ((∑ n : Fin N, F p n * (x n - xPostB n)) * star (y p - F.mulVec xPostB p)).re +
          (∑ n : Fin N, ∑ m : Fin N,
            F p n * star (F p m) * ((x n - xPostB n) * star (x m - xPostB m))).re) := by
  let r : ℂ := y p - F.mulVec xPostB p
  let L : ℂ := ∑ n : Fin N, F p n * (x n - xPostB n)
  have hdiff : y p - F.mulVec x p = r - L := by
    simp only [r, L, Matrix.mulVec, dotProduct, mul_sub, Finset.sum_sub_distrib]; ring
  have hLsq : Complex.normSq L = (∑ n : Fin N, ∑ m : Fin N,
      F p n * star (F p m) * ((x n - xPostB n) * star (x m - xPostB m))).re := by
    rw [← Complex.ofReal_re (Complex.normSq L), ← Complex.mul_conj, ← Complex.star_def]
    congr 1; simp only [L, star_sum, star_mul']; rw [Finset.sum_mul]
    refine Finset.sum_congr rfl (fun n _ ↦ ?_)
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun m _ ↦ by ring)
  have hcross : (r * (starRingEnd ℂ) (-L)).re = -(L * star r).re := by
    rw [map_neg, mul_neg, Complex.neg_re]; congr 1
    simp only [Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im]; ring
  rw [hdiff, sub_eq_add_neg, ← Complex.normSq_eq_norm_sq, Complex.normSq_add,
    ← Complex.normSq_eq_norm_sq, Complex.normSq_neg, hLsq, hcross]
  ring

private lemma integrable_norm_sq_mulVec_properComplexGaussianMeasure {P N : ℕ}
    (y : Fin P → ℂ) (F : Matrix (Fin P) (Fin N) ℂ) (xPostB : Fin N → ℂ) (vPostB : ℝ)
    (p : Fin P) :
    Integrable (fun x : Fin N → ℂ ↦ ‖y p - F.mulVec x p‖ ^ 2)
      (properComplexGaussianMeasure xPostB ((vPostB : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ))) := by
  let C : Matrix (Fin N) (Fin N) ℂ := (vPostB : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ)
  let μ := properComplexGaussianMeasure xPostB C
  have hint_coord : ∀ n : Fin N, Integrable (fun x : Fin N → ℂ ↦ x n - xPostB n) μ :=
    fun n ↦ ((memLp_apply_properComplexGaussianMeasure xPostB C n 1
      (by simp)).integrable le_rfl).sub (integrable_const (xPostB n))
  have hint_prod : ∀ n m : Fin N,
      Integrable (fun x : Fin N → ℂ ↦ (x n - xPostB n) * star (x m - xPostB m)) μ :=
    fun n m ↦ integrable_mul_conj_sub_properComplexGaussianMeasure xPostB C n m
  let L : (Fin N → ℂ) → ℂ := fun x ↦ ∑ n : Fin N, F p n * (x n - xPostB n)
  have hintL : Integrable L μ :=
    integrable_finsetSum Finset.univ (fun n _ ↦ (hint_coord n).const_mul (F p n))
  have hint_cross : Integrable (fun x : Fin N → ℂ ↦
      -2 * (L x * star (y p - F.mulVec xPostB p)).re) μ :=
    ((hintL.mul_const _).re).const_mul (-2)
  have hint_quad : Integrable (fun x : Fin N → ℂ ↦ (∑ n : Fin N, ∑ m : Fin N,
      F p n * star (F p m) * ((x n - xPostB n) * star (x m - xPostB m))).re) μ :=
    (integrable_finsetSum Finset.univ (fun n _ ↦ integrable_finsetSum Finset.univ
      (fun m _ ↦ (hint_prod n m).const_mul _))).re
  have hrew : (fun x : Fin N → ℂ ↦ ‖y p - F.mulVec x p‖ ^ 2) =
      fun x ↦ ‖y p - F.mulVec xPostB p‖ ^ 2 +
        (-2 * (L x * star (y p - F.mulVec xPostB p)).re +
          (∑ n : Fin N, ∑ m : Fin N,
            F p n * star (F p m) * ((x n - xPostB n) * star (x m - xPostB m))).re) :=
    funext (fun x ↦ norm_sq_sub_mulVec_eq y F xPostB x p)
  rw [hrew]
  exact (integrable_const _).add (hint_cross.add hint_quad)

/-- Proof of Appendix B, Eq. (52): integrating the quadratic log-likelihood term
$-\frac{1}{\sigma_e^2}\|\bm{y} - \bm{F}\bm{x}\|^2$ against the canonical complex Gaussian
posterior measure `properComplexGaussianMeasure xPostB ((vPostB : ℂ) • 1)` (for any
$0 \le v_B^{\mathrm{post}}$) equals `gaussianSurrogateObj σeSq y F xPostB vPostB`. -/
theorem integral_gaussianSurrogate_eq_gaussianSurrogateObj {P N : ℕ} (σeSq : ℝ)
    (y : Fin P → ℂ) (F : Matrix (Fin P) (Fin N) ℂ) (xPostB : Fin N → ℂ)
    {vPostB : ℝ} (hv : 0 ≤ vPostB) :
    ∫ x : Fin N → ℂ, -(1 / σeSq) * ∑ p : Fin P, ‖y p - F.mulVec x p‖ ^ 2
        ∂(properComplexGaussianMeasure xPostB
          ((vPostB : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ))) =
      gaussianSurrogateObj σeSq y F xPostB vPostB := by
  let C : Matrix (Fin N) (Fin N) ℂ := (vPostB : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ)
  let μ := properComplexGaussianMeasure xPostB C
  have hC : C.PosSemidef := by
    rw [show C = Matrix.diagonal (fun _ : Fin N ↦ (vPostB : ℂ)) from by
      ext i j; simp [C, Matrix.diagonal, Matrix.one_apply]]
    exact Matrix.posSemidef_diagonal_iff.mpr (fun _ ↦ Complex.zero_le_real.mpr hv)
  have hint_coord : ∀ n : Fin N, Integrable (fun x : Fin N → ℂ ↦ x n - xPostB n) μ :=
    fun n ↦ ((memLp_apply_properComplexGaussianMeasure xPostB C n 1
      (by simp)).integrable le_rfl).sub (integrable_const (xPostB n))
  have hint_prod := integrable_mul_conj_sub_properComplexGaussianMeasure xPostB C
  have hmean_zero : ∀ n : Fin N, (∫ x : Fin N → ℂ, x n - xPostB n ∂μ) = 0 := fun n ↦ by
    have hid_int : Integrable (fun x : Fin N → ℂ ↦ x) μ := integrable_pi_iff.mpr (fun i ↦
      (memLp_apply_properComplexGaussianMeasure xPostB C i 1 (by simp)).integrable le_rfl)
    have heval : ∫ x : Fin N → ℂ, x n ∂μ = (∫ x : Fin N → ℂ, x ∂μ) n :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ ℂ) n).integral_comp_comm hid_int
    rw [integral_sub ((memLp_apply_properComplexGaussianMeasure xPostB C n 1 (by simp)).integrable
      le_rfl) (integrable_const (xPostB n)), heval, integral_id_properComplexGaussianMeasure]
    simp
  have hrow_eq : ∀ p : Fin P,
      (∫ x : Fin N → ℂ, ‖y p - F.mulVec x p‖ ^ 2 ∂μ) =
        ‖y p - F.mulVec xPostB p‖ ^ 2 + vPostB * ∑ n : Fin N, ‖F p n‖ ^ 2 := fun p ↦ by
    let r : ℂ := y p - F.mulVec xPostB p
    let L : (Fin N → ℂ) → ℂ := fun x ↦ ∑ n : Fin N, F p n * (x n - xPostB n)
    have hintL : Integrable L μ :=
      integrable_finsetSum Finset.univ (fun n _ ↦ (hint_coord n).const_mul (F p n))
    have hint_cross : Integrable (fun x : Fin N → ℂ ↦ -2 * (L x * star r).re) μ :=
      ((hintL.mul_const (star r)).re).const_mul (-2)
    have hint_quad_c : Integrable (fun x : Fin N → ℂ ↦ ∑ n : Fin N, ∑ m : Fin N,
        F p n * star (F p m) * ((x n - xPostB n) * star (x m - xPostB m))) μ :=
      integrable_finsetSum Finset.univ (fun n _ ↦ integrable_finsetSum Finset.univ
        (fun m _ ↦ (hint_prod n m).const_mul _))
    have hint_quad : Integrable (fun x : Fin N → ℂ ↦ (∑ n : Fin N, ∑ m : Fin N,
        F p n * star (F p m) * ((x n - xPostB n) * star (x m - xPostB m))).re) μ :=
      hint_quad_c.re
    have h_cross0 : (∫ x : Fin N → ℂ, -2 * (L x * star r).re ∂μ) = 0 := by
      have hL0 : (∫ x : Fin N → ℂ, L x ∂μ) = 0 := by
        simp only [L]; rw [integral_finsetSum Finset.univ (fun n _ ↦ (hint_coord n).const_mul _)]
        exact Finset.sum_eq_zero (fun n _ ↦ by rw [integral_const_mul, hmean_zero n, mul_zero])
      rw [integral_const_mul, ← RCLike.re_eq_complex_re, integral_re (hintL.mul_const (star r)),
        integral_mul_const, hL0, zero_mul, RCLike.re_eq_complex_re, Complex.zero_re, mul_zero]
    have h_quad_val :
        (∫ x : Fin N → ℂ, (∑ n : Fin N, ∑ m : Fin N,
            F p n * star (F p m) * ((x n - xPostB n) * star (x m - xPostB m))).re ∂μ) =
          vPostB * ∑ n : Fin N, ‖F p n‖ ^ 2 := by
      rw [← RCLike.re_eq_complex_re, integral_re hint_quad_c, RCLike.re_eq_complex_re]
      have hint_c : (∫ x : Fin N → ℂ, ∑ n : Fin N, ∑ m : Fin N,
          F p n * star (F p m) * ((x n - xPostB n) * star (x m - xPostB m)) ∂μ) =
          ∑ n : Fin N, ∑ m : Fin N, F p n * star (F p m) * C n m := by
        rw [integral_finsetSum Finset.univ (fun n _ ↦
          integrable_finsetSum Finset.univ (fun m _ ↦ (hint_prod n m).const_mul _))]
        refine Finset.sum_congr rfl (fun n _ ↦ ?_)
        rw [integral_finsetSum Finset.univ (fun m _ ↦ (hint_prod n m).const_mul _)]
        exact Finset.sum_congr rfl (fun m _ ↦ by
          rw [integral_const_mul, integral_mul_conj_sub_properComplexGaussianMeasure xPostB hC n m])
      have hC_sum : (∑ n : Fin N, ∑ m : Fin N, F p n * star (F p m) * C n m) =
          (vPostB : ℂ) * ∑ n : Fin N, ((‖F p n‖ ^ 2 : ℝ) : ℂ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun n _ ↦ ?_)
        have hterm : ∀ m : Fin N, F p n * star (F p m) * C n m =
            if m = n then (vPostB : ℂ) * ((‖F p n‖ ^ 2 : ℝ) : ℂ) else 0 := fun m ↦ by
          by_cases hmn : m = n
          · subst hmn
            simp only [C, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one, ↓reduceIte]
            calc F p m * star (F p m) * (vPostB : ℂ)
                = (vPostB : ℂ) * (F p m * (starRingEnd ℂ) (F p m)) := by
                    rw [← Complex.star_def]; ring
              _ = (vPostB : ℂ) * ((‖F p m‖ ^ 2 : ℝ) : ℂ) := by
                    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
          · simp [C, hmn, Ne.symm hmn]
        simp only [hterm, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      rw [hint_c, hC_sum, ← Complex.ofReal_sum, ← Complex.ofReal_mul, Complex.ofReal_re]
    have hrew : (fun x : Fin N → ℂ ↦ ‖y p - F.mulVec x p‖ ^ 2) = fun x ↦ ‖r‖ ^ 2 +
        (-2 * (L x * star r).re + (∑ n : Fin N, ∑ m : Fin N,
          F p n * star (F p m) * ((x n - xPostB n) * star (x m - xPostB m))).re) :=
      funext (fun x ↦ norm_sq_sub_mulVec_eq y F xPostB x p)
    have hint_tail : Integrable (fun x : Fin N → ℂ ↦ -2 * (L x * star r).re +
        (∑ n : Fin N, ∑ m : Fin N,
          F p n * star (F p m) * ((x n - xPostB n) * star (x m - xPostB m))).re) μ :=
      hint_cross.add hint_quad
    rw [hrew]
    rw [integral_add (integrable_const (‖r‖ ^ 2)) hint_tail]
    rw [integral_add hint_cross hint_quad, integral_const, h_cross0, h_quad_val, zero_add]
    simp [Measure.real, measure_univ, r]
  have hint_row : ∀ p : Fin P, Integrable (fun x : Fin N → ℂ ↦ ‖y p - F.mulVec x p‖ ^ 2) μ :=
    fun p ↦ integrable_norm_sq_mulVec_properComplexGaussianMeasure y F xPostB vPostB p
  rw [integral_const_mul, integral_finsetSum Finset.univ (fun p _ ↦ hint_row p)]
  simp_rw [hrow_eq, Finset.sum_add_distrib, ← Finset.mul_sum, ← trace_mul_conjTranspose_re F,
    gaussianSurrogateObj_def]

/-- Approximate MM surrogate constructed from the Module B Gaussian posterior
$\hat{p}(\bm{x}) = \mathcal{CN}(\bm{x}; \bm{x}_B^{\mathrm{post}}, v_B^{\mathrm{post}}\bm{I}_N)$,
channel prior `pPrior`, and complex Gaussian likelihood `vecComplexGaussianPdf y (F.mulVec x) σeSq`
(Appendix B, Eq. (52)). -/ @[nolint defsWithUnderscore]
noncomputable def approxMmSurrogate {P N : ℕ} (σeSq : ℝ) (pPrior : (Fin N → ℂ) → ℝ)
    (y : Fin P → ℂ) (F : Matrix (Fin P) (Fin N) ℂ) (xPostB : Fin N → ℂ)
    (vPostB : ℝ) : ℝ :=
  ∫ x : Fin N → ℂ, vecComplexGaussianPdf x xPostB vPostB *
    Real.log (pPrior x * vecComplexGaussianPdf y (F.mulVec x) σeSq /
      vecComplexGaussianPdf x xPostB vPostB)

/-- Definitional unfolding of `approxMmSurrogate`. -/
theorem approxMmSurrogate_def {P N : ℕ} (σeSq : ℝ) (pPrior : (Fin N → ℂ) → ℝ)
    (y : Fin P → ℂ) (F : Matrix (Fin P) (Fin N) ℂ) (xPostB : Fin N → ℂ) (vPostB : ℝ) :
    approxMmSurrogate σeSq pPrior y F xPostB vPostB =
      ∫ x : Fin N → ℂ, vecComplexGaussianPdf x xPostB vPostB *
        Real.log (pPrior x * vecComplexGaussianPdf y (F.mulVec x) σeSq /
          vecComplexGaussianPdf x xPostB vPostB) := by rfl

private lemma log_vecComplexGaussianPdf_eq {P : ℕ} {σeSq : ℝ} (hσ : 0 < σeSq) (y z : Fin P → ℂ) :
    Real.log (vecComplexGaussianPdf y z σeSq) =
      -((P : ℝ) * Real.log (Real.pi * σeSq)) + -(1 / σeSq) * ∑ p : Fin P, ‖y p - z p‖ ^ 2 := by
  have hpiσ : 0 < Real.pi * σeSq := mul_pos Real.pi_pos hσ
  rw [vecComplexGaussianPdf_def, Real.log_mul (by positivity) (Real.exp_pos _).ne',
    Real.log_pow, Real.log_div one_ne_zero hpiσ.ne', Real.log_one, Real.log_exp]; ring

private lemma integrable_mul_log_vecComplexGaussianPdf {P N : ℕ} {σeSq vPostB : ℝ}
    (hσ : 0 < σeSq) (hv : 0 < vPostB) (y : Fin P → ℂ) (F : Matrix (Fin P) (Fin N) ℂ)
    (xPostB : Fin N → ℂ) :
    Integrable (fun x : Fin N → ℂ ↦ vecComplexGaussianPdf x xPostB vPostB *
      Real.log (vecComplexGaussianPdf y (F.mulVec x) σeSq)) volume := by
  let C : Matrix (Fin N) (Fin N) ℂ := (vPostB : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ)
  let μ := properComplexGaussianMeasure xPostB C
  let f : (Fin N → ℂ) → NNReal := fun x ↦ (properComplexGaussianPDFReal xPostB C x).toNNReal
  have hC : C.PosDef := posDef_ofReal_smul_one N hv
  have hf_meas : Measurable f := (measurable_properComplexGaussianPDFReal xPostB C).real_toNNReal
  have hμ : μ = volume.withDensity (fun x ↦ (f x : ENNReal)) := by
    rw [show μ = properComplexGaussianMeasure xPostB C from rfl,
      properComplexGaussianMeasure_eq_withDensity xPostB hC, properComplexGaussianPDF_eq_ofReal]
    rfl
  let g : (Fin N → ℂ) → ℝ := fun x ↦
    -((P : ℝ) * Real.log (Real.pi * σeSq)) + -(1 / σeSq) * ∑ p : Fin P, ‖y p - F.mulVec x p‖ ^ 2
  have hg_int : Integrable g μ := by
    refine (integrable_const _).add ?_
    exact (integrable_finsetSum Finset.univ (fun p _ ↦
      integrable_norm_sq_mulVec_properComplexGaussianMeasure y F xPostB vPostB p)).const_mul _
  rw [hμ, integrable_withDensity_iff_integrable_smul hf_meas] at hg_int
  have hfun : (fun x : Fin N → ℂ ↦ vecComplexGaussianPdf x xPostB vPostB *
      Real.log (vecComplexGaussianPdf y (F.mulVec x) σeSq)) = fun x ↦ f x • g x := by
    ext x
    rw [vecComplexGaussianPdf_eq_properComplexGaussianPDFReal x xPostB hv,
      log_vecComplexGaussianPdf_eq hσ, NNReal.smul_def, smul_eq_mul,
      Real.coe_toNNReal _ (properComplexGaussianPDFReal_nonneg xPostB C x)]
  rw [hfun]
  exact hg_int

/-- Exact Gaussian posterior log-likelihood expectation in Appendix B Eq. (52): integrating
$\hat{p}(\bm{x}) \ln \mathcal{CN}(\bm{y}; \bm{F}\bm{x}, \sigma_e^2 \bm{I}_P)$ over
$\bm{x} \in \mathbb{C}^N$ yields $-P \ln(\pi \sigma_e^2) + \mathrm{gaussianSurrogateObj}$. -/
theorem integral_log_vecComplexGaussianPdf_eq_gaussianSurrogateObj {P N : ℕ} {σeSq vPostB : ℝ}
    (hσ : 0 < σeSq) (hv : 0 < vPostB) (y : Fin P → ℂ) (F : Matrix (Fin P) (Fin N) ℂ)
    (xPostB : Fin N → ℂ) :
    ∫ x : Fin N → ℂ, vecComplexGaussianPdf x xPostB vPostB *
        Real.log (vecComplexGaussianPdf y (F.mulVec x) σeSq) =
      -((P : ℝ) * Real.log (Real.pi * σeSq)) +
        gaussianSurrogateObj σeSq y F xPostB vPostB := by
  let C : Matrix (Fin N) (Fin N) ℂ := (vPostB : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ)
  let μ := properComplexGaussianMeasure xPostB C
  have hC : C.PosDef := posDef_ofReal_smul_one N hv
  have hμ : μ = volume.withDensity
      (fun x ↦ ENNReal.ofReal (properComplexGaussianPDFReal xPostB C x)) := by
    rw [show μ = properComplexGaussianMeasure xPostB C from rfl,
      properComplexGaussianMeasure_eq_withDensity xPostB hC, properComplexGaussianPDF_eq_ofReal]
  let g : (Fin N → ℂ) → ℝ := fun x ↦
    -((P : ℝ) * Real.log (Real.pi * σeSq)) + -(1 / σeSq) * ∑ p : Fin P, ‖y p - F.mulVec x p‖ ^ 2
  have hfun : (fun x : Fin N → ℂ ↦ vecComplexGaussianPdf x xPostB vPostB *
      Real.log (vecComplexGaussianPdf y (F.mulVec x) σeSq)) =
      fun x ↦ properComplexGaussianPDFReal xPostB C x • g x := by
    ext x
    rw [vecComplexGaussianPdf_eq_properComplexGaussianPDFReal x xPostB hv,
      log_vecComplexGaussianPdf_eq hσ, smul_eq_mul]
  have hmeas : AEMeasurable (properComplexGaussianPDFReal xPostB C) volume :=
    (measurable_properComplexGaussianPDFReal xPostB C).aemeasurable
  have hnn : 0 ≤ᵐ[volume] properComplexGaussianPDFReal xPostB C :=
    ae_of_all _ (properComplexGaussianPDFReal_nonneg xPostB C)
  have hQuad : Integrable
      (fun x : Fin N → ℂ ↦ -(1 / σeSq) * ∑ p : Fin P, ‖y p - F.mulVec x p‖ ^ 2) μ :=
    (integrable_finsetSum Finset.univ (fun p _ ↦
      integrable_norm_sq_mulVec_properComplexGaussianMeasure y F xPostB vPostB p)).const_mul _
  rw [hfun, ← integral_withDensity_ofReal hmeas hnn g, ← hμ,
    integral_add (integrable_const _) hQuad, integral_const, probReal_univ, one_smul,
    integral_gaussianSurrogate_eq_gaussianSurrogateObj σeSq y F xPostB hv.le]

/-- Exact Appendix B Eq. (52) decomposition: `approxMmSurrogate` equals an $\bm{F}$-independent
constant (depending only on `pPrior`, `xPostB`, `vPostB`, `P`, and `σeSq`) plus
`gaussianSurrogateObj`. -/
theorem approxMmSurrogate_eq_const_add_gaussianSurrogateObj {P N : ℕ} {σeSq vPostB : ℝ}
    (hσ : 0 < σeSq) (hv : 0 < vPostB) (pPrior : (Fin N → ℂ) → ℝ)
    (hpPrior : ∀ x : Fin N → ℂ, 0 < pPrior x) (y : Fin P → ℂ) (F : Matrix (Fin P) (Fin N) ℂ)
    (xPostB : Fin N → ℂ)
    (hPriorInt : Integrable (fun x : Fin N → ℂ ↦
      vecComplexGaussianPdf x xPostB vPostB *
        Real.log (pPrior x / vecComplexGaussianPdf x xPostB vPostB)) volume) :
    approxMmSurrogate σeSq pPrior y F xPostB vPostB =
      ((∫ x : Fin N → ℂ, vecComplexGaussianPdf x xPostB vPostB *
          Real.log (pPrior x / vecComplexGaussianPdf x xPostB vPostB)) -
        (P : ℝ) * Real.log (Real.pi * σeSq)) +
        gaussianSurrogateObj σeSq y F xPostB vPostB := by
  have hsplit : (fun x : Fin N → ℂ ↦ vecComplexGaussianPdf x xPostB vPostB *
      Real.log (pPrior x * vecComplexGaussianPdf y (F.mulVec x) σeSq /
        vecComplexGaussianPdf x xPostB vPostB)) =
      fun x ↦ vecComplexGaussianPdf x xPostB vPostB *
        Real.log (pPrior x / vecComplexGaussianPdf x xPostB vPostB) +
        vecComplexGaussianPdf x xPostB vPostB *
          Real.log (vecComplexGaussianPdf y (F.mulVec x) σeSq) := by
    ext x
    have hq : 0 < vecComplexGaussianPdf x xPostB vPostB := vecComplexGaussianPdf_pos x xPostB hv
    have hl : 0 < vecComplexGaussianPdf y (F.mulVec x) σeSq :=
      vecComplexGaussianPdf_pos y (F.mulVec x) hσ
    rw [mul_div_right_comm, Real.log_mul (div_pos (hpPrior x) hq).ne' hl.ne', mul_add]
  rw [approxMmSurrogate_def, hsplit,
    integral_add hPriorInt (integrable_mul_log_vecComplexGaussianPdf hσ hv y F xPostB),
    integral_log_vecComplexGaussianPdf_eq_gaussianSurrogateObj hσ hv]
  ring

/-- Monotone equivalence justifying the `\propto` sign in Appendix B Eq. (52): for any two sensing
matrices `F1` and `F2`, `approxMmSurrogate` orders identically to `gaussianSurrogateObj`. -/
theorem approxMmSurrogate_le_iff_gaussianSurrogateObj_le {P N : ℕ} {σeSq vPostB : ℝ}
    (hσ : 0 < σeSq) (hv : 0 < vPostB) (pPrior : (Fin N → ℂ) → ℝ)
    (hpPrior : ∀ x : Fin N → ℂ, 0 < pPrior x) (y : Fin P → ℂ)
    (F1 F2 : Matrix (Fin P) (Fin N) ℂ) (xPostB : Fin N → ℂ)
    (hPriorInt : Integrable (fun x : Fin N → ℂ ↦
      vecComplexGaussianPdf x xPostB vPostB *
        Real.log (pPrior x / vecComplexGaussianPdf x xPostB vPostB)) volume) :
    approxMmSurrogate σeSq pPrior y F1 xPostB vPostB ≤
        approxMmSurrogate σeSq pPrior y F2 xPostB vPostB ↔
      gaussianSurrogateObj σeSq y F1 xPostB vPostB ≤
        gaussianSurrogateObj σeSq y F2 xPostB vPostB := by
  rw [approxMmSurrogate_eq_const_add_gaussianSurrogateObj hσ hv pPrior hpPrior y F1 xPostB
      hPriorInt,
    approxMmSurrogate_eq_const_add_gaussianSurrogateObj hσ hv pPrior hpPrior y F2 xPostB
      hPriorInt]
  exact add_le_add_iff_left _

/-! ### Bernoulli-Gaussian Mixture Prior and Singular Eq. (52) Bridge -/

private lemma measurable_vecComplexGaussianPdf_right {D : ℕ} (μ : Fin D → ℂ) (v : ℝ) :
    Measurable (fun x : Fin D → ℂ ↦ vecComplexGaussianPdf x μ v) := by
  have h : (fun x : Fin D → ℂ ↦ vecComplexGaussianPdf x μ v) =
      fun x ↦ (1 / (Real.pi * v)) ^ D * Real.exp (-(∑ n : Fin D, ‖x n - μ n‖ ^ 2) / v) :=
    funext (fun x ↦ vecComplexGaussianPdf_def x μ v)
  rw [h]
  refine Measurable.const_mul (Measurable.exp ((Finset.measurable_sum Finset.univ
    (fun n _ ↦ (((measurable_pi_apply n).sub measurable_const).norm.pow_const 2))).neg.div_const
    v)) _

private lemma measurable_vecComplexGaussianPdf_left {P N : ℕ} (y : Fin P → ℂ)
    (F : Matrix (Fin P) (Fin N) ℂ) (σeSq : ℝ) :
    Measurable (fun x : Fin N → ℂ ↦ vecComplexGaussianPdf y (F.mulVec x) σeSq) := by
  have h : (fun x : Fin N → ℂ ↦ vecComplexGaussianPdf y (F.mulVec x) σeSq) =
      fun x ↦ (1 / (Real.pi * σeSq)) ^ P *
        Real.exp (-(∑ p : Fin P, ‖y p - ∑ n : Fin N, F p n * x n‖ ^ 2) / σeSq) :=
    funext (fun x ↦ vecComplexGaussianPdf_def y (F.mulVec x) σeSq)
  rw [h]
  refine Measurable.const_mul (Measurable.exp ((Finset.measurable_sum Finset.univ (fun p _ ↦
    (measurable_const.sub (Finset.measurable_sum Finset.univ
      (fun n _ ↦ measurable_const.mul (measurable_pi_apply n)))).norm.pow_const
      2)).neg.div_const σeSq)) _

private lemma lintegral_pi_fin_prod {N : ℕ} {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [SigmaFinite μ] (g : Fin N → α → ENNReal) (hg : ∀ n, Measurable (g n)) :
    ∫⁻ x : Fin N → α, ∏ n : Fin N, g n (x n) ∂(Measure.pi fun _ : Fin N ↦ μ) =
      ∏ n : Fin N, ∫⁻ z : α, g n z ∂μ := by
  induction N with
  | zero =>
    simp only [Finset.univ_eq_empty, Finset.prod_empty, lintegral_const, Measure.pi_univ, mul_one]
  | succ N ih =>
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (N + 1) ↦ α) 0
    have he := measurePreserving_piFinSuccAbove (fun _ : Fin (N + 1) ↦ μ) 0
    have hprod_meas : Measurable (fun x : Fin N → α ↦ ∏ n : Fin N, g n.succ (x n)) :=
      Finset.measurable_prod _ (fun n _ ↦ (hg n.succ).comp (measurable_pi_apply n))
    have hp_meas : Measurable (fun p : α × (Fin N → α) ↦ g 0 p.1 * ∏ n : Fin N, g n.succ (p.2 n)) :=
      ((hg 0).comp measurable_fst).mul (hprod_meas.comp measurable_snd)
    have hrewrite : (fun x : Fin (N + 1) → α ↦ ∏ n : Fin (N + 1), g n (x n)) =
        fun x ↦ g 0 (e x).1 * ∏ n : Fin N, g n.succ ((e x).2 n) := by
      ext x; rw [Fin.prod_univ_succ]; rfl
    rw [hrewrite, he.lintegral_comp hp_meas]
    simp_rw [lintegral_prod _ hp_meas.aemeasurable, lintegral_const_mul _ hprod_meas,
      ih (fun n ↦ g n.succ) (fun n ↦ hg n.succ), lintegral_mul_const _ (hg 0),
      Fin.prod_univ_succ]

/-- Scalar Bernoulli-Gaussian mixture prior measure
$(1 - \lambda)\delta_0 + \lambda \mathcal{CN}(\cdot; \zeta, \rho)$ on $\mathbb{C}$
(Section III.B). -/ @[nolint defsWithUnderscore]
noncomputable def bgMarginalPriorMeasure (lam : ℝ) (ζ : ℂ) (ρ : ℝ) : Measure ℂ :=
  ENNReal.ofReal (1 - lam) • Measure.dirac 0 +
    ENNReal.ofReal lam • (volume.withDensity fun z : ℂ ↦ ENNReal.ofReal (complexGaussianPdf z ζ ρ))

/-- Vector Bernoulli-Gaussian mixture prior measure $\bigotimes_{n=1}^N p(x_n)$ on $\mathbb{C}^N$
(Section III.B). -/ @[nolint defsWithUnderscore]
noncomputable def bgPriorMeasure (N : ℕ) (lam : ℝ) (ζ : ℂ) (ρ : ℝ) : Measure (Fin N → ℂ) :=
  Measure.pi fun _ : Fin N ↦ bgMarginalPriorMeasure lam ζ ρ

/-- For $\lambda \in [0, 1]$ and $\rho > 0$, `bgMarginalPriorMeasure lam ζ ρ` is a probability
measure on $\mathbb{C}$. -/
theorem isProbabilityMeasure_bgMarginalPriorMeasure {lam : ℝ} (hlam : lam ∈ Set.Icc 0 1)
    (ζ : ℂ) {ρ : ℝ} (hρ : 0 < ρ) :
    IsProbabilityMeasure (bgMarginalPriorMeasure lam ζ ρ) := by
  refine ⟨?_⟩
  rw [bgMarginalPriorMeasure, add_apply, smul_apply, smul_apply,
    Measure.dirac_apply_of_mem (Set.mem_univ 0), smul_eq_mul, smul_eq_mul, mul_one,
    withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
  have hint : ∫⁻ z : ℂ, ENNReal.ofReal (complexGaussianPdf z ζ ρ) = 1 := by
    let C : Matrix (Fin 1) (Fin 1) ℂ := (ρ : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ)
    have hC : C.PosDef := posDef_ofReal_smul_one 1 hρ
    let e : (Fin 1 → ℂ) ≃ᵐ ℂ := MeasurableEquiv.funUnique (Fin 1) ℂ
    have he : MeasurePreserving e volume volume := volume_preserving_funUnique (Fin 1) ℂ
    have h1 : (properComplexGaussianMeasure (fun _ : Fin 1 ↦ ζ) C) Set.univ = 1 := measure_univ
    rw [properComplexGaussianMeasure_eq_withDensity _ hC, withDensity_apply _ MeasurableSet.univ,
      setLIntegral_univ] at h1
    simp_rw [properComplexGaussianPDF_eq_ofReal] at h1
    have heq : (fun w : Fin 1 → ℂ ↦
          ENNReal.ofReal (properComplexGaussianPDFReal (fun _ : Fin 1 ↦ ζ) C w)) =
        fun w ↦ ENNReal.ofReal (complexGaussianPdf (e w) ζ ρ) := by
      ext w
      have hw : w = fun _ : Fin 1 ↦ e w := by ext i; rw [Fin.eq_zero i]; rfl
      conv_lhs => rw [hw, ← complexGaussianPdf_eq_properComplexGaussianPDFReal (e w) ζ hρ]
    rwa [heq, he.lintegral_comp ((measurable_complexGaussianPdf ζ ρ).ennreal_ofReal)] at h1
  rw [hint, mul_one, ← ENNReal.ofReal_add (sub_nonneg.mpr hlam.2) hlam.1, sub_add_cancel,
    ENNReal.ofReal_one]

/-- For $\lambda \in [0, 1]$ and $\rho > 0$, `bgPriorMeasure N lam ζ ρ` is a probability measure on
$\mathbb{C}^N$. -/
theorem isProbabilityMeasure_bgPriorMeasure (N : ℕ) {lam : ℝ} (hlam : lam ∈ Set.Icc 0 1)
    (ζ : ℂ) {ρ : ℝ} (hρ : 0 < ρ) :
    IsProbabilityMeasure (bgPriorMeasure N lam ζ ρ) := by
  let _ := isProbabilityMeasure_bgMarginalPriorMeasure hlam ζ hρ
  exact Measure.pi.instIsProbabilityMeasure _

/-- Restricting `bgPriorMeasure N lam ζ ρ` to vectors with all nonzero coordinates eliminates all
Dirac atoms and leaves Lebesgue measure with density
$\lambda^N \mathcal{CN}(\bm{x}; \zeta\bm{1}, \rho\bm{I}_N)$. -/
theorem bgPriorMeasure_restrict_nonzero (N : ℕ) {lam : ℝ} (hlam : lam ∈ Set.Icc 0 1)
    (ζ : ℂ) {ρ : ℝ} (hρ : 0 < ρ) :
    (bgPriorMeasure N lam ζ ρ).restrict {x : Fin N → ℂ | ∀ n : Fin N, x n ≠ 0} =
      volume.withDensity
        (fun x : Fin N → ℂ ↦ ENNReal.ofReal (lam ^ N * vecComplexGaussianPdf x (fun _ ↦ ζ) ρ)) := by
  have _ := isProbabilityMeasure_bgMarginalPriorMeasure hlam ζ hρ
  have hmarg_rest : (bgMarginalPriorMeasure lam ζ ρ).restrict ({0}ᶜ : Set ℂ) =
      volume.withDensity fun z : ℂ ↦ ENNReal.ofReal (lam * complexGaussianPdf z ζ ρ) := by
    ext s hs
    rw [Measure.restrict_apply hs, bgMarginalPriorMeasure, add_apply, smul_apply, smul_apply,
      Measure.dirac_apply' _ (hs.inter (measurableSet_singleton (0 : ℂ)).compl)]
    have hdir0 : Set.indicator (s ∩ ({0}ᶜ : Set ℂ)) (1 : ℂ → ENNReal) 0 = 0 :=
      Set.indicator_of_notMem (by simp) _
    rw [hdir0, smul_eq_mul, mul_zero, zero_add, smul_eq_mul]
    let μg : Measure ℂ := volume.withDensity fun z : ℂ ↦ ENNReal.ofReal (complexGaussianPdf z ζ ρ)
    have hdiff : μg (s ∩ ({0}ᶜ : Set ℂ)) = μg s := by
      have h0 : μg (s ∩ {0}) = 0 :=
        withDensity_absolutelyContinuous volume _
          (measure_mono_null Set.inter_subset_right (measure_singleton 0))
      have hsum := measure_inter_add_sdiff s (measurableSet_singleton (0 : ℂ)) (μ := μg)
      rwa [h0, zero_add, Set.sdiff_eq] at hsum
    rw [hdiff]
    dsimp only [μg]
    rw [withDensity_apply _ hs, withDensity_apply _ hs,
      ← lintegral_const_mul _ ((measurable_complexGaussianPdf ζ ρ).ennreal_ofReal)]
    exact setLIntegral_congr_fun hs (fun z _ ↦ (ENNReal.ofReal_mul hlam.1).symm)
  have hsf_g : SigmaFinite
      (volume.withDensity fun z : ℂ ↦ ENNReal.ofReal (lam * complexGaussianPdf z ζ ρ)) :=
    SigmaFinite.withDensity _
  have hsf_m : SigmaFinite ((bgMarginalPriorMeasure lam ζ ρ).restrict ({0}ᶜ : Set ℂ)) :=
    hmarg_rest ▸ hsf_g
  have hstep1 :
      Measure.pi (fun _ : Fin N ↦ (bgMarginalPriorMeasure lam ζ ρ).restrict ({0}ᶜ : Set ℂ)) =
        (bgPriorMeasure N lam ζ ρ).restrict {x : Fin N → ℂ | ∀ n : Fin N, x n ≠ 0} := by
    refine Measure.pi_eq (fun s hs ↦ ?_)
    have hA_eq : {x : Fin N → ℂ | ∀ n : Fin N, x n ≠ 0} =
        Set.pi Set.univ (fun _ ↦ ({0}ᶜ : Set ℂ)) := by ext x; simp [Set.mem_pi]
    have hpi_inter :
        Set.univ.pi s ∩ Set.univ.pi (fun _ : Fin N ↦ ({0}ᶜ : Set ℂ)) =
          Set.univ.pi (fun n ↦ s n ∩ ({0}ᶜ : Set ℂ)) := by
      ext x; simp only [Set.mem_inter_iff, Set.mem_pi, Set.mem_univ, forall_true_left]
      exact ⟨fun h i ↦ ⟨h.1 i, h.2 i⟩, fun h ↦ ⟨fun i ↦ (h i).1, fun i ↦ (h i).2⟩⟩
    rw [Measure.restrict_apply (MeasurableSet.univ_pi hs), hA_eq, hpi_inter,
      bgPriorMeasure, Measure.pi_pi]
    exact Finset.prod_congr rfl (fun n _ ↦ (Measure.restrict_apply (hs n)).symm)
  rw [← hstep1, hmarg_rest]
  refine Measure.pi_eq (fun s hs ↦ ?_)
  rw [volume_pi, withDensity_apply _ (MeasurableSet.univ_pi hs),
    ← lintegral_indicator (MeasurableSet.univ_pi hs)]
  have hind : (Set.univ.pi s).indicator
      (fun x : Fin N → ℂ ↦ ENNReal.ofReal (lam ^ N * vecComplexGaussianPdf x (fun _ ↦ ζ) ρ)) =
      fun x : Fin N → ℂ ↦ ∏ n : Fin N,
        (s n).indicator (fun z : ℂ ↦ ENNReal.ofReal (lam * complexGaussianPdf z ζ ρ)) (x n) := by
    ext x
    by_cases hx : x ∈ Set.univ.pi s
    · rw [Set.indicator_of_mem hx]
      simp_rw [Set.indicator_of_mem (hx _ (Set.mem_univ _))]
      rw [vecComplexGaussianPdf_eq_prod, show lam ^ N = ∏ _n : Fin N, lam by simp,
        ← Finset.prod_mul_distrib]
      have hprod_nn : ∀ n : Fin N, 0 ≤ lam * complexGaussianPdf (x n) ζ ρ :=
        fun n ↦ mul_nonneg hlam.1 (complexGaussianPdf_pos (x n) ζ hρ).le
      clear hx
      induction (Finset.univ : Finset (Fin N)) using Finset.induction_on with
      | empty => simp
      | @insert a t ha ih =>
        rw [Finset.prod_insert ha, Finset.prod_insert ha, ENNReal.ofReal_mul (hprod_nn a), ih]
    · rw [Set.indicator_of_notMem hx]
      simp only [Set.mem_pi, Set.mem_univ, forall_true_left, not_forall] at hx
      rcases hx with ⟨n0, hn0⟩
      exact (Finset.prod_eq_zero (Finset.mem_univ n0) (Set.indicator_of_notMem hn0 _)).symm
  rw [hind, lintegral_pi_fin_prod volume _ (fun n ↦
    ((measurable_complexGaussianPdf ζ ρ).const_mul lam).ennreal_ofReal.indicator (hs n))]
  exact Finset.prod_congr rfl (fun n _ ↦ by
    rw [withDensity_apply _ (hs n), lintegral_indicator (hs n)])

/-- Joint measure $\nu_{\mathrm{BG}}(\mathrm{d}\bm{x}) =
p(\bm{y} \mid \bm{x}, \bm{F}) \, p_{\mathrm{BG}}(\mathrm{d}\bm{x})$ pairing the singular
Bernoulli-Gaussian prior `bgPriorMeasure` with the Gaussian likelihood. -/
@[nolint defsWithUnderscore]
noncomputable def bgJointMeasure {P N : ℕ} (lam : ℝ) (ζ : ℂ) (ρ σeSq : ℝ) (y : Fin P → ℂ)
    (F : Matrix (Fin P) (Fin N) ℂ) : Measure (Fin N → ℂ) :=
  (bgPriorMeasure N lam ζ ρ).withDensity
    (fun x : Fin N → ℂ ↦ ENNReal.ofReal (vecComplexGaussianPdf y (F.mulVec x) σeSq))

/-- Definitional unfolding of `bgJointMeasure`. -/
theorem bgJointMeasure_def {P N : ℕ} (lam : ℝ) (ζ : ℂ) (ρ σeSq : ℝ) (y : Fin P → ℂ)
    (F : Matrix (Fin P) (Fin N) ℂ) :
    bgJointMeasure lam ζ ρ σeSq y F = (bgPriorMeasure N lam ζ ρ).withDensity
      (fun x : Fin N → ℂ ↦ ENNReal.ofReal (vecComplexGaussianPdf y (F.mulVec x) σeSq)) := by rfl

/-- Singular-prior approximate MM surrogate $\tilde{r}_{\mathrm{BG}}(\Delta\bm{\phi}; \cdot) =
-\int \ln(\mathrm{d}\hat{P}/\mathrm{d}\nu_{\mathrm{BG}})\,\mathrm{d}\hat{P}$ evaluated between the
Module B Gaussian posterior
$\hat{P} = \mathcal{CN}(\bm{x}_B^{\mathrm{post}}, v_B^{\mathrm{post}}\bm{I})$
and `bgJointMeasure` (Appendix B, Eq. (52)). -/ @[nolint defsWithUnderscore]
noncomputable def bgApproxMmSurrogate {P N : ℕ} (lam : ℝ) (ζ : ℂ) (ρ σeSq : ℝ)
    (y : Fin P → ℂ) (F : Matrix (Fin P) (Fin N) ℂ) (xPostB : Fin N → ℂ) (vPostB : ℝ) : ℝ :=
  -∫ x : Fin N → ℂ,
    llr (properComplexGaussianMeasure xPostB ((vPostB : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ)))
      (bgJointMeasure lam ζ ρ σeSq y F) x
      ∂(properComplexGaussianMeasure xPostB ((vPostB : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ)))

/-- Definitional unfolding of `bgApproxMmSurrogate`. -/
theorem bgApproxMmSurrogate_def {P N : ℕ} (lam : ℝ) (ζ : ℂ) (ρ σeSq : ℝ)
    (y : Fin P → ℂ) (F : Matrix (Fin P) (Fin N) ℂ) (xPostB : Fin N → ℂ) (vPostB : ℝ) :
    bgApproxMmSurrogate lam ζ ρ σeSq y F xPostB vPostB = -∫ x : Fin N → ℂ,
      llr (properComplexGaussianMeasure xPostB ((vPostB : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ)))
        (bgJointMeasure lam ζ ρ σeSq y F) x
        ∂(properComplexGaussianMeasure xPostB ((vPostB : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ))) := by
  rfl

private lemma ae_llr_properComplexGaussianMeasure_bgJointMeasure {P N : ℕ}
    {lam ρ σeSq vPostB : ℝ} (hlam0 : 0 < lam) (hlam1 : lam ≤ 1)
    (hρ : 0 < ρ) (hσ : 0 < σeSq) (hv : 0 < vPostB)
    (ζ : ℂ) (y : Fin P → ℂ) (F : Matrix (Fin P) (Fin N) ℂ) (xPostB : Fin N → ℂ) :
    let hatP := properComplexGaussianMeasure xPostB
      ((vPostB : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ))
    llr hatP (bgJointMeasure lam ζ ρ σeSq y F) =ᵐ[hatP] fun x ↦
      Real.log (vecComplexGaussianPdf x xPostB vPostB /
        (lam ^ N * vecComplexGaussianPdf x (fun _ ↦ ζ) ρ *
          vecComplexGaussianPdf y (F.mulVec x) σeSq)) := by
  intro hatP
  let C : Matrix (Fin N) (Fin N) ℂ := (vPostB : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ)
  let A : Set (Fin N → ℂ) := {x : Fin N → ℂ | ∀ n : Fin N, x n ≠ 0}
  have hA_meas : MeasurableSet A := by
    rw [show A = ⋂ n : Fin N, ((fun f : Fin N → ℂ ↦ f n) ⁻¹' {0})ᶜ by ext x; simp [A]]
    exact MeasurableSet.iInter
      (fun n ↦ ((measurableSet_singleton (0 : ℂ)).preimage (measurable_pi_apply n)).compl)
  have hA_compl : volume Aᶜ = 0 := by
    rw [show Aᶜ = ⋃ n : Fin N, {x : Fin N → ℂ | x n = 0} by ext x; simp [A],
      measure_iUnion_null_iff]
    intro n; rw [volume_pi]; exact Measure.pi_hyperplane (fun _ ↦ (volume : Measure ℂ)) n 0
  have hhatP_vol : hatP = volume.withDensity
      (fun x : Fin N → ℂ ↦ ENNReal.ofReal (vecComplexGaussianPdf x xPostB vPostB)) := by
    rw [show hatP = properComplexGaussianMeasure xPostB C from rfl,
      properComplexGaussianMeasure_eq_withDensity xPostB (posDef_ofReal_smul_one N hv)]
    congr 1; ext x
    rw [properComplexGaussianPDF_eq_ofReal,
      vecComplexGaussianPdf_eq_properComplexGaussianPDFReal x xPostB hv]
  have hhatP_Ac : hatP Aᶜ = 0 := by
    rw [hhatP_vol]; exact withDensity_absolutelyContinuous volume _ hA_compl
  let _ := isProbabilityMeasure_bgPriorMeasure N ⟨hlam0.le, hlam1⟩ ζ hρ
  let ν := bgJointMeasure lam ζ ρ σeSq y F
  have _ : IsFiniteMeasure ν := by
    refine ⟨?_⟩
    dsimp only [ν]
    rw [bgJointMeasure, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
    have hbound : ∀ x : Fin N → ℂ,
        ENNReal.ofReal (vecComplexGaussianPdf y (F.mulVec x) σeSq) ≤
          ENNReal.ofReal ((1 / (Real.pi * σeSq)) ^ P) := fun x ↦ ENNReal.ofReal_le_ofReal (by
      rw [vecComplexGaussianPdf_def]
      exact mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.mpr
        (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
          hσ.le)))
    calc
      ∫⁻ x : Fin N → ℂ, ENNReal.ofReal (vecComplexGaussianPdf y (F.mulVec x) σeSq)
          ∂(bgPriorMeasure N lam ζ ρ)
        ≤ ∫⁻ _ : Fin N → ℂ, ENNReal.ofReal ((1 / (Real.pi * σeSq)) ^ P)
            ∂(bgPriorMeasure N lam ζ ρ) := lintegral_mono hbound
      _ < ⊤ := by simp [ENNReal.ofReal_lt_top]
  let w : (Fin N → ℂ) → ℝ := fun x ↦
    Real.log (vecComplexGaussianPdf x xPostB vPostB /
      (lam ^ N * vecComplexGaussianPdf x (fun _ ↦ ζ) ρ *
        vecComplexGaussianPdf y (F.mulVec x) σeSq))
  let g : (Fin N → ℂ) → ENNReal := A.indicator (fun x ↦ ENNReal.ofReal (Real.exp (w x)))
  have hw_meas : Measurable w :=
    ((measurable_vecComplexGaussianPdf_right xPostB vPostB).div
      (((measurable_vecComplexGaussianPdf_right (fun _ ↦ ζ) ρ).const_mul (lam ^ N)).mul
        (measurable_vecComplexGaussianPdf_left y F σeSq))).log
  have hg_meas : Measurable g := hw_meas.exp.ennreal_ofReal.indicator hA_meas
  have hL_meas : Measurable (fun x : Fin N → ℂ ↦
      ENNReal.ofReal (vecComplexGaussianPdf y (F.mulVec x) σeSq)) :=
    (measurable_vecComplexGaussianPdf_left y F σeSq).ennreal_ofReal
  have hP_meas : Measurable (fun x : Fin N → ℂ ↦
      ENNReal.ofReal (lam ^ N * vecComplexGaussianPdf x (fun _ ↦ ζ) ρ)) :=
    ((measurable_vecComplexGaussianPdf_right (fun _ ↦ ζ) ρ).const_mul (lam ^ N)).ennreal_ofReal
  have hEq : hatP = ν.withDensity g := by
    ext s hs
    have hmul_nu : ν.withDensity g = (bgPriorMeasure N lam ζ ρ).withDensity
        (fun x ↦ ENNReal.ofReal (vecComplexGaussianPdf y (F.mulVec x) σeSq) * g x) := by
      dsimp only [ν]
      rw [bgJointMeasure, ← withDensity_mul₀ hL_meas.aemeasurable hg_meas.aemeasurable]
      rfl
    rw [hmul_nu, withDensity_apply _ hs, ← lintegral_indicator hs]
    have hindA : s.indicator
        (fun x ↦ ENNReal.ofReal (vecComplexGaussianPdf y (F.mulVec x) σeSq) * g x) =
        A.indicator (s.indicator
          (fun x ↦ ENNReal.ofReal (vecComplexGaussianPdf y (F.mulVec x) σeSq) * g x)) := by
      ext x; by_cases hx : x ∈ A <;> simp [g, hx, Set.indicator_apply]
    have hrestA : ∫⁻ a in A, s.indicator
        (fun x ↦ ENNReal.ofReal (vecComplexGaussianPdf y (F.mulVec x) σeSq) * g x) a
        ∂(bgPriorMeasure N lam ζ ρ) =
        ∫⁻ x in s, ENNReal.ofReal (vecComplexGaussianPdf y (F.mulVec x) σeSq) * g x
          ∂((bgPriorMeasure N lam ζ ρ).restrict A) := by
      rw [← lintegral_indicator (μ := (bgPriorMeasure N lam ζ ρ).restrict A) hs]
    rw [hindA, lintegral_indicator hA_meas, hrestA,
      bgPriorMeasure_restrict_nonzero N ⟨hlam0.le, hlam1⟩ ζ hρ, ← withDensity_apply _ hs]
    have hmul_p := withDensity_mul₀ (μ := volume)
      hP_meas.aemeasurable (hL_meas.mul hg_meas).aemeasurable
    simp only [Pi.mul_def] at hmul_p
    rw [← hmul_p, withDensity_apply _ hs]
    have hsub_ae : ∀ᵐ x ∂(volume.restrict s),
        ENNReal.ofReal (lam ^ N * vecComplexGaussianPdf x (fun _ ↦ ζ) ρ) *
          (ENNReal.ofReal (vecComplexGaussianPdf y (F.mulVec x) σeSq) * g x) =
          ENNReal.ofReal (vecComplexGaussianPdf x xPostB vPostB) := by
      filter_upwards [ae_restrict_of_ae (ae_iff.mpr hA_compl)] with x hx
      have h1 : 0 < lam ^ N * vecComplexGaussianPdf x (fun _ ↦ ζ) ρ :=
        mul_pos (pow_pos hlam0 N) (vecComplexGaussianPdf_pos x (fun _ ↦ ζ) hρ)
      have h2 : 0 < vecComplexGaussianPdf y (F.mulVec x) σeSq :=
        vecComplexGaussianPdf_pos y (F.mulVec x) hσ
      have hq : 0 < vecComplexGaussianPdf x xPostB vPostB :=
        vecComplexGaussianPdf_pos x xPostB hv
      simp only [g, Set.indicator_of_mem hx, w, Real.exp_log (div_pos hq (mul_pos h1 h2))]
      rw [← ENNReal.ofReal_mul h2.le, ← ENNReal.ofReal_mul h1.le]
      congr 1; field_simp [h1.ne', h2.ne']
      exact div_self (vecComplexGaussianPdf_pos x (fun _ ↦ ζ) hρ).ne'
    rw [setLIntegral_congr_fun_ae hs (by simpa [ae_restrict_iff' hs] using hsub_ae),
      hhatP_vol, withDensity_apply _ hs]
  have hPQ : hatP ≪ ν := hEq ▸ withDensity_absolutelyContinuous ν g
  filter_upwards [hPQ.ae_eq (hEq ▸ Measure.rnDeriv_withDensity ν hg_meas),
    ae_iff.mpr hhatP_Ac] with x hrx hxA
  change Real.log ((hatP.rnDeriv ν x).toReal) = _
  rw [hrx]; simp [g, hxA, w, ENNReal.toReal_ofReal (Real.exp_pos _).le, Real.log_exp]

/-- Unconditional integrability of the active-support Bernoulli-Gaussian cross-entropy under the
Module B Gaussian posterior `CN(xPostB, vPostB * I)`. -/
theorem integrable_bgPrior_crossEntropy {N : ℕ} {lam ρ vPostB : ℝ}
    (hlam0 : 0 < lam) (hρ : 0 < ρ) (hv : 0 < vPostB) (ζ : ℂ) (xPostB : Fin N → ℂ) :
    Integrable (fun x : Fin N → ℂ ↦ vecComplexGaussianPdf x xPostB vPostB *
      Real.log ((lam ^ N * vecComplexGaussianPdf x (fun _ ↦ ζ) ρ) /
        vecComplexGaussianPdf x xPostB vPostB)) volume := by
  let C : Matrix (Fin N) (Fin N) ℂ := (vPostB : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ)
  let μ := properComplexGaussianMeasure xPostB C
  let f : (Fin N → ℂ) → NNReal := fun x ↦ (properComplexGaussianPDFReal xPostB C x).toNNReal
  have hf_meas : Measurable f := (measurable_properComplexGaussianPDFReal xPostB C).real_toNNReal
  have hμ : μ = volume.withDensity (fun x ↦ (f x : ENNReal)) := by
    rw [show μ = properComplexGaussianMeasure xPostB C from rfl,
      properComplexGaussianMeasure_eq_withDensity xPostB (posDef_ofReal_smul_one N hv),
      properComplexGaussianPDF_eq_ofReal]; rfl
  let c0 : ℝ := Real.log (lam ^ N * (1 / (Real.pi * ρ)) ^ N / (1 / (Real.pi * vPostB)) ^ N)
  let g : (Fin N → ℂ) → ℝ := fun x ↦
    c0 - (1 / ρ) * ∑ n : Fin N, ‖ζ - x n‖ ^ 2 +
      (1 / vPostB) * ∑ n : Fin N, ‖xPostB n - x n‖ ^ 2
  have hlog_eq : ∀ x : Fin N → ℂ,
      Real.log ((lam ^ N * vecComplexGaussianPdf x (fun _ ↦ ζ) ρ) /
        vecComplexGaussianPdf x xPostB vPostB) = g x := fun x ↦ by
    have hlam_pow : 0 < lam ^ N := pow_pos hlam0 N
    have hpiρ : 0 < (1 / (Real.pi * ρ)) ^ N := by positivity
    have hpiv : 0 < (1 / (Real.pi * vPostB)) ^ N := by positivity
    have he1 : 0 < Real.exp (-(∑ n : Fin N, ‖x n - ζ‖ ^ 2) / ρ) := Real.exp_pos _
    have he2 : 0 < Real.exp (-(∑ n : Fin N, ‖x n - xPostB n‖ ^ 2) / vPostB) := Real.exp_pos _
    rw [vecComplexGaussianPdf_def, vecComplexGaussianPdf_def, show
      lam ^ N * ((1 / (Real.pi * ρ)) ^ N * Real.exp (-(∑ n : Fin N, ‖x n - ζ‖ ^ 2) / ρ)) /
        ((1 / (Real.pi * vPostB)) ^ N *
          Real.exp (-(∑ n : Fin N, ‖x n - xPostB n‖ ^ 2) / vPostB)) =
      (lam ^ N * (1 / (Real.pi * ρ)) ^ N / (1 / (Real.pi * vPostB)) ^ N) *
        (Real.exp (-(∑ n : Fin N, ‖x n - ζ‖ ^ 2) / ρ) /
          Real.exp (-(∑ n : Fin N, ‖x n - xPostB n‖ ^ 2) / vPostB)) by ring,
      Real.log_mul (div_pos (mul_pos hlam_pow hpiρ) hpiv).ne' (div_pos he1 he2).ne',
      Real.log_div he1.ne' he2.ne', Real.log_exp, Real.log_exp]
    simp_rw [norm_sub_rev (x _)]; dsimp only [g, c0]; ring
  have hint_sq1 : Integrable (fun x : Fin N → ℂ ↦ ∑ n : Fin N, ‖ζ - x n‖ ^ 2) μ :=
    integrable_finsetSum Finset.univ (fun n _ ↦ by
      simpa only [Matrix.one_mulVec] using integrable_norm_sq_mulVec_properComplexGaussianMeasure
        (fun _ : Fin N ↦ ζ) (1 : Matrix (Fin N) (Fin N) ℂ) xPostB vPostB n)
  have hint_sq2 : Integrable (fun x : Fin N → ℂ ↦ ∑ n : Fin N, ‖xPostB n - x n‖ ^ 2) μ :=
    integrable_finsetSum Finset.univ (fun n _ ↦ by
      simpa only [Matrix.one_mulVec] using integrable_norm_sq_mulVec_properComplexGaussianMeasure
        xPostB (1 : Matrix (Fin N) (Fin N) ℂ) xPostB vPostB n)
  have hg_int : Integrable g μ :=
    ((integrable_const c0).sub (hint_sq1.const_mul _)).add (hint_sq2.const_mul _)
  rw [hμ, integrable_withDensity_iff_integrable_smul hf_meas] at hg_int
  have hfun : (fun x : Fin N → ℂ ↦ vecComplexGaussianPdf x xPostB vPostB *
      Real.log ((lam ^ N * vecComplexGaussianPdf x (fun _ ↦ ζ) ρ) /
        vecComplexGaussianPdf x xPostB vPostB)) = fun x ↦ f x • g x := by
    ext x
    rw [hlog_eq x, vecComplexGaussianPdf_eq_properComplexGaussianPDFReal x xPostB hv,
      NNReal.smul_def, smul_eq_mul,
      Real.coe_toNNReal _ (properComplexGaussianPDFReal_nonneg xPostB C x)]
  rwa [hfun]

/-- Equivalence between `bgApproxMmSurrogate` on the singular Bernoulli-Gaussian mixture prior
`bgPriorMeasure` and `approxMmSurrogate` on its continuous active-component Lebesgue density. -/
theorem bgApproxMmSurrogate_eq_approxMmSurrogate {P N : ℕ}
    {lam ρ σeSq vPostB : ℝ} (hlam0 : 0 < lam) (hlam1 : lam ≤ 1)
    (hρ : 0 < ρ) (hσ : 0 < σeSq) (hv : 0 < vPostB)
    (ζ : ℂ) (y : Fin P → ℂ) (F : Matrix (Fin P) (Fin N) ℂ) (xPostB : Fin N → ℂ) :
    bgApproxMmSurrogate lam ζ ρ σeSq y F xPostB vPostB =
      approxMmSurrogate σeSq (fun x ↦ lam ^ N * vecComplexGaussianPdf x (fun _ ↦ ζ) ρ)
        y F xPostB vPostB := by
  let C : Matrix (Fin N) (Fin N) ℂ := (vPostB : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ)
  let hatP := properComplexGaussianMeasure xPostB C
  have hC : C.PosDef := posDef_ofReal_smul_one N hv
  have hhatP_vol : hatP = volume.withDensity
      (fun x : Fin N → ℂ ↦ ENNReal.ofReal (properComplexGaussianPDFReal xPostB C x)) := by
    rw [show hatP = properComplexGaussianMeasure xPostB C from rfl,
      properComplexGaussianMeasure_eq_withDensity xPostB hC]
    simp_rw [properComplexGaussianPDF_eq_ofReal]
  have hae := ae_llr_properComplexGaussianMeasure_bgJointMeasure hlam0 hlam1 hρ hσ hv ζ y F xPostB
  rw [bgApproxMmSurrogate]
  change -∫ x : Fin N → ℂ, llr hatP (bgJointMeasure lam ζ ρ σeSq y F) x ∂hatP = _
  rw [integral_congr_ae hae, ← integral_neg]
  have hneg : (fun x : Fin N → ℂ ↦
      -Real.log (vecComplexGaussianPdf x xPostB vPostB /
        (lam ^ N * vecComplexGaussianPdf x (fun _ ↦ ζ) ρ *
          vecComplexGaussianPdf y (F.mulVec x) σeSq))) =
      fun x ↦ Real.log ((lam ^ N * vecComplexGaussianPdf x (fun _ ↦ ζ) ρ) *
        vecComplexGaussianPdf y (F.mulVec x) σeSq / vecComplexGaussianPdf x xPostB vPostB) := by
    ext x; rw [← Real.log_inv, inv_div]
  rw [hneg]
  change ∫ x : Fin N → ℂ, _ ∂hatP = _
  rw [hhatP_vol,
    integral_withDensity_ofReal (measurable_properComplexGaussianPDFReal xPostB C).aemeasurable
      (ae_of_all _ (properComplexGaussianPDFReal_nonneg xPostB C)), approxMmSurrogate_def]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  dsimp only [C]
  rw [← vecComplexGaussianPdf_eq_properComplexGaussianPDFReal x xPostB hv, smul_eq_mul]

/-- Unconditional Appendix B Eq. (52) decomposition on the true singular Bernoulli-Gaussian mixture
prior `bgPriorMeasure`: `bgApproxMmSurrogate` equals an $\bm{F}$-independent constant plus
`gaussianSurrogateObj`, with zero extra density or integrability hypotheses. -/
theorem bgApproxMmSurrogate_eq_const_add_gaussianSurrogateObj {P N : ℕ}
    {lam ρ σeSq vPostB : ℝ} (hlam0 : 0 < lam) (hlam1 : lam ≤ 1)
    (hρ : 0 < ρ) (hσ : 0 < σeSq) (hv : 0 < vPostB)
    (ζ : ℂ) (y : Fin P → ℂ) (F : Matrix (Fin P) (Fin N) ℂ) (xPostB : Fin N → ℂ) :
    bgApproxMmSurrogate lam ζ ρ σeSq y F xPostB vPostB =
      ((∫ x : Fin N → ℂ, vecComplexGaussianPdf x xPostB vPostB *
          Real.log ((lam ^ N * vecComplexGaussianPdf x (fun _ ↦ ζ) ρ) /
            vecComplexGaussianPdf x xPostB vPostB)) -
        (P : ℝ) * Real.log (Real.pi * σeSq)) +
        gaussianSurrogateObj σeSq y F xPostB vPostB := by
  rw [bgApproxMmSurrogate_eq_approxMmSurrogate hlam0 hlam1 hρ hσ hv]
  exact approxMmSurrogate_eq_const_add_gaussianSurrogateObj hσ hv
    (fun x ↦ lam ^ N * vecComplexGaussianPdf x (fun _ ↦ ζ) ρ)
    (fun x ↦ mul_pos (pow_pos hlam0 N) (vecComplexGaussianPdf_pos x (fun _ ↦ ζ) hρ))
    y F xPostB (integrable_bgPrior_crossEntropy hlam0 hρ hv ζ xPostB)

/-- Monotone equivalence justifying the `\propto` sign in Appendix B Eq. (52) on the singular
Bernoulli-Gaussian mixture prior `bgPriorMeasure`: for any two sensing matrices `F1` and `F2`,
`bgApproxMmSurrogate` orders identically to `gaussianSurrogateObj`. -/
theorem bgApproxMmSurrogate_le_iff_gaussianSurrogateObj_le {P N : ℕ}
    {lam ρ σeSq vPostB : ℝ} (hlam0 : 0 < lam) (hlam1 : lam ≤ 1)
    (hρ : 0 < ρ) (hσ : 0 < σeSq) (hv : 0 < vPostB)
    (ζ : ℂ) (y : Fin P → ℂ) (F1 F2 : Matrix (Fin P) (Fin N) ℂ) (xPostB : Fin N → ℂ) :
    bgApproxMmSurrogate lam ζ ρ σeSq y F1 xPostB vPostB ≤
        bgApproxMmSurrogate lam ζ ρ σeSq y F2 xPostB vPostB ↔
      gaussianSurrogateObj σeSq y F1 xPostB vPostB ≤
        gaussianSurrogateObj σeSq y F2 xPostB vPostB := by
  rw [bgApproxMmSurrogate_eq_const_add_gaussianSurrogateObj hlam0 hlam1 hρ hσ hv ζ y F1 xPostB,
    bgApproxMmSurrogate_eq_const_add_gaussianSurrogateObj hlam0 hlam1 hρ hσ hv ζ y F2 xPostB]
  exact add_le_add_iff_left _

end Papers.arxiv_2304_04163
end
