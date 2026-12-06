module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Tianwei Hou and Anna Li,
"Performance Analysis of NOMA-RIS aided Integrated Navigation and Communication (INAC) Networks",
arXiv:2305.09328 (v1), https://arxiv.org/abs/2305.09328.
Original paper copyright (c) 2023 Tianwei Hou and Anna Li, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Probability.CentralLimitTheorem
public import TauCeti.Probability.Distributions.Gaussian.Cdf
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Probability.Independence.Integration

/-!
# Cascaded RIS Channel Statistics, Squared-Gain Law, and Error-Function Series

This module formalizes the cascaded RIS amplitude statistics, Central Limit Theorem approximation,
squared-gain probability density and cumulative distribution functions, and convergent
error-function and binomial power series for NOMA-RIS-aided INAC networks under standard Lean
axioms:

1. **Cascaded RIS amplitude sum and CLT**: exact mean `m₃ = ∑ l, β l * m₁ * m₂` and variance
   `v₃ = ∑ l, β l ^ 2 * (m₁ ^ 2 * v₂ + m₂ ^ 2 * v₁ + v₁ * v₂)` for independent envelope products,
   and weak convergence of `(√L)⁻¹ * (∑ l, β * X l * Y l - L * β * m₁ * m₂)` to
   `gaussianReal 0 (β ^ 2 * (m₁ ^ 2 * v₂ + m₂ ^ 2 * v₁ + v₁ * v₂))`.
2. **Effective channel gain distribution**: PDF `channelGainSqPdf` and CDF `channelGainSqCdf` of
   `X ^ 2` for `X ~ N(m₃, v₃)`, derivative relation `hasDerivAt_channelGainSqCdf`, definite
   integrals over `[0, b]` and `[a, b]`, exact Gaussian tail identities
   `measureReal_sq_le_of_hasLaw_gaussianReal` and `measureReal_sq_lt_of_hasLaw_gaussianReal`,
   strict monotonicity in `m₃` (`strictAntiOn_channelGainSqCdf_mean`), and small-threshold
   asymptotic `tendsto_channelGainSqCdf_div_sqrt_nhdsWithin_zero`.
3. **Error-function and outage power series**: everywhere-convergent Maclaurin series `hasSum_erf`
   and binomial-expanded series `hasSum_channelGainSqCdf` for `channelGainSqCdf`.

## Main declarations

- `Papers.arxiv_2305_09328.risEffectiveMean`,
  `Papers.arxiv_2305_09328.risEffectiveVar`,
  `Papers.arxiv_2305_09328.integral_risEffectiveAmplitude`,
  `Papers.arxiv_2305_09328.variance_risEffectiveAmplitude`,
  `Papers.arxiv_2305_09328.tendstoInDistribution_risEffectiveAmplitude`
- `Papers.arxiv_2305_09328.channelGainSqPdf`,
  `Papers.arxiv_2305_09328.channelGainSqCdf`,
  `Papers.arxiv_2305_09328.hasDerivAt_channelGainSqCdf`,
  `Papers.arxiv_2305_09328.integral_channelGainSqPdf_zero`,
  `Papers.arxiv_2305_09328.integral_channelGainSqPdf`,
  `Papers.arxiv_2305_09328.measureReal_sq_le_of_hasLaw_gaussianReal`,
  `Papers.arxiv_2305_09328.measureReal_sq_lt_of_hasLaw_gaussianReal`,
  `Papers.arxiv_2305_09328.strictAntiOn_channelGainSqCdf_mean`,
  `Papers.arxiv_2305_09328.tendsto_channelGainSqCdf_div_sqrt_nhdsWithin_zero`
- `Papers.arxiv_2305_09328.hasSum_erf`,
  `Papers.arxiv_2305_09328.outageSeriesTerm`,
  `Papers.arxiv_2305_09328.hasSum_channelGainSqCdf`

## Source correspondence

Formalizes `arXiv:2305.09328v1` (`NOMA_RIS_INAC_Arxiv.tex`):
- Section III-A, Lemma 1 (`NOMA_RIS_INAC_Arxiv.tex:328–345`), Eqs. (13)–(14)
  (`NOMA_RIS_INAC_Arxiv.tex:330–340`), and Remark 1 (`NOMA_RIS_INAC_Arxiv.tex:348–350`): effective
  channel gain PDF and CDF.
- Appendix A, Eqs. (A.7)–(A.8) and (A.9)–(A.13) (`NOMA_RIS_INAC_Arxiv.tex:988–1025`): CLT
  amplitude statistics, Jacobian transform, and CDF integration.
- Appendix C, Eqs. (C.1)–(C.3) (`NOMA_RIS_INAC_Arxiv.tex:1060–1084`): Maclaurin series of `erf`
  and binomial outage series.

## Formalization Notes

1. In Lemma 1 (`NOMA_RIS_INAC_Arxiv.tex:336`) and Appendix A Eq. (A.8)
   (`NOMA_RIS_INAC_Arxiv.tex:995`), `v₃` is written with `β_l` instead of `β_l ^ 2` (which coincide
   under the unit-amplitude specialization `β_l = 1` of Section II-B).
2. In Corollaries 1–4 (`NOMA_RIS_INAC_Arxiv.tex:412, 431, 679, 695`) and Appendix C Eq. (C.3)
   (`NOMA_RIS_INAC_Arxiv.tex:1076–1084`), the series prefactor is written `4 / √π` instead of
   `2 / √π` (see `README.md#formalization-notes`).
-/

public section

noncomputable section

open Complex MeasureTheory Filter ProbabilityTheory Real Set TauCeti.Probability
open scoped BigOperators Nat NNReal Topology

namespace Papers.arxiv_2305_09328

/-! ### Cascaded RIS Effective Amplitude Sum and CLT -/

/-- Mean `m₃ = ∑ l, β l * m₁ * m₂` of the co-phased cascaded RIS amplitude sum
`∑ l, β l * ‖h_{r,l}‖ * ‖g_{r,l}‖`. -/
def risEffectiveMean {L : ℕ} (β : Fin L → ℝ) (m₁ m₂ : ℝ) : ℝ :=
  ∑ l : Fin L, β l * m₁ * m₂

/-- Defining formula for `risEffectiveMean`. -/
theorem risEffectiveMean_def {L : ℕ} (β : Fin L → ℝ) (m₁ m₂ : ℝ) :
    risEffectiveMean β m₁ m₂ = ∑ l : Fin L, β l * m₁ * m₂ :=
  by rfl

/-- Uniform-amplitude specialization of `risEffectiveMean`: `m₃ = β * L * m₁ * m₂`. -/
@[simp]
theorem risEffectiveMean_const (L : ℕ) (β m₁ m₂ : ℝ) :
    risEffectiveMean (fun _ : Fin L => β) m₁ m₂ = β * L * m₁ * m₂ := by
  rw [risEffectiveMean_def]
  simp
  ring

/-- Variance `v₃ = ∑ l, β l ^ 2 * (m₁ ^ 2 * v₂ + m₂ ^ 2 * v₁ + v₁ * v₂)` of the co-phased
cascaded RIS amplitude sum under independent per-element Rician envelopes. -/
def risEffectiveVar {L : ℕ} (β : Fin L → ℝ) (m₁ m₂ v₁ v₂ : ℝ) : ℝ :=
  ∑ l : Fin L, β l ^ 2 * (m₁ ^ 2 * v₂ + m₂ ^ 2 * v₁ + v₁ * v₂)

/-- Defining formula for `risEffectiveVar`. -/
theorem risEffectiveVar_def {L : ℕ} (β : Fin L → ℝ) (m₁ m₂ v₁ v₂ : ℝ) :
    risEffectiveVar β m₁ m₂ v₁ v₂ =
      ∑ l : Fin L, β l ^ 2 * (m₁ ^ 2 * v₂ + m₂ ^ 2 * v₁ + v₁ * v₂) :=
  by rfl

/-- Uniform-amplitude specialization of `risEffectiveVar`:
`v₃ = β ^ 2 * L * (m₁ ^ 2 * v₂ + m₂ ^ 2 * v₁ + v₁ * v₂)`. -/
@[simp]
theorem risEffectiveVar_const (L : ℕ) (β m₁ m₂ v₁ v₂ : ℝ) :
    risEffectiveVar (fun _ : Fin L => β) m₁ m₂ v₁ v₂ =
      β ^ 2 * L * (m₁ ^ 2 * v₂ + m₂ ^ 2 * v₁ + v₁ * v₂) := by
  rw [risEffectiveVar_def]
  simp
  ring

/-- Exact expectation of the co-phased cascaded RIS amplitude sum `∑ l, β l * X l * Y l`
when `X l` and `Y l` are independent integrable random variables with means `m₁` and `m₂`. -/
theorem integral_risEffectiveAmplitude {L : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (β : Fin L → ℝ) {X Y : Fin L → Ω → ℝ} {m₁ m₂ : ℝ}
    (hXint : ∀ l, Integrable (X l) P) (hYint : ∀ l, Integrable (Y l) P)
    (hindep : ∀ l, IndepFun (X l) (Y l) P)
    (hXmean : ∀ l, ∫ ω, X l ω ∂P = m₁) (hYmean : ∀ l, ∫ ω, Y l ω ∂P = m₂) :
    ∫ ω, (∑ l : Fin L, β l * X l ω * Y l ω) ∂P = risEffectiveMean β m₁ m₂ := by
  have hint_term : ∀ l : Fin L, Integrable (fun ω => β l * X l ω * Y l ω) P := fun l => by
    have hmul : Integrable (fun ω => X l ω * Y l ω) P :=
      (hindep l).integrable_mul (hXint l) (hYint l)
    simpa [mul_assoc] using hmul.const_mul (β l)
  rw [integral_finsetSum Finset.univ (fun l _ => hint_term l), risEffectiveMean_def]
  refine Finset.sum_congr rfl fun l _ => ?_
  have hmul_int : ∫ ω, X l ω * Y l ω ∂P = (∫ ω, X l ω ∂P) * (∫ ω, Y l ω ∂P) :=
    (hindep l).integral_fun_mul_eq_mul_integral
      (hXint l).aestronglyMeasurable (hYint l).aestronglyMeasurable
  have hrewrite : (fun ω => β l * X l ω * Y l ω) = fun ω => β l * (X l ω * Y l ω) := by
    ext ω
    ring
  rw [hrewrite, integral_const_mul, hmul_int, hXmean l, hYmean l]
  ring

/-- Exact variance of the co-phased cascaded RIS amplitude sum `∑ l, β l * X l * Y l` when
`X l` and `Y l` are independent with means `m₁, m₂` and variances `v₁, v₂`, and the element
products `fun ω => X l ω * Y l ω` are pairwise independent across `l : Fin L`. -/
theorem variance_risEffectiveAmplitude {L : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (β : Fin L → ℝ) {X Y : Fin L → Ω → ℝ} {m₁ m₂ v₁ v₂ : ℝ}
    (hXLp : ∀ l, MemLp (X l) 2 P) (hYLp : ∀ l, MemLp (Y l) 2 P)
    (hindepXY : ∀ l, IndepFun (X l) (Y l) P)
    (hpair : Pairwise fun l₁ l₂ : Fin L =>
      IndepFun (fun ω => X l₁ ω * Y l₁ ω) (fun ω => X l₂ ω * Y l₂ ω) P)
    (hXmean : ∀ l, ∫ ω, X l ω ∂P = m₁) (hYmean : ∀ l, ∫ ω, Y l ω ∂P = m₂)
    (hXvar : ∀ l, variance (X l) P = v₁) (hYvar : ∀ l, variance (Y l) P = v₂) :
    variance (fun ω => ∑ l : Fin L, β l * X l ω * Y l ω) P =
      risEffectiveVar β m₁ m₂ v₁ v₂ := by
  have hZLp : ∀ l : Fin L, MemLp (fun ω => β l * X l ω * Y l ω) 2 P := by
    intro l
    have hX2 : Integrable (fun ω => X l ω ^ 2) P := (hXLp l).integrable_sq
    have hY2 : Integrable (fun ω => Y l ω ^ 2) P := (hYLp l).integrable_sq
    have hindep2 : IndepFun (fun ω => X l ω ^ 2) (fun ω => Y l ω ^ 2) P :=
      (hindepXY l).comp (by fun_prop : Measurable fun x : ℝ => x ^ 2)
        (by fun_prop : Measurable fun y : ℝ => y ^ 2)
    have hprod2 : Integrable (fun ω => (β l * X l ω * Y l ω) ^ 2) P := by
      have hmul2 := hindep2.integrable_mul hX2 hY2
      convert hmul2.const_mul (β l ^ 2) using 1
      ext ω
      simp only [Pi.mul_apply]
      ring
    exact (memLp_two_iff_integrable_sq
      ((aestronglyMeasurable_const.mul (hXLp l).aestronglyMeasurable).mul
        (hYLp l).aestronglyMeasurable)).2 hprod2
  have hpairZ : Pairwise fun l₁ l₂ : Fin L =>
      IndepFun (fun ω => β l₁ * X l₁ ω * Y l₁ ω) (fun ω => β l₂ * X l₂ ω * Y l₂ ω) P := by
    intro l₁ l₂ hne
    have h1 := (hpair hne).comp (by fun_prop : Measurable fun z : ℝ => β l₁ * z)
      (by fun_prop : Measurable fun z : ℝ => β l₂ * z)
    convert h1 using 1 <;> ext ω <;> simp only [Function.comp_apply] <;> ring
  have hsum : (fun ω => ∑ l : Fin L, β l * X l ω * Y l ω) =
      ∑ l : Fin L, fun ω => β l * X l ω * Y l ω := by
    ext ω
    simp
  rw [hsum, IndepFun.variance_sum (fun l _ => hZLp l) (fun l₁ _ l₂ _ hne => hpairZ hne)]
  rw [risEffectiveVar_def]
  refine Finset.sum_congr rfl fun l _ => ?_
  have hrewrite : (fun ω => β l * X l ω * Y l ω) = fun ω => β l * (X l ω * Y l ω) := by
    ext ω
    ring
  rw [hrewrite, variance_const_mul]
  congr 1
  have hindep2 : IndepFun (fun ω => X l ω ^ 2) (fun ω => Y l ω ^ 2) P :=
    (hindepXY l).comp (by fun_prop : Measurable fun x : ℝ => x ^ 2)
      (by fun_prop : Measurable fun y : ℝ => y ^ 2)
  have hprodLp : MemLp (fun ω => X l ω * Y l ω) 2 P := by
    have hX2 : Integrable (fun ω => X l ω ^ 2) P := (hXLp l).integrable_sq
    have hY2 : Integrable (fun ω => Y l ω ^ 2) P := (hYLp l).integrable_sq
    have hmul2 := hindep2.integrable_mul hX2 hY2
    refine (memLp_two_iff_integrable_sq
      ((hXLp l).aestronglyMeasurable.mul (hYLp l).aestronglyMeasurable)).2 ?_
    convert hmul2 using 1
    ext ω
    simp only [Pi.mul_apply]
    ring
  rw [variance_eq_sub hprodLp]
  have hmean_prod : ∫ ω, X l ω * Y l ω ∂P = m₁ * m₂ := by
    rw [(hindepXY l).integral_fun_mul_eq_mul_integral
      (hXLp l).aestronglyMeasurable (hYLp l).aestronglyMeasurable, hXmean l, hYmean l]
  have hXsq : ∫ ω, X l ω ^ 2 ∂P = v₁ + m₁ ^ 2 := by
    have h := variance_eq_sub (hXLp l)
    rw [hXvar l, hXmean l] at h
    simp only [Pi.pow_apply] at h ⊢
    linarith
  have hYsq : ∫ ω, Y l ω ^ 2 ∂P = v₂ + m₂ ^ 2 := by
    have h := variance_eq_sub (hYLp l)
    rw [hYvar l, hYmean l] at h
    simp only [Pi.pow_apply] at h ⊢
    linarith
  have hsq_prod : ∫ ω, (X l ω * Y l ω) ^ 2 ∂P = (v₁ + m₁ ^ 2) * (v₂ + m₂ ^ 2) := by
    have hpow : (fun ω => (X l ω * Y l ω) ^ 2) = fun ω => X l ω ^ 2 * Y l ω ^ 2 := by
      ext ω
      ring
    rw [hpow, hindep2.integral_fun_mul_eq_mul_integral
      (hXLp l).integrable_sq.aestronglyMeasurable (hYLp l).integrable_sq.aestronglyMeasurable,
      hXsq, hYsq]
  simp only [Pi.pow_apply]
  rw [hsq_prod, hmean_prod]
  ring

/-- Central Limit Theorem for the co-phased RIS cascaded amplitude sum: for i.i.d. element
amplitude products `Z l ω = β * X l ω * Y l ω` with mean `β * m₁ * m₂` and variance
`v₀ = β ^ 2 * (m₁ ^ 2 * v₂ + m₂ ^ 2 * v₁ + v₁ * v₂)`, the centered and `√L`-normalized sum
converges in distribution to `gaussianReal 0 v₀.toNNReal`. -/
theorem tendstoInDistribution_risEffectiveAmplitude {Ω Ω' : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω} {P' : Measure Ω'}
    [IsProbabilityMeasure P] [IsProbabilityMeasure P']
    (β : ℝ) {X Y : ℕ → Ω → ℝ} {W : Ω' → ℝ} {m₁ m₂ v₁ v₂ : ℝ}
    (hXLp : MemLp (X 0) 2 P) (hYLp : MemLp (Y 0) 2 P)
    (hindep0 : IndepFun (X 0) (Y 0) P)
    (hXmean0 : ∫ ω, X 0 ω ∂P = m₁) (hYmean0 : ∫ ω, Y 0 ω ∂P = m₂)
    (hXvar0 : variance (X 0) P = v₁) (hYvar0 : variance (Y 0) P = v₂)
    (hindepZ : iIndepFun (fun l ω => β * X l ω * Y l ω) P)
    (hidentZ : ∀ l : ℕ, IdentDistrib (fun ω => β * X l ω * Y l ω)
      (fun ω => β * X 0 ω * Y 0 ω) P P)
    (hW : HasLaw W (gaussianReal 0
      (β ^ 2 * (m₁ ^ 2 * v₂ + m₂ ^ 2 * v₁ + v₁ * v₂)).toNNReal) P') :
    TendstoInDistribution
      (fun (L : ℕ) ω =>
        (√L)⁻¹ * (∑ l ∈ Finset.range L, β * X l ω * Y l ω - L * (β * m₁ * m₂)))
      atTop W (fun _ => P) P' := by
  set Z : ℕ → Ω → ℝ := fun l ω => β * X l ω * Y l ω
  have hX2 : Integrable (fun ω => X 0 ω ^ 2) P := hXLp.integrable_sq
  have hY2 : Integrable (fun ω => Y 0 ω ^ 2) P := hYLp.integrable_sq
  have hindep2 : IndepFun (fun ω => X 0 ω ^ 2) (fun ω => Y 0 ω ^ 2) P :=
    hindep0.comp (by fun_prop : Measurable fun x : ℝ => x ^ 2)
      (by fun_prop : Measurable fun y : ℝ => y ^ 2)
  have hZ0Lp : MemLp (Z 0) 2 P := by
    have hmul2 := hindep2.integrable_mul hX2 hY2
    refine (memLp_two_iff_integrable_sq
      ((aestronglyMeasurable_const.mul hXLp.aestronglyMeasurable).mul
        hYLp.aestronglyMeasurable)).2 ?_
    convert hmul2.const_mul (β ^ 2) using 1
    ext ω
    simp only [Pi.mul_apply]
    ring
  have hZ0mean : P[Z 0] = β * m₁ * m₂ := by
    have hrew : Z 0 = fun ω => β * (X 0 ω * Y 0 ω) := funext fun ω => mul_assoc _ _ _
    rw [hrew, integral_const_mul,
      hindep0.integral_fun_mul_eq_mul_integral
        hXLp.aestronglyMeasurable hYLp.aestronglyMeasurable,
      hXmean0, hYmean0]
    ring
  have hZ0var : Var[Z 0; P] = β ^ 2 * (m₁ ^ 2 * v₂ + m₂ ^ 2 * v₁ + v₁ * v₂) := by
    have hrew : Z 0 = fun ω => β * (X 0 ω * Y 0 ω) := funext fun ω => mul_assoc _ _ _
    rw [hrew, variance_const_mul]
    congr 1
    have hprodLp : MemLp (fun ω => X 0 ω * Y 0 ω) 2 P := by
      refine (memLp_two_iff_integrable_sq
        (hXLp.aestronglyMeasurable.mul hYLp.aestronglyMeasurable)).2 ?_
      convert hindep2.integrable_mul hX2 hY2 using 1
      ext ω
      simp only [Pi.mul_apply]
      ring
    rw [variance_eq_sub hprodLp]
    have hXsq : ∫ ω, X 0 ω ^ 2 ∂P = v₁ + m₁ ^ 2 := by
      have h := variance_eq_sub hXLp
      rw [hXvar0, hXmean0] at h
      simp only [Pi.pow_apply] at h ⊢
      linarith
    have hYsq : ∫ ω, Y 0 ω ^ 2 ∂P = v₂ + m₂ ^ 2 := by
      have h := variance_eq_sub hYLp
      rw [hYvar0, hYmean0] at h
      simp only [Pi.pow_apply] at h ⊢
      linarith
    have hsq_prod : ∫ ω, (X 0 ω * Y 0 ω) ^ 2 ∂P = (v₁ + m₁ ^ 2) * (v₂ + m₂ ^ 2) := by
      have hpow : (fun ω => (X 0 ω * Y 0 ω) ^ 2) = fun ω => X 0 ω ^ 2 * Y 0 ω ^ 2 := by
        ext ω
        ring
      rw [hpow,
        hindep2.integral_fun_mul_eq_mul_integral
          hX2.aestronglyMeasurable hY2.aestronglyMeasurable,
        hXsq, hYsq]
    simp only [Pi.pow_apply]
    rw [hsq_prod,
      hindep0.integral_fun_mul_eq_mul_integral
        hXLp.aestronglyMeasurable hYLp.aestronglyMeasurable,
      hXmean0, hYmean0]
    ring
  have hW' : HasLaw W (gaussianReal 0 Var[Z 0; P].toNNReal) P' := by
    rwa [hZ0var]
  have hclt := tendstoInDistribution_inv_sqrt_mul_sum_sub hW' hZ0Lp hindepZ hidentZ
  simpa only [Z, hZ0mean] using hclt

/-! ### Effective Squared Channel Gain PDF and CDF -/

/-- Probability density function of the squared channel gain `|h̃| ^ 2` under the Gaussian
approximation `|h̃| ~ N(m₃, v₃)`:
`f(x) = (1 / (2 * √(2 * π * v₃ * x))) * (exp (-((√x + m₃) ^ 2 / (2 * v₃))) +
exp (-((√x - m₃) ^ 2 / (2 * v₃))))` for `x > 0`, and `0` for `x ≤ 0`. -/
def channelGainSqPdf (m₃ v₃ x : ℝ) : ℝ :=
  if 0 < x then
    (1 / (2 * √(2 * Real.pi * v₃ * x))) *
      (Real.exp (-((√x + m₃) ^ 2 / (2 * v₃))) + Real.exp (-((√x - m₃) ^ 2 / (2 * v₃))))
  else 0

/-- Defining formula for `channelGainSqPdf`. -/
theorem channelGainSqPdf_def (m₃ v₃ x : ℝ) :
    channelGainSqPdf m₃ v₃ x =
      if 0 < x then
        (1 / (2 * √(2 * Real.pi * v₃ * x))) *
          (Real.exp (-((√x + m₃) ^ 2 / (2 * v₃))) + Real.exp (-((√x - m₃) ^ 2 / (2 * v₃))))
      else 0 :=
  by rfl

/-- `channelGainSqPdf` vanishes on `x ≤ 0`. -/
theorem channelGainSqPdf_of_nonpos {m₃ v₃ x : ℝ} (hx : x ≤ 0) :
    channelGainSqPdf m₃ v₃ x = 0 := by
  rw [channelGainSqPdf_def]
  simp [not_lt.mpr hx]

/-- `channelGainSqPdf` is nonnegative everywhere. -/
theorem channelGainSqPdf_nonneg (m₃ v₃ x : ℝ) : 0 ≤ channelGainSqPdf m₃ v₃ x := by
  rw [channelGainSqPdf_def]
  split_ifs
  · positivity
  · exact le_rfl

/-- Relation between `channelGainSqPdf` and the folded Gaussian density
`(gaussianPDFReal m₃ v₃.toNNReal (√x) + gaussianPDFReal m₃ v₃.toNNReal (-√x)) / (2 * √x)`
for `x > 0` and `v₃ > 0`. -/
theorem channelGainSqPdf_eq_gaussianPDFReal {m₃ v₃ x : ℝ} (hv : 0 < v₃) (hx : 0 < x) :
    channelGainSqPdf m₃ v₃ x =
      (gaussianPDFReal m₃ v₃.toNNReal (√x) + gaussianPDFReal m₃ v₃.toNNReal (-√x)) / (2 * √x) := by
  rw [channelGainSqPdf_def]
  simp only [hx, ↓reduceIte]
  rw [gaussianPDFReal, gaussianPDFReal, Real.coe_toNNReal v₃ hv.le]
  have hsqrt : √(2 * Real.pi * v₃ * x) = √(2 * Real.pi * v₃) * √x :=
    Real.sqrt_mul (by positivity) x
  have hsq1 : (-√x - m₃) ^ 2 = (√x + m₃) ^ 2 := by ring
  rw [hsqrt, hsq1]
  have hne1 : √(2 * Real.pi * v₃) ≠ 0 := by positivity
  have hne2 : √x ≠ 0 := by positivity
  field_simp
  ring

/-- Cumulative distribution function of the squared channel gain `|h̃| ^ 2` under
`|h̃| ~ N(m₃, v₃)`:
`F(x) = (1 / 2) * (erf ((√x + m₃) / √(2 * v₃)) - erf ((m₃ - √x) / √(2 * v₃)))`. -/
def channelGainSqCdf (m₃ v₃ x : ℝ) : ℝ :=
  (1 / 2) *
    (TauCeti.Real.erf ((√x + m₃) / √(2 * v₃)) - TauCeti.Real.erf ((m₃ - √x) / √(2 * v₃)))

/-- Defining formula for `channelGainSqCdf`. -/
theorem channelGainSqCdf_def (m₃ v₃ x : ℝ) :
    channelGainSqCdf m₃ v₃ x =
      (1 / 2) *
        (TauCeti.Real.erf ((√x + m₃) / √(2 * v₃)) - TauCeti.Real.erf ((m₃ - √x) / √(2 * v₃))) :=
  by rfl

/-- `channelGainSqCdf` vanishes for all `x ≤ 0`. -/
theorem channelGainSqCdf_nonpos {m₃ v₃ x : ℝ} (hx : x ≤ 0) :
    channelGainSqCdf m₃ v₃ x = 0 := by
  rw [channelGainSqCdf_def, Real.sqrt_eq_zero_of_nonpos hx, zero_add, sub_zero, sub_self, mul_zero]

/-- Continuity of `channelGainSqCdf m₃ v₃` on all of `ℝ`. -/
@[fun_prop]
theorem continuous_channelGainSqCdf (m₃ v₃ : ℝ) : Continuous (channelGainSqCdf m₃ v₃) := by
  rw [funext (channelGainSqCdf_def m₃ v₃)]
  fun_prop

/-- Derivative of `channelGainSqCdf` on `(0, ∞)` equals `channelGainSqPdf`. -/
theorem hasDerivAt_channelGainSqCdf (m₃ : ℝ) {v₃ : ℝ} (hv : 0 < v₃) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (channelGainSqCdf m₃ v₃) (channelGainSqPdf m₃ v₃ x) x := by
  have hsqrt : HasDerivAt Real.sqrt (1 / (2 * √x)) x := Real.hasDerivAt_sqrt hx.ne'
  set c : ℝ := √(2 * v₃)
  have hc : 0 < c := Real.sqrt_pos.2 (by positivity)
  have h1 : HasDerivAt (fun t => (√t + m₃) / c) ((1 / (2 * √x)) / c) x :=
    (hsqrt.add_const m₃).div_const c
  have h2 : HasDerivAt (fun t => (m₃ - √t) / c) ((-(1 / (2 * √x))) / c) x :=
    (hsqrt.const_sub m₃).div_const c
  have herf1 := (TauCeti.Real.hasDerivAt_erf ((√x + m₃) / c)).comp x h1
  have herf2 := (TauCeti.Real.hasDerivAt_erf ((m₃ - √x) / c)).comp x h2
  have hsub := (herf1.sub herf2).const_mul (1 / 2)
  refine hsub.congr_deriv ?_
  rw [channelGainSqPdf_def]
  simp only [hx, ↓reduceIte]
  have hc2 : c ^ 2 = 2 * v₃ := Real.sq_sqrt (by positivity)
  have hcsqrt : c * √Real.pi * √x = √(2 * Real.pi * v₃ * x) := by
    dsimp only [c]
    rw [← Real.sqrt_mul (by positivity), ← Real.sqrt_mul (by positivity)]
    congr 1
    ring
  have hexp1 : -((√x + m₃) / c) ^ 2 = -((√x + m₃) ^ 2 / (2 * v₃)) := by
    rw [div_pow, hc2]
  have hexp2 : -((m₃ - √x) / c) ^ 2 = -((√x - m₃) ^ 2 / (2 * v₃)) := by
    rw [div_pow, hc2]
    ring
  rw [hexp1, hexp2, ← hcsqrt]
  have hne_c : c ≠ 0 := hc.ne'
  have hne_pi : √Real.pi ≠ 0 := by positivity
  have hne_x : √x ≠ 0 := by positivity
  field_simp
  ring

/-- Exact Gaussian squared-variable tail probability (closed interval): for any random variable
`X` with `HasLaw X (gaussianReal m₃ v₃.toNNReal) P` (`0 < v₃`) and any `ω : ℝ`,
`P.real {a | X a ^ 2 ≤ ω} = channelGainSqCdf m₃ v₃ ω`. -/
theorem measureReal_sq_le_of_hasLaw_gaussianReal {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Ω → ℝ} (m₃ : ℝ) {v₃ : ℝ} (hv : 0 < v₃)
    (hX : HasLaw X (gaussianReal m₃ v₃.toNNReal) P) (ω : ℝ) :
    P.real {a | X a ^ 2 ≤ ω} = channelGainSqCdf m₃ v₃ ω := by
  by_cases hω : ω < 0
  · have hemp : {a | X a ^ 2 ≤ ω} = ∅ := by
      ext a
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
      exact lt_of_lt_of_le hω (sq_nonneg (X a))
    rw [hemp, measureReal_empty, channelGainSqCdf_nonpos hω.le]
  · push Not at hω
    have hset : {a | X a ^ 2 ≤ ω} = X ⁻¹' Set.Icc (-√ω) √ω := by
      ext a
      simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_Icc]
      have hsq : X a ^ 2 ≤ √ω ^ 2 ↔ |X a| ≤ √ω :=
        sq_le_sq.trans (by rw [abs_of_nonneg (Real.sqrt_nonneg ω)])
      rw [Real.sq_sqrt hω] at hsq
      exact hsq.trans abs_le
    have hv_nn : v₃.toNNReal ≠ 0 := (Real.toNNReal_pos.2 hv).ne'
    have hcoe : (v₃.toNNReal : ℝ) = v₃ := Real.coe_toNNReal v₃ hv.le
    rw [hset, measureReal_def,
      ← Measure.map_apply_of_aemeasurable hX.aemeasurable measurableSet_Icc,
      hX.map_eq, ← measureReal_def]
    rw [measureReal_gaussianReal_eq_cdf_zero_one m₃ hv_nn
      (by linarith [Real.sqrt_nonneg ω]) Set.Ioo_subset_Icc_self Subset.rfl]
    rw [cdf_gaussianReal_zero_one, cdf_gaussianReal_zero_one, hcoe, channelGainSqCdf_def]
    have h1 : (√ω - m₃) / √v₃ / √2 = -((m₃ - √ω) / √(2 * v₃)) := by
      rw [div_div, Real.sqrt_mul zero_le_two, mul_comm √2 √v₃]
      ring
    have h2 : (-√ω - m₃) / √v₃ / √2 = -((√ω + m₃) / √(2 * v₃)) := by
      rw [div_div, Real.sqrt_mul zero_le_two, mul_comm √2 √v₃]
      ring
    rw [h1, h2, TauCeti.Real.erf_neg, TauCeti.Real.erf_neg]
    ring

/-- Exact Gaussian squared-variable tail probability (strict inequality): for any random variable
`X` with `HasLaw X (gaussianReal m₃ v₃.toNNReal) P` (`0 < v₃`) and any `ω : ℝ`,
`P.real {a | X a ^ 2 < ω} = channelGainSqCdf m₃ v₃ ω`. -/
theorem measureReal_sq_lt_of_hasLaw_gaussianReal {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Ω → ℝ} (m₃ : ℝ) {v₃ : ℝ} (hv : 0 < v₃)
    (hX : HasLaw X (gaussianReal m₃ v₃.toNNReal) P) (ω : ℝ) :
    P.real {a | X a ^ 2 < ω} = channelGainSqCdf m₃ v₃ ω := by
  by_cases hω : ω ≤ 0
  · have hemp : {a | X a ^ 2 < ω} = ∅ := by
      ext a
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt]
      exact le_trans hω (sq_nonneg (X a))
    rw [hemp, measureReal_empty, channelGainSqCdf_nonpos hω]
  · push Not at hω
    have hset : {a | X a ^ 2 < ω} = X ⁻¹' Set.Ioo (-√ω) √ω := by
      ext a
      simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_Ioo]
      have hsq : X a ^ 2 < √ω ^ 2 ↔ |X a| < √ω :=
        sq_lt_sq.trans (by rw [abs_of_nonneg (Real.sqrt_nonneg ω)])
      rw [Real.sq_sqrt hω.le] at hsq
      exact hsq.trans abs_lt
    have hv_nn : v₃.toNNReal ≠ 0 := (Real.toNNReal_pos.2 hv).ne'
    have hcoe : (v₃.toNNReal : ℝ) = v₃ := Real.coe_toNNReal v₃ hv.le
    rw [hset, measureReal_def,
      ← Measure.map_apply_of_aemeasurable hX.aemeasurable measurableSet_Ioo,
      hX.map_eq, ← measureReal_def]
    rw [measureReal_gaussianReal_eq_cdf_zero_one m₃ hv_nn
      (by linarith [Real.sqrt_nonneg ω]) Subset.rfl Set.Ioo_subset_Icc_self]
    rw [cdf_gaussianReal_zero_one, cdf_gaussianReal_zero_one, hcoe, channelGainSqCdf_def]
    have h1 : (√ω - m₃) / √v₃ / √2 = -((m₃ - √ω) / √(2 * v₃)) := by
      rw [div_div, Real.sqrt_mul zero_le_two, mul_comm √2 √v₃]
      ring
    have h2 : (-√ω - m₃) / √v₃ / √2 = -((√ω + m₃) / √(2 * v₃)) := by
      rw [div_div, Real.sqrt_mul zero_le_two, mul_comm √2 √v₃]
      ring
    rw [h1, h2, TauCeti.Real.erf_neg, TauCeti.Real.erf_neg]
    ring

private lemma intervalIntegrable_channelGainSqPdf (m₃ : ℝ) {v₃ : ℝ} (hv : 0 < v₃)
    {b : ℝ} (hb : 0 ≤ b) :
    IntervalIntegrable (channelGainSqPdf m₃ v₃) volume 0 b := by
  rcases eq_or_lt_of_le hb with rfl | hb_pos
  · exact IntervalIntegrable.refl (a := 0)
  have hrpow : IntervalIntegrable (fun t : ℝ => (1 / √(2 * Real.pi * v₃)) * t ^ (-1 / 2 : ℝ))
      volume 0 b :=
    (intervalIntegral.intervalIntegrable_rpow' (by norm_num : (-1 : ℝ) < -1 / 2)).const_mul _
  have hmeas : AEStronglyMeasurable (channelGainSqPdf m₃ v₃)
      (volume.restrict (Set.uIoc 0 b)) := by
    have hm : Measurable (channelGainSqPdf m₃ v₃) := by
      rw [funext (channelGainSqPdf_def m₃ v₃)]
      exact Measurable.ite measurableSet_Ioi (by fun_prop) measurable_const
    exact hm.aestronglyMeasurable
  refine hrpow.mono_fun hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_uIoc] with t ht
  rw [Set.uIoc_of_le hb_pos.le] at ht
  have ht_pos : 0 < t := ht.1
  rw [Real.norm_eq_abs, abs_of_nonneg (channelGainSqPdf_nonneg m₃ v₃ t),
    Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  rw [channelGainSqPdf_def]
  simp only [ht_pos, ↓reduceIte]
  have hexp1 : Real.exp (-((√t + m₃) ^ 2 / (2 * v₃))) ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
  have hexp2 : Real.exp (-((√t - m₃) ^ 2 / (2 * v₃))) ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
  have hsqrt : √(2 * Real.pi * v₃ * t) = √(2 * Real.pi * v₃) * √t :=
    Real.sqrt_mul (by positivity) t
  have hrpow_t : t ^ (-1 / 2 : ℝ) = (√t)⁻¹ := by
    rw [show (-1 / 2 : ℝ) = -(1 / 2) by norm_num, Real.rpow_neg ht_pos.le,
      ← Real.sqrt_eq_rpow]
  rw [hsqrt, hrpow_t]
  have hsum2 : Real.exp (-((√t + m₃) ^ 2 / (2 * v₃))) +
      Real.exp (-((√t - m₃) ^ 2 / (2 * v₃))) ≤ 2 := by
    linarith
  calc (1 / (2 * (√(2 * Real.pi * v₃) * √t))) *
        (Real.exp (-((√t + m₃) ^ 2 / (2 * v₃))) + Real.exp (-((√t - m₃) ^ 2 / (2 * v₃))))
      ≤ (1 / (2 * (√(2 * Real.pi * v₃) * √t))) * 2 := by gcongr
    _ = (1 / √(2 * Real.pi * v₃)) * (√t)⁻¹ := by
        have h1 : √(2 * Real.pi * v₃) ≠ 0 := by positivity
        have h2 : √t ≠ 0 := by positivity
        field_simp

/-- Definite integral of `channelGainSqPdf` over `[0, b]` equals `channelGainSqCdf m₃ v₃ b`
for all `b ≥ 0` and `v₃ > 0`. -/
theorem integral_channelGainSqPdf_zero (m₃ : ℝ) {v₃ : ℝ} (hv : 0 < v₃) {b : ℝ} (hb : 0 ≤ b) :
    (∫ t in (0 : ℝ)..b, channelGainSqPdf m₃ v₃ t) = channelGainSqCdf m₃ v₃ b := by
  rcases eq_or_lt_of_le hb with rfl | hb_pos
  · simp [channelGainSqCdf_nonpos le_rfl]
  have hint := intervalIntegrable_channelGainSqPdf m₃ hv hb
  have ha : Tendsto (channelGainSqCdf m₃ v₃) (𝓝[>] 0) (𝓝 (channelGainSqCdf m₃ v₃ 0)) :=
    (continuous_channelGainSqCdf m₃ v₃).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hb_t : Tendsto (channelGainSqCdf m₃ v₃) (𝓝[<] b) (𝓝 (channelGainSqCdf m₃ v₃ b)) :=
    (continuous_channelGainSqCdf m₃ v₃).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto hb_pos
    (fun x hx => hasDerivAt_channelGainSqCdf m₃ hv hx.1) hint ha hb_t
  rw [channelGainSqCdf_nonpos le_rfl, sub_zero] at hftc
  exact hftc

/-- Definite integral of `channelGainSqPdf` over `[a, b]` equals
`channelGainSqCdf m₃ v₃ b - channelGainSqCdf m₃ v₃ a` for `0 ≤ a ≤ b` and `v₃ > 0`. -/
theorem integral_channelGainSqPdf (m₃ : ℝ) {v₃ : ℝ} (hv : 0 < v₃) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) :
    (∫ t in a..b, channelGainSqPdf m₃ v₃ t) =
      channelGainSqCdf m₃ v₃ b - channelGainSqCdf m₃ v₃ a := by
  have hb : 0 ≤ b := ha.trans hab
  have h0b := integral_channelGainSqPdf_zero m₃ hv hb
  have h0a := integral_channelGainSqPdf_zero m₃ hv ha
  have hint_0b := intervalIntegrable_channelGainSqPdf m₃ hv hb
  have hint_0a := intervalIntegrable_channelGainSqPdf m₃ hv ha
  have hint_ab : IntervalIntegrable (channelGainSqPdf m₃ v₃) volume a b := by
    refine hint_0b.mono_set ?_
    rw [Set.uIcc_of_le hb, Set.uIcc_of_le hab]
    exact Set.Icc_subset_Icc_left ha
  have hadd := intervalIntegral.integral_add_adjacent_intervals hint_0a hint_ab
  linarith

/-! ### Convergent Power Series for `erf` and Outage Probability -/

private lemma hasSum_real_exp (x : ℝ) :
    HasSum (fun m : ℕ => x ^ m / (m ! : ℝ)) (Real.exp x) := by
  rw [Real.exp_eq_exp_ℝ]
  refine (NormedSpace.expSeries_hasSum_exp (𝕂 := ℝ) x).congr_fun fun m => ?_
  simp [NormedSpace.expSeries, div_eq_mul_inv, mul_comm]

/-- Everywhere-convergent Maclaurin series of the Gauss error function:
`erf z = (2 / √π) * ∑' n, (-1) ^ n * z ^ (2 * n + 1) / (n! * (2 * n + 1))`. -/
theorem hasSum_erf (z : ℝ) :
    HasSum (fun n : ℕ => (2 / √Real.pi) * ((-1 : ℝ) ^ n * z ^ (2 * n + 1) / (n ! * (2 * n + 1))))
      (TauCeti.Real.erf z) := by
  set R : ℝ := |z| + 1
  have hu : Summable fun n : ℕ => R ^ (2 * n) / (n ! : ℝ) := by
    have h := Real.summable_pow_div_factorial (R ^ 2)
    refine h.congr fun n => ?_
    rw [← pow_mul, mul_comm 2 n]
  have hderiv : ∀ y ∈ Set.Ioo (-R) R,
      HasDerivAt (fun x : ℝ => ∑' n : ℕ, (-1 : ℝ) ^ n * x ^ (2 * n + 1) / (n ! * (2 * n + 1)))
        (∑' n : ℕ, (-1 : ℝ) ^ n * y ^ (2 * n) / (n ! : ℝ)) y := by
    intro y hy
    refine hasDerivAt_tsum_of_isPreconnected (y₀ := 0) (y := y) hu isOpen_Ioo
      isPreconnected_Ioo (t := Set.Ioo (-R) R)
      (g := fun n x => (-1 : ℝ) ^ n * x ^ (2 * n + 1) / (n ! * (2 * n + 1)))
      (g' := fun n x => (-1 : ℝ) ^ n * x ^ (2 * n) / (n ! : ℝ))
      (fun n x _ => ?_) (fun n w hw => ?_)
      ⟨by linarith [abs_nonneg z], by linarith [abs_nonneg z]⟩
      (by simp) hy
    · have hd := (hasDerivAt_pow (2 * n + 1) x).const_mul ((-1 : ℝ) ^ n)
      have hd2 := hd.div_const ((n ! : ℝ) * (2 * n + 1))
      refine hd2.congr_deriv ?_
      have hne : (2 * (n : ℝ) + 1) ≠ 0 := by positivity
      have hfac : (n ! : ℝ) ≠ 0 := by positivity
      simp only [add_tsub_cancel_right]
      push_cast
      field_simp
    · have hw' : |w| ≤ R := (abs_lt.2 hw).le
      rw [Real.norm_eq_abs, abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
        abs_pow, Nat.abs_cast]
      exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg w) hw' (2 * n)) (by positivity)
  have hexp_sum : ∀ y : ℝ, (∑' n : ℕ, (-1 : ℝ) ^ n * y ^ (2 * n) / (n ! : ℝ)) =
      Real.exp (-y ^ 2) := by
    intro y
    have h := (hasSum_real_exp (-y ^ 2)).tsum_eq
    rw [← h]
    refine tsum_congr fun n => ?_
    rw [neg_pow (y ^ 2) n, ← pow_mul, mul_comm 2 n]
  set g : ℝ → ℝ := fun x =>
    (2 / √Real.pi) * ∑' n : ℕ, (-1 : ℝ) ^ n * x ^ (2 * n + 1) / (n ! * (2 * n + 1))
  have hg_deriv : ∀ y ∈ Set.Ioo (-R) R, HasDerivAt g (2 / √Real.pi * Real.exp (-y ^ 2)) y := by
    intro y hy
    have h := (hderiv y hy).const_mul (2 / √Real.pi)
    rwa [hexp_sum y] at h
  have hdiff_deriv : ∀ y ∈ Set.Ioo (-R) R,
      deriv (fun x => g x - TauCeti.Real.erf x) y = 0 := by
    intro y hy
    have hd : HasDerivAt (fun x => g x - TauCeti.Real.erf x)
        (2 / √Real.pi * Real.exp (-y ^ 2) - 2 / √Real.pi * Real.exp (-y ^ 2)) y :=
      (hg_deriv y hy).sub (TauCeti.Real.hasDerivAt_erf y)
    rw [sub_self] at hd
    exact hd.deriv
  have hz_mem : z ∈ Set.Ioo (-R) R :=
    ⟨by linarith [neg_abs_le z], by linarith [le_abs_self z]⟩
  have h0_mem : (0 : ℝ) ∈ Set.Ioo (-R) R :=
    ⟨by linarith [abs_nonneg z], by linarith [abs_nonneg z]⟩
  have hdiff_on : DifferentiableOn ℝ (fun x => g x - TauCeti.Real.erf x) (Set.Ioo (-R) R) :=
    fun y hy => ((hg_deriv y hy).sub
      (TauCeti.Real.hasDerivAt_erf y)).differentiableAt.differentiableWithinAt
  have hconst := isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo hdiff_on hdiff_deriv
    hz_mem h0_mem
  have hg0 : g 0 = 0 := by
    dsimp only [g]
    simp
  rw [hg0, TauCeti.Real.erf_zero, sub_zero, sub_eq_zero] at hconst
  have hsumm : Summable fun n : ℕ =>
      (2 / √Real.pi) * ((-1 : ℝ) ^ n * z ^ (2 * n + 1) / (n ! * (2 * n + 1))) := by
    refine Summable.of_norm_bounded (hu.mul_left (2 / √Real.pi * R)) fun n => ?_
    have hzR : |z| ≤ R := by linarith [le_abs_self z]
    have h2n1 : (1 : ℝ) ≤ 2 * n + 1 := by linarith [n.cast_nonneg (α := ℝ)]
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 / √Real.pi),
      abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_pow,
      abs_of_pos (by positivity : (0 : ℝ) < n ! * (2 * n + 1))]
    calc (2 / √Real.pi) * (|z| ^ (2 * n + 1) / (n ! * (2 * n + 1)))
        ≤ (2 / √Real.pi) * (R ^ (2 * n + 1) / (n ! * 1)) := by gcongr
      _ = (2 / √Real.pi * R) * (R ^ (2 * n) / (n ! : ℝ)) := by
          rw [pow_succ']
          ring
  rw [← hconst]
  simpa only [g, tsum_mul_left] using hsumm.hasSum

/-- Binomial-expanded `n`-th series term of the squared channel gain CDF with exact leading
prefactor `2 / √π`. -/
def outageSeriesTerm (m₃ v₃ ω : ℝ) (n : ℕ) : ℝ :=
  (2 / √Real.pi) *
    ((-1 : ℝ) ^ n / ((n ! : ℝ) * (2 * n + 1) * (2 * v₃) ^ (((2 * n + 1 : ℕ) : ℝ) / 2))) *
    ∑ k ∈ Finset.range (n + 1),
      (Nat.choose (2 * n + 1) (2 * k + 1) : ℝ) * m₃ ^ (2 * n - 2 * k) *
        ω ^ (((2 * k + 1 : ℕ) : ℝ) / 2)

/-- Defining formula for `outageSeriesTerm`. -/
theorem outageSeriesTerm_def (m₃ v₃ ω : ℝ) (n : ℕ) :
    outageSeriesTerm m₃ v₃ ω n =
      (2 / √Real.pi) *
        ((-1 : ℝ) ^ n / ((n ! : ℝ) * (2 * n + 1) * (2 * v₃) ^ (((2 * n + 1 : ℕ) : ℝ) / 2))) *
        ∑ k ∈ Finset.range (n + 1),
          (Nat.choose (2 * n + 1) (2 * k + 1) : ℝ) * m₃ ^ (2 * n - 2 * k) *
            ω ^ (((2 * k + 1 : ℕ) : ℝ) / 2) :=
  by rfl

private lemma odd_binomial_diff (a b : ℝ) (n : ℕ) :
    (a + b) ^ (2 * n + 1) - (a - b) ^ (2 * n + 1) =
      2 * ∑ k ∈ Finset.range (n + 1),
        (Nat.choose (2 * n + 1) (2 * k + 1) : ℝ) * a ^ (2 * n - 2 * k) * b ^ (2 * k + 1) := by
  rw [add_pow a b (2 * n + 1), sub_eq_add_neg a b, add_pow a (-b) (2 * n + 1),
    ← Finset.sum_sub_distrib]
  have hsum : ∑ i ∈ Finset.range (2 * n + 1 + 1),
      (a ^ i * b ^ (2 * n + 1 - i) * (Nat.choose (2 * n + 1) i : ℝ) -
        a ^ i * (-b) ^ (2 * n + 1 - i) * (Nat.choose (2 * n + 1) i : ℝ)) =
      ∑ i ∈ Finset.range (2 * n + 2),
        (Nat.choose (2 * n + 1) i : ℝ) * a ^ (2 * n + 1 - i) * b ^ i * (1 - (-1 : ℝ) ^ i) := by
    rw [← Finset.sum_flip]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi_le : i ≤ 2 * n + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [Nat.sub_sub_self hi_le, Nat.choose_symm hi_le, neg_pow b i]
    ring
  rw [hsum]
  suffices hgen : ∀ (m : ℕ) (f : ℕ → ℝ), (∀ k, f (2 * k) = 0) →
      ∑ i ∈ Finset.range (2 * m + 2), f i = ∑ k ∈ Finset.range (m + 1), f (2 * k + 1) by
    rw [hgen n (fun i =>
      (Nat.choose (2 * n + 1) i : ℝ) * a ^ (2 * n + 1 - i) * b ^ i * (1 - (-1 : ℝ) ^ i)) ?_]
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hodd : (-1 : ℝ) ^ (2 * k + 1) = -1 := by rw [pow_add, pow_mul]; norm_num
      rw [hodd, show 2 * n + 1 - (2 * k + 1) = 2 * n - 2 * k by omega]
      ring
    · intro k
      have heven : (-1 : ℝ) ^ (2 * k) = 1 := by rw [pow_mul]; norm_num
      rw [heven, sub_self, mul_zero]
  intro m f hf0
  induction m with
  | zero =>
    simp [Finset.sum_range_succ, hf0 0]
  | succ m ihm =>
    calc ∑ i ∈ Finset.range (2 * (m + 1) + 2), f i
        = ∑ i ∈ Finset.range (2 * m + 2), f i + f (2 * m + 2) + f (2 * m + 3) := by
          rw [show 2 * (m + 1) + 2 = (2 * m + 2) + 1 + 1 by ring,
            Finset.sum_range_succ, Finset.sum_range_succ]
      _ = ∑ k ∈ Finset.range (m + 1), f (2 * k + 1) + 0 + f (2 * (m + 1) + 1) := by
          rw [ihm, show 2 * m + 2 = 2 * (m + 1) by ring, hf0 (m + 1),
            show 2 * m + 3 = 2 * (m + 1) + 1 by ring]
      _ = ∑ k ∈ Finset.range ((m + 1) + 1), f (2 * k + 1) := by
          rw [add_zero]
          conv_rhs => rw [Finset.sum_range_succ]

/-- Convergent power-series representation of `channelGainSqCdf`:
for `m₃ : ℝ`, `v₃ > 0`, and `ω ≥ 0`,
`HasSum (outageSeriesTerm m₃ v₃ ω) (channelGainSqCdf m₃ v₃ ω)`. -/
theorem hasSum_channelGainSqCdf (m₃ : ℝ) {v₃ : ℝ} (hv : 0 < v₃) {ω : ℝ} (hω : 0 ≤ ω) :
    HasSum (outageSeriesTerm m₃ v₃ ω) (channelGainSqCdf m₃ v₃ ω) := by
  have hs1 := hasSum_erf ((√ω + m₃) / √(2 * v₃))
  have hs2 := hasSum_erf ((m₃ - √ω) / √(2 * v₃))
  have hdiff := (hs1.sub hs2).mul_left (1 / 2)
  rw [← channelGainSqCdf_def] at hdiff
  refine hdiff.congr_fun fun n => ?_
  rw [outageSeriesTerm_def]
  have hdiv : ((√ω + m₃) / √(2 * v₃)) ^ (2 * n + 1) - ((m₃ - √ω) / √(2 * v₃)) ^ (2 * n + 1) =
      ((m₃ + √ω) ^ (2 * n + 1) - (m₃ - √ω) ^ (2 * n + 1)) /
        (√(2 * v₃)) ^ (2 * n + 1) := by
    rw [div_pow, div_pow, ← sub_div, add_comm √ω m₃]
  have hpow_v : (√(2 * v₃)) ^ (2 * n + 1) = (2 * v₃) ^ (((2 * n + 1 : ℕ) : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast ((2 * v₃) ^ (1 / 2 : ℝ)) (2 * n + 1),
      ← Real.rpow_mul (by positivity), one_div_mul_eq_div]
  have hodd := odd_binomial_diff m₃ √ω n
  have hpow_w : ∀ k : ℕ, (√ω) ^ (2 * k + 1) = ω ^ (((2 * k + 1 : ℕ) : ℝ) / 2) := fun k => by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast (ω ^ (1 / 2 : ℝ)) (2 * k + 1),
      ← Real.rpow_mul hω, one_div_mul_eq_div]
  have hstep :
      (1 / 2 : ℝ) *
        ((2 / √Real.pi) * ((-1 : ℝ) ^ n * ((√ω + m₃) / √(2 * v₃)) ^ (2 * n + 1) /
          ((n ! : ℝ) * (2 * n + 1))) -
         (2 / √Real.pi) * ((-1 : ℝ) ^ n * ((m₃ - √ω) / √(2 * v₃)) ^ (2 * n + 1) /
          ((n ! : ℝ) * (2 * n + 1)))) =
      (1 / √Real.pi) * ((-1 : ℝ) ^ n / ((n ! : ℝ) * (2 * n + 1))) *
        (((√ω + m₃) / √(2 * v₃)) ^ (2 * n + 1) -
          ((m₃ - √ω) / √(2 * v₃)) ^ (2 * n + 1)) := by
    ring
  rw [hstep, hdiv, hodd, hpow_v]
  simp_rw [hpow_w]
  have hne_pi : √Real.pi ≠ 0 := by positivity
  have hne_fac : (n ! : ℝ) ≠ 0 := by positivity
  have hne_2n1 : (2 * (n : ℝ) + 1) ≠ 0 := by positivity
  have hne_v : (2 * v₃) ^ (((2 * n + 1 : ℕ) : ℝ) / 2) ≠ 0 := by positivity
  field_simp

/-- Strict positivity of `channelGainSqCdf m₃ v₃ ω` whenever `v₃ > 0` and `ω > 0`. -/
theorem channelGainSqCdf_pos (m₃ : ℝ) {v₃ : ℝ} (hv : 0 < v₃) {ω : ℝ} (hω : 0 < ω) :
    0 < channelGainSqCdf m₃ v₃ ω := by
  rw [channelGainSqCdf_def]
  have hlt : (m₃ - √ω) / √(2 * v₃) < (√ω + m₃) / √(2 * v₃) := by
    have hsqrt_pos : 0 < √ω := Real.sqrt_pos.2 hω
    have hc_pos : 0 < √(2 * v₃) := Real.sqrt_pos.2 (by positivity)
    exact div_lt_div_of_pos_right (by linarith) hc_pos
  linarith [TauCeti.Real.strictMono_erf hlt]

/-- Strict decrease of `channelGainSqCdf m₃ v₃ ω` with respect to the mean amplitude `m₃` on
`[0, ∞)` for fixed `v₃ > 0` and `ω > 0`. -/
theorem strictAntiOn_channelGainSqCdf_mean {v₃ ω : ℝ} (hv : 0 < v₃) (hω : 0 < ω) :
    StrictAntiOn (fun m₃ : ℝ => channelGainSqCdf m₃ v₃ ω) (Ici 0) := by
  set c : ℝ := √(2 * v₃)
  have hc : 0 < c := Real.sqrt_pos.2 (by positivity)
  have hcont : ContinuousOn (fun m₃ : ℝ => channelGainSqCdf m₃ v₃ ω) (Ici 0) := by
    have hc_full : Continuous (fun m₃ : ℝ => channelGainSqCdf m₃ v₃ ω) := by
      simp_rw [channelGainSqCdf_def]
      fun_prop
    exact hc_full.continuousOn
  refine strictAntiOn_of_deriv_neg (convex_Ici 0) hcont fun m₃ hm₃ => ?_
  rw [interior_Ici, Set.mem_Ioi] at hm₃
  have h1 : HasDerivAt (fun t : ℝ => (√ω + t) / c) (1 / c) m₃ :=
    ((hasDerivAt_id m₃).const_add (√ω)).div_const c
  have h2 : HasDerivAt (fun t : ℝ => (t - √ω) / c) (1 / c) m₃ :=
    ((hasDerivAt_id m₃).sub_const (√ω)).div_const c
  have hd1 := (TauCeti.Real.hasDerivAt_erf ((√ω + m₃) / c)).comp m₃ h1
  have hd2 := (TauCeti.Real.hasDerivAt_erf ((m₃ - √ω) / c)).comp m₃ h2
  have hd : HasDerivAt (fun t : ℝ => channelGainSqCdf t v₃ ω)
      ((1 / 2) * (2 / √Real.pi * Real.exp (-((√ω + m₃) / c) ^ 2) * (1 / c) -
        2 / √Real.pi * Real.exp (-((m₃ - √ω) / c) ^ 2) * (1 / c))) m₃ :=
    ((hd1.sub hd2).const_mul (1 / 2)).congr_of_eventuallyEq
      (Eventually.of_forall fun t => by simp [channelGainSqCdf_def, c])
  rw [hd.deriv]
  have hsqrt_pos : 0 < √ω := Real.sqrt_pos.2 hω
  have hsq_lt : ((m₃ - √ω) / c) ^ 2 < ((√ω + m₃) / c) ^ 2 := by
    rw [div_pow, div_pow]
    exact div_lt_div_of_pos_right (by nlinarith) (sq_pos_of_pos hc)
  have hexp_lt : Real.exp (-((√ω + m₃) / c) ^ 2) < Real.exp (-((m₃ - √ω) / c) ^ 2) :=
    Real.exp_lt_exp.mpr (neg_lt_neg hsq_lt)
  have hpos_fac : 0 < (2 / √Real.pi) * (1 / c) := by positivity
  nlinarith

/-- Small-threshold asymptotic of `channelGainSqCdf m₃ v₃ ω / √ω` as `ω → 0⁺`:
`(channelGainSqCdf m₃ v₃ ω) / √ω → √(2 / (π * v₃)) * exp (-m₃ ^ 2 / (2 * v₃))`. -/
theorem tendsto_channelGainSqCdf_div_sqrt_nhdsWithin_zero (m₃ : ℝ) {v₃ : ℝ} (hv : 0 < v₃) :
    Tendsto (fun ω : ℝ => channelGainSqCdf m₃ v₃ ω / √ω) (𝓝[>] 0)
      (𝓝 (√(2 / (Real.pi * v₃)) * Real.exp (-m₃ ^ 2 / (2 * v₃)))) := by
  set c : ℝ := √(2 * v₃)
  have hc : 0 < c := Real.sqrt_pos.2 (by positivity)
  set x₀ : ℝ := m₃ / c
  have hderiv := (TauCeti.Real.hasDerivAt_erf x₀).tendsto_slope_zero
  have hneg : Tendsto (fun h : ℝ => -h) (𝓝[≠] 0) (𝓝[≠] 0) := by
    have hcont : Tendsto (fun h : ℝ => -h) (𝓝 0) (𝓝 0) := by
      conv_rhs => rw [← neg_zero]
      exact (continuous_neg.continuousAt (x := (0 : ℝ))).tendsto
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (hcont.mono_left nhdsWithin_le_nhds) ?_
    filter_upwards [self_mem_nhdsWithin] with h hh
    exact neg_ne_zero.mpr hh
  have hslope_neg := hderiv.comp hneg
  have havg : Tendsto
      (fun h : ℝ => (1 / c) * ((1 / 2) *
        ((TauCeti.Real.erf (x₀ + h) - TauCeti.Real.erf x₀) / h +
         (TauCeti.Real.erf (x₀ + -h) - TauCeti.Real.erf x₀) / (-h))))
      (𝓝[≠] 0)
      (𝓝 ((1 / c) * ((1 / 2) *
        (2 / √Real.pi * Real.exp (-x₀ ^ 2) + 2 / √Real.pi * Real.exp (-x₀ ^ 2))))) := by
    simpa only [Function.comp_apply, smul_eq_mul, inv_mul_eq_div] using
      ((hderiv.add hslope_neg).const_mul (1 / 2)).const_mul (1 / c)
  have hlim_eq :
      (1 / c) * ((1 / 2) *
        (2 / √Real.pi * Real.exp (-x₀ ^ 2) + 2 / √Real.pi * Real.exp (-x₀ ^ 2))) =
      √(2 / (Real.pi * v₃)) * Real.exp (-m₃ ^ 2 / (2 * v₃)) := by
    have hexp_eq : -x₀ ^ 2 = -m₃ ^ 2 / (2 * v₃) := by
      dsimp only [x₀, c]
      rw [div_pow, Real.sq_sqrt (by positivity)]
      ring
    rw [hexp_eq]
    have hsqrt_eq : (1 / c) * (2 / √Real.pi) = √(2 / (Real.pi * v₃)) := by
      dsimp only [c]
      rw [← sq_eq_sq₀ (by positivity) (by positivity)]
      rw [mul_pow, div_pow, div_pow, one_pow, Real.sq_sqrt (by positivity),
        Real.sq_sqrt Real.pi_pos.le, Real.sq_sqrt (by positivity)]
      ring
    rw [← hsqrt_eq]
    ring
  rw [hlim_eq] at havg
  have hsqrt_tend : Tendsto (fun ω : ℝ => √ω / c) (𝓝[>] 0) (𝓝[≠] 0) := by
    have hcont : Tendsto (fun ω : ℝ => √ω / c) (𝓝 0) (𝓝 0) := by
      conv_rhs => rw [← show √(0 : ℝ) / c = 0 by simp]
      exact (Real.continuous_sqrt.continuousAt (x := (0 : ℝ)).div_const c).tendsto
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (hcont.mono_left nhdsWithin_le_nhds) ?_
    filter_upwards [self_mem_nhdsWithin] with ω hω
    simp only [Set.mem_Ioi] at hω
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
    positivity
  have hcomp := havg.comp hsqrt_tend
  refine hcomp.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ω hω
  simp only [Set.mem_Ioi] at hω
  have hω_pos : 0 < √ω := Real.sqrt_pos.2 hω
  simp only [Function.comp_apply, channelGainSqCdf_def, x₀, c]
  have h1 : m₃ / √(2 * v₃) + √ω / √(2 * v₃) = (√ω + m₃) / √(2 * v₃) := by ring
  have h2 : m₃ / √(2 * v₃) + -(√ω / √(2 * v₃)) = (m₃ - √ω) / √(2 * v₃) := by ring
  rw [h1, h2]
  have hne_c : √(2 * v₃) ≠ 0 := by positivity
  have hne_w : √ω ≠ 0 := hω_pos.ne'
  field_simp
  ring

end Papers.arxiv_2305_09328
