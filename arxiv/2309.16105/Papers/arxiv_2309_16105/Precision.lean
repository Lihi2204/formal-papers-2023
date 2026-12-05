module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Viveck R. Cadambe, Ateet Devulapalli,
   Haewon Jeong, Flavio P. Calmon, "Differentially Private Secure Multiplication: Hiding
   Information in the Rubble of Noise", arXiv:2309.16105 (v1), https://arxiv.org/abs/2309.16105.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_16105.Defs
public import Papers.arxiv_2309_16105.SNR
public import Papers.arxiv_2309_16105.DitherQuantizer
public import Papers.arxiv_2309_16105.LayeredScheme

import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.Integration
import TauCeti.MeasureTheory.Function.Lp.Product
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Finite-Precision Quantization Model and `3/2` Lower Bound

Formalization of the finite-precision subtractive dithered quantization model, exact quantized MSE
decomposition, and non-asymptotic and asymptotic `≥ 3/2` precision lower bounds for the `N = t + 1`
layered coding scheme (`arXiv:2309.16105v1`, Section 7.1–7.2) under standard Lean axioms. The
matching `K > 3/2` achievability and Appendix C real-valued BGW `1/2` precision analysis reside in
`Papers/arxiv_2309_16105/PrecisionBGW.lean`.

## Main declarations

* `QuantSpace`, `CodingScheme.quantMeasure`, `CodingScheme.shareA`, `CodingScheme.shareB`,
  `CodingScheme.quantShareA`, `CodingScheme.quantShareB`, `CodingScheme.quantDecodedOutput`,
  `CodingScheme.quantizedLMSE`: quantized computation model with independent uniform dithers.
* `CodingScheme.quantizedLMSE_eq`: exact quantized MSE decomposition via Zamir's Crypto Lemma.
* `quantizer_step_lower_bound_of_shareA`: variance lower bound from `M`-bit discrete entropy.
* `precisionQuad`, `layeredScheme_lmse_ge_precisionQuad`, `precisionQuad_ge_exact`,
  `precisionQuad_sub_opt_ge`, `alpha1_le_of_precisionQuad_le`, `precisionQuad_ge_gap_sub_sq`,
  `dbar_sq_ge_of_precisionQuad_le`: quadratic lower bounds on unquantized error and decoder norm.
* `precision_lower_bound`, `precision_lower_bound_tendsto`: non-asymptotic and asymptotic
  `≥ 3/2` precision lower bounds for the layered scheme.

## Source correspondence

* `precision.tex`: Section 7 (`sec:precision`, lines 40–139).

## Formalization notes

* `precision.tex:77` omits the nonnegative fourth-order quantization-error product term
  `∑ i, d i ^ 2 * (Δ ^ 2 / 12) ^ 2`, which `CodingScheme.quantizedLMSE_eq` retains.
* `precision.tex:105` writes `(d̄ + d_{t+1})² / t` in place of the Cauchy–Schwarz bound
  `d̄² / t ≤ ∑ i, d i²`; `precision_lower_bound` uses the exact bound `d̄² / t`.
-/

public section

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Matrix Topology Papers.arxiv_2309_16105

namespace Papers.arxiv_2309_16105

/-! ### 1. Quantized Computation Model and Exact MSE Decomposition -/

section QuantizedModel

/-- Sample space for an `N`-node quantized coding scheme: base variables `((A, B), (R̃, S̃))`
paired with `2N` independent dither realizations indexed by `Fin N ⊕ Fin N`. -/
abbrev QuantSpace (N : ℕ) :=
  ((ℝ × ℝ) × ((Fin N → ℝ) × (Fin N → ℝ))) × (Fin N ⊕ Fin N → ℝ)

variable {N : ℕ}

/-- Unquantized share `Γᵢ = aᵢ A + R̃ᵢ` received by node `i` on base sample `ω₀`. -/
def CodingScheme.shareA (C : CodingScheme N) (i : Fin N)
    (ω₀ : (ℝ × ℝ) × ((Fin N → ℝ) × (Fin N → ℝ))) : ℝ :=
  C.a i * ω₀.1.1 + ω₀.2.1 i

/-- Unquantized share `Θᵢ = bᵢ B + S̃ᵢ` received by node `i` on base sample `ω₀`. -/
def CodingScheme.shareB (C : CodingScheme N) (i : Fin N)
    (ω₀ : (ℝ × ℝ) × ((Fin N → ℝ) × (Fin N → ℝ))) : ℝ :=
  C.b i * ω₀.1.2 + ω₀.2.2 i

@[simp] lemma CodingScheme.shareA_apply (C : CodingScheme N) (i : Fin N)
    (ω₀ : (ℝ × ℝ) × ((Fin N → ℝ) × (Fin N → ℝ))) :
    C.shareA i ω₀ = C.a i * ω₀.1.1 + ω₀.2.1 i := by rfl

@[simp] lemma CodingScheme.shareB_apply (C : CodingScheme N) (i : Fin N)
    (ω₀ : (ℝ × ℝ) × ((Fin N → ℝ) × (Fin N → ℝ))) :
    C.shareB i ω₀ = C.b i * ω₀.1.2 + ω₀.2.2 i := by rfl

/-- Joint probability measure over base variables and `2N` independent `Uniform(-Δ/2, Δ/2]`
dithers (`precision.tex:40-49`). -/
noncomputable def CodingScheme.quantMeasure (C : CodingScheme N) (Δ : ℝ)
    (μA μB : Measure ℝ) : Measure (QuantSpace N) :=
  (C.jointMeasure μA μB).prod
    (Measure.pi fun _ : Fin N ⊕ Fin N ↦ TauCeti.Probability.uniformMeasure (-Δ / 2) (Δ / 2))

lemma CodingScheme.quantMeasure_def (C : CodingScheme N) (Δ : ℝ) (μA μB : Measure ℝ) :
    C.quantMeasure Δ μA μB =
      (C.jointMeasure μA μB).prod
        (Measure.pi fun _ : Fin N ⊕ Fin N ↦
          TauCeti.Probability.uniformMeasure (-Δ / 2) (Δ / 2)) := by rfl

lemma CodingScheme.isProbabilityMeasure_quantMeasure (C : CodingScheme N) {Δ : ℝ} (hΔ : 0 < Δ)
    (μA μB : Measure ℝ) [IsProbabilityMeasure μA] [IsProbabilityMeasure μB] :
    IsProbabilityMeasure (C.quantMeasure Δ μA μB) := by
  have _ : IsProbabilityMeasure (C.jointMeasure μA μB) := C.isProbabilityMeasure_jointMeasure μA μB
  have _ : IsProbabilityMeasure (TauCeti.Probability.uniformMeasure (-Δ / 2) (Δ / 2)) :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure (by linarith)
  rw [CodingScheme.quantMeasure_def]; infer_instance

/-- Subtractive dither-quantized share `Γ̂ᵢ = Q_Λ(Γᵢ - Dᵢ⁽ᴬ⁾) + Dᵢ⁽ᴬ⁾`. -/
noncomputable def CodingScheme.quantShareA (C : CodingScheme N) (Δ : ℝ) (i : Fin N)
    (ω : QuantSpace N) : ℝ :=
  subtractiveQuantize Δ (C.shareA i ω.1) (ω.2 (Sum.inl i))

/-- Subtractive dither-quantized share `Θ̂ᵢ = Q_Λ(Θᵢ - Dᵢ⁽ᴮ⁾) + Dᵢ⁽ᴮ⁾`. -/
noncomputable def CodingScheme.quantShareB (C : CodingScheme N) (Δ : ℝ) (i : Fin N)
    (ω : QuantSpace N) : ℝ :=
  subtractiveQuantize Δ (C.shareB i ω.1) (ω.2 (Sum.inr i))

@[simp] lemma CodingScheme.quantShareA_apply (C : CodingScheme N) (Δ : ℝ) (i : Fin N)
    (ω : QuantSpace N) :
    C.quantShareA Δ i ω = subtractiveQuantize Δ (C.shareA i ω.1) (ω.2 (Sum.inl i)) := by rfl

@[simp] lemma CodingScheme.quantShareB_apply (C : CodingScheme N) (Δ : ℝ) (i : Fin N)
    (ω : QuantSpace N) :
    C.quantShareB Δ i ω = subtractiveQuantize Δ (C.shareB i ω.1) (ω.2 (Sum.inr i)) := by rfl

/-- Linearly decoded output `Ĉ = ∑ i, dᵢ Γ̂ᵢ Θ̂ᵢ` from quantized shares (`precision.tex:51`). -/
noncomputable def CodingScheme.quantDecodedOutput (C : CodingScheme N) (Δ : ℝ)
    (d : Fin N → ℝ) (ω : QuantSpace N) : ℝ :=
  ∑ i : Fin N, d i * (C.quantShareA Δ i ω * C.quantShareB Δ i ω)

lemma CodingScheme.quantDecodedOutput_def (C : CodingScheme N) (Δ : ℝ) (d : Fin N → ℝ) :
    C.quantDecodedOutput Δ d =
      fun ω ↦ ∑ i : Fin N, d i * (C.quantShareA Δ i ω * C.quantShareB Δ i ω) := by rfl

@[simp] lemma CodingScheme.quantDecodedOutput_apply (C : CodingScheme N) (Δ : ℝ)
    (d : Fin N → ℝ) (ω : QuantSpace N) :
    C.quantDecodedOutput Δ d ω =
      ∑ i : Fin N, d i * (C.quantShareA Δ i ω * C.quantShareB Δ i ω) := by rfl

/-- Finite-precision linear MSE `E[(AB - Ĉ)²]` under `C.quantMeasure Δ μA μB`
(`precision.tex:54`). -/
noncomputable def CodingScheme.quantizedLMSE (C : CodingScheme N) (Δ : ℝ)
    (d : Fin N → ℝ) (μA μB : Measure ℝ) : ℝ :=
  ∫ ω, (ω.1.1.1 * ω.1.1.2 - C.quantDecodedOutput Δ d ω) ^ 2 ∂(C.quantMeasure Δ μA μB)

lemma CodingScheme.quantizedLMSE_def (C : CodingScheme N) (Δ : ℝ) (d : Fin N → ℝ)
    (μA μB : Measure ℝ) :
    C.quantizedLMSE Δ d μA μB =
      ∫ ω, (ω.1.1.1 * ω.1.1.2 - C.quantDecodedOutput Δ d ω) ^ 2
        ∂(C.quantMeasure Δ μA μB) := by rfl

private lemma measurable_shareA (C : CodingScheme N) (i : Fin N) :
    Measurable (C.shareA i) :=
  (measurable_const.mul measurable_fst.fst).add ((measurable_pi_apply i).comp measurable_snd.fst)

private lemma measurable_shareB (C : CodingScheme N) (i : Fin N) :
    Measurable (C.shareB i) :=
  (measurable_const.mul measurable_fst.snd).add ((measurable_pi_apply i).comp measurable_snd.snd)

/-- Node `i`'s `A`-share lies in `L²` under finite-second-moment noise and `L²` input `A`. -/
lemma CodingScheme.memLp_shareA {C : CodingScheme N} {μA μB : Measure ℝ}
    [IsProbabilityMeasure μA] [IsProbabilityMeasure μB]
    (hSm : C.HasFiniteSecondMoment) (hA : MemLp id 2 μA) (i : Fin N) :
    MemLp (C.shareA i) 2 (C.jointMeasure μA μB) := by
  obtain ⟨hSmR, _⟩ := (CodingScheme.hasFiniteSecondMoment_iff C).mp hSm
  have h1 : MemLp (fun ω₀ : (ℝ × ℝ) × ((Fin N → ℝ) × (Fin N → ℝ)) ↦ C.a i * ω₀.1.1) 2
      (C.jointMeasure μA μB) := by
    simpa [CodingScheme.jointMeasure_def] using
      ((hA.mul_prod (memLp_const (1 : ℝ) (μ := μB))).mul_prod
        (memLp_const (1 : ℝ) (μ := C.μR.prod C.μS))).const_mul (C.a i)
  have h2 : MemLp (fun ω₀ : (ℝ × ℝ) × ((Fin N → ℝ) × (Fin N → ℝ)) ↦ ω₀.2.1 i) 2
      (C.jointMeasure μA μB) := by
    simpa [CodingScheme.jointMeasure_def] using
      (memLp_const (1 : ℝ) (μ := μA.prod μB)).mul_prod
        ((hSmR i).mul_prod (memLp_const (1 : ℝ) (μ := C.μS)))
  exact (h1.add h2).ae_eq (Filter.Eventually.of_forall fun _ ↦ rfl)

/-- Node `i`'s `B`-share lies in `L²` under finite-second-moment noise and `L²` input `B`. -/
lemma CodingScheme.memLp_shareB {C : CodingScheme N} {μA μB : Measure ℝ}
    [IsProbabilityMeasure μA] [IsProbabilityMeasure μB]
    (hSm : C.HasFiniteSecondMoment) (hB : MemLp id 2 μB) (i : Fin N) :
    MemLp (C.shareB i) 2 (C.jointMeasure μA μB) := by
  obtain ⟨_, hSmS⟩ := (CodingScheme.hasFiniteSecondMoment_iff C).mp hSm
  have h1 : MemLp (fun ω₀ : (ℝ × ℝ) × ((Fin N → ℝ) × (Fin N → ℝ)) ↦ C.b i * ω₀.1.2) 2
      (C.jointMeasure μA μB) := by
    simpa [CodingScheme.jointMeasure_def] using
      (((memLp_const (1 : ℝ) (μ := μA)).mul_prod hB).mul_prod
        (memLp_const (1 : ℝ) (μ := C.μR.prod C.μS))).const_mul (C.b i)
  have h2 : MemLp (fun ω₀ : (ℝ × ℝ) × ((Fin N → ℝ) × (Fin N → ℝ)) ↦ ω₀.2.2 i) 2
      (C.jointMeasure μA μB) := by
    simpa [CodingScheme.jointMeasure_def] using
      (memLp_const (1 : ℝ) (μ := μA.prod μB)).mul_prod
        ((memLp_const (1 : ℝ) (μ := C.μR)).mul_prod (hSmS i))
  exact (h1.add h2).ae_eq (Filter.Eventually.of_forall fun _ ↦ rfl)

private lemma integral_affine_sq_zero {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hMem : MemLp id 2 μ) (h0 : ∫ x, x ∂μ = 0) (α β : ℝ) :
    ∫ x, (α * x + β) ^ 2 ∂μ = α ^ 2 * (∫ x, x ^ 2 ∂μ) + β ^ 2 := by
  have h1 : Integrable (fun x : ℝ ↦ (α * x) ^ 2) μ := (hMem.const_mul α).integrable_sq
  have h2 : Integrable (fun x : ℝ ↦ 2 * α * β * x) μ := (hMem.integrable one_le_two).const_mul _
  have h3 : Integrable (fun _ : ℝ ↦ β ^ 2) μ := integrable_const _
  rw [integral_congr_ae (Filter.Eventually.of_forall fun x ↦
        (by ring : (α * x + β) ^ 2 = ((α * x) ^ 2 + 2 * α * β * x) + β ^ 2)),
    integral_add (f := fun x ↦ (α * x) ^ 2 + 2 * α * β * x) (h1.add h2) h3,
    integral_add h1 h2, integral_const_mul, h0, mul_zero, add_zero,
    integral_const, probReal_univ, smul_eq_mul, one_mul]
  simp [mul_pow, integral_const_mul]

/-- Second moment of node `i`'s `A`-share under zero-mean inputs and noise. -/
lemma CodingScheme.integral_sq_shareA {C : CodingScheme N} (hZm : C.IsZeroMean)
    (hSm : C.HasFiniteSecondMoment) {μA μB : Measure ℝ} [IsProbabilityMeasure μA]
    [IsProbabilityMeasure μB] (hA : MemLp id 2 μA) (i : Fin N) :
    ∫ ω₀, C.shareA i ω₀ ^ 2 ∂(C.jointMeasure μA μB) =
      C.a i ^ 2 * (∫ x, x ^ 2 ∂μA) + C.noiseCovR i i := by
  obtain ⟨hSmR, _⟩ := (CodingScheme.hasFiniteSecondMoment_iff C).mp hSm
  obtain ⟨hZmR, _⟩ := (CodingScheme.isZeroMean_iff C).mp hZm
  have hint := (C.memLp_shareA (μB := μB) hSm hA i).integrable_sq
  rw [CodingScheme.jointMeasure_def] at hint ⊢
  rw [integral_prod _ hint]
  have hinner (p : ℝ × ℝ) :
      ∫ q : (Fin N → ℝ) × (Fin N → ℝ), (C.a i * p.1 + q.1 i) ^ 2 ∂(C.μR.prod C.μS) =
        (C.a i * p.1) ^ 2 + C.noiseCovR i i := by
    have hq_lp : MemLp (fun q : (Fin N → ℝ) × (Fin N → ℝ) ↦ q.1 i) 2 (C.μR.prod C.μS) := by
      simpa using (hSmR i).mul_prod (memLp_const (1 : ℝ) (μ := C.μS))
    have h1 : Integrable (fun _ : (Fin N → ℝ) × (Fin N → ℝ) ↦ (C.a i * p.1) ^ 2)
        (C.μR.prod C.μS) := integrable_const _
    have h2 : Integrable (fun q : (Fin N → ℝ) × (Fin N → ℝ) ↦ 2 * (C.a i * p.1) * q.1 i)
        (C.μR.prod C.μS) := (hq_lp.integrable one_le_two).const_mul _
    have h3 : Integrable (fun q : (Fin N → ℝ) × (Fin N → ℝ) ↦ q.1 i ^ 2)
        (C.μR.prod C.μS) := hq_lp.integrable_sq
    rw [integral_congr_ae (Filter.Eventually.of_forall fun q : (Fin N → ℝ) × (Fin N → ℝ) ↦
          (by ring : (C.a i * p.1 + q.1 i) ^ 2 =
            ((C.a i * p.1) ^ 2 + 2 * (C.a i * p.1) * q.1 i) + q.1 i ^ 2)),
      integral_add (f := fun q ↦ (C.a i * p.1) ^ 2 + 2 * (C.a i * p.1) * q.1 i) (h1.add h2) h3,
      integral_add h1 h2, integral_const, probReal_univ, smul_eq_mul, one_mul, integral_const_mul]
    have hq0 : ∫ q : (Fin N → ℝ) × (Fin N → ℝ), q.1 i ∂(C.μR.prod C.μS) = 0 := by
      rw [integral_prod _ (hq_lp.integrable one_le_two)]; simp [hZmR i]
    have hq2 : ∫ q : (Fin N → ℝ) × (Fin N → ℝ), q.1 i ^ 2 ∂(C.μR.prod C.μS) = C.noiseCovR i i := by
      rw [integral_prod _ h3, C.noiseCovR_eq_integral_mul hZm hSm i i]; simp [sq]
    rw [hq0, mul_zero, add_zero, hq2]
  simp_rw [CodingScheme.shareA_apply, hinner]
  have hp_lp : MemLp (fun p : ℝ × ℝ ↦ C.a i * p.1) 2 (μA.prod μB) := by
    simpa using (hA.mul_prod (memLp_const (1 : ℝ) (μ := μB))).const_mul (C.a i)
  rw [integral_add hp_lp.integrable_sq (integrable_const _), integral_const, probReal_univ,
    smul_eq_mul, one_mul, integral_prod _ hp_lp.integrable_sq]
  simp [mul_pow, integral_const_mul]

/-- Second moment of node `i`'s `B`-share under zero-mean inputs and noise. -/
lemma CodingScheme.integral_sq_shareB {C : CodingScheme N} (hZm : C.IsZeroMean)
    (hSm : C.HasFiniteSecondMoment) {μA μB : Measure ℝ} [IsProbabilityMeasure μA]
    [IsProbabilityMeasure μB] (hB : MemLp id 2 μB) (i : Fin N) :
    ∫ ω₀, C.shareB i ω₀ ^ 2 ∂(C.jointMeasure μA μB) =
      C.b i ^ 2 * (∫ x, x ^ 2 ∂μB) + C.noiseCovS i i := by
  obtain ⟨_, hSmS⟩ := (CodingScheme.hasFiniteSecondMoment_iff C).mp hSm
  obtain ⟨_, hZmS⟩ := (CodingScheme.isZeroMean_iff C).mp hZm
  have hint := (C.memLp_shareB (μA := μA) hSm hB i).integrable_sq
  rw [CodingScheme.jointMeasure_def] at hint ⊢
  rw [integral_prod _ hint]
  have hinner (p : ℝ × ℝ) :
      ∫ q : (Fin N → ℝ) × (Fin N → ℝ), (C.b i * p.2 + q.2 i) ^ 2 ∂(C.μR.prod C.μS) =
        (C.b i * p.2) ^ 2 + C.noiseCovS i i := by
    have hq_lp : MemLp (fun q : (Fin N → ℝ) × (Fin N → ℝ) ↦ q.2 i) 2 (C.μR.prod C.μS) := by
      simpa using (memLp_const (1 : ℝ) (μ := C.μR)).mul_prod (hSmS i)
    have h1 : Integrable (fun _ : (Fin N → ℝ) × (Fin N → ℝ) ↦ (C.b i * p.2) ^ 2)
        (C.μR.prod C.μS) := integrable_const _
    have h2 : Integrable (fun q : (Fin N → ℝ) × (Fin N → ℝ) ↦ 2 * (C.b i * p.2) * q.2 i)
        (C.μR.prod C.μS) := (hq_lp.integrable one_le_two).const_mul _
    have h3 : Integrable (fun q : (Fin N → ℝ) × (Fin N → ℝ) ↦ q.2 i ^ 2)
        (C.μR.prod C.μS) := hq_lp.integrable_sq
    rw [integral_congr_ae (Filter.Eventually.of_forall fun q : (Fin N → ℝ) × (Fin N → ℝ) ↦
          (by ring : (C.b i * p.2 + q.2 i) ^ 2 =
            ((C.b i * p.2) ^ 2 + 2 * (C.b i * p.2) * q.2 i) + q.2 i ^ 2)),
      integral_add (f := fun q ↦ (C.b i * p.2) ^ 2 + 2 * (C.b i * p.2) * q.2 i) (h1.add h2) h3,
      integral_add h1 h2, integral_const, probReal_univ, smul_eq_mul, one_mul, integral_const_mul]
    have hq0 : ∫ q : (Fin N → ℝ) × (Fin N → ℝ), q.2 i ∂(C.μR.prod C.μS) = 0 := by
      rw [integral_prod_symm _ (hq_lp.integrable one_le_two)]; simp [hZmS i]
    have hq2 : ∫ q : (Fin N → ℝ) × (Fin N → ℝ), q.2 i ^ 2 ∂(C.μR.prod C.μS) = C.noiseCovS i i := by
      rw [integral_prod_symm _ h3, C.noiseCovS_eq_integral_mul hZm hSm i i]; simp [sq]
    rw [hq0, mul_zero, add_zero, hq2]
  simp_rw [CodingScheme.shareB_apply, hinner]
  have hp_lp : MemLp (fun p : ℝ × ℝ ↦ C.b i * p.2) 2 (μA.prod μB) := by
    simpa using ((memLp_const (1 : ℝ) (μ := μA)).mul_prod hB).const_mul (C.b i)
  rw [integral_add hp_lp.integrable_sq (integrable_const _), integral_const, probReal_univ,
    smul_eq_mul, one_mul, integral_prod_symm _ hp_lp.integrable_sq]
  simp [mul_pow, integral_const_mul]

private lemma integral_prod_quantTerm_sq {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hMem : MemLp id 2 ν) (h0 : ∫ x, x ∂ν = 0) {v : ℝ} (hSq : ∫ x, x ^ 2 ∂ν = v) (p q r : ℝ) :
    ∫ uv : ℝ × ℝ, (p * uv.1 + q * uv.2 + r * (uv.1 * uv.2)) ^ 2 ∂(ν.prod ν) =
      (p ^ 2 + q ^ 2) * v + r ^ 2 * v ^ 2 := by
  have hlp : MemLp (fun uv : ℝ × ℝ ↦ p * uv.1 + q * uv.2 + r * (uv.1 * uv.2)) 2 (ν.prod ν) := by
    have h1 : MemLp (fun uv : ℝ × ℝ ↦ p * uv.1) 2 (ν.prod ν) := by
      simpa using (hMem.mul_prod (memLp_const (1 : ℝ) (μ := ν))).const_mul p
    have h2 : MemLp (fun uv : ℝ × ℝ ↦ q * uv.2) 2 (ν.prod ν) := by
      simpa using ((memLp_const (1 : ℝ) (μ := ν)).mul_prod hMem).const_mul q
    exact (h1.add h2).add ((hMem.mul_prod hMem).const_mul r)
  rw [integral_prod _ hlp.integrable_sq]
  have hinner (a : ℝ) :
      ∫ b : ℝ, (p * a + q * b + r * (a * b)) ^ 2 ∂ν = (q + r * a) ^ 2 * v + (p * a) ^ 2 := by
    rw [integral_congr_ae (Filter.Eventually.of_forall fun b ↦
          (by ring : (p * a + q * b + r * (a * b)) ^ 2 = ((q + r * a) * b + p * a) ^ 2)),
      integral_affine_sq_zero hMem h0, hSq]
  simp_rw [hinner]
  have hi1 : Integrable (fun a : ℝ ↦ (r * a + q) ^ 2 * v) ν :=
    ((hMem.const_mul r).add (memLp_const q)).integrable_sq.mul_const v
  have hi2 : Integrable (fun a : ℝ ↦ (p * a) ^ 2) ν := (hMem.const_mul p).integrable_sq
  rw [integral_congr_ae (Filter.Eventually.of_forall fun a ↦
        (by ring : (q + r * a) ^ 2 * v + (p * a) ^ 2 = (r * a + q) ^ 2 * v + (p * a) ^ 2)),
    integral_add hi1 hi2, integral_mul_const, integral_affine_sq_zero hMem h0, hSq]
  simp only [mul_pow, integral_const_mul, hSq]; ring

private lemma integral_pi_quantPoly {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hMem : MemLp id 2 ν) (h0 : ∫ x, x ∂ν = 0) {v : ℝ} (hSq : ∫ x, x ^ 2 ∂ν = v)
    (a₀ : ℝ) (p q r : Fin N → ℝ) :
    let μPi : Measure (Fin N ⊕ Fin N → ℝ) := Measure.pi fun _ ↦ ν
    ∫ e : Fin N ⊕ Fin N → ℝ,
      (a₀ + ∑ i : Fin N, (p i * e (Sum.inl i) + q i * e (Sum.inr i) +
        r i * (e (Sum.inl i) * e (Sum.inr i)))) ^ 2 ∂μPi =
      a₀ ^ 2 + ∑ i : Fin N, ((p i ^ 2 + q i ^ 2) * v + r i ^ 2 * v ^ 2) := by
  intro μPi
  let T : Fin N → (Fin N ⊕ Fin N → ℝ) → ℝ := fun i e ↦
    p i * e (Sum.inl i) + q i * e (Sum.inr i) + r i * (e (Sum.inl i) * e (Sum.inr i))
  have hcoord_indep : iIndepFun (fun (s : Fin N ⊕ Fin N) (e : Fin N ⊕ Fin N → ℝ) ↦ e s) μPi :=
    ProbabilityTheory.iIndepFun_pi (X := fun _ (y : ℝ) ↦ y) (fun _ ↦ aemeasurable_id)
  have hpair_law (i : Fin N) :
      HasLaw (fun e : Fin N ⊕ Fin N → ℝ ↦ (e (Sum.inl i), e (Sum.inr i))) (ν.prod ν) μPi := by
    have h1 := (MeasureTheory.measurePreserving_eval (fun _ : Fin N ⊕ Fin N ↦ ν) (Sum.inl i)).hasLaw
    have h2 := (MeasureTheory.measurePreserving_eval (fun _ : Fin N ⊕ Fin N ↦ ν) (Sum.inr i)).hasLaw
    have hind := hcoord_indep.indepFun (by simp : Sum.inl i ≠ Sum.inr i)
    refine ⟨h1.aemeasurable.prodMk h2.aemeasurable, ?_⟩
    rw [(indepFun_iff_map_prod_eq_prod_map_map h1.aemeasurable h2.aemeasurable).mp hind,
      h1.map_eq, h2.map_eq]
  have hT_lp (i : Fin N) : MemLp (T i) 2 μPi := by
    let φ : ℝ × ℝ → ℝ := fun uv ↦ p i * uv.1 + q i * uv.2 + r i * (uv.1 * uv.2)
    have hφ_lp : MemLp φ 2 (ν.prod ν) := by
      have h1 : MemLp (fun uv : ℝ × ℝ ↦ p i * uv.1) 2 (ν.prod ν) := by
        simpa using (hMem.mul_prod (memLp_const (1 : ℝ) (μ := ν))).const_mul (p i)
      have h2 : MemLp (fun uv : ℝ × ℝ ↦ q i * uv.2) 2 (ν.prod ν) := by
        simpa using ((memLp_const (1 : ℝ) (μ := ν)).mul_prod hMem).const_mul (q i)
      exact (h1.add h2).add ((hMem.mul_prod hMem).const_mul (r i))
    exact (memLp_map_measure_iff ((hpair_law i).map_eq.symm ▸ hφ_lp.aestronglyMeasurable)
      (hpair_law i).aemeasurable).mp ((hpair_law i).map_eq ▸ hφ_lp)
  have hT_mean (i : Fin N) : ∫ e, T i e ∂μPi = 0 := by
    let φ : ℝ × ℝ → ℝ := fun uv ↦ p i * uv.1 + q i * uv.2 + r i * (uv.1 * uv.2)
    have hφ_meas : Measurable φ := by fun_prop
    change ∫ e, (φ ∘ fun e ↦ (e (Sum.inl i), e (Sum.inr i))) e ∂μPi = 0
    rw [(hpair_law i).integral_comp hφ_meas.aestronglyMeasurable]
    have hi1 : Integrable (fun uv : ℝ × ℝ ↦ p i * uv.1) (ν.prod ν) := by
      simpa using ((hMem.mul_prod (memLp_const (1 : ℝ) (μ := ν))).integrable one_le_two).const_mul _
    have hi2 : Integrable (fun uv : ℝ × ℝ ↦ q i * uv.2) (ν.prod ν) := by
      simpa using (((memLp_const (1 : ℝ) (μ := ν)).mul_prod hMem).integrable one_le_two).const_mul _
    have hi3 : Integrable (fun uv : ℝ × ℝ ↦ r i * (uv.1 * uv.2)) (ν.prod ν) :=
      ((hMem.mul_prod hMem).integrable one_le_two).const_mul (r i)
    have hfst_int : Integrable (fun a : ℝ × ℝ ↦ a.1) (ν.prod ν) :=
      ((hMem.mul_prod (memLp_const (1 : ℝ) (μ := ν))).integrable one_le_two).congr
        (Filter.Eventually.of_forall fun _ ↦ by simp)
    have hsnd_int : Integrable (fun a : ℝ × ℝ ↦ a.2) (ν.prod ν) :=
      (((memLp_const (1 : ℝ) (μ := ν)).mul_prod hMem).integrable one_le_two).congr
        (Filter.Eventually.of_forall fun _ ↦ by simp)
    rw [integral_add (f := fun uv ↦ p i * uv.1 + q i * uv.2) (hi1.add hi2) hi3,
      integral_add hi1 hi2, integral_const_mul, integral_const_mul, integral_const_mul,
      integral_prod _ hfst_int, integral_prod_symm _ hsnd_int,
      integral_prod_mul (f := fun x : ℝ ↦ x) (g := fun y : ℝ ↦ y)]
    simp [h0]
  have hT_sq (i : Fin N) : ∫ e, T i e ^ 2 ∂μPi = (p i ^ 2 + q i ^ 2) * v + r i ^ 2 * v ^ 2 := by
    let φ : ℝ × ℝ → ℝ := fun uv ↦ (p i * uv.1 + q i * uv.2 + r i * (uv.1 * uv.2)) ^ 2
    have hφ_meas : Measurable φ := by fun_prop
    change ∫ e, (φ ∘ fun e ↦ (e (Sum.inl i), e (Sum.inr i))) e ∂μPi = _
    rw [(hpair_law i).integral_comp hφ_meas.aestronglyMeasurable]
    exact integral_prod_quantTerm_sq hMem h0 hSq (p i) (q i) (r i)
  have hT_ortho {i j : Fin N} (hne : i ≠ j) : ∫ e, T i e * T j e ∂μPi = 0 := by
    let S₁ : Finset (Fin N ⊕ Fin N) := {Sum.inl i, Sum.inr i}
    let S₂ : Finset (Fin N ⊕ Fin N) := {Sum.inl j, Sum.inr j}
    have hdisj : Disjoint S₁ S₂ := by
      rw [Finset.disjoint_left]; intro s hs1 hs2
      simp only [S₁, S₂, Finset.mem_insert, Finset.mem_singleton] at hs1 hs2
      rcases hs1 with rfl | rfl <;> rcases hs2 with h | h <;> simp [hne] at h
    have hind_S := hcoord_indep.indepFun_finset S₁ S₂ hdisj (fun _ ↦ measurable_pi_apply _)
    let ψ₁ : (S₁ → ℝ) → ℝ := fun u ↦
      p i * u ⟨Sum.inl i, by simp [S₁]⟩ + q i * u ⟨Sum.inr i, by simp [S₁]⟩ +
        r i * (u ⟨Sum.inl i, by simp [S₁]⟩ * u ⟨Sum.inr i, by simp [S₁]⟩)
    let ψ₂ : (S₂ → ℝ) → ℝ := fun u ↦
      p j * u ⟨Sum.inl j, by simp [S₂]⟩ + q j * u ⟨Sum.inr j, by simp [S₂]⟩ +
        r j * (u ⟨Sum.inl j, by simp [S₂]⟩ * u ⟨Sum.inr j, by simp [S₂]⟩)
    have hind_T : IndepFun (T i) (T j) μPi := hind_S.comp (by fun_prop : Measurable ψ₁)
      (by fun_prop : Measurable ψ₂)
    rw [hind_T.integral_fun_mul_eq_mul_integral (hT_lp i).aestronglyMeasurable
      (hT_lp j).aestronglyMeasurable, hT_mean i, zero_mul]
  have hS_lp : MemLp (fun e ↦ ∑ i : Fin N, T i e) 2 μPi :=
    memLp_finsetSum Finset.univ fun i _ ↦ hT_lp i
  have h1 : Integrable (fun _ : Fin N ⊕ Fin N → ℝ ↦ a₀ ^ 2) μPi := integrable_const _
  have h2 : Integrable (fun e ↦ 2 * a₀ * ∑ i : Fin N, T i e) μPi :=
    (hS_lp.integrable one_le_two).const_mul _
  have h3 : Integrable (fun e ↦ (∑ i : Fin N, T i e) ^ 2) μPi := hS_lp.integrable_sq
  have hS_mean : ∫ e, ∑ i : Fin N, T i e ∂μPi = 0 := by
    rw [integral_finsetSum Finset.univ fun i _ ↦ (hT_lp i).integrable one_le_two]
    exact Finset.sum_eq_zero fun i _ ↦ hT_mean i
  have hS_sq : ∫ e, (∑ i : Fin N, T i e) ^ 2 ∂μPi =
      ∑ i : Fin N, ((p i ^ 2 + q i ^ 2) * v + r i ^ 2 * v ^ 2) := by
    have hpt : ∀ e, (∑ i : Fin N, T i e) ^ 2 = ∑ i : Fin N, ∑ j : Fin N, T i e * T j e :=
      fun e ↦ by rw [sq, Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.mul_sum _ _ _
    rw [integral_congr_ae (Filter.Eventually.of_forall hpt),
      integral_finsetSum Finset.univ (f := fun i e ↦ ∑ j : Fin N, T i e * T j e)
        fun i _ ↦ integrable_finsetSum Finset.univ fun j _ ↦ (hT_lp i).integrable_mul (hT_lp j)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_finsetSum Finset.univ (f := fun j e ↦ T i e * T j e)
      fun j _ ↦ (hT_lp i).integrable_mul (hT_lp j), Finset.sum_eq_single i]
    · rw [integral_congr_ae (Filter.Eventually.of_forall fun e ↦ (sq (T i e)).symm), hT_sq i]
    · intro j _ hne; exact hT_ortho hne.symm
    · intro h; exact absurd (Finset.mem_univ i) h
  change ∫ e, (a₀ + ∑ i : Fin N, T i e) ^ 2 ∂μPi = _
  rw [integral_congr_ae (Filter.Eventually.of_forall fun e ↦
        (by ring : (a₀ + ∑ i : Fin N, T i e) ^ 2 =
          (a₀ ^ 2 + 2 * a₀ * ∑ i : Fin N, T i e) + (∑ i : Fin N, T i e) ^ 2)),
    integral_add (f := fun e ↦ a₀ ^ 2 + 2 * a₀ * ∑ i : Fin N, T i e) (h1.add h2) h3,
    integral_add h1 h2, integral_const, probReal_univ, smul_eq_mul, one_mul, integral_const_mul,
    hS_mean, mul_zero, add_zero, hS_sq]

/-- **Exact quantized MSE decomposition (`precision.tex:70-83`)**: for any finite-second-moment
coding scheme `C`, quantizer step `Δ > 0`, decoder weights `d`, and `L²` inputs `μA, μB`,
subtractive dithered quantization adds independent zero-mean variance-`Δ²/12` errors at all
`2N` shares, decomposing `quantizedLMSE` into the unquantized LMSE plus the exact quantization
noise contribution. -/
theorem CodingScheme.quantizedLMSE_eq {C : CodingScheme N} (hSm : C.HasFiniteSecondMoment)
    {Δ : ℝ} (hΔ : 0 < Δ) (d : Fin N → ℝ) {μA μB : Measure ℝ}
    [IsProbabilityMeasure μA] [IsProbabilityMeasure μB]
    (hA : MemLp id 2 μA) (hB : MemLp id 2 μB) :
    C.quantizedLMSE Δ d μA μB =
      (C.withDecoder d 0).lmse μA μB +
        ∑ i : Fin N, d i ^ 2 *
          (((∫ ω₀, C.shareA i ω₀ ^ 2 ∂(C.jointMeasure μA μB)) +
            (∫ ω₀, C.shareB i ω₀ ^ 2 ∂(C.jointMeasure μA μB))) * (Δ ^ 2 / 12) +
           (Δ ^ 2 / 12) ^ 2) := by
  let P₀ := C.jointMeasure μA μB
  have _ : IsProbabilityMeasure P₀ := C.isProbabilityMeasure_jointMeasure μA μB
  let μU := TauCeti.Probability.uniformMeasure (-Δ / 2) (Δ / 2)
  have _ : IsProbabilityMeasure μU :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure (by linarith)
  let μPi : Measure (Fin N ⊕ Fin N → ℝ) := Measure.pi fun _ ↦ μU
  let P := C.quantMeasure Δ μA μB
  have _ : IsProbabilityMeasure P := C.isProbabilityMeasure_quantMeasure hΔ μA μB
  have hP_eq : P = P₀.prod μPi := rfl
  let X : Fin N ⊕ Fin N → (ℝ × ℝ) × ((Fin N → ℝ) × (Fin N → ℝ)) → ℝ :=
    Sum.elim C.shareA C.shareB
  have hX_meas : ∀ s, Measurable (X s) := fun s ↦ by
    cases s with
    | inl i => exact measurable_shareA C i
    | inr i => exact measurable_shareB C i
  let E : Fin N ⊕ Fin N → QuantSpace N → ℝ := fun s ω ↦ quantError Δ (X s ω.1) (ω.2 s)
  obtain ⟨hIndep, hE_indep, hE_law⟩ := cryptoLemma_prod_family P₀ hΔ (W := id) (X := X)
    aemeasurable_id (fun s ↦ (hX_meas s).aemeasurable)
  have hIndep_fst : IndepFun (Prod.fst : QuantSpace N → _) (fun ω s ↦ E s ω) P :=
    hIndep.comp measurable_fst measurable_id
  have hE_vec : HasLaw (fun ω s ↦ E s ω) μPi P := (iIndepFun_iff_hasLaw_pi_pi hE_law).mp hE_indep
  let Φ : QuantSpace N → QuantSpace N := fun ω ↦ (ω.1, fun s ↦ E s ω)
  have hΦ_meas : Measurable Φ := measurable_fst.prodMk (measurable_pi_iff.mpr fun s ↦
    (measurable_quantError Δ).comp (((hX_meas s).comp measurable_fst).prodMk
      ((measurable_pi_apply s).comp measurable_snd)))
  have hΦ_map : P.map Φ = P := by
    have hfst_map : P.map Prod.fst = P₀ := by
      rw [hP_eq, Measure.map_fst_prod, measure_univ, one_smul]
    rw [show Φ = fun ω ↦ (ω.1, fun s ↦ E s ω) from rfl,
      (indepFun_iff_map_prod_eq_prod_map_map measurable_fst.aemeasurable
        hE_vec.aemeasurable).mp hIndep_fst, hfst_map, hE_vec.map_eq, hP_eq]
  let F : QuantSpace N → ℝ := fun ω ↦
    ((ω.1.1.1 * ω.1.1.2 - (C.withDecoder d 0).decodedOutput ω.1) +
      ∑ i : Fin N, ((d i * C.shareB i ω.1) * ω.2 (Sum.inl i) +
        (d i * C.shareA i ω.1) * ω.2 (Sum.inr i) +
        (-d i) * (ω.2 (Sum.inl i) * ω.2 (Sum.inr i)))) ^ 2
  have hF_comp : ∀ ω : QuantSpace N,
      (ω.1.1.1 * ω.1.1.2 - C.quantDecodedOutput Δ d ω) ^ 2 = F (Φ ω) := fun ω ↦ by
    dsimp only [F, Φ, E, X]; congr 1
    simp only [CodingScheme.quantDecodedOutput_apply, CodingScheme.quantShareA_apply,
      CodingScheme.quantShareB_apply, CodingScheme.decodedOutput_apply, CodingScheme.withDecoder_a,
      CodingScheme.withDecoder_b, CodingScheme.withDecoder_w, CodingScheme.withDecoder_w₀,
      add_zero, sub_eq_add_neg, Sum.elim_inl, Sum.elim_inr]
    rw [show -(∑ i : Fin N, d i * (subtractiveQuantize Δ (C.shareA i ω.1) (ω.2 (Sum.inl i)) *
        subtractiveQuantize Δ (C.shareB i ω.1) (ω.2 (Sum.inr i)))) =
        -(∑ i : Fin N, d i * ((C.a i * ω.1.1.1 + ω.1.2.1 i) * (C.b i * ω.1.1.2 + ω.1.2.2 i))) +
        ∑ i : Fin N, ((d i * C.shareB i ω.1) * quantError Δ (C.shareA i ω.1) (ω.2 (Sum.inl i)) +
          (d i * C.shareA i ω.1) * quantError Δ (C.shareB i ω.1) (ω.2 (Sum.inr i)) +
          -d i * (quantError Δ (C.shareA i ω.1) (ω.2 (Sum.inl i)) *
            quantError Δ (C.shareB i ω.1) (ω.2 (Sum.inr i)))) by
      rw [← Finset.sum_neg_distrib, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [subtractiveQuantize_eq_sub_quantError, subtractiveQuantize_eq_sub_quantError,
        CodingScheme.shareA_apply, CodingScheme.shareB_apply]; ring]
    ring
  have hμU_lp : MemLp id 2 μU := by
    refine MemLp.of_bound aestronglyMeasurable_id (Δ / 2) ?_
    filter_upwards [TauCeti.Probability.ae_mem_Ioc_uniformMeasure] with y hy
    rw [id_eq, Real.norm_eq_abs]; exact abs_le.2 ⟨by linarith [hy.1], hy.2⟩
  have hμU_0 : ∫ y : ℝ, y ∂μU = 0 := by
    rw [TauCeti.Probability.integral_id_uniformMeasure (by linarith)]; ring
  have hμU_sq : ∫ y : ℝ, y ^ 2 ∂μU = Δ ^ 2 / 12 := by
    have hv := TauCeti.Probability.variance_id_uniformMeasure (a := -Δ / 2) (b := Δ / 2)
      (by linarith)
    rw [variance_eq_sub hμU_lp] at hv
    simp only [id_eq, Pi.pow_apply, hμU_0, zero_pow two_ne_zero, sub_zero] at hv
    linarith [show (Δ / 2 - -Δ / 2) ^ 2 / 12 = Δ ^ 2 / 12 by ring]
  have hF_int : Integrable F P := by
    have hU0 : MemLp (fun ω : QuantSpace N ↦
        ω.1.1.1 * ω.1.1.2 - (C.withDecoder d 0).decodedOutput ω.1) 2 P := by
      have hm := (C.withDecoder d 0).memLp_sub_decodedOutput (by simpa using hSm) hA hB
      simpa [hP_eq, P₀, CodingScheme.jointMeasure_def] using
        hm.mul_prod (memLp_const (1 : ℝ) (μ := μPi))
    have hcoord (s : Fin N ⊕ Fin N) : MemLp (fun e : Fin N ⊕ Fin N → ℝ ↦ e s) 2 μPi :=
      hμU_lp.comp_measurePreserving (MeasureTheory.measurePreserving_eval (fun _ ↦ μU) s)
    have hterm (i : Fin N) : MemLp (fun ω : QuantSpace N ↦
        (d i * C.shareB i ω.1) * ω.2 (Sum.inl i) + (d i * C.shareA i ω.1) * ω.2 (Sum.inr i) +
        (-d i) * (ω.2 (Sum.inl i) * ω.2 (Sum.inr i))) 2 P := by
      have h1 : MemLp (fun ω : QuantSpace N ↦ (d i * C.shareB i ω.1) * ω.2 (Sum.inl i)) 2 P :=
        ((C.memLp_shareB hSm hB i).const_mul (d i)).mul_prod (hcoord (Sum.inl i))
      have h2 : MemLp (fun ω : QuantSpace N ↦ (d i * C.shareA i ω.1) * ω.2 (Sum.inr i)) 2 P :=
        ((C.memLp_shareA hSm hA i).const_mul (d i)).mul_prod (hcoord (Sum.inr i))
      have hprod_e : MemLp (fun e : Fin N ⊕ Fin N → ℝ ↦ e (Sum.inl i) * e (Sum.inr i)) 2 μPi := by
        have hind := (ProbabilityTheory.iIndepFun_pi (X := fun _ (y : ℝ) ↦ y) (μ := fun _ ↦ μU)
          (fun _ ↦ aemeasurable_id)).indepFun (by simp : Sum.inl i ≠ Sum.inr i)
        have hl : HasLaw (fun e : Fin N ⊕ Fin N → ℝ ↦ (e (Sum.inl i), e (Sum.inr i)))
            (μU.prod μU) μPi := by
          have hl1 := (MeasureTheory.measurePreserving_eval
            (fun _ : Fin N ⊕ Fin N ↦ μU) (Sum.inl i)).hasLaw
          have hl2 := (MeasureTheory.measurePreserving_eval
            (fun _ : Fin N ⊕ Fin N ↦ μU) (Sum.inr i)).hasLaw
          refine ⟨hl1.aemeasurable.prodMk hl2.aemeasurable, ?_⟩
          rw [(indepFun_iff_map_prod_eq_prod_map_map hl1.aemeasurable hl2.aemeasurable).mp hind,
            hl1.map_eq, hl2.map_eq]
        have hprod_lp := hμU_lp.mul_prod hμU_lp
        exact (memLp_map_measure_iff (hl.map_eq.symm ▸ hprod_lp.aestronglyMeasurable)
          hl.aemeasurable).mp (hl.map_eq ▸ hprod_lp)
      exact (h1.add h2).add ((memLp_const (-d i) (μ := P₀)).mul_prod hprod_e)
    exact (hU0.add (memLp_finsetSum Finset.univ fun i _ ↦ hterm i)).integrable_sq
  rw [CodingScheme.quantizedLMSE_def, integral_congr_ae (Filter.Eventually.of_forall hF_comp)]
  have hpush : ∫ ω, F (Φ ω) ∂P = ∫ ω, F ω ∂P := by
    have h := integral_map hΦ_meas.aemeasurable (hΦ_map.symm ▸ hF_int.aestronglyMeasurable)
    rw [hΦ_map] at h; exact h.symm
  rw [hpush, hP_eq, integral_prod _ hF_int]
  have hinner (ω₀ : (ℝ × ℝ) × ((Fin N → ℝ) × (Fin N → ℝ))) :
      ∫ e, F (ω₀, e) ∂μPi =
        (ω₀.1.1 * ω₀.1.2 - (C.withDecoder d 0).decodedOutput ω₀) ^ 2 +
          ∑ i : Fin N, d i ^ 2 *
            ((C.shareA i ω₀ ^ 2 + C.shareB i ω₀ ^ 2) * (Δ ^ 2 / 12) + (Δ ^ 2 / 12) ^ 2) := by
    have h := integral_pi_quantPoly hμU_lp hμU_0 hμU_sq
      (ω₀.1.1 * ω₀.1.2 - (C.withDecoder d 0).decodedOutput ω₀)
      (fun i ↦ d i * C.shareB i ω₀) (fun i ↦ d i * C.shareA i ω₀) (fun i ↦ -d i)
    dsimp only [F] at h ⊢
    rw [h]; congr 1; refine Finset.sum_congr rfl fun i _ ↦ by ring
  rw [integral_congr_ae (Filter.Eventually.of_forall hinner)]
  have hP0_dec : (C.withDecoder d 0).jointMeasure μA μB = P₀ := by
    simp [P₀, CodingScheme.jointMeasure_def]
  have hlmse_int : Integrable (fun ω₀ ↦
      (ω₀.1.1 * ω₀.1.2 - (C.withDecoder d 0).decodedOutput ω₀) ^ 2) P₀ :=
    hP0_dec ▸ (C.withDecoder d 0).integrable_sq_sub_decodedOutput (by simpa using hSm) hA hB
  have hterm_int (i : Fin N) : Integrable (fun ω₀ ↦ d i ^ 2 *
      ((C.shareA i ω₀ ^ 2 + C.shareB i ω₀ ^ 2) * (Δ ^ 2 / 12) + (Δ ^ 2 / 12) ^ 2)) P₀ :=
    ((((C.memLp_shareA hSm hA i).integrable_sq.add
      (C.memLp_shareB hSm hB i).integrable_sq).mul_const _).add (integrable_const _)).const_mul _
  rw [integral_add hlmse_int (integrable_finsetSum Finset.univ fun i _ ↦ hterm_int i),
    integral_finsetSum Finset.univ fun i _ ↦ hterm_int i,
    CodingScheme.lmse_def, hP0_dec]
  congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_const_mul,
    integral_add (f := fun ω₀ ↦ (C.shareA i ω₀ ^ 2 + C.shareB i ω₀ ^ 2) * (Δ ^ 2 / 12))
      (((C.memLp_shareA hSm hA i).integrable_sq.add
        (C.memLp_shareB hSm hB i).integrable_sq).mul_const _) (integrable_const _),
    integral_mul_const, integral_add (C.memLp_shareA hSm hA i).integrable_sq
      (C.memLp_shareB hSm hB i).integrable_sq,
    integral_const, probReal_univ, smul_eq_mul, one_mul]

end QuantizedModel

/-! ### 2. Shared Quantizer Rate Utilities -/

section RateUtils

/-- Standard Gaussian `N(0, 1)` satisfies Assumption 2.1 with `η = 1`. -/
lemma isInputDist_gaussianReal_zero_one : IsInputDist 1 (gaussianReal 0 1) := by
  rw [isInputDist_iff]
  refine ⟨inferInstance, memLp_id_gaussianReal 2, integral_id_gaussianReal, ?_⟩
  rw [TauCeti.Probability.integral_sq_gaussianReal 0 1]; norm_num

private lemma indepFun_inputA_noiseR {N : ℕ} (C : CodingScheme N) (μA μB : Measure ℝ)
    [IsProbabilityMeasure μA] [IsProbabilityMeasure μB] (i : Fin N) :
    IndepFun (fun ω₀ : (ℝ × ℝ) × ((Fin N → ℝ) × (Fin N → ℝ)) ↦ ω₀.1.1)
      (fun ω₀ : (ℝ × ℝ) × ((Fin N → ℝ) × (Fin N → ℝ)) ↦ ω₀.2.1 i)
      (C.jointMeasure μA μB) := by
  have hprod : IndepFun (Prod.fst : (ℝ × ℝ) × ((Fin N → ℝ) × (Fin N → ℝ)) → ℝ × ℝ)
      (Prod.snd : (ℝ × ℝ) × ((Fin N → ℝ) × (Fin N → ℝ)) → (Fin N → ℝ) × (Fin N → ℝ))
      (C.jointMeasure μA μB) := by
    rw [CodingScheme.jointMeasure_def,
      indepFun_iff_map_prod_eq_prod_map_map measurable_fst.aemeasurable measurable_snd.aemeasurable]
    have hfst : ((μA.prod μB).prod (C.μR.prod C.μS)).map Prod.fst = μA.prod μB := by
      rw [Measure.map_fst_prod, measure_univ, one_smul]
    have hsnd : ((μA.prod μB).prod (C.μR.prod C.μS)).map Prod.snd = C.μR.prod C.μS := by
      rw [Measure.map_snd_prod, measure_univ, one_smul]
    rw [hfst, hsnd]; exact Measure.map_id
  exact hprod.comp measurable_fst ((measurable_pi_apply i).comp measurable_fst)

/-- Step-size variance lower bound from `M`-bit discrete quantized entropy of `C.shareA i`
on standard Gaussian inputs whenever `C.a i ≠ 0` (`precision.tex:47, 97`). -/
theorem quantizer_step_lower_bound_of_shareA {N : ℕ} (C : CodingScheme N) {i : Fin N}
    (hai : C.a i ≠ 0) {Δ M : ℝ} (hΔ : 0 < Δ) (hM : 0 ≤ M) (u : ℝ)
    (hH : InformationTheory.shannonEntropyRV
        (fun ω₀ ↦ latticeBucket Δ (C.shareA i ω₀ - u))
        (C.jointMeasure (gaussianReal 0 1) (gaussianReal 0 1)) ≤
      ENNReal.ofReal (M * Real.log 2)) :
    C.a i ^ 2 * (Real.pi * Real.exp 1 / 6) * (2 : ℝ) ^ (-2 * M) ≤ Δ ^ 2 / 12 := by
  let P₀ := C.jointMeasure (gaussianReal 0 1) (gaussianReal 0 1)
  have _ : IsProbabilityMeasure P₀ :=
    C.isProbabilityMeasure_jointMeasure (gaussianReal 0 1) (gaussianReal 0 1)
  have hmapA : P₀.map (fun ω₀ ↦ ω₀.1.1) = gaussianReal 0 1 := by
    rw [show (fun ω₀ : (ℝ × ℝ) × ((Fin N → ℝ) × (Fin N → ℝ)) ↦ ω₀.1.1) =
        Prod.fst ∘ Prod.fst from rfl, ← Measure.map_map measurable_fst measurable_fst]
    simp [P₀, CodingScheme.jointMeasure_def, Measure.map_fst_prod]
  have habs : 0 < |C.a i| := abs_pos.mpr hai
  let sgn : ℝ := if 0 < C.a i then 1 else -1
  have hsgn_eq : C.a i = |C.a i| * sgn := by
    dsimp only [sgn]; split_ifs with h
    · rw [abs_of_pos h, mul_one]
    · rw [abs_of_nonpos (le_of_not_gt h)]; ring
  have hmap_sgnA : P₀.map (fun ω₀ ↦ sgn * ω₀.1.1) = gaussianReal 0 1 := by
    have hm1 : Measurable (fun x : ℝ ↦ sgn * x) := by fun_prop
    rw [show (fun ω₀ : (ℝ × ℝ) × ((Fin N → ℝ) × (Fin N → ℝ)) ↦ sgn * ω₀.1.1) =
        (fun x : ℝ ↦ sgn * x) ∘ (fun ω₀ ↦ ω₀.1.1) from rfl,
      ← Measure.map_map hm1 measurable_fst.fst, hmapA]
    dsimp only [sgn]; split_ifs
    · simp
    · rw [gaussianReal_map_const_mul (-1 : ℝ)]; simp
  have hshare : (fun ω₀ ↦ latticeBucket (Δ / |C.a i|)
      (sgn * ω₀.1.1 + ω₀.2.1 i / |C.a i| - u / |C.a i|)) =
      (fun ω₀ ↦ latticeBucket Δ (C.shareA i ω₀ - u)) := funext fun ω₀ ↦ by
    rw [latticeBucket_def, latticeBucket_def, CodingScheme.shareA_apply]
    congr 1
    have hnum : (sgn * ω₀.1.1 + ω₀.2.1 i / |C.a i| - u / |C.a i|) / (Δ / |C.a i|) =
        (C.a i * ω₀.1.1 + ω₀.2.1 i - u) / Δ := by
      conv_rhs => rw [hsgn_eq]
      field_simp [habs.ne', hΔ.ne']
    linarith
  have hind : IndepFun (fun ω₀ : (ℝ × ℝ) × ((Fin N → ℝ) × (Fin N → ℝ)) ↦ sgn * ω₀.1.1)
      (fun ω₀ ↦ ω₀.2.1 i / |C.a i|) P₀ :=
    (indepFun_inputA_noiseR C (gaussianReal 0 1) (gaussianReal 0 1) i).comp
      (measurable_const.mul measurable_id) (measurable_id.div_const _)
  have hstep := (quantizer_step_lower_bound_add
    (P := P₀) (A := fun ω₀ ↦ sgn * ω₀.1.1) (W := fun ω₀ ↦ ω₀.2.1 i / |C.a i|)
    ((measurable_const.mul measurable_fst.fst).aemeasurable)
    ((((measurable_pi_apply i).comp measurable_snd.fst).div_const _).aemeasurable)
    hind (hmap_sgnA ▸ hasDiffEntropyDensity_gaussianReal_zero_one)
    (div_pos hΔ habs) (u / |C.a i|) hM (hshare ▸ hH)).2
  have hexp : Real.exp (2 * (2⁻¹ * Real.log (2 * Real.pi * Real.exp 1))) / 12 =
      Real.pi * Real.exp 1 / 6 := by
    rw [show 2 * (2⁻¹ * Real.log (2 * Real.pi * Real.exp 1)) =
      Real.log (2 * Real.pi * Real.exp 1) by ring,
      Real.exp_log (by positivity : (0 : ℝ) < 2 * Real.pi * Real.exp 1)]; ring
  rw [hexp, div_pow, sq_abs] at hstep
  have hmul := mul_le_mul_of_nonneg_left hstep (sq_nonneg (C.a i))
  have hrhs : C.a i ^ 2 * (Δ ^ 2 / C.a i ^ 2 / 12) = Δ ^ 2 / 12 := by
    field_simp [hai]
  linarith [show C.a i ^ 2 * (Real.pi * Real.exp 1 / 6 * (2 : ℝ) ^ (-2 * M)) =
    C.a i ^ 2 * (Real.pi * Real.exp 1 / 6) * (2 : ℝ) ^ (-2 * M) by ring]

/-- `log₂(1 / δ) → +∞` as `δ → 0⁺`. -/
lemma tendsto_log_inv_div_log_two :
    Tendsto (fun δ : ℝ ↦ Real.log (1 / δ) / Real.log 2) (𝓝[>] 0) atTop := by
  have hinv : Tendsto (fun δ : ℝ ↦ (1 : ℝ) / δ) (𝓝[>] 0) atTop := by
    simpa only [one_div] using tendsto_inv_nhdsGT_zero
  exact (Real.tendsto_log_atTop.comp hinv).atTop_div_const (Real.log_pos one_lt_two)

/-- `2 ^ (-K log₂(1 / δ)) = δ ^ K` for `δ > 0`. -/
lemma two_rpow_neg_K_log2 {K δ : ℝ} (hδ : 0 < δ) :
    (2 : ℝ) ^ (-(K * (Real.log (1 / δ) / Real.log 2))) = δ ^ K := by
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  rw [Real.rpow_def_of_pos zero_lt_two, Real.rpow_def_of_pos hδ]
  congr 1; rw [one_div, Real.log_inv]; field_simp [hlog2]

/-- `δ ^ r → 0` as `δ → 0⁺` for any `r > 0`. -/
lemma tendsto_rpow_nhdsGT_zero {r : ℝ} (hr : 0 < r) :
    Tendsto (fun δ : ℝ ↦ δ ^ r) (𝓝[>] 0) (𝓝 0) := by
  have h := ((Real.continuous_rpow_const hr.le).tendsto 0).mono_left
    (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
  rwa [Real.zero_rpow hr.ne'] at h

end RateUtils

/-! ### 3. Precision Lower Bound `≥ 3/2` for the Layered Scheme -/

section LayeredLowerBound

/-- Reduced quadratic form lower-bounding the unquantized MSE of `layeredScheme`
(`precision.tex:105`). -/
def precisionQuad (x α₁ dbar dt1 : ℝ) : ℝ :=
  (dbar + dt1 - 1) ^ 2 + 2 * (dbar * (x + α₁) + x * dt1) ^ 2 +
    (dbar * (x + α₁) ^ 2 + x ^ 2 * dt1) ^ 2

lemma precisionQuad_def (x α₁ dbar dt1 : ℝ) :
    precisionQuad x α₁ dbar dt1 =
      (dbar + dt1 - 1) ^ 2 + 2 * (dbar * (x + α₁) + x * dt1) ^ 2 +
        (dbar * (x + α₁) ^ 2 + x ^ 2 * dt1) ^ 2 := by rfl

/-- Dropping the independent `R₂, …, R_t` and `S₂, …, S_t` noise layers lower-bounds the
unquantized LMSE of `layeredScheme` by `precisionQuad` (`precision.tex:88-91`). -/
theorem layeredScheme_lmse_ge_precisionQuad {t : ℕ} {x α₁ α₂ : ℝ}
    {μ₁ μA μB : Measure ℝ} [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μA]
    [IsProbabilityMeasure μB] (hμ₁_lp : MemLp id 2 μ₁) (hμ₁_0 : ∫ y, y ∂μ₁ = 0)
    (hμ₁_sq : ∫ y, y ^ 2 ∂μ₁ = 1) (hA_lp : MemLp id 2 μA) (hB_lp : MemLp id 2 μB)
    (hA0 : ∫ y, y ∂μA = 0) (hB0 : ∫ y, y ∂μB = 0) (hA2 : ∫ y, y ^ 2 ∂μA = 1)
    (hB2 : ∫ y, y ^ 2 ∂μB = 1) (d : Fin (t + 1) → ℝ) :
    let C := layeredScheme (t + 1) t x α₁ α₂ μ₁
    let dbar := ∑ j : Fin t, d ⟨j.1, Nat.lt_succ_of_lt j.2⟩
    let dt1 := d ⟨t, Nat.lt_succ_self t⟩
    precisionQuad x α₁ dbar dt1 ≤ (C.withDecoder d 0).lmse μA μB := by
  intro C dbar dt1
  have hZm := layeredScheme_isZeroMean (N := t + 1) (t := t) (x := x) (α₁ := α₁) (α₂ := α₂)
    hμ₁_lp hμ₁_0 hμ₁_sq
  have hSm := layeredScheme_hasFiniteSecondMoment (N := t + 1) (t := t) (x := x) (α₁ := α₁)
    (α₂ := α₂) hμ₁_lp hμ₁_0 hμ₁_sq
  have hlmse := (C.withDecoder d 0).lmse_eq_accNoiseCov (by simpa using hZm) (by simpa using hSm)
    hA_lp hB_lp hA0 hB0 hA2 hB2
  have hacc_eq : (C.withDecoder d 0).accNoiseCov 1 = C.accNoiseCov 1 := by
    ext i j; simp [CodingScheme.accNoiseCov_apply, CodingScheme.noiseCovR_apply,
      CodingScheme.noiseCovS_apply]
  rw [hacc_eq, CodingScheme.withDecoder_a, CodingScheme.withDecoder_b, CodingScheme.withDecoder_w,
    CodingScheme.withDecoder_w₀, accNoiseCov_quad_eq hμ₁_lp hμ₁_0 hμ₁_sq d] at hlmse
  have ha1 (i : Fin (t + 1)) : C.a i = 1 := by
    simp [C, show i.1 ≤ t from Nat.lt_succ_iff.mp i.2]
  have hb1 (i : Fin (t + 1)) : C.b i = 1 := by
    simp [C, show i.1 ≤ t from Nat.lt_succ_iff.mp i.2]
  have hdot : d ⬝ᵥ (fun i ↦ C.a i * C.b i) = dbar + dt1 := by
    simp only [dotProduct, ha1, hb1, mul_one]
    exact sum_finN_le_t (Nat.lt_succ_self t) (fun i hi ↦ by omega)
  have hL0 (i : Fin (t + 1)) :
      layeredMatrix (t + 1) t x α₁ α₂ i ⟨0, Nat.zero_lt_succ t⟩ =
        if i.1 < t then x + α₁ else x := by
    by_cases hi : i.1 < t
    · rw [layeredMatrix_apply_lt x α₁ α₂ hi]; simp [hi]
    · rw [layeredMatrix_apply_eq x α₁ α₂ (by omega)]; simp [hi]
  have hsum_k0 : ∑ i : Fin (t + 1), d i * C.a i *
      layeredMatrix (t + 1) t x α₁ α₂ i ⟨0, Nat.zero_lt_succ t⟩ =
      dbar * (x + α₁) + x * dt1 := by
    rw [sum_finN_le_t (Nat.lt_succ_self t) (fun i hi ↦ by omega)]
    simp only [ha1, mul_one, hL0, Fin.is_lt, ↓reduceIte, lt_irrefl]
    rw [Finset.sum_mul]; dsimp only [dbar, dt1]; ring
  have hsum_00 : ∑ i : Fin (t + 1), d i *
      layeredMatrix (t + 1) t x α₁ α₂ i ⟨0, Nat.zero_lt_succ t⟩ *
      layeredMatrix (t + 1) t x α₁ α₂ i ⟨0, Nat.zero_lt_succ t⟩ =
      dbar * (x + α₁) ^ 2 + x ^ 2 * dt1 := by
    rw [sum_finN_le_t (Nat.lt_succ_self t) (fun i hi ↦ by omega)]
    simp only [hL0, Fin.is_lt, ↓reduceIte, lt_irrefl]
    rw [show ∑ j : Fin t, d ⟨j.1, Nat.lt_succ_of_lt j.2⟩ * (x + α₁) * (x + α₁) =
        dbar * (x + α₁) ^ 2 by
      dsimp only [dbar]; rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring]
    dsimp only [dt1]; ring
  have hk_ge : (dbar * (x + α₁) + x * dt1) ^ 2 ≤
      ∑ k : Fin (t + 1), (∑ i : Fin (t + 1), d i * C.a i *
        layeredMatrix (t + 1) t x α₁ α₂ i k) ^ 2 := by
    rw [← hsum_k0]
    exact Finset.single_le_sum
      (f := fun k : Fin (t + 1) ↦ (∑ i : Fin (t + 1), d i * C.a i *
        layeredMatrix (t + 1) t x α₁ α₂ i k) ^ 2)
      (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ (⟨0, Nat.zero_lt_succ t⟩ : Fin (t + 1)))
  have h00_ge : (dbar * (x + α₁) ^ 2 + x ^ 2 * dt1) ^ 2 ≤
      ∑ p : Fin (t + 1), ∑ q : Fin (t + 1), (∑ i : Fin (t + 1), d i *
        layeredMatrix (t + 1) t x α₁ α₂ i p * layeredMatrix (t + 1) t x α₁ α₂ i q) ^ 2 := by
    rw [← hsum_00]
    exact le_trans
      (Finset.single_le_sum
        (f := fun q : Fin (t + 1) ↦ (∑ i : Fin (t + 1), d i *
          layeredMatrix (t + 1) t x α₁ α₂ i ⟨0, Nat.zero_lt_succ t⟩ *
          layeredMatrix (t + 1) t x α₁ α₂ i q) ^ 2)
        (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ (⟨0, Nat.zero_lt_succ t⟩ : Fin (t + 1))))
      (Finset.single_le_sum
        (f := fun p : Fin (t + 1) ↦ ∑ q : Fin (t + 1), (∑ i : Fin (t + 1), d i *
          layeredMatrix (t + 1) t x α₁ α₂ i p * layeredMatrix (t + 1) t x α₁ α₂ i q) ^ 2)
        (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
        (Finset.mem_univ (⟨0, Nat.zero_lt_succ t⟩ : Fin (t + 1))))
  rw [precisionQuad_def, hlmse, hdot]
  have h1 : (dbar + dt1 - 1) ^ 2 * (1 : ℝ) ^ 2 = (dbar + dt1 - 1) ^ 2 := by ring
  have h2 : (0 : ℝ) ^ 2 = 0 := by ring
  rw [h1, h2, add_zero, mul_one, add_assoc]
  exact add_le_add le_rfl (add_le_add (mul_le_mul_of_nonneg_left hk_ge zero_le_two) h00_ge)

/-- Exact minimum of `precisionQuad x α₁` over `(dbar, dt1) ∈ ℝ²` (`precision.tex:92`). -/
theorem precisionQuad_ge_exact {x α₁ : ℝ} (dbar dt1 : ℝ) :
    2 * x ^ 2 * (x + α₁) ^ 2 /
        (α₁ ^ 2 * (2 * x ^ 2 + 1) + 4 * α₁ * (x + x ^ 3) + 2 * (x ^ 2 + 1) ^ 2) ≤
      precisionQuad x α₁ dbar dt1 := by
  let A : ℝ := 2 + (2 * x + α₁) ^ 2
  let B : ℝ := 2 * x ^ 2 * (x + α₁) ^ 2
  let u : ℝ := dbar + dt1
  let v : ℝ := α₁ * dbar
  have hA : 0 < A := by positivity
  have hAB : 0 < A + B := by positivity
  have hden : α₁ ^ 2 * (2 * x ^ 2 + 1) + 4 * α₁ * (x + x ^ 3) + 2 * (x ^ 2 + 1) ^ 2 = A + B := by
    dsimp only [A, B]; ring
  rw [hden, precisionQuad_def]
  have hid : (dbar + dt1 - 1) ^ 2 + 2 * (dbar * (x + α₁) + x * dt1) ^ 2 +
      (dbar * (x + α₁) ^ 2 + x ^ 2 * dt1) ^ 2 - B / (A + B) =
      (A + B) / A * (u - A / (A + B)) ^ 2 +
        A * (v + (2 * x + (2 * x + α₁) * x ^ 2) / A * u) ^ 2 := by
    field_simp [hA.ne', hAB.ne']; dsimp only [A, B, u, v]; ring
  have hnn : 0 ≤ (A + B) / A * (u - A / (A + B)) ^ 2 +
      A * (v + (2 * x + (2 * x + α₁) * x ^ 2) / A * u) ^ 2 := by positivity
  linarith

/-- Exact excess of `precisionQuad` above the infinite-precision optimum `x⁴ / (x² + 1)²`
(`precision.tex:92-95`). -/
theorem precisionQuad_sub_opt_ge {x α₁ : ℝ} (dbar dt1 : ℝ) :
    (4 * x ^ 3 * (x ^ 2 + 1) * α₁ + x ^ 2 * (3 * x ^ 2 + 2) * α₁ ^ 2) /
        ((x ^ 2 + 1) ^ 2 *
          (α₁ ^ 2 * (2 * x ^ 2 + 1) + 4 * α₁ * (x + x ^ 3) + 2 * (x ^ 2 + 1) ^ 2)) ≤
      precisionQuad x α₁ dbar dt1 - x ^ 4 / (x ^ 2 + 1) ^ 2 := by
  let D : ℝ := α₁ ^ 2 * (2 * x ^ 2 + 1) + 4 * α₁ * (x + x ^ 3) + 2 * (x ^ 2 + 1) ^ 2
  have hD : 0 < D := by
    have : D = 2 + (2 * x + α₁) ^ 2 + 2 * x ^ 2 * (x + α₁) ^ 2 := by dsimp only [D]; ring
    rw [this]; positivity
  have h1 : 0 < (x ^ 2 + 1) ^ 2 := by positivity
  have hdiff : 2 * x ^ 2 * (x + α₁) ^ 2 / D - x ^ 4 / (x ^ 2 + 1) ^ 2 =
      (4 * x ^ 3 * (x ^ 2 + 1) * α₁ + x ^ 2 * (3 * x ^ 2 + 2) * α₁ ^ 2) /
        ((x ^ 2 + 1) ^ 2 * D) := by
    field_simp [hD.ne', h1.ne']; dsimp only [D]; ring
  linarith [precisionQuad_ge_exact (x := x) (α₁ := α₁) dbar dt1]

/-- First lower-bound step (`precision.tex:97`): sufficiently small excess error `δ` forces
`α₁ < 1` and `α₁ ≤ c' * δ`. -/
theorem alpha1_le_of_precisionQuad_le {x : ℝ} (hx : 0 < x) :
    ∃ δ₀ c' : ℝ, 0 < δ₀ ∧ 0 < c' ∧
      ∀ {δ α₁ dbar dt1 : ℝ}, 0 < δ → δ < δ₀ → 0 < α₁ →
        precisionQuad x α₁ dbar dt1 ≤ x ^ 4 / (1 + x ^ 2) ^ 2 + δ →
        α₁ < 1 ∧ α₁ ≤ c' * δ := by
  let D₁ : ℝ := (2 * x ^ 2 + 1) + 4 * (x + x ^ 3) + 2 * (x ^ 2 + 1) ^ 2
  have hD₁ : 0 < D₁ := by positivity
  let δ₀ : ℝ := x ^ 2 * (3 * x ^ 2 + 2) / ((x ^ 2 + 1) ^ 2 * D₁)
  let c' : ℝ := (x ^ 2 + 1) * D₁ / (4 * x ^ 3)
  refine ⟨δ₀, c', by positivity, by positivity, ?_⟩
  intro δ α₁ dbar dt1 hδ hδlt hα₁ hquad
  let D : ℝ := α₁ ^ 2 * (2 * x ^ 2 + 1) + 4 * α₁ * (x + x ^ 3) + 2 * (x ^ 2 + 1) ^ 2
  have hD : 0 < D := by
    have : D = 2 + (2 * x + α₁) ^ 2 + 2 * x ^ 2 * (x + α₁) ^ 2 := by dsimp only [D]; ring
    rw [this]; positivity
  have hexcess : (4 * x ^ 3 * (x ^ 2 + 1) * α₁ + x ^ 2 * (3 * x ^ 2 + 2) * α₁ ^ 2) /
      ((x ^ 2 + 1) ^ 2 * D) ≤ δ := by
    have h := precisionQuad_sub_opt_ge (x := x) (α₁ := α₁) dbar dt1
    rw [show (1 + x ^ 2) ^ 2 = (x ^ 2 + 1) ^ 2 by ring] at hquad
    linarith
  have hxx : 0 ≤ x + x ^ 3 := by positivity
  have hx2 : 0 ≤ 2 * x ^ 2 + 1 := by positivity
  have hx1 : 0 ≤ (x ^ 2 + 1) ^ 2 := by positivity
  have hα₁_lt1 : α₁ < 1 := by
    by_contra hge; push Not at hge
    have hD_le : D ≤ α₁ ^ 2 * D₁ := by
      have hsq : 1 ≤ α₁ ^ 2 := by nlinarith
      have hlin : α₁ ≤ α₁ ^ 2 := by nlinarith
      dsimp only [D, D₁]; nlinarith
    have hnum_ge : x ^ 2 * (3 * x ^ 2 + 2) * α₁ ^ 2 ≤
        4 * x ^ 3 * (x ^ 2 + 1) * α₁ + x ^ 2 * (3 * x ^ 2 + 2) * α₁ ^ 2 := by
      linarith [show (0 : ℝ) ≤ 4 * x ^ 3 * (x ^ 2 + 1) * α₁ by positivity]
    have hge_δ₀ : δ₀ ≤ (4 * x ^ 3 * (x ^ 2 + 1) * α₁ + x ^ 2 * (3 * x ^ 2 + 2) * α₁ ^ 2) /
        ((x ^ 2 + 1) ^ 2 * D) := by
      calc δ₀ = x ^ 2 * (3 * x ^ 2 + 2) * α₁ ^ 2 / ((x ^ 2 + 1) ^ 2 * (α₁ ^ 2 * D₁)) := by
            dsimp only [δ₀]; field_simp [hα₁.ne', hD₁.ne', (by positivity : (x ^ 2 + 1) ^ 2 ≠ 0)]
        _ ≤ x ^ 2 * (3 * x ^ 2 + 2) * α₁ ^ 2 / ((x ^ 2 + 1) ^ 2 * D) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity)
              (mul_le_mul_of_nonneg_left hD_le (by positivity))
        _ ≤ _ := div_le_div_of_nonneg_right hnum_ge (by positivity)
    linarith
  have hD_le1 : D ≤ D₁ := by
    have hsq : α₁ ^ 2 ≤ 1 := by nlinarith
    dsimp only [D, D₁]; nlinarith
  have hlin_le : 4 * x ^ 3 * (x ^ 2 + 1) * α₁ / ((x ^ 2 + 1) ^ 2 * D₁) ≤ δ := by
    calc 4 * x ^ 3 * (x ^ 2 + 1) * α₁ / ((x ^ 2 + 1) ^ 2 * D₁)
        ≤ 4 * x ^ 3 * (x ^ 2 + 1) * α₁ / ((x ^ 2 + 1) ^ 2 * D) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity)
            (mul_le_mul_of_nonneg_left hD_le1 (by positivity))
      _ ≤ (4 * x ^ 3 * (x ^ 2 + 1) * α₁ + x ^ 2 * (3 * x ^ 2 + 2) * α₁ ^ 2) /
          ((x ^ 2 + 1) ^ 2 * D) :=
          div_le_div_of_nonneg_right (by linarith [show (0 : ℝ) ≤
            x ^ 2 * (3 * x ^ 2 + 2) * α₁ ^ 2 by positivity]) (by positivity)
      _ ≤ δ := hexcess
  refine ⟨hα₁_lt1, ?_⟩
  rw [div_le_iff₀ (by positivity)] at hlin_le
  rw [show c' * δ = δ * ((x ^ 2 + 1) * D₁) / (4 * x ^ 3) by dsimp only [c']; ring,
    le_div_iff₀ (by positivity : 0 < 4 * x ^ 3)]
  have hsimp : (x ^ 2 + 1) ^ 2 * D₁ = (x ^ 2 + 1) * ((x ^ 2 + 1) * D₁) := by ring
  rw [hsimp] at hlin_le
  nlinarith [show 0 < x ^ 2 + 1 by positivity]

/-- Quadratic gap bound showing that `precisionQuad` exceeds `x⁴ / (1 + x²)²` by a strictly
positive margin unless `|α₁ * dbar|` is bounded away from zero. -/
theorem precisionQuad_ge_gap_sub_sq (x α₁ dbar dt1 : ℝ) :
    x ^ 4 / (1 + x ^ 2) ^ 2 +
        (2 * x ^ 2 + 3 * x ^ 4 + 2 * x ^ 6) / ((2 + 2 * x ^ 2 + x ^ 4) * (1 + x ^ 2) ^ 2) -
        (2 + (2 * x + α₁) ^ 2) * (α₁ * dbar) ^ 2 ≤
      precisionQuad x α₁ dbar dt1 := by
  let u : ℝ := dbar + dt1
  let v : ℝ := α₁ * dbar
  have h1 : (x * u) ^ 2 / 2 - v ^ 2 ≤ (x * u + v) ^ 2 := by nlinarith [sq_nonneg (x * u + 2 * v)]
  have h2 : (x ^ 2 * u) ^ 2 / 2 - ((2 * x + α₁) * v) ^ 2 ≤ (x ^ 2 * u + (2 * x + α₁) * v) ^ 2 :=
    by nlinarith [sq_nonneg (x ^ 2 * u + 2 * (2 * x + α₁) * v)]
  have hS : 0 < 2 + 2 * x ^ 2 + x ^ 4 := by positivity
  have h1x : 0 < (1 + x ^ 2) ^ 2 := by positivity
  have hquad_u : (u - 1) ^ 2 + x ^ 2 * u ^ 2 + (x ^ 2 * u) ^ 2 / 2 -
      (x ^ 4 / (1 + x ^ 2) ^ 2 +
        (2 * x ^ 2 + 3 * x ^ 4 + 2 * x ^ 6) / ((2 + 2 * x ^ 2 + x ^ 4) * (1 + x ^ 2) ^ 2)) =
      (2 + 2 * x ^ 2 + x ^ 4) / 2 * (u - 2 / (2 + 2 * x ^ 2 + x ^ 4)) ^ 2 := by
    field_simp [hS.ne', h1x.ne']; ring
  have hnn : 0 ≤ (2 + 2 * x ^ 2 + x ^ 4) / 2 * (u - 2 / (2 + 2 * x ^ 2 + x ^ 4)) ^ 2 := by
    positivity
  have hrewrite : precisionQuad x α₁ dbar dt1 =
      (u - 1) ^ 2 + 2 * (x * u + v) ^ 2 + (x ^ 2 * u + (2 * x + α₁) * v) ^ 2 := by
    rw [precisionQuad_def]; dsimp only [u, v]; ring
  rw [hrewrite]; nlinarith

/-- Lower bound on `dbar²` (hence on `∑ i, d i²`) whenever `precisionQuad` is within `δ` of the
infinite-precision optimum (`precision.tex:135`). -/
theorem dbar_sq_ge_of_precisionQuad_le {x : ℝ} (hx : 0 < x) :
    ∃ δMax c₀ : ℝ, 0 < δMax ∧ 0 < c₀ ∧
      ∀ {δ α₁ dbar dt1 : ℝ}, 0 < δ → δ < δMax → 0 < α₁ →
        precisionQuad x α₁ dbar dt1 ≤ x ^ 4 / (1 + x ^ 2) ^ 2 + δ →
        c₀ / δ ^ 2 ≤ dbar ^ 2 := by
  obtain ⟨δ₀, c', hδ₀, hc', hα₁_bd⟩ := alpha1_le_of_precisionQuad_le hx
  let G : ℝ := (2 * x ^ 2 + 3 * x ^ 4 + 2 * x ^ 6) / ((2 + 2 * x ^ 2 + x ^ 4) * (1 + x ^ 2) ^ 2)
  have hG : 0 < G := by positivity
  let M : ℝ := 2 + (2 * x + 1) ^ 2
  have hM : 0 < M := by positivity
  refine ⟨min δ₀ (G / 2), G / (2 * M * c' ^ 2), lt_min hδ₀ (by positivity), by positivity, ?_⟩
  intro δ α₁ dbar dt1 hδ hδlt hα₁ hquad
  have hδ0 : δ < δ₀ := lt_of_lt_of_le hδlt (min_le_left _ _)
  have hδG : δ < G / 2 := lt_of_lt_of_le hδlt (min_le_right _ _)
  obtain ⟨hα₁_lt1, hα₁_le⟩ := hα₁_bd hδ hδ0 hα₁ hquad
  have hgap := precisionQuad_ge_gap_sub_sq x α₁ dbar dt1
  have hcoef : 2 + (2 * x + α₁) ^ 2 ≤ M := by dsimp only [M]; nlinarith
  have hprod : G / 2 ≤ M * (α₁ * dbar) ^ 2 :=
    le_trans (by dsimp only [G] at hδG ⊢; linarith) (mul_le_mul_of_nonneg_right hcoef (sq_nonneg _))
  have hv_ge : G / (2 * M) ≤ α₁ ^ 2 * dbar ^ 2 := by
    rw [div_le_iff₀ (by positivity : 0 < 2 * M)]
    linarith [show M * (α₁ * dbar) ^ 2 = M * (α₁ ^ 2 * dbar ^ 2) by ring]
  have hdbar_ge : G / (2 * M) ≤ (c' * δ) ^ 2 * dbar ^ 2 :=
    le_trans hv_ge (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hα₁.le hα₁_le 2) (sq_nonneg _))
  rw [show G / (2 * M * c' ^ 2) / δ ^ 2 = G / (2 * M) / (c' * δ) ^ 2 by
      field_simp [hM.ne', hc'.ne', hδ.ne'],
    div_le_iff₀ (by positivity : 0 < (c' * δ) ^ 2)]
  linarith [mul_comm ((c' * δ) ^ 2) (dbar ^ 2)]

/-- **Section 7 finite-precision lower bound (`precision.tex:137`)**: for the `N = t + 1` layered
scheme with any zero-mean unit-variance `L²` base noise law `μ₁` (including both `unitLaplace`
and the `ε`-DP noise of Corollary 2.2.1), achieving quantized MSE within `δ` of `x⁴ / (1 + x²)²`
on unit Gaussian inputs under an `M`-bit entropy budget requires
`M ≥ (3/2) log₂(1/δ) + C_lb` for all sufficiently small `δ` (with `δMax` and `C_lb` uniform
in `μ₁`, `α₁`, `α₂`, `Δ`, and `d`). -/
theorem precision_lower_bound {t : ℕ} (ht : 0 < t) {x : ℝ} (hx : 0 < x) :
    ∃ δMax C_lb : ℝ, 0 < δMax ∧
      ∀ {μ₁ : Measure ℝ} [IsProbabilityMeasure μ₁],
        MemLp id 2 μ₁ → ∫ y, y ∂μ₁ = 0 → ∫ y, y ^ 2 ∂μ₁ = 1 →
        ∀ {δ α₁ α₂ Δ M : ℝ} {d : Fin (t + 1) → ℝ},
          0 < δ → δ < δMax → 0 < α₁ → 0 < α₂ → 0 < Δ → 0 ≤ M →
          (∃ (i : Fin (t + 1)) (u : ℝ),
            InformationTheory.shannonEntropyRV
              (fun ω₀ ↦ latticeBucket Δ
                ((layeredScheme (t + 1) t x α₁ α₂ μ₁).shareA i ω₀ - u))
              ((layeredScheme (t + 1) t x α₁ α₂ μ₁).jointMeasure
                (gaussianReal 0 1) (gaussianReal 0 1)) ≤
            ENNReal.ofReal (M * Real.log 2)) →
          (layeredScheme (t + 1) t x α₁ α₂ μ₁).quantizedLMSE Δ d
            (gaussianReal 0 1) (gaussianReal 0 1) ≤ x ^ 4 / (1 + x ^ 2) ^ 2 + δ →
          (3 : ℝ) / 2 * (Real.log (1 / δ) / Real.log 2) + C_lb ≤ M := by
  obtain ⟨δMax, c₀, hδMax, hc₀, hdbar_bd⟩ := dbar_sq_ge_of_precisionQuad_le hx
  let cQ : ℝ := Real.pi * Real.exp 1 / 6
  have hcQ : 0 < cQ := by positivity [Real.pi_pos]
  let K_lb : ℝ := 2 * cQ * c₀ / (t : ℝ)
  have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr ht
  have hK_lb : 0 < K_lb := by positivity
  let C_lb : ℝ := Real.log K_lb / (2 * Real.log 2)
  refine ⟨δMax, C_lb, hδMax, ?_⟩
  intro μ₁ _ hμ₁_lp hμ₁_0 hμ₁_sq δ α₁ α₂ Δ M d hδ hδlt hα₁ _ hΔ hM ⟨i₀, u₀, hH⟩ hmse
  let C := layeredScheme (t + 1) t x α₁ α₂ μ₁
  let μG := gaussianReal 0 1
  have hZm := layeredScheme_isZeroMean (N := t + 1) (t := t) (x := x) (α₁ := α₁) (α₂ := α₂)
    hμ₁_lp hμ₁_0 hμ₁_sq
  have hSm := layeredScheme_hasFiniteSecondMoment (N := t + 1) (t := t) (x := x) (α₁ := α₁)
    (α₂ := α₂) hμ₁_lp hμ₁_0 hμ₁_sq
  have hG_lp : MemLp id 2 μG := memLp_id_gaussianReal 2
  have hG_0 : ∫ y, y ∂μG = 0 := integral_id_gaussianReal
  have hG_2 : ∫ y, y ^ 2 ∂μG = 1 := by
    rw [TauCeti.Probability.integral_sq_gaussianReal 0 1]; norm_num
  have hdecomp := C.quantizedLMSE_eq hSm hΔ d hG_lp hG_lp
  have hshare_ge (i : Fin (t + 1)) :
      2 ≤ (∫ ω₀, C.shareA i ω₀ ^ 2 ∂(C.jointMeasure μG μG)) +
        (∫ ω₀, C.shareB i ω₀ ^ 2 ∂(C.jointMeasure μG μG)) := by
    rw [C.integral_sq_shareA hZm hSm hG_lp i, C.integral_sq_shareB hZm hSm hG_lp i, hG_2]
    have hai : C.a i = 1 := by simp [C, show i.1 ≤ t from Nat.lt_succ_iff.mp i.2]
    have hbi : C.b i = 1 := by simp [C, show i.1 ≤ t from Nat.lt_succ_iff.mp i.2]
    have hRnn : 0 ≤ C.noiseCovR i i := by
      rw [C.noiseCovR_eq_integral_mul hZm hSm i i]; exact integral_nonneg fun r ↦ mul_self_nonneg _
    have hSnn : 0 ≤ C.noiseCovS i i := by
      rw [C.noiseCovS_eq_integral_mul hZm hSm i i]; exact integral_nonneg fun s ↦ mul_self_nonneg _
    rw [hai, hbi]; linarith
  have hqsum_ge : (∑ i : Fin (t + 1), d i ^ 2) * (2 * (Δ ^ 2 / 12)) ≤
      ∑ i : Fin (t + 1), d i ^ 2 *
        (((∫ ω₀, C.shareA i ω₀ ^ 2 ∂(C.jointMeasure μG μG)) +
          (∫ ω₀, C.shareB i ω₀ ^ 2 ∂(C.jointMeasure μG μG))) * (Δ ^ 2 / 12) +
         (Δ ^ 2 / 12) ^ 2) := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left
      (by nlinarith [hshare_ge i, sq_nonneg (Δ ^ 2 / 12), show (0 : ℝ) ≤ Δ ^ 2 / 12 by positivity])
      (sq_nonneg _)
  let dbar := ∑ j : Fin t, d ⟨j.1, Nat.lt_succ_of_lt j.2⟩
  let dt1 := d ⟨t, Nat.lt_succ_self t⟩
  have hquad_le_lmse : precisionQuad x α₁ dbar dt1 ≤ (C.withDecoder d 0).lmse μG μG :=
    layeredScheme_lmse_ge_precisionQuad hμ₁_lp hμ₁_0 hμ₁_sq hG_lp hG_lp hG_0 hG_0 hG_2 hG_2 d
  have hopt_le_quad : x ^ 4 / (1 + x ^ 2) ^ 2 ≤ precisionQuad x α₁ dbar dt1 := by
    have h := precisionQuad_sub_opt_ge (x := x) (α₁ := α₁) dbar dt1
    have hnn : 0 ≤ (4 * x ^ 3 * (x ^ 2 + 1) * α₁ + x ^ 2 * (3 * x ^ 2 + 2) * α₁ ^ 2) /
        ((x ^ 2 + 1) ^ 2 *
          (α₁ ^ 2 * (2 * x ^ 2 + 1) + 4 * α₁ * (x + x ^ 3) + 2 * (x ^ 2 + 1) ^ 2)) := by
      positivity
    rw [show (1 + x ^ 2) ^ 2 = (x ^ 2 + 1) ^ 2 by ring]; linarith
  have hqsum_nn : 0 ≤ (∑ i : Fin (t + 1), d i ^ 2) * (2 * (Δ ^ 2 / 12)) :=
    mul_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (by positivity)
  have hquad_le : precisionQuad x α₁ dbar dt1 ≤ x ^ 4 / (1 + x ^ 2) ^ 2 + δ := by
    dsimp only [C, μG] at hdecomp hqsum_ge hquad_le_lmse; linarith
  have hdbar_ge : c₀ / δ ^ 2 ≤ dbar ^ 2 := hdbar_bd hδ hδlt hα₁ hquad_le
  have hcs : dbar ^ 2 ≤ (t : ℝ) * ∑ i : Fin (t + 1), d i ^ 2 := by
    have h1 := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin t))
      (fun _ ↦ (1 : ℝ)) (fun j ↦ d ⟨j.1, Nat.lt_succ_of_lt j.2⟩)
    simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one] at h1
    have hsub : ∑ j : Fin t, d ⟨j.1, Nat.lt_succ_of_lt j.2⟩ ^ 2 ≤ ∑ i : Fin (t + 1), d i ^ 2 := by
      rw [sum_finN_le_t (Nat.lt_succ_self t) (fun i hi ↦ by omega)]
      linarith [sq_nonneg (d ⟨t, Nat.lt_succ_self t⟩)]
    exact le_trans h1 (mul_le_mul_of_nonneg_left hsub ht_pos.le)
  have hdsum_ge : c₀ / ((t : ℝ) * δ ^ 2) ≤ ∑ i : Fin (t + 1), d i ^ 2 := by
    rw [div_le_iff₀ (by positivity)]
    have h1 := (div_le_iff₀ (sq_pos_of_pos hδ)).mp hdbar_ge
    nlinarith
  have hai₀ : C.a i₀ = 1 := by simp [C, show i₀.1 ≤ t from Nat.lt_succ_iff.mp i₀.2]
  have hstep : cQ * (2 : ℝ) ^ (-2 * M) ≤ Δ ^ 2 / 12 := by
    have h := quantizer_step_lower_bound_of_shareA C (hai₀ ▸ one_ne_zero) hΔ hM u₀ hH
    simpa [hai₀, cQ] using h
  have hδ_ge : (c₀ / ((t : ℝ) * δ ^ 2)) * (2 * (cQ * (2 : ℝ) ^ (-2 * M))) ≤ δ := by
    have h1 : (∑ i : Fin (t + 1), d i ^ 2) * (2 * (Δ ^ 2 / 12)) ≤ δ := by
      dsimp only [C, μG] at hdecomp hqsum_ge hquad_le_lmse; linarith
    exact le_trans (mul_le_mul hdsum_ge (by linarith) (by positivity)
      (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)) h1
  have hpow_le : K_lb * (2 : ℝ) ^ (-2 * M) ≤ δ ^ 3 := by
    have h1 := mul_le_mul_of_nonneg_right hδ_ge (sq_nonneg δ)
    have h2 : (c₀ / ((t : ℝ) * δ ^ 2)) * (2 * (cQ * (2 : ℝ) ^ (-2 * M))) * δ ^ 2 =
        K_lb * (2 : ℝ) ^ (-2 * M) := by
      dsimp only [K_lb]; field_simp [ht_pos.ne', hδ.ne']
    linarith [show δ * δ ^ 2 = δ ^ 3 by ring]
  have hlog := Real.log_le_log (by positivity) hpow_le
  rw [Real.log_mul hK_lb.ne' (Real.rpow_pos_of_pos zero_lt_two _).ne',
    Real.log_rpow zero_lt_two, Real.log_pow] at hlog
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  rw [one_div, Real.log_inv]
  have hdiv := (div_le_iff₀ (by positivity : 0 < 2 * Real.log 2)).mpr (by
    push_cast at hlog; linarith : 3 * (-Real.log δ) + Real.log K_lb ≤ M * (2 * Real.log 2))
  have hrhs : (3 * (-Real.log δ) + Real.log K_lb) / (2 * Real.log 2) =
      3 / 2 * (-Real.log δ / Real.log 2) + C_lb := by
    dsimp only [C_lb]; field_simp [hlog2.ne']
  linarith

/-- **Asymptotic Section 7 precision lower bound (`precision.tex:57, 139`)**: for any zero-mean
unit-variance `L²` base noise law `μ₁`, any family achieving target excess error `δ → 0⁺` with
`M(δ)` bits satisfies `lim_{δ → 0⁺} M(δ) / log₂(1/δ) ≥ 3/2`. -/
theorem precision_lower_bound_tendsto {t : ℕ} (ht : 0 < t) {x L : ℝ} (hx : 0 < x)
    {μ₁ : Measure ℝ} [IsProbabilityMeasure μ₁] (hμ₁_lp : MemLp id 2 μ₁)
    (hμ₁_0 : ∫ y, y ∂μ₁ = 0) (hμ₁_sq : ∫ y, y ^ 2 ∂μ₁ = 1)
    {α₁ α₂ Δ M : ℝ → ℝ} {d : ℝ → Fin (t + 1) → ℝ}
    (hspec : ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      0 < α₁ δ ∧ 0 < α₂ δ ∧ 0 < Δ δ ∧ 0 ≤ M δ ∧
      (∃ (i : Fin (t + 1)) (u : ℝ),
        InformationTheory.shannonEntropyRV
          (fun ω₀ ↦ latticeBucket (Δ δ)
            ((layeredScheme (t + 1) t x (α₁ δ) (α₂ δ) μ₁).shareA i ω₀ - u))
          ((layeredScheme (t + 1) t x (α₁ δ) (α₂ δ) μ₁).jointMeasure
            (gaussianReal 0 1) (gaussianReal 0 1)) ≤
        ENNReal.ofReal (M δ * Real.log 2)) ∧
      (layeredScheme (t + 1) t x (α₁ δ) (α₂ δ) μ₁).quantizedLMSE (Δ δ) (d δ)
        (gaussianReal 0 1) (gaussianReal 0 1) ≤ x ^ 4 / (1 + x ^ 2) ^ 2 + δ)
    (hlim : Tendsto (fun δ ↦ M δ / (Real.log (1 / δ) / Real.log 2)) (𝓝[>] 0) (𝓝 L)) :
    (3 : ℝ) / 2 ≤ L := by
  obtain ⟨δMax, C_lb, hδMax, hlb⟩ := precision_lower_bound ht hx
  have hconst_tend : Tendsto (fun δ : ℝ ↦ (3 : ℝ) / 2 + C_lb / (Real.log (1 / δ) / Real.log 2))
      (𝓝[>] 0) (𝓝 ((3 : ℝ) / 2)) := by
    simpa using (tendsto_const_nhds (x := (3 : ℝ) / 2)).add
      (tendsto_const_nhds.div_atTop tendsto_log_inv_div_log_two)
  have hev : ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      (3 : ℝ) / 2 + C_lb / (Real.log (1 / δ) / Real.log 2) ≤
        M δ / (Real.log (1 / δ) / Real.log 2) := by
    filter_upwards [Ioo_mem_nhdsGT (lt_min hδMax zero_lt_one), hspec] with δ hδ
      ⟨hα₁, hα₂, hΔ, hM, hH, hmse⟩
    have hden_pos : 0 < Real.log (1 / δ) / Real.log 2 :=
      div_pos (Real.log_pos ((one_lt_div hδ.1).mpr (lt_of_lt_of_le hδ.2 (min_le_right _ _))))
        (Real.log_pos one_lt_two)
    have hM_ge := hlb hμ₁_lp hμ₁_0 hμ₁_sq hδ.1 (lt_of_lt_of_le hδ.2 (min_le_left _ _))
      hα₁ hα₂ hΔ hM hH hmse
    rw [le_div_iff₀ hden_pos, add_mul, div_mul_cancel₀ _ hden_pos.ne']
    exact hM_ge
  exact le_of_tendsto_of_tendsto hconst_tend hlim hev

end LayeredLowerBound

end Papers.arxiv_2309_16105
