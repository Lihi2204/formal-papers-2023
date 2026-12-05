module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Longguang Li, "On the Low-SNR Asymptotic
   Capacity of Two Types of Optical Wireless Channels under Average-Intensity Constraints",
   arXiv:2310.15756 (v1), https://arxiv.org/abs/2310.15756v1. Public domain dedication under CC0
   1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2310_15756/README.md.
-/

public import PaperLib.InformationTheory.KullbackLeibler.ChannelCapacity
public import PaperLib.InformationTheory.KullbackLeibler.MutualInformation
public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Distributions.Poisson.Basic
public import TauCeti.Probability.Distributions.Poisson.Measurability

import PaperLib.InformationTheory.Entropy.Conditional
import PaperLib.InformationTheory.KullbackLeibler.JointConvexity
import PaperLib.InformationTheory.KullbackLeibler.MixtureCovering
import Mathlib.Analysis.Real.Pi.Bounds
import TauCeti.InformationTheory.KullbackLeibler.ChainRule
import TauCeti.Probability.Distributions.Gaussian.Basic

/-!
# Optical Wireless Channel Models, Auxiliary Density Bound, and Binary Fano Lower Bound

Formalizes the single-letter channel models, average-intensity input constraints, channel
capacities, auxiliary Gaussian density shift bound, and binary-input data-processing plus Fano
lower bound from Longguang Li, *On the Low-SNR Asymptotic Capacity of Two Types of Optical
Wireless Channels under Average-Intensity Constraints* (`arXiv:2310.15756v1`).

## Main declarations

- `Papers.arxiv_2310_15756.IsAdmissibleInput`: nonnegative Borel probability distributions on
  $\mathbb{R}$ satisfying the average-intensity constraint $\mathbb{E}[X] \le \mathcal{E}$.
- `Papers.arxiv_2310_15756.binaryInputMeasure`: two-point binary input distribution
  $(1 - p)\delta_0 + p\delta_{x_0}$.
- `Papers.arxiv_2310_15756.gaussianOpticalKernel`: Gaussian optical intensity channel kernel
  $x \mapsto \mathcal{N}(x, 1)$, with Markov kernel instance and equivalence to
  `InformationTheory.mutualInfoRV X (fun ω ↦ X ω + Z ω) P` for independent standard Gaussian
  noise $Z \sim \mathcal{N}(0, 1)$.
- `Papers.arxiv_2310_15756.poissonOpticalKernel`: Poisson optical intensity channel kernel
  $x \mapsto \mathrm{Poi}(\max(\lambda + x, 0))$ with dark current $\lambda$, Markov kernel
  instance, and single-letter transition probability formula.
- `Papers.arxiv_2310_15756.gaussianChannelCapacity`,
  `Papers.arxiv_2310_15756.poissonChannelCapacity`: single-letter channel capacities under
  average-intensity constraint $\mathcal{E}$.
- `Papers.arxiv_2310_15756.gaussianPDFReal_sub_le`: pointwise shift bound
  $\phi(\xi - \tau) \le \phi(\xi) + 2\tau / \xi$ for $\xi > 0$ and $\tau \ge 0$.
- `Papers.arxiv_2310_15756.binary_fano_lower_bound`: finiteness of mutual information and
  binary-input data-processing plus Fano lower bound across any Markov kernel.

## Source correspondence

In `TwoOpticalChannels.tex` (`arXiv:2310.15756v1`):

- Section `\label{sec:channel-model}`, eqs. `eq:singlechannelmodel`–`eq:mm3`:
  `IsAdmissibleInput`, `binaryInputMeasure`, `gaussianOpticalKernel`,
  `channelMutualInfo_gaussianOpticalKernel_eq_mutualInfoRV`, `poissonOpticalKernel`,
  `poissonOpticalKernel_real_singleton`, `gaussianChannelCapacity`, `poissonChannelCapacity`.
- Lemma `\label{lemm2}`, eq. `eq:mg` (proved in Appendix `\label{lem:phifunc}`):
  `gaussianPDFReal_sub_le`.
- Section `\label{secteq12}` (eqs. `eq:dpi`–`eq:fi`) and Section `\label{secteq122}`
  (eq. `eq:fi22`): `binary_fano_lower_bound`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open InformationTheory MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Nat

namespace Papers.arxiv_2310_15756

/-! ### Admissible input distributions and binary inputs -/

section AdmissibleInputs

/-- An input distribution `μ` on `ℝ` is admissible under average-intensity constraint `E` if it
is a Borel probability measure supported almost everywhere on `[0, ∞)` with integrable identity and
expectation at most `E`. -/
def IsAdmissibleInput (E : ℝ) (μ : Measure ℝ) : Prop :=
  IsProbabilityMeasure μ ∧ (∀ᵐ x ∂μ, 0 ≤ x) ∧ Integrable id μ ∧ ∫ x, x ∂μ ≤ E

/-- Definitional unfolding of `IsAdmissibleInput`. -/
theorem isAdmissibleInput_def (E : ℝ) (μ : Measure ℝ) :
    IsAdmissibleInput E μ ↔
      IsProbabilityMeasure μ ∧ (∀ᵐ x ∂μ, 0 ≤ x) ∧ Integrable id μ ∧ ∫ x, x ∂μ ≤ E :=
  Iff.rfl

/-- Characterization of `IsAdmissibleInput` via vanishing mass on `(-∞, 0)`. -/
theorem isAdmissibleInput_iff_measure_Iio (E : ℝ) (μ : Measure ℝ) :
    IsAdmissibleInput E μ ↔
      IsProbabilityMeasure μ ∧ μ (Set.Iio 0) = 0 ∧ Integrable id μ ∧ ∫ x, x ∂μ ≤ E := by
  rw [isAdmissibleInput_def, ae_iff]
  simp only [not_le]
  rfl

/-- The point mass at `0` is an admissible input distribution whenever `0 ≤ E`. -/
theorem isAdmissibleInput_dirac_zero {E : ℝ} (hE : 0 ≤ E) :
    IsAdmissibleInput E (Measure.dirac 0) := by
  refine ⟨inferInstance, ?_, integrable_dirac (by simp), ?_⟩
  · simp
  · simpa using hE

/-- Admissibility is monotone in the average-intensity budget `E`. -/
theorem isAdmissibleInput_mono {E₁ E₂ : ℝ} (hE : E₁ ≤ E₂) {μ : Measure ℝ}
    (hμ : IsAdmissibleInput E₁ μ) : IsAdmissibleInput E₂ μ :=
  ⟨hμ.1, hμ.2.1, hμ.2.2.1, hμ.2.2.2.trans hE⟩

/-- An admissible input distribution is a probability measure. -/
theorem IsAdmissibleInput.isProbabilityMeasure {E : ℝ} {μ : Measure ℝ}
    (hμ : IsAdmissibleInput E μ) : IsProbabilityMeasure μ :=
  hμ.1

/-- An admissible input distribution is almost everywhere nonnegative. -/
theorem IsAdmissibleInput.ae_nonneg {E : ℝ} {μ : Measure ℝ}
    (hμ : IsAdmissibleInput E μ) : ∀ᵐ x ∂μ, 0 ≤ x :=
  hμ.2.1

/-- An admissible input distribution has integrable identity function. -/
theorem IsAdmissibleInput.integrable {E : ℝ} {μ : Measure ℝ}
    (hμ : IsAdmissibleInput E μ) : Integrable id μ :=
  hμ.2.2.1

/-- An admissible input distribution has expectation at most `E`. -/
theorem IsAdmissibleInput.integral_le {E : ℝ} {μ : Measure ℝ}
    (hμ : IsAdmissibleInput E μ) : ∫ x, x ∂μ ≤ E :=
  hμ.2.2.2

/-- An admissible input distribution has nonnegative expectation. -/
theorem IsAdmissibleInput.integral_nonneg {E : ℝ} {μ : Measure ℝ}
    (hμ : IsAdmissibleInput E μ) : 0 ≤ ∫ x, x ∂μ :=
  integral_nonneg_of_ae hμ.2.1

end AdmissibleInputs

section BinaryInputs

/-- Binary input distribution placing probability mass `1 - p` at `0` and `p` at `x₀`. -/
noncomputable def binaryInputMeasure (p x₀ : ℝ) : Measure ℝ :=
  ENNReal.ofReal (1 - p) • Measure.dirac 0 + ENNReal.ofReal p • Measure.dirac x₀

/-- Definitional unfolding of `binaryInputMeasure`. -/
theorem binaryInputMeasure_def (p x₀ : ℝ) :
    binaryInputMeasure p x₀ =
      ENNReal.ofReal (1 - p) • Measure.dirac 0 + ENNReal.ofReal p • Measure.dirac x₀ :=
  rfl

/-- Evaluation of `binaryInputMeasure p x₀` on a set `s : Set ℝ`. -/
@[simp, grind =]
theorem binaryInputMeasure_apply (p x₀ : ℝ) (s : Set ℝ) :
    binaryInputMeasure p x₀ s =
      ENNReal.ofReal (1 - p) * s.indicator 1 0 + ENNReal.ofReal p * s.indicator 1 x₀ := by
  rw [binaryInputMeasure_def, add_apply, smul_apply, smul_apply,
    Measure.dirac_apply, Measure.dirac_apply, smul_eq_mul, smul_eq_mul]

/-- For `0 ≤ p ≤ 1`, `binaryInputMeasure p x₀` is a probability measure. -/
theorem isProbabilityMeasure_binaryInputMeasure {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (x₀ : ℝ) :
    IsProbabilityMeasure (binaryInputMeasure p x₀) where
  measure_univ := by
    simp only [binaryInputMeasure_apply, Set.indicator_univ, Pi.one_apply, mul_one]
    rw [← ENNReal.ofReal_add (sub_nonneg.mpr hp1) hp0, sub_add_cancel, ENNReal.ofReal_one]

/-- Lebesgue lower integral against `binaryInputMeasure p x₀`. -/
theorem lintegral_binaryInputMeasure (p x₀ : ℝ) (f : ℝ → ℝ≥0∞) :
    ∫⁻ x, f x ∂(binaryInputMeasure p x₀) =
      ENNReal.ofReal (1 - p) * f 0 + ENNReal.ofReal p * f x₀ := by
  rw [binaryInputMeasure_def, lintegral_add_measure, lintegral_smul_measure,
    lintegral_smul_measure, lintegral_dirac, lintegral_dirac, smul_eq_mul, smul_eq_mul]

/-- Every real-valued function is Bochner integrable against `binaryInputMeasure p x₀`. -/
theorem integrable_binaryInputMeasure (p x₀ : ℝ) (f : ℝ → ℝ) :
    Integrable f (binaryInputMeasure p x₀) := by
  rw [binaryInputMeasure_def]
  exact ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top).add_measure
    ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top)

/-- Bochner expectation of a real-valued function against `binaryInputMeasure p x₀` for
`0 ≤ p ≤ 1`. -/
theorem integral_binaryInputMeasure {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (x₀ : ℝ) (f : ℝ → ℝ) :
    ∫ x, f x ∂(binaryInputMeasure p x₀) = (1 - p) * f 0 + p * f x₀ := by
  rw [binaryInputMeasure_def,
    integral_add_measure ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top)
      ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top),
    integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac,
    ENNReal.toReal_ofReal (sub_nonneg.mpr hp1), ENNReal.toReal_ofReal hp0,
    smul_eq_mul, smul_eq_mul]

/-- For `0 ≤ p ≤ 1`, `0 ≤ x₀`, and `p * x₀ ≤ E`, `binaryInputMeasure p x₀` is an admissible
input distribution under average-intensity constraint `E`. -/
theorem isAdmissibleInput_binaryInputMeasure {E p x₀ : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hx₀ : 0 ≤ x₀) (hmean : p * x₀ ≤ E) :
    IsAdmissibleInput E (binaryInputMeasure p x₀) := by
  refine ⟨isProbabilityMeasure_binaryInputMeasure hp0 hp1 x₀, ?_,
    integrable_binaryInputMeasure p x₀ id, ?_⟩
  · rw [ae_iff, binaryInputMeasure_apply]
    simp [hx₀]
  · rw [integral_binaryInputMeasure hp0 hp1 x₀ (fun x ↦ x)]
    simpa using hmean

end BinaryInputs

/-! ### Gaussian and Poisson optical intensity channels -/

section ChannelKernels

/-- The Gaussian optical intensity channel kernel `x ↦ 𝒩(x, 1)`. -/
noncomputable def gaussianOpticalKernel : Kernel ℝ ℝ where
  toFun x := gaussianReal x 1
  measurable' := by
    exact measurable_gaussianReal.comp (measurable_id.prodMk measurable_const)

/-- Definitional unfolding of `gaussianOpticalKernel`. -/
theorem gaussianOpticalKernel_def :
    gaussianOpticalKernel =
      ⟨fun x ↦ gaussianReal x 1,
        measurable_gaussianReal.comp (measurable_id.prodMk measurable_const)⟩ :=
  rfl

/-- Evaluation of `gaussianOpticalKernel` at input intensity `x`. -/
@[simp, grind =]
theorem gaussianOpticalKernel_apply (x : ℝ) :
    gaussianOpticalKernel x = gaussianReal x 1 :=
  rfl

/-- `gaussianOpticalKernel` is a Markov kernel. -/
instance instIsMarkovKernelGaussianOpticalKernel : IsMarkovKernel gaussianOpticalKernel :=
  ⟨fun x ↦ by rw [gaussianOpticalKernel_apply]; infer_instance⟩

/-- For any probability space `(Ω, P)` and independent random variables `X, Z : Ω → ℝ` with
`Measurable X` and `HasLaw Z (gaussianReal 0 1) P`, the mutual information between `X` and
`X + Z` equals the channel mutual information of `P.map X` over `gaussianOpticalKernel`. -/
theorem channelMutualInfo_gaussianOpticalKernel_eq_mutualInfoRV
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X Z : Ω → ℝ} (hX : Measurable X) (hZ : HasLaw Z (gaussianReal 0 1) P)
    (hind : X ⟂ᵢ[P] Z) :
    mutualInfoRV X (fun ω ↦ X ω + Z ω) P =
      channelMutualInfo (P.map X) gaussianOpticalKernel := by
  have hpair : P.map (fun ω ↦ (X ω, Z ω)) = (P.map X).prod (gaussianReal 0 1) := by
    rw [(indepFun_iff_map_prod_eq_prod_map_map hX.aemeasurable hZ.aemeasurable).mp hind, hZ.map_eq]
  let f : ℝ × ℝ → ℝ × ℝ := fun p ↦ (p.1, p.1 + p.2)
  have hf : Measurable f := measurable_fst.prodMk (measurable_fst.add measurable_snd)
  have hmap_pair :
      P.map (fun ω ↦ (X ω, X ω + Z ω)) = ((P.map X).prod (gaussianReal 0 1)).map f := by
    rw [← hpair, AEMeasurable.map_map_of_aemeasurable hf.aemeasurable
      (hX.aemeasurable.prodMk hZ.aemeasurable)]
    rfl
  have hcompProd :
      ((P.map X).prod (gaussianReal 0 1)).map f = (P.map X) ⊗ₘ gaussianOpticalKernel := by
    ext s hs
    rw [Measure.map_apply hf hs, Measure.prod_apply (hf hs), Measure.compProd_apply hs]
    refine lintegral_congr fun x ↦ ?_
    have hpre : Prod.mk x ⁻¹' (f ⁻¹' s) = (fun z : ℝ ↦ x + z) ⁻¹' (Prod.mk x ⁻¹' s) := rfl
    rw [hpre, ← Measure.map_apply (measurable_const_add x) (measurable_prodMk_left hs),
      gaussianReal_map_const_add x, zero_add, gaussianOpticalKernel_apply]
  rw [mutualInfoRV_def, hmap_pair, hcompProd, channelMutualInfo_def]

/-- The Poisson optical intensity channel kernel with dark current `lam`:
`x ↦ Poi(max (lam + x) 0)`. -/
noncomputable def poissonOpticalKernel (lam : ℝ) : Kernel ℝ ℕ where
  toFun x := poissonMeasure (Real.toNNReal (lam + x))
  measurable' := by
    exact TauCeti.Probability.measurable_poissonMeasure.comp
      (measurable_real_toNNReal.comp (measurable_const.add measurable_id))

/-- Definitional unfolding of `poissonOpticalKernel`. -/
theorem poissonOpticalKernel_def (lam : ℝ) :
    poissonOpticalKernel lam =
      ⟨fun x ↦ poissonMeasure (Real.toNNReal (lam + x)),
        TauCeti.Probability.measurable_poissonMeasure.comp
          (measurable_real_toNNReal.comp (measurable_const.add measurable_id))⟩ :=
  rfl

/-- Evaluation of `poissonOpticalKernel lam` at input intensity `x`. -/
@[simp, grind =]
theorem poissonOpticalKernel_apply (lam x : ℝ) :
    poissonOpticalKernel lam x = poissonMeasure (Real.toNNReal (lam + x)) :=
  rfl

/-- `poissonOpticalKernel lam` is a Markov kernel for every `lam : ℝ`. -/
instance instIsMarkovKernelPoissonOpticalKernel (lam : ℝ) :
    IsMarkovKernel (poissonOpticalKernel lam) :=
  ⟨fun x ↦ by rw [poissonOpticalKernel_apply]; infer_instance⟩

/-- For `0 ≤ lam + x`, the single-letter transition probability of `poissonOpticalKernel lam`
at `(x, y)` is `exp (-(lam + x)) * (lam + x) ^ y / y!`. -/
theorem poissonOpticalKernel_real_singleton {lam x : ℝ} (h : 0 ≤ lam + x) (y : ℕ) :
    (poissonOpticalKernel lam x).real {y} =
      Real.exp (-(lam + x)) * (lam + x) ^ y / (y)! := by
  rw [poissonOpticalKernel_apply, poissonMeasure_real_singleton, Real.coe_toNNReal _ h]

end ChannelKernels

section Capacities

/-- Single-letter information capacity of the Gaussian optical intensity channel under
average-intensity constraint `E`. -/
noncomputable def gaussianChannelCapacity (E : ℝ) : ℝ :=
  sSup ((fun μ ↦ (channelMutualInfo μ gaussianOpticalKernel).toReal) ''
    {μ : Measure ℝ | IsAdmissibleInput E μ})

/-- Definitional unfolding of `gaussianChannelCapacity`. -/
theorem gaussianChannelCapacity_def (E : ℝ) :
    gaussianChannelCapacity E =
      sSup ((fun μ ↦ (channelMutualInfo μ gaussianOpticalKernel).toReal) ''
        {μ : Measure ℝ | IsAdmissibleInput E μ}) :=
  rfl

/-- The Gaussian optical intensity channel capacity is nonnegative. -/
theorem gaussianChannelCapacity_nonneg (E : ℝ) : 0 ≤ gaussianChannelCapacity E := by
  rw [gaussianChannelCapacity_def]
  exact Real.sSup_nonneg fun _ hr ↦ by
    rcases hr with ⟨_, _, rfl⟩
    exact ENNReal.toReal_nonneg

/-- Any admissible input distribution lower-bounds `gaussianChannelCapacity E` whenever the
achievable mutual information set is bounded above. -/
theorem le_gaussianChannelCapacity {E : ℝ} {μ : Measure ℝ}
    (hbdd : BddAbove ((fun ν ↦ (channelMutualInfo ν gaussianOpticalKernel).toReal) ''
      {ν : Measure ℝ | IsAdmissibleInput E ν}))
    (hμ : IsAdmissibleInput E μ) :
    (channelMutualInfo μ gaussianOpticalKernel).toReal ≤ gaussianChannelCapacity E := by
  rw [gaussianChannelCapacity_def]
  exact le_csSup hbdd ⟨μ, hμ, rfl⟩

/-- If every admissible input distribution under `E ≥ 0` has mutual information at most `B` over
`gaussianOpticalKernel`, then `gaussianChannelCapacity E ≤ B`. -/
theorem gaussianChannelCapacity_le {E B : ℝ} (hE : 0 ≤ E)
    (hB : ∀ μ : Measure ℝ, IsAdmissibleInput E μ →
      (channelMutualInfo μ gaussianOpticalKernel).toReal ≤ B) :
    gaussianChannelCapacity E ≤ B := by
  rw [gaussianChannelCapacity_def]
  refine csSup_le ⟨0, Measure.dirac 0, isAdmissibleInput_dirac_zero hE, by simp⟩ ?_
  rintro _ ⟨μ, hμ, rfl⟩
  exact hB μ hμ

/-- `gaussianChannelCapacity` is monotone in `E` for `0 ≤ E₁ ≤ E₂` when the upper budget is
bounded above. -/
theorem gaussianChannelCapacity_mono {E₁ E₂ : ℝ} (hE₁ : 0 ≤ E₁) (hE : E₁ ≤ E₂)
    (hbdd : BddAbove ((fun ν ↦ (channelMutualInfo ν gaussianOpticalKernel).toReal) ''
      {ν : Measure ℝ | IsAdmissibleInput E₂ ν})) :
    gaussianChannelCapacity E₁ ≤ gaussianChannelCapacity E₂ :=
  gaussianChannelCapacity_le hE₁ fun _ hμ ↦
    le_gaussianChannelCapacity hbdd (isAdmissibleInput_mono hE hμ)

/-- Single-letter information capacity of the Poisson optical intensity channel with dark current
`lam` under average-intensity constraint `E`. -/
noncomputable def poissonChannelCapacity (lam E : ℝ) : ℝ :=
  sSup ((fun μ ↦ (channelMutualInfo μ (poissonOpticalKernel lam)).toReal) ''
    {μ : Measure ℝ | IsAdmissibleInput E μ})

/-- Definitional unfolding of `poissonChannelCapacity`. -/
theorem poissonChannelCapacity_def (lam E : ℝ) :
    poissonChannelCapacity lam E =
      sSup ((fun μ ↦ (channelMutualInfo μ (poissonOpticalKernel lam)).toReal) ''
        {μ : Measure ℝ | IsAdmissibleInput E μ}) :=
  rfl

/-- The Poisson optical intensity channel capacity is nonnegative. -/
theorem poissonChannelCapacity_nonneg (lam E : ℝ) : 0 ≤ poissonChannelCapacity lam E := by
  rw [poissonChannelCapacity_def]
  exact Real.sSup_nonneg fun _ hr ↦ by
    rcases hr with ⟨_, _, rfl⟩
    exact ENNReal.toReal_nonneg

/-- Any admissible input distribution lower-bounds `poissonChannelCapacity lam E` whenever the
achievable mutual information set is bounded above. -/
theorem le_poissonChannelCapacity {lam E : ℝ} {μ : Measure ℝ}
    (hbdd : BddAbove ((fun ν ↦ (channelMutualInfo ν (poissonOpticalKernel lam)).toReal) ''
      {ν : Measure ℝ | IsAdmissibleInput E ν}))
    (hμ : IsAdmissibleInput E μ) :
    (channelMutualInfo μ (poissonOpticalKernel lam)).toReal ≤ poissonChannelCapacity lam E := by
  rw [poissonChannelCapacity_def]
  exact le_csSup hbdd ⟨μ, hμ, rfl⟩

/-- If every admissible input distribution under `E ≥ 0` has mutual information at most `B` over
`poissonOpticalKernel lam`, then `poissonChannelCapacity lam E ≤ B`. -/
theorem poissonChannelCapacity_le {lam E B : ℝ} (hE : 0 ≤ E)
    (hB : ∀ μ : Measure ℝ, IsAdmissibleInput E μ →
      (channelMutualInfo μ (poissonOpticalKernel lam)).toReal ≤ B) :
    poissonChannelCapacity lam E ≤ B := by
  rw [poissonChannelCapacity_def]
  refine csSup_le ⟨0, Measure.dirac 0, isAdmissibleInput_dirac_zero hE, by simp⟩ ?_
  rintro _ ⟨μ, hμ, rfl⟩
  exact hB μ hμ

/-- `poissonChannelCapacity lam` is monotone in `E` for `0 ≤ E₁ ≤ E₂` when the upper budget is
bounded above. -/
theorem poissonChannelCapacity_mono (lam : ℝ) {E₁ E₂ : ℝ} (hE₁ : 0 ≤ E₁) (hE : E₁ ≤ E₂)
    (hbdd : BddAbove ((fun ν ↦ (channelMutualInfo ν (poissonOpticalKernel lam)).toReal) ''
      {ν : Measure ℝ | IsAdmissibleInput E₂ ν})) :
    poissonChannelCapacity lam E₁ ≤ poissonChannelCapacity lam E₂ :=
  poissonChannelCapacity_le hE₁ fun _ hμ ↦
    le_poissonChannelCapacity hbdd (isAdmissibleInput_mono hE hμ)

end Capacities

/-! ### Auxiliary standard Gaussian density shift bound -/

section GaussianDensityLemma

private lemma two_le_sqrt_two_pi : (2 : ℝ) ≤ Real.sqrt (2 * π) :=
  Real.le_sqrt_of_sq_le (by linarith [Real.pi_gt_three])

private lemma gaussianPDFReal_zero_one_le_one (x : ℝ) : gaussianPDFReal 0 1 x ≤ 1 := by
  rw [TauCeti.Probability.gaussianPDFReal_zero_one]
  have hexp : Real.exp (-(x ^ 2 / 2)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
  have hsqrt : (Real.sqrt (2 * π))⁻¹ ≤ 1 := by
    rw [inv_le_one_iff₀]
    exact Or.inr (by linarith [two_le_sqrt_two_pi])
  calc (Real.sqrt (2 * π))⁻¹ * Real.exp (-(x ^ 2 / 2))
      ≤ 1 * 1 := mul_le_mul hsqrt hexp (Real.exp_pos _).le zero_le_one
    _ = 1 := one_mul 1

private lemma sq_mul_gaussianPDFReal_zero_one_le_one (z : ℝ) :
    z ^ 2 * gaussianPDFReal 0 1 z ≤ 1 := by
  rw [TauCeti.Probability.gaussianPDFReal_zero_one, inv_mul_eq_div, ← mul_div_assoc,
    mul_comm (z ^ 2)]
  have h1 : z ^ 2 / 2 ≤ Real.exp (z ^ 2 / 2) := by
    linarith [Real.add_one_le_exp (z ^ 2 / 2)]
  have h2 : Real.exp (-(z ^ 2 / 2)) * z ^ 2 ≤ 2 := by
    rw [Real.exp_neg, inv_mul_eq_div, div_le_iff₀ (Real.exp_pos _)]
    linarith
  exact (div_le_one (by linarith [two_le_sqrt_two_pi])).mpr (h2.trans two_le_sqrt_two_pi)

/-- For any `0 < ξ` and `0 ≤ τ`, the standard Gaussian density satisfies
`φ (ξ - τ) ≤ φ ξ + 2 * τ / ξ`. -/
theorem gaussianPDFReal_sub_le {ξ τ : ℝ} (hξ : 0 < ξ) (hτ : 0 ≤ τ) :
    gaussianPDFReal 0 1 (ξ - τ) ≤ gaussianPDFReal 0 1 ξ + 2 * τ / ξ := by
  rcases le_or_gt (ξ / 2) τ with hlarge | hsmall
  · have h1 : (1 : ℝ) ≤ 2 * τ / ξ := by
      rw [le_div_iff₀ hξ]
      linarith
    linarith [gaussianPDFReal_zero_one_le_one (ξ - τ), gaussianPDFReal_nonneg 0 1 ξ]
  · rcases eq_or_lt_of_le hτ with rfl | hτpos
    · simp
    · have hab : ξ - τ < ξ := sub_lt_self ξ hτpos
      obtain ⟨ζ, hζ, hslope⟩ := exists_hasDerivAt_eq_slope (gaussianPDFReal 0 1)
        (fun x ↦ -(x - 0) / ((1 : ℝ≥0) : ℝ) * gaussianPDFReal 0 1 x) hab
        (fun x _ ↦ (TauCeti.Probability.hasDerivAt_gaussianPDFReal 0 1 x).continuousAt
          |>.continuousWithinAt)
        (fun x _ ↦ TauCeti.Probability.hasDerivAt_gaussianPDFReal 0 1 x)
      have hζ_low : ξ / 2 < ζ := by linarith [hζ.1]
      have hζ_pos : 0 < ζ := by linarith
      have hmvt : gaussianPDFReal 0 1 (ξ - τ) =
          gaussianPDFReal 0 1 ξ + τ * (ζ * gaussianPDFReal 0 1 ζ) := by
        have hsub : ξ - (ξ - τ) = τ := by ring
        rw [hsub, eq_div_iff hτpos.ne'] at hslope
        simp only [sub_zero, NNReal.coe_one, div_one] at hslope
        linarith
      have hprod_le : ζ * gaussianPDFReal 0 1 ζ ≤ 2 / ξ := by
        have h1 : ζ * gaussianPDFReal 0 1 ζ = (ζ ^ 2 * gaussianPDFReal 0 1 ζ) / ζ := by
          field_simp
        have h2 : (ζ ^ 2 * gaussianPDFReal 0 1 ζ) / ζ ≤ 1 / (ξ / 2) :=
          div_le_div₀ zero_le_one (sq_mul_gaussianPDFReal_zero_one_le_one ζ) (by positivity)
            hζ_low.le
        simpa [h1] using h2
      have hmul_le : τ * (ζ * gaussianPDFReal 0 1 ζ) ≤ 2 * τ / ξ := by
        calc τ * (ζ * gaussianPDFReal 0 1 ζ)
            ≤ τ * (2 / ξ) := mul_le_mul_of_nonneg_left hprod_le hτ
          _ = 2 * τ / ξ := by ring
      linarith

end GaussianDensityLemma

/-! ### Binary-input mutual information finiteness and Fano lower bound -/

section BinaryFanoLowerBound

private lemma dirac_compProd_eq_prod {β : Type*} [MeasurableSpace β]
    (a : ℝ) (κ : Kernel ℝ β) [IsMarkovKernel κ] :
    Measure.dirac a ⊗ₘ κ = (Measure.dirac a).prod (κ a) := by
  ext s hs
  rw [Measure.dirac_compProd_apply hs, Measure.prod_apply hs, lintegral_dirac]

private lemma channelMutualInfo_binaryInputMeasure_le_lintegral_klDiv
    {β : Type*} [MeasurableSpace β] (κ : Kernel ℝ β) [IsMarkovKernel κ]
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (x₀ : ℝ)
    (ν : Measure β) [IsProbabilityMeasure ν] :
    channelMutualInfo (binaryInputMeasure p x₀) κ ≤
      ∫⁻ x, klDiv (κ x) ν ∂(binaryInputMeasure p x₀) := by
  let μ := binaryInputMeasure p x₀
  have hμ : IsProbabilityMeasure μ := isProbabilityMeasure_binaryInputMeasure hp0 hp1 x₀
  let c₀ : ℝ≥0 := Real.toNNReal (1 - p)
  let c₁ : ℝ≥0 := Real.toNNReal p
  have hc₀₁ : c₀ + c₁ = 1 := by
    ext
    simp [c₀, c₁, Real.coe_toNNReal _ (sub_nonneg.mpr hp1), Real.coe_toNNReal _ hp0]
  have hμ_eq : μ = (c₀ : ℝ≥0∞) • Measure.dirac 0 + (c₁ : ℝ≥0∞) • Measure.dirac x₀ := rfl
  have hle_kl : channelMutualInfo μ κ ≤ klDiv (μ ⊗ₘ κ) (μ.prod ν) := by
    rw [channelMutualInfo_def]
    simpa [Measure.fst_compProd] using mutualInfo_le_klDiv_fst_prod (μ ⊗ₘ κ) ν
  have hcomp : μ ⊗ₘ κ =
      (c₀ : ℝ≥0∞) • ((Measure.dirac 0).prod (κ 0)) +
        (c₁ : ℝ≥0∞) • ((Measure.dirac x₀).prod (κ x₀)) := by
    rw [hμ_eq, Measure.compProd_add_left, Measure.compProd_smul_left, Measure.compProd_smul_left,
      dirac_compProd_eq_prod 0 κ, dirac_compProd_eq_prod x₀ κ]
  have hprod : μ.prod ν =
      (c₀ : ℝ≥0∞) • ((Measure.dirac 0).prod ν) +
        (c₁ : ℝ≥0∞) • ((Measure.dirac x₀).prod ν) := by
    rw [hμ_eq, ← Measure.compProd_const, Measure.compProd_add_left, Measure.compProd_smul_left,
      Measure.compProd_smul_left, Measure.compProd_const, Measure.compProd_const]
  have hc0_coe : (c₀ : ℝ≥0∞) = ENNReal.ofReal (1 - p) := rfl
  have hc1_coe : (c₁ : ℝ≥0∞) = ENNReal.ofReal p := rfl
  refine hle_kl.trans ?_
  rw [hcomp, hprod]
  calc klDiv ((c₀ : ℝ≥0∞) • ((Measure.dirac 0).prod (κ 0)) +
          (c₁ : ℝ≥0∞) • ((Measure.dirac x₀).prod (κ x₀)))
        ((c₀ : ℝ≥0∞) • ((Measure.dirac 0).prod ν) +
          (c₁ : ℝ≥0∞) • ((Measure.dirac x₀).prod ν))
      ≤ (c₀ : ℝ≥0∞) * klDiv ((Measure.dirac 0).prod (κ 0)) ((Measure.dirac 0).prod ν) +
          (c₁ : ℝ≥0∞) * klDiv ((Measure.dirac x₀).prod (κ x₀)) ((Measure.dirac x₀).prod ν) :=
        klDiv_smul_add_smul_le_add hc₀₁
    _ = (c₀ : ℝ≥0∞) * klDiv (κ 0) ν + (c₁ : ℝ≥0∞) * klDiv (κ x₀) ν := by
        simp [Measure.klDiv_prod_right]
    _ = ∫⁻ x, klDiv (κ x) ν ∂μ := by
        rw [hc0_coe, hc1_coe]
        exact (lintegral_binaryInputMeasure p x₀ (fun x ↦ klDiv (κ x) ν)).symm

/-- For `0 < p < 1`, the channel mutual information of `binaryInputMeasure p x₀` across any
Markov kernel `κ` is finite. -/
theorem channelMutualInfo_binaryInputMeasure_ne_top {β : Type*} [MeasurableSpace β]
    (κ : Kernel ℝ β) [IsMarkovKernel κ] {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (x₀ : ℝ) :
    channelMutualInfo (binaryInputMeasure p x₀) κ ≠ ⊤ := by
  let μ := binaryInputMeasure p x₀
  have hμ : IsProbabilityMeasure μ := isProbabilityMeasure_binaryInputMeasure hp0.le hp1.le x₀
  let c₀ : ℝ≥0 := Real.toNNReal (1 - p)
  let c₁ : ℝ≥0 := Real.toNNReal p
  have hc₀ : 0 < c₀ := Real.toNNReal_pos.mpr (sub_pos.mpr hp1)
  have hc₁ : 0 < c₁ := Real.toNNReal_pos.mpr hp0
  let ν : Measure β := (c₀ : ℝ≥0∞) • κ 0 + (c₁ : ℝ≥0∞) • κ x₀
  have hν : IsProbabilityMeasure ν := by
    refine ⟨?_⟩
    have hc0_coe : (c₀ : ℝ≥0∞) = ENNReal.ofReal (1 - p) := rfl
    have hc1_coe : (c₁ : ℝ≥0∞) = ENNReal.ofReal p := rfl
    simp [ν, hc0_coe, hc1_coe, ← ENNReal.ofReal_add (sub_nonneg.mpr hp1.le) hp0.le]
  have hle : channelMutualInfo μ κ ≤ ∫⁻ x, klDiv (κ x) ν ∂μ :=
    channelMutualInfo_binaryInputMeasure_le_lintegral_klDiv κ hp0.le hp1.le x₀ ν
  have hkl0 : klDiv (κ 0) ν ≤ ENNReal.ofReal (-Real.log c₀) := by
    simpa only [klDiv_self, add_zero] using
      klDiv_le_of_smul_le_right (Q := κ 0) (P := κ 0) (R := ν) hc₀ (fun _ ↦ le_self_add)
  have hkl1 : klDiv (κ x₀) ν ≤ ENNReal.ofReal (-Real.log c₁) := by
    simpa only [klDiv_self, add_zero] using
      klDiv_le_of_smul_le_right (Q := κ x₀) (P := κ x₀) (R := ν) hc₁ (fun _ ↦ le_add_self)
  have hlint : ∫⁻ x, klDiv (κ x) ν ∂μ < ⊤ := by
    rw [lintegral_binaryInputMeasure]
    exact ENNReal.add_lt_top.mpr
      ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top (lt_of_le_of_lt hkl0 ENNReal.ofReal_lt_top),
        ENNReal.mul_lt_top ENNReal.ofReal_lt_top (lt_of_le_of_lt hkl1 ENNReal.ofReal_lt_top)⟩
  exact (lt_of_le_of_lt hle hlint).ne

/-- **Binary-input data-processing and Fano lower bound**: for any Markov kernel `κ : Kernel ℝ β`,
binary input `binaryInputMeasure p x₀` (`0 < p < 1`, `0 < x₀`), and measurable decision region
`A : Set β`, the channel mutual information is finite and satisfies
`h_bin(p) - h_bin((1 - p) * (κ 0).real A + p * (κ x₀).real Aᶜ) ≤ I(μ, κ).toReal`. -/
theorem binary_fano_lower_bound {β : Type*} [MeasurableSpace β]
    (κ : Kernel ℝ β) [IsMarkovKernel κ] {p x₀ : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hx₀ : 0 < x₀) {A : Set β} (hA : MeasurableSet A) :
    channelMutualInfo (binaryInputMeasure p x₀) κ ≠ ⊤ ∧
      Real.binEntropy p - Real.binEntropy ((1 - p) * (κ 0).real A + p * (κ x₀).real Aᶜ) ≤
        (channelMutualInfo (binaryInputMeasure p x₀) κ).toReal := by
  classical
  let μ := binaryInputMeasure p x₀
  have hμ : IsProbabilityMeasure μ := isProbabilityMeasure_binaryInputMeasure hp0.le hp1.le x₀
  have hfin : channelMutualInfo μ κ ≠ ⊤ :=
    channelMutualInfo_binaryInputMeasure_ne_top κ hp0 hp1 x₀
  refine ⟨hfin, ?_⟩
  let P : Measure (ℝ × β) := μ ⊗ₘ κ
  let f : ℝ → Bool := fun x ↦ if x = 0 then false else true
  let g : β → Bool := fun y ↦ if y ∈ A then true else false
  have hf : Measurable f :=
    Measurable.ite (measurableSet_singleton 0) measurable_const measurable_const
  have hg : Measurable g := Measurable.ite hA measurable_const measurable_const
  have hdpi : (mutualInfoRV (f ∘ Prod.fst) (g ∘ Prod.snd) P).toReal ≤
      (channelMutualInfo μ κ).toReal := by
    have hle := mutualInfoRV_comp_le (P := P) measurable_fst.aemeasurable
      measurable_snd.aemeasurable hf hg
    have hrhs : mutualInfoRV Prod.fst Prod.snd P = channelMutualInfo μ κ := by
      rw [mutualInfoRV_def, show (fun ω : ℝ × β ↦ (ω.1, ω.2)) = id from rfl, Measure.map_id,
        channelMutualInfo_def]
    exact ENNReal.toReal_mono hfin (hle.trans_eq hrhs)
  have hmi_eq : (mutualInfoRV (f ∘ Prod.fst) (g ∘ Prod.snd) P).toReal =
      shannonEntropyRVReal (f ∘ Prod.fst) P -
        condEntropyRVReal (f ∘ Prod.fst) (g ∘ Prod.snd) P :=
    toReal_mutualInfoRV_eq_sub_condEntropyRVReal (hf.comp measurable_fst).aemeasurable
      (hg.comp measurable_snd).aemeasurable
  have hmap_fst : P.map (f ∘ Prod.fst) = μ.map f := by
    rw [← Measure.map_map hf measurable_fst, ← Measure.fst, Measure.fst_compProd]
  have htrue : (μ.map f).real {true} = p := by
    rw [Measure.real, Measure.map_apply hf (measurableSet_singleton true)]
    have hpre : f ⁻¹' {true} = {x : ℝ | x ≠ 0} := by
      ext x
      simp [f]
    rw [hpre, binaryInputMeasure_apply]
    have h0 : ¬ (0 : ℝ) ∈ {x : ℝ | x ≠ 0} := by simp
    have hx : x₀ ∈ {x : ℝ | x ≠ 0} := hx₀.ne'
    simp [h0, hx, ENNReal.toReal_ofReal hp0.le]
  have hfalse : (μ.map f).real {false} = 1 - p := by
    rw [Measure.real, Measure.map_apply hf (measurableSet_singleton false)]
    have hpre : f ⁻¹' {false} = {0} := by
      ext x
      simp [f]
    rw [hpre, binaryInputMeasure_apply]
    have hx : ¬ x₀ ∈ ({0} : Set ℝ) := by simp [hx₀.ne']
    simp [hx, ENNReal.toReal_ofReal (sub_nonneg.mpr hp1.le)]
  have hshannon : shannonEntropyRVReal (f ∘ Prod.fst) P = Real.binEntropy p := by
    rw [shannonEntropyRVReal_def, hmap_fst, shannonEntropyReal_def, Fintype.sum_bool,
      htrue, hfalse, Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
  have hfano : condEntropyRVReal (f ∘ Prod.fst) (g ∘ Prod.snd) P ≤
      Real.binEntropy (P.real {ω : ℝ × β | id ((g ∘ Prod.snd) ω) ≠ (f ∘ Prod.fst) ω}) :=
    condEntropyRVReal_le_binEntropy_of_card_two Fintype.card_bool
      (hf.comp measurable_fst).aemeasurable (hg.comp measurable_snd).aemeasurable measurable_id
  let E_err : Set (ℝ × β) := {ω : ℝ × β | id ((g ∘ Prod.snd) ω) ≠ (f ∘ Prod.fst) ω}
  have hE_err : MeasurableSet E_err := by
    have hsub : E_err = (fun ω : ℝ × β ↦ (g ω.2, f ω.1)) ⁻¹' {z : Bool × Bool | z.1 ≠ z.2} := rfl
    rw [hsub]
    exact MeasurableSet.of_discrete.preimage
      ((hg.comp measurable_snd).prodMk (hf.comp measurable_fst))
  have herr_eq : P.real E_err = (1 - p) * (κ 0).real A + p * (κ x₀).real Aᶜ := by
    have h0 : Prod.mk (0 : ℝ) ⁻¹' E_err = A := by
      ext y
      simp [E_err, f, g]
    have hx : Prod.mk x₀ ⁻¹' E_err = Aᶜ := by
      ext y
      simp [E_err, f, g, hx₀.ne']
    have hmeas_eq : P E_err = ENNReal.ofReal (1 - p) * κ 0 A + ENNReal.ofReal p * κ x₀ Aᶜ := by
      rw [Measure.compProd_apply hE_err, lintegral_binaryInputMeasure, h0, hx]
    rw [Measure.real, hmeas_eq,
      ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _))
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)),
      ENNReal.toReal_mul, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (sub_nonneg.mpr hp1.le), ENNReal.toReal_ofReal hp0.le,
      ← Measure.real, ← Measure.real]
  change condEntropyRVReal (f ∘ Prod.fst) (g ∘ Prod.snd) P ≤
    Real.binEntropy (P.real E_err) at hfano
  rw [herr_eq] at hfano
  linarith

end BinaryFanoLowerBound

end Papers.arxiv_2310_15756

end
