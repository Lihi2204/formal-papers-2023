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

public import PaperLib.InformationTheory.KullbackLeibler.MutualInformation
public import Mathlib.Probability.Kernel.Composition.Lemmas
public import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Basic

import Mathlib.InformationTheory.KullbackLeibler.DataProcessing
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Affine

/-!
# JCM System Model, Complex AWGN Channel, Data Processing Inequality, and MI-OBJ

This module formalizes Section II (`Proposed JCM Framework`, Fig. 1 `\label{jcm}`, MAP decoding in
Eqs. (1)–(2), parallel vs. cascading recovery via the data processing inequality, and `MI-OBJ` in
Eq. (3) `\label{obj}`) together with Appendix A Eq. (23) of Yufei Bo, Yiheng Duan,
Shuo Shao, and Meixia Tao, *Joint Coding-Modulation for Digital Semantic Communications via
Variational Autoencoder* (`arXiv:2310.06690v2`), under standard Lean axioms.

## Main declarations

* `avgTransmitPower`, `SatisfiesAvgPowerConstraint`, `channelSNR`, `awgnChannelKernel`,
  `hasLaw_add_awgnChannelKernel`: average transmit power $\|\mathbf{z}\|^2 / n$, distributional
  power constraint, SNR $P / \sigma^2$, and the proper complex Gaussian AWGN channel kernel
  $\hat{\mathbf{Z}} = \mathbf{Z} + \boldsymbol{\varepsilon}$ with
  $\boldsymbol{\varepsilon} \sim \mathcal{CN}(\mathbf{0}, \sigma^2 \mathbf{I}_n)$.
* `jcmEncoderLift`, `jcmChannelLift`, `jcmJointLaw`, `jcmReceivedLaw`, `jcmSemanticReceivedLaw`,
  `jcmSourceReceivedLaw`: Markov-chain coupling and marginals of
  $\mathbf{S} \to \mathbf{X} \to \mathbf{Z} \to \hat{\mathbf{Z}}$, with Lebesgue and Bochner
  expansions (`lintegral_jcmReceivedLaw`, `integral_jcmReceivedLaw` for Eq. (23) `\label{pz}`) and
  kernel composition identities (`jcmReceivedLaw_eq_bind`, `jcmSourceReceivedLaw_eq_compProd`).
* `IsMAPEstimate`, `isMAPEstimate_log_iff`, `exists_isMAPEstimate_of_fintype`: MAP decoding
  (Eqs. (1)–(2)), log-score invariance, and finite nonempty existence.
* `mutualInfo_parallelComp_id_left_le`, `cascadingSourceLaw`, `cascadingSemanticLaw`,
  `mutualInfo_cascading_le`, `mutualInfo_cascading_deterministic_le`: right-hand Markov-kernel data
  processing inequality for `InformationTheory.mutualInfo` and cascading recovery chain
  $\mathbf{S} \to \hat{\mathbf{Z}} \to \hat{\mathbf{X}} \to \hat{\mathbf{S}}$.
* `miObj`, `miObj_nonneg`, `miObj_const_channel`, `miObj_diagonalBoolMeasure_pos`,
  `transmissionRate`, `transmissionRate_cifar10_128`: mutual information objective
  $I_\theta(\mathbf{S}; \hat{\mathbf{Z}}) + \lambda I_\theta(\mathbf{X}; \hat{\mathbf{Z}})$
  (Eq. (3) `\label{obj}`), nonnegativity, constant-channel vanishing, strictly positive binary
  witness, and channel-uses-per-source-dimension transmission rate $r = n / k$ (Section IV-C
  Eq. (20)).

## Source correspondence

* Section II-A (`conference_101719.tex`, lines 200–250), Fig. 1, Eqs. (1)–(2):
  `avgTransmitPower`, `SatisfiesAvgPowerConstraint`, `channelSNR`, `awgnChannelKernel`,
  `hasLaw_add_awgnChannelKernel`, `jcmJointLaw`, `jcmReceivedLaw`, `jcmSemanticReceivedLaw`,
  `jcmSourceReceivedLaw`, `IsMAPEstimate`, `isMAPEstimate_log_iff`,
  `exists_isMAPEstimate_of_fintype`, `mutualInfo_parallelComp_id_left_le`,
  `mutualInfo_cascading_le`, `mutualInfo_cascading_deterministic_le`.
* Section II-B (`conference_101719.tex`, lines 252–273), Eq. (3): `miObj`,
  `miObj_nonneg`, `miObj_const_channel`, `miObj_diagonalBoolMeasure_id`,
  `miObj_diagonalBoolMeasure_pos`.
* Section IV-C (`conference_101719.tex`, lines 1025–1033), Eq. (20): `transmissionRate`,
  `transmissionRate_pos`, `transmissionRate_cifar10_128`.
* Appendix A (`conference_101719.tex`, lines 1414–1419), Eq. (23):
  `lintegral_jcmReceivedLaw`, `integral_jcmReceivedLaw`, `jcmReceivedLaw_eq_bind`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2310_06690

open MeasureTheory ProbabilityTheory InformationTheory TauCeti.Probability
open scoped ENNReal Matrix ComplexOrder

noncomputable section

/-! ### Transmit Power, Channel SNR, and Proper Complex AWGN Channel -/

/-- Average transmit power per channel use $\frac{1}{n} \sum_{i=0}^{n-1} \|z_i\|^2$ on
$\mathbb{C}^n$. -/
def avgTransmitPower {n : ℕ} (z : Fin n → ℂ) : ℝ := (∑ i : Fin n, ‖z i‖ ^ 2) / (n : ℝ)

/-- Definitional unfolding of `avgTransmitPower`. -/
theorem avgTransmitPower_def {n : ℕ} (z : Fin n → ℂ) :
    avgTransmitPower z = (∑ i : Fin n, ‖z i‖ ^ 2) / (n : ℝ) := (rfl)

/-- Average transmit power is nonnegative for every codeword. -/
theorem avgTransmitPower_nonneg {n : ℕ} (z : Fin n → ℂ) : 0 ≤ avgTransmitPower z :=
  div_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Nat.cast_nonneg n)

/-- The zero codeword has zero average transmit power. -/
@[simp, grind =]
theorem avgTransmitPower_zero (n : ℕ) : avgTransmitPower (0 : Fin n → ℂ) = 0 := by
  simp [avgTransmitPower]

/-- A constant codeword $(c, \dots, c) \in \mathbb{C}^n$ ($n > 0$) has average power $\|c\|^2$. -/
@[simp]
theorem avgTransmitPower_const {n : ℕ} (hn : 0 < n) (c : ℂ) :
    avgTransmitPower (fun _ : Fin n ↦ c) = ‖c‖ ^ 2 := by
  simp [avgTransmitPower, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr hn.ne' : (n : ℝ) ≠ 0)]

/-- Scaling a complex codeword by $a \in \mathbb{C}$ scales `avgTransmitPower` by $\|a\|^2$. -/
theorem avgTransmitPower_smul {n : ℕ} (a : ℂ) (z : Fin n → ℂ) :
    avgTransmitPower (a • z) = ‖a‖ ^ 2 * avgTransmitPower z := by
  simp only [avgTransmitPower, Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, ← Finset.mul_sum,
    mul_div_assoc]

/-- Average transmit power is continuous on $\mathbb{C}^n$. -/
@[fun_prop]
theorem continuous_avgTransmitPower {n : ℕ} : Continuous (avgTransmitPower (n := n)) := by
  unfold avgTransmitPower; fun_prop

/-- Average transmit power is Borel measurable on $\mathbb{C}^n$. -/
@[fun_prop]
theorem measurable_avgTransmitPower {n : ℕ} : Measurable (avgTransmitPower (n := n)) :=
  continuous_avgTransmitPower.measurable

/-- Distributional average transmit power constraint $\mathbb{E}_{\mu_Z}[\|\mathbf{Z}\|^2 / n] =
P$. -/
def SatisfiesAvgPowerConstraint {n : ℕ} (μZ : Measure (Fin n → ℂ)) (P : ℝ) : Prop :=
  Integrable avgTransmitPower μZ ∧ ∫ z, avgTransmitPower z ∂μZ = P

/-- Definitional unfolding of `SatisfiesAvgPowerConstraint`. -/
theorem satisfiesAvgPowerConstraint_def {n : ℕ} (μZ : Measure (Fin n → ℂ)) (P : ℝ) :
    SatisfiesAvgPowerConstraint μZ P =
      (Integrable avgTransmitPower μZ ∧ ∫ z, avgTransmitPower z ∂μZ = P) := (rfl)

/-- Equivalence characterization of `SatisfiesAvgPowerConstraint`. -/
@[simp, grind =]
theorem satisfiesAvgPowerConstraint_iff {n : ℕ} {μZ : Measure (Fin n → ℂ)} {P : ℝ} :
    SatisfiesAvgPowerConstraint μZ P ↔
      Integrable avgTransmitPower μZ ∧ ∫ z, avgTransmitPower z ∂μZ = P := Iff.rfl

/-- Any distribution satisfying average transmit power constraint $P$ has $0 \le P$. -/
theorem satisfiesAvgPowerConstraint_nonneg {n : ℕ} {μZ : Measure (Fin n → ℂ)} {P : ℝ}
    (h : SatisfiesAvgPowerConstraint μZ P) : 0 ≤ P :=
  h.2 ▸ integral_nonneg fun z ↦ avgTransmitPower_nonneg z

/-- Channel signal-to-noise ratio $\mathrm{SNR} = P / \sigma^2$. -/
def channelSNR (P σSq : ℝ) : ℝ := P / σSq

/-- Definitional unfolding of `channelSNR`. -/
theorem channelSNR_def (P σSq : ℝ) : channelSNR P σSq = P / σSq := (rfl)

/-- Channel SNR is nonnegative for nonnegative signal power and noise variance. -/
theorem channelSNR_nonneg {P σSq : ℝ} (hP : 0 ≤ P) (hσ : 0 ≤ σSq) : 0 ≤ channelSNR P σSq :=
  div_nonneg hP hσ

/-- Channel SNR is strictly positive for strictly positive signal power and noise variance. -/
theorem channelSNR_pos {P σSq : ℝ} (hP : 0 < P) (hσ : 0 < σSq) : 0 < channelSNR P σSq :=
  div_pos hP hσ

/-- Complex AWGN channel kernel on $\mathbb{C}^n$ sending $z$ to
$\mathcal{CN}(z, \sigma^2 \mathbf{I}_n)$. -/
def awgnChannelKernel (n : ℕ) (σSq : ℝ) : Kernel (Fin n → ℂ) (Fin n → ℂ) where
  toFun z := properComplexGaussianMeasure z ((σSq : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ))
  measurable' := by
    let C : Matrix (Fin n) (Fin n) ℂ := (σSq : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ)
    exact measurable_properComplexGaussianMeasure.comp
      (measurable_id.prodMk (measurable_const (a := fun i j ↦ C i j)))

/-- Underlying transition function of `awgnChannelKernel`. -/
theorem awgnChannelKernel_def (n : ℕ) (σSq : ℝ) :
    ⇑(awgnChannelKernel n σSq) =
      fun z ↦ properComplexGaussianMeasure z ((σSq : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ)) := (rfl)

/-- Pointwise transition law of `awgnChannelKernel` at codeword $z \in \mathbb{C}^n$. -/
@[simp, grind =]
theorem awgnChannelKernel_apply (n : ℕ) (σSq : ℝ) (z : Fin n → ℂ) :
    awgnChannelKernel n σSq z =
      properComplexGaussianMeasure z ((σSq : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ)) := (rfl)

/-- `awgnChannelKernel` is a Markov kernel for all `n` and `σSq`. -/
instance isMarkovKernel_awgnChannelKernel (n : ℕ) (σSq : ℝ) :
    IsMarkovKernel (awgnChannelKernel n σSq) :=
  ⟨fun z ↦ by rw [awgnChannelKernel_apply]; infer_instance⟩

/-- At zero noise variance, `awgnChannelKernel` reduces to the Dirac transition $z \mapsto
\delta_z$. -/
theorem awgnChannelKernel_zero (n : ℕ) (z : Fin n → ℂ) :
    awgnChannelKernel n 0 z = Measure.dirac z := by simp [awgnChannelKernel_apply]

/-- Translating $\mathcal{CN}(\mathbf{0}, \sigma^2 \mathbf{I}_n)$ by $z$ yields
`awgnChannelKernel n σSq z`. -/
theorem map_add_properComplexGaussianMeasure_zero (n : ℕ) (σSq : ℝ) (z : Fin n → ℂ) :
    (properComplexGaussianMeasure 0 ((σSq : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ))).map
        (fun e ↦ z + e) = awgnChannelKernel n σSq z := by
  let C : Matrix (Fin n) (Fin n) ℂ := (σSq : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ)
  rw [awgnChannelKernel_apply]
  by_cases hC : C.PosSemidef
  · simpa [C, add_comm] using map_affine_properComplexGaussianMeasure (0 : Fin n → ℂ) hC 1 z
  · rw [properComplexGaussianMeasure_of_not_posSemidef 0 hC,
      properComplexGaussianMeasure_of_not_posSemidef z hC,
      Measure.map_dirac' (by fun_prop), add_zero]

/-- Additive AWGN noise law: if $\boldsymbol{\varepsilon} \sim \mathcal{CN}(\mathbf{0},
\sigma^2 \mathbf{I}_n)$ under $P$, then $z + \boldsymbol{\varepsilon}$ has law
`awgnChannelKernel n σSq z` under $P$. -/
theorem hasLaw_add_awgnChannelKernel {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n : ℕ} {σSq : ℝ} {ε : Ω → Fin n → ℂ} (z : Fin n → ℂ)
    (hε : HasLaw ε
      (properComplexGaussianMeasure 0 ((σSq : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ))) P) :
    HasLaw (fun ω ↦ z + ε ω) (awgnChannelKernel n σSq z) P :=
  (HasLaw.mk (by fun_prop) (map_add_properComplexGaussianMeasure_zero n σSq z)).comp hε

/-! ### JCM Markov Chain `S → X → Z → ZHat` and Marginal Laws -/

section MarkovChain

private lemma prodMkLeft_comp_measure {α β γ : Type*}
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
    (μ : Measure (α × β)) (κ : Kernel β γ) : κ.prodMkLeft α ∘ₘ μ = κ ∘ₘ μ.snd := by
  rw [Measure.snd, ← Measure.deterministic_comp_eq_map measurable_snd,
    Measure.comp_assoc, Kernel.comp_deterministic_eq_comap, Kernel.prodMkLeft]

/-- Markov lift of encoder-modulator $\kappa_{\mathrm{en}} : X \leadsto Z$ to $(S \times X)
\leadsto Z$. -/
def jcmEncoderLift (S : Type*) {X Z : Type*} [MeasurableSpace S] [MeasurableSpace X]
    [MeasurableSpace Z] (κEn : Kernel X Z) : Kernel (S × X) Z :=
  κEn.comap Prod.snd measurable_snd

/-- Definitional unfolding of `jcmEncoderLift`. -/
theorem jcmEncoderLift_def (S : Type*) {X Z : Type*} [MeasurableSpace S] [MeasurableSpace X]
    [MeasurableSpace Z] (κEn : Kernel X Z) :
    jcmEncoderLift S κEn = κEn.comap Prod.snd measurable_snd := (rfl)

/-- Markov lift of channel $\kappa_{\mathrm{ch}} : Z \leadsto \hat{Z}$ to $((S \times X) \times Z)
\leadsto \hat{Z}$. -/
def jcmChannelLift (S X : Type*) {Z ZHat : Type*} [MeasurableSpace S] [MeasurableSpace X]
    [MeasurableSpace Z] [MeasurableSpace ZHat] (κCh : Kernel Z ZHat) :
    Kernel ((S × X) × Z) ZHat := κCh.comap Prod.snd measurable_snd

/-- Definitional unfolding of `jcmChannelLift`. -/
theorem jcmChannelLift_def (S X : Type*) {Z ZHat : Type*} [MeasurableSpace S]
    [MeasurableSpace X] [MeasurableSpace Z] [MeasurableSpace ZHat] (κCh : Kernel Z ZHat) :
    jcmChannelLift S X κCh = κCh.comap Prod.snd measurable_snd := (rfl)

variable {S X Z ZHat : Type*} [MeasurableSpace S] [MeasurableSpace X]
  [MeasurableSpace Z] [MeasurableSpace ZHat]

/-- Pointwise evaluation of `jcmEncoderLift` depends only on `sx.2`. -/
@[simp, grind =]
theorem jcmEncoderLift_apply (κEn : Kernel X Z) (sx : S × X) :
    jcmEncoderLift S κEn sx = κEn sx.2 := (rfl)

instance isSFiniteKernel_jcmEncoderLift (κEn : Kernel X Z) [IsSFiniteKernel κEn] :
    IsSFiniteKernel (jcmEncoderLift S κEn) := by rw [jcmEncoderLift_def]; infer_instance

instance isMarkovKernel_jcmEncoderLift (κEn : Kernel X Z) [IsMarkovKernel κEn] :
    IsMarkovKernel (jcmEncoderLift S κEn) := by rw [jcmEncoderLift_def]; infer_instance

/-- Pointwise evaluation of `jcmChannelLift` depends only on `sxz.2`. -/
@[simp, grind =]
theorem jcmChannelLift_apply (κCh : Kernel Z ZHat) (sxz : (S × X) × Z) :
    jcmChannelLift S X κCh sxz = κCh sxz.2 := (rfl)

instance isSFiniteKernel_jcmChannelLift (κCh : Kernel Z ZHat) [IsSFiniteKernel κCh] :
    IsSFiniteKernel (jcmChannelLift S X κCh) := by rw [jcmChannelLift_def]; infer_instance

instance isMarkovKernel_jcmChannelLift (κCh : Kernel Z ZHat) [IsMarkovKernel κCh] :
    IsMarkovKernel (jcmChannelLift S X κCh) := by rw [jcmChannelLift_def]; infer_instance

/-- Full four-stage JCM Markov-chain law on $((S \times X) \times Z) \times \hat{Z}$. -/
def jcmJointLaw (μSX : Measure (S × X)) (κEn : Kernel X Z) (κCh : Kernel Z ZHat) :
    Measure (((S × X) × Z) × ZHat) :=
  (μSX ⊗ₘ jcmEncoderLift S κEn) ⊗ₘ jcmChannelLift S X κCh

/-- Definitional unfolding of `jcmJointLaw`. -/
theorem jcmJointLaw_def (μSX : Measure (S × X)) (κEn : Kernel X Z) (κCh : Kernel Z ZHat) :
    jcmJointLaw μSX κEn κCh = (μSX ⊗ₘ jcmEncoderLift S κEn) ⊗ₘ jcmChannelLift S X κCh := (rfl)

instance sFinite_jcmJointLaw (μSX : Measure (S × X))
    (κEn : Kernel X Z) (κCh : Kernel Z ZHat) :
    SFinite (jcmJointLaw μSX κEn κCh) := by rw [jcmJointLaw_def]; infer_instance

instance isProbabilityMeasure_jcmJointLaw (μSX : Measure (S × X)) [IsProbabilityMeasure μSX]
    (κEn : Kernel X Z) [IsMarkovKernel κEn] (κCh : Kernel Z ZHat) [IsMarkovKernel κCh] :
    IsProbabilityMeasure (jcmJointLaw μSX κEn κCh) := by rw [jcmJointLaw_def]; infer_instance

/-- Iterated Lebesgue integral expansion against `jcmJointLaw`. -/
theorem lintegral_jcmJointLaw (μSX : Measure (S × X)) [SFinite μSX]
    (κEn : Kernel X Z) [IsSFiniteKernel κEn] (κCh : Kernel Z ZHat) [IsSFiniteKernel κCh]
    {f : (((S × X) × Z) × ZHat) → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ p, f p ∂jcmJointLaw μSX κEn κCh =
      ∫⁻ sx, ∫⁻ z, ∫⁻ zHat, f ((sx, z), zHat) ∂(κCh z) ∂(κEn sx.2) ∂μSX := by
  rw [jcmJointLaw_def, Measure.lintegral_compProd hf,
    Measure.lintegral_compProd hf.lintegral_kernel_prod_right']; rfl

private lemma integrable_integral_measure_compProd {α β E : Type*}
    [MeasurableSpace α] [MeasurableSpace β] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {μ : Measure α} [SFinite μ] {κ : Kernel α β} [IsSFiniteKernel κ]
    {g : α × β → E} (hg : Integrable g (μ ⊗ₘ κ)) :
    Integrable (fun a ↦ ∫ b, g (a, b) ∂κ a) μ := by
  rw [Measure.compProd] at hg; simpa using hg.integral_compProd

/-- Iterated Bochner integral expansion against `jcmJointLaw`. -/
theorem integral_jcmJointLaw {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (μSX : Measure (S × X)) [SFinite μSX] (κEn : Kernel X Z) [IsSFiniteKernel κEn]
    (κCh : Kernel Z ZHat) [IsSFiniteKernel κCh]
    {g : (((S × X) × Z) × ZHat) → E} (hg : Integrable g (jcmJointLaw μSX κEn κCh)) :
    ∫ p, g p ∂jcmJointLaw μSX κEn κCh =
      ∫ sx, ∫ z, ∫ zHat, g ((sx, z), zHat) ∂(κCh z) ∂(κEn sx.2) ∂μSX := by
  rw [jcmJointLaw_def] at hg ⊢
  rw [Measure.integral_compProd hg,
    Measure.integral_compProd (integrable_integral_measure_compProd hg)]; rfl

/-- Marginal distribution of the received sequence $\hat{\mathbf{Z}}$ under the JCM Markov chain. -/
def jcmReceivedLaw (μSX : Measure (S × X)) (κEn : Kernel X Z) (κCh : Kernel Z ZHat) :
    Measure ZHat := (jcmJointLaw μSX κEn κCh).snd

/-- Definitional unfolding of `jcmReceivedLaw`. -/
theorem jcmReceivedLaw_def (μSX : Measure (S × X)) (κEn : Kernel X Z) (κCh : Kernel Z ZHat) :
    jcmReceivedLaw μSX κEn κCh = (jcmJointLaw μSX κEn κCh).snd := (rfl)

instance sFinite_jcmReceivedLaw (μSX : Measure (S × X))
    (κEn : Kernel X Z) (κCh : Kernel Z ZHat) :
    SFinite (jcmReceivedLaw μSX κEn κCh) := by rw [jcmReceivedLaw_def]; infer_instance

instance isProbabilityMeasure_jcmReceivedLaw (μSX : Measure (S × X)) [IsProbabilityMeasure μSX]
    (κEn : Kernel X Z) [IsMarkovKernel κEn] (κCh : Kernel Z ZHat) [IsMarkovKernel κCh] :
    IsProbabilityMeasure (jcmReceivedLaw μSX κEn κCh) := by rw [jcmReceivedLaw_def]; infer_instance

/-- Markov marginalization of `jcmReceivedLaw` as sequential bind from $(\mu_{SX})_2$. -/
theorem jcmReceivedLaw_eq_bind (μSX : Measure (S × X)) [SFinite μSX]
    (κEn : Kernel X Z) [IsSFiniteKernel κEn] (κCh : Kernel Z ZHat) [IsSFiniteKernel κCh] :
    jcmReceivedLaw μSX κEn κCh = κCh ∘ₘ (κEn ∘ₘ μSX.snd) := by
  rw [jcmReceivedLaw_def, jcmJointLaw_def, Measure.snd_compProd]
  change (κCh.prodMkLeft (S × X)) ∘ₘ (μSX ⊗ₘ jcmEncoderLift S κEn) = _
  rw [Measure.prodMkLeft_comp_compProd]
  exact congrArg (κCh ∘ₘ ·) (prodMkLeft_comp_measure μSX κEn)

/-- Lebesgue integral expansion of `jcmReceivedLaw` over $S \to X \to Z \to \hat{Z}$. -/
theorem lintegral_jcmReceivedLaw (μSX : Measure (S × X)) [SFinite μSX]
    (κEn : Kernel X Z) [IsSFiniteKernel κEn] (κCh : Kernel Z ZHat) [IsSFiniteKernel κCh]
    {f : ZHat → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ zHat, f zHat ∂jcmReceivedLaw μSX κEn κCh =
      ∫⁻ sx, ∫⁻ z, ∫⁻ zHat, f zHat ∂(κCh z) ∂(κEn sx.2) ∂μSX := by
  rw [jcmReceivedLaw_def, Measure.snd, lintegral_map hf measurable_snd,
    lintegral_jcmJointLaw μSX κEn κCh (by fun_prop)]

/-- Bochner integral expansion of `jcmReceivedLaw` over $S \to X \to Z \to \hat{Z}$. -/
theorem integral_jcmReceivedLaw {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (μSX : Measure (S × X)) [SFinite μSX] (κEn : Kernel X Z) [IsSFiniteKernel κEn]
    (κCh : Kernel Z ZHat) [IsSFiniteKernel κCh]
    {g : ZHat → E} (hg : Integrable g (jcmReceivedLaw μSX κEn κCh)) :
    ∫ zHat, g zHat ∂jcmReceivedLaw μSX κEn κCh =
      ∫ sx, ∫ z, ∫ zHat, g zHat ∂(κCh z) ∂(κEn sx.2) ∂μSX := by
  rw [jcmReceivedLaw_def, Measure.snd,
    integral_map measurable_snd.aemeasurable hg.aestronglyMeasurable]
  exact integral_jcmJointLaw μSX κEn κCh
    ((integrable_map_measure hg.aestronglyMeasurable measurable_snd.aemeasurable).mp hg)

/-- Joint marginal law of semantic information and received sequence $(\mathbf{S},
\hat{\mathbf{Z}})$. -/
def jcmSemanticReceivedLaw (μSX : Measure (S × X)) (κEn : Kernel X Z) (κCh : Kernel Z ZHat) :
    Measure (S × ZHat) := (jcmJointLaw μSX κEn κCh).map (fun p ↦ (p.1.1.1, p.2))

/-- Definitional unfolding of `jcmSemanticReceivedLaw`. -/
theorem jcmSemanticReceivedLaw_def (μSX : Measure (S × X)) (κEn : Kernel X Z)
    (κCh : Kernel Z ZHat) :
    jcmSemanticReceivedLaw μSX κEn κCh =
      (jcmJointLaw μSX κEn κCh).map (fun p ↦ (p.1.1.1, p.2)) := (rfl)

instance isProbabilityMeasure_jcmSemanticReceivedLaw (μSX : Measure (S × X))
    [IsProbabilityMeasure μSX] (κEn : Kernel X Z) [IsMarkovKernel κEn]
    (κCh : Kernel Z ZHat) [IsMarkovKernel κCh] :
    IsProbabilityMeasure (jcmSemanticReceivedLaw μSX κEn κCh) :=
  ⟨by rw [jcmSemanticReceivedLaw_def, Measure.map_apply (by fun_prop) .univ,
    Set.preimage_univ, measure_univ]⟩

/-- First marginal of `jcmSemanticReceivedLaw` recovers $(\mu_{SX})_1$. -/
@[simp]
theorem fst_jcmSemanticReceivedLaw (μSX : Measure (S × X)) [SFinite μSX]
    (κEn : Kernel X Z) [IsMarkovKernel κEn] (κCh : Kernel Z ZHat) [IsMarkovKernel κCh] :
    (jcmSemanticReceivedLaw μSX κEn κCh).fst = μSX.fst := by
  have hJoint : (jcmJointLaw μSX κEn κCh).fst.fst = μSX := by
    rw [jcmJointLaw_def, Measure.fst_compProd, Measure.fst_compProd]
  calc (jcmSemanticReceivedLaw μSX κEn κCh).fst
      = (jcmJointLaw μSX κEn κCh).map (fun p ↦ p.1.1.1) := by
          rw [jcmSemanticReceivedLaw_def, Measure.fst,
            Measure.map_map measurable_fst (by fun_prop)]; rfl
    _ = (jcmJointLaw μSX κEn κCh).fst.fst.fst := by
          symm; rw [Measure.fst, Measure.fst, Measure.fst,
            Measure.map_map measurable_fst measurable_fst,
            Measure.map_map (measurable_fst.comp measurable_fst) measurable_fst]; rfl
    _ = μSX.fst := by rw [hJoint]

/-- Second marginal of `jcmSemanticReceivedLaw` is `jcmReceivedLaw`. -/
@[simp]
theorem snd_jcmSemanticReceivedLaw (μSX : Measure (S × X)) (κEn : Kernel X Z)
    (κCh : Kernel Z ZHat) :
    (jcmSemanticReceivedLaw μSX κEn κCh).snd = jcmReceivedLaw μSX κEn κCh := by
  rw [jcmSemanticReceivedLaw_def, Measure.snd, Measure.map_map measurable_snd (by fun_prop)]; rfl

/-- Lebesgue integral expansion of `jcmSemanticReceivedLaw`. -/
theorem lintegral_jcmSemanticReceivedLaw (μSX : Measure (S × X)) [SFinite μSX]
    (κEn : Kernel X Z) [IsSFiniteKernel κEn] (κCh : Kernel Z ZHat) [IsSFiniteKernel κCh]
    {f : S × ZHat → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ sz, f sz ∂jcmSemanticReceivedLaw μSX κEn κCh =
      ∫⁻ sx, ∫⁻ z, ∫⁻ zHat, f (sx.1, zHat) ∂(κCh z) ∂(κEn sx.2) ∂μSX := by
  rw [jcmSemanticReceivedLaw_def, lintegral_map hf (by fun_prop),
    lintegral_jcmJointLaw μSX κEn κCh (by fun_prop)]

/-- Bochner integral expansion of `jcmSemanticReceivedLaw`. -/
theorem integral_jcmSemanticReceivedLaw {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (μSX : Measure (S × X)) [SFinite μSX] (κEn : Kernel X Z) [IsSFiniteKernel κEn]
    (κCh : Kernel Z ZHat) [IsSFiniteKernel κCh]
    {g : S × ZHat → E} (hg : Integrable g (jcmSemanticReceivedLaw μSX κEn κCh)) :
    ∫ sz, g sz ∂jcmSemanticReceivedLaw μSX κEn κCh =
      ∫ sx, ∫ z, ∫ zHat, g (sx.1, zHat) ∂(κCh z) ∂(κEn sx.2) ∂μSX := by
  have hproj : Measurable (fun p : ((S × X) × Z) × ZHat ↦ (p.1.1.1, p.2)) := by fun_prop
  rw [jcmSemanticReceivedLaw_def, integral_map hproj.aemeasurable hg.aestronglyMeasurable]
  exact integral_jcmJointLaw μSX κEn κCh
    ((integrable_map_measure hg.aestronglyMeasurable hproj.aemeasurable).mp hg)

/-- Joint marginal law of source data and received sequence $(\mathbf{X}, \hat{\mathbf{Z}})$. -/
def jcmSourceReceivedLaw (μSX : Measure (S × X)) (κEn : Kernel X Z) (κCh : Kernel Z ZHat) :
    Measure (X × ZHat) := (jcmJointLaw μSX κEn κCh).map (fun p ↦ (p.1.1.2, p.2))

/-- Definitional unfolding of `jcmSourceReceivedLaw`. -/
theorem jcmSourceReceivedLaw_def (μSX : Measure (S × X)) (κEn : Kernel X Z)
    (κCh : Kernel Z ZHat) :
    jcmSourceReceivedLaw μSX κEn κCh =
      (jcmJointLaw μSX κEn κCh).map (fun p ↦ (p.1.1.2, p.2)) := (rfl)

instance isProbabilityMeasure_jcmSourceReceivedLaw (μSX : Measure (S × X))
    [IsProbabilityMeasure μSX] (κEn : Kernel X Z) [IsMarkovKernel κEn]
    (κCh : Kernel Z ZHat) [IsMarkovKernel κCh] :
    IsProbabilityMeasure (jcmSourceReceivedLaw μSX κEn κCh) :=
  ⟨by rw [jcmSourceReceivedLaw_def, Measure.map_apply (by fun_prop) .univ,
    Set.preimage_univ, measure_univ]⟩

/-- First marginal of `jcmSourceReceivedLaw` recovers $(\mu_{SX})_2$. -/
@[simp]
theorem fst_jcmSourceReceivedLaw (μSX : Measure (S × X)) [SFinite μSX]
    (κEn : Kernel X Z) [IsMarkovKernel κEn] (κCh : Kernel Z ZHat) [IsMarkovKernel κCh] :
    (jcmSourceReceivedLaw μSX κEn κCh).fst = μSX.snd := by
  have hJoint : (jcmJointLaw μSX κEn κCh).fst.fst = μSX := by
    rw [jcmJointLaw_def, Measure.fst_compProd, Measure.fst_compProd]
  calc (jcmSourceReceivedLaw μSX κEn κCh).fst
      = (jcmJointLaw μSX κEn κCh).map (fun p ↦ p.1.1.2) := by
          rw [jcmSourceReceivedLaw_def, Measure.fst,
            Measure.map_map measurable_fst (by fun_prop)]; rfl
    _ = (jcmJointLaw μSX κEn κCh).fst.fst.snd := by
          symm; rw [Measure.snd, Measure.fst, Measure.fst,
            Measure.map_map measurable_snd measurable_fst,
            Measure.map_map (measurable_snd.comp measurable_fst) measurable_fst]; rfl
    _ = μSX.snd := by rw [hJoint]

/-- Second marginal of `jcmSourceReceivedLaw` is `jcmReceivedLaw`. -/
@[simp]
theorem snd_jcmSourceReceivedLaw (μSX : Measure (S × X)) (κEn : Kernel X Z)
    (κCh : Kernel Z ZHat) :
    (jcmSourceReceivedLaw μSX κEn κCh).snd = jcmReceivedLaw μSX κEn κCh := by
  rw [jcmSourceReceivedLaw_def, Measure.snd, Measure.map_map measurable_snd (by fun_prop)]; rfl

/-- Lebesgue integral expansion of `jcmSourceReceivedLaw`. -/
theorem lintegral_jcmSourceReceivedLaw (μSX : Measure (S × X)) [SFinite μSX]
    (κEn : Kernel X Z) [IsSFiniteKernel κEn] (κCh : Kernel Z ZHat) [IsSFiniteKernel κCh]
    {f : X × ZHat → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ xz, f xz ∂jcmSourceReceivedLaw μSX κEn κCh =
      ∫⁻ sx, ∫⁻ z, ∫⁻ zHat, f (sx.2, zHat) ∂(κCh z) ∂(κEn sx.2) ∂μSX := by
  rw [jcmSourceReceivedLaw_def, lintegral_map hf (by fun_prop),
    lintegral_jcmJointLaw μSX κEn κCh (by fun_prop)]

/-- Bochner integral expansion of `jcmSourceReceivedLaw`. -/
theorem integral_jcmSourceReceivedLaw {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (μSX : Measure (S × X)) [SFinite μSX] (κEn : Kernel X Z) [IsSFiniteKernel κEn]
    (κCh : Kernel Z ZHat) [IsSFiniteKernel κCh]
    {g : X × ZHat → E} (hg : Integrable g (jcmSourceReceivedLaw μSX κEn κCh)) :
    ∫ xz, g xz ∂jcmSourceReceivedLaw μSX κEn κCh =
      ∫ sx, ∫ z, ∫ zHat, g (sx.2, zHat) ∂(κCh z) ∂(κEn sx.2) ∂μSX := by
  have hproj : Measurable (fun p : ((S × X) × Z) × ZHat ↦ (p.1.1.2, p.2)) := by fun_prop
  rw [jcmSourceReceivedLaw_def, integral_map hproj.aemeasurable hg.aestronglyMeasurable]
  exact integral_jcmJointLaw μSX κEn κCh
    ((integrable_map_measure hg.aestronglyMeasurable hproj.aemeasurable).mp hg)

/-- `jcmSourceReceivedLaw` factors as $(\mu_{SX})_2 \otimes_m (\kappa_{\mathrm{ch}} \circ_k
\kappa_{\mathrm{en}})$. -/
theorem jcmSourceReceivedLaw_eq_compProd (μSX : Measure (S × X)) [SFinite μSX]
    (κEn : Kernel X Z) [IsSFiniteKernel κEn] (κCh : Kernel Z ZHat) [IsSFiniteKernel κCh] :
    jcmSourceReceivedLaw μSX κEn κCh = μSX.snd ⊗ₘ (κCh ∘ₖ κEn) := by
  refine Measure.ext_of_lintegral _ fun f hf ↦ ?_
  rw [lintegral_jcmSourceReceivedLaw μSX κEn κCh hf, Measure.lintegral_compProd hf,
    Measure.snd, lintegral_map hf.lintegral_kernel_prod_right' measurable_snd]
  exact lintegral_congr fun sx ↦ (Kernel.lintegral_comp κCh κEn sx.2
    (by fun_prop : Measurable fun zHat ↦ f (sx.2, zHat))).symm

end MarkovChain

/-! ### Maximum A Posteriori (MAP) Decoding -/

/-- Maximum a posteriori (MAP) decoding predicate maximizing `score zHat` over `Set.univ`. -/
def IsMAPEstimate {α β : Type*} (score : β → α → ℝ) (zHat : β) (aHat : α) : Prop :=
  IsMaxOn (score zHat) Set.univ aHat

/-- Definitional unfolding of `IsMAPEstimate`. -/
theorem isMAPEstimate_def {α β : Type*} (score : β → α → ℝ) (zHat : β) (aHat : α) :
    IsMAPEstimate score zHat aHat = IsMaxOn (score zHat) Set.univ aHat := (rfl)

/-- Pointwise dominance characterization of `IsMAPEstimate`. -/
@[simp, grind =]
theorem isMAPEstimate_iff {α β : Type*} {score : β → α → ℝ} {zHat : β} {aHat : α} :
    IsMAPEstimate score zHat aHat ↔ ∀ a : α, score zHat a ≤ score zHat aHat := by
  simp [IsMAPEstimate, isMaxOn_iff]

/-- Strictly positive posterior scores preserve MAP maximizers under `Real.log`. -/
theorem isMAPEstimate_log_iff {α β : Type*} {score : β → α → ℝ} {zHat : β} {aHat : α}
    (hpos : ∀ a : α, 0 < score zHat a) :
    IsMAPEstimate (fun z a ↦ Real.log (score z a)) zHat aHat ↔ IsMAPEstimate score zHat aHat := by
  simp_rw [isMAPEstimate_iff]; exact forall_congr' fun a ↦ Real.log_le_log_iff (hpos a) (hpos aHat)

/-- On any finite nonempty hypothesis space, a MAP estimate exists for every received vector. -/
theorem exists_isMAPEstimate_of_fintype {α β : Type*} [Finite α] [Nonempty α]
    (score : β → α → ℝ) (zHat : β) : ∃ aHat : α, IsMAPEstimate score zHat aHat := by
  cases nonempty_fintype α
  obtain ⟨aHat, _, haHat⟩ := Finset.exists_max_image Finset.univ (score zHat) Finset.univ_nonempty
  exact ⟨aHat, isMAPEstimate_iff.mpr fun a ↦ haHat a (Finset.mem_univ a)⟩

/-! ### Parallel vs. Cascading Architecture via Data Processing Inequality -/

section DataProcessing

private lemma fst_parallelComp_id_left_comp {S Y W : Type*}
    [MeasurableSpace S] [MeasurableSpace Y] [MeasurableSpace W]
    (ρ : Measure (S × Y)) (κ : Kernel Y W) [IsMarkovKernel κ] :
    (((Kernel.id : Kernel S S) ∥ₖ κ) ∘ₘ ρ).fst = ρ.fst := by
  have hmap : ((Kernel.id : Kernel S S) ∥ₖ κ).map Prod.fst =
      Kernel.deterministic Prod.fst measurable_fst := by
    ext sy : 1
    rw [Kernel.map_apply _ measurable_fst, Kernel.parallelComp_apply, Kernel.id_apply,
      Measure.map_fst_prod, measure_univ, one_smul, Kernel.deterministic_apply]
  rw [Measure.fst, Measure.map_comp _ _ measurable_fst, hmap,
    Measure.deterministic_comp_eq_map, ← Measure.fst]

private lemma snd_parallelComp_id_left_comp {S Y W : Type*}
    [MeasurableSpace S] [MeasurableSpace Y] [MeasurableSpace W]
    (ρ : Measure (S × Y)) (κ : Kernel Y W) [IsSFiniteKernel κ] :
    (((Kernel.id : Kernel S S) ∥ₖ κ) ∘ₘ ρ).snd = κ ∘ₘ ρ.snd := by
  have hmap : ((Kernel.id : Kernel S S) ∥ₖ κ).map Prod.snd = κ.prodMkLeft S := by
    ext sy : 1
    rw [Kernel.map_apply _ measurable_snd, Kernel.parallelComp_apply, Kernel.id_apply,
      Measure.map_snd_prod, measure_univ, one_smul, Kernel.prodMkLeft_apply]
  rw [Measure.snd, Measure.map_comp _ _ measurable_snd, hmap, prodMkLeft_comp_measure]

/-- **Right-hand Markov-kernel data processing inequality** for `mutualInfo`. -/
theorem mutualInfo_parallelComp_id_left_le {S Y W : Type*}
    [MeasurableSpace S] [MeasurableSpace Y] [MeasurableSpace W]
    (ρ : Measure (S × Y)) [IsProbabilityMeasure ρ] (κ : Kernel Y W) [IsMarkovKernel κ] :
    mutualInfo ((Kernel.id ∥ₖ κ) ∘ₘ ρ) ≤ mutualInfo ρ := by
  rw [mutualInfo_def, fst_parallelComp_id_left_comp, snd_parallelComp_id_left_comp,
    Measure.prod_comp_right, mutualInfo_def ρ]
  exact klDiv_comp_right_le ρ (ρ.fst.prod ρ.snd) (Kernel.id ∥ₖ κ)

variable {S X Z ZHat XHat SHat : Type*}
  [MeasurableSpace S] [MeasurableSpace X] [MeasurableSpace Z] [MeasurableSpace ZHat]
  [MeasurableSpace XHat] [MeasurableSpace SHat]

/-- Joint law of $(\mathbf{S}, \hat{\mathbf{X}})$ under source decoder $\kappa_{\mathrm{dec},X} :
\hat{Z} \leadsto \hat{X}$ along $\mathbf{S} \to \hat{\mathbf{Z}} \to \hat{\mathbf{X}}$. -/
def cascadingSourceLaw (μSX : Measure (S × X)) (κEn : Kernel X Z) (κCh : Kernel Z ZHat)
    (κDecX : Kernel ZHat XHat) : Measure (S × XHat) :=
  (Kernel.id ∥ₖ κDecX) ∘ₘ jcmSemanticReceivedLaw μSX κEn κCh

/-- Definitional unfolding of `cascadingSourceLaw`. -/
theorem cascadingSourceLaw_def (μSX : Measure (S × X)) (κEn : Kernel X Z) (κCh : Kernel Z ZHat)
    (κDecX : Kernel ZHat XHat) :
    cascadingSourceLaw μSX κEn κCh κDecX =
      (Kernel.id ∥ₖ κDecX) ∘ₘ jcmSemanticReceivedLaw μSX κEn κCh := (rfl)

instance isProbabilityMeasure_cascadingSourceLaw (μSX : Measure (S × X))
    [IsProbabilityMeasure μSX] (κEn : Kernel X Z) [IsMarkovKernel κEn]
    (κCh : Kernel Z ZHat) [IsMarkovKernel κCh] (κDecX : Kernel ZHat XHat)
    [IsMarkovKernel κDecX] : IsProbabilityMeasure (cascadingSourceLaw μSX κEn κCh κDecX) := by
  rw [cascadingSourceLaw_def]; infer_instance

/-- Joint law of $(\mathbf{S}, \hat{\mathbf{S}})$ in the cascading architecture
$\mathbf{S} \to \hat{\mathbf{Z}} \to \hat{\mathbf{X}} \to \hat{\mathbf{S}}$. -/
def cascadingSemanticLaw (μSX : Measure (S × X)) (κEn : Kernel X Z) (κCh : Kernel Z ZHat)
    (κDecX : Kernel ZHat XHat) (κInfrS : Kernel XHat SHat) : Measure (S × SHat) :=
  (Kernel.id ∥ₖ κInfrS) ∘ₘ cascadingSourceLaw μSX κEn κCh κDecX

/-- Definitional unfolding of `cascadingSemanticLaw`. -/
theorem cascadingSemanticLaw_def (μSX : Measure (S × X)) (κEn : Kernel X Z) (κCh : Kernel Z ZHat)
    (κDecX : Kernel ZHat XHat) (κInfrS : Kernel XHat SHat) :
    cascadingSemanticLaw μSX κEn κCh κDecX κInfrS =
      (Kernel.id ∥ₖ κInfrS) ∘ₘ cascadingSourceLaw μSX κEn κCh κDecX := (rfl)

instance isProbabilityMeasure_cascadingSemanticLaw (μSX : Measure (S × X))
    [IsProbabilityMeasure μSX] (κEn : Kernel X Z) [IsMarkovKernel κEn]
    (κCh : Kernel Z ZHat) [IsMarkovKernel κCh] (κDecX : Kernel ZHat XHat)
    [IsMarkovKernel κDecX] (κInfrS : Kernel XHat SHat) [IsMarkovKernel κInfrS] :
    IsProbabilityMeasure (cascadingSemanticLaw μSX κEn κCh κDecX κInfrS) := by
  rw [cascadingSemanticLaw_def]; infer_instance

/-- Two-stage cascading recovery equals composition with $\kappa_{\mathrm{infr},S} \circ_k
\kappa_{\mathrm{dec},X}$. -/
theorem cascadingSemanticLaw_eq_comp (μSX : Measure (S × X)) (κEn : Kernel X Z)
    (κCh : Kernel Z ZHat) (κDecX : Kernel ZHat XHat) [IsSFiniteKernel κDecX]
    (κInfrS : Kernel XHat SHat) [IsSFiniteKernel κInfrS] :
    cascadingSemanticLaw μSX κEn κCh κDecX κInfrS =
      (Kernel.id ∥ₖ (κInfrS ∘ₖ κDecX)) ∘ₘ jcmSemanticReceivedLaw μSX κEn κCh := by
  rw [cascadingSemanticLaw_def, cascadingSourceLaw_def, Measure.comp_assoc,
    Kernel.parallelComp_id_left_comp_parallelComp]

/-- **Cascading vs. parallel data processing chain**: $I(\mathbf{S}; \hat{\mathbf{S}}) \le
I(\mathbf{S}; \hat{\mathbf{X}}) \le I(\mathbf{S}; \hat{\mathbf{Z}})$. -/
theorem mutualInfo_cascading_le (μSX : Measure (S × X)) [IsProbabilityMeasure μSX]
    (κEn : Kernel X Z) [IsMarkovKernel κEn] (κCh : Kernel Z ZHat) [IsMarkovKernel κCh]
    (κDecX : Kernel ZHat XHat) [IsMarkovKernel κDecX]
    (κInfrS : Kernel XHat SHat) [IsMarkovKernel κInfrS] :
    mutualInfo (cascadingSemanticLaw μSX κEn κCh κDecX κInfrS) ≤
        mutualInfo (cascadingSourceLaw μSX κEn κCh κDecX) ∧
      mutualInfo (cascadingSourceLaw μSX κEn κCh κDecX) ≤
        mutualInfo (jcmSemanticReceivedLaw μSX κEn κCh) :=
  ⟨mutualInfo_parallelComp_id_left_le _ κInfrS, mutualInfo_parallelComp_id_left_le _ κDecX⟩

/-- Deterministic-decoder specialization of the cascading data processing chain. -/
theorem mutualInfo_cascading_deterministic_le (μSX : Measure (S × X)) [IsProbabilityMeasure μSX]
    (κEn : Kernel X Z) [IsMarkovKernel κEn] (κCh : Kernel Z ZHat) [IsMarkovKernel κCh]
    {decX : ZHat → XHat} {infrS : XHat → SHat}
    (hDecX : Measurable decX) (hInfrS : Measurable infrS) :
    mutualInfo ((jcmSemanticReceivedLaw μSX κEn κCh).map (Prod.map id (infrS ∘ decX))) ≤
        mutualInfo ((jcmSemanticReceivedLaw μSX κEn κCh).map (Prod.map id decX)) ∧
      mutualInfo ((jcmSemanticReceivedLaw μSX κEn κCh).map (Prod.map id decX)) ≤
        mutualInfo (jcmSemanticReceivedLaw μSX κEn κCh) := by
  have hSrc : cascadingSourceLaw μSX κEn κCh (Kernel.deterministic decX hDecX) =
      (jcmSemanticReceivedLaw μSX κEn κCh).map (Prod.map id decX) := by
    rw [cascadingSourceLaw_def, Kernel.id, Kernel.deterministic_parallelComp_deterministic,
      Measure.deterministic_comp_eq_map]
  have hSem : cascadingSemanticLaw μSX κEn κCh (Kernel.deterministic decX hDecX)
      (Kernel.deterministic infrS hInfrS) =
      (jcmSemanticReceivedLaw μSX κEn κCh).map (Prod.map id (infrS ∘ decX)) := by
    rw [cascadingSemanticLaw_def, hSrc, Kernel.id,
      Kernel.deterministic_parallelComp_deterministic, Measure.deterministic_comp_eq_map,
      Measure.map_map (measurable_id.prodMap hInfrS) (measurable_id.prodMap hDecX)]; rfl
  rw [← hSem, ← hSrc]
  exact mutualInfo_cascading_le μSX κEn κCh (Kernel.deterministic decX hDecX)
    (Kernel.deterministic infrS hInfrS)

end DataProcessing

/-! ### Mutual-Information Objective Function (`MI-OBJ`) -/

section Objective

variable {S X Z ZHat : Type*} [MeasurableSpace S] [MeasurableSpace X]
  [MeasurableSpace Z] [MeasurableSpace ZHat]

/-- JCM mutual-information objective (`MI-OBJ`):
$I_\theta(\mathbf{S}; \hat{\mathbf{Z}}) + \lambda \cdot I_\theta(\mathbf{X}; \hat{\mathbf{Z}})$. -/
def miObj (μSX : Measure (S × X)) (κEn : Kernel X Z) (κCh : Kernel Z ZHat) (lam : ℝ) : ℝ :=
  (mutualInfo (jcmSemanticReceivedLaw μSX κEn κCh)).toReal +
    lam * (mutualInfo (jcmSourceReceivedLaw μSX κEn κCh)).toReal

/-- Definitional unfolding of `miObj`. -/
theorem miObj_def (μSX : Measure (S × X)) (κEn : Kernel X Z) (κCh : Kernel Z ZHat) (lam : ℝ) :
    miObj μSX κEn κCh lam =
      (mutualInfo (jcmSemanticReceivedLaw μSX κEn κCh)).toReal +
        lam * (mutualInfo (jcmSourceReceivedLaw μSX κEn κCh)).toReal := (rfl)

/-- For $\lambda \ge 0$, `miObj` is nonnegative. -/
theorem miObj_nonneg (μSX : Measure (S × X)) (κEn : Kernel X Z) (κCh : Kernel Z ZHat)
    {lam : ℝ} (hlam : 0 ≤ lam) : 0 ≤ miObj μSX κEn κCh lam :=
  add_nonneg ENNReal.toReal_nonneg (mul_nonneg hlam ENNReal.toReal_nonneg)

/-- At $\lambda = 0$, `miObj` equals $(I_\theta(\mathbf{S}; \hat{\mathbf{Z}})).\mathrm{toReal}$. -/
@[simp]
theorem miObj_zero_lam (μSX : Measure (S × X)) (κEn : Kernel X Z) (κCh : Kernel Z ZHat) :
    miObj μSX κEn κCh 0 = (mutualInfo (jcmSemanticReceivedLaw μSX κEn κCh)).toReal := by
  simp [miObj]

/-- Under a constant channel `Kernel.const Z ν`, `jcmSemanticReceivedLaw` factors as
$(\mu_{SX})_1 \otimes \nu$. -/
@[simp]
theorem jcmSemanticReceivedLaw_const_channel (μSX : Measure (S × X)) [SFinite μSX]
    (κEn : Kernel X Z) [IsMarkovKernel κEn] (ν : Measure ZHat) [SFinite ν] :
    jcmSemanticReceivedLaw μSX κEn (Kernel.const Z ν) = μSX.fst.prod ν := by
  have hLift : jcmChannelLift S X (Kernel.const Z ν) = Kernel.const ((S × X) × Z) ν := rfl
  have hMap : (fun p : ((S × X) × Z) × ZHat ↦ (p.1.1.1, p.2)) =
      Prod.map (fun sxz : (S × X) × Z ↦ sxz.1.1) id := rfl
  have hFst : (μSX ⊗ₘ jcmEncoderLift S κEn).map (fun sxz : (S × X) × Z ↦ sxz.1.1) = μSX.fst := by
    calc (μSX ⊗ₘ jcmEncoderLift S κEn).map (fun sxz : (S × X) × Z ↦ sxz.1.1)
        = (μSX ⊗ₘ jcmEncoderLift S κEn).fst.fst := by
            symm; rw [Measure.fst, Measure.fst, Measure.map_map measurable_fst measurable_fst]; rfl
      _ = μSX.fst := by rw [Measure.fst_compProd]
  rw [jcmSemanticReceivedLaw_def, jcmJointLaw_def, hLift, Measure.compProd_const, hMap,
    ← Measure.map_prod_map _ _ (by fun_prop) measurable_id, hFst, Measure.map_id]

/-- Under a constant channel `Kernel.const Z ν`, `jcmSourceReceivedLaw` factors as
$(\mu_{SX})_2 \otimes \nu$. -/
@[simp]
theorem jcmSourceReceivedLaw_const_channel (μSX : Measure (S × X)) [SFinite μSX]
    (κEn : Kernel X Z) [IsMarkovKernel κEn] (ν : Measure ZHat) [SFinite ν] :
    jcmSourceReceivedLaw μSX κEn (Kernel.const Z ν) = μSX.snd.prod ν := by
  have hComp : Kernel.const Z ν ∘ₖ κEn = Kernel.const X ν := by
    ext x s hs; rw [Kernel.comp_apply' _ _ _ hs, Kernel.const_apply]; simp [Kernel.const_apply]
  rw [jcmSourceReceivedLaw_eq_compProd, hComp, Measure.compProd_const]

/-- An input-independent constant channel yields `miObj = 0`. -/
@[simp]
theorem miObj_const_channel (μSX : Measure (S × X)) [IsProbabilityMeasure μSX]
    (κEn : Kernel X Z) [IsMarkovKernel κEn] (ν : Measure ZHat) [IsProbabilityMeasure ν]
    (lam : ℝ) : miObj μSX κEn (Kernel.const Z ν) lam = 0 := by simp [miObj]

/-- Under noiseless identity encoding and channel, `jcmSemanticReceivedLaw` equals $\mu_{SX}$. -/
@[simp]
theorem jcmSemanticReceivedLaw_id_id (μSX : Measure (S × X)) [SFinite μSX] :
    jcmSemanticReceivedLaw μSX Kernel.id Kernel.id = μSX := by
  refine Measure.ext_of_lintegral _ fun f hf ↦ ?_
  rw [lintegral_jcmSemanticReceivedLaw μSX Kernel.id Kernel.id hf]
  refine lintegral_congr fun sx ↦ ?_
  have hInner : ∀ z : X,
      (∫⁻ zHat, f (sx.1, zHat) ∂(Kernel.id : Kernel X X) z) = f (sx.1, z) := fun z ↦ by
    rw [Kernel.id_apply, lintegral_dirac' z (by fun_prop : Measurable fun zHat ↦ f (sx.1, zHat))]
  simp_rw [hInner]

/-- Under noiseless identity encoding and channel, `jcmSourceReceivedLaw` is the diagonal
pushforward of $(\mu_{SX})_2$. -/
@[simp]
theorem jcmSourceReceivedLaw_id_id (μSX : Measure (S × X)) [SFinite μSX] :
    jcmSourceReceivedLaw μSX Kernel.id Kernel.id = μSX.snd.map Function.diag := by
  rw [jcmSourceReceivedLaw_eq_compProd, Kernel.id_comp, Measure.compProd_id]

/-- Closed-form evaluation of `miObj` on `diagonalBoolMeasure` with noiseless identity encoder and
channel: $\mathrm{miObj} = (1 + \lambda) \log 2$. -/
@[simp]
theorem miObj_diagonalBoolMeasure_id (lam : ℝ) :
    miObj diagonalBoolMeasure Kernel.id Kernel.id lam = (1 + lam) * Real.log 2 := by
  have hDiag : uniformBoolMeasure.map Function.diag = diagonalBoolMeasure := by
    rw [Function.diag_def, diagonalBoolMeasure_def]
  rw [miObj_def, jcmSemanticReceivedLaw_id_id, jcmSourceReceivedLaw_id_id,
    snd_diagonalBoolMeasure, hDiag, mutualInfo_diagonalBoolMeasure,
    ENNReal.toReal_ofReal (Real.log_nonneg one_le_two)]
  ring

/-- Non-vacuity witness: on `Bool × Bool` with `diagonalBoolMeasure` and noiseless identity
encoding/channel, `miObj` is strictly positive for every $\lambda \ge 0$. -/
theorem miObj_diagonalBoolMeasure_pos {lam : ℝ} (hlam : 0 ≤ lam) :
    0 < miObj diagonalBoolMeasure Kernel.id Kernel.id lam := by
  rw [miObj_diagonalBoolMeasure_id]
  exact mul_pos (by linarith) (Real.log_pos one_lt_two)

end Objective

/-! ### Channel Transmission Rate -/

/-- Transmission rate $r = n / k$ defined as the ratio of channel uses `n` to source data dimension
`k`. -/
def transmissionRate (n k : ℕ) : ℝ := (n : ℝ) / (k : ℝ)

/-- Definitional unfolding of `transmissionRate`. -/
theorem transmissionRate_def (n k : ℕ) : transmissionRate n k = (n : ℝ) / (k : ℝ) := (rfl)

/-- `transmissionRate n k` is nonnegative for all `n, k : ℕ`. -/
theorem transmissionRate_nonneg (n k : ℕ) : 0 ≤ transmissionRate n k :=
  div_nonneg (Nat.cast_nonneg n) (Nat.cast_nonneg k)

/-- `transmissionRate n k` is strictly positive when `0 < n` and `0 < k`. -/
theorem transmissionRate_pos {n k : ℕ} (hn : 0 < n) (hk : 0 < k) : 0 < transmissionRate n k :=
  div_pos (Nat.cast_pos.mpr hn) (Nat.cast_pos.mpr hk)

/-- For CIFAR-10 color images of dimension $32 \times 32 \times 3$, $n = 128$ channel uses yields
transmission rate $1 / 24$. -/
theorem transmissionRate_cifar10_128 : transmissionRate 128 (32 * 32 * 3) = 1 / 24 := by
  unfold transmissionRate; norm_num

end

end Papers.arxiv_2310_06690
