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

public import PaperLib.InformationTheory.DifferentialPrivacy.Indistinguishability
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Probability.Moments.Covariance
public import TauCeti.Probability.Distributions.Rademacher.Basic

import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Probability.Moments.CovarianceBilin
import Mathlib.Probability.Moments.Variance
import TauCeti.MeasureTheory.Function.Lp.Product
import TauCeti.Probability.Moments.Covariance

/-!
# Differentially Private Secure Multiplication: Core Model and Metrics

Core definitions and foundational moment/integrability API for distributed differentially
private secure multiplication (`arXiv:2309.16105v1`, Section 2).

## Main declarations

* `CodingScheme`: `N`-node scalar secure multiplication coding scheme specifying noise
  laws `(μR, μS)`, encoding scalars `(a, b)`, and affine decoder `(w, w₀)`.
* `IsTNodeDP`: `t`-node `ε`-differential privacy (`def:edp`).
* `IsSingleNodeDP`, `optimalDPVar`, `optimalDPStd`: single-user `ε`-DP noise class and
  minimal variance `(σ*(ε))²` / standard deviation `σ*(ε)`.
* `IsInputDist`, `rademacherScaledMeasure`, `jointMeasure`, `nodeOutput`, `decodedOutput`,
  `lmse`, `lmseENNReal`: Assumption 2.1 input model and Linear Mean Square Error (`eq:lmsedef`).
* `mmseQuad`, `onePlusSnrENNReal`, `snrENNReal`: variational MMSE and extended-real SNR.
* `privSNRA`, `privSNRB`, `privSNR`, `privSNRAENNReal`, `privSNRBENNReal`, `privSNRENNReal`,
  `accNoiseCov`, `accFullCov`, `accSNR`, `accSNRENNReal`: privacy and accuracy SNRs.

## Source correspondence

* `model.tex`, Subsections `sec:model` and `sec:SNR`.

## Formalization notes

* `model.tex:187` omits the square on `σ*(ε)` in the display defining `optimalDPVar ε`, while
  writing `(σ*(ε))²` consistently elsewhere; `optimalDPVar` denotes the optimal variance
  `(σ*(ε))²` and `optimalDPStd` its square root `σ*(ε)`.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal Matrix

namespace Papers.arxiv_2309_16105

/-! ### 1. Coding Schemes and Moment Hypotheses -/

/-- An `N`-node scalar secure multiplication coding scheme (`model.tex:sec:model`), consisting of
independent noise laws `μR`, `μS` on `Fin N → ℝ`, scaling vectors `a`, `b`, and an affine
decoding map `c ↦ ∑ i, w i * c i + w₀`. -/
@[ext]
structure CodingScheme (N : ℕ) where
  /-- Joint distribution of the `N` noise shares masking the first input `A`. -/
  μR : Measure (Fin N → ℝ)
  /-- Joint distribution of the `N` noise shares masking the second input `B`. -/
  μS : Measure (Fin N → ℝ)
  /-- Encoding coefficients multiplying input `A` at each computation node. -/
  a : Fin N → ℝ
  /-- Encoding coefficients multiplying input `B` at each computation node. -/
  b : Fin N → ℝ
  /-- Linear decoder weights applied to the `N` node products. -/
  w : Fin N → ℝ
  /-- Additive constant offset of the affine decoder. -/
  w₀ : ℝ
  /-- `μR` is a probability measure. -/
  isProbR : IsProbabilityMeasure μR
  /-- `μS` is a probability measure. -/
  isProbS : IsProbabilityMeasure μS

attribute [scoped instance] CodingScheme.isProbR CodingScheme.isProbS

section SchemeHelpers

variable {N : ℕ}

/-- Replace the affine decoder `(w, w₀)` of a coding scheme while keeping noise laws and encoding
coefficients fixed. -/
def CodingScheme.withDecoder (C : CodingScheme N) (w' : Fin N → ℝ) (w₀' : ℝ) :
    CodingScheme N where
  μR := C.μR
  μS := C.μS
  a := C.a
  b := C.b
  w := w'
  w₀ := w₀'
  isProbR := C.isProbR
  isProbS := C.isProbS

lemma CodingScheme.withDecoder_def (C : CodingScheme N) (w' : Fin N → ℝ) (w₀' : ℝ) :
    C.withDecoder w' w₀' =
      ⟨C.μR, C.μS, C.a, C.b, w', w₀', C.isProbR, C.isProbS⟩ := by rfl

@[simp] lemma CodingScheme.withDecoder_μR (C : CodingScheme N) (w' : Fin N → ℝ) (w₀' : ℝ) :
    (C.withDecoder w' w₀').μR = C.μR := by rfl

@[simp] lemma CodingScheme.withDecoder_μS (C : CodingScheme N) (w' : Fin N → ℝ) (w₀' : ℝ) :
    (C.withDecoder w' w₀').μS = C.μS := by rfl

@[simp] lemma CodingScheme.withDecoder_a (C : CodingScheme N) (w' : Fin N → ℝ) (w₀' : ℝ) :
    (C.withDecoder w' w₀').a = C.a := by rfl

@[simp] lemma CodingScheme.withDecoder_b (C : CodingScheme N) (w' : Fin N → ℝ) (w₀' : ℝ) :
    (C.withDecoder w' w₀').b = C.b := by rfl

@[simp] lemma CodingScheme.withDecoder_w (C : CodingScheme N) (w' : Fin N → ℝ) (w₀' : ℝ) :
    (C.withDecoder w' w₀').w = w' := by rfl

@[simp] lemma CodingScheme.withDecoder_w₀ (C : CodingScheme N) (w' : Fin N → ℝ) (w₀' : ℝ) :
    (C.withDecoder w' w₀').w₀ = w₀' := by rfl

/-- All noise coordinates of `C` have finite second moments (`L²`). -/
def CodingScheme.HasFiniteSecondMoment (C : CodingScheme N) : Prop :=
  (∀ i : Fin N, MemLp (fun r : Fin N → ℝ ↦ r i) 2 C.μR) ∧
  (∀ i : Fin N, MemLp (fun s : Fin N → ℝ ↦ s i) 2 C.μS)

lemma CodingScheme.hasFiniteSecondMoment_def (C : CodingScheme N) :
    C.HasFiniteSecondMoment =
      ((∀ i : Fin N, MemLp (fun r : Fin N → ℝ ↦ r i) 2 C.μR) ∧
       (∀ i : Fin N, MemLp (fun s : Fin N → ℝ ↦ s i) 2 C.μS)) := by rfl

lemma CodingScheme.hasFiniteSecondMoment_iff (C : CodingScheme N) :
    C.HasFiniteSecondMoment ↔
      (∀ i : Fin N, MemLp (fun r : Fin N → ℝ ↦ r i) 2 C.μR) ∧
      (∀ i : Fin N, MemLp (fun s : Fin N → ℝ ↦ s i) 2 C.μS) := by rfl

/-- All noise coordinates of `C` have mean zero (`model.tex:89`). -/
def CodingScheme.IsZeroMean (C : CodingScheme N) : Prop :=
  (∀ i : Fin N, ∫ r : Fin N → ℝ, r i ∂C.μR = 0) ∧
  (∀ i : Fin N, ∫ s : Fin N → ℝ, s i ∂C.μS = 0)

lemma CodingScheme.isZeroMean_def (C : CodingScheme N) :
    C.IsZeroMean =
      ((∀ i : Fin N, ∫ r : Fin N → ℝ, r i ∂C.μR = 0) ∧
       (∀ i : Fin N, ∫ s : Fin N → ℝ, s i ∂C.μS = 0)) := by rfl

lemma CodingScheme.isZeroMean_iff (C : CodingScheme N) :
    C.IsZeroMean ↔
      (∀ i : Fin N, ∫ r : Fin N → ℝ, r i ∂C.μR = 0) ∧
      (∀ i : Fin N, ∫ s : Fin N → ℝ, s i ∂C.μS = 0) := by rfl

@[simp] lemma CodingScheme.hasFiniteSecondMoment_withDecoder
    (C : CodingScheme N) (w' : Fin N → ℝ) (w₀' : ℝ) :
    (C.withDecoder w' w₀').HasFiniteSecondMoment ↔ C.HasFiniteSecondMoment := by rfl

@[simp] lemma CodingScheme.isZeroMean_withDecoder
    (C : CodingScheme N) (w' : Fin N → ℝ) (w₀' : ℝ) :
    (C.withDecoder w' w₀').IsZeroMean ↔ C.IsZeroMean := by rfl

end SchemeHelpers

/-! ### 2. Input Assumptions and Linear Mean Square Error -/

/-- A scalar input distribution `μ` satisfies Assumption 2.1 (`assumption1`) and the standing
zero-mean condition (`model.tex:89`) with second-moment bound `η`. -/
def IsInputDist (η : ℝ) (μ : Measure ℝ) : Prop :=
  IsProbabilityMeasure μ ∧ MemLp id 2 μ ∧ ∫ x : ℝ, x ∂μ = 0 ∧ ∫ x : ℝ, x ^ 2 ∂μ ≤ η

lemma isInputDist_def (η : ℝ) (μ : Measure ℝ) :
    IsInputDist η μ =
      (IsProbabilityMeasure μ ∧ MemLp id 2 μ ∧ ∫ x : ℝ, x ∂μ = 0 ∧
        ∫ x : ℝ, x ^ 2 ∂μ ≤ η) := by rfl

lemma isInputDist_iff (η : ℝ) (μ : Measure ℝ) :
    IsInputDist η μ ↔
      IsProbabilityMeasure μ ∧ MemLp id 2 μ ∧ ∫ x : ℝ, x ∂μ = 0 ∧
        ∫ x : ℝ, x ^ 2 ∂μ ≤ η := by rfl

/-- Symmetric Rademacher input distribution supported on `{-√η, √η}`, which satisfies
`IsInputDist η` with exact second moment `η` whenever `0 ≤ η`. -/
noncomputable def rademacherScaledMeasure (η : ℝ) : Measure ℝ :=
  TauCeti.Probability.rademacherMeasure.map (fun x ↦ Real.sqrt η * x)

lemma rademacherScaledMeasure_def (η : ℝ) :
    rademacherScaledMeasure η =
      TauCeti.Probability.rademacherMeasure.map (fun x ↦ Real.sqrt η * x) := by rfl

lemma isProbabilityMeasure_rademacherScaledMeasure (η : ℝ) :
    IsProbabilityMeasure (rademacherScaledMeasure η) := by
  rw [rademacherScaledMeasure_def]
  exact (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance

lemma memLp_id_rademacherScaledMeasure (η : ℝ) :
    MemLp id 2 (rademacherScaledMeasure η) := by
  rw [rademacherScaledMeasure_def]
  have hf : Measurable (fun x : ℝ ↦ Real.sqrt η * x) := measurable_const.mul measurable_id
  refine (memLp_map_measure_iff measurable_id.aestronglyMeasurable hf.aemeasurable).2 ?_
  change MemLp (fun x : ℝ ↦ Real.sqrt η * x) 2 TauCeti.Probability.rademacherMeasure
  rw [memLp_two_iff_integrable_sq hf.aestronglyMeasurable]
  exact TauCeti.Probability.integrable_rademacherMeasure _

lemma integral_id_rademacherScaledMeasure (η : ℝ) :
    ∫ x : ℝ, x ∂(rademacherScaledMeasure η) = 0 := by
  rw [rademacherScaledMeasure_def,
    integral_map (by fun_prop) (by fun_prop)]
  simp [TauCeti.Probability.integral_rademacherMeasure]

lemma integral_sq_rademacherScaledMeasure {η : ℝ} (hη : 0 ≤ η) :
    ∫ x : ℝ, x ^ 2 ∂(rademacherScaledMeasure η) = η := by
  rw [rademacherScaledMeasure_def,
    integral_map (by fun_prop) (by fun_prop)]
  simp only [TauCeti.Probability.integral_rademacherMeasure, smul_eq_mul]
  calc (1 / 2 : ℝ) * (Real.sqrt η * -1) ^ 2 + (1 / 2 : ℝ) * (Real.sqrt η * 1) ^ 2
      = Real.sqrt η ^ 2 := by ring
    _ = η := Real.sq_sqrt hη

lemma isInputDist_rademacherScaledMeasure {η : ℝ} (hη : 0 ≤ η) :
    IsInputDist η (rademacherScaledMeasure η) :=
  ⟨isProbabilityMeasure_rademacherScaledMeasure η, memLp_id_rademacherScaledMeasure η,
    integral_id_rademacherScaledMeasure η, le_of_eq (integral_sq_rademacherScaledMeasure hη)⟩

section LMSEDefs

variable {N : ℕ}

/-- Joint probability measure over independent `(A, B)` and `(R̃, S̃)` on
`(ℝ × ℝ) × ((Fin N → ℝ) × (Fin N → ℝ))`. -/
noncomputable def CodingScheme.jointMeasure (C : CodingScheme N)
    (μA μB : Measure ℝ) : Measure ((ℝ × ℝ) × ((Fin N → ℝ) × (Fin N → ℝ))) :=
  (μA.prod μB).prod (C.μR.prod C.μS)

lemma CodingScheme.jointMeasure_def (C : CodingScheme N) (μA μB : Measure ℝ) :
    C.jointMeasure μA μB = (μA.prod μB).prod (C.μR.prod C.μS) := by rfl

lemma CodingScheme.isProbabilityMeasure_jointMeasure (C : CodingScheme N)
    (μA μB : Measure ℝ) [IsProbabilityMeasure μA] [IsProbabilityMeasure μB] :
    IsProbabilityMeasure (C.jointMeasure μA μB) := by
  rw [CodingScheme.jointMeasure_def]
  infer_instance

/-- Node `i` output `(aᵢ A + R̃ᵢ)(bᵢ B + S̃ᵢ)` on sample `ω = ((A, B), (r, s))`. -/
def CodingScheme.nodeOutput (C : CodingScheme N) (i : Fin N)
    (ω : (ℝ × ℝ) × ((Fin N → ℝ) × (Fin N → ℝ))) : ℝ :=
  (C.a i * ω.1.1 + ω.2.1 i) * (C.b i * ω.1.2 + ω.2.2 i)

@[simp] lemma CodingScheme.nodeOutput_apply (C : CodingScheme N) (i : Fin N)
    (ω : (ℝ × ℝ) × ((Fin N → ℝ) × (Fin N → ℝ))) :
    C.nodeOutput i ω = (C.a i * ω.1.1 + ω.2.1 i) * (C.b i * ω.1.2 + ω.2.2 i) := by rfl

/-- Decoded affine output `C̃ = ∑ i, wᵢ C̃ᵢ + w₀` (`eq:decodout`). -/
def CodingScheme.decodedOutput (C : CodingScheme N)
    (ω : (ℝ × ℝ) × ((Fin N → ℝ) × (Fin N → ℝ))) : ℝ :=
  (∑ i : Fin N, C.w i * C.nodeOutput i ω) + C.w₀

lemma CodingScheme.decodedOutput_def (C : CodingScheme N) :
    C.decodedOutput = fun ω ↦ (∑ i : Fin N, C.w i * C.nodeOutput i ω) + C.w₀ := by rfl

@[simp] lemma CodingScheme.decodedOutput_apply (C : CodingScheme N)
    (ω : (ℝ × ℝ) × ((Fin N → ℝ) × (Fin N → ℝ))) :
    C.decodedOutput ω =
      (∑ i : Fin N, C.w i * ((C.a i * ω.1.1 + ω.2.1 i) * (C.b i * ω.1.2 + ω.2.2 i))) +
        C.w₀ := by rfl

/-- Linear Mean Square Error `LMSE(C) = E[(AB - C̃)²]` (`eq:lmsedef`). -/
noncomputable def CodingScheme.lmse (C : CodingScheme N) (μA μB : Measure ℝ) : ℝ :=
  ∫ ω, (ω.1.1 * ω.1.2 - C.decodedOutput ω) ^ 2 ∂(C.jointMeasure μA μB)

lemma CodingScheme.lmse_def (C : CodingScheme N) (μA μB : Measure ℝ) :
    C.lmse μA μB =
      ∫ ω, (ω.1.1 * ω.1.2 - C.decodedOutput ω) ^ 2 ∂(C.jointMeasure μA μB) := by rfl

/-- Extended-nonnegative Linear Mean Square Error in `ℝ≥0∞`, encoding `+∞` when the squared
error is not integrable (`model.tex:71`, footnote 2). -/
noncomputable def CodingScheme.lmseENNReal (C : CodingScheme N) (μA μB : Measure ℝ) : ℝ≥0∞ :=
  ∫⁻ ω, ENNReal.ofReal ((ω.1.1 * ω.1.2 - C.decodedOutput ω) ^ 2) ∂(C.jointMeasure μA μB)

lemma CodingScheme.lmseENNReal_def (C : CodingScheme N) (μA μB : Measure ℝ) :
    C.lmseENNReal μA μB =
      ∫⁻ ω, ENNReal.ofReal ((ω.1.1 * ω.1.2 - C.decodedOutput ω) ^ 2)
        ∂(C.jointMeasure μA μB) := by rfl

private lemma memLp_mul_AB {C : CodingScheme N} {μA μB : Measure ℝ}
    (hA : MemLp id 2 μA) (hB : MemLp id 2 μB) :
    MemLp (fun ω : (ℝ × ℝ) × ((Fin N → ℝ) × (Fin N → ℝ)) ↦ ω.1.1 * ω.1.2) 2
      (C.jointMeasure μA μB) := by
  have h1 : MemLp (fun p : ℝ × ℝ ↦ p.1 * p.2) 2 (μA.prod μB) := hA.mul_prod hB
  have h2 : MemLp (fun _ : (Fin N → ℝ) × (Fin N → ℝ) ↦ (1 : ℝ)) 2 (C.μR.prod C.μS) :=
    memLp_const (1 : ℝ)
  simpa [CodingScheme.jointMeasure_def] using h1.mul_prod h2

private lemma memLp_mul_AS {C : CodingScheme N} {μA μB : Measure ℝ}
    [IsProbabilityMeasure μB] (i : Fin N)
    (hA : MemLp id 2 μA) (hS : MemLp (fun s : Fin N → ℝ ↦ s i) 2 C.μS) :
    MemLp (fun ω : (ℝ × ℝ) × ((Fin N → ℝ) × (Fin N → ℝ)) ↦ ω.1.1 * ω.2.2 i) 2
      (C.jointMeasure μA μB) := by
  have h1 : MemLp (fun p : ℝ × ℝ ↦ p.1 * (1 : ℝ)) 2 (μA.prod μB) :=
    hA.mul_prod (memLp_const (1 : ℝ))
  have h2 : MemLp (fun q : (Fin N → ℝ) × (Fin N → ℝ) ↦ (1 : ℝ) * q.2 i) 2 (C.μR.prod C.μS) :=
    (memLp_const (1 : ℝ)).mul_prod hS
  simpa [CodingScheme.jointMeasure_def] using h1.mul_prod h2

private lemma memLp_mul_RB {C : CodingScheme N} {μA μB : Measure ℝ}
    [IsProbabilityMeasure μA] (i : Fin N)
    (hB : MemLp id 2 μB) (hR : MemLp (fun r : Fin N → ℝ ↦ r i) 2 C.μR) :
    MemLp (fun ω : (ℝ × ℝ) × ((Fin N → ℝ) × (Fin N → ℝ)) ↦ ω.2.1 i * ω.1.2) 2
      (C.jointMeasure μA μB) := by
  have h1 : MemLp (fun p : ℝ × ℝ ↦ (1 : ℝ) * p.2) 2 (μA.prod μB) :=
    (memLp_const (1 : ℝ)).mul_prod hB
  have h2 : MemLp (fun q : (Fin N → ℝ) × (Fin N → ℝ) ↦ q.1 i * (1 : ℝ)) 2 (C.μR.prod C.μS) :=
    hR.mul_prod (memLp_const (1 : ℝ))
  have hprod := h1.mul_prod h2
  rw [← CodingScheme.jointMeasure_def] at hprod
  refine hprod.ae_eq (Filter.Eventually.of_forall fun ω ↦ ?_)
  dsimp only
  ring

private lemma memLp_mul_RS {C : CodingScheme N} {μA μB : Measure ℝ}
    [IsProbabilityMeasure μA] [IsProbabilityMeasure μB] (i : Fin N)
    (hR : MemLp (fun r : Fin N → ℝ ↦ r i) 2 C.μR)
    (hS : MemLp (fun s : Fin N → ℝ ↦ s i) 2 C.μS) :
    MemLp (fun ω : (ℝ × ℝ) × ((Fin N → ℝ) × (Fin N → ℝ)) ↦ ω.2.1 i * ω.2.2 i) 2
      (C.jointMeasure μA μB) := by
  have h1 : MemLp (fun _ : ℝ × ℝ ↦ (1 : ℝ)) 2 (μA.prod μB) := memLp_const (1 : ℝ)
  have h2 : MemLp (fun q : (Fin N → ℝ) × (Fin N → ℝ) ↦ q.1 i * q.2 i) 2 (C.μR.prod C.μS) :=
    hR.mul_prod hS
  simpa [CodingScheme.jointMeasure_def] using h1.mul_prod h2

/-- Under `L²` inputs and finite noise second moments, every node output lies in `L²`. -/
lemma CodingScheme.memLp_nodeOutput {C : CodingScheme N} {μA μB : Measure ℝ}
    [IsProbabilityMeasure μA] [IsProbabilityMeasure μB]
    (hC : C.HasFiniteSecondMoment) (hA : MemLp id 2 μA) (hB : MemLp id 2 μB) (i : Fin N) :
    MemLp (C.nodeOutput i) 2 (C.jointMeasure μA μB) := by
  have h1 := ((memLp_mul_AB (C := C) hA hB).const_mul (C.a i * C.b i)).add
    ((memLp_mul_AS (C := C) (μB := μB) i hA (hC.2 i)).const_mul (C.a i))
  have h2 := ((memLp_mul_RB (C := C) (μA := μA) i hB (hC.1 i)).const_mul (C.b i)).add
    (memLp_mul_RS (C := C) (μA := μA) (μB := μB) i (hC.1 i) (hC.2 i))
  refine (h1.add h2).ae_eq (Filter.Eventually.of_forall fun ω ↦ ?_)
  simp only [CodingScheme.nodeOutput_apply, Pi.add_apply]
  ring

/-- Under `L²` inputs and finite noise second moments, the decoded error `AB - C̃` lies in
`L²` under the joint measure. -/
lemma CodingScheme.memLp_sub_decodedOutput {C : CodingScheme N} {μA μB : Measure ℝ}
    [IsProbabilityMeasure μA] [IsProbabilityMeasure μB]
    (hC : C.HasFiniteSecondMoment) (hA : MemLp id 2 μA) (hB : MemLp id 2 μB) :
    MemLp (fun ω ↦ ω.1.1 * ω.1.2 - C.decodedOutput ω) 2 (C.jointMeasure μA μB) := by
  have := C.isProbabilityMeasure_jointMeasure μA μB
  have hAB : MemLp (fun ω ↦ ω.1.1 * ω.1.2) 2 (C.jointMeasure μA μB) := memLp_mul_AB hA hB
  have hsum : MemLp (fun ω ↦ ∑ i : Fin N, C.w i * C.nodeOutput i ω) 2
      (C.jointMeasure μA μB) := by
    refine memLp_finsetSum Finset.univ fun i _ ↦ ?_
    exact (C.memLp_nodeOutput hC hA hB i).const_mul (C.w i)
  have hdec : MemLp C.decodedOutput 2 (C.jointMeasure μA μB) := by
    rw [CodingScheme.decodedOutput_def]
    exact hsum.add (memLp_const C.w₀)
  exact hAB.sub hdec

/-- Under `L²` inputs and finite noise second moments, the squared decoding error is integrable. -/
lemma CodingScheme.integrable_sq_sub_decodedOutput {C : CodingScheme N} {μA μB : Measure ℝ}
    [IsProbabilityMeasure μA] [IsProbabilityMeasure μB]
    (hC : C.HasFiniteSecondMoment) (hA : MemLp id 2 μA) (hB : MemLp id 2 μB) :
    Integrable (fun ω ↦ (ω.1.1 * ω.1.2 - C.decodedOutput ω) ^ 2) (C.jointMeasure μA μB) := by
  have := C.isProbabilityMeasure_jointMeasure μA μB
  have hm := C.memLp_sub_decodedOutput hC hA hB
  rw [memLp_two_iff_integrable_sq hm.aestronglyMeasurable] at hm
  simpa [Real.norm_eq_abs, sq_abs] using hm

lemma CodingScheme.lmse_nonneg (C : CodingScheme N) (μA μB : Measure ℝ) :
    0 ≤ C.lmse μA μB :=
  integral_nonneg fun _ ↦ sq_nonneg _

lemma CodingScheme.lmse_eq_toReal_lmseENNReal {C : CodingScheme N} {μA μB : Measure ℝ}
    [IsProbabilityMeasure μA] [IsProbabilityMeasure μB]
    (hC : C.HasFiniteSecondMoment) (hA : MemLp id 2 μA) (hB : MemLp id 2 μB) :
    C.lmse μA μB = (C.lmseENNReal μA μB).toReal := by
  have hint := C.integrable_sq_sub_decodedOutput hC hA hB
  rw [CodingScheme.lmse_def, CodingScheme.lmseENNReal_def]
  exact integral_eq_lintegral_of_nonneg_ae
    (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _) hint.aestronglyMeasurable

end LMSEDefs

/-! ### 3. Differential Privacy Definitions -/

section DPDefs

variable {N : ℕ}

/-- Distribution of the colluding set `T`'s inputs `(aᵢ A + R̃ᵢ)_{i ∈ T}` when `A = x`
(`eq:DPdefY`). -/
noncomputable def CodingScheme.viewA (C : CodingScheme N) (T : Finset (Fin N)) (x : ℝ) :
    Measure (T → ℝ) :=
  C.μR.map (fun r (i : T) ↦ C.a i.1 * x + r i.1)

lemma CodingScheme.viewA_def (C : CodingScheme N) (T : Finset (Fin N)) (x : ℝ) :
    C.viewA T x = C.μR.map (fun r (i : T) ↦ C.a i.1 * x + r i.1) := by rfl

lemma CodingScheme.isProbabilityMeasure_viewA (C : CodingScheme N) (T : Finset (Fin N))
    (x : ℝ) : IsProbabilityMeasure (C.viewA T x) := by
  rw [CodingScheme.viewA_def]
  refine (Measure.isProbabilityMeasure_map_iff ?_).mpr inferInstance
  exact (Measurable.of_eval fun i ↦ measurable_const.add (measurable_pi_apply i.1)).aemeasurable

/-- Distribution of the colluding set `T`'s inputs `(bᵢ B + S̃ᵢ)_{i ∈ T}` when `B = y`
(`eq:DPdefZ`). -/
noncomputable def CodingScheme.viewB (C : CodingScheme N) (T : Finset (Fin N)) (y : ℝ) :
    Measure (T → ℝ) :=
  C.μS.map (fun s (i : T) ↦ C.b i.1 * y + s i.1)

lemma CodingScheme.viewB_def (C : CodingScheme N) (T : Finset (Fin N)) (y : ℝ) :
    C.viewB T y = C.μS.map (fun s (i : T) ↦ C.b i.1 * y + s i.1) := by rfl

lemma CodingScheme.isProbabilityMeasure_viewB (C : CodingScheme N) (T : Finset (Fin N))
    (y : ℝ) : IsProbabilityMeasure (C.viewB T y) := by
  rw [CodingScheme.viewB_def]
  refine (Measure.isProbabilityMeasure_map_iff ?_).mpr inferInstance
  exact (Measurable.of_eval fun i ↦ measurable_const.add (measurable_pi_apply i.1)).aemeasurable

/-- `t`-node `ε`-differential privacy (`def:edp`, `model.tex:29-42`). -/
def IsTNodeDP (C : CodingScheme N) (t : ℕ) (ε : ℝ) : Prop :=
  0 ≤ ε ∧ ∀ T : Finset (Fin N), T.card = t →
    (∀ A₀ A₁ : ℝ, |A₀ - A₁| ≤ 1 →
      InformationTheory.IsApproxIndistinguishable ε 0 (C.viewA T A₀) (C.viewA T A₁)) ∧
    (∀ B₀ B₁ : ℝ, |B₀ - B₁| ≤ 1 →
      InformationTheory.IsApproxIndistinguishable ε 0 (C.viewB T B₀) (C.viewB T B₁))

lemma isTNodeDP_def (C : CodingScheme N) (t : ℕ) (ε : ℝ) :
    IsTNodeDP C t ε = (0 ≤ ε ∧ ∀ T : Finset (Fin N), T.card = t →
      (∀ A₀ A₁ : ℝ, |A₀ - A₁| ≤ 1 →
        InformationTheory.IsApproxIndistinguishable ε 0 (C.viewA T A₀) (C.viewA T A₁)) ∧
      (∀ B₀ B₁ : ℝ, |B₀ - B₁| ≤ 1 →
        InformationTheory.IsApproxIndistinguishable ε 0 (C.viewB T B₀) (C.viewB T B₁))) := by rfl

lemma isTNodeDP_iff (C : CodingScheme N) (t : ℕ) (ε : ℝ) :
    IsTNodeDP C t ε ↔ (0 ≤ ε ∧ ∀ T : Finset (Fin N), T.card = t →
      (∀ A₀ A₁ : ℝ, |A₀ - A₁| ≤ 1 →
        InformationTheory.IsApproxIndistinguishable ε 0 (C.viewA T A₀) (C.viewA T A₁)) ∧
      (∀ B₀ B₁ : ℝ, |B₀ - B₁| ≤ 1 →
        InformationTheory.IsApproxIndistinguishable ε 0 (C.viewB T B₀) (C.viewB T B₁))) := by
  rfl

@[simp] lemma isTNodeDP_withDecoder (C : CodingScheme N) (w' : Fin N → ℝ) (w₀' : ℝ)
    (t : ℕ) (ε : ℝ) :
    IsTNodeDP (C.withDecoder w' w₀') t ε ↔ IsTNodeDP C t ε := by rfl

/-- Single-user `ε`-DP noise class `S_ε(P)` (`model.tex:184-186`): additive noise laws `μ` on
`ℝ` whose shifted laws `x + X` are `(ε, 0)`-indistinguishable whenever `|x₀ - x₁| ≤ 1`. -/
def IsSingleNodeDP (ε : ℝ) (μ : Measure ℝ) : Prop :=
  0 ≤ ε ∧ IsProbabilityMeasure μ ∧
  ∀ x₀ x₁ : ℝ, |x₀ - x₁| ≤ 1 →
    InformationTheory.IsApproxIndistinguishable ε 0
      (μ.map (fun r ↦ x₀ + r)) (μ.map (fun r ↦ x₁ + r))

lemma isSingleNodeDP_def (ε : ℝ) (μ : Measure ℝ) :
    IsSingleNodeDP ε μ = (0 ≤ ε ∧ IsProbabilityMeasure μ ∧
      ∀ x₀ x₁ : ℝ, |x₀ - x₁| ≤ 1 →
        InformationTheory.IsApproxIndistinguishable ε 0
          (μ.map (fun r ↦ x₀ + r)) (μ.map (fun r ↦ x₁ + r))) := by rfl

lemma isSingleNodeDP_iff (ε : ℝ) (μ : Measure ℝ) :
    IsSingleNodeDP ε μ ↔ (0 ≤ ε ∧ IsProbabilityMeasure μ ∧
      ∀ x₀ x₁ : ℝ, |x₀ - x₁| ≤ 1 →
        InformationTheory.IsApproxIndistinguishable ε 0
          (μ.map (fun r ↦ x₀ + r)) (μ.map (fun r ↦ x₁ + r))) := by rfl

/-- Minimal noise variance `(σ*(ε))² = inf { Var(X) | X ∈ S_ε(P) ∩ L²(P) }`
(`model.tex:187`). -/
noncomputable def optimalDPVar (ε : ℝ) : ℝ :=
  sInf { v : ℝ | ∃ μ : Measure ℝ, IsSingleNodeDP ε μ ∧ MemLp id 2 μ ∧ v = variance id μ }

lemma optimalDPVar_def (ε : ℝ) :
    optimalDPVar ε =
      sInf { v : ℝ | ∃ μ : Measure ℝ, IsSingleNodeDP ε μ ∧ MemLp id 2 μ ∧
        v = variance id μ } := by rfl

/-- Optimal single-user `ε`-DP noise standard deviation `σ*(ε) = √(optimalDPVar ε)`. -/
noncomputable def optimalDPStd (ε : ℝ) : ℝ := Real.sqrt (optimalDPVar ε)

lemma optimalDPStd_def (ε : ℝ) : optimalDPStd ε = Real.sqrt (optimalDPVar ε) := by rfl

lemma optimalDPVar_nonneg (ε : ℝ) : 0 ≤ optimalDPVar ε := by
  rw [optimalDPVar_def]
  apply Real.sInf_nonneg
  rintro v ⟨_, _, _, rfl⟩
  exact variance_nonneg _ _

@[simp] lemma optimalDPStd_sq (ε : ℝ) : optimalDPStd ε ^ 2 = optimalDPVar ε :=
  Real.sq_sqrt (optimalDPVar_nonneg ε)

end DPDefs

/-! ### 4. Covariance Matrices, Variational MMSE, and SNR Metrics -/

section SNRDefs

variable {N : ℕ}

/-- Full `N × N` noise covariance matrix of `R̃` under `C.μR`. -/
noncomputable def CodingScheme.noiseCovR (C : CodingScheme N) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j ↦ covariance (fun r : Fin N → ℝ ↦ r i) (fun r ↦ r j) C.μR

/-- Full `N × N` noise covariance matrix of `S̃` under `C.μS`. -/
noncomputable def CodingScheme.noiseCovS (C : CodingScheme N) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j ↦ covariance (fun s : Fin N → ℝ ↦ s i) (fun s ↦ s j) C.μS

@[simp] lemma CodingScheme.noiseCovR_apply (C : CodingScheme N) (i j : Fin N) :
    C.noiseCovR i j = covariance (fun r : Fin N → ℝ ↦ r i) (fun r ↦ r j) C.μR := by rfl

@[simp] lemma CodingScheme.noiseCovS_apply (C : CodingScheme N) (i j : Fin N) :
    C.noiseCovS i j = covariance (fun s : Fin N → ℝ ↦ s i) (fun s ↦ s j) C.μS := by rfl

lemma CodingScheme.noiseCovR_eq_integral_mul {C : CodingScheme N}
    (hZm : C.IsZeroMean) (hSm : C.HasFiniteSecondMoment) (i j : Fin N) :
    C.noiseCovR i j = ∫ r : Fin N → ℝ, r i * r j ∂C.μR := by
  rw [noiseCovR_apply, covariance_eq_sub (hSm.1 i) (hSm.1 j), hZm.1 i, hZm.1 j]
  simp

lemma CodingScheme.noiseCovS_eq_integral_mul {C : CodingScheme N}
    (hZm : C.IsZeroMean) (hSm : C.HasFiniteSecondMoment) (i j : Fin N) :
    C.noiseCovS i j = ∫ s : Fin N → ℝ, s i * s j ∂C.μS := by
  rw [noiseCovS_apply, covariance_eq_sub (hSm.2 i) (hSm.2 j), hZm.2 i, hZm.2 j]
  simp

private lemma posSemidef_covMatrix_of_memLp {ι : Type*} [Finite ι]
    {μ : Measure (ι → ℝ)} [IsProbabilityMeasure μ]
    (hm : ∀ i : ι, MemLp (fun x : ι → ℝ ↦ x i) 2 μ) :
    (Matrix.of fun i j : ι ↦ covariance (fun x ↦ x i) (fun x ↦ x j) μ).PosSemidef := by
  let : Fintype ι := Fintype.ofFinite ι
  let f : (ι → ℝ) → EuclideanSpace ℝ ι := fun x ↦ WithLp.toLp 2 x
  have hf_meas : Measurable f := by fun_prop
  let ν : Measure (EuclideanSpace ℝ ι) := μ.map f
  have : IsProbabilityMeasure ν :=
    (Measure.isProbabilityMeasure_map_iff hf_meas.aemeasurable).mpr inferInstance
  have hf_lp : MemLp f 2 μ := MemLp.of_eval_piLp hm
  have hν_lp : MemLp id 2 ν :=
    (memLp_map_measure_iff aestronglyMeasurable_id hf_meas.aemeasurable).2 hf_lp
  have hmat : (Matrix.of fun i j : ι ↦ covariance (fun x ↦ x i) (fun x ↦ x j) μ) =
      TauCeti.covMatrix ν := by
    ext i j
    rw [Matrix.of_apply, TauCeti.covMatrix_apply]
    have hi : AEStronglyMeasurable (fun z : EuclideanSpace ℝ ι ↦ z i) ν :=
      (PiLp.continuous_apply 2 (fun _ : ι ↦ ℝ) i).measurable.aestronglyMeasurable
    have hj : AEStronglyMeasurable (fun z : EuclideanSpace ℝ ι ↦ z j) ν :=
      (PiLp.continuous_apply 2 (fun _ : ι ↦ ℝ) j).measurable.aestronglyMeasurable
    exact (covariance_map_fun hi hj hf_meas.aemeasurable).symm
  rw [hmat]
  exact TauCeti.posSemidef_covMatrix ν hν_lp

lemma CodingScheme.posSemidef_noiseCovR {C : CodingScheme N} (hSm : C.HasFiniteSecondMoment) :
    C.noiseCovR.PosSemidef :=
  posSemidef_covMatrix_of_memLp hSm.1

lemma CodingScheme.posSemidef_noiseCovS {C : CodingScheme N} (hSm : C.HasFiniteSecondMoment) :
    C.noiseCovS.PosSemidef :=
  posSemidef_covMatrix_of_memLp hSm.2

/-- Restricted `|T| × |T|` covariance matrix `K_T^R` of `(R̃ᵢ)_{i ∈ T}`. -/
noncomputable def CodingScheme.subNoiseCovR (C : CodingScheme N) (T : Finset (Fin N)) :
    Matrix T T ℝ :=
  Matrix.of fun i j ↦ C.noiseCovR i.1 j.1

/-- Restricted `|T| × |T|` covariance matrix `K_T^S` of `(S̃ᵢ)_{i ∈ T}`. -/
noncomputable def CodingScheme.subNoiseCovS (C : CodingScheme N) (T : Finset (Fin N)) :
    Matrix T T ℝ :=
  Matrix.of fun i j ↦ C.noiseCovS i.1 j.1

@[simp] lemma CodingScheme.subNoiseCovR_apply (C : CodingScheme N) (T : Finset (Fin N))
    (i j : T) : C.subNoiseCovR T i j = C.noiseCovR i.1 j.1 := by rfl

@[simp] lemma CodingScheme.subNoiseCovS_apply (C : CodingScheme N) (T : Finset (Fin N))
    (i j : T) : C.subNoiseCovS T i j = C.noiseCovS i.1 j.1 := by rfl

lemma CodingScheme.posSemidef_subNoiseCovR {C : CodingScheme N} (hSm : C.HasFiniteSecondMoment)
    (T : Finset (Fin N)) : (C.subNoiseCovR T).PosSemidef :=
  (C.posSemidef_noiseCovR hSm).submatrix Subtype.val

lemma CodingScheme.posSemidef_subNoiseCovS {C : CodingScheme N} (hSm : C.HasFiniteSecondMoment)
    (T : Finset (Fin N)) : (C.subNoiseCovS T).PosSemidef :=
  (C.posSemidef_noiseCovS hSm).submatrix Subtype.val

/-- Signal rank-1 covariance matrix `K_T^A` with `(i, j)`-entry `η * aᵢ * aⱼ`. -/
def CodingScheme.subSigCovA (C : CodingScheme N) (T : Finset (Fin N)) (η : ℝ) :
    Matrix T T ℝ :=
  η • Matrix.vecMulVec (fun i : T ↦ C.a i.1) (fun i : T ↦ C.a i.1)

/-- Signal rank-1 covariance matrix `K_T^B` with `(i, j)`-entry `η * bᵢ * bⱼ`. -/
def CodingScheme.subSigCovB (C : CodingScheme N) (T : Finset (Fin N)) (η : ℝ) :
    Matrix T T ℝ :=
  η • Matrix.vecMulVec (fun i : T ↦ C.b i.1) (fun i : T ↦ C.b i.1)

@[simp] lemma CodingScheme.subSigCovA_apply (C : CodingScheme N) (T : Finset (Fin N)) (η : ℝ)
    (i j : T) : C.subSigCovA T η i j = η * (C.a i.1 * C.a j.1) := by
  simp [CodingScheme.subSigCovA, Matrix.vecMulVec_apply]

@[simp] lemma CodingScheme.subSigCovB_apply (C : CodingScheme N) (T : Finset (Fin N)) (η : ℝ)
    (i j : T) : C.subSigCovB T η i j = η * (C.b i.1 * C.b j.1) := by
  simp [CodingScheme.subSigCovB, Matrix.vecMulVec_apply]

/-- Minimum linear mean square error `inf_w [(w · ν - 1)² γ² + wᵀ K₂ w]` for estimating a
zero-mean signal of variance `γ²` from `ν X + Z` with noise covariance `K₂`. -/
noncomputable def mmseQuad {ι : Type*} [Fintype ι] (ν : ι → ℝ) (K₂ : Matrix ι ι ℝ) (γSq : ℝ) :
    ℝ :=
  sInf { v : ℝ | ∃ w : ι → ℝ, v = (w ⬝ᵥ ν - 1) ^ 2 * γSq + w ⬝ᵥ (K₂ *ᵥ w) }

lemma mmseQuad_def {ι : Type*} [Fintype ι] (ν : ι → ℝ) (K₂ : Matrix ι ι ℝ) (γSq : ℝ) :
    mmseQuad ν K₂ γSq =
      sInf { v : ℝ | ∃ w : ι → ℝ, v = (w ⬝ᵥ ν - 1) ^ 2 * γSq + w ⬝ᵥ (K₂ *ᵥ w) } := by rfl

lemma mmseQuad_nonneg {ι : Type*} [Fintype ι] {ν : ι → ℝ} {K₂ : Matrix ι ι ℝ} {γSq : ℝ}
    (hγ : 0 ≤ γSq) (hK₂ : K₂.PosSemidef) : 0 ≤ mmseQuad ν K₂ γSq := by
  rw [mmseQuad_def]
  refine Real.sInf_nonneg ?_
  rintro v ⟨w, rfl⟩
  exact add_nonneg (mul_nonneg (sq_nonneg _) hγ) (hK₂.dotProduct_mulVec_nonneg w)

lemma mmseQuad_le {ι : Type*} [Fintype ι] (ν : ι → ℝ) {K₂ : Matrix ι ι ℝ} {γSq : ℝ}
    (hγ : 0 ≤ γSq) (hK₂ : K₂.PosSemidef) (w : ι → ℝ) :
    mmseQuad ν K₂ γSq ≤ (w ⬝ᵥ ν - 1) ^ 2 * γSq + w ⬝ᵥ (K₂ *ᵥ w) := by
  rw [mmseQuad_def]
  refine csInf_le ⟨0, ?_⟩ ⟨w, rfl⟩
  rintro _ ⟨u, rfl⟩
  exact add_nonneg (mul_nonneg (sq_nonneg _) hγ) (hK₂.dotProduct_mulVec_nonneg u)

lemma mmseQuad_le_self {ι : Type*} [Fintype ι] (ν : ι → ℝ) {K₂ : Matrix ι ι ℝ} {γSq : ℝ}
    (hγ : 0 ≤ γSq) (hK₂ : K₂.PosSemidef) : mmseQuad ν K₂ γSq ≤ γSq := by
  simpa using mmseQuad_le ν hγ hK₂ 0

/-- Extended-nonnegative factor `1 + SNR = γ² / MMSE ∈ [1, ∞]` from variational MMSE. -/
noncomputable def onePlusSnrENNReal {ι : Type*} [Fintype ι] (ν : ι → ℝ) (K₂ : Matrix ι ι ℝ)
    (γSq : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal γSq / ENNReal.ofReal (mmseQuad ν K₂ γSq)

lemma onePlusSnrENNReal_def {ι : Type*} [Fintype ι] (ν : ι → ℝ) (K₂ : Matrix ι ι ℝ)
    (γSq : ℝ) :
    onePlusSnrENNReal ν K₂ γSq =
      ENNReal.ofReal γSq / ENNReal.ofReal (mmseQuad ν K₂ γSq) := by rfl

/-- Extended-nonnegative variational SNR `γ² / MMSE - 1 ∈ [0, ∞]`. -/
noncomputable def snrENNReal {ι : Type*} [Fintype ι] (ν : ι → ℝ) (K₂ : Matrix ι ι ℝ)
    (γSq : ℝ) : ℝ≥0∞ :=
  onePlusSnrENNReal ν K₂ γSq - 1

lemma snrENNReal_def {ι : Type*} [Fintype ι] (ν : ι → ℝ) (K₂ : Matrix ι ι ℝ) (γSq : ℝ) :
    snrENNReal ν K₂ γSq = onePlusSnrENNReal ν K₂ γSq - 1 := by rfl

lemma one_le_onePlusSnrENNReal {ι : Type*} [Fintype ι] (ν : ι → ℝ) {K₂ : Matrix ι ι ℝ}
    {γSq : ℝ} (hγ : 0 < γSq) (hK₂ : K₂.PosSemidef) : 1 ≤ onePlusSnrENNReal ν K₂ γSq := by
  rw [onePlusSnrENNReal_def]
  have hmm_le : mmseQuad ν K₂ γSq ≤ γSq := mmseQuad_le_self ν hγ.le hK₂
  by_cases h0 : ENNReal.ofReal (mmseQuad ν K₂ γSq) = 0
  · rw [h0, ENNReal.div_zero (ENNReal.ofReal_pos.mpr hγ).ne']
    exact le_top
  · exact (ENNReal.le_div_iff_mul_le (Or.inl h0) (Or.inl ENNReal.ofReal_ne_top)).2 <| by
      simpa using ENNReal.ofReal_le_ofReal hmm_le

lemma one_add_snrENNReal {ι : Type*} [Fintype ι] (ν : ι → ℝ) {K₂ : Matrix ι ι ℝ} {γSq : ℝ}
    (hγ : 0 < γSq) (hK₂ : K₂.PosSemidef) :
    1 + snrENNReal ν K₂ γSq = onePlusSnrENNReal ν K₂ γSq := by
  rw [snrENNReal_def]
  exact add_tsub_cancel_of_le (one_le_onePlusSnrENNReal ν hγ hK₂)

/-- Determinant-ratio privacy SNR `SNR_T^A` (`def:SNRp`, `model.tex:130`). -/
noncomputable def CodingScheme.privSNRA (C : CodingScheme N) (T : Finset (Fin N)) (η : ℝ) : ℝ :=
  (C.subSigCovA T η + C.subNoiseCovR T).det / (C.subNoiseCovR T).det - 1

/-- Determinant-ratio privacy SNR `SNR_T^B` (`def:SNRp`, `model.tex:131`). -/
noncomputable def CodingScheme.privSNRB (C : CodingScheme N) (T : Finset (Fin N)) (η : ℝ) : ℝ :=
  (C.subSigCovB T η + C.subNoiseCovS T).det / (C.subNoiseCovS T).det - 1

/-- Overall `t`-node privacy SNR `SNR_p(C)` (`def:SNRp`, `model.tex:134`). -/
noncomputable def CodingScheme.privSNR (C : CodingScheme N) (t : ℕ) (η : ℝ) : ℝ :=
  sSup { r : ℝ | ∃ T : Finset (Fin N), T.card = t ∧ r = max (C.privSNRA T η) (C.privSNRB T η) }

lemma CodingScheme.privSNRA_def (C : CodingScheme N) (T : Finset (Fin N)) (η : ℝ) :
    C.privSNRA T η =
      (C.subSigCovA T η + C.subNoiseCovR T).det / (C.subNoiseCovR T).det - 1 := by rfl

lemma CodingScheme.privSNRB_def (C : CodingScheme N) (T : Finset (Fin N)) (η : ℝ) :
    C.privSNRB T η =
      (C.subSigCovB T η + C.subNoiseCovS T).det / (C.subNoiseCovS T).det - 1 := by rfl

lemma CodingScheme.privSNR_def (C : CodingScheme N) (t : ℕ) (η : ℝ) :
    C.privSNR t η = sSup { r : ℝ | ∃ T : Finset (Fin N), T.card = t ∧
      r = max (C.privSNRA T η) (C.privSNRB T η) } := by rfl

/-- Extended-nonnegative variational privacy SNR `SNR_T^A` (valid for singular covariances). -/
noncomputable def CodingScheme.privSNRAENNReal (C : CodingScheme N) (T : Finset (Fin N))
    (η : ℝ) : ℝ≥0∞ :=
  snrENNReal (fun i : T ↦ C.a i.1) (C.subNoiseCovR T) η

/-- Extended-nonnegative variational privacy SNR `SNR_T^B` (valid for singular covariances). -/
noncomputable def CodingScheme.privSNRBENNReal (C : CodingScheme N) (T : Finset (Fin N))
    (η : ℝ) : ℝ≥0∞ :=
  snrENNReal (fun i : T ↦ C.b i.1) (C.subNoiseCovS T) η

/-- Extended-nonnegative `t`-node privacy SNR `SNR_p(C)`. -/
noncomputable def CodingScheme.privSNRENNReal (C : CodingScheme N) (t : ℕ) (η : ℝ) : ℝ≥0∞ :=
  ⨆ T : { T : Finset (Fin N) // T.card = t }, max (C.privSNRAENNReal T.1 η)
    (C.privSNRBENNReal T.1 η)

lemma CodingScheme.privSNRAENNReal_def (C : CodingScheme N) (T : Finset (Fin N)) (η : ℝ) :
    C.privSNRAENNReal T η = snrENNReal (fun i : T ↦ C.a i.1) (C.subNoiseCovR T) η := by rfl

lemma CodingScheme.privSNRBENNReal_def (C : CodingScheme N) (T : Finset (Fin N)) (η : ℝ) :
    C.privSNRBENNReal T η = snrENNReal (fun i : T ↦ C.b i.1) (C.subNoiseCovS T) η := by rfl

lemma CodingScheme.privSNRENNReal_def (C : CodingScheme N) (t : ℕ) (η : ℝ) :
    C.privSNRENNReal t η = ⨆ T : { T : Finset (Fin N) // T.card = t },
      max (C.privSNRAENNReal T.1 η) (C.privSNRBENNReal T.1 η) := by rfl

/-- Noise covariance matrix `K₂` in `def:SNRa` (`model.tex:150`). -/
noncomputable def CodingScheme.accNoiseCov (C : CodingScheme N) (η : ℝ) :
    Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j ↦
    η * (C.a i * C.a j) * C.noiseCovS i j + η * (C.b i * C.b j) * C.noiseCovR i j +
      C.noiseCovR i j * C.noiseCovS i j

/-- Full covariance matrix `K₁` in `def:SNRa` (`model.tex:150`). -/
noncomputable def CodingScheme.accFullCov (C : CodingScheme N) (η : ℝ) :
    Matrix (Fin N) (Fin N) ℝ :=
  η ^ 2 • Matrix.vecMulVec (fun i ↦ C.a i * C.b i) (fun i ↦ C.a i * C.b i) +
    C.accNoiseCov η

@[simp] lemma CodingScheme.accNoiseCov_apply (C : CodingScheme N) (η : ℝ) (i j : Fin N) :
    C.accNoiseCov η i j = η * (C.a i * C.a j) * C.noiseCovS i j +
      η * (C.b i * C.b j) * C.noiseCovR i j + C.noiseCovR i j * C.noiseCovS i j := by rfl

@[simp] lemma CodingScheme.accFullCov_apply (C : CodingScheme N) (η : ℝ) (i j : Fin N) :
    C.accFullCov η i j = η ^ 2 * ((C.a i * C.b i) * (C.a j * C.b j)) +
      C.accNoiseCov η i j := by
  simp [CodingScheme.accFullCov, Matrix.vecMulVec_apply]

/-- Determinant-ratio accuracy SNR `SNR_a(C)` (`def:SNRa`, `eq:SNRa`, `model.tex:152`). -/
noncomputable def CodingScheme.accSNR (C : CodingScheme N) (η : ℝ) : ℝ :=
  (C.accFullCov η).det / (C.accNoiseCov η).det - 1

lemma CodingScheme.accSNR_def (C : CodingScheme N) (η : ℝ) :
    C.accSNR η = (C.accFullCov η).det / (C.accNoiseCov η).det - 1 := by rfl

/-- Extended-nonnegative variational accuracy SNR `SNR_a(C)` (valid for singular covariances). -/
noncomputable def CodingScheme.accSNRENNReal (C : CodingScheme N) (η : ℝ) : ℝ≥0∞ :=
  snrENNReal (fun i : Fin N ↦ C.a i * C.b i) (C.accNoiseCov η) (η ^ 2)

lemma CodingScheme.accSNRENNReal_def (C : CodingScheme N) (η : ℝ) :
    C.accSNRENNReal η = snrENNReal (fun i : Fin N ↦ C.a i * C.b i) (C.accNoiseCov η) (η ^ 2) := by
  rfl

end SNRDefs

end Papers.arxiv_2309_16105

