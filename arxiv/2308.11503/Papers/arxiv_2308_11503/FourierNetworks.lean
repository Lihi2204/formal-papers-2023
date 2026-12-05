module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ziad Aldirany, Régis Cottereau, Marc
   Laforest, and Serge Prudhomme, "Multi-level Neural Networks for Accurate Solutions of
   Boundary-Value Problems", arXiv:2308.11503, https://arxiv.org/abs/2308.11503. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import PaperLib.Analysis.PDE.RectangleSpectrum
public import PaperLib.NumericalAnalysis.NeuralNetwork.PhysicsInformed
public import PaperLib.NumericalAnalysis.NeuralNetwork.PseudoDimension
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

import Mathlib.Analysis.Calculus.ContDiff.WithLp

/-!
# Feedforward and Fourier-Feature Neural Network Architectures for Boundary-Value Problems

This module formalizes the feedforward neural network architectures, parameter-count formulas,
Fourier feature embeddings, strong Dirichlet boundary enforcement, geometric wave-number
schedules, second-derivative frequency amplification, and concrete network witnesses from Sections
2.1, 2.2, 3.2, and 5.3–5.4 of Ziad Aldirany, Régis Cottereau, Marc Laforest, and Serge Prudhomme,
*Multi-level Neural Networks for Accurate Solutions of Boundary-Value Problems*
(`arXiv:2308.11503`).

## Main declarations

- **Feedforward templates and parameter counts**:
  `hiddenWidthsParamCount`, `fnnTemplateChain`,
  `fnnTemplate`, `fnnOfParams`,
  `ann_paramCount_eq_sum`, `ann_paramCount_strongBC_eq`,
  `ann_paramCount_fourierScalar_eq`, `ann_paramCount_fourierSine_eq`,
  `ann_realize_tanh_contDiff`, `ann_realizeAt_tanh_contDiff`,
  `ann_realize_cons_tanh`.
- **Fourier feature maps**:
  `fourierFeature1D`, `contDiff_fourierFeature1D`,
  `fourierFeatureMap`, `contDiff_fourierFeatureMap`,
  `sineFeatureVec`, `contDiff_sineFeatureVec`.
- **Strong-BC and Fourier-feature trial networks**:
  `strongBCTrial`, `contDiff_strongBCTrial_tanh`,
  `strongBCTrial_eq_zero_of_boundary_zero`,
  `fourierFeatureTrial`, `contDiff_fourierFeatureTrial_tanh`,
  `fourierFeatureTrial_eq_zero_of_boundary_zero`,
  `sineFourierTrial`, `contDiff_sineFourierTrial_tanh`,
  `sineFourierTrialEuclid`, `contDiff_sineFourierTrialEuclid_tanh`,
  `liftedTrial`, `contDiff_liftedTrial_tanh`,
  `liftedTrial_eq_uBar_on_frontier_openBox`,
  `intervalBoundaryFactor`.
- **Geometric wave numbers, boundary vanishing, and frequency amplification**:
  `geomWaveNumbers`, `geomWaveNumbers_one_four`,
  `sineFeatureVec_eq_zero_on_frontier_openBox`,
  `sineFourierTrialEuclid_eq_zero_on_frontier_openBox`,
  `deriv2_sin_mul`, `iteratedDeriv_two_sin_mul`.
- **Concrete architectural and non-vacuity witnesses**:
  `exampleHFParams`, `exampleHFNet`,
  `exampleHFNet_spec`, `examplePoisson2DParams`,
  `examplePoisson2DNet`, `examplePoisson2DNet_spec`.

## Source correspondence

From `ms.tex`:

- `\eqref{eqn:FNN}` (Section 2.1, lines 110–119): `hiddenWidthsParamCount`,
  `fnnTemplate`, `fnnOfParams`,
  `ann_paramCount_eq_sum`, `ann_realize_tanh_contDiff`,
  `ann_realize_cons_tanh`.
- `\eqref{eqn:FNN_g}` (Section 2.2, lines 192–203): `strongBCTrial`,
  `intervalBoundaryFactor`, `strongBCTrial_eq_zero_of_boundary_zero`,
  `ann_paramCount_strongBC_eq`.
- `\eqref{eqn:FNN_hf1}` (Section 3.2, lines 318–342): `fourierFeature1D`,
  `fourierFeatureMap`, `fourierFeatureTrial`,
  `fourierFeatureTrial_eq_zero_of_boundary_zero`,
  `ann_paramCount_fourierScalar_eq`.
- `\eqref{eq:gamma_g}`, `\eqref{eqn:FNN_hf2}`, geometric wave numbers, and second-derivative
  amplification (Section 3.2, lines 344–375, 416): `sineFeatureVec`,
  `sineFourierTrial`, `sineFourierTrialEuclid`,
  `ann_paramCount_fourierSine_eq`, `geomWaveNumbers`,
  `geomWaveNumbers_one_four`,
  `sineFeatureVec_eq_zero_on_frontier_openBox`,
  `sineFourierTrialEuclid_eq_zero_on_frontier_openBox`,
  `deriv2_sin_mul`, `iteratedDeriv_two_sin_mul`.
- Section 5.3 (Helmholtz boundary lift, lines 715–718): `liftedTrial`,
  `contDiff_liftedTrial_tanh`,
  `liftedTrial_eq_uBar_on_frontier_openBox`.
- Example 3 (lines 371–375) and Section 5.4 Table (lines 791–810):
  `exampleHFNet_spec`, `examplePoisson2DNet_spec`.
-/

@[expose] public section

namespace Papers.arxiv_2308_11503

/-! ### 1. Feedforward Neural Network Templates and Parameter Counts -/

section FNNArchitecture

/-- Total scalar parameter count of a feedforward neural network with input width `N0`,
hidden-layer widths `hidden`, and output width `Nout`, implementing
`∑_{i=1}^{n+1} N_i (N_{i-1} + 1)`. -/
def hiddenWidthsParamCount (N0 : ℕ) : List ℕ → ℕ → ℕ
  | [], Nout => Nout * (N0 + 1)
  | h :: hs, Nout => h * (N0 + 1) + hiddenWidthsParamCount h hs Nout

lemma hiddenWidthsParamCount_def (N0 : ℕ) (hidden : List ℕ) (Nout : ℕ) :
    hiddenWidthsParamCount N0 hidden Nout =
      match hidden with
      | [] => Nout * (N0 + 1)
      | h :: hs => h * (N0 + 1) + hiddenWidthsParamCount h hs Nout := by
  cases hidden <;> rfl

@[simp, grind =]
lemma hiddenWidthsParamCount_nil (N0 Nout : ℕ) :
    hiddenWidthsParamCount N0 [] Nout = Nout * (N0 + 1) := rfl

@[simp, grind =]
lemma hiddenWidthsParamCount_cons (N0 h : ℕ) (hs : List ℕ) (Nout : ℕ) :
    hiddenWidthsParamCount N0 (h :: hs) Nout =
      h * (N0 + 1) + hiddenWidthsParamCount h hs Nout := rfl

/-- Zero-parameter template `NeuralNetwork.ANNChain N0 Nout` with hidden-layer widths `hidden`. -/
def fnnTemplateChain : (N0 : ℕ) → List ℕ → (Nout : ℕ) → NeuralNetwork.ANNChain N0 Nout
  | _, [], _ => NeuralNetwork.ANNChain.single ⟨0, 0⟩
  | _, h :: hs, Nout => NeuralNetwork.ANNChain.cons ⟨0, 0⟩ (fnnTemplateChain h hs Nout)

lemma fnnTemplateChain_def (N0 : ℕ) (hidden : List ℕ) (Nout : ℕ) :
    fnnTemplateChain N0 hidden Nout =
      match hidden with
      | [] => NeuralNetwork.ANNChain.single ⟨0, 0⟩
      | h :: hs => NeuralNetwork.ANNChain.cons ⟨0, 0⟩ (fnnTemplateChain h hs Nout) := by
  cases hidden <;> rfl

@[simp, grind =]
lemma fnnTemplateChain_nil (N0 Nout : ℕ) :
    fnnTemplateChain N0 [] Nout = NeuralNetwork.ANNChain.single ⟨0, 0⟩ := rfl

@[simp, grind =]
lemma fnnTemplateChain_cons (N0 h : ℕ) (hs : List ℕ) (Nout : ℕ) :
    fnnTemplateChain N0 (h :: hs) Nout =
      NeuralNetwork.ANNChain.cons ⟨0, 0⟩ (fnnTemplateChain h hs Nout) := rfl

@[simp, grind =]
lemma length_fnnTemplateChain (N0 : ℕ) (hidden : List ℕ) (Nout : ℕ) :
    (fnnTemplateChain N0 hidden Nout).length = hidden.length + 1 := by
  induction hidden generalizing N0 with
  | nil => rfl
  | cons h hs ih => simp [ih]

@[simp, grind =]
lemma hiddenLength_fnnTemplateChain (N0 : ℕ) (hidden : List ℕ) (Nout : ℕ) :
    (fnnTemplateChain N0 hidden Nout).hiddenLength = hidden.length := by
  induction hidden generalizing N0 with
  | nil => rfl
  | cons h hs ih => simp

@[simp, grind =]
lemma dims_fnnTemplateChain (N0 : ℕ) (hidden : List ℕ) (Nout : ℕ) :
    (fnnTemplateChain N0 hidden Nout).dims = N0 :: hidden ++ [Nout] := by
  induction hidden generalizing N0 with
  | nil => rfl
  | cons h hs ih => simp [ih]

@[simp, grind =]
lemma paramCount_fnnTemplateChain (N0 : ℕ) (hidden : List ℕ) (Nout : ℕ) :
    (fnnTemplateChain N0 hidden Nout).paramCount = hiddenWidthsParamCount N0 hidden Nout := by
  induction hidden generalizing N0 with
  | nil => rfl
  | cons h hs ih => simp [ih]

/-- Zero-parameter template `NeuralNetwork.ANN` with input width `N0`, hidden-layer widths
`hidden`, and output width `Nout`. -/
def fnnTemplate (N0 : ℕ) (hidden : List ℕ) (Nout : ℕ) : NeuralNetwork.ANN :=
  ⟨N0, Nout, fnnTemplateChain N0 hidden Nout⟩

lemma fnnTemplate_def (N0 : ℕ) (hidden : List ℕ) (Nout : ℕ) :
    fnnTemplate N0 hidden Nout = ⟨N0, Nout, fnnTemplateChain N0 hidden Nout⟩ := rfl

@[simp, grind =]
lemma inDim_fnnTemplate (N0 : ℕ) (hidden : List ℕ) (Nout : ℕ) :
    (fnnTemplate N0 hidden Nout).inDim = N0 := rfl

@[simp, grind =]
lemma outDim_fnnTemplate (N0 : ℕ) (hidden : List ℕ) (Nout : ℕ) :
    (fnnTemplate N0 hidden Nout).outDim = Nout := rfl

@[simp, grind =]
lemma length_fnnTemplate (N0 : ℕ) (hidden : List ℕ) (Nout : ℕ) :
    (fnnTemplate N0 hidden Nout).length = hidden.length + 1 :=
  length_fnnTemplateChain N0 hidden Nout

@[simp, grind =]
lemma hiddenLength_fnnTemplate (N0 : ℕ) (hidden : List ℕ) (Nout : ℕ) :
    (fnnTemplate N0 hidden Nout).hiddenLength = hidden.length :=
  hiddenLength_fnnTemplateChain N0 hidden Nout

@[simp, grind =]
lemma dims_fnnTemplate (N0 : ℕ) (hidden : List ℕ) (Nout : ℕ) :
    (fnnTemplate N0 hidden Nout).dims = N0 :: hidden ++ [Nout] :=
  dims_fnnTemplateChain N0 hidden Nout

@[simp, grind =]
lemma dimAt_fnnTemplate (N0 : ℕ) (hidden : List ℕ) (Nout k : ℕ) :
    (fnnTemplate N0 hidden Nout).dimAt k = (N0 :: hidden ++ [Nout]).getD k 0 := by
  rw [NeuralNetwork.ANN.dimAt_def, dims_fnnTemplate]

@[simp, grind =]
lemma paramCount_fnnTemplate (N0 : ℕ) (hidden : List ℕ) (Nout : ℕ) :
    (fnnTemplate N0 hidden Nout).paramCount = hiddenWidthsParamCount N0 hidden Nout :=
  paramCount_fnnTemplateChain N0 hidden Nout

/-- Construct a feedforward neural network `NeuralNetwork.ANN` with input dimension `N0`,
hidden-layer widths `hidden`, and output dimension `Nout` from a flat parameter vector
`θ : Fin (hiddenWidthsParamCount N0 hidden Nout) → ℝ`, using `NeuralNetwork.ANNChain.ofParams`. -/
def fnnOfParams (N0 : ℕ) (hidden : List ℕ) (Nout : ℕ)
    (θ : Fin (hiddenWidthsParamCount N0 hidden Nout) → ℝ) : NeuralNetwork.ANN :=
  ⟨N0, Nout, (fnnTemplateChain N0 hidden Nout).ofParams
    fun p ↦ θ (p.cast (paramCount_fnnTemplateChain N0 hidden Nout))⟩

lemma fnnOfParams_def (N0 : ℕ) (hidden : List ℕ) (Nout : ℕ)
    (θ : Fin (hiddenWidthsParamCount N0 hidden Nout) → ℝ) :
    fnnOfParams N0 hidden Nout θ =
      ⟨N0, Nout, (fnnTemplateChain N0 hidden Nout).ofParams
        fun p ↦ θ (p.cast (paramCount_fnnTemplateChain N0 hidden Nout))⟩ := rfl

@[simp, grind =]
lemma inDim_fnnOfParams (N0 : ℕ) (hidden : List ℕ) (Nout : ℕ)
    (θ : Fin (hiddenWidthsParamCount N0 hidden Nout) → ℝ) :
    (fnnOfParams N0 hidden Nout θ).inDim = N0 := rfl

@[simp, grind =]
lemma outDim_fnnOfParams (N0 : ℕ) (hidden : List ℕ) (Nout : ℕ)
    (θ : Fin (hiddenWidthsParamCount N0 hidden Nout) → ℝ) :
    (fnnOfParams N0 hidden Nout θ).outDim = Nout := rfl

@[simp, grind =]
lemma length_fnnOfParams (N0 : ℕ) (hidden : List ℕ) (Nout : ℕ)
    (θ : Fin (hiddenWidthsParamCount N0 hidden Nout) → ℝ) :
    (fnnOfParams N0 hidden Nout θ).length = hidden.length + 1 := by
  rw [fnnOfParams_def, NeuralNetwork.ANN.length_mk, NeuralNetwork.ANNChain.length_ofParams,
    length_fnnTemplateChain]

@[simp, grind =]
lemma hiddenLength_fnnOfParams (N0 : ℕ) (hidden : List ℕ) (Nout : ℕ)
    (θ : Fin (hiddenWidthsParamCount N0 hidden Nout) → ℝ) :
    (fnnOfParams N0 hidden Nout θ).hiddenLength = hidden.length := by
  rw [NeuralNetwork.ANN.hiddenLength_def, length_fnnOfParams, Nat.add_sub_cancel]

@[simp, grind =]
lemma dims_fnnOfParams (N0 : ℕ) (hidden : List ℕ) (Nout : ℕ)
    (θ : Fin (hiddenWidthsParamCount N0 hidden Nout) → ℝ) :
    (fnnOfParams N0 hidden Nout θ).dims = N0 :: hidden ++ [Nout] := by
  rw [fnnOfParams_def, NeuralNetwork.ANN.dims_mk, NeuralNetwork.ANNChain.dims_ofParams,
    dims_fnnTemplateChain]

@[simp, grind =]
lemma dimAt_fnnOfParams (N0 : ℕ) (hidden : List ℕ) (Nout : ℕ)
    (θ : Fin (hiddenWidthsParamCount N0 hidden Nout) → ℝ) (k : ℕ) :
    (fnnOfParams N0 hidden Nout θ).dimAt k = (N0 :: hidden ++ [Nout]).getD k 0 := by
  rw [NeuralNetwork.ANN.dimAt_def, dims_fnnOfParams]

@[simp, grind =]
lemma paramCount_fnnOfParams (N0 : ℕ) (hidden : List ℕ) (Nout : ℕ)
    (θ : Fin (hiddenWidthsParamCount N0 hidden Nout) → ℝ) :
    (fnnOfParams N0 hidden Nout θ).paramCount = hiddenWidthsParamCount N0 hidden Nout := by
  rw [fnnOfParams_def, NeuralNetwork.ANN.paramCount_mk, NeuralNetwork.ANNChain.paramCount_ofParams,
    paramCount_fnnTemplateChain]

/-- Total parameter count of a feedforward neural network with `n = Φ.hiddenLength` hidden layers
equals `∑ i ∈ Finset.Icc 1 (n + 1), N_i * (N_{i-1} + 1)`. -/
theorem ann_paramCount_eq_sum (Φ : NeuralNetwork.ANN) :
    Φ.paramCount =
      ∑ i ∈ Finset.Icc 1 (Φ.hiddenLength + 1), Φ.dimAt i * (Φ.dimAt (i - 1) + 1) := by
  have h1 : 1 ≤ Φ.length := Φ.one_le_length
  have hlen : Φ.length = Φ.hiddenLength + 1 := by
    rw [NeuralNetwork.ANN.hiddenLength_def]
    omega
  rw [Φ.paramCount_eq_sum_dimAt, hlen]
  refine Finset.sum_bij (fun k _ ↦ k + 1)
    (fun k hk ↦ Finset.mem_Icc.mpr (by rw [Finset.mem_range] at hk; omega))
    (fun _ _ _ _ h ↦ by omega)
    (fun i hi ↦ ⟨i - 1, Finset.mem_range.mpr (by rw [Finset.mem_Icc] at hi; omega),
      by rw [Finset.mem_Icc] at hi; omega⟩)
    (fun _ _ ↦ by simp only [Nat.add_sub_cancel])

private theorem ann_paramCount_split (Φ : NeuralNetwork.ANN) (hn : 1 ≤ Φ.hiddenLength) :
    Φ.paramCount =
      Φ.dimAt 1 * (Φ.inDim + 1) +
        (∑ i ∈ Finset.Icc 2 Φ.hiddenLength, Φ.dimAt i * (Φ.dimAt (i - 1) + 1)) +
        Φ.outDim * (Φ.dimAt Φ.hiddenLength + 1) := by
  have h1 : 1 ≤ Φ.length := Φ.one_le_length
  have hlen : Φ.length = Φ.hiddenLength + 1 := by
    rw [NeuralNetwork.ANN.hiddenLength_def]; omega
  rw [ann_paramCount_eq_sum]
  have htop : Finset.Icc 1 (Φ.hiddenLength + 1) =
      insert (Φ.hiddenLength + 1) (Finset.Icc 1 Φ.hiddenLength) := by
    ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have hbot : Finset.Icc 1 Φ.hiddenLength = insert 1 (Finset.Icc 2 Φ.hiddenLength) := by
    ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [htop, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega), add_comm,
    hbot, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]
  rw [show (1 : ℕ) - 1 = 0 by rfl, show Φ.hiddenLength + 1 - 1 = Φ.hiddenLength by omega,
    Φ.dimAt_zero, ← hlen, Φ.dimAt_length]

/-- Parameter count decomposition for strong-BC feedforward networks with input dimension `d`,
output dimension `1`, and `1 ≤ Φ.hiddenLength` hidden layers. -/
theorem ann_paramCount_strongBC_eq (Φ : NeuralNetwork.ANN) {d : ℕ}
    (hn : 1 ≤ Φ.hiddenLength) (hin : Φ.inDim = d) (hout : Φ.outDim = 1) :
    Φ.paramCount =
      Φ.dimAt 1 * (d + 1) +
        (∑ i ∈ Finset.Icc 2 Φ.hiddenLength, Φ.dimAt i * (Φ.dimAt (i - 1) + 1)) +
        (Φ.dimAt Φ.hiddenLength + 1) := by
  rw [ann_paramCount_split Φ hn, hin, hout, one_mul]

/-- Parameter count decomposition for scalar-output Fourier-feature networks with input dimension
`2 * M * d`, output dimension `1`, and `1 ≤ Φ.hiddenLength` hidden layers. -/
theorem ann_paramCount_fourierScalar_eq (Φ : NeuralNetwork.ANN) {d M : ℕ}
    (hn : 1 ≤ Φ.hiddenLength) (hin : Φ.inDim = 2 * M * d) (hout : Φ.outDim = 1) :
    Φ.paramCount =
      Φ.dimAt 1 * (2 * M * d + 1) +
        (∑ i ∈ Finset.Icc 2 Φ.hiddenLength, Φ.dimAt i * (Φ.dimAt (i - 1) + 1)) +
        (Φ.dimAt Φ.hiddenLength + 1) := by
  rw [ann_paramCount_split Φ hn, hin, hout, one_mul]

/-- Parameter count decomposition for multi-output sine-Fourier-feature networks with input
dimension `2 * M * d`, output dimension `M`, and `1 ≤ Φ.hiddenLength` hidden layers. -/
theorem ann_paramCount_fourierSine_eq (Φ : NeuralNetwork.ANN) {d M : ℕ}
    (hn : 1 ≤ Φ.hiddenLength) (hin : Φ.inDim = 2 * M * d) (hout : Φ.outDim = M) :
    Φ.paramCount =
      Φ.dimAt 1 * (2 * M * d + 1) +
        (∑ i ∈ Finset.Icc 2 Φ.hiddenLength, Φ.dimAt i * (Φ.dimAt (i - 1) + 1)) +
        M * (Φ.dimAt Φ.hiddenLength + 1) := by
  rw [ann_paramCount_split Φ hn, hin, hout]

/-- Every `Real.tanh`-activated network realization `Φ.realize Real.tanh` is `C^∞`. -/
theorem ann_realize_tanh_contDiff (Φ : NeuralNetwork.ANN) :
    ContDiff ℝ ⊤ (Φ.realize Real.tanh) :=
  Φ.contDiff_realize_tanh

/-- Every dimension-transported `Real.tanh`-activated network realization
`Φ.realizeAt Real.tanh hin hout` is `C^∞`. -/
theorem ann_realizeAt_tanh_contDiff (Φ : NeuralNetwork.ANN) {m n : ℕ}
    (hin : Φ.inDim = m) (hout : Φ.outDim = n) :
    ContDiff ℝ ⊤ (Φ.realizeAt Real.tanh hin hout) :=
  Φ.contDiff_realizeAt NeuralNetwork.contDiff_tanh hin hout

/-- Recursive hidden-layer evaluation of a `Real.tanh`-activated `ANNChain`: prepending an affine
layer `(W, b)` computes `z_1 = tanh (W z_0 + b)` before feeding into `tail`. -/
theorem ann_realize_cons_tanh {m k n : ℕ}
    (head : NeuralNetwork.AffineLayer m k) (tail : NeuralNetwork.ANNChain k n)
    (x : Fin m → ℝ) :
    (NeuralNetwork.ANNChain.cons head tail).realize Real.tanh x =
      tail.realize Real.tanh (fun i ↦ Real.tanh ((head.weight.mulVec x + head.bias) i)) := by
  rw [NeuralNetwork.ANNChain.realize_cons]
  rfl

end FNNArchitecture

/-! ### 2. Fourier Feature Maps and Product Sine Features -/

section FourierFeatures

/-- One-dimensional Fourier feature map `γ(x) = [cos(ω_1 x), ..., cos(ω_M x), sin(ω_1 x), ...,
sin(ω_M x)]` of dimension `2 * M` from wave-number vector `ω : Fin M → ℝ`. -/
noncomputable def fourierFeature1D {M : ℕ} (ω : Fin M → ℝ) (x : ℝ) : Fin (2 * M) → ℝ :=
  fun k : Fin (2 * M) ↦
    if hk : (k : ℕ) < M then Real.cos (ω ⟨k, hk⟩ * x)
    else Real.sin (ω ⟨(k : ℕ) - M, by omega⟩ * x)

lemma fourierFeature1D_def {M : ℕ} (ω : Fin M → ℝ) (x : ℝ) :
    fourierFeature1D ω x =
      fun k : Fin (2 * M) ↦
        if hk : (k : ℕ) < M then Real.cos (ω ⟨k, hk⟩ * x)
        else Real.sin (ω ⟨(k : ℕ) - M, by omega⟩ * x) := rfl

lemma fourierFeature1D_apply_lt {M : ℕ} (ω : Fin M → ℝ) (x : ℝ) {k : Fin (2 * M)}
    (hk : (k : ℕ) < M) :
    fourierFeature1D ω x k = Real.cos (ω ⟨k, hk⟩ * x) := by
  rw [fourierFeature1D_def]; dsimp only; split_ifs; rfl

lemma fourierFeature1D_apply_ge {M : ℕ} (ω : Fin M → ℝ) (x : ℝ) {k : Fin (2 * M)}
    (hk : M ≤ (k : ℕ)) :
    fourierFeature1D ω x k = Real.sin (ω ⟨(k : ℕ) - M, by omega⟩ * x) := by
  rw [fourierFeature1D_def]
  dsimp only
  split_ifs
  · omega
  · rfl

@[simp, grind =]
lemma fourierFeature1D_castAdd {M : ℕ} (ω : Fin M → ℝ) (x : ℝ) (m : Fin M) :
    fourierFeature1D ω x ((Fin.castAdd M m).cast (two_mul M).symm) = Real.cos (ω m * x) := by
  rw [fourierFeature1D_apply_lt ω x (by simp)]
  exact congrArg (fun m' ↦ Real.cos (ω m' * x)) (Fin.ext (by simp))

@[simp, grind =]
lemma fourierFeature1D_addNat {M : ℕ} (ω : Fin M → ℝ) (x : ℝ) (m : Fin M) :
    fourierFeature1D ω x ((m.addNat M).cast (two_mul M).symm) = Real.sin (ω m * x) := by
  rw [fourierFeature1D_apply_ge ω x (by simp)]
  exact congrArg (fun m' ↦ Real.sin (ω m' * x)) (Fin.ext (by simp))

/-- The 1D Fourier feature map `fourierFeature1D ω : ℝ → Fin (2 * M) → ℝ` is `C^∞`. -/
theorem contDiff_fourierFeature1D {M : ℕ} (ω : Fin M → ℝ) :
    ContDiff ℝ ⊤ (fourierFeature1D ω) := by
  refine contDiff_pi.mpr fun k ↦ ?_
  by_cases hk : (k : ℕ) < M
  · rw [show (fun x : ℝ ↦ fourierFeature1D ω x k) = fun x ↦ Real.cos (ω ⟨k, hk⟩ * x) from
      funext fun x ↦ fourierFeature1D_apply_lt ω x hk]
    exact Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)
  · rw [show (fun x : ℝ ↦ fourierFeature1D ω x k) =
        fun x ↦ Real.sin (ω ⟨(k : ℕ) - M, by omega⟩ * x) from
      funext fun x ↦ fourierFeature1D_apply_ge ω x (not_lt.mp hk)]
    exact Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)

/-- Multidimensional Fourier feature map `[γ(x_1), ..., γ(x_d)]^T` of dimension `2 * M * d`,
concatenating `fourierFeature1D ω (x j)` across coordinates `j : Fin d`. -/
noncomputable def fourierFeatureMap {d M : ℕ} (ω : Fin M → ℝ) (x : Fin d → ℝ) :
    Fin (2 * M * d) → ℝ :=
  fun p ↦
    let jk := finProdFinEquiv.symm (p.cast (Nat.mul_comm (2 * M) d))
    fourierFeature1D ω (x jk.1) jk.2

lemma fourierFeatureMap_def {d M : ℕ} (ω : Fin M → ℝ) (x : Fin d → ℝ) :
    fourierFeatureMap ω x =
      fun p ↦
        let jk := finProdFinEquiv.symm (p.cast (Nat.mul_comm (2 * M) d))
        fourierFeature1D ω (x jk.1) jk.2 := rfl

@[simp, grind =]
lemma fourierFeatureMap_apply_pair {d M : ℕ} (ω : Fin M → ℝ) (x : Fin d → ℝ)
    (j : Fin d) (k : Fin (2 * M)) :
    fourierFeatureMap ω x ((finProdFinEquiv (j, k)).cast (Nat.mul_comm d (2 * M))) =
      fourierFeature1D ω (x j) k := by
  rw [fourierFeatureMap_def]
  simp

/-- The multidimensional Fourier feature map `fourierFeatureMap ω : (Fin d → ℝ) → Fin (2 * M * d)
→ ℝ` is `C^∞`. -/
theorem contDiff_fourierFeatureMap {d M : ℕ} (ω : Fin M → ℝ) :
    ContDiff ℝ ⊤ (fourierFeatureMap ω (d := d)) := by
  refine contDiff_pi.mpr fun p ↦ ?_
  let jk := finProdFinEquiv.symm (p.cast (Nat.mul_comm (2 * M) d))
  have hfun : (fun x : Fin d → ℝ ↦ fourierFeatureMap ω x p) =
      fun x ↦ fourierFeature1D ω (x jk.1) jk.2 := rfl
  rw [hfun]
  exact (contDiff_apply ℝ (fun _ : Fin (2 * M) ↦ ℝ) jk.2).comp
    ((contDiff_fourierFeature1D ω).comp (contDiff_apply ℝ (fun _ : Fin d ↦ ℝ) jk.1))

/-- Product sine boundary feature vector `(∏_{j=1}^d sin(ω_m x_j))_{m=1}^M` used to strongly
enforce homogeneous Dirichlet boundary conditions on boxes. -/
noncomputable def sineFeatureVec {d M : ℕ} (ω : Fin M → ℝ) (x : Fin d → ℝ) : Fin M → ℝ :=
  fun m ↦ ∏ j : Fin d, Real.sin (ω m * x j)

lemma sineFeatureVec_def {d M : ℕ} (ω : Fin M → ℝ) (x : Fin d → ℝ) :
    sineFeatureVec ω x = fun m ↦ ∏ j : Fin d, Real.sin (ω m * x j) := rfl

@[simp, grind =]
lemma sineFeatureVec_apply {d M : ℕ} (ω : Fin M → ℝ) (x : Fin d → ℝ) (m : Fin M) :
    sineFeatureVec ω x m = ∏ j : Fin d, Real.sin (ω m * x j) := rfl

/-- The product sine feature map `sineFeatureVec ω : (Fin d → ℝ) → Fin M → ℝ` is `C^∞`. -/
theorem contDiff_sineFeatureVec {d M : ℕ} (ω : Fin M → ℝ) :
    ContDiff ℝ ⊤ (sineFeatureVec ω (d := d)) := by
  refine contDiff_pi.mpr fun m ↦ ?_
  have hfun : (fun x : Fin d → ℝ ↦ sineFeatureVec ω x m) =
      fun x ↦ ∏ j : Fin d, Real.sin (ω m * x j) := rfl
  rw [hfun]
  exact contDiff_prod fun j _ ↦
    Real.contDiff_sin.comp (contDiff_const.mul (contDiff_apply ℝ (fun _ : Fin d ↦ ℝ) j))

end FourierFeatures

/-! ### 3. Strong-BC, Fourier-Feature, and Lifted Trial Functions -/

section TrialFunctions

/-- Strong-BC feedforward trial function `g(x) * Φ(x)` for scalar-output network `Φ` with
input dimension `d` and output dimension `1`. -/
noncomputable def strongBCTrial {d : ℕ} (g : (Fin d → ℝ) → ℝ) (Φ : NeuralNetwork.ANN)
    (a : ℝ → ℝ) (hin : Φ.inDim = d) (hout : Φ.outDim = 1) (x : Fin d → ℝ) : ℝ :=
  g x * Φ.realizeAt a hin hout x 0

lemma strongBCTrial_def {d : ℕ} (g : (Fin d → ℝ) → ℝ) (Φ : NeuralNetwork.ANN) (a : ℝ → ℝ)
    (hin : Φ.inDim = d) (hout : Φ.outDim = 1) :
    strongBCTrial g Φ a hin hout = fun x ↦ g x * Φ.realizeAt a hin hout x 0 := rfl

@[simp, grind =]
lemma strongBCTrial_apply {d : ℕ} (g : (Fin d → ℝ) → ℝ) (Φ : NeuralNetwork.ANN) (a : ℝ → ℝ)
    (hin : Φ.inDim = d) (hout : Φ.outDim = 1) (x : Fin d → ℝ) :
    strongBCTrial g Φ a hin hout x = g x * Φ.realizeAt a hin hout x 0 := rfl

/-- Scalar Fourier-feature trial function `g(x) * Φ(γ(x))` with input dimension `2 * M * d` and
output dimension `1`. -/
noncomputable def fourierFeatureTrial {d M : ℕ} (ω : Fin M → ℝ) (g : (Fin d → ℝ) → ℝ)
    (Φ : NeuralNetwork.ANN) (a : ℝ → ℝ) (hin : Φ.inDim = 2 * M * d) (hout : Φ.outDim = 1)
    (x : Fin d → ℝ) : ℝ :=
  g x * Φ.realizeAt a hin hout (fourierFeatureMap ω x) 0

lemma fourierFeatureTrial_def {d M : ℕ} (ω : Fin M → ℝ) (g : (Fin d → ℝ) → ℝ)
    (Φ : NeuralNetwork.ANN) (a : ℝ → ℝ) (hin : Φ.inDim = 2 * M * d) (hout : Φ.outDim = 1) :
    fourierFeatureTrial ω g Φ a hin hout =
      fun x ↦ g x * Φ.realizeAt a hin hout (fourierFeatureMap ω x) 0 := rfl

@[simp, grind =]
lemma fourierFeatureTrial_apply {d M : ℕ} (ω : Fin M → ℝ) (g : (Fin d → ℝ) → ℝ)
    (Φ : NeuralNetwork.ANN) (a : ℝ → ℝ) (hin : Φ.inDim = 2 * M * d) (hout : Φ.outDim = 1)
    (x : Fin d → ℝ) :
    fourierFeatureTrial ω g Φ a hin hout x =
      g x * Φ.realizeAt a hin hout (fourierFeatureMap ω x) 0 := rfl

/-- Normalized sine-modulated Fourier-feature trial function
`M⁻¹ * ∑ m, (∏ j, sin(ω_m x_j)) * Φ(γ(x))_m` with input dimension `2 * M * d` and output
dimension `M`. -/
noncomputable def sineFourierTrial {d M : ℕ} (ω : Fin M → ℝ) (Φ : NeuralNetwork.ANN) (a : ℝ → ℝ)
    (hin : Φ.inDim = 2 * M * d) (hout : Φ.outDim = M) (x : Fin d → ℝ) : ℝ :=
  (M : ℝ)⁻¹ * ∑ m : Fin M, sineFeatureVec ω x m * Φ.realizeAt a hin hout (fourierFeatureMap ω x) m

lemma sineFourierTrial_def {d M : ℕ} (ω : Fin M → ℝ) (Φ : NeuralNetwork.ANN) (a : ℝ → ℝ)
    (hin : Φ.inDim = 2 * M * d) (hout : Φ.outDim = M) :
    sineFourierTrial ω Φ a hin hout =
      fun x ↦ (M : ℝ)⁻¹ *
        ∑ m : Fin M, sineFeatureVec ω x m * Φ.realizeAt a hin hout (fourierFeatureMap ω x) m := rfl

@[simp, grind =]
lemma sineFourierTrial_apply {d M : ℕ} (ω : Fin M → ℝ) (Φ : NeuralNetwork.ANN) (a : ℝ → ℝ)
    (hin : Φ.inDim = 2 * M * d) (hout : Φ.outDim = M) (x : Fin d → ℝ) :
    sineFourierTrial ω Φ a hin hout x =
      (M : ℝ)⁻¹ *
        ∑ m : Fin M, sineFeatureVec ω x m * Φ.realizeAt a hin hout (fourierFeatureMap ω x) m := rfl

/-- Euclidean-space counterpart of `sineFourierTrial` on `EuclideanSpace ℝ (Fin d)`. -/
noncomputable def sineFourierTrialEuclid {d M : ℕ} (ω : Fin M → ℝ) (Φ : NeuralNetwork.ANN)
    (a : ℝ → ℝ) (hin : Φ.inDim = 2 * M * d) (hout : Φ.outDim = M)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  sineFourierTrial ω Φ a hin hout x.ofLp

lemma sineFourierTrialEuclid_def {d M : ℕ} (ω : Fin M → ℝ) (Φ : NeuralNetwork.ANN) (a : ℝ → ℝ)
    (hin : Φ.inDim = 2 * M * d) (hout : Φ.outDim = M) :
    sineFourierTrialEuclid ω Φ a hin hout =
      fun x ↦ sineFourierTrial ω Φ a hin hout x.ofLp := rfl

@[simp, grind =]
lemma sineFourierTrialEuclid_apply {d M : ℕ} (ω : Fin M → ℝ) (Φ : NeuralNetwork.ANN) (a : ℝ → ℝ)
    (hin : Φ.inDim = 2 * M * d) (hout : Φ.outDim = M)
    (x : EuclideanSpace ℝ (Fin d)) :
    sineFourierTrialEuclid ω Φ a hin hout x = sineFourierTrial ω Φ a hin hout x.ofLp := rfl

/-- Inhomogeneous-Dirichlet boundary-lifted trial function `uBar x + sineFourierTrial ω Φ a x`. -/
noncomputable def liftedTrial {d M : ℕ} (uBar : (Fin d → ℝ) → ℝ) (ω : Fin M → ℝ)
    (Φ : NeuralNetwork.ANN) (a : ℝ → ℝ) (hin : Φ.inDim = 2 * M * d) (hout : Φ.outDim = M)
    (x : Fin d → ℝ) : ℝ :=
  uBar x + sineFourierTrial ω Φ a hin hout x

lemma liftedTrial_def {d M : ℕ} (uBar : (Fin d → ℝ) → ℝ) (ω : Fin M → ℝ)
    (Φ : NeuralNetwork.ANN) (a : ℝ → ℝ) (hin : Φ.inDim = 2 * M * d) (hout : Φ.outDim = M) :
    liftedTrial uBar ω Φ a hin hout =
      fun x ↦ uBar x + sineFourierTrial ω Φ a hin hout x := rfl

@[simp, grind =]
lemma liftedTrial_apply {d M : ℕ} (uBar : (Fin d → ℝ) → ℝ) (ω : Fin M → ℝ)
    (Φ : NeuralNetwork.ANN) (a : ℝ → ℝ) (hin : Φ.inDim = 2 * M * d) (hout : Φ.outDim = M)
    (x : Fin d → ℝ) :
    liftedTrial uBar ω Φ a hin hout x = uBar x + sineFourierTrial ω Φ a hin hout x := rfl

/-- Smoothness (`C^∞`) of `strongBCTrial` when `g` is `C^∞` and `a = Real.tanh`. -/
theorem contDiff_strongBCTrial_tanh {d : ℕ} {g : (Fin d → ℝ) → ℝ} (hg : ContDiff ℝ ⊤ g)
    (Φ : NeuralNetwork.ANN) (hin : Φ.inDim = d) (hout : Φ.outDim = 1) :
    ContDiff ℝ ⊤ (strongBCTrial g Φ Real.tanh hin hout) := by
  rw [strongBCTrial_def]
  exact hg.mul ((contDiff_apply ℝ (fun _ : Fin 1 ↦ ℝ) 0).comp
    (ann_realizeAt_tanh_contDiff Φ hin hout))

/-- Smoothness (`C^∞`) of `fourierFeatureTrial` when `g` is `C^∞` and `a = Real.tanh`. -/
theorem contDiff_fourierFeatureTrial_tanh {d M : ℕ} (ω : Fin M → ℝ)
    {g : (Fin d → ℝ) → ℝ} (hg : ContDiff ℝ ⊤ g) (Φ : NeuralNetwork.ANN)
    (hin : Φ.inDim = 2 * M * d) (hout : Φ.outDim = 1) :
    ContDiff ℝ ⊤ (fourierFeatureTrial ω g Φ Real.tanh hin hout) := by
  rw [fourierFeatureTrial_def]
  exact hg.mul ((contDiff_apply ℝ (fun _ : Fin 1 ↦ ℝ) 0).comp
    ((ann_realizeAt_tanh_contDiff Φ hin hout).comp (contDiff_fourierFeatureMap ω)))

/-- Smoothness (`C^∞`) of `sineFourierTrial` when `a = Real.tanh`. -/
theorem contDiff_sineFourierTrial_tanh {d M : ℕ} (ω : Fin M → ℝ) (Φ : NeuralNetwork.ANN)
    (hin : Φ.inDim = 2 * M * d) (hout : Φ.outDim = M) :
    ContDiff ℝ ⊤ (sineFourierTrial ω Φ Real.tanh hin hout) := by
  rw [sineFourierTrial_def]
  refine contDiff_const.mul (ContDiff.sum fun m _ ↦ ?_)
  exact ((contDiff_apply ℝ (fun _ : Fin M ↦ ℝ) m).comp (contDiff_sineFeatureVec ω)).mul
    ((contDiff_apply ℝ (fun _ : Fin M ↦ ℝ) m).comp
      ((ann_realizeAt_tanh_contDiff Φ hin hout).comp (contDiff_fourierFeatureMap ω)))

/-- Smoothness (`C^∞`) of `sineFourierTrialEuclid` when `a = Real.tanh`. -/
theorem contDiff_sineFourierTrialEuclid_tanh {d M : ℕ} (ω : Fin M → ℝ) (Φ : NeuralNetwork.ANN)
    (hin : Φ.inDim = 2 * M * d) (hout : Φ.outDim = M) :
    ContDiff ℝ ⊤ (sineFourierTrialEuclid ω Φ Real.tanh hin hout) := by
  rw [sineFourierTrialEuclid_def]
  exact (contDiff_sineFourierTrial_tanh ω Φ hin hout).comp (PiLp.contDiff_ofLp (p := 2))

/-- Smoothness (`C^∞`) of `liftedTrial` when `uBar` is `C^∞` and `a = Real.tanh`. -/
theorem contDiff_liftedTrial_tanh {d M : ℕ} {uBar : (Fin d → ℝ) → ℝ} (hu : ContDiff ℝ ⊤ uBar)
    (ω : Fin M → ℝ) (Φ : NeuralNetwork.ANN) (hin : Φ.inDim = 2 * M * d) (hout : Φ.outDim = M) :
    ContDiff ℝ ⊤ (liftedTrial uBar ω Φ Real.tanh hin hout) := by
  rw [liftedTrial_def]
  exact hu.add (contDiff_sineFourierTrial_tanh ω Φ hin hout)

/-- `strongBCTrial` vanishes at every point where the boundary factor `g` vanishes. -/
theorem strongBCTrial_eq_zero_of_boundary_zero {d : ℕ} {g : (Fin d → ℝ) → ℝ}
    (Φ : NeuralNetwork.ANN) (a : ℝ → ℝ) (hin : Φ.inDim = d) (hout : Φ.outDim = 1)
    {x : Fin d → ℝ} (hx : g x = 0) :
    strongBCTrial g Φ a hin hout x = 0 := by
  rw [strongBCTrial_apply, hx, zero_mul]

/-- `fourierFeatureTrial` vanishes at every point where the boundary factor `g` vanishes. -/
theorem fourierFeatureTrial_eq_zero_of_boundary_zero {d M : ℕ} (ω : Fin M → ℝ)
    {g : (Fin d → ℝ) → ℝ} (Φ : NeuralNetwork.ANN) (a : ℝ → ℝ)
    (hin : Φ.inDim = 2 * M * d) (hout : Φ.outDim = 1) {x : Fin d → ℝ} (hx : g x = 0) :
    fourierFeatureTrial ω g Φ a hin hout x = 0 := by
  rw [fourierFeatureTrial_apply, hx, zero_mul]

/-- If `sineFeatureVec ω x = 0`, then `liftedTrial uBar ω Φ a hin hout x = uBar x`. -/
theorem liftedTrial_eq_uBar_of_sineFeature_zero {d M : ℕ} (uBar : (Fin d → ℝ) → ℝ)
    (ω : Fin M → ℝ) (Φ : NeuralNetwork.ANN) (a : ℝ → ℝ)
    (hin : Φ.inDim = 2 * M * d) (hout : Φ.outDim = M) {x : Fin d → ℝ}
    (hx : sineFeatureVec ω x = 0) :
    liftedTrial uBar ω Φ a hin hout x = uBar x := by
  rw [liftedTrial_apply, sineFourierTrial_apply, hx]
  simp

/-- Classical 1D polynomial boundary factor `g(x) = x * (ℓ - x)` on `(0, ℓ)`. -/
def intervalBoundaryFactor (ℓ x : ℝ) : ℝ := x * (ℓ - x)

lemma intervalBoundaryFactor_def (ℓ x : ℝ) :
    intervalBoundaryFactor ℓ x = x * (ℓ - x) := rfl

@[simp, grind =]
lemma intervalBoundaryFactor_zero (ℓ : ℝ) : intervalBoundaryFactor ℓ 0 = 0 := by
  simp [intervalBoundaryFactor_def]

@[simp, grind =]
lemma intervalBoundaryFactor_self (ℓ : ℝ) : intervalBoundaryFactor ℓ ℓ = 0 := by
  simp [intervalBoundaryFactor_def]

/-- `intervalBoundaryFactor ℓ` is `C^∞`. -/
theorem contDiff_intervalBoundaryFactor (ℓ : ℝ) :
    ContDiff ℝ ⊤ (intervalBoundaryFactor ℓ) := by
  have hfun : intervalBoundaryFactor ℓ = fun x ↦ x * (ℓ - x) := rfl
  rw [hfun]
  exact contDiff_id.mul (contDiff_const.sub contDiff_id)

/-- Concrete 1D strong-BC vanishing at the endpoints `0` and `ℓ` for `g(x) = x * (ℓ - x)`. -/
theorem strongBCTrial_intervalBoundaryFactor_eq_zero (ℓ : ℝ) (Φ : NeuralNetwork.ANN)
    (a : ℝ → ℝ) (hin : Φ.inDim = 1) (hout : Φ.outDim = 1) {x : Fin 1 → ℝ}
    (hx : x 0 = 0 ∨ x 0 = ℓ) :
    strongBCTrial (fun y ↦ intervalBoundaryFactor ℓ (y 0)) Φ a hin hout x = 0 := by
  refine strongBCTrial_eq_zero_of_boundary_zero Φ a hin hout ?_
  rcases hx with h0 | hℓ
  · simp [h0]
  · simp [hℓ]

/-- Concrete 1D Fourier-feature vanishing at `0` and `ℓ` for `g(x) = x * (ℓ - x)`. -/
theorem fourierFeatureTrial_intervalBoundaryFactor_eq_zero {M : ℕ} (ω : Fin M → ℝ) (ℓ : ℝ)
    (Φ : NeuralNetwork.ANN) (a : ℝ → ℝ) (hin : Φ.inDim = 2 * M * 1) (hout : Φ.outDim = 1)
    {x : Fin 1 → ℝ} (hx : x 0 = 0 ∨ x 0 = ℓ) :
    fourierFeatureTrial ω (fun y ↦ intervalBoundaryFactor ℓ (y 0)) Φ a hin hout x = 0 := by
  refine fourierFeatureTrial_eq_zero_of_boundary_zero ω Φ a hin hout ?_
  rcases hx with h0 | hℓ
  · simp [h0]
  · simp [hℓ]

end TrialFunctions

/-! ### 4. Geometric Wave Numbers, Boundary Vanishing on `(0, ℓ)^d`, and Frequency Amplification -/

section GeometricWaveNumbers

/-- Geometric schedule of `M` wave numbers `ω_m = 2^m * π / ℓ` (`m = 0, ..., M - 1`,
matching `2^{m-1} π / ℓ` for 1-based indices) on `(0, ℓ)^d`. -/
noncomputable def geomWaveNumbers (ℓ : ℝ) (M : ℕ) : Fin M → ℝ :=
  fun m : Fin M ↦ (2 : ℝ) ^ (m : ℕ) * Real.pi / ℓ

lemma geomWaveNumbers_def (ℓ : ℝ) (M : ℕ) :
    geomWaveNumbers ℓ M = fun m : Fin M ↦ (2 : ℝ) ^ (m : ℕ) * Real.pi / ℓ := rfl

@[simp, grind =]
lemma geomWaveNumbers_apply (ℓ : ℝ) (M : ℕ) (m : Fin M) :
    geomWaveNumbers ℓ M m = (2 : ℝ) ^ (m : ℕ) * Real.pi / ℓ := rfl

/-- On `(0, 1)` with `M = 4`, the geometric wave-number schedule is `[π, 2π, 4π, 8π]`. -/
theorem geomWaveNumbers_one_four :
    geomWaveNumbers 1 4 = ![Real.pi, 2 * Real.pi, 4 * Real.pi, 8 * Real.pi] := by
  ext m
  fin_cases m <;> simp [geomWaveNumbers_apply] <;> norm_num

/-- Every coordinate of `sineFeatureVec (geomWaveNumbers ℓ M)` vanishes on the frontier of the
open hypercube `(0, ℓ)^d` when `0 < ℓ`. -/
theorem sineFeatureVec_eq_zero_on_frontier_openBox {d M : ℕ} {ℓ : ℝ} (hℓ : 0 < ℓ)
    {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ frontier (TauCeti.PDE.openBox (fun _ : Fin d ↦ (0 : ℝ)) (fun _ ↦ ℓ) :
      Set (EuclideanSpace ℝ (Fin d)))) :
    sineFeatureVec (geomWaveNumbers ℓ M) x.ofLp = 0 := by
  obtain ⟨j, hj⟩ := TauCeti.PDE.mem_frontier_openBox_exists_eq
    (fun _ : Fin d ↦ (0 : ℝ)) (fun _ ↦ ℓ) hx
  rcases hj with hj0 | hjℓ
  · ext m
    rw [Pi.zero_apply, sineFeatureVec_apply]
    refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
    have hxj : x.ofLp j = 0 := hj0
    simp [hxj]
  · ext m
    rw [Pi.zero_apply, sineFeatureVec_apply]
    refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
    have hxj : x.ofLp j = ℓ := hjℓ
    rw [hxj, geomWaveNumbers_apply, div_mul_cancel₀ _ hℓ.ne',
      show (2 : ℝ) ^ (m : ℕ) = ((2 ^ (m : ℕ) : ℕ) : ℝ) by norm_cast]
    exact Real.sin_nat_mul_pi (2 ^ (m : ℕ))

/-- Strong homogeneous Dirichlet boundary condition on `(0, ℓ)^d` for `sineFourierTrialEuclid`:
with geometric wave numbers `geomWaveNumbers ℓ M` (`0 < ℓ`), the trial function vanishes identically
on `frontier (openBox (fun _ ↦ 0) (fun _ ↦ ℓ))` for any network `Φ` and activation `a`. -/
theorem sineFourierTrialEuclid_eq_zero_on_frontier_openBox {d M : ℕ} {ℓ : ℝ} (hℓ : 0 < ℓ)
    (Φ : NeuralNetwork.ANN) (a : ℝ → ℝ) (hin : Φ.inDim = 2 * M * d) (hout : Φ.outDim = M)
    {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ frontier (TauCeti.PDE.openBox (fun _ : Fin d ↦ (0 : ℝ)) (fun _ ↦ ℓ) :
      Set (EuclideanSpace ℝ (Fin d)))) :
    sineFourierTrialEuclid (geomWaveNumbers ℓ M) Φ a hin hout x = 0 := by
  rw [sineFourierTrialEuclid_apply, sineFourierTrial_apply,
    sineFeatureVec_eq_zero_on_frontier_openBox hℓ hx]
  simp

/-- Boundary interpolation for `liftedTrial` on `(0, ℓ)^d`: with geometric wave numbers
`geomWaveNumbers ℓ M` (`0 < ℓ`), `liftedTrial` recovers the lift `uBar` identically on
`frontier (openBox (fun _ ↦ 0) (fun _ ↦ ℓ))`. -/
theorem liftedTrial_eq_uBar_on_frontier_openBox {d M : ℕ} {ℓ : ℝ} (hℓ : 0 < ℓ)
    (uBar : (Fin d → ℝ) → ℝ) (Φ : NeuralNetwork.ANN) (a : ℝ → ℝ)
    (hin : Φ.inDim = 2 * M * d) (hout : Φ.outDim = M) {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ frontier (TauCeti.PDE.openBox (fun _ : Fin d ↦ (0 : ℝ)) (fun _ ↦ ℓ) :
      Set (EuclideanSpace ℝ (Fin d)))) :
    liftedTrial uBar (geomWaveNumbers ℓ M) Φ a hin hout x.ofLp = uBar x.ofLp :=
  liftedTrial_eq_uBar_of_sineFeature_zero uBar (geomWaveNumbers ℓ M) Φ a hin hout
    (sineFeatureVec_eq_zero_on_frontier_openBox hℓ hx)

/-- Second-derivative amplification for sine modes: `d²/dx² sin(ω x) = -ω² sin(ω x)`. -/
theorem deriv2_sin_mul (ω x : ℝ) :
    deriv (deriv (fun t ↦ Real.sin (ω * t))) x = -(ω ^ 2) * Real.sin (ω * x) := by
  have hd1 : deriv (fun t ↦ Real.sin (ω * t)) = fun t ↦ Real.cos (ω * t) * ω := by
    ext t
    have hmul : HasDerivAt (fun s : ℝ ↦ ω * s) ω t := by
      simpa using (hasDerivAt_id' t).const_mul ω
    exact hmul.sin.deriv
  rw [hd1]
  have hd2 : HasDerivAt (fun t : ℝ ↦ Real.cos (ω * t) * ω) (-(ω ^ 2) * Real.sin (ω * x)) x := by
    have hmul : HasDerivAt (fun s : ℝ ↦ ω * s) ω x := by
      simpa using (hasDerivAt_id' x).const_mul ω
    convert hmul.cos.mul_const ω using 1
    ring
  exact hd2.deriv

/-- Second `iteratedDeriv` amplification for sine modes:
`iteratedDeriv 2 (fun t ↦ sin (ω * t)) x = -ω² sin(ω x)`. -/
theorem iteratedDeriv_two_sin_mul (ω x : ℝ) :
    iteratedDeriv 2 (fun t ↦ Real.sin (ω * t)) x = -(ω ^ 2) * Real.sin (ω * x) := by
  rw [iteratedDeriv_succ', iteratedDeriv_one]
  exact deriv2_sin_mul ω x

end GeometricWaveNumbers

/-! ### 5. Concrete Non-Vacuity Witnesses -/

section NonVacuityWitnesses

private lemma tanh_pos_of_pos {y : ℝ} (hy : 0 < y) : 0 < Real.tanh y := by
  rw [Real.tanh_eq_sinh_div_cosh]
  exact div_pos (Real.sinh_pos_iff.mpr hy) (Real.cosh_pos y)

private lemma affineLayer_ofParams_eval_pos {m n : ℕ} (θ : Fin (n * (m + 1)) → ℝ)
    (hθ : ∀ p, 0 < θ p) {x : Fin m → ℝ} (hx : ∀ j, 0 ≤ x j) (i : Fin n) :
    0 < (NeuralNetwork.AffineLayer.ofParams θ).eval x i := by
  rw [NeuralNetwork.AffineLayer.eval_apply, Matrix.mulVec, dotProduct]
  have hsum : 0 ≤ ∑ j : Fin m, (NeuralNetwork.AffineLayer.ofParams θ).weight i j * x j :=
    Finset.sum_nonneg fun j _ ↦ mul_nonneg (by
      rw [NeuralNetwork.AffineLayer.weight_ofParams]
      exact (hθ _).le) (hx j)
  have hbias : 0 < (NeuralNetwork.AffineLayer.ofParams θ).bias i := by
    rw [NeuralNetwork.AffineLayer.bias_ofParams]
    exact hθ _
  linarith

private lemma ofParams_single_eq {m n : ℕ} (L₀ : NeuralNetwork.AffineLayer m n)
    (θ : Fin (NeuralNetwork.ANNChain.single L₀).paramCount → ℝ) :
    (NeuralNetwork.ANNChain.single L₀).ofParams θ =
      NeuralNetwork.ANNChain.single (NeuralNetwork.AffineLayer.ofParams
        fun p ↦ θ (p.cast (NeuralNetwork.ANNChain.paramCount_single L₀).symm)) := rfl

private lemma ofParams_cons_eq {m k n : ℕ} (head₀ : NeuralNetwork.AffineLayer m k)
    (tail₀ : NeuralNetwork.ANNChain k n)
    (θ : Fin (NeuralNetwork.ANNChain.cons head₀ tail₀).paramCount → ℝ) :
    (NeuralNetwork.ANNChain.cons head₀ tail₀).ofParams θ =
      NeuralNetwork.ANNChain.cons
        (NeuralNetwork.AffineLayer.ofParams
          fun p ↦ θ ((Fin.castAdd tail₀.paramCount p).cast
            (NeuralNetwork.ANNChain.paramCount_cons head₀ tail₀).symm))
        (tail₀.ofParams
          fun q ↦ θ ((Fin.natAdd (k * (m + 1)) q).cast
            (NeuralNetwork.ANNChain.paramCount_cons head₀ tail₀).symm)) := rfl

private lemma annChain_ofParams_realize_tanh_pos {m n : ℕ} (c₀ : NeuralNetwork.ANNChain m n)
    (θ : Fin c₀.paramCount → ℝ) (hθ : ∀ p, 0 < θ p) {x : Fin m → ℝ} (hx : ∀ j, 0 ≤ x j)
    (i : Fin n) :
    0 < (c₀.ofParams θ).realize Real.tanh x i := by
  induction c₀ with
  | single L₀ =>
    rw [ofParams_single_eq, NeuralNetwork.ANNChain.realize_single]
    exact affineLayer_ofParams_eval_pos _ (fun p ↦ hθ _) hx i
  | @cons m k n head₀ tail₀ ih =>
    rw [ofParams_cons_eq, NeuralNetwork.ANNChain.realize_cons]
    refine ih _ (fun q ↦ hθ _) (fun j ↦ ?_) i
    rw [NeuralNetwork.multidimAct_apply]
    exact (tanh_pos_of_pos (affineLayer_ofParams_eval_pos _ (fun p ↦ hθ _) hx j)).le

private lemma fnnOfParams_realizeAt_tanh_pos (N0 : ℕ) (hidden : List ℕ) (Nout : ℕ)
    (θ : Fin (hiddenWidthsParamCount N0 hidden Nout) → ℝ) (hθ : ∀ p, 0 < θ p)
    {x : Fin N0 → ℝ} (hx : ∀ j, 0 ≤ x j) (i : Fin Nout) :
    0 < (fnnOfParams N0 hidden Nout θ).realizeAt Real.tanh
      (inDim_fnnOfParams N0 hidden Nout θ) (outDim_fnnOfParams N0 hidden Nout θ) x i := by
  have heq : (fnnOfParams N0 hidden Nout θ).realizeAt Real.tanh
      (inDim_fnnOfParams N0 hidden Nout θ) (outDim_fnnOfParams N0 hidden Nout θ) x i =
      ((fnnTemplateChain N0 hidden Nout).ofParams
        fun p ↦ θ (p.cast (paramCount_fnnTemplateChain N0 hidden Nout))).realize
        Real.tanh x i := rfl
  rw [heq]
  exact annChain_ofParams_realize_tanh_pos (fnnTemplateChain N0 hidden Nout) _ (fun p ↦ hθ _) hx i

private lemma sineFourierTrialEuclid_fnnOfParams_pos_of_mem_Ioo {d M : ℕ} (hM : 0 < M)
    (hidden : List ℕ) (θ : Fin (hiddenWidthsParamCount (2 * M * d) hidden M) → ℝ)
    (hθ : ∀ p, 0 < θ p) (x : EuclideanSpace ℝ (Fin d))
    (hx0 : ∀ j : Fin d, 0 < x j)
    (hxpi : ∀ (m : Fin M) (j : Fin d), (2 : ℝ) ^ (m : ℕ) * Real.pi * x j < Real.pi / 2) :
    0 < sineFourierTrialEuclid (geomWaveNumbers 1 M)
      (fnnOfParams (2 * M * d) hidden M θ) Real.tanh
      (inDim_fnnOfParams _ _ _ _) (outDim_fnnOfParams _ _ _ _) x := by
  have harg_pos : ∀ (m : Fin M) (j : Fin d), 0 < geomWaveNumbers 1 M m * x.ofLp j := fun m j ↦ by
    rw [geomWaveNumbers_apply, div_one]
    exact mul_pos (mul_pos (pow_pos two_pos _) Real.pi_pos) (hx0 j)
  have harg_lt : ∀ (m : Fin M) (j : Fin d), geomWaveNumbers 1 M m * x.ofLp j < Real.pi / 2 :=
    fun m j ↦ by
      rw [geomWaveNumbers_apply, div_one]
      exact hxpi m j
  have hf_nonneg : ∀ p : Fin (2 * M * d),
      0 ≤ fourierFeatureMap (geomWaveNumbers 1 M) x.ofLp p := fun p ↦ by
    rw [fourierFeatureMap_def]
    dsimp only
    set jk := finProdFinEquiv.symm (p.cast (Nat.mul_comm (2 * M) d))
    by_cases hk : (jk.2 : ℕ) < M
    · rw [fourierFeature1D_apply_lt _ _ hk]
      exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [harg_pos ⟨jk.2, hk⟩ jk.1, Real.pi_pos],
        harg_lt ⟨jk.2, hk⟩ jk.1⟩).le
    · rw [fourierFeature1D_apply_ge _ _ (not_lt.mp hk)]
      exact (Real.sin_pos_of_pos_of_lt_pi (harg_pos ⟨(jk.2 : ℕ) - M, by omega⟩ jk.1)
        (by linarith [harg_lt ⟨(jk.2 : ℕ) - M, by omega⟩ jk.1, Real.pi_pos])).le
  have hsine_pos : ∀ m : Fin M, 0 < sineFeatureVec (geomWaveNumbers 1 M) x.ofLp m := fun m ↦ by
    rw [sineFeatureVec_apply]
    refine Finset.prod_pos fun j _ ↦ Real.sin_pos_of_pos_of_lt_pi (harg_pos m j)
      (by linarith [harg_lt m j, Real.pi_pos])
  have hterm_pos : ∀ m : Fin M,
      0 < sineFeatureVec (geomWaveNumbers 1 M) x.ofLp m *
        (fnnOfParams (2 * M * d) hidden M θ).realizeAt Real.tanh
          (inDim_fnnOfParams _ _ _ _) (outDim_fnnOfParams _ _ _ _)
          (fourierFeatureMap (geomWaveNumbers 1 M) x.ofLp) m := fun m ↦
    mul_pos (hsine_pos m)
      (fnnOfParams_realizeAt_tanh_pos (2 * M * d) hidden M θ hθ hf_nonneg m)
  rw [sineFourierTrialEuclid_apply, sineFourierTrial_apply]
  have : Nonempty (Fin M) := ⟨⟨0, hM⟩⟩
  refine mul_pos (inv_pos.mpr (Nat.cast_pos.mpr hM)) ?_
  exact Finset.sum_pos (fun m _ ↦ hterm_pos m) Finset.univ_nonempty

/-- Non-constant positive parameter vector of length `134` for the 1D high-frequency network
architecture (`d = 1`, `M = 4`, hidden `[10]`) from Example 3. -/
def exampleHFParams : Fin 134 → ℝ :=
  fun p ↦ if p.val % 2 = 0 then 1 else 2

/-- Concrete 1D high-frequency sine-Fourier network (`inDim = 8`, `hidden = [10]`, `outDim = 4`,
`paramCount = 134`). -/
def exampleHFNet : NeuralNetwork.ANN :=
  fnnOfParams 8 [10] 4 fun p ↦ exampleHFParams (p.cast (by simp))

/-- Non-vacuity witness for the 1D high-frequency sine-Fourier architecture (`d = 1`, `M = 4`,
`hidden = [10]`): `exampleHFNet` has `paramCount = 134`, yields a `C^∞` trial function on
`(0, 1)`, is strictly nonzero at the interior point `1 / 32`, and vanishes on `frontier (0, 1)`. -/
theorem exampleHFNet_spec :
    exampleHFNet.inDim = 8 ∧
    exampleHFNet.outDim = 4 ∧
    exampleHFNet.hiddenLength = 1 ∧
    exampleHFNet.dims = [8, 10, 4] ∧
    exampleHFNet.paramCount = 134 ∧
    ContDiff ℝ ⊤
      (sineFourierTrialEuclid (d := 1) (geomWaveNumbers 1 4) exampleHFNet Real.tanh rfl rfl) ∧
    (∃ x₀ ∈ (TauCeti.PDE.openBox (fun _ : Fin 1 ↦ (0 : ℝ)) (fun _ ↦ 1) :
        Set (EuclideanSpace ℝ (Fin 1))),
      sineFourierTrialEuclid (geomWaveNumbers 1 4) exampleHFNet Real.tanh rfl rfl x₀ ≠ 0) ∧
    (∀ x ∈ frontier (TauCeti.PDE.openBox (fun _ : Fin 1 ↦ (0 : ℝ)) (fun _ ↦ 1) :
        Set (EuclideanSpace ℝ (Fin 1))),
      sineFourierTrialEuclid (geomWaveNumbers 1 4) exampleHFNet Real.tanh rfl rfl x = 0) := by
  have hparam : exampleHFNet.paramCount = 134 :=
    (paramCount_fnnOfParams 8 [10] 4 _).trans (by norm_num)
  have hx₀ : WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 / 32 : ℝ)) ∈
      (TauCeti.PDE.openBox (fun _ : Fin 1 ↦ (0 : ℝ)) (fun _ ↦ 1) :
        Set (EuclideanSpace ℝ (Fin 1))) := by
    rw [SetLike.mem_coe, TauCeti.PDE.mem_openBox_iff]
    exact fun _ ↦ by norm_num
  refine ⟨rfl, rfl, hiddenLength_fnnOfParams 8 [10] 4 _, dims_fnnOfParams 8 [10] 4 _, hparam,
    contDiff_sineFourierTrialEuclid_tanh (geomWaveNumbers 1 4) exampleHFNet rfl rfl,
    ⟨WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 / 32 : ℝ)), hx₀, ?_⟩,
    fun x hx ↦ sineFourierTrialEuclid_eq_zero_on_frontier_openBox one_pos exampleHFNet Real.tanh
      rfl rfl hx⟩
  have hθ : ∀ p : Fin (hiddenWidthsParamCount 8 [10] 4),
      0 < exampleHFParams (p.cast (by simp)) := fun p ↦ by
    dsimp only [exampleHFParams]; split_ifs <;> norm_num
  exact (sineFourierTrialEuclid_fnnOfParams_pos_of_mem_Ioo (d := 1) (M := 4) (by decide) [10]
    (fun p ↦ exampleHFParams (p.cast (by simp))) hθ
    (WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 / 32 : ℝ))) (fun _ ↦ by norm_num) (fun m _ ↦ by
      have hm : (2 : ℝ) ^ (m : ℕ) ≤ 8 := by fin_cases m <;> norm_num
      change (2 : ℝ) ^ (m : ℕ) * Real.pi * (1 / 32 : ℝ) < Real.pi / 2
      nlinarith [Real.pi_pos])).ne'

/-- Non-constant positive parameter vector of length `743` for the 2D Poisson network
architecture (`d = 2`, `M = 3`, hidden `[20, 20]`) from Section 5.4. -/
def examplePoisson2DParams : Fin 743 → ℝ :=
  fun p ↦ if p.val % 2 = 0 then 1 else 2

/-- Concrete 2D Poisson sine-Fourier network (`inDim = 12`, `hidden = [20, 20]`, `outDim = 3`,
`paramCount = 743`). -/
def examplePoisson2DNet : NeuralNetwork.ANN :=
  fnnOfParams 12 [20, 20] 3 fun p ↦ examplePoisson2DParams (p.cast (by simp))

/-- Non-vacuity witness for the 2D Poisson sine-Fourier architecture (`d = 2`, `M = 3`,
`hidden = [20, 20]`): `examplePoisson2DNet` has `paramCount = 743`, yields a `C^∞` trial function
on `(0, 1)²`, is strictly nonzero at the interior point `(1 / 16, 1 / 16)`, and vanishes on
`frontier (0, 1)²`. -/
theorem examplePoisson2DNet_spec :
    examplePoisson2DNet.inDim = 12 ∧
    examplePoisson2DNet.outDim = 3 ∧
    examplePoisson2DNet.hiddenLength = 2 ∧
    examplePoisson2DNet.dims = [12, 20, 20, 3] ∧
    examplePoisson2DNet.paramCount = 743 ∧
    ContDiff ℝ ⊤
      (sineFourierTrialEuclid (d := 2) (geomWaveNumbers 1 3) examplePoisson2DNet
        Real.tanh rfl rfl) ∧
    (∃ x₀ ∈ (TauCeti.PDE.openBox (fun _ : Fin 2 ↦ (0 : ℝ)) (fun _ ↦ 1) :
        Set (EuclideanSpace ℝ (Fin 2))),
      sineFourierTrialEuclid (geomWaveNumbers 1 3) examplePoisson2DNet Real.tanh rfl rfl x₀ ≠ 0) ∧
    (∀ x ∈ frontier (TauCeti.PDE.openBox (fun _ : Fin 2 ↦ (0 : ℝ)) (fun _ ↦ 1) :
        Set (EuclideanSpace ℝ (Fin 2))),
      sineFourierTrialEuclid (geomWaveNumbers 1 3) examplePoisson2DNet Real.tanh
        rfl rfl x = 0) := by
  have hparam : examplePoisson2DNet.paramCount = 743 :=
    (paramCount_fnnOfParams 12 [20, 20] 3 _).trans (by norm_num)
  have hx₀ : WithLp.toLp 2 (fun _ : Fin 2 ↦ (1 / 16 : ℝ)) ∈
      (TauCeti.PDE.openBox (fun _ : Fin 2 ↦ (0 : ℝ)) (fun _ ↦ 1) :
        Set (EuclideanSpace ℝ (Fin 2))) := by
    rw [SetLike.mem_coe, TauCeti.PDE.mem_openBox_iff]
    exact fun _ ↦ by norm_num
  refine ⟨rfl, rfl, hiddenLength_fnnOfParams 12 [20, 20] 3 _,
    dims_fnnOfParams 12 [20, 20] 3 _, hparam,
    contDiff_sineFourierTrialEuclid_tanh (geomWaveNumbers 1 3) examplePoisson2DNet rfl rfl,
    ⟨WithLp.toLp 2 (fun _ : Fin 2 ↦ (1 / 16 : ℝ)), hx₀, ?_⟩,
    fun x hx ↦ sineFourierTrialEuclid_eq_zero_on_frontier_openBox one_pos examplePoisson2DNet
      Real.tanh rfl rfl hx⟩
  have hθ : ∀ p : Fin (hiddenWidthsParamCount 12 [20, 20] 3),
      0 < examplePoisson2DParams (p.cast (by simp)) := fun p ↦ by
    dsimp only [examplePoisson2DParams]; split_ifs <;> norm_num
  exact (sineFourierTrialEuclid_fnnOfParams_pos_of_mem_Ioo (d := 2) (M := 3) (by decide) [20, 20]
    (fun p ↦ examplePoisson2DParams (p.cast (by simp))) hθ
    (WithLp.toLp 2 (fun _ : Fin 2 ↦ (1 / 16 : ℝ))) (fun _ ↦ by norm_num) (fun m _ ↦ by
      have hm : (2 : ℝ) ^ (m : ℕ) ≤ 4 := by fin_cases m <;> norm_num
      change (2 : ℝ) ^ (m : ℕ) * Real.pi * (1 / 16 : ℝ) < Real.pi / 2
      nlinarith [Real.pi_pos])).ne'

end NonVacuityWitnesses

end Papers.arxiv_2308_11503
