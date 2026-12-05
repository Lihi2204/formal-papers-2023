module

/- Source paper attribution (adapted work):
   Title: Function Approximation with Randomly Initialized Neural Networks for Approximate
          Model Reference Adaptive Control
   Creators: Tyler Lekang, Andrew Lamperski
   Source: arXiv:2303.16251 (v1, 2023-03-28), https://arxiv.org/abs/2303.16251
   Copyright: Copyright © 2023 Tyler Lekang, Andrew Lamperski
   License: Creative Commons Attribution 4.0 International (CC BY 4.0),
            https://creativecommons.org/licenses/by/4.0/
            (https://creativecommons.org/licenses/by/4.0/legalcode)
   Warranty disclaimer: Adapted and provided without warranties (CC BY 4.0 Section 5).
   Modifications: AI-generated Lean 4 formalization adapted from the source preprint.
   Non-endorsement: No endorsement by the original authors or copyright holders is implied.
   See README.md. -/

public import PaperLib.Analysis.Approximation.BarronRidge
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Probability.ConditionalProbability

/-!
# Function Approximation Background, Activations, and Integral Representations

Formalizes the Euclidean vector conventions, uniform $L^2(\mathcal{B}, \bar\mu_{\mathcal{B}})$
geometry, affine shifts, single-hidden-layer neural network approximations, activation-function
growth assumptions, and continuous parameter-space integral representations for
`arXiv:2303.16251v1`.

## Main declarations

* Augmented inputs and parameter vectors:
  `Papers.arxiv_2303_16251.augInput`, `Papers.arxiv_2303_16251.norm_augInput_sq`,
  `Papers.arxiv_2303_16251.norm_augInput_eq_sqrt`,
  `Papers.arxiv_2303_16251.one_le_norm_augInput`, `Papers.arxiv_2303_16251.norm_sub_augInput`,
  `Papers.arxiv_2303_16251.paramVec`, `Papers.arxiv_2303_16251.paramWeight`,
  `Papers.arxiv_2303_16251.paramBias`, `Papers.arxiv_2303_16251.inner_paramVec_augInput`,
  `Papers.arxiv_2303_16251.inner_augInput_eq`, `Papers.arxiv_2303_16251.inner_augInput_sub`,
  `Papers.arxiv_2303_16251.IsAdmissibleParamSet`.
* Uniform probability measure and $L^2(\mathcal{B}, \bar\mu_{\mathcal{B}})$ seminorm:
  `Papers.arxiv_2303_16251.uniformProb`,
  `Papers.arxiv_2303_16251.isProbabilityMeasure_uniformProb`,
  `Papers.arxiv_2303_16251.l2UnifNorm`, `Papers.arxiv_2303_16251.norm_toLp_eq_l2UnifNorm`,
  `Papers.arxiv_2303_16251.l2UnifNorm_eq_eLpNorm_toReal`,
  `Papers.arxiv_2303_16251.l2UnifNorm_le_of_abs_le`,
  `Papers.arxiv_2303_16251.l2UnifNorm_add_le`, `Papers.arxiv_2303_16251.l2UnifNorm_sub_le`,
  `Papers.arxiv_2303_16251.l2UnifNorm_sum_le`, `Papers.arxiv_2303_16251.abs_l2UnifNorm_sub_le`.
* Affine shifts, single-hidden-layer networks, activation assumptions, and integral representations:
  `Papers.arxiv_2303_16251.affineShift`, `Papers.arxiv_2303_16251.abs_affineShift_sub_le`,
  `Papers.arxiv_2303_16251.neuronBasis`, `Papers.arxiv_2303_16251.baseApprox`,
  `Papers.arxiv_2303_16251.feasibleInputSet`, `Papers.arxiv_2303_16251.IsNonlinearAct`,
  `Papers.arxiv_2303_16251.IsBoundedOscOn`, `Papers.arxiv_2303_16251.IsLipschitzActOn`,
  `Papers.arxiv_2303_16251.shiftedAct`, `Papers.arxiv_2303_16251.scaledStep`,
  `Papers.arxiv_2303_16251.isBoundedOscOn_scaledStep`,
  `Papers.arxiv_2303_16251.ae_continuousAt_scaledStep`,
  `Papers.arxiv_2303_16251.isNonlinearAct_scaledStep`,
  `Papers.arxiv_2303_16251.relu_eq_ite`, `Papers.arxiv_2303_16251.isLipschitzActOn_relu`,
  `Papers.arxiv_2303_16251.isNonlinearAct_relu`, `Papers.arxiv_2303_16251.integralRep`,
  `Papers.arxiv_2303_16251.integrableOn_abs_coeff_of_isBounded`.

## Source correspondence

* `\label{sec:notation}` (`absIntroNotation.tex:132–137`) and `\label{sec:apx:background}`
  (`background.tex:21–59`): `augInput`, `paramVec`, `paramWeight`, `paramBias`,
  `IsAdmissibleParamSet`, `uniformProb`, `l2UnifNorm`, `affineShift` (`\label{eq:apx:fshift}` in
  `application.tex:50–64` via `abs_affineShift_sub_le`), `neuronBasis`, `baseApprox`
  (`\label{eq:apx:genApx}`, `\label{eq:apx:normBound}`, `\label{eq:apx:baseApx}`,
  `\label{eq:apx:rndApx}`).
* `\label{sigAsmpt}` (`background.tex:125–156`): `feasibleInputSet`, `IsNonlinearAct`,
  `IsBoundedOscOn`, `IsLipschitzActOn`, `shiftedAct`, `scaledStep` (`\label{eq:pe:step}`,
  `isBoundedOscOn_scaledStep`, `ae_continuousAt_scaledStep`, `isNonlinearAct_scaledStep`),
  `relu_eq_ite`, `measurable_relu`, `isLipschitzActOn_relu`, `isNonlinearAct_relu`
  (`\label{eq:pe:ReLU}`).
* `\label{eq:apx:revTri}` (`appendix.tex:49–62`): `abs_l2UnifNorm_sub_le`.
* `\label{eq:apx:intRep}` (`mollified.tex:8–33`): `integralRep`,
  `integrableOn_abs_coeff_of_isBounded`.

-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal InnerProductSpace

namespace Papers.arxiv_2303_16251

/-! ### 1. Augmented Inputs and Parameter Vectors -/

section AugmentedVectors

/-- Augmented Euclidean input vector `X = [x_1, ..., x_n, 1]ᵀ` in `EuclideanSpace ℝ (Fin (n + 1))`
associated with `x : EuclideanSpace ℝ (Fin n)`. -/
def augInput {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin (n + 1)) :=
  WithLp.toLp 2 (Fin.snoc (α := fun _ ↦ ℝ) x.ofLp 1)
theorem augInput_def {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    augInput x = WithLp.toLp 2 (Fin.snoc (α := fun _ ↦ ℝ) x.ofLp 1) := by rfl

@[simp, grind =] theorem augInput_castSucc {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    augInput x i.castSucc = x i := by simp [augInput_def]
@[simp, grind =] theorem augInput_last {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    augInput x (Fin.last n) = 1 := by simp [augInput_def]

theorem augInput_zero_apply {n : ℕ} (j : Fin (n + 1)) :
    augInput (0 : EuclideanSpace ℝ (Fin n)) j = if j = Fin.last n then 1 else 0 :=
  Fin.lastCases (by simp) (fun _ ↦ by simp [Fin.castSucc_ne_last]) j

/-- Squared Euclidean norm of an augmented input vector: `‖augInput x‖ ^ 2 = ‖x‖ ^ 2 + 1`. -/
theorem norm_augInput_sq {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    ‖augInput x‖ ^ 2 = ‖x‖ ^ 2 + 1 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_castSucc]; simp

/-- Euclidean norm of an augmented input vector: `‖augInput x‖ = √(‖x‖ ^ 2 + 1)`. -/
theorem norm_augInput_eq_sqrt {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    ‖augInput x‖ = Real.sqrt (‖x‖ ^ 2 + 1) := by
  rw [← Real.sqrt_sq (norm_nonneg (augInput x)), norm_augInput_sq]

/-- Every augmented input vector has Euclidean norm at least `1`. -/
theorem one_le_norm_augInput {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) : 1 ≤ ‖augInput x‖ := by
  rw [norm_augInput_eq_sqrt]; exact Real.le_sqrt_of_sq_le (by linarith [sq_nonneg ‖x‖])

/-- Every augmented input vector has strictly positive Euclidean norm. -/
theorem norm_augInput_pos {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) : 0 < ‖augInput x‖ :=
  lt_of_lt_of_le zero_lt_one (one_le_norm_augInput x)

/-- Every augmented input vector is nonzero. -/
theorem augInput_ne_zero {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) : augInput x ≠ 0 :=
  norm_ne_zero_iff.mp (norm_augInput_pos x).ne'

/-- Augmenting inputs preserves pairwise Euclidean distances:
`‖augInput x - augInput y‖ = ‖x - y‖`. -/
theorem norm_sub_augInput {n : ℕ} (x y : EuclideanSpace ℝ (Fin n)) :
    ‖augInput x - augInput y‖ = ‖x - y‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_castSucc]; simp

/-- `augInput` is continuous on `EuclideanSpace ℝ (Fin n)`. -/
@[fun_prop] theorem continuous_augInput {n : ℕ} : Continuous (@augInput n) :=
  (Isometry.of_dist_eq fun x y ↦ by simp [dist_eq_norm, norm_sub_augInput]).continuous

/-- `augInput` is measurable on `EuclideanSpace ℝ (Fin n)`. -/
@[fun_prop] theorem measurable_augInput {n : ℕ} : Measurable (@augInput n) :=
  continuous_augInput.measurable

/-- Concatenates a weight vector `w : EuclideanSpace ℝ (Fin n)` and scalar bias `b : ℝ` into a
parameter vector `γ = [wᵀ, b]ᵀ` in `EuclideanSpace ℝ (Fin (n + 1))`. -/
def paramVec {n : ℕ} (w : EuclideanSpace ℝ (Fin n)) (b : ℝ) : EuclideanSpace ℝ (Fin (n + 1)) :=
  WithLp.toLp 2 (Fin.snoc (α := fun _ ↦ ℝ) w.ofLp b)
theorem paramVec_def {n : ℕ} (w : EuclideanSpace ℝ (Fin n)) (b : ℝ) :
    paramVec w b = WithLp.toLp 2 (Fin.snoc (α := fun _ ↦ ℝ) w.ofLp b) := by rfl

/-- Extracts the weight vector `w : EuclideanSpace ℝ (Fin n)` from a parameter vector
`γ : EuclideanSpace ℝ (Fin (n + 1))`. -/
def paramWeight {n : ℕ} (γ : EuclideanSpace ℝ (Fin (n + 1))) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (Fin.init γ.ofLp)
theorem paramWeight_def {n : ℕ} (γ : EuclideanSpace ℝ (Fin (n + 1))) :
    paramWeight γ = WithLp.toLp 2 (Fin.init γ.ofLp) := by rfl

/-- Extracts the scalar bias term `b : ℝ` from a parameter vector
`γ : EuclideanSpace ℝ (Fin (n + 1))`. -/
def paramBias {n : ℕ} (γ : EuclideanSpace ℝ (Fin (n + 1))) : ℝ := γ (Fin.last n)
theorem paramBias_def {n : ℕ} (γ : EuclideanSpace ℝ (Fin (n + 1))) :
    paramBias γ = γ (Fin.last n) := by rfl

@[simp, grind =] theorem paramVec_castSucc {n : ℕ} (w : EuclideanSpace ℝ (Fin n)) (b : ℝ)
    (i : Fin n) : paramVec w b i.castSucc = w i := by simp [paramVec_def]
@[simp, grind =] theorem paramVec_last {n : ℕ} (w : EuclideanSpace ℝ (Fin n)) (b : ℝ) :
    paramVec w b (Fin.last n) = b := by simp [paramVec_def]
@[simp, grind =] theorem paramWeight_apply {n : ℕ} (γ : EuclideanSpace ℝ (Fin (n + 1)))
    (i : Fin n) : paramWeight γ i = γ i.castSucc := by rfl
@[simp, grind =] theorem paramWeight_paramVec {n : ℕ} (w : EuclideanSpace ℝ (Fin n)) (b : ℝ) :
    paramWeight (paramVec w b) = w := by ext i; simp
@[simp, grind =] theorem paramBias_paramVec {n : ℕ} (w : EuclideanSpace ℝ (Fin n)) (b : ℝ) :
    paramBias (paramVec w b) = b := paramVec_last w b
@[simp, grind =] theorem paramVec_paramWeight_paramBias {n : ℕ}
    (γ : EuclideanSpace ℝ (Fin (n + 1))) : paramVec (paramWeight γ) (paramBias γ) = γ := by
  ext j; exact Fin.lastCases (by simp [paramBias_def]) (fun _ ↦ by simp) j

/-- Inner product of `paramVec w b` with `augInput x` equals `⟪w, x⟫_ℝ + b`. -/
@[simp, grind =] theorem inner_paramVec_augInput {n : ℕ} (w : EuclideanSpace ℝ (Fin n)) (b : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ⟪paramVec w b, augInput x⟫_ℝ = ⟪w, x⟫_ℝ + b := by
  rw [PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_castSucc]; simp

/-- Inner product of any parameter vector `γ` with `augInput x` decomposes into
`⟪paramWeight γ, x⟫_ℝ + paramBias γ`. -/
theorem inner_augInput_eq {n : ℕ} (γ : EuclideanSpace ℝ (Fin (n + 1)))
    (x : EuclideanSpace ℝ (Fin n)) : ⟪γ, augInput x⟫_ℝ = ⟪paramWeight γ, x⟫_ℝ + paramBias γ := by
  conv_lhs => rw [← paramVec_paramWeight_paramBias γ]
  exact inner_paramVec_augInput (paramWeight γ) (paramBias γ) x

/-- Difference of neuron pre-activations cancels the bias term:
`⟪γ, augInput x⟫_ℝ - ⟪γ, augInput y⟫_ℝ = ⟪paramWeight γ, x - y⟫_ℝ`. -/
theorem inner_augInput_sub {n : ℕ} (γ : EuclideanSpace ℝ (Fin (n + 1)))
    (x y : EuclideanSpace ℝ (Fin n)) :
    ⟪γ, augInput x⟫_ℝ - ⟪γ, augInput y⟫_ℝ = ⟪paramWeight γ, x - y⟫_ℝ := by
  rw [inner_augInput_eq, inner_augInput_eq, inner_sub_right]; ring

/-- Evaluating `⟪γ, augInput 0⟫_ℝ` yields `paramBias γ`. -/
@[simp, grind =] theorem inner_augInput_zero {n : ℕ} (γ : EuclideanSpace ℝ (Fin (n + 1))) :
    ⟪γ, augInput 0⟫_ℝ = paramBias γ := by
  rw [inner_augInput_eq, inner_zero_right, zero_add]

/-- Squared Euclidean norm decomposition of a parameter vector into weight and bias components. -/
theorem norm_paramWeight_sq_add_paramBias_sq {n : ℕ} (γ : EuclideanSpace ℝ (Fin (n + 1))) :
    ‖paramWeight γ‖ ^ 2 + (paramBias γ) ^ 2 = ‖γ‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_castSucc]
  simp [paramBias_def, Real.norm_eq_abs, sq_abs]

/-- The Euclidean norm of `paramWeight γ` is bounded by `‖γ‖`. -/
theorem norm_paramWeight_le {n : ℕ} (γ : EuclideanSpace ℝ (Fin (n + 1))) :
    ‖paramWeight γ‖ ≤ ‖γ‖ :=
  le_of_sq_le_sq (by linarith [norm_paramWeight_sq_add_paramBias_sq γ, sq_nonneg (paramBias γ)])
    (norm_nonneg γ)

/-- The magnitude of `paramBias γ` is bounded by `‖γ‖`. -/
theorem abs_paramBias_le {n : ℕ} (γ : EuclideanSpace ℝ (Fin (n + 1))) :
    |paramBias γ| ≤ ‖γ‖ := by
  refine le_of_sq_le_sq ?_ (norm_nonneg γ)
  rw [sq_abs]; linarith [norm_paramWeight_sq_add_paramBias_sq γ, sq_nonneg ‖paramWeight γ‖]

/-- Admissible parameter set `Υ ⊆ (ℝⁿ \ {0}) × ℝ`: `Υ` is metrically bounded and every parameter
vector `γ ∈ Υ` has nonzero weight vector `paramWeight γ ≠ 0`. -/
def IsAdmissibleParamSet {n : ℕ} (Υ : Set (EuclideanSpace ℝ (Fin (n + 1)))) : Prop :=
  Bornology.IsBounded Υ ∧ ∀ γ ∈ Υ, paramWeight γ ≠ 0
theorem isAdmissibleParamSet_def {n : ℕ} (Υ : Set (EuclideanSpace ℝ (Fin (n + 1)))) :
    IsAdmissibleParamSet Υ = (Bornology.IsBounded Υ ∧ ∀ γ ∈ Υ, paramWeight γ ≠ 0) := by rfl
@[simp, grind =] theorem isAdmissibleParamSet_iff {n : ℕ}
    {Υ : Set (EuclideanSpace ℝ (Fin (n + 1)))} :
    IsAdmissibleParamSet Υ ↔ Bornology.IsBounded Υ ∧ ∀ γ ∈ Υ, paramWeight γ ≠ 0 := Iff.rfl

end AugmentedVectors

/-! ### 2. Uniform Probability Measure and `L²(B, μ̄_B)` Seminorm -/

section UniformL2

/-- Uniform probability measure `μ̄_B` on `B : Set (EuclideanSpace ℝ (Fin n))`, defined as Lebesgue
measure `volume` conditioned on `B`. -/
def uniformProb {n : ℕ} (B : Set (EuclideanSpace ℝ (Fin n))) :
    Measure (EuclideanSpace ℝ (Fin n)) := ProbabilityTheory.cond volume B
theorem uniformProb_def {n : ℕ} (B : Set (EuclideanSpace ℝ (Fin n))) :
    uniformProb B = ProbabilityTheory.cond volume B := by rfl

/-- `uniformProb B` is always either the zero measure or a probability measure (and hence always
finite and `σ`-finite). -/
instance instIsZeroOrProbabilityMeasureUniformProb {n : ℕ}
    (B : Set (EuclideanSpace ℝ (Fin n))) : IsZeroOrProbabilityMeasure (uniformProb B) := by
  rw [uniformProb_def]; infer_instance

/-- When `B` has nonzero, finite Lebesgue volume, `uniformProb B` is a probability measure. -/
theorem isProbabilityMeasure_uniformProb {n : ℕ} {B : Set (EuclideanSpace ℝ (Fin n))}
    (h0 : volume B ≠ 0) (htop : volume B ≠ ⊤) : IsProbabilityMeasure (uniformProb B) := by
  rw [uniformProb_def]; exact ProbabilityTheory.cond_isProbabilityMeasure_of_finite h0 htop

/-- Integral of a constant under `uniformProb B` when `0 < volume B < ⊤`. -/
theorem integral_uniformProb_const {n : ℕ} {B : Set (EuclideanSpace ℝ (Fin n))}
    (h0 : volume B ≠ 0) (htop : volume B ≠ ⊤) (c : ℝ) :
    ∫ _ : EuclideanSpace ℝ (Fin n), c ∂uniformProb B = c := by
  have : IsProbabilityMeasure (uniformProb B) := isProbabilityMeasure_uniformProb h0 htop; simp

/-- Root-mean-square `L²(B, μ̄_B)` seminorm `‖g‖_B = √(∫ x, (g x) ^ 2 ∂uniformProb B)`. -/
def l2UnifNorm {n : ℕ} (B : Set (EuclideanSpace ℝ (Fin n)))
    (g : EuclideanSpace ℝ (Fin n) → ℝ) : ℝ :=
  Real.sqrt (∫ x, (g x) ^ 2 ∂uniformProb B)
theorem l2UnifNorm_def {n : ℕ} (B : Set (EuclideanSpace ℝ (Fin n)))
    (g : EuclideanSpace ℝ (Fin n) → ℝ) :
    l2UnifNorm B g = Real.sqrt (∫ x, (g x) ^ 2 ∂uniformProb B) := by rfl

/-- `l2UnifNorm B g` is always nonnegative. -/
theorem l2UnifNorm_nonneg {n : ℕ} (B : Set (EuclideanSpace ℝ (Fin n)))
    (g : EuclideanSpace ℝ (Fin n) → ℝ) : 0 ≤ l2UnifNorm B g := Real.sqrt_nonneg _

/-- Squaring `l2UnifNorm B g` recovers the second-moment integral under `uniformProb B`. -/
theorem l2UnifNorm_sq {n : ℕ} (B : Set (EuclideanSpace ℝ (Fin n)))
    (g : EuclideanSpace ℝ (Fin n) → ℝ) :
    (l2UnifNorm B g) ^ 2 = ∫ x, (g x) ^ 2 ∂uniformProb B := by
  rw [l2UnifNorm_def, Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)]

@[simp, grind =] theorem l2UnifNorm_zero {n : ℕ} (B : Set (EuclideanSpace ℝ (Fin n))) :
    l2UnifNorm B 0 = 0 := by simp [l2UnifNorm_def]
@[simp, grind =] theorem l2UnifNorm_zero_fun {n : ℕ} (B : Set (EuclideanSpace ℝ (Fin n))) :
    l2UnifNorm B (fun _ ↦ 0) = 0 := by simp [l2UnifNorm_def]

/-- `l2UnifNorm` of a constant function `c` equals `|c|` when `0 < volume B < ⊤`. -/
theorem l2UnifNorm_const {n : ℕ} {B : Set (EuclideanSpace ℝ (Fin n))}
    (h0 : volume B ≠ 0) (htop : volume B ≠ ⊤) (c : ℝ) : l2UnifNorm B (fun _ ↦ c) = |c| := by
  rw [l2UnifNorm_def, integral_uniformProb_const h0 htop (c ^ 2), Real.sqrt_sq_eq_abs]

@[simp] theorem l2UnifNorm_neg {n : ℕ} (B : Set (EuclideanSpace ℝ (Fin n)))
    (g : EuclideanSpace ℝ (Fin n) → ℝ) : l2UnifNorm B (fun x ↦ -g x) = l2UnifNorm B g := by
  simp [l2UnifNorm_def]

/-- Symmetry `l2UnifNorm B (f - g) = l2UnifNorm B (g - f)`. -/
theorem l2UnifNorm_sub_comm {n : ℕ} (B : Set (EuclideanSpace ℝ (Fin n)))
    (f g : EuclideanSpace ℝ (Fin n) → ℝ) :
    l2UnifNorm B (fun x ↦ f x - g x) = l2UnifNorm B (fun x ↦ g x - f x) := by
  rw [← l2UnifNorm_neg B (fun x ↦ g x - f x)]; congr 1; ext x; ring

/-- `l2UnifNorm` is positively homogeneous under scalar multiplication. -/
theorem l2UnifNorm_const_mul {n : ℕ} (B : Set (EuclideanSpace ℝ (Fin n))) (c : ℝ)
    (g : EuclideanSpace ℝ (Fin n) → ℝ) :
    l2UnifNorm B (fun x ↦ c * g x) = |c| * l2UnifNorm B g := by
  have hpow : (fun x ↦ (c * g x) ^ 2) = fun x ↦ c ^ 2 * (g x) ^ 2 := funext fun _ ↦ by ring
  rw [l2UnifNorm_def, l2UnifNorm_def, hpow, integral_const_mul, Real.sqrt_mul (sq_nonneg c),
    Real.sqrt_sq_eq_abs]

/-- Almost-everywhere congruence under `uniformProb B` preserves `l2UnifNorm`. -/
theorem l2UnifNorm_congr_ae {n : ℕ} {B : Set (EuclideanSpace ℝ (Fin n))}
    {g₁ g₂ : EuclideanSpace ℝ (Fin n) → ℝ} (h : g₁ =ᵐ[uniformProb B] g₂) :
    l2UnifNorm B g₁ = l2UnifNorm B g₂ := by
  rw [l2UnifNorm_def, l2UnifNorm_def]; congr 1
  exact integral_congr_ae (h.mono fun _ hx ↦ by dsimp only; rw [hx])

/-- Pointwise agreement on a measurable set `B` preserves `l2UnifNorm B`. -/
theorem l2UnifNorm_congr_on {n : ℕ} {B : Set (EuclideanSpace ℝ (Fin n))} (hB : MeasurableSet B)
    {g₁ g₂ : EuclideanSpace ℝ (Fin n) → ℝ} (h : Set.EqOn g₁ g₂ B) :
    l2UnifNorm B g₁ = l2UnifNorm B g₂ := by
  refine l2UnifNorm_congr_ae ?_; rw [uniformProb_def]
  exact ProbabilityTheory.ae_cond_of_forall_mem hB fun x hx ↦ h hx

/-- Any `uniformProb B`-almost-everywhere strongly measurable function bounded in absolute value by
`C` on a measurable set `B` belongs to `MemLp g 2 (uniformProb B)`. -/
theorem memLp_uniformProb_of_abs_le {n : ℕ} {B : Set (EuclideanSpace ℝ (Fin n))}
    {g : EuclideanSpace ℝ (Fin n) → ℝ} {C : ℝ} (hB : MeasurableSet B)
    (hg : AEStronglyMeasurable g (uniformProb B)) (hC : ∀ x ∈ B, |g x| ≤ C) :
    MemLp g 2 (uniformProb B) := by
  refine MemLp.of_bound hg C ?_; rw [uniformProb_def]
  exact ProbabilityTheory.ae_cond_of_forall_mem hB fun x hx ↦ by
    simpa only [Real.norm_eq_abs] using hC x hx

/-- Pointwise upper bound `|g x| ≤ C` on a measurable set `B` (`0 ≤ C`) implies
`l2UnifNorm B g ≤ C` unconditionally. -/
theorem l2UnifNorm_le_of_abs_le {n : ℕ} {B : Set (EuclideanSpace ℝ (Fin n))}
    {g : EuclideanSpace ℝ (Fin n) → ℝ} {C : ℝ} (hB : MeasurableSet B) (hC0 : 0 ≤ C)
    (hC : ∀ x ∈ B, |g x| ≤ C) : l2UnifNorm B g ≤ C := by
  rw [l2UnifNorm_def]
  by_cases hint : Integrable (fun x ↦ (g x) ^ 2) (uniformProb B)
  · have hae : ∀ᵐ x ∂uniformProb B, (g x) ^ 2 ≤ C ^ 2 := by
      rw [uniformProb_def]; refine ProbabilityTheory.ae_cond_of_forall_mem hB fun x hx ↦ ?_
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hC x hx) 2
    have hprob_le : (uniformProb B).real Set.univ ≤ 1 := by
      rcases eq_zero_or_isProbabilityMeasure (uniformProb B) with hzero | _ <;> simp [*]
    have hint_le : ∫ x, (g x) ^ 2 ∂uniformProb B ≤ C ^ 2 :=
      (integral_mono_ae hint (integrable_const (C ^ 2)) hae).trans <| by
        simpa only [integral_const, smul_eq_mul, one_mul] using
          mul_le_mul_of_nonneg_right hprob_le (sq_nonneg C)
    exact (Real.sqrt_le_sqrt hint_le).trans_eq (Real.sqrt_sq hC0)
  · rw [integral_undef hint, Real.sqrt_zero]; exact hC0

/-- Pointwise domination `|f x| ≤ C * |g x|` on a measurable set `B` (`0 ≤ C`, `g ∈ L²`) implies
`l2UnifNorm B f ≤ C * l2UnifNorm B g`. -/
theorem l2UnifNorm_le_mul_of_abs_le {n : ℕ} {B : Set (EuclideanSpace ℝ (Fin n))}
    {f g : EuclideanSpace ℝ (Fin n) → ℝ} {C : ℝ} (hB : MeasurableSet B) (hC0 : 0 ≤ C)
    (hg : MemLp g 2 (uniformProb B)) (hle : ∀ x ∈ B, |f x| ≤ C * |g x|) :
    l2UnifNorm B f ≤ C * l2UnifNorm B g := by
  rw [l2UnifNorm_def, ← abs_of_nonneg hC0, ← l2UnifNorm_const_mul, l2UnifNorm_def]
  by_cases hint : Integrable (fun x ↦ (f x) ^ 2) (uniformProb B)
  · have hCg : Integrable (fun x ↦ (C * g x) ^ 2) (uniformProb B) :=
      (hg.const_mul C).integrable_sq
    have hae : ∀ᵐ x ∂uniformProb B, (f x) ^ 2 ≤ (C * g x) ^ 2 := by
      rw [uniformProb_def]; refine ProbabilityTheory.ae_cond_of_forall_mem hB fun x hx ↦ ?_
      rw [← sq_abs (f x), ← sq_abs (C * g x), abs_mul, abs_of_nonneg hC0]
      exact pow_le_pow_left₀ (abs_nonneg _) (hle x hx) 2
    exact Real.sqrt_le_sqrt (integral_mono_ae hint hCg hae)
  · rw [integral_undef hint, Real.sqrt_zero]; exact Real.sqrt_nonneg _

/-- Norm of `hg.toLp g` in `Lp ℝ 2 (uniformProb B)` equals `l2UnifNorm B g`. -/
theorem norm_toLp_eq_l2UnifNorm {n : ℕ} {B : Set (EuclideanSpace ℝ (Fin n))}
    {g : EuclideanSpace ℝ (Fin n) → ℝ} (hg : MemLp g 2 (uniformProb B)) :
    ‖hg.toLp g‖ = l2UnifNorm B g := by
  refine (sq_eq_sq₀ (norm_nonneg _) (l2UnifNorm_nonneg B g)).mp ?_
  rw [l2UnifNorm_sq, ← real_inner_self_eq_norm_sq, L2.inner_def]
  exact integral_congr_ae (hg.coeFn_toLp.mono fun _ hx ↦ by simp [hx, sq])

/-- For `g` in `L²(uniformProb B)`, `l2UnifNorm B g` coincides with
`(eLpNorm g 2 (uniformProb B)).toReal`. -/
theorem l2UnifNorm_eq_eLpNorm_toReal {n : ℕ} {B : Set (EuclideanSpace ℝ (Fin n))}
    {g : EuclideanSpace ℝ (Fin n) → ℝ} (hg : MemLp g 2 (uniformProb B)) :
    l2UnifNorm B g = (eLpNorm g 2 (uniformProb B)).toReal := by
  rw [← norm_toLp_eq_l2UnifNorm hg, Lp.norm_toLp]

/-- Minkowski triangle inequality for `l2UnifNorm B` on `L²(uniformProb B)`. -/
theorem l2UnifNorm_add_le {n : ℕ} {B : Set (EuclideanSpace ℝ (Fin n))}
    {f g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : MemLp f 2 (uniformProb B)) (hg : MemLp g 2 (uniformProb B)) :
    l2UnifNorm B (fun x ↦ f x + g x) ≤ l2UnifNorm B f + l2UnifNorm B g := by
  have hadd : MemLp (f + g) 2 (uniformProb B) := hf.add hg
  change l2UnifNorm B (f + g) ≤ l2UnifNorm B f + l2UnifNorm B g
  rw [← norm_toLp_eq_l2UnifNorm hadd, ← norm_toLp_eq_l2UnifNorm hf, ← norm_toLp_eq_l2UnifNorm hg,
    MemLp.toLp_add]
  exact norm_add_le _ _

/-- Triangle inequality for differences under `l2UnifNorm B` on `L²(uniformProb B)`. -/
theorem l2UnifNorm_sub_le {n : ℕ} {B : Set (EuclideanSpace ℝ (Fin n))}
    {f g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : MemLp f 2 (uniformProb B)) (hg : MemLp g 2 (uniformProb B)) :
    l2UnifNorm B (fun x ↦ f x - g x) ≤ l2UnifNorm B f + l2UnifNorm B g := by
  have hsub : MemLp (f - g) 2 (uniformProb B) := hf.sub hg
  change l2UnifNorm B (f - g) ≤ l2UnifNorm B f + l2UnifNorm B g
  rw [← norm_toLp_eq_l2UnifNorm hsub, ← norm_toLp_eq_l2UnifNorm hf, ← norm_toLp_eq_l2UnifNorm hg,
    MemLp.toLp_sub]
  exact norm_sub_le _ _

/-- Three-point triangle inequality `‖f - h‖_B ≤ ‖f - g‖_B + ‖g - h‖_B` on `L²(uniformProb B)`. -/
theorem l2UnifNorm_sub_le_sub_add_sub {n : ℕ} {B : Set (EuclideanSpace ℝ (Fin n))}
    {f g h : EuclideanSpace ℝ (Fin n) → ℝ}
    (hfg : MemLp (fun x ↦ f x - g x) 2 (uniformProb B))
    (hgh : MemLp (fun x ↦ g x - h x) 2 (uniformProb B)) :
    l2UnifNorm B (fun x ↦ f x - h x) ≤
      l2UnifNorm B (fun x ↦ f x - g x) + l2UnifNorm B (fun x ↦ g x - h x) := by
  have heq : (fun x ↦ f x - h x) = fun x ↦ (f x - g x) + (g x - h x) := funext fun _ ↦ by ring
  rw [heq]; exact l2UnifNorm_add_le hfg hgh

/-- Finite-sum Minkowski inequality for `l2UnifNorm B` over any `Finset`. -/
theorem l2UnifNorm_sum_le {ι : Type*} {n : ℕ} {B : Set (EuclideanSpace ℝ (Fin n))}
    (s : Finset ι) {f : ι → EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ∀ i ∈ s, MemLp (f i) 2 (uniformProb B)) :
    l2UnifNorm B (fun x ↦ ∑ i ∈ s, f i x) ≤ ∑ i ∈ s, l2UnifNorm B (f i) := by
  classical
  suffices h : MemLp (fun x ↦ ∑ i ∈ s, f i x) 2 (uniformProb B) ∧
      l2UnifNorm B (fun x ↦ ∑ i ∈ s, f i x) ≤ ∑ i ∈ s, l2UnifNorm B (f i) from h.2
  induction s using Finset.induction_on with
  | empty => exact ⟨by simp, by simp⟩
  | insert a s has ih =>
      have ha : MemLp (f a) 2 (uniformProb B) := hf a (Finset.mem_insert_self a s)
      obtain ⟨hsum_mem, hsum_le⟩ := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
      simp_rw [Finset.sum_insert has]
      exact ⟨ha.add hsum_mem, by linarith [l2UnifNorm_add_le ha hsum_mem]⟩

/-- Reverse triangle inequality for `l2UnifNorm B` on `L²(uniformProb B)`:
`|l2UnifNorm B f - l2UnifNorm B g| ≤ l2UnifNorm B (fun x ↦ f x - g x)`. -/
theorem abs_l2UnifNorm_sub_le {n : ℕ} {B : Set (EuclideanSpace ℝ (Fin n))}
    {f g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : MemLp f 2 (uniformProb B)) (hg : MemLp g 2 (uniformProb B)) :
    |l2UnifNorm B f - l2UnifNorm B g| ≤ l2UnifNorm B (fun x ↦ f x - g x) := by
  have hsub : MemLp (f - g) 2 (uniformProb B) := hf.sub hg
  change |l2UnifNorm B f - l2UnifNorm B g| ≤ l2UnifNorm B (f - g)
  rw [← norm_toLp_eq_l2UnifNorm hf, ← norm_toLp_eq_l2UnifNorm hg, ← norm_toLp_eq_l2UnifNorm hsub,
    MemLp.toLp_sub]
  exact abs_norm_sub_norm_le _ _

end UniformL2

/-! ### 3. Affine Shifts, Networks, Activation Assumptions, and Integral Representations -/

section NetworksAndActivations

/-- Affine shift `f̌(x) = f(x) - ⟪a, x⟫_ℝ - b` of a target function
`f : EuclideanSpace ℝ (Fin n) → ℝ`. -/
def affineShift {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (a : EuclideanSpace ℝ (Fin n)) (b : ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  f x - ⟪a, x⟫_ℝ - b
theorem affineShift_def {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (a : EuclideanSpace ℝ (Fin n)) (b : ℝ) :
    affineShift f a b = fun x ↦ f x - ⟪a, x⟫_ℝ - b := by rfl
@[simp, grind =] theorem affineShift_apply {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (a : EuclideanSpace ℝ (Fin n)) (b : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    affineShift f a b x = f x - ⟪a, x⟫_ℝ - b := by rfl

/-- If `|f x - f y| ≤ L * ‖x - y‖`, then the affine shift `affineShift f a b` satisfies
`|affineShift f a b x - affineShift f a b y| ≤ (L + ‖a‖) * ‖x - y‖`. -/
theorem abs_affineShift_sub_le {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {a x y : EuclideanSpace ℝ (Fin n)} {b L : ℝ} (hf : |f x - f y| ≤ L * ‖x - y‖) :
    |affineShift f a b x - affineShift f a b y| ≤ (L + ‖a‖) * ‖x - y‖ := by
  have hdiff : affineShift f a b x - affineShift f a b y = (f x - f y) - ⟪a, x - y⟫_ℝ := by
    simp only [affineShift_apply, inner_sub_right]; ring
  rw [hdiff]
  exact (abs_sub _ _).trans <|
    (add_le_add hf (abs_real_inner_le_norm a (x - y))).trans_eq (add_mul L ‖a‖ ‖x - y‖).symm

/-- Parameterized neuron basis function `x ↦ σ ⟪γ, augInput x⟫_ℝ`. -/
def neuronBasis {n : ℕ} (σ : ℝ → ℝ) (γ : EuclideanSpace ℝ (Fin (n + 1)))
    (x : EuclideanSpace ℝ (Fin n)) : ℝ := σ ⟪γ, augInput x⟫_ℝ
theorem neuronBasis_def {n : ℕ} (σ : ℝ → ℝ) (γ : EuclideanSpace ℝ (Fin (n + 1))) :
    neuronBasis σ γ = fun x ↦ σ ⟪γ, augInput x⟫_ℝ := by rfl
@[simp, grind =] theorem neuronBasis_apply {n : ℕ} (σ : ℝ → ℝ)
    (γ : EuclideanSpace ℝ (Fin (n + 1))) (x : EuclideanSpace ℝ (Fin n)) :
    neuronBasis σ γ x = σ ⟪γ, augInput x⟫_ℝ := by rfl

/-- Single-hidden-layer neural network approximation
`x ↦ ∑ i : Fin N, θ i * σ ⟪γ i, augInput x⟫_ℝ` (representing both deterministic base
approximations of width `N` and random approximations of width `R`). -/
def baseApprox {n N : ℕ} (σ : ℝ → ℝ) (θ : Fin N → ℝ)
    (γ : Fin N → EuclideanSpace ℝ (Fin (n + 1))) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∑ i : Fin N, θ i * σ ⟪γ i, augInput x⟫_ℝ
theorem baseApprox_def {n N : ℕ} (σ : ℝ → ℝ) (θ : Fin N → ℝ)
    (γ : Fin N → EuclideanSpace ℝ (Fin (n + 1))) :
    baseApprox σ θ γ = fun x ↦ ∑ i : Fin N, θ i * σ ⟪γ i, augInput x⟫_ℝ := by rfl
@[simp, grind =] theorem baseApprox_apply {n N : ℕ} (σ : ℝ → ℝ) (θ : Fin N → ℝ)
    (γ : Fin N → EuclideanSpace ℝ (Fin (n + 1))) (x : EuclideanSpace ℝ (Fin n)) :
    baseApprox σ θ γ x = ∑ i : Fin N, θ i * σ ⟪γ i, augInput x⟫_ℝ := by rfl

/-- `neuronBasis σ γ` is measurable whenever the activation function `σ` is measurable. -/
@[fun_prop] theorem measurable_neuronBasis {n : ℕ} {σ : ℝ → ℝ} (hσ : Measurable σ)
    (γ : EuclideanSpace ℝ (Fin (n + 1))) : Measurable (neuronBasis σ γ) := by
  rw [neuronBasis_def]; exact hσ.comp (continuous_const.inner continuous_augInput).measurable

/-- `baseApprox σ θ γ` is measurable whenever the activation function `σ` is measurable. -/
@[fun_prop] theorem measurable_baseApprox {n N : ℕ} {σ : ℝ → ℝ} (hσ : Measurable σ)
    (θ : Fin N → ℝ) (γ : Fin N → EuclideanSpace ℝ (Fin (n + 1))) :
    Measurable (baseApprox σ θ γ) := by
  rw [baseApprox_def]
  exact Finset.measurable_sum Finset.univ fun i _ ↦
    (measurable_neuronBasis hσ (γ i)).const_mul (θ i)

/-- Set of feasible scalar pre-activations `ℐ = {⟪γ, augInput x⟫_ℝ | γ ∈ Υ, x ∈ B}`. -/
def feasibleInputSet {n : ℕ} (Υ : Set (EuclideanSpace ℝ (Fin (n + 1))))
    (B : Set (EuclideanSpace ℝ (Fin n))) : Set ℝ :=
  {u : ℝ | ∃ γ ∈ Υ, ∃ x ∈ B, u = ⟪γ, augInput x⟫_ℝ}
theorem feasibleInputSet_def {n : ℕ} (Υ : Set (EuclideanSpace ℝ (Fin (n + 1))))
    (B : Set (EuclideanSpace ℝ (Fin n))) :
    feasibleInputSet Υ B = {u : ℝ | ∃ γ ∈ Υ, ∃ x ∈ B, u = ⟪γ, augInput x⟫_ℝ} := by rfl
@[simp, grind =] theorem mem_feasibleInputSet_iff {n : ℕ}
    {Υ : Set (EuclideanSpace ℝ (Fin (n + 1)))} {B : Set (EuclideanSpace ℝ (Fin n))} {u : ℝ} :
    u ∈ feasibleInputSet Υ B ↔ ∃ γ ∈ Υ, ∃ x ∈ B, u = ⟪γ, augInput x⟫_ℝ := Iff.rfl

/-- Whenever `γ ∈ Υ` and `x ∈ B`, the pre-activation `⟪γ, augInput x⟫_ℝ` belongs to
`feasibleInputSet Υ B`. -/
theorem inner_augInput_mem_feasibleInputSet {n : ℕ} {Υ : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    {B : Set (EuclideanSpace ℝ (Fin n))} {γ : EuclideanSpace ℝ (Fin (n + 1))}
    {x : EuclideanSpace ℝ (Fin n)} (hγ : γ ∈ Υ) (hx : x ∈ B) :
    ⟪γ, augInput x⟫_ℝ ∈ feasibleInputSet Υ B := ⟨γ, hγ, x, hx, rfl⟩

/-- `feasibleInputSet` is monotone in both the parameter set `Υ` and input domain `B`. -/
theorem feasibleInputSet_mono {n : ℕ} {Υ₁ Υ₂ : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    {B₁ B₂ : Set (EuclideanSpace ℝ (Fin n))} (hΥ : Υ₁ ⊆ Υ₂) (hB : B₁ ⊆ B₂) :
    feasibleInputSet Υ₁ B₁ ⊆ feasibleInputSet Υ₂ B₂ := by
  rintro u ⟨γ, hγ, x, hx, rfl⟩; exact ⟨γ, hΥ hγ, x, hB hx, rfl⟩

/-- If both `Υ` and `B` are metrically bounded, then `feasibleInputSet Υ B` is bounded in `ℝ`. -/
theorem isBounded_feasibleInputSet {n : ℕ} {Υ : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    {B : Set (EuclideanSpace ℝ (Fin n))} (hΥ : Bornology.IsBounded Υ)
    (hB : Bornology.IsBounded B) : Bornology.IsBounded (feasibleInputSet Υ B) := by
  obtain ⟨R₁, hR₁⟩ := hΥ.subset_closedBall 0
  obtain ⟨R₂, hR₂⟩ := hB.subset_closedBall 0
  set M₁ : ℝ := max 0 R₁; set M₂ : ℝ := max 0 R₂
  refine (Metric.isBounded_closedBall (x := (0 : ℝ))
    (r := M₁ * Real.sqrt (M₂ ^ 2 + 1))).subset ?_
  rintro u ⟨γ, hγ, x, hx, rfl⟩
  rw [Metric.mem_closedBall, Real.dist_eq, sub_zero]
  have hγ_le : ‖γ‖ ≤ M₁ :=
    (by simpa [Metric.mem_closedBall, dist_zero_right] using hR₁ hγ : ‖γ‖ ≤ R₁).trans
      (le_max_right 0 R₁)
  have hx_le : ‖x‖ ≤ M₂ :=
    (by simpa [Metric.mem_closedBall, dist_zero_right] using hR₂ hx : ‖x‖ ≤ R₂).trans
      (le_max_right 0 R₂)
  have haug_le : ‖augInput x‖ ≤ Real.sqrt (M₂ ^ 2 + 1) := by
    rw [norm_augInput_eq_sqrt]; exact Real.sqrt_le_sqrt (by gcongr)
  exact (abs_real_inner_le_norm γ (augInput x)).trans
    (mul_le_mul hγ_le haug_le (norm_nonneg _) (le_max_left 0 R₁))

/-- Predicate asserting that `σ : ℝ → ℝ` is not globally affine (`y ↦ m * y + c`). -/
def IsNonlinearAct (σ : ℝ → ℝ) : Prop := ¬ ∃ m c : ℝ, ∀ y : ℝ, σ y = m * y + c
theorem isNonlinearAct_def (σ : ℝ → ℝ) :
    IsNonlinearAct σ = ¬ ∃ m c : ℝ, ∀ y : ℝ, σ y = m * y + c := by rfl
@[simp, grind =] theorem isNonlinearAct_iff {σ : ℝ → ℝ} :
    IsNonlinearAct σ ↔ ¬ ∃ m c : ℝ, ∀ y : ℝ, σ y = m * y + c := Iff.rfl

/-- Bounded-oscillation activation condition on `I ⊆ ℝ`: `0 < Dσ` and `|σ u - σ v| ≤ Dσ` for all
`u, v ∈ I`. -/
def IsBoundedOscOn (σ : ℝ → ℝ) (I : Set ℝ) (Dσ : ℝ) : Prop :=
  0 < Dσ ∧ ∀ u ∈ I, ∀ v ∈ I, |σ u - σ v| ≤ Dσ
theorem isBoundedOscOn_def (σ : ℝ → ℝ) (I : Set ℝ) (Dσ : ℝ) :
    IsBoundedOscOn σ I Dσ = (0 < Dσ ∧ ∀ u ∈ I, ∀ v ∈ I, |σ u - σ v| ≤ Dσ) := by rfl
@[simp, grind =] theorem isBoundedOscOn_iff {σ : ℝ → ℝ} {I : Set ℝ} {Dσ : ℝ} :
    IsBoundedOscOn σ I Dσ ↔ 0 < Dσ ∧ ∀ u ∈ I, ∀ v ∈ I, |σ u - σ v| ≤ Dσ := Iff.rfl

/-- Monotonicity of `IsBoundedOscOn` under shrinking the input set `I`. -/
theorem IsBoundedOscOn.mono_set {σ : ℝ → ℝ} {I₁ I₂ : Set ℝ} {Dσ : ℝ}
    (h : IsBoundedOscOn σ I₂ Dσ) (hsub : I₁ ⊆ I₂) : IsBoundedOscOn σ I₁ Dσ :=
  ⟨h.1, fun u hu v hv ↦ h.2 u (hsub hu) v (hsub hv)⟩

/-- Lipschitz-growth activation condition on `I ⊆ ℝ`: `0 < Lσ` and `|σ u - σ v| ≤ Lσ * |u - v|`
for all `u, v ∈ I`. -/
def IsLipschitzActOn (σ : ℝ → ℝ) (I : Set ℝ) (Lσ : ℝ) : Prop :=
  0 < Lσ ∧ ∀ u ∈ I, ∀ v ∈ I, |σ u - σ v| ≤ Lσ * |u - v|
theorem isLipschitzActOn_def (σ : ℝ → ℝ) (I : Set ℝ) (Lσ : ℝ) :
    IsLipschitzActOn σ I Lσ = (0 < Lσ ∧ ∀ u ∈ I, ∀ v ∈ I, |σ u - σ v| ≤ Lσ * |u - v|) := by rfl
@[simp, grind =] theorem isLipschitzActOn_iff {σ : ℝ → ℝ} {I : Set ℝ} {Lσ : ℝ} :
    IsLipschitzActOn σ I Lσ ↔ 0 < Lσ ∧ ∀ u ∈ I, ∀ v ∈ I, |σ u - σ v| ≤ Lσ * |u - v| := Iff.rfl

/-- Monotonicity of `IsLipschitzActOn` under shrinking the input set `I`. -/
theorem IsLipschitzActOn.mono_set {σ : ℝ → ℝ} {I₁ I₂ : Set ℝ} {Lσ : ℝ}
    (h : IsLipschitzActOn σ I₂ Lσ) (hsub : I₁ ⊆ I₂) : IsLipschitzActOn σ I₁ Lσ :=
  ⟨h.1, fun u hu v hv ↦ h.2 u (hsub hu) v (hsub hv)⟩

/-- Origin-shifted activation function `σ̌(y) = σ(y) - σ(0)`. -/
def shiftedAct (σ : ℝ → ℝ) (y : ℝ) : ℝ := σ y - σ 0
theorem shiftedAct_def (σ : ℝ → ℝ) (y : ℝ) : shiftedAct σ y = σ y - σ 0 := by rfl
@[simp, grind =] theorem shiftedAct_zero (σ : ℝ → ℝ) : shiftedAct σ 0 = 0 := sub_self (σ 0)
@[simp, grind =] theorem shiftedAct_sub_shiftedAct (σ : ℝ → ℝ) (u v : ℝ) :
    shiftedAct σ u - shiftedAct σ v = σ u - σ v := sub_sub_sub_cancel_right (σ u) (σ v) (σ 0)

/-- Shifting `σ` to the origin preserves measurability. -/
@[fun_prop] theorem measurable_shiftedAct {σ : ℝ → ℝ} (hσ : Measurable σ) :
    Measurable (shiftedAct σ) := hσ.sub measurable_const

/-- Shifting `σ` to the origin preserves `IsBoundedOscOn` with the exact same constant `Dσ`. -/
theorem IsBoundedOscOn.shiftedAct {σ : ℝ → ℝ} {I : Set ℝ} {Dσ : ℝ}
    (h : IsBoundedOscOn σ I Dσ) : IsBoundedOscOn (Papers.arxiv_2303_16251.shiftedAct σ) I Dσ :=
  ⟨h.1, fun u hu v hv ↦ by simpa only [shiftedAct_sub_shiftedAct] using h.2 u hu v hv⟩

/-- Shifting `σ` to the origin preserves `IsLipschitzActOn` with the exact same constant `Lσ`. -/
theorem IsLipschitzActOn.shiftedAct {σ : ℝ → ℝ} {I : Set ℝ} {Lσ : ℝ}
    (h : IsLipschitzActOn σ I Lσ) :
    IsLipschitzActOn (Papers.arxiv_2303_16251.shiftedAct σ) I Lσ :=
  ⟨h.1, fun u hu v hv ↦ by simpa only [shiftedAct_sub_shiftedAct] using h.2 u hu v hv⟩

/-- When `0 ∈ I` and `u ∈ I`, `IsBoundedOscOn σ I Dσ` implies `|shiftedAct σ u| ≤ Dσ`. -/
theorem abs_shiftedAct_le_of_isBoundedOscOn {σ : ℝ → ℝ} {I : Set ℝ} {Dσ u : ℝ}
    (h : IsBoundedOscOn σ I Dσ) (h0 : 0 ∈ I) (hu : u ∈ I) : |shiftedAct σ u| ≤ Dσ := by
  simpa only [shiftedAct_def] using h.2 u hu 0 h0

/-- When `0 ∈ I` and `u ∈ I`, `IsLipschitzActOn σ I Lσ` implies `|shiftedAct σ u| ≤ Lσ * |u|`. -/
theorem abs_shiftedAct_le_of_isLipschitzActOn {σ : ℝ → ℝ} {I : Set ℝ} {Lσ u : ℝ}
    (h : IsLipschitzActOn σ I Lσ) (h0 : 0 ∈ I) (hu : u ∈ I) : |shiftedAct σ u| ≤ Lσ * |u| := by
  simpa only [shiftedAct_def, sub_zero] using h.2 u hu 0 h0

/-- Scaled Heaviside step activation `σ_{c𝒮}(y) = 0` for `y ≤ 0` and `c` for `y > 0`. -/
def scaledStep (c : ℝ) (y : ℝ) : ℝ := if y ≤ 0 then 0 else c
theorem scaledStep_def (c y : ℝ) : scaledStep c y = if y ≤ 0 then 0 else c := by rfl
@[simp, grind =] theorem scaledStep_zero (c : ℝ) : scaledStep c 0 = 0 := by simp [scaledStep_def]
theorem scaledStep_of_nonpos {c y : ℝ} (hy : y ≤ 0) : scaledStep c y = 0 := by
  simp [scaledStep_def, hy]
theorem scaledStep_of_pos {c y : ℝ} (hy : 0 < y) : scaledStep c y = c := by
  simp [scaledStep_def, not_le.mpr hy]

/-- `scaledStep c` is Borel measurable on `ℝ`. -/
@[fun_prop] theorem measurable_scaledStep (c : ℝ) : Measurable (scaledStep c) := by
  have hfun : scaledStep c = fun y ↦ if y ≤ 0 then 0 else c := rfl
  rw [hfun]; exact Measurable.ite measurableSet_Iic measurable_const measurable_const

/-- `scaledStep c` is continuous almost everywhere on `ℝ` with respect to Lebesgue measure. -/
theorem ae_continuousAt_scaledStep (c : ℝ) :
    ∀ᵐ y : ℝ ∂volume, ContinuousAt (scaledStep c) y := by
  have h0 : volume ({(0 : ℝ)} : Set ℝ) = 0 := Real.volume_singleton
  filter_upwards [compl_mem_ae_iff.mpr h0] with y hy
  rcases lt_trichotomy y 0 with hlt | rfl | hgt
  · exact continuousAt_const.congr_of_eventuallyEq <|
      (gt_mem_nhds hlt).mono fun z hz ↦ scaledStep_of_nonpos hz.le
  · exact absurd rfl hy
  · exact continuousAt_const.congr_of_eventuallyEq <|
      (lt_mem_nhds hgt).mono fun z hz ↦ scaledStep_of_pos hz

/-- For `c ≠ 0`, `scaledStep c` is nonlinear (`IsNonlinearAct (scaledStep c)`). -/
theorem isNonlinearAct_scaledStep {c : ℝ} (hc : c ≠ 0) : IsNonlinearAct (scaledStep c) := by
  rintro ⟨m, d, h⟩
  have h0 := h 0; have hm1 := h (-1); have h1 := h 1
  rw [scaledStep_zero] at h0
  rw [scaledStep_of_nonpos (by norm_num)] at hm1
  rw [scaledStep_of_pos (by norm_num)] at h1
  exact hc (by linarith)

/-- For every `0 < c` and `I : Set ℝ`, `scaledStep c` satisfies
`IsBoundedOscOn (scaledStep c) I c`. -/
theorem isBoundedOscOn_scaledStep {c : ℝ} (hc : 0 < c) (I : Set ℝ) :
    IsBoundedOscOn (scaledStep c) I c := by
  refine ⟨hc, fun u _ v _ ↦ ?_⟩
  rw [scaledStep_def, scaledStep_def]; split_ifs <;> simp [abs_of_pos hc, hc.le]

/-- Pointwise magnitude bound `|scaledStep c y| ≤ c` for `0 < c`. -/
theorem abs_scaledStep_le {c : ℝ} (hc : 0 < c) (y : ℝ) : |scaledStep c y| ≤ c := by
  rw [scaledStep_def]; split_ifs <;> simp [abs_of_pos hc, hc.le]

/-- Piecewise `ite` representation of `Real.relu`: `0` on `(-∞, 0]` and `y` on `(0, ∞)`. -/
theorem relu_eq_ite (y : ℝ) : Real.relu y = if y ≤ 0 then 0 else y := by
  split_ifs with hy
  · exact Real.relu_of_nonpos hy
  · exact Real.relu_of_nonneg (le_of_not_ge hy)

/-- `Real.relu` is Borel measurable on `ℝ`. -/
@[fun_prop] theorem measurable_relu : Measurable Real.relu := Real.continuous_relu.measurable

/-- `Real.relu` is nonlinear (`IsNonlinearAct Real.relu`). -/
theorem isNonlinearAct_relu : IsNonlinearAct Real.relu := by
  rintro ⟨m, d, h⟩
  have h0 := h 0; have hm1 := h (-1); have h1 := h 1
  rw [Real.relu_zero] at h0
  rw [Real.relu_of_nonpos (by norm_num)] at hm1
  rw [Real.relu_of_nonneg (by norm_num)] at h1
  linarith

/-- On any subset `I : Set ℝ`, `Real.relu` satisfies `IsLipschitzActOn Real.relu I 1`. -/
theorem isLipschitzActOn_relu (I : Set ℝ) : IsLipschitzActOn Real.relu I 1 :=
  ⟨zero_lt_one, fun u _ v _ ↦ by simpa only [one_mul] using Real.abs_relu_sub_relu_le u v⟩

/-- Continuous parameter-space integral representation
`x ↦ ∫ γ in Υ, g γ * σ ⟪γ, augInput x⟫_ℝ` over `Υ : Set (EuclideanSpace ℝ (Fin (n + 1)))`. -/
def integralRep {n : ℕ} (Υ : Set (EuclideanSpace ℝ (Fin (n + 1)))) (σ : ℝ → ℝ)
    (g : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∫ γ in Υ, g γ * σ ⟪γ, augInput x⟫_ℝ
theorem integralRep_def {n : ℕ} (Υ : Set (EuclideanSpace ℝ (Fin (n + 1)))) (σ : ℝ → ℝ)
    (g : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    integralRep Υ σ g x = ∫ γ in Υ, g γ * σ ⟪γ, augInput x⟫_ℝ := by rfl

/-- Any continuous bounded coefficient function `g` on a measurable metrically bounded parameter set
`Υ` satisfies `∫ γ in Υ, |g γ| < ∞` (`IntegrableOn (fun γ ↦ |g γ|) Υ volume`). -/
theorem integrableOn_abs_coeff_of_isBounded {n : ℕ}
    {Υ : Set (EuclideanSpace ℝ (Fin (n + 1)))} (hΥ_meas : MeasurableSet Υ)
    (hΥ_bd : Bornology.IsBounded Υ) {g : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    (hg_cont : ContinuousOn g Υ) {M : ℝ} (hg_bd : ∀ γ ∈ Υ, |g γ| ≤ M) :
    IntegrableOn (fun γ ↦ |g γ|) Υ volume := by
  have hfin : volume Υ < ⊤ := hΥ_bd.measure_lt_top
  refine Integrable.mono' (integrableOn_const (hs := hfin.ne)) ?_ ?_
  · exact hg_cont.abs.aestronglyMeasurable hΥ_meas
  · exact (ae_restrict_mem hΥ_meas).mono fun γ hγ ↦ by
      rw [Real.norm_of_nonneg (abs_nonneg _)]; exact hg_bd γ hγ

end NetworksAndActivations

end Papers.arxiv_2303_16251
