module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: E. Ercolessi, R. Fioresi, T. Weber, "The
   Geometry of Quantum Computing", arXiv:2312.14807 (v1), https://arxiv.org/abs/2312.14807, DOI:
   https://doi.org/10.1142/S0219887824400115. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Entropy.Shannon
public import PaperLib.InformationTheory.FisherInformation.Multivariate.Basic
public import Papers.arxiv_2312_14807.Defs
import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Probability.ProbabilityMassFunction.Integrals
import TauCeti.Analysis.Calculus.SecondDerivative
import TauCeti.InformationTheory.KullbackLeibler.Finite

/-!
# Classical Fisher Information Matrix, Shannon Entropy, and Kullback–Leibler Expansion

This module formalizes the classical information-geometric results of Section 3.1 of
*The Geometry of Quantum Computing* (`arXiv:2312.14807v1`) under standard Lean axioms:

1. **Parametric discrete probability families and Fisher matrix properties**: `IsPosProbFamily`,
   symmetry and positive semidefiniteness of `fisherMatrixParam`, outer-product representation of
   the score vector, and an explicit bridge equating `fisherMatrixParam` to
   `InformationTheory.fisherMatrix` on the associated discrete probability measure.
2. **Information loss and Shannon entropy**: `shannonEntropyWeights`, bridges to
   `InformationTheory.pmfShannonEntropyReal` and `InformationTheory.shannonEntropyReal`, identity
   expressing Shannon entropy as the positive expectation $+\mathbb{E}_p[I(\theta)]$ of
   `infoLoss`, vanishing on point-mass distributions, and maximality of the uniform distribution
   via `InformationTheory.discreteKLDiv_nonneg`.
3. **Fisher matrix as score covariance**: gradient formula for `infoLoss`, vanishing expectation
   of the gradient of `infoLoss`, and equality between `fisherMatrixParam` and `covMatrixRV` of
   the gradient of `infoLoss`.
4. **Kullback–Leibler divergence Taylor expansion**: bridge from `InformationTheory.klDiv` on
   `PMF.toMeasure` to `InformationTheory.discreteKLDiv`, vanishing zeroth and first derivatives at
   zero shift, Hessian identification with `fisherMatrixParam`, third-order
   $=O[\mathcal{N}(0)](\|w\|^3)$ remainder bound for $C^3$ positive probability families, and a
   concrete smooth logistic Bernoulli model with strictly positive Fisher information.

## Main declarations

* `Papers.«arxiv-2312.14807».IsPosProbFamily`
* `Papers.«arxiv-2312.14807».fisherMatrixParam_eq_fisherMatrix`
* `Papers.«arxiv-2312.14807».shannonEntropyWeights_eq_sum_mul_infoLoss`
* `Papers.«arxiv-2312.14807».shannonEntropy_neg_expectation_infoLoss_counterexample`
* `Papers.«arxiv-2312.14807».shannonEntropyWeights_le_log_card`
* `Papers.«arxiv-2312.14807».fisherMatrixParam_eq_covMatrixRV_grad_infoLoss`
* `Papers.«arxiv-2312.14807».klDiv_toMeasure_eq_ofReal_discreteKLDiv`
* `Papers.«arxiv-2312.14807».klDiv_shift_sub_half_fisher_isBigO`
* `Papers.«arxiv-2312.14807».bernoulliLogisticFamily`

## Source correspondence

* `QU-comp.tex` (`arXiv:2312.14807v1`), §3.1 (`\label{fisher-sec}`,
  ll. 672–779): Definition 3.1 (`\label{fisher-def}`), Shannon entropy discussion (ll. 710–724),
  Proposition 3.2 (ll. 727–756), and Observation 3.3 (ll. 762–778). See
  `README.md#formalization-notes` for the sign convention in
  `shannonEntropyWeights_eq_sum_mul_infoLoss`
  and `shannonEntropy_neg_expectation_infoLoss_counterexample`.
-/

public section

namespace Papers.arxiv_2312_14807

open Filter Topology MeasureTheory
open scoped BigOperators ENNReal Matrix

/-! ### Parametric Discrete Families and Fisher Information Matrix -/

/-- Predicate asserting that `p : EuclideanSpace ℝ (Fin n) → Ω → ℝ` assigns a strictly positive
probability distribution on `Ω` to every parameter `θ ∈ U`. -/
def IsPosProbFamily {n : ℕ} {Ω : Type*} [Fintype Ω]
    (U : Set (EuclideanSpace ℝ (Fin n))) (p : EuclideanSpace ℝ (Fin n) → Ω → ℝ) : Prop :=
  ∀ θ ∈ U, (∀ ω : Ω, 0 < p θ ω) ∧ ∑ ω : Ω, p θ ω = 1

lemma isPosProbFamily_def {n : ℕ} {Ω : Type*} [Fintype Ω]
    (U : Set (EuclideanSpace ℝ (Fin n))) (p : EuclideanSpace ℝ (Fin n) → Ω → ℝ) :
    IsPosProbFamily U p = ∀ θ ∈ U, (∀ ω : Ω, 0 < p θ ω) ∧ ∑ ω : Ω, p θ ω = 1 := by
  rfl

@[simp]
lemma isPosProbFamily_iff {n : ℕ} {Ω : Type*} [Fintype Ω]
    {U : Set (EuclideanSpace ℝ (Fin n))} {p : EuclideanSpace ℝ (Fin n) → Ω → ℝ} :
    IsPosProbFamily U p ↔ ∀ θ ∈ U, (∀ ω : Ω, 0 < p θ ω) ∧ ∑ ω : Ω, p θ ω = 1 := by
  rfl

/-- Strict positivity of `p θ ω` for `θ ∈ U` in a positive probability family. -/
theorem IsPosProbFamily.pos {n : ℕ} {Ω : Type*} [Fintype Ω]
    {U : Set (EuclideanSpace ℝ (Fin n))} {p : EuclideanSpace ℝ (Fin n) → Ω → ℝ}
    (hp : IsPosProbFamily U p) {θ : EuclideanSpace ℝ (Fin n)} (hθ : θ ∈ U) (ω : Ω) :
    0 < p θ ω := by
  exact (hp θ hθ).1 ω

/-- Non-negativity of `p θ ω` for `θ ∈ U` in a positive probability family. -/
theorem IsPosProbFamily.nonneg {n : ℕ} {Ω : Type*} [Fintype Ω]
    {U : Set (EuclideanSpace ℝ (Fin n))} {p : EuclideanSpace ℝ (Fin n) → Ω → ℝ}
    (hp : IsPosProbFamily U p) {θ : EuclideanSpace ℝ (Fin n)} (hθ : θ ∈ U) (ω : Ω) :
    0 ≤ p θ ω := by
  exact (hp.pos hθ ω).le

/-- Non-vanishing of `p θ ω` for `θ ∈ U` in a positive probability family. -/
theorem IsPosProbFamily.ne_zero {n : ℕ} {Ω : Type*} [Fintype Ω]
    {U : Set (EuclideanSpace ℝ (Fin n))} {p : EuclideanSpace ℝ (Fin n) → Ω → ℝ}
    (hp : IsPosProbFamily U p) {θ : EuclideanSpace ℝ (Fin n)} (hθ : θ ∈ U) (ω : Ω) :
    p θ ω ≠ 0 := by
  exact (hp.pos hθ ω).ne'

/-- Unit total mass `∑ ω, p θ ω = 1` for `θ ∈ U` in a positive probability family. -/
theorem IsPosProbFamily.sum_eq_one {n : ℕ} {Ω : Type*} [Fintype Ω]
    {U : Set (EuclideanSpace ℝ (Fin n))} {p : EuclideanSpace ℝ (Fin n) → Ω → ℝ}
    (hp : IsPosProbFamily U p) {θ : EuclideanSpace ℝ (Fin n)} (hθ : θ ∈ U) :
    ∑ ω : Ω, p θ ω = 1 := by
  exact (hp θ hθ).2

/-- Probability mass function on a finite type `Ω` constructed from non-negative real weights
summing to `1`. -/
noncomputable def pmfOfWeights {Ω : Type*} [Fintype Ω] (w : Ω → ℝ)
    (hw₀ : ∀ ω : Ω, 0 ≤ w ω) (hw₁ : ∑ ω : Ω, w ω = 1) : PMF Ω :=
  PMF.ofFintype (fun ω ↦ ENNReal.ofReal (w ω)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun ω _ ↦ hw₀ ω), hw₁, ENNReal.ofReal_one])

@[simp]
lemma pmfOfWeights_apply {Ω : Type*} [Fintype Ω] (w : Ω → ℝ)
    (hw₀ : ∀ ω : Ω, 0 ≤ w ω) (hw₁ : ∑ ω : Ω, w ω = 1) (ω : Ω) :
    pmfOfWeights w hw₀ hw₁ ω = ENNReal.ofReal (w ω) := by
  simp [pmfOfWeights]

/-- Real weight recovery `(pmfOfWeights w hw₀ hw₁ ω).toReal = w ω`. -/
lemma toReal_pmfOfWeights_apply {Ω : Type*} [Fintype Ω] (w : Ω → ℝ)
    (hw₀ : ∀ ω : Ω, 0 ≤ w ω) (hw₁ : ∑ ω : Ω, w ω = 1) (ω : Ω) :
    (pmfOfWeights w hw₀ hw₁ ω).toReal = w ω := by
  simp [ENNReal.toReal_ofReal (hw₀ ω)]

/-- Coordinate score vector $\nabla_\theta \log p_\omega(\theta) \in \mathbb{R}^n$ at outcome
`ω`. -/
noncomputable def scoreVec {n : ℕ} {Ω : Type*}
    (p : EuclideanSpace ℝ (Fin n) → Ω → ℝ) (θ : EuclideanSpace ℝ (Fin n)) (ω : Ω) :
    Fin n → ℝ :=
  fun i ↦ fderiv ℝ (fun θ' ↦ Real.log (p θ' ω)) θ (EuclideanSpace.single i 1)

lemma scoreVec_def {n : ℕ} {Ω : Type*}
    (p : EuclideanSpace ℝ (Fin n) → Ω → ℝ) (θ : EuclideanSpace ℝ (Fin n)) (ω : Ω) :
    scoreVec p θ ω =
      fun i ↦ fderiv ℝ (fun θ' ↦ Real.log (p θ' ω)) θ (EuclideanSpace.single i 1) := by
  rfl

@[simp]
lemma scoreVec_apply {n : ℕ} {Ω : Type*}
    (p : EuclideanSpace ℝ (Fin n) → Ω → ℝ) (θ : EuclideanSpace ℝ (Fin n)) (ω : Ω) (i : Fin n) :
    scoreVec p θ ω i =
      fderiv ℝ (fun θ' ↦ Real.log (p θ' ω)) θ (EuclideanSpace.single i 1) := by
  rfl

/-- Concise outer-product representation
$F(\theta) = \sum_\omega p_\omega(\theta) (\nabla \log p_\omega(\theta))
(\nabla \log p_\omega(\theta))^{\mathsf{T}}$ of the discrete Fisher information matrix. -/
theorem fisherMatrixParam_eq_sum_outer {n : ℕ} {Ω : Type*} [Fintype Ω]
    (p : EuclideanSpace ℝ (Fin n) → Ω → ℝ) (θ : EuclideanSpace ℝ (Fin n)) :
    fisherMatrixParam p θ =
      ∑ ω : Ω, p θ ω • Matrix.vecMulVec (scoreVec p θ ω) (scoreVec p θ ω) := by
  ext i j
  simp [Matrix.sum_apply, Matrix.vecMulVec_apply, mul_assoc]

/-- Transpose symmetry $(F(\theta))^{\mathsf{T}} = F(\theta)$ of `fisherMatrixParam`. -/
@[simp]
theorem fisherMatrixParam_transpose {n : ℕ} {Ω : Type*} [Fintype Ω]
    (p : EuclideanSpace ℝ (Fin n) → Ω → ℝ) (θ : EuclideanSpace ℝ (Fin n)) :
    (fisherMatrixParam p θ)ᵀ = fisherMatrixParam p θ := by
  ext i j
  simp only [Matrix.transpose_apply, fisherMatrixParam_apply]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Symmetry predicate `(fisherMatrixParam p θ).IsSymm` of the discrete Fisher matrix. -/
theorem isSymm_fisherMatrixParam {n : ℕ} {Ω : Type*} [Fintype Ω]
    (p : EuclideanSpace ℝ (Fin n) → Ω → ℝ) (θ : EuclideanSpace ℝ (Fin n)) :
    (fisherMatrixParam p θ).IsSymm := by
  exact fisherMatrixParam_transpose p θ

/-- Positive semidefiniteness of `fisherMatrixParam p θ` whenever all weights `p θ ω` are
non-negative. -/
theorem posSemidef_fisherMatrixParam_of_nonneg {n : ℕ} {Ω : Type*} [Fintype Ω]
    (p : EuclideanSpace ℝ (Fin n) → Ω → ℝ) (θ : EuclideanSpace ℝ (Fin n))
    (hp₀ : ∀ ω : Ω, 0 ≤ p θ ω) :
    (fisherMatrixParam p θ).PosSemidef := by
  refine ⟨by simpa [Matrix.isHermitian_iff_isSymm] using isSymm_fisherMatrixParam p θ, fun x ↦ ?_⟩
  have hquad :
      (x.sum fun i xi ↦ x.sum fun j xj ↦ star xi * fisherMatrixParam p θ i j * xj) =
        ∑ ω : Ω, p θ ω * (∑ i ∈ x.support, x i * scoreVec p θ ω i) ^ 2 := by
    simp only [Finsupp.sum, star_trivial, fisherMatrixParam_apply, ← scoreVec_apply]
    calc
      ∑ i ∈ x.support, ∑ j ∈ x.support,
          x i * (∑ ω : Ω, p θ ω * scoreVec p θ ω i * scoreVec p θ ω j) * x j
        = ∑ i ∈ x.support, ∑ j ∈ x.support, ∑ ω : Ω,
            p θ ω * ((x i * scoreVec p θ ω i) * (x j * scoreVec p θ ω j)) := by
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Finset.mul_sum, Finset.sum_mul]
          exact Finset.sum_congr rfl fun _ _ ↦ by ring
      _ = ∑ i ∈ x.support, ∑ ω : Ω, ∑ j ∈ x.support,
            p θ ω * ((x i * scoreVec p θ ω i) * (x j * scoreVec p θ ω j)) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.sum_comm]
      _ = ∑ ω : Ω, ∑ i ∈ x.support, ∑ j ∈ x.support,
            p θ ω * ((x i * scoreVec p θ ω i) * (x j * scoreVec p θ ω j)) := by
          rw [Finset.sum_comm]
      _ = ∑ ω : Ω, p θ ω * (∑ i ∈ x.support, x i * scoreVec p θ ω i) ^ 2 := by
          refine Finset.sum_congr rfl fun ω _ ↦ ?_
          rw [sq, Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.mul_sum, Finset.mul_sum]
  rw [hquad]
  exact Finset.sum_nonneg fun ω _ ↦ mul_nonneg (hp₀ ω) (sq_nonneg _)

/-- Positive semidefiniteness of `fisherMatrixParam p θ` for `θ ∈ U` in a positive probability
family. -/
theorem IsPosProbFamily.posSemidef_fisherMatrixParam {n : ℕ} {Ω : Type*} [Fintype Ω]
    {U : Set (EuclideanSpace ℝ (Fin n))} {p : EuclideanSpace ℝ (Fin n) → Ω → ℝ}
    (hp : IsPosProbFamily U p) {θ : EuclideanSpace ℝ (Fin n)} (hθ : θ ∈ U) :
    (fisherMatrixParam p θ).PosSemidef := by
  exact posSemidef_fisherMatrixParam_of_nonneg p θ (hp.nonneg hθ)

/-- Continuous linear score operator `(Fin n → ℝ) →L[ℝ] Lp ℝ 2 μ` on a finite discrete space `Ω`
associated to the coordinate logarithmic derivatives of `p` at `θ`. -/
noncomputable def discreteScoreCLM {n : ℕ} {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    (p : EuclideanSpace ℝ (Fin n) → Ω → ℝ) (θ : EuclideanSpace ℝ (Fin n)) :
    (Fin n → ℝ) →L[ℝ] Lp ℝ 2 μ := by
  have : DiscreteMeasurableSpace Ω := ⟨fun s ↦ s.toFinite.measurableSet⟩
  exact ∑ i : Fin n,
    (ContinuousLinearMap.proj i).smulRight
      ((MeasureTheory.MemLp.of_discrete (f := fun ω ↦ scoreVec p θ ω i) (p := 2) (μ := μ)).toLp
        (fun ω ↦ scoreVec p θ ω i))

private lemma discreteScoreCLM_single_ae {n : ℕ} {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    (p : EuclideanSpace ℝ (Fin n) → Ω → ℝ) (θ : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    (discreteScoreCLM μ p θ (Pi.single i 1) : Ω → ℝ) =ᵐ[μ] fun ω ↦ scoreVec p θ ω i := by
  have : DiscreteMeasurableSpace Ω := ⟨fun s ↦ s.toFinite.measurableSet⟩
  have heval :
      discreteScoreCLM μ p θ (Pi.single i 1) =
        (MeasureTheory.MemLp.of_discrete (f := fun ω ↦ scoreVec p θ ω i) (p := 2) (μ := μ)).toLp
          (fun ω ↦ scoreVec p θ ω i) := by
    simp [discreteScoreCLM, Pi.single_apply]
  rw [heval]
  exact MeasureTheory.MemLp.coeFn_toLp _

/-- Bridge equating `fisherMatrixParam p θ` to `InformationTheory.fisherMatrix` of the continuous
linear score operator `discreteScoreCLM` on the discrete probability measure induced by `p θ`. -/
theorem fisherMatrixParam_eq_fisherMatrix {n : ℕ} {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω]
    {U : Set (EuclideanSpace ℝ (Fin n))} {p : EuclideanSpace ℝ (Fin n) → Ω → ℝ}
    (hp : IsPosProbFamily U p) {θ : EuclideanSpace ℝ (Fin n)} (hθ : θ ∈ U) :
    fisherMatrixParam p θ =
      InformationTheory.fisherMatrix
        (discreteScoreCLM (pmfOfWeights (p θ) (hp.nonneg hθ) (hp.sum_eq_one hθ)).toMeasure
          p θ) := by
  let q : PMF Ω := pmfOfWeights (p θ) (hp.nonneg hθ) (hp.sum_eq_one hθ)
  ext i j
  rw [InformationTheory.fisherMatrix_apply_eq_integral]
  have hint :
      (∫ ω, discreteScoreCLM q.toMeasure p θ (Pi.single i 1) ω *
          discreteScoreCLM q.toMeasure p θ (Pi.single j 1) ω ∂q.toMeasure) =
        ∫ ω, (scoreVec p θ ω i * scoreVec p θ ω j) ∂q.toMeasure := by
    refine integral_congr_ae ?_
    filter_upwards [discreteScoreCLM_single_ae q.toMeasure p θ i,
      discreteScoreCLM_single_ae q.toMeasure p θ j] with _ hi hj
    rw [hi, hj]
  rw [hint, PMF.integral_eq_sum]
  simp only [q, toReal_pmfOfWeights_apply, smul_eq_mul, scoreVec_apply, fisherMatrixParam_apply,
    mul_assoc]

/-! ### Information Loss and Shannon Entropy -/

/-- Discrete Shannon entropy $H(w) = -\sum_{\omega} w_\omega \log w_\omega$ of a real weight vector
`w : Ω → ℝ`. -/
noncomputable def shannonEntropyWeights {Ω : Type*} [Fintype Ω] (w : Ω → ℝ) : ℝ :=
  -∑ ω : Ω, w ω * Real.log (w ω)

lemma shannonEntropyWeights_def {Ω : Type*} [Fintype Ω] (w : Ω → ℝ) :
    shannonEntropyWeights w = -∑ ω : Ω, w ω * Real.log (w ω) := by
  rfl

/-- Bridge equating `shannonEntropyWeights` of non-negative unit-sum weights to
`InformationTheory.pmfShannonEntropyReal`. -/
theorem shannonEntropyWeights_eq_pmfShannonEntropyReal {Ω : Type*} [Fintype Ω] (w : Ω → ℝ)
    (hw₀ : ∀ ω : Ω, 0 ≤ w ω) (hw₁ : ∑ ω : Ω, w ω = 1) :
    shannonEntropyWeights w =
      InformationTheory.pmfShannonEntropyReal (pmfOfWeights w hw₀ hw₁) := by
  rw [shannonEntropyWeights_def, InformationTheory.pmfShannonEntropyReal_def,
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun ω _ ↦ ?_
  simp [Real.negMulLog, hw₀ ω]

/-- Bridge equating `shannonEntropyWeights` to `InformationTheory.shannonEntropyReal` of the
induced probability measure `PMF.toMeasure`. -/
theorem shannonEntropyWeights_eq_shannonEntropyReal {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] (w : Ω → ℝ)
    (hw₀ : ∀ ω : Ω, 0 ≤ w ω) (hw₁ : ∑ ω : Ω, w ω = 1) :
    shannonEntropyWeights w =
      InformationTheory.shannonEntropyReal (pmfOfWeights w hw₀ hw₁).toMeasure := by
  rw [InformationTheory.shannonEntropyReal_toMeasure,
    shannonEntropyWeights_eq_pmfShannonEntropyReal]

/-- Parametric Shannon entropy equals the positive expectation $+\mathbb{E}_p[I(\theta)] =
\sum_\omega p_\omega(\theta)\, I_\omega(\theta)$ of `infoLoss`. -/
theorem shannonEntropyWeights_eq_sum_mul_infoLoss {E Ω : Type*} [Fintype Ω]
    (p : E → Ω → ℝ) (θ : E) :
    shannonEntropyWeights (p θ) = ∑ ω : Ω, p θ ω * infoLoss p θ ω := by
  rw [shannonEntropyWeights_def, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun ω _ ↦ ?_
  simp [infoLoss_apply]

/-- For any probability mass function `q : PMF Ω`, `InformationTheory.pmfShannonEntropyReal q`
equals the expectation $\sum_\omega q(\omega)\, I_\omega$ of its information loss. -/
theorem pmfShannonEntropyReal_eq_sum_mul_infoLoss {Ω : Type*} [Fintype Ω] (q : PMF Ω) :
    InformationTheory.pmfShannonEntropyReal q =
      ∑ ω : Ω, (q ω).toReal * infoLoss (fun (_ : Unit) ω' ↦ (q ω').toReal) () ω := by
  rw [InformationTheory.pmfShannonEntropyReal_def]
  refine Finset.sum_congr rfl fun ω _ ↦ ?_
  simp [Real.negMulLog, infoLoss_apply]

/-- Concrete uniform two-outcome counterexample demonstrating that $-\mathbb{E}_p[I(\theta)]$
equals $-\log 2$ rather than the positive Shannon entropy $-\sum_\omega p_\omega \log p_\omega =
\log 2$. -/
theorem shannonEntropy_neg_expectation_infoLoss_counterexample :
    let p : Unit → Fin 2 → ℝ := fun _ _ ↦ (1 / 2 : ℝ)
    ((∀ ω : Fin 2, 0 < p () ω) ∧ ∑ ω : Fin 2, p () ω = 1) ∧
      shannonEntropyWeights (p ()) = Real.log 2 ∧
      (-∑ ω : Fin 2, p () ω * infoLoss p () ω) = -Real.log 2 ∧
      (-∑ ω : Fin 2, p () ω * infoLoss p () ω) ≠ shannonEntropyWeights (p ()) := by
  intro p
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hent : shannonEntropyWeights (p ()) = Real.log 2 := by
    rw [shannonEntropyWeights_def, Fin.sum_univ_two]
    simp only [p, one_div, Real.log_inv]
    ring
  have hneg : (-∑ ω : Fin 2, p () ω * infoLoss p () ω) = -Real.log 2 := by
    rw [← shannonEntropyWeights_eq_sum_mul_infoLoss, hent]
  refine ⟨⟨fun _ ↦ by norm_num [p], by simp [p]⟩, hent, hneg, ?_⟩
  rw [hneg, hent]
  linarith

/-- Point-mass (Kronecker delta) distributions have zero Shannon entropy. -/
theorem shannonEntropyWeights_eq_zero_of_pointMass {Ω : Type*} [Fintype Ω] (w : Ω → ℝ) (ω₀ : Ω)
    (hw₀ : w ω₀ = 1) (hw : ∀ ω : Ω, ω ≠ ω₀ → w ω = 0) :
    shannonEntropyWeights w = 0 := by
  classical
  rw [shannonEntropyWeights_def]
  have hsum : ∑ ω : Ω, w ω * Real.log (w ω) = 0 := by
    refine Finset.sum_eq_zero fun ω _ ↦ ?_
    by_cases h : ω = ω₀
    · subst h; simp [hw₀]
    · simp [hw ω h]
  rw [hsum, neg_zero]

/-- Exact identity expressing the entropy gap $\log |\Omega| - H(w)$ as the discrete
Kullback–Leibler divergence relative to the uniform distribution on `Ω`. -/
theorem log_card_sub_shannonEntropyWeights_eq_discreteKLDiv {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    (w : Ω → ℝ) (hw₀ : ∀ ω : Ω, 0 ≤ w ω) (hw₁ : ∑ ω : Ω, w ω = 1) :
    Real.log (Fintype.card Ω) - shannonEntropyWeights w =
      InformationTheory.discreteKLDiv w (fun _ ↦ (Fintype.card Ω : ℝ)⁻¹) := by
  have hcard_pos : (0 : ℝ) < Fintype.card Ω := Nat.cast_pos.mpr Fintype.card_pos
  rw [InformationTheory.discreteKLDiv_eq_sum, shannonEntropyWeights_def]
  have hterm :
      ∀ ω : Ω,
        w ω * Real.log (w ω / (Fintype.card Ω : ℝ)⁻¹) =
          w ω * Real.log (w ω) + w ω * Real.log (Fintype.card Ω) := by
    intro ω
    rcases (hw₀ ω).eq_or_lt with h0 | hpos
    · simp [← h0]
    · rw [div_inv_eq_mul, Real.log_mul hpos.ne' hcard_pos.ne', mul_add]
  calc
    Real.log (Fintype.card Ω) - -∑ ω : Ω, w ω * Real.log (w ω)
      = (∑ ω : Ω, w ω * Real.log (w ω)) + (∑ ω : Ω, w ω) * Real.log (Fintype.card Ω) := by
        rw [hw₁, one_mul]; ring
    _ = ∑ ω : Ω, (w ω * Real.log (w ω) + w ω * Real.log (Fintype.card Ω)) := by
        rw [Finset.sum_mul, ← Finset.sum_add_distrib]
    _ = ∑ ω : Ω, w ω * Real.log (w ω / (Fintype.card Ω : ℝ)⁻¹) :=
        Finset.sum_congr rfl fun ω _ ↦ (hterm ω).symm

/-- Maximality of the uniform distribution for Shannon entropy on a nonempty finite set `Ω`, proved
via `InformationTheory.discreteKLDiv_nonneg`. -/
theorem shannonEntropyWeights_le_log_card {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    (w : Ω → ℝ) (hw₀ : ∀ ω : Ω, 0 ≤ w ω) (hw₁ : ∑ ω : Ω, w ω = 1) :
    shannonEntropyWeights w ≤ Real.log (Fintype.card Ω) := by
  have hcard_pos : (0 : ℝ) < Fintype.card Ω := Nat.cast_pos.mpr Fintype.card_pos
  have hu₀ : ∀ _ : Ω, (0 : ℝ) ≤ (Fintype.card Ω : ℝ)⁻¹ := fun _ ↦ inv_nonneg.mpr hcard_pos.le
  have hu₁ : ∑ _ : Ω, (Fintype.card Ω : ℝ)⁻¹ = 1 := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_inv_cancel₀ hcard_pos.ne']
  have hkl := InformationTheory.discreteKLDiv_nonneg hw₀ hu₀ hw₁ hu₁
    (fun _ hf ↦ False.elim (inv_ne_zero hcard_pos.ne' hf))
  rw [← log_card_sub_shannonEntropyWeights_eq_discreteKLDiv w hw₀ hw₁] at hkl
  linarith

/-- The uniform distribution `ω ↦ (Fintype.card Ω)⁻¹` attains the maximum Shannon entropy
`Real.log (Fintype.card Ω)`. -/
theorem shannonEntropyWeights_uniform {Ω : Type*} [Fintype Ω] [Nonempty Ω] :
    shannonEntropyWeights (fun _ : Ω ↦ (Fintype.card Ω : ℝ)⁻¹) = Real.log (Fintype.card Ω) := by
  have hcard_pos : (0 : ℝ) < Fintype.card Ω := Nat.cast_pos.mpr Fintype.card_pos
  have hu₀ : ∀ _ : Ω, (0 : ℝ) ≤ (Fintype.card Ω : ℝ)⁻¹ := fun _ ↦ inv_nonneg.mpr hcard_pos.le
  have hu₁ : ∑ _ : Ω, (Fintype.card Ω : ℝ)⁻¹ = 1 := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_inv_cancel₀ hcard_pos.ne']
  have hgap := log_card_sub_shannonEntropyWeights_eq_discreteKLDiv _ hu₀ hu₁
  rw [InformationTheory.discreteKLDiv_self] at hgap
  linarith

/-! ### Fisher Matrix as Covariance Matrix of the Gradient of Information Loss -/

private lemma fderiv_log_prob {n : ℕ} {Ω : Type*}
    (p : EuclideanSpace ℝ (Fin n) → Ω → ℝ) (θ : EuclideanSpace ℝ (Fin n)) (ω : Ω)
    (hp_ne : p θ ω ≠ 0) (hdiff : DifferentiableAt ℝ (fun θ' ↦ p θ' ω) θ) :
    fderiv ℝ (fun θ' ↦ Real.log (p θ' ω)) θ =
      (p θ ω)⁻¹ • fderiv ℝ (fun θ' ↦ p θ' ω) θ := by
  exact (hdiff.hasFDerivAt.log hp_ne).fderiv

/-- Fréchet derivative of the information loss $\nabla_\theta I_\omega(\theta) =
-\nabla_\theta p_\omega(\theta) / p_\omega(\theta)$. -/
theorem fderiv_infoLoss {n : ℕ} {Ω : Type*} [Fintype Ω]
    {U : Set (EuclideanSpace ℝ (Fin n))} {p : EuclideanSpace ℝ (Fin n) → Ω → ℝ}
    (hp : IsPosProbFamily U p) {θ : EuclideanSpace ℝ (Fin n)} (hθ : θ ∈ U) (ω : Ω)
    (hdiff : DifferentiableAt ℝ (fun θ' ↦ p θ' ω) θ) :
    fderiv ℝ (fun θ' ↦ infoLoss p θ' ω) θ =
      -(p θ ω)⁻¹ • fderiv ℝ (fun θ' ↦ p θ' ω) θ := by
  have heq : (fun θ' ↦ infoLoss p θ' ω) = -(fun θ' ↦ Real.log (p θ' ω)) := by
    ext θ'; exact infoLoss_apply p θ' ω
  rw [heq, fderiv_neg, fderiv_log_prob p θ ω (hp.ne_zero hθ ω) hdiff, neg_smul]

private lemma sum_fderiv_prob_eq_zero {n : ℕ} {Ω : Type*} [Fintype Ω]
    {U : Set (EuclideanSpace ℝ (Fin n))} {p : EuclideanSpace ℝ (Fin n) → Ω → ℝ}
    (hU : IsOpen U) (hp : IsPosProbFamily U p) {θ : EuclideanSpace ℝ (Fin n)} (hθ : θ ∈ U)
    (hdiff : ∀ ω : Ω, DifferentiableAt ℝ (fun θ' ↦ p θ' ω) θ) :
    ∑ ω : Ω, fderiv ℝ (fun θ' ↦ p θ' ω) θ = 0 := by
  have hsum_fn : (fun θ' ↦ ∑ ω : Ω, p θ' ω) = ∑ ω : Ω, fun θ' ↦ p θ' ω := by
    ext θ'; simp
  have h1 : fderiv ℝ (fun θ' ↦ ∑ ω : Ω, p θ' ω) θ = ∑ ω : Ω, fderiv ℝ (fun θ' ↦ p θ' ω) θ := by
    rw [hsum_fn]
    exact (HasFDerivAt.sum fun ω (_ : ω ∈ Finset.univ) ↦ (hdiff ω).hasFDerivAt).fderiv
  have hev : (fun θ' ↦ ∑ ω : Ω, p θ' ω) =ᶠ[𝓝 θ] fun _ ↦ (1 : ℝ) := by
    filter_upwards [hU.mem_nhds hθ] with θ' hθ'
    exact hp.sum_eq_one hθ'
  rw [← h1, hev.fderiv_eq]
  simp

/-- Zero-mean property $\mathbb{E}_{p(\theta)}[D_\theta I(\theta)(v)] = 0$ of the directional
derivative of information loss along any vector `v`. -/
theorem sum_mul_fderiv_infoLoss_eq_zero {n : ℕ} {Ω : Type*} [Fintype Ω]
    {U : Set (EuclideanSpace ℝ (Fin n))} {p : EuclideanSpace ℝ (Fin n) → Ω → ℝ}
    (hU : IsOpen U) (hp : IsPosProbFamily U p) {θ : EuclideanSpace ℝ (Fin n)} (hθ : θ ∈ U)
    (hdiff : ∀ ω : Ω, DifferentiableAt ℝ (fun θ' ↦ p θ' ω) θ)
    (v : EuclideanSpace ℝ (Fin n)) :
    ∑ ω : Ω, p θ ω * fderiv ℝ (fun θ' ↦ infoLoss p θ' ω) θ v = 0 := by
  have hterm :
      ∀ ω : Ω,
        p θ ω * fderiv ℝ (fun θ' ↦ infoLoss p θ' ω) θ v =
          -fderiv ℝ (fun θ' ↦ p θ' ω) θ v := by
    intro ω
    rw [fderiv_infoLoss hp hθ ω (hdiff ω), smul_apply, smul_eq_mul]
    have hne : p θ ω ≠ 0 := hp.ne_zero hθ ω
    field_simp [hne]
  simp_rw [hterm, Finset.sum_neg_distrib, neg_eq_zero]
  simpa using DFunLike.congr_fun (sum_fderiv_prob_eq_zero hU hp hθ hdiff) v

/-- Coordinate zero-mean identity
$\sum_\omega p_\omega(\theta)\, \partial_{\theta_i} I_\omega(\theta) = 0$. -/
theorem sum_mul_coord_grad_infoLoss_eq_zero {n : ℕ} {Ω : Type*} [Fintype Ω]
    {U : Set (EuclideanSpace ℝ (Fin n))} {p : EuclideanSpace ℝ (Fin n) → Ω → ℝ}
    (hU : IsOpen U) (hp : IsPosProbFamily U p) {θ : EuclideanSpace ℝ (Fin n)} (hθ : θ ∈ U)
    (hdiff : ∀ ω : Ω, DifferentiableAt ℝ (fun θ' ↦ p θ' ω) θ) (i : Fin n) :
    ∑ ω : Ω, p θ ω * fderiv ℝ (fun θ' ↦ infoLoss p θ' ω) θ (EuclideanSpace.single i 1) = 0 := by
  exact sum_mul_fderiv_infoLoss_eq_zero hU hp hθ hdiff (EuclideanSpace.single i 1)

/-- Equality between the classical Fisher information matrix and the covariance matrix of the
gradient of the information loss. -/
theorem fisherMatrixParam_eq_covMatrixRV_grad_infoLoss {n : ℕ} {Ω : Type*} [Fintype Ω]
    {U : Set (EuclideanSpace ℝ (Fin n))} {p : EuclideanSpace ℝ (Fin n) → Ω → ℝ}
    (hU : IsOpen U) (hp : IsPosProbFamily U p) {θ : EuclideanSpace ℝ (Fin n)} (hθ : θ ∈ U)
    (hdiff : ∀ ω : Ω, DifferentiableAt ℝ (fun θ' ↦ p θ' ω) θ) :
    fisherMatrixParam p θ =
      covMatrixRV (p θ)
        (fun ω i ↦ fderiv ℝ (fun θ' ↦ infoLoss p θ' ω) θ (EuclideanSpace.single i 1)) := by
  ext i j
  rw [fisherMatrixParam_apply, covMatrixRV_apply,
    sum_mul_coord_grad_infoLoss_eq_zero hU hp hθ hdiff i,
    sum_mul_coord_grad_infoLoss_eq_zero hU hp hθ hdiff j]
  refine Finset.sum_congr rfl fun ω _ ↦ ?_
  have hneg_eq :
      ∀ v : EuclideanSpace ℝ (Fin n),
        fderiv ℝ (fun θ' ↦ infoLoss p θ' ω) θ v =
          -fderiv ℝ (fun θ' ↦ Real.log (p θ' ω)) θ v := by
    intro v
    rw [fderiv_infoLoss hp hθ ω (hdiff ω), fderiv_log_prob p θ ω (hp.ne_zero hθ ω) (hdiff ω)]
    simp [neg_smul]
  rw [sub_zero, sub_zero, hneg_eq, hneg_eq]
  ring

/-! ### Kullback–Leibler Divergence Bridge and Second-Order Fisher Taylor Expansion -/

/-- Bridge equating `InformationTheory.klDiv p.toMeasure q.toMeasure` on a finite discrete space to
`ENNReal.ofReal` of `InformationTheory.discreteKLDiv` whenever `q` has full support. -/
theorem klDiv_toMeasure_eq_ofReal_discreteKLDiv {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] (p q : PMF Ω) (hq : ∀ ω : Ω, q ω ≠ 0) :
    InformationTheory.klDiv p.toMeasure q.toMeasure =
      ENNReal.ofReal
        (InformationTheory.discreteKLDiv (fun ω ↦ (p ω).toReal) (fun ω ↦ (q ω).toReal)) := by
  have hq_meas : ∀ ω : Ω, q.toMeasure {ω} ≠ 0 := by
    intro ω
    rw [PMF.toMeasure_apply_singleton q ω (MeasurableSet.singleton ω)]
    exact hq ω
  rw [TauCeti.klDiv_eq_ofReal_sum_log_singleton hq_meas, InformationTheory.discreteKLDiv_eq_sum]
  congr 1
  have hp_real : ∀ ω : Ω, p.toMeasure.real {ω} = (p ω).toReal := fun ω ↦ by
    rw [measureReal_def, PMF.toMeasure_apply_singleton p ω (MeasurableSet.singleton ω)]
  have hq_real : ∀ ω : Ω, q.toMeasure.real {ω} = (q ω).toReal := fun ω ↦ by
    rw [measureReal_def, PMF.toMeasure_apply_singleton q ω (MeasurableSet.singleton ω)]
  simp_rw [hp_real, hq_real, probReal_univ]
  ring

/-- Local Kullback–Leibler shift function
$w \mapsto \mathrm{KL}(p(\theta + w) \Vert p(\theta))$. -/
noncomputable def klParamShift {n : ℕ} {Ω : Type*} [Fintype Ω]
    (p : EuclideanSpace ℝ (Fin n) → Ω → ℝ) (θ w : EuclideanSpace ℝ (Fin n)) : ℝ :=
  InformationTheory.discreteKLDiv (p (θ + w)) (p θ)

lemma klParamShift_def {n : ℕ} {Ω : Type*} [Fintype Ω]
    (p : EuclideanSpace ℝ (Fin n) → Ω → ℝ) (θ w : EuclideanSpace ℝ (Fin n)) :
    klParamShift p θ w = InformationTheory.discreteKLDiv (p (θ + w)) (p θ) := by
  rfl

@[simp]
lemma klParamShift_zero {n : ℕ} {Ω : Type*} [Fintype Ω]
    (p : EuclideanSpace ℝ (Fin n) → Ω → ℝ) (θ : EuclideanSpace ℝ (Fin n)) :
    klParamShift p θ 0 = 0 := by
  simp [klParamShift_def, InformationTheory.discreteKLDiv_self]

private noncomputable def klScalarKernel (c x : ℝ) : ℝ :=
  x * (Real.log x - Real.log c)

private lemma contDiffAt_klScalarKernel {c x : ℝ} (hx : x ≠ 0) :
    ContDiffAt ℝ 3 (klScalarKernel c) x := by
  exact contDiffAt_id.mul ((contDiffAt_id.log hx).sub contDiffAt_const)

private lemma hasDerivAt_klScalarKernel {c x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (klScalarKernel c) (Real.log x - Real.log c + 1) x := by
  have h1 : HasDerivAt (fun y : ℝ ↦ y) 1 x := hasDerivAt_id x
  have h2 : HasDerivAt (fun y : ℝ ↦ Real.log y - Real.log c) x⁻¹ x := by
    simpa using (Real.hasDerivAt_log hx).sub_const (Real.log c)
  have hm := h1.mul h2
  change HasDerivAt (klScalarKernel c) (1 * (Real.log x - Real.log c) + x * x⁻¹) x at hm
  rwa [one_mul, mul_inv_cancel₀ hx] at hm

private lemma deriv_klScalarKernel_self {c : ℝ} (hc : c ≠ 0) :
    deriv (klScalarKernel c) c = 1 := by
  simpa using (hasDerivAt_klScalarKernel (c := c) hc).deriv

private lemma iteratedDeriv_two_klScalarKernel_self {c : ℝ} (hc : c ≠ 0) :
    iteratedDeriv 2 (klScalarKernel c) c = c⁻¹ := by
  rw [iteratedDeriv_succ, iteratedDeriv_one]
  have hev : deriv (klScalarKernel c) =ᶠ[𝓝 c] fun x ↦ Real.log x - Real.log c + 1 := by
    filter_upwards [eventually_ne_nhds hc] with x hx
    exact (hasDerivAt_klScalarKernel hx).deriv
  rw [hev.deriv_eq]
  have hlog : HasDerivAt (fun x : ℝ ↦ Real.log x - Real.log c + 1) c⁻¹ c := by
    simpa using ((Real.hasDerivAt_log hc).sub_const (Real.log c)).add_const 1
  exact hlog.deriv

private lemma klParamShift_eventuallyEq_sum {n : ℕ} {Ω : Type*} [Fintype Ω]
    {U : Set (EuclideanSpace ℝ (Fin n))} {p : EuclideanSpace ℝ (Fin n) → Ω → ℝ}
    (hU : IsOpen U) (hp : IsPosProbFamily U p) {θ : EuclideanSpace ℝ (Fin n)} (hθ : θ ∈ U) :
    klParamShift p θ =ᶠ[𝓝 0]
      fun w ↦ ∑ ω : Ω, klScalarKernel (p θ ω) (p (θ + w) ω) := by
  have hshift_cont : Continuous (fun w : EuclideanSpace ℝ (Fin n) ↦ θ + w) :=
    continuous_const.add continuous_id
  have hnhds :
      (fun w : EuclideanSpace ℝ (Fin n) ↦ θ + w) ⁻¹' U ∈ 𝓝 (0 : EuclideanSpace ℝ (Fin n)) :=
    (hU.preimage hshift_cont).mem_nhds (by simpa using hθ)
  filter_upwards [hnhds] with w hw
  rw [klParamShift_def, InformationTheory.discreteKLDiv_eq_sum]
  refine Finset.sum_congr rfl fun ω _ ↦ ?_
  rw [klScalarKernel, Real.log_div (hp.ne_zero hw ω) (hp.ne_zero hθ ω)]

private lemma contDiffAt_shift_prob {n : ℕ} {Ω : Type*}
    {U : Set (EuclideanSpace ℝ (Fin n))} {p : EuclideanSpace ℝ (Fin n) → Ω → ℝ}
    (hU : IsOpen U) {θ : EuclideanSpace ℝ (Fin n)} (hθ : θ ∈ U) (ω : Ω)
    (hsmooth : ContDiffOn ℝ 3 (fun θ' ↦ p θ' ω) U) :
    ContDiffAt ℝ 3 (fun w : EuclideanSpace ℝ (Fin n) ↦ p (θ + w) ω) 0 := by
  have hp_at : ContDiffAt ℝ 3 (fun θ' ↦ p θ' ω) (θ + 0) := by
    rw [add_zero]
    exact hsmooth.contDiffAt (hU.mem_nhds hθ)
  exact hp_at.comp 0 (contDiffAt_const.add contDiffAt_id)

private lemma fderiv_shift_prob_zero {n : ℕ} {Ω : Type*}
    (p : EuclideanSpace ℝ (Fin n) → Ω → ℝ) (θ : EuclideanSpace ℝ (Fin n)) (ω : Ω)
    (hdiff : DifferentiableAt ℝ (fun θ' ↦ p θ' ω) θ) :
    fderiv ℝ (fun w : EuclideanSpace ℝ (Fin n) ↦ p (θ + w) ω) 0 =
      fderiv ℝ (fun θ' ↦ p θ' ω) θ := by
  have hadd := (hasFDerivAt_id (𝕜 := ℝ) (0 : EuclideanSpace ℝ (Fin n))).const_add θ
  have hθ0 : DifferentiableAt ℝ (fun θ' ↦ p θ' ω) (θ + 0) := by simpa using hdiff
  have hcomp := (hθ0.hasFDerivAt.comp 0 hadd).fderiv
  change fderiv ℝ (fun w : EuclideanSpace ℝ (Fin n) ↦ p (θ + w) ω) 0 = _ at hcomp
  simpa using hcomp

private lemma isBigO_norm_pow_three_of_contDiffAt_three {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {g : E → ℝ} (hg : ContDiffAt ℝ 3 g 0) (hg0 : g 0 = 0)
    (hg1 : fderiv ℝ g 0 = 0) (hg2 : fderiv ℝ (fderiv ℝ g) 0 = 0) :
    g =O[𝓝 0] fun w : E ↦ ‖w‖ ^ 3 := by
  let g₁ := fderiv ℝ g
  let g₂ := fderiv ℝ g₁
  let g₃ := fderiv ℝ g₂
  change g₁ 0 = 0 at hg1
  change g₂ 0 = 0 at hg2
  have hg₁_cd : ContDiffAt ℝ 2 g₁ 0 := hg.fderiv_right (by norm_num)
  have hg₂_cd : ContDiffAt ℝ 1 g₂ 0 := hg₁_cd.fderiv_right (by norm_num)
  have hg₃_cd : ContDiffAt ℝ 0 g₃ 0 := hg₂_cd.fderiv_right (by norm_num)
  obtain ⟨u₀, hu₀, hg_diff⟩ := (hg.eventually (by simp)).exists_mem
  obtain ⟨u₁, hu₁, hg₁_diff⟩ := (hg₁_cd.eventually (by simp)).exists_mem
  obtain ⟨u₂, hu₂, hg₂_diff⟩ := (hg₂_cd.eventually (by simp)).exists_mem
  have Winter : u₀ ∩ u₁ ∩ u₂ ∩ (g₃ ⁻¹' Metric.ball (g₃ 0) 1) ∈ 𝓝 (0 : E) :=
    Filter.inter_mem (Filter.inter_mem (Filter.inter_mem hu₀ hu₁) hu₂)
      (hg₃_cd.continuousAt (Metric.ball_mem_nhds (g₃ 0) zero_lt_one))
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.mp Winter
  let M : ℝ := ‖g₃ 0‖ + 1
  have hM_nonneg : 0 ≤ M := by positivity
  rw [Asymptotics.isBigO_iff]
  refine ⟨M, ?_⟩
  filter_upwards [Metric.ball_mem_nhds (0 : E) hr_pos] with w hw
  have hS_sub : Metric.closedBall (0 : E) ‖w‖ ⊆ Metric.ball (0 : E) r := by
    intro x hx
    rw [Metric.mem_closedBall, dist_zero_right] at hx
    rw [Metric.mem_ball, dist_zero_right] at hw ⊢
    exact lt_of_le_of_lt hx hw
  have hconv : Convex ℝ (Metric.closedBall (0 : E) ‖w‖) := convex_closedBall 0 ‖w‖
  have h0S : (0 : E) ∈ Metric.closedBall (0 : E) ‖w‖ := Metric.mem_closedBall_self (norm_nonneg w)
  have hwS : w ∈ Metric.closedBall (0 : E) ‖w‖ := by
    rw [Metric.mem_closedBall, dist_zero_right]
  have hbound₃ : ∀ x ∈ Metric.closedBall (0 : E) ‖w‖, ‖fderiv ℝ g₂ x‖ ≤ M := by
    intro x hx
    have hdist : dist (g₃ x) (g₃ 0) < 1 := (hr_sub (hS_sub hx)).2
    rw [dist_eq_norm] at hdist
    have hsub := norm_sub_norm_le (g₃ x) (g₃ 0)
    change ‖g₃ x‖ ≤ ‖g₃ 0‖ + 1
    linarith
  have hbound₂ : ∀ x ∈ Metric.closedBall (0 : E) ‖w‖, ‖fderiv ℝ g₁ x‖ ≤ M * ‖w‖ := by
    intro x hx
    have hdiff₂ : ∀ y ∈ Metric.closedBall (0 : E) ‖w‖, DifferentiableAt ℝ g₂ y := fun y hy ↦
      (hg₂_diff y (hr_sub (hS_sub hy)).1.2).differentiableAt one_ne_zero
    have hmvt := hconv.norm_image_sub_le_of_norm_fderiv_le hdiff₂ hbound₃ h0S hx
    rw [hg2, sub_zero, sub_zero] at hmvt
    have hx_norm : ‖x‖ ≤ ‖w‖ := by simpa [Metric.mem_closedBall, dist_zero_right] using hx
    exact hmvt.trans (mul_le_mul_of_nonneg_left hx_norm hM_nonneg)
  have hbound₁ : ∀ x ∈ Metric.closedBall (0 : E) ‖w‖, ‖fderiv ℝ g x‖ ≤ M * ‖w‖ ^ 2 := by
    intro x hx
    have hdiff₁ : ∀ y ∈ Metric.closedBall (0 : E) ‖w‖, DifferentiableAt ℝ g₁ y := fun y hy ↦
      (hg₁_diff y (hr_sub (hS_sub hy)).1.1.2).differentiableAt (by norm_num)
    have hmvt := hconv.norm_image_sub_le_of_norm_fderiv_le hdiff₁ hbound₂ h0S hx
    rw [hg1, sub_zero, sub_zero] at hmvt
    have hx_norm : ‖x‖ ≤ ‖w‖ := by simpa [Metric.mem_closedBall, dist_zero_right] using hx
    exact hmvt.trans <| by
      calc
        M * ‖w‖ * ‖x‖ ≤ M * ‖w‖ * ‖w‖ :=
          mul_le_mul_of_nonneg_left hx_norm (mul_nonneg hM_nonneg (norm_nonneg w))
        _ = M * ‖w‖ ^ 2 := by ring
  have hdiff₀ : ∀ y ∈ Metric.closedBall (0 : E) ‖w‖, DifferentiableAt ℝ g y := fun y hy ↦
    (hg_diff y (hr_sub (hS_sub hy)).1.1.1).differentiableAt (by norm_num)
  have hmvt₀ := hconv.norm_image_sub_le_of_norm_fderiv_le hdiff₀ hbound₁ h0S hwS
  rw [hg0, sub_zero, sub_zero] at hmvt₀
  calc
    ‖g w‖ ≤ M * ‖w‖ ^ 2 * ‖w‖ := hmvt₀
    _ = M * ‖‖w‖ ^ 3‖ := by
      rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg w) 3)]
      ring

/-- Smoothness of `klParamShift p θ` at `0` for a $C^3$ positive probability family. -/
theorem contDiffAt_klParamShift_zero {n : ℕ} {Ω : Type*} [Fintype Ω]
    {U : Set (EuclideanSpace ℝ (Fin n))} {p : EuclideanSpace ℝ (Fin n) → Ω → ℝ}
    (hU : IsOpen U) (hp : IsPosProbFamily U p) {θ : EuclideanSpace ℝ (Fin n)} (hθ : θ ∈ U)
    (hsmooth : ∀ ω : Ω, ContDiffOn ℝ 3 (fun θ' ↦ p θ' ω) U) :
    ContDiffAt ℝ 3 (klParamShift p θ) 0 := by
  have hsum :
      ContDiffAt ℝ 3
        (fun w : EuclideanSpace ℝ (Fin n) ↦ ∑ ω : Ω, klScalarKernel (p θ ω) (p (θ + w) ω)) 0 := by
    refine ContDiffAt.sum fun ω _ ↦ ?_
    have hf := contDiffAt_shift_prob hU hθ ω (hsmooth ω)
    have hk : ContDiffAt ℝ 3 (klScalarKernel (p θ ω)) (p (θ + 0) ω) := by
      rw [add_zero]
      exact contDiffAt_klScalarKernel (hp.ne_zero hθ ω)
    exact hk.comp 0 hf
  exact hsum.congr_of_eventuallyEq (klParamShift_eventuallyEq_sum hU hp hθ)

private lemma fderiv_sum_eq {E F ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [Fintype ι] {g : ι → E → F} {x : E}
    (hg : ∀ i : ι, DifferentiableAt ℝ (g i) x) :
    fderiv ℝ (fun y ↦ ∑ i : ι, g i y) x = ∑ i : ι, fderiv ℝ (g i) x := by
  have hfn : (fun y ↦ ∑ i : ι, g i y) = ∑ i : ι, g i := by ext y; simp
  rw [hfn]
  exact (HasFDerivAt.sum fun i (_ : i ∈ Finset.univ) ↦ (hg i).hasFDerivAt).fderiv

/-- Vanishing first Fréchet derivative of `klParamShift p θ` at `0` (reflecting that $w = 0$ is a
global minimum of the Kullback–Leibler divergence). -/
theorem fderiv_klParamShift_zero {n : ℕ} {Ω : Type*} [Fintype Ω]
    {U : Set (EuclideanSpace ℝ (Fin n))} {p : EuclideanSpace ℝ (Fin n) → Ω → ℝ}
    (hU : IsOpen U) (hp : IsPosProbFamily U p) {θ : EuclideanSpace ℝ (Fin n)} (hθ : θ ∈ U)
    (hsmooth : ∀ ω : Ω, ContDiffOn ℝ 3 (fun θ' ↦ p θ' ω) U) :
    fderiv ℝ (klParamShift p θ) 0 = 0 := by
  have hdiff_θ : ∀ ω : Ω, DifferentiableAt ℝ (fun θ' ↦ p θ' ω) θ := fun ω ↦
    ((hsmooth ω).differentiableOn (by norm_num)).differentiableAt (hU.mem_nhds hθ)
  rw [(klParamShift_eventuallyEq_sum hU hp hθ).fderiv_eq]
  have hdiff_g :
      ∀ ω : Ω, DifferentiableAt ℝ (fun w ↦ klScalarKernel (p θ ω) (p (θ + w) ω)) 0 := by
    intro ω
    have hk : ContDiffAt ℝ 3 (klScalarKernel (p θ ω)) (p (θ + 0) ω) := by
      rw [add_zero]; exact contDiffAt_klScalarKernel (hp.ne_zero hθ ω)
    exact (hk.comp 0 (contDiffAt_shift_prob hU hθ ω (hsmooth ω))).differentiableAt (by norm_num)
  rw [fderiv_sum_eq hdiff_g]
  have hterm :
      ∀ ω : Ω,
        fderiv ℝ (fun w ↦ klScalarKernel (p θ ω) (p (θ + w) ω)) 0 =
          fderiv ℝ (fun θ' ↦ p θ' ω) θ := by
    intro ω
    have hf := (contDiffAt_shift_prob hU hθ ω (hsmooth ω)).differentiableAt (by norm_num)
    have hk : HasDerivAt (klScalarKernel (p θ ω)) 1 (p (θ + 0) ω) := by
      rw [add_zero]
      simpa using hasDerivAt_klScalarKernel (c := p θ ω) (hp.ne_zero hθ ω)
    have hc := (hk.comp_hasFDerivAt 0 hf.hasFDerivAt).fderiv
    change fderiv ℝ (fun w ↦ klScalarKernel (p θ ω) (p (θ + w) ω)) 0 = _ at hc
    rw [hc, one_smul, fderiv_shift_prob_zero p θ ω (hdiff_θ ω)]
  simp_rw [hterm]
  exact sum_fderiv_prob_eq_zero hU hp hθ hdiff_θ

/-- Second Fréchet derivative (Hessian) of `klParamShift p θ` at `0` equals the quadratic bilinear
form induced by `fisherMatrixParam p θ`. -/
theorem fderiv_fderiv_klParamShift_zero_apply {n : ℕ} {Ω : Type*} [Fintype Ω]
    {U : Set (EuclideanSpace ℝ (Fin n))} {p : EuclideanSpace ℝ (Fin n) → Ω → ℝ}
    (hU : IsOpen U) (hp : IsPosProbFamily U p) {θ : EuclideanSpace ℝ (Fin n)} (hθ : θ ∈ U)
    (hsmooth : ∀ ω : Ω, ContDiffOn ℝ 3 (fun θ' ↦ p θ' ω) U)
    (w₁ w₂ : EuclideanSpace ℝ (Fin n)) :
    fderiv ℝ (fderiv ℝ (klParamShift p θ)) 0 w₁ w₂ =
      ∑ i : Fin n, ∑ j : Fin n, w₁ i * fisherMatrixParam p θ i j * w₂ j := by
  let g : Ω → EuclideanSpace ℝ (Fin n) → ℝ :=
    fun ω w ↦ klScalarKernel (p θ ω) (p (θ + w) ω)
  let f : Ω → EuclideanSpace ℝ (Fin n) → ℝ := fun ω w ↦ p (θ + w) ω
  have hf_cd2 : ∀ ω : Ω, ContDiffAt ℝ 2 (f ω) 0 := fun ω ↦
    (contDiffAt_shift_prob hU hθ ω (hsmooth ω)).of_le (by norm_num : (2 : WithTop ℕ∞) ≤ 3)
  have hg_cd2 : ∀ ω : Ω, ContDiffAt ℝ 2 (g ω) 0 := by
    intro ω
    have hk : ContDiffAt ℝ 2 (klScalarKernel (p θ ω)) (f ω 0) := by
      change ContDiffAt ℝ 2 (klScalarKernel (p θ ω)) (p (θ + 0) ω)
      rw [add_zero]
      exact (contDiffAt_klScalarKernel (hp.ne_zero hθ ω)).of_le
        (by norm_num : (2 : WithTop ℕ∞) ≤ 3)
    exact hk.comp 0 (hf_cd2 ω)
  have hfderiv1 : fderiv ℝ (klParamShift p θ) =ᶠ[𝓝 0] fun w ↦ ∑ ω : Ω, fderiv ℝ (g ω) w := by
    refine (klParamShift_eventuallyEq_sum hU hp hθ).fderiv.trans ?_
    have hall : ∀ ω : Ω, ∀ᶠ w in 𝓝 (0 : EuclideanSpace ℝ (Fin n)), DifferentiableAt ℝ (g ω) w :=
      fun ω ↦ ((hg_cd2 ω).eventually (by simp)).mp
        (Filter.Eventually.of_forall fun _ hw ↦ hw.differentiableAt (by norm_num))
    filter_upwards [Filter.eventually_all.mpr hall] with w hw
    exact fderiv_sum_eq hw
  have hfderiv2 :
      fderiv ℝ (fderiv ℝ (klParamShift p θ)) 0 = ∑ ω : Ω, fderiv ℝ (fderiv ℝ (g ω)) 0 := by
    rw [hfderiv1.fderiv_eq]
    exact fderiv_sum_eq fun ω ↦ ((hg_cd2 ω).hasFDerivAt_fderiv le_rfl).differentiableAt
  rw [hfderiv2]
  simp only [FunLike.coe_sum, Finset.sum_apply]
  have hterm :
      ∀ ω : Ω,
        fderiv ℝ (fderiv ℝ (g ω)) 0 w₁ w₂ =
          (fderiv ℝ (fun θ' ↦ p θ' ω) θ w₁ * fderiv ℝ (fun θ' ↦ p θ' ω) θ w₂) * (p θ ω)⁻¹ +
            fderiv ℝ (fderiv ℝ (f ω)) 0 w₁ w₂ := by
    intro ω
    have hk2 : ContDiffAt ℝ 2 (klScalarKernel (p θ ω)) (f ω 0) := by
      change ContDiffAt ℝ 2 (klScalarKernel (p θ ω)) (p (θ + 0) ω)
      rw [add_zero]
      exact (contDiffAt_klScalarKernel (hp.ne_zero hθ ω)).of_le
        (by norm_num : (2 : WithTop ℕ∞) ≤ 3)
    have hcomp := TauCeti.fderiv_fderiv_scalar_comp_apply hk2 (hf_cd2 ω) w₁ w₂
    have hf_diff : DifferentiableAt ℝ (fun θ' ↦ p θ' ω) θ :=
      ((hsmooth ω).differentiableOn (by norm_num)).differentiableAt (hU.mem_nhds hθ)
    change fderiv ℝ (fderiv ℝ (klScalarKernel (p θ ω) ∘ f ω)) 0 w₁ w₂ = _
    rw [hcomp, show f ω 0 = p θ ω by simp [f], fderiv_shift_prob_zero p θ ω hf_diff,
      deriv_klScalarKernel_self (hp.ne_zero hθ ω),
      iteratedDeriv_two_klScalarKernel_self (hp.ne_zero hθ ω)]
    simp [smul_eq_mul]
  simp_rw [hterm, Finset.sum_add_distrib]
  have hsum_f_zero : ∑ ω : Ω, fderiv ℝ (fderiv ℝ (f ω)) 0 w₁ w₂ = 0 := by
    have hev_sum : (fun w ↦ ∑ ω : Ω, f ω w) =ᶠ[𝓝 0] fun _ ↦ (1 : ℝ) := by
      filter_upwards [(hU.preimage (continuous_const.add continuous_id)).mem_nhds
        (by simpa using hθ)] with w hw
      exact hp.sum_eq_one hw
    have hf1 :
        fderiv ℝ (fun w ↦ ∑ ω : Ω, f ω w) =ᶠ[𝓝 0] fun w ↦ ∑ ω : Ω, fderiv ℝ (f ω) w := by
      have hall : ∀ ω : Ω, ∀ᶠ w in 𝓝 (0 : EuclideanSpace ℝ (Fin n)), DifferentiableAt ℝ (f ω) w :=
        fun ω ↦ ((hf_cd2 ω).eventually (by simp)).mp
          (Filter.Eventually.of_forall fun _ hw ↦ hw.differentiableAt (by norm_num))
      filter_upwards [Filter.eventually_all.mpr hall] with w hw
      exact fderiv_sum_eq hw
    have hf2 :
        fderiv ℝ (fderiv ℝ (fun w ↦ ∑ ω : Ω, f ω w)) 0 = ∑ ω : Ω, fderiv ℝ (fderiv ℝ (f ω)) 0 := by
      rw [hf1.fderiv_eq]
      exact fderiv_sum_eq fun ω ↦ ((hf_cd2 ω).hasFDerivAt_fderiv le_rfl).differentiableAt
    have hc1 : fderiv ℝ (fun w ↦ ∑ ω : Ω, f ω w) =ᶠ[𝓝 0]
        fun _ ↦ (0 : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) :=
      hev_sum.fderiv.trans (Filter.Eventually.of_forall fun _ ↦ by simp)
    have hclm : ∑ ω : Ω, fderiv ℝ (fderiv ℝ (f ω)) 0 = 0 := by
      rw [← hf2, hc1.fderiv_eq]; simp
    simpa using DFunLike.congr_fun (DFunLike.congr_fun hclm w₁) w₂
  rw [hsum_f_zero, add_zero]
  have hw_expand :
      ∀ (L : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) (v : EuclideanSpace ℝ (Fin n)),
        L v = ∑ i : Fin n, v i * L (EuclideanSpace.single i 1) := by
    intro L v
    have hv : ∑ i : Fin n, v i • EuclideanSpace.single i (1 : ℝ) = v := by
      simpa [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply] using
        (EuclideanSpace.basisFun (Fin n) ℝ).sum_repr v
    conv_lhs => rw [← hv]
    rw [map_sum]; simp [smul_eq_mul]
  have hlog_eq :
      ∀ ω : Ω,
        (fderiv ℝ (fun θ' ↦ p θ' ω) θ w₁ * fderiv ℝ (fun θ' ↦ p θ' ω) θ w₂) * (p θ ω)⁻¹ =
          p θ ω * fderiv ℝ (fun θ' ↦ Real.log (p θ' ω)) θ w₁ *
            fderiv ℝ (fun θ' ↦ Real.log (p θ' ω)) θ w₂ := by
    intro ω
    have hf_diff : DifferentiableAt ℝ (fun θ' ↦ p θ' ω) θ :=
      ((hsmooth ω).differentiableOn (by norm_num)).differentiableAt (hU.mem_nhds hθ)
    have hne : p θ ω ≠ 0 := hp.ne_zero hθ ω
    rw [fderiv_log_prob p θ ω hne hf_diff, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul]
    field_simp [hne]
  simp_rw [hlog_eq, hw_expand _ w₁, hw_expand _ w₂, fisherMatrixParam_apply]
  calc
    ∑ ω : Ω, p θ ω *
        (∑ i : Fin n, w₁ i * fderiv ℝ (fun θ' ↦ Real.log (p θ' ω)) θ (EuclideanSpace.single i 1)) *
        (∑ j : Fin n, w₂ j * fderiv ℝ (fun θ' ↦ Real.log (p θ' ω)) θ (EuclideanSpace.single j 1))
      = ∑ ω : Ω, ∑ i : Fin n, ∑ j : Fin n,
          w₁ i * (p θ ω * fderiv ℝ (fun θ' ↦ Real.log (p θ' ω)) θ (EuclideanSpace.single i 1) *
            fderiv ℝ (fun θ' ↦ Real.log (p θ' ω)) θ (EuclideanSpace.single j 1)) * w₂ j := by
        refine Finset.sum_congr rfl fun ω _ ↦ ?_
        rw [mul_assoc, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.mul_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ ↦ by ring
    _ = ∑ i : Fin n, ∑ j : Fin n, ∑ ω : Ω,
          w₁ i * (p θ ω * fderiv ℝ (fun θ' ↦ Real.log (p θ' ω)) θ (EuclideanSpace.single i 1) *
            fderiv ℝ (fun θ' ↦ Real.log (p θ' ω)) θ (EuclideanSpace.single j 1)) * w₂ j := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.sum_comm]
    _ = ∑ i : Fin n, ∑ j : Fin n,
          w₁ i * (∑ ω : Ω, p θ ω *
            fderiv ℝ (fun θ' ↦ Real.log (p θ' ω)) θ (EuclideanSpace.single i 1) *
            fderiv ℝ (fun θ' ↦ Real.log (p θ' ω)) θ (EuclideanSpace.single j 1)) * w₂ j := by
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Finset.mul_sum, Finset.sum_mul]

/-- Second-order Taylor expansion of the Kullback–Leibler divergence:
$\mathrm{KL}(p(\theta + w) \Vert p(\theta)) - \frac{1}{2} w^{\mathsf{T}} F(\theta) w = O(\|w\|^3)$
as $w \to 0$ for any $C^3$ positive probability family on an open set `U`. -/
theorem klDiv_shift_sub_half_fisher_isBigO {n : ℕ} {Ω : Type*} [Fintype Ω]
    {U : Set (EuclideanSpace ℝ (Fin n))} {p : EuclideanSpace ℝ (Fin n) → Ω → ℝ}
    (hU : IsOpen U) (hp : IsPosProbFamily U p) {θ : EuclideanSpace ℝ (Fin n)} (hθ : θ ∈ U)
    (hsmooth : ∀ ω : Ω, ContDiffOn ℝ 3 (fun θ' ↦ p θ' ω) U) :
    (fun w : EuclideanSpace ℝ (Fin n) ↦
      klParamShift p θ w -
        (1 / 2 : ℝ) * ∑ i : Fin n, ∑ j : Fin n, w i * fisherMatrixParam p θ i j * w j)
      =O[𝓝 0] (fun w ↦ ‖w‖ ^ 3) := by
  let H : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ :=
    fderiv ℝ (fderiv ℝ (klParamShift p θ)) 0
  let q : EuclideanSpace ℝ (Fin n) → ℝ := fun w ↦ (1 / 2 : ℝ) * H w w
  have hkl_cd : ContDiffAt ℝ 3 (klParamShift p θ) 0 :=
    contDiffAt_klParamShift_zero hU hp hθ hsmooth
  have hsymm : ∀ v₁ v₂ : EuclideanSpace ℝ (Fin n), H v₁ v₂ = H v₂ v₁ :=
    (hkl_cd.isSymmSndFDerivAt (by norm_num)).eq
  have hq_eq :
      ∀ w : EuclideanSpace ℝ (Fin n),
        q w = (1 / 2 : ℝ) * ∑ i : Fin n, ∑ j : Fin n, w i * fisherMatrixParam p θ i j * w j :=
    fun w ↦ by simp [q, H, fderiv_fderiv_klParamShift_zero_apply hU hp hθ hsmooth w w]
  have hbilin : IsBoundedBilinearMap ℝ (fun r : EuclideanSpace ℝ (Fin n) ×
      EuclideanSpace ℝ (Fin n) ↦ H r.1 r.2) := H.isBoundedBilinearMap
  have hq_smooth : ContDiff ℝ 3 q :=
    contDiff_const.mul (hbilin.contDiff.comp (contDiff_id.prodMk contDiff_id))
  have hq_fderiv : ∀ w : EuclideanSpace ℝ (Fin n), fderiv ℝ q w = H w := by
    intro w
    have hdiag := (hasFDerivAt_id (𝕜 := ℝ) w).prodMk (hasFDerivAt_id (𝕜 := ℝ) w)
    have hb := HasFDerivAt.comp
      (g := fun r : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦ H r.1 r.2)
      (f := fun x : EuclideanSpace ℝ (Fin n) ↦ (x, x)) w (hbilin.hasFDerivAt (w, w)) hdiag
    have hhalf := (hb.const_mul (1 / 2 : ℝ)).fderiv
    change fderiv ℝ q w = _ at hhalf
    rw [hhalf]
    ext v
    simp only [smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.id_apply, IsBoundedBilinearMap.deriv_apply, smul_eq_mul]
    rw [hsymm v w]
    ring
  let rem : EuclideanSpace ℝ (Fin n) → ℝ := klParamShift p θ - q
  have hrem_cd : ContDiffAt ℝ 3 rem 0 := hkl_cd.sub hq_smooth.contDiffAt
  have hrem0 : rem 0 = 0 := by simp [rem, q]
  have hrem1 : fderiv ℝ rem 0 = 0 := by
    have hd1 : DifferentiableAt ℝ (klParamShift p θ) 0 := hkl_cd.differentiableAt (by norm_num)
    have hd2 : DifferentiableAt ℝ q 0 := hq_smooth.contDiffAt.differentiableAt (by norm_num)
    rw [show rem = klParamShift p θ - q from rfl, fderiv_sub hd1 hd2,
      fderiv_klParamShift_zero hU hp hθ hsmooth, hq_fderiv 0, map_zero, sub_self]
  have hrem2 : fderiv ℝ (fderiv ℝ rem) 0 = 0 := by
    have hev_rem1 : fderiv ℝ rem =ᶠ[𝓝 0] fderiv ℝ (klParamShift p θ) - fderiv ℝ q := by
      have hall : ∀ᶠ w in 𝓝 (0 : EuclideanSpace ℝ (Fin n)),
          DifferentiableAt ℝ (klParamShift p θ) w :=
        (hkl_cd.eventually (by simp)).mp
          (Filter.Eventually.of_forall fun _ hw ↦ hw.differentiableAt (by norm_num))
      filter_upwards [hall] with w hw
      exact fderiv_sub hw (hq_smooth.contDiffAt.differentiableAt (by norm_num))
    rw [hev_rem1.fderiv_eq]
    have hd1 :=
      ((hkl_cd.of_le (by norm_num : (2 : WithTop ℕ∞) ≤ 3)).hasFDerivAt_fderiv le_rfl)
    have hd2 : HasFDerivAt (fderiv ℝ q) H 0 := by
      rw [funext hq_fderiv]
      exact H.hasFDerivAt
    rw [(hd1.sub hd2).fderiv, sub_self]
  have hfinal := isBigO_norm_pow_three_of_contDiffAt_three hrem_cd hrem0 hrem1 hrem2
  refine hfinal.congr' (Filter.Eventually.of_forall fun w ↦ ?_) Filter.EventuallyEq.rfl
  simp [rem, hq_eq w]

/-! ### Concrete Smooth Logistic Bernoulli Witness -/

/-- Smooth 1-parameter logistic Bernoulli probability family on `Fin 2`:
$p_0(\theta) = (1 + e^{\theta_0})^{-1}$ and $p_1(\theta) = e^{\theta_0}(1 + e^{\theta_0})^{-1}$. -/
noncomputable def bernoulliLogisticFamily (θ : EuclideanSpace ℝ (Fin 1)) (ω : Fin 2) : ℝ :=
  if ω = 0 then (1 + Real.exp (θ 0))⁻¹ else Real.exp (θ 0) * (1 + Real.exp (θ 0))⁻¹

lemma bernoulliLogisticFamily_def (θ : EuclideanSpace ℝ (Fin 1)) (ω : Fin 2) :
    bernoulliLogisticFamily θ ω =
      if ω = 0 then (1 + Real.exp (θ 0))⁻¹ else Real.exp (θ 0) * (1 + Real.exp (θ 0))⁻¹ := by
  rfl

@[simp]
lemma bernoulliLogisticFamily_zero (θ : EuclideanSpace ℝ (Fin 1)) :
    bernoulliLogisticFamily θ 0 = (1 + Real.exp (θ 0))⁻¹ := by
  rfl

@[simp]
lemma bernoulliLogisticFamily_one (θ : EuclideanSpace ℝ (Fin 1)) :
    bernoulliLogisticFamily θ 1 = Real.exp (θ 0) * (1 + Real.exp (θ 0))⁻¹ := by
  rfl

/-- `bernoulliLogisticFamily` satisfies `IsPosProbFamily` on all of `EuclideanSpace ℝ (Fin 1)`. -/
theorem isPosProbFamily_bernoulliLogisticFamily :
    IsPosProbFamily Set.univ bernoulliLogisticFamily := by
  intro θ _
  have hden : 0 < 1 + Real.exp (θ 0) := by positivity
  refine ⟨fun ω ↦ ?_, ?_⟩
  · rcases Fin.exists_fin_two.mp ⟨ω, rfl⟩ with rfl | rfl
    · rw [bernoulliLogisticFamily_zero]; positivity
    · rw [bernoulliLogisticFamily_one]; positivity
  · rw [Fin.sum_univ_two, bernoulliLogisticFamily_zero, bernoulliLogisticFamily_one]
    field_simp [hden.ne']

/-- Smoothness (`ContDiffOn ℝ 3`) of `bernoulliLogisticFamily` on `Set.univ`. -/
theorem contDiffOn_bernoulliLogisticFamily (ω : Fin 2) :
    ContDiffOn ℝ 3 (fun θ : EuclideanSpace ℝ (Fin 1) ↦ bernoulliLogisticFamily θ ω) Set.univ := by
  let proj0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)
  have hcoord : ContDiff ℝ 3 (fun θ : EuclideanSpace ℝ (Fin 1) ↦ θ 0) := proj0.contDiff
  have hexp : ContDiff ℝ 3 (fun θ : EuclideanSpace ℝ (Fin 1) ↦ Real.exp (θ 0)) :=
    Real.contDiff_exp.comp hcoord
  have hden : ContDiff ℝ 3 (fun θ : EuclideanSpace ℝ (Fin 1) ↦ (1 + Real.exp (θ 0))⁻¹) :=
    (contDiff_const.add hexp).inv fun _ ↦ by positivity
  fin_cases ω
  · simpa [bernoulliLogisticFamily_zero] using hden.contDiffOn
  · simpa [bernoulliLogisticFamily_one] using (hexp.mul hden).contDiffOn

/-- Explicit strictly positive Fisher information
$F_{00}(\theta) = e^{\theta_0} / (1 + e^{\theta_0})^2 > 0$ of `bernoulliLogisticFamily`. -/
theorem fisherMatrixParam_bernoulliLogisticFamily (θ : EuclideanSpace ℝ (Fin 1)) :
    fisherMatrixParam bernoulliLogisticFamily θ 0 0 =
      Real.exp (θ 0) / (1 + Real.exp (θ 0)) ^ 2 ∧
      0 < fisherMatrixParam bernoulliLogisticFamily θ 0 0 := by
  let e0 : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  let proj0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)
  have hden_pos : 0 < 1 + Real.exp (θ 0) := by positivity
  have hlog_1d : HasDerivAt (fun t : ℝ ↦ Real.log (1 + Real.exp t))
      ((1 + Real.exp (θ 0))⁻¹ * Real.exp (θ 0)) (θ 0) := by
    have h1 : HasDerivAt (fun t : ℝ ↦ 1 + Real.exp t) (Real.exp (θ 0)) (θ 0) := by
      simpa using (Real.hasDerivAt_exp (θ 0)).const_add 1
    simpa [div_eq_inv_mul] using h1.log hden_pos.ne'
  have hlog_den := hlog_1d.comp_hasFDerivAt θ proj0.hasFDerivAt
  have hlog0_eq :
      (fun θ' : EuclideanSpace ℝ (Fin 1) ↦ Real.log (bernoulliLogisticFamily θ' 0)) =
        fun θ' ↦ -Real.log (1 + Real.exp (θ' 0)) := by
    ext θ'; simp [Real.log_inv]
  have hlog1_eq :
      (fun θ' : EuclideanSpace ℝ (Fin 1) ↦ Real.log (bernoulliLogisticFamily θ' 1)) =
        fun θ' ↦ proj0 θ' - Real.log (1 + Real.exp (θ' 0)) := by
    ext θ'
    have hd : 0 < 1 + Real.exp (θ' 0) := by positivity
    rw [bernoulliLogisticFamily_one, Real.log_mul (Real.exp_pos _).ne' (inv_ne_zero hd.ne'),
      Real.log_exp, Real.log_inv, sub_eq_add_neg]
    rfl
  have hf0 :
      fderiv ℝ (fun θ' ↦ Real.log (bernoulliLogisticFamily θ' 0)) θ e0 =
        -Real.exp (θ 0) / (1 + Real.exp (θ 0)) := by
    have hneg := hlog_den.neg.fderiv
    change fderiv ℝ (fun θ' ↦ -Real.log (1 + Real.exp (θ' 0))) θ = _ at hneg
    rw [hlog0_eq, hneg]
    simp [e0, proj0, div_eq_inv_mul]
  have hf1 :
      fderiv ℝ (fun θ' ↦ Real.log (bernoulliLogisticFamily θ' 1)) θ e0 =
        1 - Real.exp (θ 0) / (1 + Real.exp (θ 0)) := by
    have hsub := (proj0.hasFDerivAt.sub hlog_den).fderiv
    change fderiv ℝ (fun θ' ↦ proj0 θ' - Real.log (1 + Real.exp (θ' 0))) θ = _ at hsub
    rw [hlog1_eq, hsub]
    simp [e0, proj0, div_eq_inv_mul]
  have hval :
      fisherMatrixParam bernoulliLogisticFamily θ 0 0 =
        Real.exp (θ 0) / (1 + Real.exp (θ 0)) ^ 2 := by
    rw [fisherMatrixParam_apply, Fin.sum_univ_two]
    change bernoulliLogisticFamily θ 0 *
        fderiv ℝ (fun θ' ↦ Real.log (bernoulliLogisticFamily θ' 0)) θ e0 *
        fderiv ℝ (fun θ' ↦ Real.log (bernoulliLogisticFamily θ' 0)) θ e0 +
      bernoulliLogisticFamily θ 1 *
        fderiv ℝ (fun θ' ↦ Real.log (bernoulliLogisticFamily θ' 1)) θ e0 *
        fderiv ℝ (fun θ' ↦ Real.log (bernoulliLogisticFamily θ' 1)) θ e0 = _
    rw [hf0, hf1, bernoulliLogisticFamily_zero, bernoulliLogisticFamily_one]
    field_simp [hden_pos.ne']
    ring
  exact ⟨hval, hval ▸ by positivity⟩

end Papers.arxiv_2312_14807

end
