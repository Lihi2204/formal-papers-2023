module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: R. Fioresi, F. Zanchetta, "Deep Learning
   and Geometric Deep Learning: an introduction for mathematicians and physicists",
   arXiv:2305.05601 (v1), https://arxiv.org/abs/2305.05601v1. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Papers.arxiv_2305_05601.Classification

import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import TauCeti.Analysis.Calculus.Taylor.Basic

/-!
# Fisher Information Matrix and Information Geometry

Formalization of Appendix A ("Fisher matrix and Information Geometry", `dl-notes2.tex`
lines 1723–1997) of R. Fioresi and F. Zanchetta, *Deep Learning and Geometric Deep Learning:
an introduction for mathematicians and physicists* (`arXiv:2305.05601v1`), proved entirely
under standard Lean axioms:

1. **Information loss, expected loss, and Kullback–Leibler divergence**:
   - `infoLoss`, `expectedInfoLoss`, and their connection to `crossEntropy`, `oneHotDist`,
     `negShannonEntropy`, and `klDivergence` (`InformationTheory.discreteKLDiv`) via
     `expectedInfoLoss_eq_crossEntropy`, `klDivergence_eq_expectedInfoLoss_add_entropy`,
     `klDivergence_oneHotDist_eq_expectedInfoLoss`, and `klDivergence_single_eq_expectedInfoLoss`.
2. **Fisher information matrix, symmetry, and positive semidefiniteness**:
   - `partialParam`, `paramGrad`, `paramHessian`, `fisherMatrix`, and `totalFisherMatrix`.
   - `fisherMatrix_transpose`, `fisherMatrix_isSymm`, `dotProduct_fisherMatrix_mulVec`,
     `dotProduct_fisherMatrix_mulVec_nonneg`, `fisherMatrix_posSemidef`, and
     `totalFisherMatrix_posSemidef`.
3. **Strict class-count rank bound**:
   - `mem_ker_fisherMatrix_mulVecLin_iff`, `fisherMatrix_rank_eq_finrank_span_scoreGrad`,
     `fisherMatrix_rank_le`, `sum_smul_scoreGrad_eq_zero`, `not_linearIndependent_scoreGrad`,
     and `fisherMatrix_rank_lt` proving $\mathrm{rank}\, F(w) < C$.
4. **Covariance of information-loss gradients**:
   - `sum_smul_paramGrad_infoLoss_eq_zero`, `discreteCovMatrix`, and
     `fisherMatrix_eq_discreteCovMatrix_infoLossGrad`.
5. **Second-order Kullback–Leibler Taylor expansion and expected Hessian identity**:
   - `klDivergence_taylor_second_order` (and `klDivergence_taylor_second_order_euclidean`) and
     `fisherMatrix_eq_sum_hessian_infoLoss` ($F(w) = \mathbb{E}_p[\mathbb{H}(I(w))]$).
6. **Concrete non-vacuity witnesses**:
   - Binary softmax models `logisticSoftmaxProb` (`C = 2, P = 1`) and `softmax2Prob`
     (`C = 2, P = 2`) with $\mathrm{rank}\, F(0) = 1 < 2$.
-/

public section

namespace Papers.arxiv_2305_05601

open Matrix
open scoped BigOperators ContDiff

/-! ## Information Loss, Expected Loss, and Kullback–Leibler Divergence -/

/-- Pointwise information loss $-\log p_i(w)$ associated with class $i$ at parameter vector $w$. -/
noncomputable def infoLoss {C P : ℕ} (p : Fin C → (Fin P → ℝ) → ℝ)
    (i : Fin C) (w : Fin P → ℝ) : ℝ :=
  -Real.log (p i w)

/-- Unapplied unfolding of `infoLoss`. -/
theorem infoLoss_def {C P : ℕ} (p : Fin C → (Fin P → ℝ) → ℝ) (i : Fin C) :
    infoLoss p i = fun w ↦ -Real.log (p i w) := by rfl

/-- Evaluation formula for `infoLoss`. -/
@[simp]
theorem infoLoss_apply {C P : ℕ} (p : Fin C → (Fin P → ℝ) → ℝ)
    (i : Fin C) (w : Fin P → ℝ) :
    infoLoss p i w = -Real.log (p i w) := by rfl

/-- For a positive normalized discrete probability distribution at $w$, the information loss of
every class is nonnegative. -/
theorem infoLoss_nonneg {C P : ℕ} {p : Fin C → (Fin P → ℝ) → ℝ} {w : Fin P → ℝ}
    (hp_pos : ∀ j : Fin C, 0 < p j w) (hp_sum : ∑ j : Fin C, p j w = 1) (i : Fin C) :
    0 ≤ infoLoss p i w := by
  rw [infoLoss_apply, Left.nonneg_neg_iff]
  have hle : p i w ≤ 1 := by
    rw [← hp_sum]
    exact Finset.single_le_sum (fun j _ ↦ (hp_pos j).le) (Finset.mem_univ i)
  exact Real.log_nonpos (hp_pos i).le hle

/-- Expected information loss $\sum_i q_i I_i(w)$ under a reference distribution $q$. -/
noncomputable def expectedInfoLoss {C P : ℕ} (q : Fin C → ℝ)
    (p : Fin C → (Fin P → ℝ) → ℝ) (w : Fin P → ℝ) : ℝ :=
  ∑ i : Fin C, q i * infoLoss p i w

/-- Unapplied unfolding of `expectedInfoLoss`. -/
theorem expectedInfoLoss_def {C P : ℕ} (q : Fin C → ℝ) (p : Fin C → (Fin P → ℝ) → ℝ) :
    expectedInfoLoss q p = fun w ↦ ∑ i : Fin C, q i * infoLoss p i w := by rfl

/-- Evaluation formula for `expectedInfoLoss`. -/
@[simp]
theorem expectedInfoLoss_apply {C P : ℕ} (q : Fin C → ℝ)
    (p : Fin C → (Fin P → ℝ) → ℝ) (w : Fin P → ℝ) :
    expectedInfoLoss q p w = ∑ i : Fin C, q i * infoLoss p i w := by rfl

/-- Cross-entropy representation $L(w) = -\sum_i q_i \log p_i(w)$ of `expectedInfoLoss`. -/
theorem expectedInfoLoss_eq_neg_sum_mul_log {C P : ℕ} (q : Fin C → ℝ)
    (p : Fin C → (Fin P → ℝ) → ℝ) (w : Fin P → ℝ) :
    expectedInfoLoss q p w = -∑ i : Fin C, q i * Real.log (p i w) := by
  simp [expectedInfoLoss_apply, infoLoss_apply, ← Finset.sum_neg_distrib]

/-- Agreement between `expectedInfoLoss` and `crossEntropy` from the classification loss model. -/
theorem expectedInfoLoss_eq_crossEntropy {C P : ℕ} (q : Fin C → ℝ)
    (p : Fin C → (Fin P → ℝ) → ℝ) (w : Fin P → ℝ) :
    expectedInfoLoss q p w = crossEntropy q (fun i ↦ p i w) := by
  rw [crossEntropy_apply, expectedInfoLoss_eq_neg_sum_mul_log]

/-- Under a point-mass ground-truth distribution concentrated at class $y$, the expected
information loss coincides with `infoLoss p y w`. -/
theorem expectedInfoLoss_single {C P : ℕ} (y : Fin C)
    (p : Fin C → (Fin P → ℝ) → ℝ) (w : Fin P → ℝ) :
    expectedInfoLoss (Pi.single y 1) p w = infoLoss p y w := by
  rw [expectedInfoLoss_apply, Finset.sum_eq_single y]
  · simp
  · intro i _ hi
    simp [Pi.single_eq_of_ne hi]
  · intro hy
    exact absurd (Finset.mem_univ y) hy

/-- The Kullback–Leibler divergence of any distribution from itself vanishes. -/
theorem klDivergence_self {C : ℕ} (q : Fin C → ℝ) :
    klDivergence q q = 0 := by
  simp

/-- Decomposition of $\mathrm{KL}(q \Vert p(\cdot, w))$ into expected information loss plus
$\sum_i q_i \log q_i$. -/
theorem klDivergence_eq_expectedInfoLoss_add_entropy {C P : ℕ} (q : Fin C → ℝ)
    {p : Fin C → (Fin P → ℝ) → ℝ} {w : Fin P → ℝ} (hp_pos : ∀ i : Fin C, 0 < p i w) :
    klDivergence q (fun i ↦ p i w) =
      expectedInfoLoss q p w + ∑ i : Fin C, q i * Real.log (q i) := by
  rw [klDivergence_eq_negShannonEntropy_add_crossEntropy q hp_pos,
    expectedInfoLoss_eq_crossEntropy, negShannonEntropy_apply, add_comm]

/-- Under a one-hot ground-truth distribution `oneHotDist y`, the negative Shannon entropy
vanishes and `klDivergence` equals `expectedInfoLoss`. -/
theorem klDivergence_oneHotDist_eq_expectedInfoLoss {C P : ℕ} (y : Fin C)
    {p : Fin C → (Fin P → ℝ) → ℝ} {w : Fin P → ℝ} (hp_pos : ∀ i : Fin C, 0 < p i w) :
    klDivergence (oneHotDist y) (fun i ↦ p i w) = expectedInfoLoss (oneHotDist y) p w := by
  rw [klDivergence_eq_expectedInfoLoss_add_entropy (oneHotDist y) hp_pos,
    ← negShannonEntropy_apply, negShannonEntropy_oneHotDist, add_zero]

/-- For `Pi.single y 1`, the negative Shannon entropy term vanishes and `klDivergence` equals
`expectedInfoLoss`. -/
theorem klDivergence_single_eq_expectedInfoLoss {C P : ℕ} (y : Fin C)
    {p : Fin C → (Fin P → ℝ) → ℝ} {w : Fin P → ℝ} (hp_pos : ∀ i : Fin C, 0 < p i w) :
    klDivergence (Pi.single y 1) (fun i ↦ p i w) = expectedInfoLoss (Pi.single y 1) p w := by
  have hone : (Pi.single y (1 : ℝ) : Fin C → ℝ) = oneHotDist y := by
    ext i
    by_cases hi : i = y
    · subst hi; simp
    · simp [hi]
  rw [hone]
  exact klDivergence_oneHotDist_eq_expectedInfoLoss y hp_pos

/-! ## Parameter Derivatives and the Fisher Information Matrix -/

/-- Partial derivative $\partial_{w_a} f(w)$ along coordinate $a$ of parameter space `Fin P → ℝ`. -/
noncomputable def partialParam {P : ℕ} (f : (Fin P → ℝ) → ℝ)
    (a : Fin P) (w : Fin P → ℝ) : ℝ :=
  fderiv ℝ f w (Pi.single a 1)

/-- Unapplied unfolding of `partialParam`. -/
theorem partialParam_def {P : ℕ} (f : (Fin P → ℝ) → ℝ) (a : Fin P) :
    partialParam f a = fun w ↦ fderiv ℝ f w (Pi.single a 1) := by rfl

/-- Evaluation formula for `partialParam`. -/
theorem partialParam_apply {P : ℕ} (f : (Fin P → ℝ) → ℝ) (a : Fin P) (w : Fin P → ℝ) :
    partialParam f a w = fderiv ℝ f w (Pi.single a 1) := by rfl

/-- Coordinate parameter gradient vector $\nabla_w f(w) \in \mathbb{R}^P$. -/
noncomputable def paramGrad {P : ℕ} (f : (Fin P → ℝ) → ℝ)
    (w : Fin P → ℝ) (a : Fin P) : ℝ :=
  partialParam f a w

/-- Unapplied unfolding of `paramGrad`. -/
theorem paramGrad_def {P : ℕ} (f : (Fin P → ℝ) → ℝ) (w : Fin P → ℝ) :
    paramGrad f w = fun a ↦ partialParam f a w := by rfl

/-- Evaluation formula for `paramGrad`. -/
@[simp]
theorem paramGrad_apply {P : ℕ} (f : (Fin P → ℝ) → ℝ) (w : Fin P → ℝ) (a : Fin P) :
    paramGrad f w a = partialParam f a w := by rfl

/-- Parameter Hessian matrix $\mathbb{H}(f)(w)_{ab} = \partial_{w_b} \partial_{w_a} f(w)$. -/
noncomputable def paramHessian {P : ℕ} (f : (Fin P → ℝ) → ℝ)
    (w : Fin P → ℝ) : Matrix (Fin P) (Fin P) ℝ :=
  Matrix.of fun a b ↦ partialParam (partialParam f a) b w

/-- Unapplied unfolding of `paramHessian`. -/
theorem paramHessian_def {P : ℕ} (f : (Fin P → ℝ) → ℝ) (w : Fin P → ℝ) :
    paramHessian f w = Matrix.of fun a b ↦ partialParam (partialParam f a) b w := by rfl

/-- Entrywise evaluation formula for `paramHessian`. -/
@[simp]
theorem paramHessian_apply {P : ℕ} (f : (Fin P → ℝ) → ℝ) (w : Fin P → ℝ) (a b : Fin P) :
    paramHessian f w a b = partialParam (partialParam f a) b w := by rfl

/-- Fisher information matrix
$F_{ab}(w) = \sum_{i} p_i(w)\, \partial_{w_a} \log p_i(w)\, \partial_{w_b} \log p_i(w)$ of a
parameterized discrete probability model. -/
noncomputable def fisherMatrix {C P : ℕ} (p : Fin C → (Fin P → ℝ) → ℝ)
    (w : Fin P → ℝ) : Matrix (Fin P) (Fin P) ℝ :=
  Matrix.of fun a b ↦
    ∑ i : Fin C, p i w * partialParam (fun w' ↦ Real.log (p i w')) a w *
      partialParam (fun w' ↦ Real.log (p i w')) b w

/-- Unapplied unfolding of `fisherMatrix`. -/
theorem fisherMatrix_def {C P : ℕ} (p : Fin C → (Fin P → ℝ) → ℝ) (w : Fin P → ℝ) :
    fisherMatrix p w = Matrix.of fun a b ↦
      ∑ i : Fin C, p i w * partialParam (fun w' ↦ Real.log (p i w')) a w *
        partialParam (fun w' ↦ Real.log (p i w')) b w := by rfl

/-- Entrywise evaluation formula for `fisherMatrix`. -/
@[simp]
theorem fisherMatrix_apply {C P : ℕ} (p : Fin C → (Fin P → ℝ) → ℝ)
    (w : Fin P → ℝ) (a b : Fin P) :
    fisherMatrix p w a b =
      ∑ i : Fin C, p i w * partialParam (fun w' ↦ Real.log (p i w')) a w *
        partialParam (fun w' ↦ Real.log (p i w')) b w := by rfl

/-- Outer-product expectation representation
$F(w) = \sum_i p_i(w)\, \nabla_w \log p_i(w) (\nabla_w \log p_i(w))^T$. -/
theorem fisherMatrix_eq_sum_vecMulVec {C P : ℕ} (p : Fin C → (Fin P → ℝ) → ℝ)
    (w : Fin P → ℝ) :
    fisherMatrix p w =
      ∑ i : Fin C, p i w •
        Matrix.vecMulVec (paramGrad (fun w' ↦ Real.log (p i w')) w)
          (paramGrad (fun w' ↦ Real.log (p i w')) w) := by
  ext a b
  simp [Matrix.sum_apply, Matrix.vecMulVec_apply, mul_assoc]

/-- Dataset-summed Fisher information matrix $F(w) = \sum_{k} F(x_k, w)$ over a finite sample
`xs : Fin N → X`. -/
noncomputable def totalFisherMatrix {X : Type*} {N C P : ℕ}
    (p : X → Fin C → (Fin P → ℝ) → ℝ) (xs : Fin N → X)
    (w : Fin P → ℝ) : Matrix (Fin P) (Fin P) ℝ :=
  ∑ k : Fin N, fisherMatrix (fun i w' ↦ p (xs k) i w') w

/-- Unapplied unfolding of `totalFisherMatrix`. -/
theorem totalFisherMatrix_def {X : Type*} {N C P : ℕ}
    (p : X → Fin C → (Fin P → ℝ) → ℝ) (xs : Fin N → X) (w : Fin P → ℝ) :
    totalFisherMatrix p xs w = ∑ k : Fin N, fisherMatrix (fun i w' ↦ p (xs k) i w') w := by rfl

/-- Entrywise evaluation formula for `totalFisherMatrix`. -/
@[simp]
theorem totalFisherMatrix_apply {X : Type*} {N C P : ℕ}
    (p : X → Fin C → (Fin P → ℝ) → ℝ) (xs : Fin N → X) (w : Fin P → ℝ) (a b : Fin P) :
    totalFisherMatrix p xs w a b =
      ∑ k : Fin N, fisherMatrix (fun i w' ↦ p (xs k) i w') w a b := by
  simp only [totalFisherMatrix_def, Matrix.sum_apply]

/-! ## Symmetry and Positive Semidefiniteness of the Fisher Matrix -/

/-- The Fisher information matrix is symmetric: $F(w)^T = F(w)$. -/
@[simp]
theorem fisherMatrix_transpose {C P : ℕ} (p : Fin C → (Fin P → ℝ) → ℝ) (w : Fin P → ℝ) :
    (fisherMatrix p w)ᵀ = fisherMatrix p w := by
  ext a b
  simp only [transpose_apply, fisherMatrix_apply]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- `Matrix.IsSymm` formulation of the symmetry of `fisherMatrix`. -/
theorem fisherMatrix_isSymm {C P : ℕ} (p : Fin C → (Fin P → ℝ) → ℝ) (w : Fin P → ℝ) :
    (fisherMatrix p w).IsSymm :=
  fisherMatrix_transpose p w

/-- Quadratic form identity
$u^T F(w) u = \sum_i p_i(w) \langle \nabla_w \log p_i(w), u \rangle^2$. -/
theorem dotProduct_fisherMatrix_mulVec {C P : ℕ} (p : Fin C → (Fin P → ℝ) → ℝ)
    (w u : Fin P → ℝ) :
    dotProduct u (fisherMatrix p w *ᵥ u) =
      ∑ i : Fin C,
        p i w * (dotProduct (paramGrad (fun w' ↦ Real.log (p i w')) w) u) ^ 2 := by
  simp only [dotProduct, mulVec, fisherMatrix_apply, paramGrad_apply]
  have h1 : (∑ a : Fin P, u a * ∑ b : Fin P,
        (∑ i : Fin C, p i w * partialParam (fun w' ↦ Real.log (p i w')) a w *
          partialParam (fun w' ↦ Real.log (p i w')) b w) * u b) =
      ∑ a : Fin P, ∑ i : Fin C, ∑ b : Fin P,
        p i w * (partialParam (fun w' ↦ Real.log (p i w')) a w * u a) *
          (partialParam (fun w' ↦ Real.log (p i w')) b w * u b) := by
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.mul_sum, Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [h1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [sq, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun b _ ↦ by ring

/-- Nonnegativity of the quadratic form $u^T F(w) u \ge 0$ when all class probabilities at $w$
are positive. -/
theorem dotProduct_fisherMatrix_mulVec_nonneg {C P : ℕ} {p : Fin C → (Fin P → ℝ) → ℝ}
    {w : Fin P → ℝ} (hp_pos : ∀ i : Fin C, 0 < p i w) (u : Fin P → ℝ) :
    0 ≤ dotProduct u (fisherMatrix p w *ᵥ u) := by
  rw [dotProduct_fisherMatrix_mulVec]
  exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (hp_pos i).le (sq_nonneg _)

/-- The Fisher information matrix is positive semidefinite (`Matrix.PosSemidef`). -/
theorem fisherMatrix_posSemidef {C P : ℕ} {p : Fin C → (Fin P → ℝ) → ℝ}
    {w : Fin P → ℝ} (hp_pos : ∀ i : Fin C, 0 < p i w) :
    (fisherMatrix p w).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun u ↦ ?_
  · simp [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
  · simpa using dotProduct_fisherMatrix_mulVec_nonneg hp_pos u

/-- The dataset-summed Fisher matrix is positive semidefinite. -/
theorem totalFisherMatrix_posSemidef {X : Type*} {N C P : ℕ}
    {p : X → Fin C → (Fin P → ℝ) → ℝ} {xs : Fin N → X} {w : Fin P → ℝ}
    (hp_pos : ∀ k i, 0 < p (xs k) i w) :
    (totalFisherMatrix p xs w).PosSemidef :=
  Matrix.posSemidef_sum Finset.univ fun k _ ↦ fisherMatrix_posSemidef (hp_pos k)

/-! ## Score Identity and Strict Class-Count Rank Bound -/

/-- Logarithmic derivative identity $\partial_{w_a} \log p_i(w) = \partial_{w_a} p_i(w) / p_i(w)$
for a positive differentiable probability branch. -/
theorem partialParam_log_prob {C P : ℕ} {p : Fin C → (Fin P → ℝ) → ℝ}
    {i : Fin C} {w : Fin P → ℝ} (hp_pos : 0 < p i w)
    (hdiff : DifferentiableAt ℝ (p i) w) (a : Fin P) :
    partialParam (fun w' ↦ Real.log (p i w')) a w = partialParam (p i) a w / p i w := by
  have hlog : HasFDerivAt (fun w' ↦ Real.log (p i w'))
      ((p i w)⁻¹ • fderiv ℝ (p i) w) w :=
    hdiff.hasFDerivAt.log hp_pos.ne'
  simp [partialParam_apply, hlog.fderiv, div_eq_inv_mul]

/-- Vector score identity $p_i(w) \nabla_w \log p_i(w) = \nabla_w p_i(w)$. -/
theorem smul_scoreGrad_eq_paramGrad {C P : ℕ} {p : Fin C → (Fin P → ℝ) → ℝ}
    {i : Fin C} {w : Fin P → ℝ} (hp_pos : 0 < p i w)
    (hdiff : DifferentiableAt ℝ (p i) w) :
    p i w • paramGrad (fun w' ↦ Real.log (p i w')) w = paramGrad (p i) w := by
  ext a
  simp only [Pi.smul_apply, smul_eq_mul, paramGrad_apply, partialParam_log_prob hp_pos hdiff a]
  exact mul_div_cancel₀ _ hp_pos.ne'

/-- Normalization $\sum_i p_i(w') = 1$ implies $\sum_i \nabla_w p_i(w) = 0$. -/
theorem sum_paramGrad_prob_eq_zero {C P : ℕ} {p : Fin C → (Fin P → ℝ) → ℝ}
    {w : Fin P → ℝ} (hp_sum : ∀ w', ∑ i : Fin C, p i w' = 1)
    (hdiff : ∀ i : Fin C, DifferentiableAt ℝ (p i) w) :
    ∑ i : Fin C, paramGrad (p i) w = 0 := by
  ext a
  simp only [Finset.sum_apply, Pi.zero_apply, paramGrad_apply, partialParam_apply]
  have hfsum : fderiv ℝ (fun w' ↦ ∑ i : Fin C, p i w') w = ∑ i : Fin C, fderiv ℝ (p i) w := by
    simpa using (fderiv_fun_sum (u := (Finset.univ : Finset (Fin C)))
      (A := p) (x := w) fun i _ ↦ hdiff i)
  have hconst : (fun w' ↦ ∑ i : Fin C, p i w') = fun _ ↦ (1 : ℝ) := funext hp_sum
  have hzero : fderiv ℝ (fun w' ↦ ∑ i : Fin C, p i w') w = 0 := by
    rw [hconst]
    exact fderiv_const_apply (1 : ℝ)
  have happ := ContinuousLinearMap.ext_iff.mp (hzero.symm.trans hfsum) (Pi.single a 1)
  simpa [sum_apply] using happ.symm

/-- The expected score gradient vanishes: $\sum_i p_i(w) \nabla_w \log p_i(w) = 0$. -/
theorem sum_smul_scoreGrad_eq_zero {C P : ℕ} {p : Fin C → (Fin P → ℝ) → ℝ}
    {w : Fin P → ℝ} (hp_pos : ∀ i, 0 < p i w) (hp_sum : ∀ w', ∑ i : Fin C, p i w' = 1)
    (hdiff : ∀ i : Fin C, DifferentiableAt ℝ (p i) w) :
    ∑ i : Fin C, p i w • paramGrad (fun w' ↦ Real.log (p i w')) w = 0 := by
  have hcongr : (∑ i : Fin C, p i w • paramGrad (fun w' ↦ Real.log (p i w')) w) =
      ∑ i : Fin C, paramGrad (p i) w :=
    Finset.sum_congr rfl fun i _ ↦ smul_scoreGrad_eq_paramGrad (hp_pos i) (hdiff i)
  rw [hcongr, sum_paramGrad_prob_eq_zero hp_sum hdiff]

/-- Kernel characterization: $\ker F(w)$ equals the orthogonal complement of the family of score
gradients $\{\nabla_w \log p_i(w)\}_{i=1}^C$. -/
theorem mem_ker_fisherMatrix_mulVecLin_iff {C P : ℕ} {p : Fin C → (Fin P → ℝ) → ℝ}
    {w : Fin P → ℝ} (hp_pos : ∀ i : Fin C, 0 < p i w) (u : Fin P → ℝ) :
    u ∈ LinearMap.ker (fisherMatrix p w).mulVecLin ↔
      ∀ i : Fin C, dotProduct (paramGrad (fun w' ↦ Real.log (p i w')) w) u = 0 := by
  rw [LinearMap.mem_ker, mulVecLin_apply]
  constructor
  · intro hu
    have hquad : dotProduct u (fisherMatrix p w *ᵥ u) = 0 := by simp [hu]
    rw [dotProduct_fisherMatrix_mulVec] at hquad
    have hall := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦
      mul_nonneg (hp_pos i).le (sq_nonneg _)).mp hquad
    intro i
    rcases mul_eq_zero.mp (hall i (Finset.mem_univ i)) with hp0 | hsq0
    · exact absurd hp0 (hp_pos i).ne'
    · exact sq_eq_zero_iff.mp hsq0
  · intro horth
    ext a
    simp only [Pi.zero_apply, mulVec, dotProduct, fisherMatrix_apply]
    have hrew :
        (∑ b : Fin P,
          (∑ i : Fin C, p i w * partialParam (fun w' ↦ Real.log (p i w')) a w *
            partialParam (fun w' ↦ Real.log (p i w')) b w) * u b) =
        ∑ i : Fin C, p i w * partialParam (fun w' ↦ Real.log (p i w')) a w *
          dotProduct (paramGrad (fun w' ↦ Real.log (p i w')) w) u := by
      calc
        _ = ∑ b : Fin P, ∑ i : Fin C, p i w * partialParam (fun w' ↦ Real.log (p i w')) a w *
              (partialParam (fun w' ↦ Real.log (p i w')) b w * u b) := by
              refine Finset.sum_congr rfl fun b _ ↦ ?_
              rw [Finset.sum_mul]
              exact Finset.sum_congr rfl fun i _ ↦ by ring
        _ = ∑ i : Fin C, ∑ b : Fin P, p i w * partialParam (fun w' ↦ Real.log (p i w')) a w *
              (partialParam (fun w' ↦ Real.log (p i w')) b w * u b) := Finset.sum_comm
        _ = _ := by
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              simp [dotProduct, Finset.mul_sum]
    rw [hrew]
    exact Finset.sum_eq_zero fun i _ ↦ by simp [horth i]

/-- The rank of `fisherMatrix p w` equals the dimension of the linear span of the $C$ score
gradients $\{\nabla_w \log p_i(w)\}_{i : \mathrm{Fin}\, C}$. -/
theorem fisherMatrix_rank_eq_finrank_span_scoreGrad {C P : ℕ} {p : Fin C → (Fin P → ℝ) → ℝ}
    {w : Fin P → ℝ} (hp_pos : ∀ i : Fin C, 0 < p i w) :
    (fisherMatrix p w).rank =
      Module.finrank ℝ (Submodule.span ℝ
        (Set.range fun i : Fin C ↦ paramGrad (fun w' ↦ Real.log (p i w')) w)) := by
  let g : Fin C → (Fin P → ℝ) := fun i ↦ paramGrad (fun w' ↦ Real.log (p i w')) w
  let M : Matrix (Fin C) (Fin P) ℝ := Matrix.of fun i a ↦ Real.sqrt (p i w) * g i a
  have hF : fisherMatrix p w = Mᵀ * M := by
    ext a b
    rw [fisherMatrix_apply, Matrix.mul_apply]
    dsimp only [M, g, Matrix.transpose_apply, Matrix.of_apply, paramGrad_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    calc
      p i w * partialParam (fun w' ↦ Real.log (p i w')) a w *
          partialParam (fun w' ↦ Real.log (p i w')) b w
        = (Real.sqrt (p i w) * Real.sqrt (p i w)) *
            partialParam (fun w' ↦ Real.log (p i w')) a w *
            partialParam (fun w' ↦ Real.log (p i w')) b w := by
              rw [Real.mul_self_sqrt (hp_pos i).le]
      _ = Real.sqrt (p i w) * partialParam (fun w' ↦ Real.log (p i w')) a w *
            (Real.sqrt (p i w) * partialParam (fun w' ↦ Real.log (p i w')) b w) := by ring
  rw [hF, Matrix.rank_transpose_mul_self, Matrix.rank_eq_finrank_span_row]
  have hspan : Submodule.span ℝ (Set.range M.row) = Submodule.span ℝ (Set.range g) := by
    refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
    · rintro _ ⟨i, rfl⟩
      have hrow : M.row i = Real.sqrt (p i w) • g i := by
        ext a; simp [M]
      rw [hrow]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    · rintro _ ⟨i, rfl⟩
      have hpos_sqrt : Real.sqrt (p i w) ≠ 0 := (Real.sqrt_pos.mpr (hp_pos i)).ne'
      have hgi : g i = (Real.sqrt (p i w))⁻¹ • M.row i := by
        ext a
        simp [M, inv_mul_cancel_left₀ hpos_sqrt]
      rw [hgi]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  rw [hspan]

/-- Coarse bound $\mathrm{rank}\, F(w) \le C$ prior to imposing normalization. -/
theorem fisherMatrix_rank_le {C P : ℕ} {p : Fin C → (Fin P → ℝ) → ℝ}
    {w : Fin P → ℝ} (hp_pos : ∀ i : Fin C, 0 < p i w) :
    (fisherMatrix p w).rank ≤ C := by
  rw [fisherMatrix_rank_eq_finrank_span_scoreGrad hp_pos]
  calc
    Module.finrank ℝ (Submodule.span ℝ
        (Set.range fun i : Fin C ↦ paramGrad (fun w' ↦ Real.log (p i w')) w))
      ≤ (Set.range fun i : Fin C ↦
          paramGrad (fun w' ↦ Real.log (p i w')) w).toFinset.card :=
        finrank_span_le_card _
    _ ≤ Fintype.card (Fin C) := by
        rw [Set.toFinset_range]
        exact Finset.card_image_le
    _ = C := Fintype.card_fin C

/-- For $C > 0$, the $C$ score gradients $\{\nabla_w \log p_i(w)\}_{i : \mathrm{Fin}\, C}$ are
linearly dependent because their strictly positively weighted sum vanishes. -/
theorem not_linearIndependent_scoreGrad {C P : ℕ} [NeZero C]
    {p : Fin C → (Fin P → ℝ) → ℝ} {w : Fin P → ℝ}
    (hp_pos : ∀ i : Fin C, 0 < p i w) (hp_sum : ∀ w', ∑ i : Fin C, p i w' = 1)
    (hdiff : ∀ i : Fin C, DifferentiableAt ℝ (p i) w) :
    ¬ LinearIndependent ℝ (fun i : Fin C ↦ paramGrad (fun w' ↦ Real.log (p i w')) w) := by
  intro hli
  have hzero := Fintype.linearIndependent_iff.mp hli (fun i ↦ p i w)
    (sum_smul_scoreGrad_eq_zero hp_pos hp_sum hdiff) (0 : Fin C)
  exact (hp_pos (0 : Fin C)).ne' hzero

/-- Strict rank bound for the Fisher information matrix: $\mathrm{rank}\, F(w) < C$ whenever
$C > 0$ and the normalized positive class probabilities are differentiable at $w$. -/
theorem fisherMatrix_rank_lt {C P : ℕ} [NeZero C]
    {p : Fin C → (Fin P → ℝ) → ℝ} {w : Fin P → ℝ}
    (hp_pos : ∀ i w', 0 < p i w') (hp_sum : ∀ w', ∑ i : Fin C, p i w' = 1)
    (hdiff : ∀ i : Fin C, DifferentiableAt ℝ (p i) w) :
    (fisherMatrix p w).rank < C := by
  rw [fisherMatrix_rank_eq_finrank_span_scoreGrad (fun i ↦ hp_pos i w)]
  by_contra hnotlt
  push Not at hnotlt
  have hcard : Fintype.card (Fin C) ≤
      (Set.range fun i : Fin C ↦ paramGrad (fun w' ↦ Real.log (p i w')) w).finrank ℝ := by
    simpa [Fintype.card_fin, Set.finrank] using hnotlt
  exact not_linearIndependent_scoreGrad (fun i ↦ hp_pos i w) hp_sum hdiff
    (linearIndependent_iff_card_le_finrank_span.mpr hcard)

/-! ## Covariance Representation of the Fisher Matrix -/

/-- Partial derivative of `infoLoss`: $\partial_{w_a} I_i(w) = -\partial_{w_a} \log p_i(w)$. -/
theorem partialParam_infoLoss {C P : ℕ} (p : Fin C → (Fin P → ℝ) → ℝ)
    (i : Fin C) (a : Fin P) (w : Fin P → ℝ) :
    partialParam (infoLoss p i) a w = -partialParam (fun w' ↦ Real.log (p i w')) a w := by
  simp only [partialParam_apply, infoLoss_def]
  change fderiv ℝ (-(fun w' ↦ Real.log (p i w'))) w (Pi.single a 1) = _
  rw [fderiv_neg, neg_apply]

/-- Gradient of `infoLoss`: $\nabla_w I_i(w) = -\nabla_w \log p_i(w)$. -/
theorem paramGrad_infoLoss {C P : ℕ} (p : Fin C → (Fin P → ℝ) → ℝ)
    (i : Fin C) (w : Fin P → ℝ) :
    paramGrad (infoLoss p i) w = -paramGrad (fun w' ↦ Real.log (p i w')) w := by
  ext a
  simp [partialParam_infoLoss]

/-- Quotient formula $\nabla_w I_i(w) = -p_i(w)^{-1} \nabla_w p_i(w)$ for the gradient of
information loss. -/
theorem paramGrad_infoLoss_eq_neg_inv_smul {C P : ℕ} {p : Fin C → (Fin P → ℝ) → ℝ}
    {i : Fin C} {w : Fin P → ℝ} (hp_pos : 0 < p i w)
    (hdiff : DifferentiableAt ℝ (p i) w) :
    paramGrad (infoLoss p i) w = -(p i w)⁻¹ • paramGrad (p i) w := by
  ext a
  simp [partialParam_infoLoss, partialParam_log_prob hp_pos hdiff, div_eq_inv_mul]

/-- The expected gradient of the information loss under $p(\cdot, w)$ vanishes:
$\sum_i p_i(w) \nabla_w I_i(w) = 0$. -/
theorem sum_smul_paramGrad_infoLoss_eq_zero {C P : ℕ} {p : Fin C → (Fin P → ℝ) → ℝ}
    {w : Fin P → ℝ} (hp_pos : ∀ i w', 0 < p i w') (hp_sum : ∀ w', ∑ i : Fin C, p i w' = 1)
    (hdiff : ∀ i : Fin C, DifferentiableAt ℝ (p i) w) :
    ∑ i : Fin C, p i w • paramGrad (infoLoss p i) w = 0 := by
  simp_rw [paramGrad_infoLoss, smul_neg, Finset.sum_neg_distrib]
  rw [sum_smul_scoreGrad_eq_zero (fun i ↦ hp_pos i w) hp_sum hdiff, neg_zero]

/-- Discrete covariance matrix
$\sum_i \mu_i (V_i - \sum_j \mu_j V_j)(V_i - \sum_j \mu_j V_j)^T$ of a vector-valued observable
`V : Fin C → (Fin P → ℝ)` with respect to weights `μ : Fin C → ℝ`. -/
def discreteCovMatrix {C P : ℕ} (μ : Fin C → ℝ) (V : Fin C → (Fin P → ℝ)) :
    Matrix (Fin P) (Fin P) ℝ :=
  Matrix.of fun a b ↦
    ∑ i : Fin C, μ i * (V i a - (∑ j : Fin C, μ j • V j) a) *
      (V i b - (∑ j : Fin C, μ j • V j) b)

/-- Unapplied unfolding of `discreteCovMatrix`. -/
theorem discreteCovMatrix_def {C P : ℕ} (μ : Fin C → ℝ) (V : Fin C → (Fin P → ℝ)) :
    discreteCovMatrix μ V = Matrix.of fun a b ↦
      ∑ i : Fin C, μ i * (V i a - (∑ j : Fin C, μ j • V j) a) *
        (V i b - (∑ j : Fin C, μ j • V j) b) := by rfl

/-- Entrywise evaluation formula for `discreteCovMatrix`. -/
@[simp]
theorem discreteCovMatrix_apply {C P : ℕ} (μ : Fin C → ℝ) (V : Fin C → (Fin P → ℝ))
    (a b : Fin P) :
    discreteCovMatrix μ V a b =
      ∑ i : Fin C, μ i * (V i a - (∑ j : Fin C, μ j • V j) a) *
        (V i b - (∑ j : Fin C, μ j • V j) b) := by rfl

/-- The Fisher information matrix equals the $p(\cdot, w)$-covariance matrix of the gradient of
the information loss $\nabla_w I(\cdot, w)$. -/
theorem fisherMatrix_eq_discreteCovMatrix_infoLossGrad {C P : ℕ}
    {p : Fin C → (Fin P → ℝ) → ℝ} {w : Fin P → ℝ}
    (hp_pos : ∀ i w', 0 < p i w') (hp_sum : ∀ w', ∑ i : Fin C, p i w' = 1)
    (hdiff : ∀ i : Fin C, DifferentiableAt ℝ (p i) w) :
    fisherMatrix p w =
      discreteCovMatrix (fun i ↦ p i w) (fun i ↦ paramGrad (infoLoss p i) w) := by
  ext a b
  rw [discreteCovMatrix_apply, sum_smul_paramGrad_infoLoss_eq_zero hp_pos hp_sum hdiff,
    fisherMatrix_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [Pi.zero_apply, sub_zero, paramGrad_apply, partialParam_infoLoss]
  ring

/-! ## Second-Order Taylor Expansion of Kullback–Leibler Divergence -/

private lemma fderiv_apply_eq_sum_partialParam {P : ℕ} (ψ : (Fin P → ℝ) → ℝ)
    (y v : Fin P → ℝ) :
    fderiv ℝ ψ y v = ∑ a : Fin P, v a * partialParam ψ a y := by
  have hv : v = ∑ a : Fin P, v a • (Pi.single a (1 : ℝ) : Fin P → ℝ) := by
    ext b
    rw [Finset.sum_apply, Finset.sum_eq_single b]
    · simp
    · intro a _ hab
      simp [Pi.single_eq_of_ne hab.symm]
    · intro hb
      exact absurd (Finset.mem_univ b) hb
  conv_lhs => rw [hv]
  rw [map_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [map_smul, smul_eq_mul, partialParam_apply]

private lemma hasDerivAt_line_partialParam {P : ℕ} {ψ : (Fin P → ℝ) → ℝ}
    {w δw : Fin P → ℝ} {t : ℝ} (hψ : DifferentiableAt ℝ ψ (w + t • δw)) :
    HasDerivAt (fun s : ℝ ↦ ψ (w + s • δw))
      (∑ a : Fin P, δw a * partialParam ψ a (w + t • δw)) t := by
  have hline : HasDerivAt (fun s : ℝ ↦ w + s • δw) δw t := by
    simpa using ((hasDerivAt_id t).smul_const δw).const_add w
  rw [← fderiv_apply_eq_sum_partialParam]
  exact hψ.hasFDerivAt.comp_hasDerivAt t hline

private lemma contDiffAt_partialParam {P : ℕ} {ψ : (Fin P → ℝ) → ℝ} {y : Fin P → ℝ}
    {k : ℕ} (hψ : ContDiffAt ℝ (k + 1 : ℕ) ψ y) (a : Fin P) :
    ContDiffAt ℝ (k : ℕ) (partialParam ψ a) y := by
  have hf : ContDiffAt ℝ (k : ℕ) (fderiv ℝ ψ) y := hψ.fderiv_right (by norm_cast)
  exact (ContinuousLinearMap.apply ℝ ℝ (Pi.single a (1 : ℝ))).contDiff.contDiffAt.comp y hf

private lemma continuousOn_sum_finset {α X : Type*} [TopologicalSpace X]
    (s : Finset α) (F : α → X → ℝ) {T : Set X} (hF : ∀ a ∈ s, ContinuousOn (F a) T) :
    ContinuousOn (fun x ↦ ∑ a ∈ s, F a x) T := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuousOn_const
  | @insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact (hF a (Finset.mem_insert_self a s)).add
        (ih fun b hb ↦ hF b (Finset.mem_insert_of_mem hb))

private lemma partialParam_klSlice {C P : ℕ} {p : Fin C → (Fin P → ℝ) → ℝ}
    {w y : Fin P → ℝ} (hp_pos : ∀ i w', 0 < p i w')
    (hp_sum : ∀ w', ∑ i : Fin C, p i w' = 1)
    (hdiff : ∀ i : Fin C, DifferentiableAt ℝ (p i) y) (a : Fin P) :
    partialParam (fun z ↦ klDivergence (fun i ↦ p i z) (fun i ↦ p i w)) a y =
      ∑ i : Fin C, partialParam (p i) a y * (Real.log (p i y) - Real.log (p i w)) := by
  have hfun : (fun z ↦ klDivergence (fun i ↦ p i z) (fun i ↦ p i w)) =
      ∑ i : Fin C, fun z ↦ p i z * (Real.log (p i z) - Real.log (p i w)) := by
    ext z
    rw [klDivergence_eq_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Real.log_div (hp_pos i z).ne' (hp_pos i w).ne']
  have hterm : ∀ i : Fin C,
      HasFDerivAt (fun z ↦ p i z * (Real.log (p i z) - Real.log (p i w)))
        ((Real.log (p i y) - Real.log (p i w)) • fderiv ℝ (p i) y + fderiv ℝ (p i) y) y := by
    intro i
    have hlog : HasFDerivAt (fun z ↦ Real.log (p i z) - Real.log (p i w))
        ((p i y)⁻¹ • fderiv ℝ (p i) y) y := by
      simpa using ((hdiff i).hasFDerivAt.log (hp_pos i y).ne').sub_const (Real.log (p i w))
    refine ((hdiff i).hasFDerivAt.mul hlog).congr_fderiv ?_
    ext v
    simp only [add_apply, smul_apply, smul_eq_mul]
    have hne : p i y ≠ 0 := (hp_pos i y).ne'
    field_simp [hne]
    ring
  have hsum : HasFDerivAt (∑ i : Fin C, fun z ↦ p i z * (Real.log (p i z) - Real.log (p i w)))
      (∑ i : Fin C, ((Real.log (p i y) - Real.log (p i w)) • fderiv ℝ (p i) y +
        fderiv ℝ (p i) y)) y :=
    HasFDerivAt.sum fun i _ ↦ hterm i
  rw [partialParam_apply, hfun, hsum.fderiv]
  simp only [sum_apply, add_apply, smul_apply, smul_eq_mul, Finset.sum_add_distrib]
  have hzero : ∑ i : Fin C, fderiv ℝ (p i) y (Pi.single a 1) = 0 := by
    have h := congr_fun (sum_paramGrad_prob_eq_zero hp_sum hdiff) a
    simpa [paramGrad_apply, partialParam_apply] using h
  rw [hzero, add_zero]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [partialParam_apply, mul_comm]

private lemma secondPartial_klSlice_at_base {C P : ℕ} {p : Fin C → (Fin P → ℝ) → ℝ}
    {w : Fin P → ℝ} (hp_pos : ∀ i w', 0 < p i w')
    (hp_sum : ∀ w', ∑ i : Fin C, p i w' = 1)
    (hcd : ∀ i : Fin C, ContDiffAt ℝ 2 (p i) w) (a b : Fin P) :
    partialParam (partialParam (fun z ↦ klDivergence (fun i ↦ p i z) (fun i ↦ p i w)) a) b w =
      fisherMatrix p w a b := by
  have hev_diff : ∀ᶠ y in nhds w, ∀ i : Fin C, DifferentiableAt ℝ (p i) y := by
    rw [Filter.eventually_all]
    intro i
    filter_upwards [(hcd i).eventually (by simp)] with y hy
    exact hy.differentiableAt (by norm_num)
  have heq : partialParam (fun z ↦ klDivergence (fun i ↦ p i z) (fun i ↦ p i w)) a =ᶠ[nhds w]
      ∑ i : Fin C, fun y ↦ partialParam (p i) a y * (Real.log (p i y) - Real.log (p i w)) := by
    filter_upwards [hev_diff] with y hy
    rw [partialParam_klSlice hp_pos hp_sum hy a, Finset.sum_apply]
  have hdiff_w : ∀ i : Fin C, DifferentiableAt ℝ (p i) w :=
    fun i ↦ (hcd i).differentiableAt (by norm_num)
  have hdiff_pa : ∀ i : Fin C, DifferentiableAt ℝ (partialParam (p i) a) w :=
    fun i ↦ (contDiffAt_partialParam (k := 1) (hcd i) a).differentiableAt (by norm_num)
  have hterm : ∀ i : Fin C,
      HasFDerivAt (fun y ↦ partialParam (p i) a y * (Real.log (p i y) - Real.log (p i w)))
        ((partialParam (p i) a w * (p i w)⁻¹) • fderiv ℝ (p i) w) w := by
    intro i
    have hlog : HasFDerivAt (fun y ↦ Real.log (p i y) - Real.log (p i w))
        ((p i w)⁻¹ • fderiv ℝ (p i) w) w := by
      simpa using ((hdiff_w i).hasFDerivAt.log (hp_pos i w).ne').sub_const (Real.log (p i w))
    refine ((hdiff_pa i).hasFDerivAt.mul hlog).congr_fderiv ?_
    ext v
    simp [smul_apply, smul_eq_mul, mul_assoc]
  have hsum : HasFDerivAt
      (∑ i : Fin C, fun y ↦ partialParam (p i) a y * (Real.log (p i y) - Real.log (p i w)))
      (∑ i : Fin C, (partialParam (p i) a w * (p i w)⁻¹) • fderiv ℝ (p i) w) w :=
    HasFDerivAt.sum fun i _ ↦ hterm i
  rw [partialParam_apply, heq.fderiv_eq, hsum.fderiv, fisherMatrix_apply]
  simp only [sum_apply, smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [partialParam_log_prob (hp_pos i w) (hdiff_w i) a,
    partialParam_log_prob (hp_pos i w) (hdiff_w i) b, ← partialParam_apply]
  have hne : p i w ≠ 0 := (hp_pos i w).ne'
  field_simp [hne]

/-- Second-order Taylor expansion of $\delta w \mapsto \mathrm{KL}(p(\cdot, w + \delta w)
\Vert p(\cdot, w))$ at $\delta w = 0$: if each $p_i$ is $C^3$ at $w$, positive, and normalized,
there exist $r > 0$ and $M \ge 0$ such that for all $\|\delta w\| < r$,
$|\mathrm{KL}(p(w + \delta w) \Vert p(w)) - \frac{1}{2} \delta w^T F(w) \delta w|
\le M \|\delta w\|^3$. -/
theorem klDivergence_taylor_second_order {C P : ℕ} {p : Fin C → (Fin P → ℝ) → ℝ}
    {w : Fin P → ℝ} (hp_pos : ∀ i w', 0 < p i w')
    (hp_sum : ∀ w', ∑ i : Fin C, p i w' = 1)
    (hcd : ∀ i : Fin C, ContDiffAt ℝ 3 (p i) w) :
    ∃ r > 0, ∃ M ≥ 0, ∀ δw : Fin P → ℝ, ‖δw‖ < r →
      |klDivergence (fun i ↦ p i (w + δw)) (fun i ↦ p i w) -
          (1 / 2 : ℝ) * dotProduct δw (fisherMatrix p w *ᵥ δw)| ≤ M * ‖δw‖ ^ 3 := by
  let φ : (Fin P → ℝ) → ℝ := fun z ↦ klDivergence (fun i ↦ p i z) (fun i ↦ p i w)
  have hφ_eq : φ = fun z ↦ ∑ i : Fin C, p i z * (Real.log (p i z) - Real.log (p i w)) := by
    ext z
    dsimp only [φ]
    rw [klDivergence_eq_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Real.log_div (hp_pos i z).ne' (hp_pos i w).ne']
  have hev_p : ∀ᶠ y in nhds w, ∀ i : Fin C, ContDiffAt ℝ 3 (p i) y := by
    rw [Filter.eventually_all]
    exact fun i ↦ (hcd i).eventually (by simp)
  have hev_φ : ∀ᶠ y in nhds w, ContDiffAt ℝ 3 φ y := by
    filter_upwards [hev_p] with y hy
    rw [hφ_eq]
    refine ContDiffAt.sum fun i _ ↦ ?_
    have hlog : ContDiffAt ℝ 3 (fun z ↦ Real.log (p i z)) y :=
      (Real.contDiffAt_log.mpr (hp_pos i y).ne').comp y (hy i)
    exact (hy i).mul (hlog.sub contDiffAt_const)
  rcases Metric.eventually_nhds_iff_ball.mp hev_φ with ⟨R, hR_pos, hR_ball⟩
  let r : ℝ := R / 2
  have hr_pos : 0 < r := half_pos hR_pos
  have hr_lt_R : r < R := half_lt_self hR_pos
  let φ₁ : Fin P → (Fin P → ℝ) → ℝ := fun a ↦ partialParam φ a
  let φ₂ : Fin P → Fin P → (Fin P → ℝ) → ℝ := fun a b ↦ partialParam (φ₁ a) b
  let φ₃ : Fin P → Fin P → Fin P → (Fin P → ℝ) → ℝ := fun a b c ↦ partialParam (φ₂ a b) c
  have hcd₁ : ∀ y ∈ Metric.ball w R, ∀ a, ContDiffAt ℝ (2 : ℕ) (φ₁ a) y := fun y hy a ↦
    contDiffAt_partialParam (k := 2) (hR_ball y hy) a
  have hcd₂ : ∀ y ∈ Metric.ball w R, ∀ a b, ContDiffAt ℝ (1 : ℕ) (φ₂ a b) y := fun y hy a b ↦
    contDiffAt_partialParam (k := 1) (hcd₁ y hy a) b
  have hcd₃ : ∀ y ∈ Metric.ball w R, ∀ a b c, ContDiffAt ℝ (0 : ℕ) (φ₃ a b c) y :=
    fun y hy a b c ↦ contDiffAt_partialParam (k := 0) (hcd₂ y hy a b) c
  let Φ₃ : (Fin P → ℝ) → ℝ := fun y ↦ ∑ a : Fin P, ∑ b : Fin P, ∑ c : Fin P, |φ₃ a b c y|
  have hΦ₃_cont : ContinuousOn Φ₃ (Metric.closedBall w r) := by
    refine continuousOn_sum_finset Finset.univ _ fun a _ ↦
      continuousOn_sum_finset Finset.univ _ fun b _ ↦
      continuousOn_sum_finset Finset.univ _ fun c _ ↦ ?_
    refine ContinuousOn.abs fun y hy ↦ ?_
    have hyR : y ∈ Metric.ball w R := Metric.closedBall_subset_ball hr_lt_R hy
    exact (hcd₃ y hyR a b c).continuousAt.continuousWithinAt
  obtain ⟨B, hB⟩ := (isCompact_closedBall w r).exists_bound_of_continuousOn hΦ₃_cont
  let B₀ : ℝ := max B 0
  have hB₀_nonneg : 0 ≤ B₀ := le_max_right B 0
  refine ⟨r, hr_pos, B₀ / 6, div_nonneg hB₀_nonneg (by norm_num), ?_⟩
  intro δw hδw
  let g : ℝ → ℝ := φ ∘ fun t : ℝ ↦ w + t • δw
  have hmem_R : ∀ t : ℝ, |t| < 2 → w + t • δw ∈ Metric.ball w R := by
    intro t ht
    rw [Metric.mem_ball, dist_self_add_left, norm_smul, Real.norm_eq_abs]
    by_cases h0 : ‖δw‖ = 0
    · simp [h0, hR_pos]
    · have hpos : 0 < ‖δw‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
      calc
        |t| * ‖δw‖ < 2 * r := by
          calc
            |t| * ‖δw‖ < 2 * ‖δw‖ := mul_lt_mul_of_pos_right ht hpos
            _ < 2 * r := mul_lt_mul_of_pos_left hδw two_pos
        _ = R := mul_div_cancel₀ R two_ne_zero
  have hmem_K : ∀ t ∈ Set.uIcc (0 : ℝ) 1, w + t • δw ∈ Metric.closedBall w r := by
    intro t ht
    rw [Set.uIcc_of_le zero_le_one] at ht
    rw [Metric.mem_closedBall, dist_self_add_left, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg ht.1]
    calc
      t * ‖δw‖ ≤ 1 * ‖δw‖ := mul_le_mul_of_nonneg_right ht.2 (norm_nonneg _)
      _ = ‖δw‖ := one_mul _
      _ ≤ r := hδw.le
  have hg_cd : ∀ t ∈ Set.uIcc (0 : ℝ) 1, ContDiffAt ℝ 3 g t := by
    intro t ht
    rw [Set.uIcc_of_le zero_le_one] at ht
    have ht2 : |t| < 2 := by
      rw [abs_of_nonneg ht.1]
      linarith [ht.2]
    have hline : ContDiff ℝ 3 (fun s : ℝ ↦ w + s • δw) :=
      contDiff_const.add (contDiff_id.smul contDiff_const)
    exact (hR_ball (w + t • δw) (hmem_R t ht2)).comp t hline.contDiffAt
  let U : Set ℝ := {s : ℝ | |s| < 2}
  have hU_open : IsOpen U := isOpen_lt continuous_abs continuous_const
  have hderiv1 : ∀ s ∈ U, deriv g s = ∑ a : Fin P, δw a * φ₁ a (w + s • δw) := by
    intro s hs
    exact (hasDerivAt_line_partialParam
      ((hR_ball _ (hmem_R s hs)).differentiableAt (by norm_num))).deriv
  have hderiv2 : ∀ s ∈ U, deriv (deriv g) s =
      ∑ a : Fin P, δw a * ∑ b : Fin P, δw b * φ₂ a b (w + s • δw) := by
    intro s hs
    have heq : deriv g =ᶠ[nhds s] fun u ↦ ∑ a : Fin P, δw a * φ₁ a (w + u • δw) :=
      Filter.eventually_of_mem (hU_open.mem_nhds hs) hderiv1
    rw [heq.deriv_eq]
    have hhd : HasDerivAt (fun u ↦ ∑ a : Fin P, δw a * φ₁ a (w + u • δw))
        (∑ a : Fin P, δw a * ∑ b : Fin P, δw b * φ₂ a b (w + s • δw)) s :=
      HasDerivAt.fun_sum fun a _ ↦ (hasDerivAt_line_partialParam
        ((hcd₁ _ (hmem_R s hs) a).differentiableAt (by norm_num))).const_mul (δw a)
    exact hhd.deriv
  have hderiv3 : ∀ s ∈ U, deriv (deriv (deriv g)) s =
      ∑ a : Fin P, δw a * ∑ b : Fin P, δw b * ∑ c : Fin P, δw c * φ₃ a b c (w + s • δw) := by
    intro s hs
    have heq : deriv (deriv g) =ᶠ[nhds s]
        fun u ↦ ∑ a : Fin P, δw a * ∑ b : Fin P, δw b * φ₂ a b (w + u • δw) :=
      Filter.eventually_of_mem (hU_open.mem_nhds hs) hderiv2
    rw [heq.deriv_eq]
    have hhd : HasDerivAt
        (fun u ↦ ∑ a : Fin P, δw a * ∑ b : Fin P, δw b * φ₂ a b (w + u • δw))
        (∑ a : Fin P, δw a * ∑ b : Fin P, δw b * ∑ c : Fin P, δw c * φ₃ a b c (w + s • δw)) s :=
      HasDerivAt.fun_sum fun a _ ↦ (HasDerivAt.fun_sum fun b _ ↦
        (hasDerivAt_line_partialParam
          ((hcd₂ _ (hmem_R s hs) a b).differentiableAt (by norm_num))).const_mul
          (δw b)).const_mul (δw a)
    exact hhd.deriv
  have hbound3 : ∀ t ∈ Set.uIoo (0 : ℝ) 1, |iteratedDeriv 3 g t| ≤ B₀ * ‖δw‖ ^ 3 := by
    intro t ht
    rw [Set.uIoo_of_lt zero_lt_one] at ht
    have ht_icc : t ∈ Set.uIcc (0 : ℝ) 1 := by
      rw [Set.uIcc_of_le zero_le_one]
      exact Set.Ioo_subset_Icc_self ht
    have htU : t ∈ U := by
      change |t| < 2
      rw [abs_of_pos ht.1]
      linarith [ht.2]
    have hiter : iteratedDeriv 3 g t = deriv (deriv (deriv g)) t := by
      simp [iteratedDeriv_succ, iteratedDeriv_zero]
    rw [hiter, hderiv3 t htU]
    have hsum_rew :
        (∑ a : Fin P, δw a * ∑ b : Fin P, δw b * ∑ c : Fin P, δw c * φ₃ a b c (w + t • δw)) =
        ∑ a : Fin P, ∑ b : Fin P, ∑ c : Fin P,
          (δw a * δw b * δw c) * φ₃ a b c (w + t • δw) := by
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun c _ ↦ by ring
    rw [hsum_rew]
    calc
      |∑ a : Fin P, ∑ b : Fin P, ∑ c : Fin P,
          (δw a * δw b * δw c) * φ₃ a b c (w + t • δw)|
        ≤ ∑ a : Fin P, ∑ b : Fin P, ∑ c : Fin P,
            |(δw a * δw b * δw c) * φ₃ a b c (w + t • δw)| := by
            refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ ↦ ?_)
            exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun b _ ↦
              Finset.abs_sum_le_sum_abs _ _)
      _ ≤ ∑ a : Fin P, ∑ b : Fin P, ∑ c : Fin P,
            ‖δw‖ ^ 3 * |φ₃ a b c (w + t • δw)| := by
            refine Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun b _ ↦
              Finset.sum_le_sum fun c _ ↦ ?_
            rw [abs_mul, abs_mul, abs_mul]
            have ha : |δw a| ≤ ‖δw‖ := norm_le_pi_norm δw a
            have hb : |δw b| ≤ ‖δw‖ := norm_le_pi_norm δw b
            have hc : |δw c| ≤ ‖δw‖ := norm_le_pi_norm δw c
            have habc : |δw a| * |δw b| * |δw c| ≤ ‖δw‖ ^ 3 := by
              have hab : |δw a| * |δw b| ≤ ‖δw‖ * ‖δw‖ :=
                mul_le_mul ha hb (abs_nonneg _) (norm_nonneg _)
              calc
                |δw a| * |δw b| * |δw c| ≤ (‖δw‖ * ‖δw‖) * ‖δw‖ :=
                  mul_le_mul hab hc (abs_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
                _ = ‖δw‖ ^ 3 := by ring
            exact mul_le_mul_of_nonneg_right habc (abs_nonneg _)
      _ = ‖δw‖ ^ 3 * Φ₃ (w + t • δw) := by
            simp only [Φ₃, Finset.mul_sum]
      _ ≤ B₀ * ‖δw‖ ^ 3 := by
            rw [mul_comm]
            refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg (norm_nonneg _) 3)
            have hBt := hB (w + t • δw) (hmem_K t ht_icc)
            have hΦ_nn : 0 ≤ Φ₃ (w + t • δw) :=
              Finset.sum_nonneg fun a _ ↦ Finset.sum_nonneg fun b _ ↦
                Finset.sum_nonneg fun c _ ↦ abs_nonneg _
            rw [Real.norm_of_nonneg hΦ_nn] at hBt
            exact hBt.trans (le_max_left B 0)
  have htay := TauCeti.abs_sub_taylorWithinEval_le hg_cd hbound3
  rw [TauCeti.taylorWithinEval_univ_two] at htay
  have h0U : (0 : ℝ) ∈ U := by simp [U]
  have hg0 : g 0 = 0 := by simp [g, φ]
  have hg1 : g 1 = klDivergence (fun i ↦ p i (w + δw)) (fun i ↦ p i w) := by simp [g, φ]
  have hdiff_w : ∀ i : Fin C, DifferentiableAt ℝ (p i) w :=
    fun i ↦ (hcd i).differentiableAt (by norm_num)
  have hd1 : deriv g 0 = 0 := by
    rw [hderiv1 0 h0U]
    simp only [zero_smul, add_zero, φ₁, φ]
    refine Finset.sum_eq_zero fun a _ ↦ ?_
    rw [partialParam_klSlice hp_pos hp_sum hdiff_w a]
    simp
  have hcd2_w : ∀ i : Fin C, ContDiffAt ℝ 2 (p i) w :=
    fun i ↦ (hcd i).of_le (by norm_num)
  have hd2 : deriv (deriv g) 0 = dotProduct δw (fisherMatrix p w *ᵥ δw) := by
    rw [hderiv2 0 h0U]
    simp only [zero_smul, add_zero, φ₂, φ₁, φ, dotProduct, mulVec]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    congr 1
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [secondPartial_klSlice_at_base hp_pos hp_sum hcd2_w a b]
    ring
  rw [hg1, hg0, hd1, hd2] at htay
  have hsimp_lhs :
      klDivergence (fun i ↦ p i (w + δw)) (fun i ↦ p i w) -
        (0 + 0 * (1 - 0) + 1 / 2 * dotProduct δw (fisherMatrix p w *ᵥ δw) * (1 - 0) ^ 2) =
      klDivergence (fun i ↦ p i (w + δw)) (fun i ↦ p i w) -
        (1 / 2 : ℝ) * dotProduct δw (fisherMatrix p w *ᵥ δw) := by ring
  have hsimp_rhs : B₀ * ‖δw‖ ^ 3 * |(1 : ℝ) - 0| ^ (2 + 1) / ((2 + 1).factorial : ℝ) =
      (B₀ / 6) * ‖δw‖ ^ 3 := by
    norm_num [Nat.factorial]
    ring
  rw [hsimp_lhs, hsimp_rhs] at htay
  exact htay

/-- Global-$C^3$ specialization of `klDivergence_taylor_second_order`. -/
theorem klDivergence_taylor_second_order_of_contDiff {C P : ℕ}
    {p : Fin C → (Fin P → ℝ) → ℝ} {w : Fin P → ℝ}
    (hp_pos : ∀ i w', 0 < p i w') (hp_sum : ∀ w', ∑ i : Fin C, p i w' = 1)
    (hcd : ∀ i : Fin C, ContDiff ℝ 3 (p i)) :
    ∃ r > 0, ∃ M ≥ 0, ∀ δw : Fin P → ℝ, ‖δw‖ < r →
      |klDivergence (fun i ↦ p i (w + δw)) (fun i ↦ p i w) -
          (1 / 2 : ℝ) * dotProduct δw (fisherMatrix p w *ᵥ δw)| ≤ M * ‖δw‖ ^ 3 :=
  klDivergence_taylor_second_order hp_pos hp_sum fun i ↦ (hcd i).contDiffAt

/-- Euclidean $L^2$-norm (`PiLp 2`) formulation of the second-order Kullback–Leibler Taylor
approximation. -/
theorem klDivergence_taylor_second_order_euclidean {C P : ℕ}
    {p : Fin C → (Fin P → ℝ) → ℝ} {w : Fin P → ℝ}
    (hp_pos : ∀ i w', 0 < p i w') (hp_sum : ∀ w', ∑ i : Fin C, p i w' = 1)
    (hcd : ∀ i : Fin C, ContDiffAt ℝ 3 (p i) w) :
    ∃ r > 0, ∃ M ≥ 0, ∀ δw : Fin P → ℝ, ‖WithLp.toLp 2 δw‖ < r →
      |klDivergence (fun i ↦ p i (w + δw)) (fun i ↦ p i w) -
          (1 / 2 : ℝ) * dotProduct δw (fisherMatrix p w *ᵥ δw)| ≤
        M * ‖WithLp.toLp 2 δw‖ ^ 3 := by
  obtain ⟨r, hr, M, hM, hbound⟩ := klDivergence_taylor_second_order hp_pos hp_sum hcd
  refine ⟨r, hr, M, hM, fun δw hδw ↦ ?_⟩
  have hle : ‖δw‖ ≤ ‖WithLp.toLp 2 δw‖ := by
    rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
    intro a
    simpa using PiLp.norm_apply_le (WithLp.toLp 2 δw) a
  refine (hbound δw (hle.trans_lt hδw)).trans ?_
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hle 3) hM

/-! ## Expected Hessian Identity for the Fisher Matrix -/

/-- Second partial derivative of `infoLoss` at a $C^2$ point $w$:
$\partial_{w_b} \partial_{w_a} I_i(w) = -\partial_{w_b} \partial_{w_a} p_i(w) / p_i(w)
+ (\partial_{w_a} p_i(w) / p_i(w)) (\partial_{w_b} p_i(w) / p_i(w))$. -/
theorem partialParam_partialParam_infoLoss {C P : ℕ} {p : Fin C → (Fin P → ℝ) → ℝ}
    {i : Fin C} {w : Fin P → ℝ} (hp_pos : ∀ w', 0 < p i w')
    (hcd : ContDiffAt ℝ 2 (p i) w) (a b : Fin P) :
    partialParam (partialParam (infoLoss p i) a) b w =
      -partialParam (partialParam (p i) a) b w / p i w +
        (partialParam (p i) a w / p i w) * (partialParam (p i) b w / p i w) := by
  have hev_diff : ∀ᶠ y in nhds w, DifferentiableAt ℝ (p i) y := by
    filter_upwards [hcd.eventually (by simp)] with y hy
    exact hy.differentiableAt (by norm_num)
  have heq : partialParam (infoLoss p i) a =ᶠ[nhds w]
      -(partialParam (p i) a * fun y ↦ (p i y)⁻¹) := by
    filter_upwards [hev_diff] with y hy
    simp only [Pi.neg_apply, Pi.mul_apply]
    rw [partialParam_infoLoss, partialParam_log_prob (hp_pos y) hy a, div_eq_mul_inv]
  have hdiff_w : DifferentiableAt ℝ (p i) w := hcd.differentiableAt (by norm_num)
  have hdiff_pa : DifferentiableAt ℝ (partialParam (p i) a) w :=
    (contDiffAt_partialParam (k := 1) hcd a).differentiableAt (by norm_num)
  have hinv : HasFDerivAt (fun y ↦ (p i y)⁻¹) (-(p i w ^ 2)⁻¹ • fderiv ℝ (p i) w) w :=
    (hasDerivAt_inv (hp_pos w).ne').comp_hasFDerivAt w hdiff_w.hasFDerivAt
  have hprod := (hdiff_pa.hasFDerivAt.mul hinv).neg
  rw [partialParam_apply, heq.fderiv_eq, hprod.fderiv]
  simp only [neg_apply, add_apply, smul_apply, smul_eq_mul, ← partialParam_apply]
  have hne : p i w ≠ 0 := (hp_pos w).ne'
  field_simp [hne]
  ring

/-- Local-$C^2$ expected-Hessian identity:
$F_{ab}(w) = \sum_i p_i(w)\, \partial_{w_b} \partial_{w_a} I_i(w)$. -/
theorem fisherMatrix_eq_sum_hessian_infoLoss_of_contDiffAt {C P : ℕ}
    {p : Fin C → (Fin P → ℝ) → ℝ} {w : Fin P → ℝ}
    (hp_pos : ∀ i w', 0 < p i w') (hp_sum : ∀ w', ∑ i : Fin C, p i w' = 1)
    (hcd : ∀ i : Fin C, ContDiffAt ℝ 2 (p i) w) (a b : Fin P) :
    fisherMatrix p w a b =
      ∑ i : Fin C, p i w * partialParam (partialParam (infoLoss p i) a) b w := by
  have hev_diff : ∀ᶠ y in nhds w, ∀ i : Fin C, DifferentiableAt ℝ (p i) y := by
    rw [Filter.eventually_all]
    intro i
    filter_upwards [(hcd i).eventually (by simp)] with y hy
    exact hy.differentiableAt (by norm_num)
  have heq_sum_pa : (fun y ↦ ∑ i : Fin C, partialParam (p i) a y) =ᶠ[nhds w] fun _ ↦ (0 : ℝ) := by
    filter_upwards [hev_diff] with y hy
    have h := congr_fun (sum_paramGrad_prob_eq_zero hp_sum hy) a
    simpa [paramGrad_apply] using h
  have hdiff_pa : ∀ i : Fin C, DifferentiableAt ℝ (partialParam (p i) a) w :=
    fun i ↦ (contDiffAt_partialParam (k := 1) (hcd i) a).differentiableAt (by norm_num)
  have hsum_hess : ∑ i : Fin C, partialParam (partialParam (p i) a) b w = 0 := by
    have hfsum : fderiv ℝ (fun y ↦ ∑ i : Fin C, partialParam (p i) a y) w =
        ∑ i : Fin C, fderiv ℝ (partialParam (p i) a) w := by
      simpa using (fderiv_fun_sum (u := (Finset.univ : Finset (Fin C)))
        (A := fun i ↦ partialParam (p i) a) (x := w) fun i _ ↦ hdiff_pa i)
    have hzero : fderiv ℝ (fun y ↦ ∑ i : Fin C, partialParam (p i) a y) w = 0 := by
      rw [heq_sum_pa.fderiv_eq]
      exact fderiv_const_apply (0 : ℝ)
    have happ := ContinuousLinearMap.ext_iff.mp (hzero.symm.trans hfsum) (Pi.single b 1)
    simpa [sum_apply, partialParam_apply] using happ.symm
  have hdiff_w : ∀ i : Fin C, DifferentiableAt ℝ (p i) w :=
    fun i ↦ (hcd i).differentiableAt (by norm_num)
  calc
    fisherMatrix p w a b
      = ∑ i : Fin C, p i w * (partialParam (p i) a w / p i w) *
          (partialParam (p i) b w / p i w) := by
          rw [fisherMatrix_apply]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [partialParam_log_prob (hp_pos i w) (hdiff_w i) a,
            partialParam_log_prob (hp_pos i w) (hdiff_w i) b]
    _ = -∑ i : Fin C, partialParam (partialParam (p i) a) b w +
          ∑ i : Fin C, p i w * (partialParam (p i) a w / p i w) *
            (partialParam (p i) b w / p i w) := by
          rw [hsum_hess, neg_zero, zero_add]
    _ = ∑ i : Fin C, p i w * partialParam (partialParam (infoLoss p i) a) b w := by
          rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [partialParam_partialParam_infoLoss (hp_pos i) (hcd i) a b]
          have hne : p i w ≠ 0 := (hp_pos i w).ne'
          field_simp [hne]

/-- Expected-Hessian identity $F_{ab}(w) = \sum_i p_i(w)\, \partial_{w_b} \partial_{w_a} I_i(w)$
for $C^2$ discrete probability models. -/
theorem fisherMatrix_eq_sum_hessian_infoLoss {C P : ℕ} {p : Fin C → (Fin P → ℝ) → ℝ}
    {w : Fin P → ℝ} (hp_pos : ∀ i w', 0 < p i w')
    (hp_sum : ∀ w', ∑ i : Fin C, p i w' = 1)
    (hcd : ∀ i : Fin C, ContDiff ℝ 2 (p i)) (a b : Fin P) :
    fisherMatrix p w a b =
      ∑ i : Fin C, p i w * partialParam (partialParam (infoLoss p i) a) b w :=
  fisherMatrix_eq_sum_hessian_infoLoss_of_contDiffAt hp_pos hp_sum
    (fun i ↦ (hcd i).contDiffAt) a b

/-- Matrix-valued expected-Hessian identity $F(w) = \sum_i p_i(w)\, \mathbb{H}(I_i)(w)$. -/
theorem fisherMatrix_eq_sum_smul_paramHessian_infoLoss {C P : ℕ}
    {p : Fin C → (Fin P → ℝ) → ℝ} {w : Fin P → ℝ}
    (hp_pos : ∀ i w', 0 < p i w') (hp_sum : ∀ w', ∑ i : Fin C, p i w' = 1)
    (hcd : ∀ i : Fin C, ContDiff ℝ 2 (p i)) :
    fisherMatrix p w = ∑ i : Fin C, p i w • paramHessian (infoLoss p i) w := by
  ext a b
  rw [fisherMatrix_eq_sum_hessian_infoLoss hp_pos hp_sum hcd a b]
  simp [Matrix.sum_apply]

/-! ## Concrete Softmax Non-Vacuity Witnesses -/

/-- Two-class, one-parameter logistic softmax probability model
$p_i(w) = \mathrm{softmax}(w_0, 0)_i$ on `Fin 1 → ℝ`. -/
noncomputable def logisticSoftmaxProb (i : Fin 2) (w : Fin 1 → ℝ) : ℝ :=
  Finset.univ.softmax (fun j : Fin 2 ↦ if j = 0 then w 0 else 0) i

/-- Evaluation formula for `logisticSoftmaxProb`. -/
@[simp]
theorem logisticSoftmaxProb_apply (i : Fin 2) (w : Fin 1 → ℝ) :
    logisticSoftmaxProb i w =
      Finset.univ.softmax (fun j : Fin 2 ↦ if j = 0 then w 0 else 0) i := by rfl

/-- `logisticSoftmaxProb` is strictly positive for all classes and parameters. -/
theorem logisticSoftmaxProb_pos (i : Fin 2) (w : Fin 1 → ℝ) :
    0 < logisticSoftmaxProb i w :=
  Finset.softmax_pos Finset.univ_nonempty _ i

/-- `logisticSoftmaxProb` sums to $1$ across classes for every parameter vector. -/
theorem logisticSoftmaxProb_sum (w : Fin 1 → ℝ) :
    ∑ i : Fin 2, logisticSoftmaxProb i w = 1 :=
  Finset.sum_softmax Finset.univ_nonempty _

/-- `logisticSoftmaxProb` is smooth of arbitrary order $n \in \mathbb{N}_\infty$. -/
theorem logisticSoftmaxProb_contDiff (n : ℕ∞) (i : Fin 2) :
    ContDiff ℝ n (logisticSoftmaxProb i) := by
  have hfun : logisticSoftmaxProb i = fun w : Fin 1 → ℝ ↦
      Real.exp (if i = 0 then w 0 else 0) /
        ∑ j : Fin 2, Real.exp (if j = 0 then w 0 else 0) := by
    ext w; rfl
  rw [hfun]
  have hproj : ContDiff ℝ n (fun w : Fin 1 → ℝ ↦ w 0) := contDiff_pi.mp contDiff_id 0
  have hcoord : ∀ j : Fin 2,
      ContDiff ℝ n (fun w : Fin 1 → ℝ ↦ Real.exp (if j = 0 then w 0 else 0)) := by
    intro j
    by_cases hj : j = 0
    · simp only [hj, ↓reduceIte]
      exact Real.contDiff_exp.comp hproj
    · simp only [hj, ↓reduceIte]
      exact contDiff_const
  exact (hcoord i).div (ContDiff.sum fun j _ ↦ hcoord j) fun w ↦
    (Finset.sum_exp_pos Finset.univ_nonempty _).ne'

/-- Strict Fisher rank bound $\mathrm{rank}\, F(w) < 2$ on `logisticSoftmaxProb`. -/
theorem fisherMatrix_logisticSoftmaxProb_rank_lt (w : Fin 1 → ℝ) :
    (fisherMatrix logisticSoftmaxProb w).rank < 2 :=
  fisherMatrix_rank_lt logisticSoftmaxProb_pos logisticSoftmaxProb_sum fun i ↦
    (logisticSoftmaxProb_contDiff 1 i).contDiffAt.differentiableAt (by norm_num)

/-- Two-class, two-parameter softmax model $p_i(w) = \mathrm{softmax}(w_0, w_1)_i$ on
`Fin 2 → ℝ`, exhibiting rank drop $\mathrm{rank}\, F(w) = 1 < 2 = P = C$. -/
noncomputable def softmax2Prob (i : Fin 2) (w : Fin 2 → ℝ) : ℝ :=
  Finset.univ.softmax w i

/-- Evaluation formula for `softmax2Prob`. -/
@[simp]
theorem softmax2Prob_apply (i : Fin 2) (w : Fin 2 → ℝ) :
    softmax2Prob i w = Finset.univ.softmax w i := by rfl

/-- `softmax2Prob` is strictly positive for all classes and parameters. -/
theorem softmax2Prob_pos (i : Fin 2) (w : Fin 2 → ℝ) :
    0 < softmax2Prob i w :=
  Finset.softmax_pos Finset.univ_nonempty w i

/-- `softmax2Prob` sums to $1$ across classes for every parameter vector. -/
theorem softmax2Prob_sum (w : Fin 2 → ℝ) :
    ∑ i : Fin 2, softmax2Prob i w = 1 :=
  Finset.sum_softmax Finset.univ_nonempty w

/-- `softmax2Prob` is $C^\infty$ in the parameter vector $w \in \mathbb{R}^2$. -/
theorem softmax2Prob_contDiff (n : ℕ∞) (i : Fin 2) :
    ContDiff ℝ n (softmax2Prob i) := by
  have hfun : softmax2Prob i = fun w : Fin 2 → ℝ ↦
      Real.exp (w i) / ∑ j : Fin 2, Real.exp (w j) := by
    ext w; rfl
  rw [hfun]
  have hproj : ∀ j : Fin 2, ContDiff ℝ n (fun w : Fin 2 → ℝ ↦ w j) :=
    fun j ↦ contDiff_pi.mp contDiff_id j
  exact (Real.contDiff_exp.comp (hproj i)).div
    (ContDiff.sum fun j _ ↦ Real.contDiff_exp.comp (hproj j)) fun w ↦
      (Finset.sum_exp_pos Finset.univ_nonempty w).ne'

/-- At $w = 0$, the $2 \times 2$ Fisher matrix of `softmax2Prob` is nonzero and satisfies
$0 < \mathrm{rank}\, F(0) = 1 < 2$, simultaneously witnessing positive semidefiniteness, strict
rank deficiency below the ambient dimension $P = 2$, the covariance identity, the second-order
KL Taylor bound, and the expected-Hessian identity. -/
theorem softmax2Prob_witness_summary :
    (fisherMatrix softmax2Prob 0).PosSemidef ∧
    (fisherMatrix softmax2Prob 0).rank = 1 ∧
    (fisherMatrix softmax2Prob 0).rank < 2 ∧
    fisherMatrix softmax2Prob 0 =
      discreteCovMatrix (fun i ↦ softmax2Prob i 0)
        (fun i ↦ paramGrad (infoLoss softmax2Prob i) 0) ∧
    fisherMatrix softmax2Prob 0 =
      ∑ i : Fin 2, softmax2Prob i 0 • paramHessian (infoLoss softmax2Prob i) 0 ∧
    ∃ r > 0, ∃ M ≥ 0, ∀ δw : Fin 2 → ℝ, ‖δw‖ < r →
      |klDivergence (fun i ↦ softmax2Prob i (0 + δw)) (fun i ↦ softmax2Prob i 0) -
          (1 / 2 : ℝ) * dotProduct δw (fisherMatrix softmax2Prob 0 *ᵥ δw)| ≤ M * ‖δw‖ ^ 3 := by
  have hdiff : ∀ i : Fin 2, DifferentiableAt ℝ (softmax2Prob i) 0 :=
    fun i ↦ (softmax2Prob_contDiff 1 i).contDiffAt.differentiableAt (by norm_num)
  have hlt : (fisherMatrix softmax2Prob 0).rank < 2 :=
    fisherMatrix_rank_lt softmax2Prob_pos softmax2Prob_sum hdiff
  let g : Fin 2 → (Fin 2 → ℝ) :=
    fun i ↦ paramGrad (fun w' ↦ Real.log (softmax2Prob i w')) 0
  have hlog0 : g 0 0 = 1 / 2 := by
    have hlog_diff : DifferentiableAt ℝ (fun w' : Fin 2 → ℝ ↦ Real.log (softmax2Prob 0 w')) 0 :=
      ((hdiff 0).hasFDerivAt.log (softmax2Prob_pos 0 0).ne').differentiableAt
    have hd1 : HasDerivAt
        (fun s : ℝ ↦ Real.log (softmax2Prob 0 (0 + s • Pi.single 0 1)))
        (∑ a : Fin 2, (Pi.single 0 (1 : ℝ) : Fin 2 → ℝ) a *
          partialParam (fun w' ↦ Real.log (softmax2Prob 0 w')) a 0) 0 := by
      simpa using hasDerivAt_line_partialParam (w := (0 : Fin 2 → ℝ))
        (δw := Pi.single 0 1) (t := 0) (by simpa using hlog_diff)
    have hfun1 : (fun s : ℝ ↦ Real.log (softmax2Prob 0 (0 + s • Pi.single 0 1))) =
        fun s : ℝ ↦ s - Real.log (Real.exp s + Real.exp 0) := by
      ext s
      rw [softmax2Prob_apply, Finset.log_softmax Finset.univ_nonempty _ 0]
      simp [Finset.logSumExp_def, Fin.sum_univ_two, Pi.single_apply]
    rw [hfun1] at hd1
    have hexp_pos : (0 : ℝ) < Real.exp 0 + Real.exp 0 := by positivity
    have hd2 : HasDerivAt (fun s : ℝ ↦ s - Real.log (Real.exp s + Real.exp 0))
        (1 - Real.exp 0 / (Real.exp 0 + Real.exp 0)) 0 := by
      have hexp := (Real.hasDerivAt_exp 0).add_const (Real.exp 0)
      exact (hasDerivAt_id 0).sub (hexp.log hexp_pos.ne')
    have heq_d := hd1.unique hd2
    rw [Fin.sum_univ_two] at heq_d
    simp only [Pi.single_eq_same, one_mul, Pi.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0),
      zero_mul, add_zero, Real.exp_zero] at heq_d
    dsimp only [g]
    rw [paramGrad_apply, heq_d]
    norm_num
  have hg0_ne : g 0 ≠ 0 := by
    intro h0
    have := congr_fun h0 0
    rw [hlog0] at this
    norm_num at this
  have hrk_ge : 1 ≤ (fisherMatrix softmax2Prob 0).rank := by
    rw [fisherMatrix_rank_eq_finrank_span_scoreGrad (fun i ↦ softmax2Prob_pos i 0)]
    have hsub : Submodule.span ℝ ({g 0} : Set (Fin 2 → ℝ)) ≤
        Submodule.span ℝ (Set.range g) :=
      Submodule.span_mono (Set.singleton_subset_iff.mpr ⟨0, rfl⟩)
    calc
      1 = Module.finrank ℝ (Submodule.span ℝ ({g 0} : Set (Fin 2 → ℝ))) :=
        (finrank_span_singleton hg0_ne).symm
      _ ≤ Module.finrank ℝ (Submodule.span ℝ (Set.range g)) := Submodule.finrank_mono hsub
  have hrk_eq : (fisherMatrix softmax2Prob 0).rank = 1 := by omega
  exact ⟨fisherMatrix_posSemidef (fun i ↦ softmax2Prob_pos i 0), hrk_eq, hlt,
    fisherMatrix_eq_discreteCovMatrix_infoLossGrad softmax2Prob_pos softmax2Prob_sum hdiff,
    fisherMatrix_eq_sum_smul_paramHessian_infoLoss softmax2Prob_pos softmax2Prob_sum
      (fun i ↦ softmax2Prob_contDiff 2 i),
    klDivergence_taylor_second_order_of_contDiff softmax2Prob_pos softmax2Prob_sum
      (fun i ↦ softmax2Prob_contDiff 3 i)⟩

end Papers.arxiv_2305_05601

end
