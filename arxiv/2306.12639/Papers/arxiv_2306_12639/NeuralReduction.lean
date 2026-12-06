module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cassidy K. Buhler, Hande Y. Benson,
   "Efficient Solution of Portfolio Optimization Problems via Dimension Reduction and
   Sparsification", arXiv:2306.12639 (v1), https://arxiv.org/abs/2306.12639v1. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_12639.PortfolioModel
public import PaperLib.NumericalAnalysis.NeuralNetwork.Recurrent
public import PaperLib.Analysis.GibbsMeasuresAs.LogSumExp
public import PaperLib.Optimization.FirstOrder.Adam
public import PaperLib.Statistics.Clustering.KMeans

import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# LSTM Dimension Reduction, Adam Optimization, and Classification Metrics

This module formalizes Sections 2.1, 4.1 (Tables 2, 5, and 6), and Appendix A.1 (Table A1) of
Buhler and Benson, *"Efficient Solution of Portfolio Optimization Problems via Dimension Reduction
and Sparsification"* (`arXiv:2306.12639v1`) under standard Lean axioms:

1. **Train/test row partitions and LSTM reduction support** (Section 2.1): `trainReturns` and
   `testReturns` partitioning historical returns `X : Matrix (Fin m) ι ℝ` at cutoff `t ≤ m`,
   together with `predictedSupport`, covariance positive semidefiniteness
   `reducedCov_predictedSupport_posSemidef`, and Markowitz exactness
   `markowitzVal_reduced_predictedSupport_eq` bridging to `PortfolioModel`.
2. **5-layer LSTM classifier, activation/loss functions, and witnesses** (Section 2.1,
   Appendix A.1 Table A1): exponential identities for `Real.tanh` and `Real.sigmoid`,
   `LstmClassifier` built from `NeuralNetwork.LstmCell`, `NeuralNetwork.AffineLayer`, and
   `Finset.softmax`, `crossEntropyLoss` and `weightedCrossEntropyLoss` nonnegativity, and
   non-degenerate `LstmClassifier 1 150 2` and `LstmClassifier 1 2 2` witnesses.
3. **Adam optimizer hyperparameters and regularity** (Section 4.1 Table 2): canonical
   `Optimization.AdamParams` instantiation `paperAdamParams`, L2-regularized gradient operator
   `l2RegGrad`, admissibility `paperAdamParams_isAdmissible`, denominator and step regularity
   `paperAdam_regularity`, and one-step displacement bound `abs_adamStep_init_paperAdam_lt`.
4. **Confusion matrix counts and classification accuracy** (Section 4.1 Tables 5 & 6): canonical
   `ConfusionMatrix` instances `lpConfusionMatrix` and `lstmConfusionMatrix`,
   empirical perfect-accuracy characterization `classifier_accuracy_eq_one_iff` via
   `confusionMatrixOfClassifier`, and exact verification of Tables 5 and 6.

## Main declarations

- `trainReturns`, `testReturns`, `trainReturns_eq_of_lt`, `testReturns_eq_of_le`,
  `predictedSupport`, `mem_predictedSupport_iff`, `reducedCov_predictedSupport_posSemidef`,
  `reducedCov_sampleCovMatrix_predictedSupport_posSemidef`,
  `markowitzVal_reduced_predictedSupport_eq`.
- `tanh_eq_exp_sub_div_add`, `sigmoid_eq_div_one_add_exp`, `LstmClassifier`,
  `LstmClassifier.paramCount`, `LstmClassifier.logits`, `LstmClassifier.probs`,
  `LstmClassifier.probs_nonneg`, `LstmClassifier.probs_pos`, `LstmClassifier.probs_le_one`,
  `LstmClassifier.sum_probs_eq_one`, `LstmClassifier.isSimplexWeightOn_probs`,
  `LstmClassifier.continuous_logits`, `LstmClassifier.continuous_probs`, `crossEntropyLoss`,
  `weightedCrossEntropyLoss`, `weightedCrossEntropyLoss_one`, `crossEntropyLoss_nonneg`,
  `weightedCrossEntropyLoss_nonneg`, `weightedCrossEntropyLoss_probs_nonneg`,
  `invPriorWeights_nonneg_and_minority_gt`, `exists_lstmClassifier_nontrivial_150`,
  `sampleLstmClassifier2`, `sampleLstmClassifier2_witness`.
- `paperAdamParams`, `paperAdamL2Reg`, `paperAdamMaxEpochs`, `paperAdamMiniBatchSize`,
  `paperAdamNumMiniBatches`, `l2RegGrad`, `paperAdamParams_isAdmissible`, `paperAdam_regularity`,
  `abs_adamStep_init_paperAdam_lt`.
- `ConfusionMatrix`, `confusionMatrixOfClassifier`, `lpConfusionMatrix`, `lstmConfusionMatrix`,
  `classifier_accuracy_nonneg`, `classifier_accuracy_le_one`, `classifier_accuracy_eq_one_iff`,
  `table5_lp_accuracy_eq`, `table6_lstm_accuracy_eq`.

## Source correspondence

- `main.tex` (`arXiv:2306.12639v1`):
  - Section 2.1: train/test row split, 5-layer LSTM architecture, and reduction
    support `predictedSupport`.
  - Section 4.1: Adam optimizer hyperparameters (Table 2) and confusion matrix
    accuracy metrics (Tables 5 and 6).
  - Appendix A.1: activation and loss functions (Table A1).

## Source notes

- In Section 2.1 (`main.tex` line 338), `"After we train the network based on
  X_test"` is a typographical slip for `"based on X_train"` (cf. lines 328 and 332–336).
-/

public section

namespace Papers.arxiv_2306_12639

open Matrix Optimization ProbabilityTheory

section ConfusionMatrixDefs

/-- Binary classification confusion matrix recording counts `(tp, fn, fp, tn)`. -/
structure ConfusionMatrix where
  /-- True positive count. -/
  tp : ℕ
  /-- False negative count. -/
  fn : ℕ
  /-- False positive count. -/
  fp : ℕ
  /-- True negative count. -/
  tn : ℕ

/-- Decidable equality on `ConfusionMatrix`. -/
@[nolint defsWithUnderscore]
local instance instDecidableEqConfusionMatrix : DecidableEq ConfusionMatrix
  | ⟨tp₁, fn₁, fp₁, tn₁⟩, ⟨tp₂, fn₂, fp₂, tn₂⟩ =>
    if h : tp₁ = tp₂ ∧ fn₁ = fn₂ ∧ fp₁ = fp₂ ∧ tn₁ = tn₂ then
      isTrue (by rcases h with ⟨rfl, rfl, rfl, rfl⟩; rfl)
    else
      isFalse (by intro heq; cases heq; exact h ⟨rfl, rfl, rfl, rfl⟩)

/-- Total sample count `tp + fn + fp + tn`. -/
@[simp] def ConfusionMatrix.total (cm : ConfusionMatrix) : ℕ :=
  cm.tp + cm.fn + cm.fp + cm.tn

lemma ConfusionMatrix.total_def (cm : ConfusionMatrix) :
    cm.total = cm.tp + cm.fn + cm.fp + cm.tn := by rfl

/-- Total actual positives `tp + fn`. -/
def ConfusionMatrix.posTotal (cm : ConfusionMatrix) : ℕ :=
  cm.tp + cm.fn

lemma ConfusionMatrix.posTotal_def (cm : ConfusionMatrix) :
    cm.posTotal = cm.tp + cm.fn := by rfl

/-- Total actual negatives `fp + tn`. -/
def ConfusionMatrix.negTotal (cm : ConfusionMatrix) : ℕ :=
  cm.fp + cm.tn

lemma ConfusionMatrix.negTotal_def (cm : ConfusionMatrix) :
    cm.negTotal = cm.fp + cm.tn := by rfl

/-- Total predicted positives `tp + fp`. -/
def ConfusionMatrix.predPosTotal (cm : ConfusionMatrix) : ℕ :=
  cm.tp + cm.fp

lemma ConfusionMatrix.predPosTotal_def (cm : ConfusionMatrix) :
    cm.predPosTotal = cm.tp + cm.fp := by rfl

/-- Classification accuracy `(tp + tn) / total` (with `0 / 0 = 0`). -/
@[simp] noncomputable def ConfusionMatrix.accuracy (cm : ConfusionMatrix) : ℝ :=
  ((cm.tp : ℝ) + (cm.tn : ℝ)) / ((cm.tp : ℝ) + (cm.fn : ℝ) + (cm.fp : ℝ) + (cm.tn : ℝ))

lemma ConfusionMatrix.accuracy_nonneg (cm : ConfusionMatrix) : 0 ≤ cm.accuracy := by
  rw [ConfusionMatrix.accuracy]
  exact div_nonneg (add_nonneg (Nat.cast_nonneg cm.tp) (Nat.cast_nonneg cm.tn)) (by positivity)

lemma ConfusionMatrix.accuracy_le_one (cm : ConfusionMatrix) : cm.accuracy ≤ 1 := by
  rw [ConfusionMatrix.accuracy]
  exact div_le_one_of_le₀
    (by linarith [Nat.cast_nonneg (α := ℝ) cm.fn, Nat.cast_nonneg (α := ℝ) cm.fp])
    (by positivity)

/-- Empirical confusion matrix of a binary classifier `yPred` against ground truth `yTrue`. -/
def confusionMatrixOfClassifier {ι : Type*} [Fintype ι] (yTrue yPred : ι → Bool) :
    ConfusionMatrix where
  tp := (Finset.univ.filter fun i ↦ yTrue i = true ∧ yPred i = true).card
  fn := (Finset.univ.filter fun i ↦ yTrue i = true ∧ yPred i = false).card
  fp := (Finset.univ.filter fun i ↦ yTrue i = false ∧ yPred i = true).card
  tn := (Finset.univ.filter fun i ↦ yTrue i = false ∧ yPred i = false).card

lemma accuracy_confusionMatrixOfClassifier_eq {ι : Type*} [Fintype ι] (yTrue yPred : ι → Bool) :
    (confusionMatrixOfClassifier yTrue yPred).accuracy =
      classificationAccuracy Finset.univ yTrue yPred := by
  classical
  rw [ConfusionMatrix.accuracy, classificationAccuracy_apply]
  have hnum : (confusionMatrixOfClassifier yTrue yPred).tp +
      (confusionMatrixOfClassifier yTrue yPred).tn =
      (Finset.univ.filter fun i ↦ yTrue i = yPred i).card := by
    rw [confusionMatrixOfClassifier, ← Finset.card_union_of_disjoint]
    · congr 1; ext i
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      cases yTrue i <;> cases yPred i <;> simp
    · rw [Finset.disjoint_filter]; intro i _ h1 h2; exact absurd h1.1 (by simp [h2.1])
  have hden : (confusionMatrixOfClassifier yTrue yPred).tp +
      (confusionMatrixOfClassifier yTrue yPred).fn +
      (confusionMatrixOfClassifier yTrue yPred).fp +
      (confusionMatrixOfClassifier yTrue yPred).tn = (Finset.univ : Finset ι).card := by
    dsimp only [confusionMatrixOfClassifier]
    have h12 : (Finset.univ.filter fun i ↦ yTrue i = true ∧ yPred i = true).card +
        (Finset.univ.filter fun i ↦ yTrue i = true ∧ yPred i = false).card =
        (Finset.univ.filter fun i ↦ yTrue i = true).card := by
      rw [← Finset.card_union_of_disjoint]
      · congr 1; ext i
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
        cases yTrue i <;> cases yPred i <;> simp
      · rw [Finset.disjoint_filter]; intro i _ h1 h2; exact absurd h1.2 (by simp [h2.2])
    have h34 : (Finset.univ.filter fun i ↦ yTrue i = false ∧ yPred i = true).card +
        (Finset.univ.filter fun i ↦ yTrue i = false ∧ yPred i = false).card =
        (Finset.univ.filter fun i ↦ yTrue i = false).card := by
      rw [← Finset.card_union_of_disjoint]
      · congr 1; ext i
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
        cases yTrue i <;> cases yPred i <;> simp
      · rw [Finset.disjoint_filter]; intro i _ h1 h2; exact absurd h1.2 (by simp [h2.2])
    have h1234 : (Finset.univ.filter fun i ↦ yTrue i = true).card +
        (Finset.univ.filter fun i ↦ yTrue i = false).card = (Finset.univ : Finset ι).card := by
      rw [← Finset.card_union_of_disjoint]
      · congr 1; ext i
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
        cases yTrue i <;> simp
      · rw [Finset.disjoint_filter]; intro i _ h1 h2; exact absurd h1 (by simp [h2])
    omega
  have hnum' : ((confusionMatrixOfClassifier yTrue yPred).tp : ℝ) +
      ((confusionMatrixOfClassifier yTrue yPred).tn : ℝ) =
      ((Finset.univ.filter fun i ↦ yTrue i = yPred i).card : ℝ) := by
    exact_mod_cast hnum
  have hden' : ((confusionMatrixOfClassifier yTrue yPred).tp : ℝ) +
      ((confusionMatrixOfClassifier yTrue yPred).fn : ℝ) +
      ((confusionMatrixOfClassifier yTrue yPred).fp : ℝ) +
      ((confusionMatrixOfClassifier yTrue yPred).tn : ℝ) = ((Finset.univ : Finset ι).card : ℝ) := by
    exact_mod_cast hden
  rw [hnum', hden']

end ConfusionMatrixDefs

/-! ### 1. Train/Test Row Partition and LSTM Reduction Support (Section 2.1) -/

section TrainTestSplit

/-- First `t` rows (`X_train`) of an `m × ι` historical return matrix `X` for `t ≤ m`. -/
def trainReturns {m : ℕ} {ι : Type*} (X : Matrix (Fin m) ι ℝ) (t : ℕ) (ht : t ≤ m) :
    Matrix (Fin t) ι ℝ :=
  Matrix.of fun (r : Fin t) j ↦ X (Fin.castLE ht r) j

lemma trainReturns_def {m : ℕ} {ι : Type*} (X : Matrix (Fin m) ι ℝ) (t : ℕ) (ht : t ≤ m) :
    trainReturns X t ht = Matrix.of fun (r : Fin t) j ↦ X (Fin.castLE ht r) j := by rfl

@[simp, grind =]
lemma trainReturns_apply {m : ℕ} {ι : Type*} (X : Matrix (Fin m) ι ℝ) (t : ℕ) (ht : t ≤ m)
    (r : Fin t) (j : ι) :
    trainReturns X t ht r j = X (Fin.castLE ht r) j := by rfl

/-- Remaining `m - t` rows (`X_test`) of an `m × ι` historical return matrix `X` for `t ≤ m`. -/
def testReturns {m : ℕ} {ι : Type*} (X : Matrix (Fin m) ι ℝ) (t : ℕ) (ht : t ≤ m) :
    Matrix (Fin (m - t)) ι ℝ :=
  Matrix.of fun r j ↦ X ⟨t + r.1, by omega⟩ j

lemma testReturns_def {m : ℕ} {ι : Type*} (X : Matrix (Fin m) ι ℝ) (t : ℕ) (ht : t ≤ m) :
    testReturns X t ht = Matrix.of fun r j ↦ X ⟨t + r.1, by omega⟩ j := by rfl

@[simp, grind =]
lemma testReturns_apply {m : ℕ} {ι : Type*} (X : Matrix (Fin m) ι ℝ) (t : ℕ) (ht : t ≤ m)
    (r : Fin (m - t)) (j : ι) :
    testReturns X t ht r j = X ⟨t + r.1, by omega⟩ j := by rfl

/-- Every row `r` with `r.1 < t` appears in `trainReturns X t ht`. -/
theorem trainReturns_eq_of_lt {m : ℕ} {ι : Type*} (X : Matrix (Fin m) ι ℝ) (t : ℕ) (ht : t ≤ m)
    {r : Fin m} (hr : r.1 < t) (j : ι) :
    trainReturns X t ht ⟨r.1, hr⟩ j = X r j := by
  rw [trainReturns_apply]
  rfl

/-- Every row `r` with `t ≤ r.1` appears in `testReturns X t ht` at index `r.1 - t`. -/
theorem testReturns_eq_of_le {m : ℕ} {ι : Type*} (X : Matrix (Fin m) ι ℝ) (t : ℕ) (ht : t ≤ m)
    {r : Fin m} (hr : t ≤ r.1) (j : ι) :
    testReturns X t ht ⟨r.1 - t, by omega⟩ j = X r j := by
  rw [testReturns_apply]
  congr 1
  ext
  simp only
  omega

/-- Set of assets predicted to remain in the reduced problem (`yHat i ≠ 0`). -/
noncomputable def predictedSupport {ι : Type*} [Fintype ι] (yHat : ι → ℝ) : Finset ι :=
  by classical exact Finset.univ.filter fun i ↦ yHat i ≠ 0

lemma predictedSupport_def {ι : Type*} [Fintype ι] (yHat : ι → ℝ) :
    predictedSupport yHat = (by classical exact Finset.univ.filter fun i ↦ yHat i ≠ 0) := by rfl

@[simp, grind =]
lemma mem_predictedSupport_iff {ι : Type*} [Fintype ι] {yHat : ι → ℝ} {i : ι} :
    i ∈ predictedSupport yHat ↔ yHat i ≠ 0 := by
  classical
  simp [predictedSupport_def]

/-- Principal submatrix reduction onto `predictedSupport yHat` preserves positive semidefiniteness.
-/
theorem reducedCov_predictedSupport_posSemidef {ι : Type*} [Fintype ι]
    {cov : Matrix ι ι ℝ} (hcov : cov.PosSemidef) (yHat : ι → ℝ) :
    (reducedCov cov (predictedSupport yHat)).PosSemidef := by
      exact posSemidef_reducedCov hcov (predictedSupport yHat)

/-- Principal submatrix reduction of `sampleCovMatrix X` onto `predictedSupport yHat` is positive
semidefinite. -/
theorem reducedCov_sampleCovMatrix_predictedSupport_posSemidef {τ ι : Type*}
    [Fintype τ] [Fintype ι] (X : Matrix τ ι ℝ) (yHat : ι → ℝ) :
    (reducedCov (sampleCovMatrix X) (predictedSupport yHat)).PosSemidef := by
      exact reducedCov_predictedSupport_posSemidef (posSemidef_sampleCovMatrix X) yHat

/-- If every active asset `wStar i ≠ 0` of a Markowitz-optimal portfolio satisfies `yHat i ≠ 0`,
then Markowitz optimality and optimal value are preserved on `predictedSupport yHat`. -/
theorem markowitzVal_reduced_predictedSupport_eq {ι : Type*} [Fintype ι]
    {μ : ι → ℝ} {cov : Matrix ι ι ℝ} {lam : ℝ} {yHat wStar : ι → ℝ}
    (hwStar : IsMarkowitzOptimal μ cov lam wStar)
    (hpred : ∀ i, wStar i ≠ 0 → yHat i ≠ 0) :
    Nonempty {i : ι // i ∈ predictedSupport yHat} ∧
      IsMarkowitzOptimal (reducedMean μ (predictedSupport yHat))
        (reducedCov cov (predictedSupport yHat)) lam
        (restrictPortfolio (predictedSupport yHat) wStar) ∧
      markowitzVal (reducedMean μ (predictedSupport yHat))
        (reducedCov cov (predictedSupport yHat)) lam =
        markowitzVal μ cov lam ∧
      ∀ uStar, IsMarkowitzOptimal (reducedMean μ (predictedSupport yHat))
          (reducedCov cov (predictedSupport yHat)) lam uStar →
        IsMarkowitzOptimal μ cov lam (embedPortfolio (predictedSupport yHat) uStar) := by
  exact markowitzVal_reduced_eq_of_support_subset hwStar fun i hi ↦
    mem_predictedSupport_iff.mpr (hpred i hi)

end TrainTestSplit

/-! ### 2. 5-Layer LSTM Classifier and Activation / Loss Functions (Section 2.1, App. A.1) -/

section LstmClassifierAndLosses

/-- Hyperbolic tangent exponential identity
`Real.tanh x = (Real.exp x - Real.exp (-x)) / (Real.exp x + Real.exp (-x))`. -/
theorem tanh_eq_exp_sub_div_add (x : ℝ) :
    Real.tanh x = (Real.exp x - Real.exp (-x)) / (Real.exp x + Real.exp (-x)) := by
  rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq,
    div_div_div_cancel_right₀ (by norm_num : (2 : ℝ) ≠ 0)]

/-- Logistic sigmoid exponential identity `Real.sigmoid x = 1 / (1 + Real.exp (-x))`. -/
theorem sigmoid_eq_div_one_add_exp (x : ℝ) :
    Real.sigmoid x = 1 / (1 + Real.exp (-x)) := by
  rw [Real.sigmoid_def, one_div]

/-- Five-layer LSTM classification architecture: a sequence input of width `inDim`, an LSTM layer
of hidden size `hidDim` (using `tanh` state and `sigmoid` gate activations), a fully connected
`AffineLayer` projecting to `numClasses` logits, followed by softmax and weighted cross-entropy
loss. -/
@[ext]
structure LstmClassifier (inDim hidDim numClasses : ℕ) where
  /-- Recurrent LSTM layer mapping `Fin seqLen → Fin inDim → ℝ` to final state in `ℝ^hidDim`. -/
  lstm : NeuralNetwork.LstmCell inDim hidDim
  /-- Fully connected classification head mapping `ℝ^hidDim` to `numClasses` class logits. -/
  head : NeuralNetwork.AffineLayer hidDim numClasses

namespace LstmClassifier

/-- Total scalar parameter count of an `LstmClassifier`. -/
def paramCount {inDim hidDim numClasses : ℕ}
    (net : LstmClassifier inDim hidDim numClasses) : ℕ :=
  net.lstm.paramCount + net.head.paramCount

lemma paramCount_def {inDim hidDim numClasses : ℕ}
    (net : LstmClassifier inDim hidDim numClasses) :
    net.paramCount = net.lstm.paramCount + net.head.paramCount := by rfl

@[simp, grind =]
lemma paramCount_eq {inDim hidDim numClasses : ℕ}
    (net : LstmClassifier inDim hidDim numClasses) :
    net.paramCount = 4 * hidDim * (inDim + hidDim + 1) + numClasses * (hidDim + 1) := by
  rw [paramCount_def, net.lstm.paramCount_eq, net.head.paramCount_eq]

/-- Pre-softmax logits computed by applying `net.head` to the final LSTM hidden state. -/
noncomputable def logits {inDim hidDim numClasses seqLen : ℕ}
    (net : LstmClassifier inDim hidDim numClasses)
    (x : Fin seqLen → Fin inDim → ℝ) : Fin numClasses → ℝ :=
  net.head.eval (net.lstm.evalForwardFinal x)

lemma logits_def {inDim hidDim numClasses seqLen : ℕ}
    (net : LstmClassifier inDim hidDim numClasses)
    (x : Fin seqLen → Fin inDim → ℝ) :
    net.logits x = net.head.eval (net.lstm.evalForwardFinal x) := by rfl

@[simp, grind =]
lemma logits_apply {inDim hidDim numClasses seqLen : ℕ}
    (net : LstmClassifier inDim hidDim numClasses)
    (x : Fin seqLen → Fin inDim → ℝ) (k : Fin numClasses) :
    net.logits x k =
      (net.head.weight.mulVec (net.lstm.evalForwardFinal x)) k + net.head.bias k := by
  rw [net.logits_def, NeuralNetwork.AffineLayer.eval_apply]

/-- Class probabilities obtained by applying `Finset.softmax` over `Finset.univ` to `net.logits x`.
-/
noncomputable def probs {inDim hidDim numClasses seqLen : ℕ}
    (net : LstmClassifier inDim hidDim numClasses)
    (x : Fin seqLen → Fin inDim → ℝ) : Fin numClasses → ℝ :=
  Finset.softmax Finset.univ (net.logits x)

lemma probs_def {inDim hidDim numClasses seqLen : ℕ}
    (net : LstmClassifier inDim hidDim numClasses)
    (x : Fin seqLen → Fin inDim → ℝ) :
    net.probs x = Finset.softmax Finset.univ (net.logits x) := by rfl

@[simp, grind =]
lemma probs_apply {inDim hidDim numClasses seqLen : ℕ}
    (net : LstmClassifier inDim hidDim numClasses)
    (x : Fin seqLen → Fin inDim → ℝ) (k : Fin numClasses) :
    net.probs x k =
      Real.exp (net.logits x k) / ∑ j : Fin numClasses, Real.exp (net.logits x j) := by
  rw [net.probs_def, Finset.softmax_apply]

/-- Class probabilities produced by `LstmClassifier.probs` are always nonnegative. -/
theorem probs_nonneg {inDim hidDim numClasses seqLen : ℕ}
    (net : LstmClassifier inDim hidDim numClasses)
    (x : Fin seqLen → Fin inDim → ℝ) (k : Fin numClasses) :
    0 ≤ net.probs x k := by exact Finset.softmax_nonneg Finset.univ (net.logits x) k

/-- When `0 < numClasses`, every predicted class probability `net.probs x k` is strictly positive.
-/
theorem probs_pos {inDim hidDim numClasses seqLen : ℕ}
    (net : LstmClassifier inDim hidDim numClasses) (hC : 0 < numClasses)
    (x : Fin seqLen → Fin inDim → ℝ) (k : Fin numClasses) :
    0 < net.probs x k := by
  have hne : (Finset.univ : Finset (Fin numClasses)).Nonempty := ⟨⟨0, hC⟩, Finset.mem_univ _⟩
  exact Finset.softmax_pos hne (net.logits x) k

/-- Every predicted class probability `net.probs x k` is at most `1`. -/
theorem probs_le_one {inDim hidDim numClasses seqLen : ℕ}
    (net : LstmClassifier inDim hidDim numClasses)
    (x : Fin seqLen → Fin inDim → ℝ) (k : Fin numClasses) :
    net.probs x k ≤ 1 := by exact Finset.softmax_le_one (net.logits x) (Finset.mem_univ k)

/-- When `0 < numClasses`, predicted class probabilities sum to `1`. -/
theorem sum_probs_eq_one {inDim hidDim numClasses seqLen : ℕ}
    (net : LstmClassifier inDim hidDim numClasses) (hC : 0 < numClasses)
    (x : Fin seqLen → Fin inDim → ℝ) :
    ∑ k : Fin numClasses, net.probs x k = 1 := by
  have hne : (Finset.univ : Finset (Fin numClasses)).Nonempty := ⟨⟨0, hC⟩, Finset.mem_univ _⟩
  exact Finset.sum_softmax hne (net.logits x)

/-- When `0 < numClasses`, `net.probs x` is a simplex weight vector on `Finset.univ`. -/
theorem isSimplexWeightOn_probs {inDim hidDim numClasses seqLen : ℕ}
    (net : LstmClassifier inDim hidDim numClasses) (hC : 0 < numClasses)
    (x : Fin seqLen → Fin inDim → ℝ) :
    (Finset.univ : Finset (Fin numClasses)).IsSimplexWeightOn (net.probs x) := by
  have hne : (Finset.univ : Finset (Fin numClasses)).Nonempty := ⟨⟨0, hC⟩, Finset.mem_univ _⟩
  exact Finset.isSimplexWeightOn_softmax hne (net.logits x)

/-- Sequence-to-logits map `x ↦ net.logits x` is continuous. -/
theorem continuous_logits {inDim hidDim numClasses seqLen : ℕ}
    (net : LstmClassifier inDim hidDim numClasses) :
    Continuous (net.logits (seqLen := seqLen)) := by
  change Continuous (fun x ↦ net.head.eval (net.lstm.evalForwardFinal x))
  exact net.head.continuous_eval.comp net.lstm.continuous_evalForwardFinal

/-- When `0 < numClasses`, the sequence-to-probabilities map `x ↦ net.probs x` is continuous. -/
theorem continuous_probs {inDim hidDim numClasses seqLen : ℕ}
    (net : LstmClassifier inDim hidDim numClasses) (hC : 0 < numClasses) :
    Continuous (net.probs (seqLen := seqLen)) := by
  have hne : (Finset.univ : Finset (Fin numClasses)).Nonempty := ⟨⟨0, hC⟩, Finset.mem_univ _⟩
  refine continuous_pi fun k ↦ ?_
  have hfun : (fun x : Fin seqLen → Fin inDim → ℝ ↦ net.probs x k) =
      fun x ↦ Real.exp (net.logits x k) / ∑ j : Fin numClasses, Real.exp (net.logits x j) := by
    ext x
    exact net.probs_apply x k
  rw [hfun]
  have hnum : Continuous fun x : Fin seqLen → Fin inDim → ℝ ↦ Real.exp (net.logits x k) :=
    Real.continuous_exp.comp ((continuous_apply k).comp net.continuous_logits)
  have hden : Continuous fun x : Fin seqLen → Fin inDim → ℝ ↦
      ∑ j : Fin numClasses, Real.exp (net.logits x j) :=
    continuous_finsetSum Finset.univ fun j _ ↦
      Real.continuous_exp.comp ((continuous_apply j).comp net.continuous_logits)
  exact hnum.div hden fun x ↦ (Finset.sum_exp_pos hne (net.logits x)).ne'

end LstmClassifier

/-- Cross-entropy loss `-(1 / η) * ∑ k, y k * log (yHat k)`. -/
noncomputable def crossEntropyLoss {K : Type*} [Fintype K] (eta : ℝ) (y yHat : K → ℝ) : ℝ :=
  -(1 / eta) * ∑ k : K, y k * Real.log (yHat k)

lemma crossEntropyLoss_def {K : Type*} [Fintype K] (eta : ℝ) (y yHat : K → ℝ) :
    crossEntropyLoss eta y yHat = -(1 / eta) * ∑ k : K, y k * Real.log (yHat k) := by rfl

/-- Weighted cross-entropy loss `-(1 / η) * ∑ k, β k * y k * log (yHat k)`. -/
noncomputable def weightedCrossEntropyLoss {K : Type*} [Fintype K]
    (eta : ℝ) (beta y yHat : K → ℝ) : ℝ :=
  -(1 / eta) * ∑ k : K, beta k * y k * Real.log (yHat k)

lemma weightedCrossEntropyLoss_def {K : Type*} [Fintype K]
    (eta : ℝ) (beta y yHat : K → ℝ) :
    weightedCrossEntropyLoss eta beta y yHat =
      -(1 / eta) * ∑ k : K, beta k * y k * Real.log (yHat k) := by rfl

/-- Unit class weights reduce `weightedCrossEntropyLoss` to `crossEntropyLoss`. -/
@[simp, grind =]
theorem weightedCrossEntropyLoss_one {K : Type*} [Fintype K]
    (eta : ℝ) (y yHat : K → ℝ) :
    weightedCrossEntropyLoss eta (fun _ ↦ 1) y yHat = crossEntropyLoss eta y yHat := by
  simp [weightedCrossEntropyLoss_def, crossEntropyLoss_def]

/-- Nonnegativity of `weightedCrossEntropyLoss` under positive sample count `0 < η`, nonnegative
weights `0 ≤ β`, nonnegative targets `0 ≤ y`, and probability predictions `0 < yHat k ≤ 1`. -/
theorem weightedCrossEntropyLoss_nonneg {K : Type*} [Fintype K]
    {eta : ℝ} (heta : 0 < eta) {beta y yHat : K → ℝ}
    (hbeta : ∀ k, 0 ≤ beta k) (hy : ∀ k, 0 ≤ y k)
    (hyHat : ∀ k, 0 < yHat k ∧ yHat k ≤ 1) :
    0 ≤ weightedCrossEntropyLoss eta beta y yHat := by
  rw [weightedCrossEntropyLoss_def]
  have hpref : -(1 / eta) ≤ 0 := neg_nonpos.mpr (div_nonneg zero_le_one heta.le)
  have hsum : ∑ k : K, beta k * y k * Real.log (yHat k) ≤ 0 := by
    refine Finset.sum_nonpos fun k _ ↦ ?_
    exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (hbeta k) (hy k))
      (Real.log_nonpos (hyHat k).1.le (hyHat k).2)
  exact mul_nonneg_of_nonpos_of_nonpos hpref hsum

/-- Nonnegativity of `crossEntropyLoss` under `0 < η`, `0 ≤ y`, and `0 < yHat k ≤ 1`. -/
theorem crossEntropyLoss_nonneg {K : Type*} [Fintype K]
    {eta : ℝ} (heta : 0 < eta) {y yHat : K → ℝ}
    (hy : ∀ k, 0 ≤ y k) (hyHat : ∀ k, 0 < yHat k ∧ yHat k ≤ 1) :
    0 ≤ crossEntropyLoss eta y yHat := by
  rw [← weightedCrossEntropyLoss_one]
  exact weightedCrossEntropyLoss_nonneg heta (fun _ ↦ zero_le_one) hy hyHat

/-- Weighted cross-entropy loss evaluated on `net.probs x` is always nonnegative when
`0 < numClasses`, `0 < η`, `0 ≤ β`, and `0 ≤ y`. -/
theorem weightedCrossEntropyLoss_probs_nonneg {inDim hidDim numClasses seqLen : ℕ}
    (net : LstmClassifier inDim hidDim numClasses) (hC : 0 < numClasses)
    {eta : ℝ} (heta : 0 < eta) {beta y : Fin numClasses → ℝ}
    (hbeta : ∀ k, 0 ≤ beta k) (hy : ∀ k, 0 ≤ y k) (x : Fin seqLen → Fin inDim → ℝ) :
    0 ≤ weightedCrossEntropyLoss eta beta y (net.probs x) := by
  exact weightedCrossEntropyLoss_nonneg heta hbeta hy fun k ↦
    ⟨net.probs_pos hC x k, net.probs_le_one x k⟩

/-- Inverse-prior class weights `(prior k)⁻¹` for the weighted cross-entropy layer are nonnegative
and assign strictly larger weight to a minority class `c₁` with `0 < prior c₁ < prior c₀`. -/
theorem invPriorWeights_nonneg_and_minority_gt {K : Type*} {prior : K → ℝ}
    (hnn : ∀ k, 0 ≤ prior k) {c₀ c₁ : K} (hc₁ : 0 < prior c₁) (hlt : prior c₁ < prior c₀) :
    (∀ k, 0 ≤ (prior k)⁻¹) ∧ (prior c₀)⁻¹ < (prior c₁)⁻¹ := by
      exact ⟨fun k ↦ inv_nonneg.mpr (hnn k), inv_strictAnti₀ hc₁ hlt⟩

/-! #### Non-Degenerate `LstmClassifier 1 150 2` and `LstmClassifier 1 2 2` Witnesses -/

/-- Non-degenerate instantiation of `LstmClassifier 1 150 2` (using the paper's exact hidden
dimension `150`, input dimension `1`, and `2` classes), proving exact parameter count `91502`,
strictly positive probabilities summing to `1`, strict class separation, and nonnegative weighted
cross-entropy loss. -/
theorem exists_lstmClassifier_nontrivial_150 :
    ∃ (net : LstmClassifier 1 150 2) (x : Fin 2 → Fin 1 → ℝ) (beta y : Fin 2 → ℝ),
      net.paramCount = 91502 ∧
        net.lstm.inputGate.inWeight ≠ 0 ∧
        net.lstm.forgetGate.recWeight ≠ 0 ∧
        net.head.weight ≠ 0 ∧
        (∀ k, 0 < net.probs x k) ∧
        ∑ k : Fin 2, net.probs x k = 1 ∧
        net.probs x 1 < net.probs x 0 ∧
        (∀ k, 0 ≤ beta k) ∧ (∀ k, 0 ≤ y k) ∧
        0 ≤ weightedCrossEntropyLoss 374 beta y (net.probs x) := by
  let cell : NeuralNetwork.LstmCell 1 150 :=
    { inputGate := ⟨Matrix.of fun _ _ ↦ 1, 1, fun _ ↦ 0⟩
      forgetGate := ⟨Matrix.of fun _ _ ↦ 1, 1, fun _ ↦ 1⟩
      cellGate := ⟨Matrix.of fun _ _ ↦ 1, 1, fun _ ↦ 0⟩
      outputGate := ⟨Matrix.of fun _ _ ↦ 1, 1, fun _ ↦ 1⟩ }
  let head : NeuralNetwork.AffineLayer 150 2 :=
    { weight := Matrix.of fun k j ↦ if j.1 = 0 then (if k = 0 then 1 else -1) else 0
      bias := fun k ↦ if k = 0 then 2 else -2 }
  let net : LstmClassifier 1 150 2 := ⟨cell, head⟩
  let x : Fin 2 → Fin 1 → ℝ := fun t _ ↦ (t.1 + 1 : ℝ)
  let beta : Fin 2 → ℝ := fun k ↦ if k = 0 then 1 / 2 else 2
  let y : Fin 2 → ℝ := fun k ↦ if k = 0 then 1 else 0
  refine ⟨net, x, beta, y, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [net.paramCount_eq]
  · intro h
    have h0 := congrFun (congrFun h 0) 0
    simp [net, cell] at h0
  · intro h
    have h0 := congrFun (congrFun h 0) 0
    simp [net, cell] at h0
  · intro h
    have h0 := congrFun (congrFun h 0) 0
    simp [net, head] at h0
  · exact fun k ↦ net.probs_pos (by decide) x k
  · exact net.sum_probs_eq_one (by decide) x
  · have hbound : |net.lstm.evalForwardFinal x 0| < 1 :=
      net.lstm.abs_evalForwardFinal_lt_one x 0
    have hlt1 : net.lstm.evalForwardFinal x 0 < 1 := (abs_lt.mp hbound).2
    have hgt1 : -1 < net.lstm.evalForwardFinal x 0 := (abs_lt.mp hbound).1
    have hlog0 : net.logits x 0 = net.lstm.evalForwardFinal x 0 + 2 := by
      rw [net.logits_apply]
      simp only [Matrix.mulVec, dotProduct, net, head, Matrix.of_apply, ↓reduceIte]
      rw [Finset.sum_eq_single (0 : Fin 150)]
      · simp
      · intro j _ hj
        have hj0 : j.1 ≠ 0 := fun hval ↦ hj (Fin.ext hval)
        simp [hj0]
      · intro hmem
        exact False.elim (hmem (Finset.mem_univ _))
    have hlog1 : net.logits x 1 = -net.lstm.evalForwardFinal x 0 - 2 := by
      rw [net.logits_apply]
      simp only [Matrix.mulVec, dotProduct, net, head, Matrix.of_apply, Fin.one_eq_zero_iff]
      rw [Finset.sum_eq_single (0 : Fin 150)]
      · simp [sub_eq_add_neg]
      · intro j _ hj
        have hj0 : j.1 ≠ 0 := fun hval ↦ hj (Fin.ext hval)
        simp [hj0]
      · intro hmem
        exact False.elim (hmem (Finset.mem_univ _))
    have hlog_lt : net.logits x 1 < net.logits x 0 := by linarith
    rw [net.probs_apply, net.probs_apply]
    have hne : (Finset.univ : Finset (Fin 2)).Nonempty := ⟨0, Finset.mem_univ _⟩
    exact div_lt_div_of_pos_right (Real.exp_lt_exp.mpr hlog_lt) (Finset.sum_exp_pos hne _)
  · intro k
    fin_cases k <;> norm_num [beta]
  · intro k
    fin_cases k <;> norm_num [y]
  · refine weightedCrossEntropyLoss_probs_nonneg net (by decide) (by norm_num) ?_ ?_ x
    · intro k; fin_cases k <;> norm_num [beta]
    · intro k; fin_cases k <;> norm_num [y]

/-- Concrete nontrivial 2-hidden-node `LstmClassifier 1 2 2` instance with explicit weights across
all four LSTM gates and classification head. -/
noncomputable def sampleLstmClassifier2 : LstmClassifier 1 2 2 where
  lstm :=
    { inputGate := ⟨Matrix.of fun j _ ↦ (j.1 + 1 : ℝ), 1, fun _ ↦ 1⟩
      forgetGate := ⟨Matrix.of fun _ _ ↦ 1 / 2, Matrix.of fun i j ↦ if i = j then 1 else 0,
        fun _ ↦ 1⟩
      cellGate := ⟨Matrix.of fun j _ ↦ if j = 0 then 1 else -1, 1, fun _ ↦ 0⟩
      outputGate := ⟨Matrix.of fun _ _ ↦ 1, 1, fun _ ↦ 1⟩ }
  head :=
    { weight := Matrix.of fun k j ↦ if j.1 = 0 then (if k = 0 then 2 else -2) else 0
      bias := fun k ↦ if k = 0 then 3 else -3 }

lemma sampleLstmClassifier2_def :
    sampleLstmClassifier2 =
      { lstm :=
          { inputGate := ⟨Matrix.of fun j _ ↦ (j.1 + 1 : ℝ), 1, fun _ ↦ 1⟩
            forgetGate := ⟨Matrix.of fun _ _ ↦ 1 / 2,
              Matrix.of fun i j ↦ if i = j then 1 else 0, fun _ ↦ 1⟩
            cellGate := ⟨Matrix.of fun j _ ↦ if j = 0 then 1 else -1, 1, fun _ ↦ 0⟩
            outputGate := ⟨Matrix.of fun _ _ ↦ 1, 1, fun _ ↦ 1⟩ }
        head :=
          { weight := Matrix.of fun k j ↦ if j.1 = 0 then (if k = 0 then 2 else -2) else 0
            bias := fun k ↦ if k = 0 then 3 else -3 } } := by rfl

/-- Non-vacuity and separation theorem for `sampleLstmClassifier2`: parameter count `38`,
non-zero gate and head weights, positive normalized probabilities, strict separation between
classes, and nonnegative weighted cross-entropy loss. -/
theorem sampleLstmClassifier2_witness :
    sampleLstmClassifier2.paramCount = 38 ∧
      sampleLstmClassifier2.lstm.inputGate.inWeight ≠ 0 ∧
      sampleLstmClassifier2.lstm.cellGate.inWeight ≠ 0 ∧
      sampleLstmClassifier2.head.weight ≠ 0 ∧
      (∀ k, 0 < sampleLstmClassifier2.probs (fun (t : Fin 2) (_ : Fin 1) ↦ (t.1 + 1 : ℝ)) k) ∧
      ∑ k : Fin 2, sampleLstmClassifier2.probs (fun (t : Fin 2) (_ : Fin 1) ↦ (t.1 + 1 : ℝ)) k =
        1 ∧
      sampleLstmClassifier2.probs (fun (t : Fin 2) (_ : Fin 1) ↦ (t.1 + 1 : ℝ)) 1 <
        sampleLstmClassifier2.probs (fun (t : Fin 2) (_ : Fin 1) ↦ (t.1 + 1 : ℝ)) 0 ∧
      0 ≤ weightedCrossEntropyLoss 2 (fun k ↦ if k = 0 then 1 else 2)
        (fun k ↦ if k = 0 then 1 else 0)
        (sampleLstmClassifier2.probs (fun (t : Fin 2) (_ : Fin 1) ↦ (t.1 + 1 : ℝ))) := by
  let x : Fin 2 → Fin 1 → ℝ := fun t _ ↦ (t.1 + 1 : ℝ)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [sampleLstmClassifier2.paramCount_eq]
  · intro h
    have h0 := congrFun (congrFun h 0) 0
    simp [sampleLstmClassifier2_def] at h0
  · intro h
    have h0 := congrFun (congrFun h 0) 0
    simp [sampleLstmClassifier2_def] at h0
  · intro h
    have h0 := congrFun (congrFun h 0) 0
    simp [sampleLstmClassifier2_def] at h0
  · exact fun k ↦ sampleLstmClassifier2.probs_pos (by decide) x k
  · exact sampleLstmClassifier2.sum_probs_eq_one (by decide) x
  · have hbound : |sampleLstmClassifier2.lstm.evalForwardFinal x 0| < 1 :=
      sampleLstmClassifier2.lstm.abs_evalForwardFinal_lt_one x 0
    have hlt1 : sampleLstmClassifier2.lstm.evalForwardFinal x 0 < 1 := (abs_lt.mp hbound).2
    have hgt1 : -1 < sampleLstmClassifier2.lstm.evalForwardFinal x 0 := (abs_lt.mp hbound).1
    have hlog0 : sampleLstmClassifier2.logits x 0 =
        2 * sampleLstmClassifier2.lstm.evalForwardFinal x 0 + 3 := by
      rw [sampleLstmClassifier2.logits_apply]
      simp [Matrix.mulVec, dotProduct, sampleLstmClassifier2_def]
    have hlog1 : sampleLstmClassifier2.logits x 1 =
        -2 * sampleLstmClassifier2.lstm.evalForwardFinal x 0 - 3 := by
      rw [sampleLstmClassifier2.logits_apply]
      simp [Matrix.mulVec, dotProduct, sampleLstmClassifier2_def, sub_eq_add_neg]
    have hlog_lt : sampleLstmClassifier2.logits x 1 < sampleLstmClassifier2.logits x 0 := by
      linarith
    rw [sampleLstmClassifier2.probs_apply, sampleLstmClassifier2.probs_apply]
    have hne : (Finset.univ : Finset (Fin 2)).Nonempty := ⟨0, Finset.mem_univ _⟩
    exact div_lt_div_of_pos_right (Real.exp_lt_exp.mpr hlog_lt) (Finset.sum_exp_pos hne _)
  · refine weightedCrossEntropyLoss_probs_nonneg sampleLstmClassifier2 (by decide) (by norm_num)
      ?_ ?_ x
    · intro k; fin_cases k <;> norm_num
    · intro k; fin_cases k <;> norm_num

end LstmClassifierAndLosses

/-! ### 3. Adam Hyperparameters and Regularity (Section 4.1 Table 2) -/

section AdamHyperparameters

/-- Table 2 Adam hyperparameter configuration (`α = 0.00025`, `β₁ = 0.9000`, `β₂ = 0.9990`,
`ε = 10⁻⁸`). -/
noncomputable def paperAdamParams : Optimization.AdamParams :=
  { lr := 25 / 100000, beta1 := 9 / 10, beta2 := 999 / 1000, eps := 1 / 10 ^ 8 }

lemma paperAdamParams_def :
    paperAdamParams =
      { lr := 25 / 100000, beta1 := 9 / 10, beta2 := 999 / 1000, eps := 1 / 10 ^ 8 } := by rfl

@[simp, grind =]
lemma paperAdamParams_lr : paperAdamParams.lr = 25 / 100000 := by rfl

@[simp, grind =]
lemma paperAdamParams_beta1 : paperAdamParams.beta1 = 9 / 10 := by rfl

@[simp, grind =]
lemma paperAdamParams_beta2 : paperAdamParams.beta2 = 999 / 1000 := by rfl

@[simp, grind =]
lemma paperAdamParams_eps : paperAdamParams.eps = 1 / 10 ^ 8 := by rfl

/-- Adam L2 regularization parameter `0.00001` from Table 2. -/
noncomputable def paperAdamL2Reg : ℝ := 1 / 100000

lemma paperAdamL2Reg_def : paperAdamL2Reg = 1 / 100000 := by rfl

/-- Adam maximum training epochs `60` from Table 2. -/
def paperAdamMaxEpochs : ℕ := 60

lemma paperAdamMaxEpochs_def : paperAdamMaxEpochs = 60 := by rfl

/-- Adam mini-batch size `187` from Table 2. -/
def paperAdamMiniBatchSize : ℕ := 187

lemma paperAdamMiniBatchSize_def : paperAdamMiniBatchSize = 187 := by rfl

/-- Adam number of mini-batches `2` from Table 2. -/
def paperAdamNumMiniBatches : ℕ := 2

lemma paperAdamNumMiniBatches_def : paperAdamNumMiniBatches = 2 := by rfl

/-- L2-regularized gradient `g + l2Reg • θ` incorporating the Table 2 L2 penalty term. -/
def l2RegGrad {ι : Type*} (l2Reg : ℝ) (g θ : ι → ℝ) : ι → ℝ :=
  fun i ↦ g i + l2Reg * θ i

lemma l2RegGrad_def {ι : Type*} (l2Reg : ℝ) (g θ : ι → ℝ) :
    l2RegGrad l2Reg g θ = fun i ↦ g i + l2Reg * θ i := by rfl

@[simp, grind =]
lemma l2RegGrad_apply {ι : Type*} (l2Reg : ℝ) (g θ : ι → ℝ) (i : ι) :
    l2RegGrad l2Reg g θ i = g i + l2Reg * θ i := by rfl

/-- The Table 2 Adam hyperparameter configuration is admissible. -/
theorem paperAdamParams_isAdmissible : paperAdamParams.IsAdmissible := by
  rw [Optimization.AdamParams.isAdmissible_iff]
  norm_num [paperAdamParams_def]

/-- Admissibility, mini-batch count identity `187 * 2 = 374`, bias-correction denominator
positivity, second-moment nonnegativity, square-root denominator positivity, and one-step
displacement bound for `paperAdamParams`. -/
theorem paperAdam_regularity :
    paperAdamParams.IsAdmissible ∧
      0 ≤ paperAdamL2Reg ∧
      paperAdamMiniBatchSize * paperAdamNumMiniBatches = 374 ∧
      (∀ t : ℕ, t ≠ 0 →
        0 < 1 - paperAdamParams.beta1 ^ t ∧ 0 < 1 - paperAdamParams.beta2 ^ t) ∧
      (∀ {ι : Type*} (st : Optimization.AdamState ι) (g : ι → ℝ) (i : ι),
        0 ≤ st.secondMoment i →
          0 ≤ Optimization.adamSecondMomentHat paperAdamParams
            (Optimization.adamStep paperAdamParams st g) i) ∧
      (∀ {ι : Type*} (st : Optimization.AdamState ι) (i : ι),
        0 < Real.sqrt (Optimization.adamSecondMomentHat paperAdamParams st i) +
          paperAdamParams.eps) ∧
      (∀ {ι : Type*} (θ₀ g : ι → ℝ) (i : ι),
        |(Optimization.adamStep paperAdamParams (Optimization.AdamState.init θ₀) g).params i -
          θ₀ i| < paperAdamParams.lr) := by
  refine ⟨paperAdamParams_isAdmissible,
    by norm_num [paperAdamL2Reg_def],
    by norm_num [paperAdamMiniBatchSize_def, paperAdamNumMiniBatches_def],
    fun t ht ↦ ⟨Optimization.one_sub_beta1_pow_pos paperAdamParams_isAdmissible ht,
      Optimization.one_sub_beta2_pow_pos paperAdamParams_isAdmissible ht⟩,
    fun st g i hv ↦ Optimization.adamSecondMomentHat_adamStep_nonneg paperAdamParams st g i
      paperAdamParams_isAdmissible.beta2_nonneg paperAdamParams_isAdmissible.beta2_lt_one hv,
    fun st i ↦ Optimization.sqrt_adamSecondMomentHat_add_eps_pos paperAdamParams st i
      paperAdamParams_isAdmissible.eps_pos,
    fun θ₀ g i ↦
      Optimization.abs_adamStep_init_params_sub_lt paperAdamParams θ₀ g i
        paperAdamParams_isAdmissible⟩

/-- First-step coordinate displacement under `paperAdamParams` with L2-regularized gradient
`l2RegGrad paperAdamL2Reg g θ₀` is strictly less than `paperAdamParams.lr`. -/
theorem abs_adamStep_init_paperAdam_lt {ι : Type*} (θ₀ g : ι → ℝ) (i : ι) :
    |(Optimization.adamStep paperAdamParams (Optimization.AdamState.init θ₀)
        (l2RegGrad paperAdamL2Reg g θ₀)).params i - θ₀ i| <
      paperAdamParams.lr := by
  exact Optimization.abs_adamStep_init_params_sub_lt paperAdamParams θ₀
    (l2RegGrad paperAdamL2Reg g θ₀) i paperAdamParams_isAdmissible

end AdamHyperparameters

/-! ### 4. Confusion Matrices and Classification Accuracy (Section 4.1 Tables 5 & 6) -/

section ConfusionMatrixAndAccuracy

/-- LP classifier confusion matrix from Table 5 (`TP = 19`, `FN = 46`, `FP = 63`, `TN = 246`). -/
def lpConfusionMatrix : ConfusionMatrix :=
  { tp := 19, fn := 46, fp := 63, tn := 246 }

lemma lpConfusionMatrix_def :
    lpConfusionMatrix = { tp := 19, fn := 46, fp := 63, tn := 246 } := by rfl

@[simp, grind =] lemma lpConfusionMatrix_tp : lpConfusionMatrix.tp = 19 := by rfl
@[simp, grind =] lemma lpConfusionMatrix_fn : lpConfusionMatrix.fn = 46 := by rfl
@[simp, grind =] lemma lpConfusionMatrix_fp : lpConfusionMatrix.fp = 63 := by rfl
@[simp, grind =] lemma lpConfusionMatrix_tn : lpConfusionMatrix.tn = 246 := by rfl

/-- LSTM classifier confusion matrix from Table 6 (`TP = 24`, `FN = 41`, `FP = 104`, `TN = 205`). -/
def lstmConfusionMatrix : ConfusionMatrix :=
  { tp := 24, fn := 41, fp := 104, tn := 205 }

lemma lstmConfusionMatrix_def :
    lstmConfusionMatrix = { tp := 24, fn := 41, fp := 104, tn := 205 } := by rfl

@[simp, grind =] lemma lstmConfusionMatrix_tp : lstmConfusionMatrix.tp = 24 := by rfl
@[simp, grind =] lemma lstmConfusionMatrix_fn : lstmConfusionMatrix.fn = 41 := by rfl
@[simp, grind =] lemma lstmConfusionMatrix_fp : lstmConfusionMatrix.fp = 104 := by rfl
@[simp, grind =] lemma lstmConfusionMatrix_tn : lstmConfusionMatrix.tn = 205 := by rfl

/-- Empirical binary classifier accuracy is nonnegative. -/
theorem classifier_accuracy_nonneg {ι : Type*} [Fintype ι] (yTrue yPred : ι → Bool) :
    0 ≤ (confusionMatrixOfClassifier yTrue yPred).accuracy := by
      exact (confusionMatrixOfClassifier yTrue yPred).accuracy_nonneg

/-- Empirical binary classifier accuracy is at most `1`. -/
theorem classifier_accuracy_le_one {ι : Type*} [Fintype ι] (yTrue yPred : ι → Bool) :
    (confusionMatrixOfClassifier yTrue yPred).accuracy ≤ 1 := by
      exact (confusionMatrixOfClassifier yTrue yPred).accuracy_le_one

/-- On any nonempty finite sample `ι`, empirical binary classifier accuracy equals `1` if and only
if `yPred = yTrue`. -/
theorem classifier_accuracy_eq_one_iff {ι : Type*} [Fintype ι] [Nonempty ι]
    (yTrue yPred : ι → Bool) :
    (confusionMatrixOfClassifier yTrue yPred).accuracy = 1 ↔
      yPred = yTrue := by
  rw [accuracy_confusionMatrixOfClassifier_eq,
    ProbabilityTheory.classificationAccuracy_eq_one_iff Finset.univ_nonempty]
  simp [funext_iff, eq_comm]

/-- Exact verification of Table 5 LP confusion-matrix totals and accuracy
(`265 / 374 ≈ 70.9%`, `82` predicted positives, `65` actual positives). -/
theorem table5_lp_accuracy_eq :
    lpConfusionMatrix.total = 374 ∧
      lpConfusionMatrix.accuracy = 265 / 374 ∧
      7085 / 10000 < lpConfusionMatrix.accuracy ∧
      lpConfusionMatrix.accuracy < 709 / 1000 ∧
      lpConfusionMatrix.predPosTotal = 82 ∧
      lpConfusionMatrix.posTotal = 65 := by
  refine ⟨by decide, ?_, ?_, ?_, by decide, by decide⟩
  · simp [lpConfusionMatrix_def]; norm_num
  · simp [lpConfusionMatrix_def]; norm_num
  · simp [lpConfusionMatrix_def]; norm_num

/-- Exact verification of Table 6 LSTM confusion-matrix totals and accuracy
(`229 / 374 ≈ 61.2%`, `128` predicted positives, `65` actual positives). -/
theorem table6_lstm_accuracy_eq :
    lstmConfusionMatrix.total = 374 ∧
      lstmConfusionMatrix.accuracy = 229 / 374 ∧
      612 / 1000 < lstmConfusionMatrix.accuracy ∧
      lstmConfusionMatrix.accuracy < 6125 / 10000 ∧
      lstmConfusionMatrix.predPosTotal = 128 ∧
      lstmConfusionMatrix.posTotal = 65 := by
  refine ⟨by decide, ?_, ?_, ?_, by decide, by decide⟩
  · simp [lstmConfusionMatrix_def]; norm_num
  · simp [lstmConfusionMatrix_def]; norm_num
  · simp [lstmConfusionMatrix_def]; norm_num

end ConfusionMatrixAndAccuracy

attribute [nolint defsWithUnderscore]
  ConfusionMatrix.tp ConfusionMatrix.fn ConfusionMatrix.fp ConfusionMatrix.tn
  ConfusionMatrix.total ConfusionMatrix.posTotal ConfusionMatrix.negTotal
  ConfusionMatrix.predPosTotal ConfusionMatrix.accuracy confusionMatrixOfClassifier
  trainReturns testReturns predictedSupport
  LstmClassifier.lstm LstmClassifier.head LstmClassifier.paramCount
  LstmClassifier.logits LstmClassifier.probs
  crossEntropyLoss weightedCrossEntropyLoss sampleLstmClassifier2
  paperAdamParams paperAdamL2Reg paperAdamMaxEpochs paperAdamMiniBatchSize
  paperAdamNumMiniBatches l2RegGrad lpConfusionMatrix lstmConfusionMatrix

end Papers.arxiv_2306_12639
