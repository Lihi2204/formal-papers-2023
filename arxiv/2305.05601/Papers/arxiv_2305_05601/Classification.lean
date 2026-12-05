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

public import Mathlib.Basic.Real.Basic
public import PaperLib.Analysis.GibbsMeasuresAs.LogSumExp
public import PaperLib.InformationTheory.Entropy.Shannon
public import PaperLib.NumericalAnalysis.NeuralNetwork.Defs
public import PaperLib.NumericalAnalysis.NeuralNetwork.Operations
public import PaperLib.NumericalAnalysis.NeuralNetwork.NonPolynomialUniversal
public import PaperLib.NumericalAnalysis.NeuralNetwork.PseudoDimension
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Supervised Classification and Deep Learning Building Blocks

This module formalizes Sections 2 and 3 ( and ) of R. Fioresi and
F. Zanchetta, *Deep Learning and Geometric Deep Learning: an introduction for mathematicians and
physicists* (`arXiv:2305.05601v1`), proved entirely under standard Lean axioms.

## Main Definitions and Results

- **Supervised classification datasets and training**:
  - `DatasetSplit`: pairwise disjoint partition of `Fin N` into `train`, `val`, and `test`
    subsets, with `DatasetSplit.card_train_add_card_val_add_card_test` and
    `exists_datasetSplit_of_add_eq`.
  - `datasetAccuracy`: fraction of accurately predicted labels on a finite sample subset.
  - `topScoreClass`: highest-score class selector induced by a score map
    `s : (Fin d → ℝ) → (Fin p → ℝ) → (Fin C → ℝ)` for `0 < C`, with `le_score_topScoreClass`,
    `score_topScoreClass_eq_sup'`, and `topScoreClass_eq_of_strict_max`.
  - `softmaxProb`: class probability vector via `Finset.softmax Finset.univ (s x w)`, proving
    positivity, upper bound `≤ 1`, and normalization `∑ i, softmaxProb s x w i = 1` (`0 < C`).
  - `empiricalLoss`, `gdStep`, `fullBatchGrad`, `minibatchGrad`, `sgdStep`, and `stepsPerEpoch`,
    proving full-batch recovery on `Finset.univ` and `stepsPerEpoch_mul_card`.
- **Deep Learning score building blocks**:
  - `flattenImage`, `affineMap`, `linearMap`, `affineScore`, and `IsLinearlySeparable`, bridging
    to `NeuralNetwork.AffineLayer.eval`, proving `topScoreClass` exact classification on linearly
    separable datasets, and exhibiting concrete positive and negative (XOR) 2D witnesses.
  - `vecRelu` and `twoLayerReluScore`, proving equivalence with
    `(NeuralNetwork.ANN.singleHiddenLayerMulti W₁ 0 W₂).realize NeuralNetwork.relu`,
    non-differentiability of `NeuralNetwork.relu` at `0`, and separation of the 2D XOR dataset.
  - `simpleConv1d`: 1D discrete convolution `(Fin d → ℝ) → (Fin (d - r) → ℝ)` and its linearity.
- **Cross-entropy loss and Kullback–Leibler divergence**:
  - `crossEntropyLoss`, `crossEntropy`, `oneHotDist`, `negShannonEntropy`, and `klDivergence`
    (matching `InformationTheory.discreteKLDiv`), proving nonnegativity, log-sum-exp expansion,
    one-hot collapse, `klDivergence q p = negShannonEntropy q + crossEntropy q p` for positive
    `p`, Gibbs' inequality `0 ≤ klDivergence q p`, and
    `errata_softmax_copy_paste_counterexample` for the copy-paste typo in `dl-notes2.tex:838`.
-/

public section

namespace Papers.arxiv_2305_05601

open scoped Matrix BigOperators

/-! ## Section 2: Supervised Classification Datasets, Score, Softmax, and GD/SGD -/

/-- Pairwise disjoint partition of `Fin N` into training, validation, and test subsets covering
all `N` samples. -/
structure DatasetSplit (N : ℕ) where
  /-- Indices of training samples. -/
  train : Finset (Fin N)
  /-- Indices of validation samples. -/
  val : Finset (Fin N)
  /-- Indices of test samples. -/
  test : Finset (Fin N)
  /-- Training and validation sets are disjoint. -/
  disjoint_train_val : Disjoint train val
  /-- Training and test sets are disjoint. -/
  disjoint_train_test : Disjoint train test
  /-- Validation and test sets are disjoint. -/
  disjoint_val_test : Disjoint val test
  /-- Training, validation, and test sets cover all samples in `Fin N`. -/
  union_eq_univ : train ∪ val ∪ test = Finset.univ

instance instInhabitedDatasetSplit (N : ℕ) : Inhabited (DatasetSplit N) :=
  ⟨⟨∅, ∅, Finset.univ, Finset.disjoint_empty_left _, Finset.disjoint_empty_left _,
    Finset.disjoint_empty_left _, by simp⟩⟩

/-- In any `DatasetSplit N`, the test set is disjoint from `train ∪ val`. -/
theorem DatasetSplit.disjoint_train_union_val_test {N : ℕ} (S : DatasetSplit N) :
    Disjoint (S.train ∪ S.val) S.test :=
  Finset.disjoint_union_left.mpr ⟨S.disjoint_train_test, S.disjoint_val_test⟩

/-- Every sample index `k : Fin N` belongs to `train`, `val`, or `test`. -/
theorem DatasetSplit.mem_train_or_val_or_test {N : ℕ} (S : DatasetSplit N) (k : Fin N) :
    k ∈ S.train ∨ k ∈ S.val ∨ k ∈ S.test := by
  have hk : k ∈ S.train ∪ S.val ∪ S.test := S.union_eq_univ.symm ▸ Finset.mem_univ k
  rcases Finset.mem_union.mp hk with htv | htest
  · exact (Finset.mem_union.mp htv).elim Or.inl (Or.inr ∘ Or.inl)
  · exact Or.inr (Or.inr htest)

/-- Cardinality identity for a train/validation/test partition of `Fin N`. -/
theorem DatasetSplit.card_train_add_card_val_add_card_test {N : ℕ} (S : DatasetSplit N) :
    S.train.card + S.val.card + S.test.card = N := by
  have h1 := Finset.card_union_of_disjoint S.disjoint_train_union_val_test
  have h2 := Finset.card_union_of_disjoint S.disjoint_train_val
  rw [S.union_eq_univ, Finset.card_univ, Fintype.card_fin] at h1
  omega

/-- For any split sizes summing to `N`, there exists a `DatasetSplit N` realizing them. -/
theorem exists_datasetSplit_of_add_eq {N nTrain nVal nTest : ℕ}
    (hsum : nTrain + nVal + nTest = N) :
    ∃ S : DatasetSplit N,
      S.train.card = nTrain ∧ S.val.card = nVal ∧ S.test.card = nTest := by
  let train : Finset (Fin N) := Finset.univ.filter fun k : Fin N ↦ k.1 < nTrain
  let val : Finset (Fin N) :=
    Finset.univ.filter fun k : Fin N ↦ nTrain ≤ k.1 ∧ k.1 < nTrain + nVal
  let test : Finset (Fin N) := Finset.univ.filter fun k : Fin N ↦ nTrain + nVal ≤ k.1
  have hd_tv : Disjoint train val := Finset.disjoint_left.mpr fun k hk1 hk2 ↦ by
    simp only [train, val, Finset.mem_filter, Finset.mem_univ, true_and] at hk1 hk2; omega
  have hd_tt : Disjoint train test := Finset.disjoint_left.mpr fun k hk1 hk2 ↦ by
    simp only [train, test, Finset.mem_filter, Finset.mem_univ, true_and] at hk1 hk2; omega
  have hd_vt : Disjoint val test := Finset.disjoint_left.mpr fun k hk1 hk2 ↦ by
    simp only [val, test, Finset.mem_filter, Finset.mem_univ, true_and] at hk1 hk2; omega
  have hunion : train ∪ val ∪ test = Finset.univ := by
    ext k; simp only [train, val, test, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
      true_and, iff_true]; omega
  have htr_le : train.card ≤ nTrain := by
    rw [← Finset.card_range nTrain]
    refine Finset.card_le_card_of_injOn Fin.val (fun k hk ↦ ?_) fun _ _ _ _ h ↦ Fin.ext h
    simp only [train, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hk
    exact Finset.mem_range.mpr hk
  have hval_le : val.card ≤ nVal := by
    have hc : (Finset.Ico nTrain (nTrain + nVal)).card = nVal := by simp
    rw [← hc]
    refine Finset.card_le_card_of_injOn Fin.val (fun k hk ↦ ?_) fun _ _ _ _ h ↦ Fin.ext h
    simp only [val, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hk
    exact Finset.mem_Ico.mpr hk
  have htest_le : test.card ≤ nTest := by
    have hc : (Finset.Ico (nTrain + nVal) N).card = nTest := by simp; omega
    rw [← hc]
    refine Finset.card_le_card_of_injOn Fin.val (fun k hk ↦ ?_) fun _ _ _ _ h ↦ Fin.ext h
    simp only [test, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hk
    exact Finset.mem_Ico.mpr ⟨hk, k.isLt⟩
  let S : DatasetSplit N := ⟨train, val, test, hd_tv, hd_tt, hd_vt, hunion⟩
  have hcard : train.card + val.card + test.card = N := S.card_train_add_card_val_add_card_test
  exact ⟨S, by dsimp [S]; omega, by dsimp [S]; omega, by dsimp [S]; omega⟩

/-- Classification accuracy of predictor `F` on sample subset `A : Finset (Fin N)`. -/
noncomputable def datasetAccuracy {N d C : ℕ} (F : (Fin d → ℝ) → Fin C)
    (xs : Fin N → Fin d → ℝ) (ys : Fin N → Fin C) (A : Finset (Fin N)) : ℝ :=
  ((A.filter fun k ↦ F (xs k) = ys k).card : ℝ) / (A.card : ℝ)

/-- Pointwise evaluation formula for `datasetAccuracy`. -/
@[simp, grind =]
theorem datasetAccuracy_apply {N d C : ℕ} (F : (Fin d → ℝ) → Fin C)
    (xs : Fin N → Fin d → ℝ) (ys : Fin N → Fin C) (A : Finset (Fin N)) :
    datasetAccuracy F xs ys A =
      ((A.filter fun k ↦ F (xs k) = ys k).card : ℝ) / (A.card : ℝ) := by rfl

/-- Classification accuracy lies in `[0, 1]` on every subset `A`. -/
theorem datasetAccuracy_mem_Icc {N d C : ℕ} (F : (Fin d → ℝ) → Fin C)
    (xs : Fin N → Fin d → ℝ) (ys : Fin N → Fin C) (A : Finset (Fin N)) :
    0 ≤ datasetAccuracy F xs ys A ∧ datasetAccuracy F xs ys A ≤ 1 := by
  rw [datasetAccuracy_apply]
  exact ⟨by positivity,
    div_le_one_of_le₀ (Nat.cast_le.mpr (Finset.card_filter_le _ _)) (Nat.cast_nonneg _)⟩

/-- On a nonempty subset `A`, `datasetAccuracy = 1` iff `F` predicts every label in `A`. -/
theorem datasetAccuracy_eq_one_iff {N d C : ℕ} {F : (Fin d → ℝ) → Fin C}
    {xs : Fin N → Fin d → ℝ} {ys : Fin N → Fin C} {A : Finset (Fin N)} (hA : A.Nonempty) :
    datasetAccuracy F xs ys A = 1 ↔ ∀ k ∈ A, F (xs k) = ys k := by
  have hcard : (A.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hA.card_pos.ne'
  rw [datasetAccuracy_apply, div_eq_one_iff_eq hcard, Nat.cast_inj, Finset.card_filter_eq_iff]

/-- Top-score classifier `F(x) = argmax_j s_j(x, w)` associated with a score map `s` and weights
`w` when `0 < C` (`[NeZero C]`). -/
noncomputable def topScoreClass {d p C : ℕ} [NeZero C]
    (s : (Fin d → ℝ) → (Fin p → ℝ) → (Fin C → ℝ)) (w : Fin p → ℝ) (x : Fin d → ℝ) : Fin C :=
  (Finset.exists_max_image Finset.univ (s x w) Finset.univ_nonempty).choose

/-- `topScoreClass s w x` achieves at least the score of every class `j : Fin C`. -/
theorem le_score_topScoreClass {d p C : ℕ} [NeZero C]
    (s : (Fin d → ℝ) → (Fin p → ℝ) → (Fin C → ℝ))
    (w : Fin p → ℝ) (x : Fin d → ℝ) (j : Fin C) :
    s x w j ≤ s x w (topScoreClass s w x) :=
  (Finset.exists_max_image Finset.univ (s x w) Finset.univ_nonempty).choose_spec.2
    j (Finset.mem_univ j)

/-- The score at `topScoreClass s w x` equals `Finset.univ.sup'` of `s x w`. -/
theorem score_topScoreClass_eq_sup' {d p C : ℕ} [NeZero C]
    (s : (Fin d → ℝ) → (Fin p → ℝ) → (Fin C → ℝ)) (w : Fin p → ℝ) (x : Fin d → ℝ) :
    s x w (topScoreClass s w x) = Finset.univ.sup' Finset.univ_nonempty (s x w) :=
  le_antisymm (Finset.le_sup' (s x w) (Finset.mem_univ _))
    (Finset.sup'_le Finset.univ_nonempty (s x w) fun j _ ↦ le_score_topScoreClass s w x j)

/-- If class `y : Fin C` has strictly higher score than every `j ≠ y`, then
`topScoreClass s w x = y`. -/
theorem topScoreClass_eq_of_strict_max {d p C : ℕ} [NeZero C]
    {s : (Fin d → ℝ) → (Fin p → ℝ) → (Fin C → ℝ)}
    {w : Fin p → ℝ} {x : Fin d → ℝ} {y : Fin C}
    (hmax : ∀ j : Fin C, j ≠ y → s x w j < s x w y) :
    topScoreClass s w x = y := by
  by_contra hne
  exact (hmax (topScoreClass s w x) hne).not_ge (le_score_topScoreClass s w x y)

/-- Softmax class probability `p_i(x, w) = exp(s_i(x, w)) / ∑_j exp(s_j(x, w))` on `Fin C`. -/
noncomputable def softmaxProb {d p C : ℕ} (s : (Fin d → ℝ) → (Fin p → ℝ) → (Fin C → ℝ))
    (x : Fin d → ℝ) (w : Fin p → ℝ) (i : Fin C) : ℝ :=
  Finset.softmax Finset.univ (s x w) i

/-- Function-level definitional identity for `softmaxProb`. -/
theorem softmaxProb_def {d p C : ℕ} (s : (Fin d → ℝ) → (Fin p → ℝ) → (Fin C → ℝ))
    (x : Fin d → ℝ) (w : Fin p → ℝ) :
    softmaxProb s x w = Finset.softmax Finset.univ (s x w) := by rfl

/-- Pointwise evaluation of `softmaxProb` in terms of `Finset.softmax`. -/
@[simp, grind =]
theorem softmaxProb_apply {d p C : ℕ} (s : (Fin d → ℝ) → (Fin p → ℝ) → (Fin C → ℝ))
    (x : Fin d → ℝ) (w : Fin p → ℝ) (i : Fin C) :
    softmaxProb s x w i = Finset.softmax Finset.univ (s x w) i := by rfl

/-- Explicit exponential-ratio formula for `softmaxProb`. -/
theorem softmaxProb_eq_exp_div_sum {d p C : ℕ} (s : (Fin d → ℝ) → (Fin p → ℝ) → (Fin C → ℝ))
    (x : Fin d → ℝ) (w : Fin p → ℝ) (i : Fin C) :
    softmaxProb s x w i = Real.exp (s x w i) / ∑ j : Fin C, Real.exp (s x w j) := by rfl

/-- Every softmax class probability `softmaxProb s x w i` is strictly positive. -/
theorem softmaxProb_pos {d p C : ℕ} (s : (Fin d → ℝ) → (Fin p → ℝ) → (Fin C → ℝ))
    (x : Fin d → ℝ) (w : Fin p → ℝ) (i : Fin C) :
    0 < softmaxProb s x w i :=
  Finset.softmax_pos ⟨i, Finset.mem_univ i⟩ (s x w) i

/-- Every softmax class probability `softmaxProb s x w i` is nonnegative. -/
theorem softmaxProb_nonneg {d p C : ℕ} (s : (Fin d → ℝ) → (Fin p → ℝ) → (Fin C → ℝ))
    (x : Fin d → ℝ) (w : Fin p → ℝ) (i : Fin C) :
    0 ≤ softmaxProb s x w i :=
  (softmaxProb_pos s x w i).le

/-- Every softmax class probability `softmaxProb s x w i` is bounded above by `1`. -/
theorem softmaxProb_le_one {d p C : ℕ} (s : (Fin d → ℝ) → (Fin p → ℝ) → (Fin C → ℝ))
    (x : Fin d → ℝ) (w : Fin p → ℝ) (i : Fin C) :
    softmaxProb s x w i ≤ 1 :=
  Finset.softmax_le_one (s x w) (Finset.mem_univ i)

/-- For `0 < C`, the softmax class probabilities sum to `1` across all classes `i : Fin C`. -/
theorem sum_softmaxProb {d p C : ℕ} (hC : 0 < C)
    (s : (Fin d → ℝ) → (Fin p → ℝ) → (Fin C → ℝ)) (x : Fin d → ℝ) (w : Fin p → ℝ) :
    ∑ i : Fin C, softmaxProb s x w i = 1 :=
  Finset.sum_softmax ⟨⟨0, hC⟩, Finset.mem_univ _⟩ (s x w)

/-- Empirical total loss `L(w) = N⁻¹ * ∑_{k : Fin N} lossFn (xs k) w` over `N` samples. -/
noncomputable def empiricalLoss {α : Type*} {N p : ℕ}
    (lossFn : α → (Fin p → ℝ) → ℝ) (xs : Fin N → α) (w : Fin p → ℝ) : ℝ :=
  (N : ℝ)⁻¹ * ∑ k : Fin N, lossFn (xs k) w

/-- Function-level definitional identity for `empiricalLoss`. -/
theorem empiricalLoss_def {α : Type*} {N p : ℕ}
    (lossFn : α → (Fin p → ℝ) → ℝ) (xs : Fin N → α) :
    empiricalLoss lossFn xs = fun w ↦ (N : ℝ)⁻¹ * ∑ k : Fin N, lossFn (xs k) w := by rfl

/-- Pointwise evaluation formula for `empiricalLoss`. -/
@[simp, grind =]
theorem empiricalLoss_apply {α : Type*} {N p : ℕ}
    (lossFn : α → (Fin p → ℝ) → ℝ) (xs : Fin N → α) (w : Fin p → ℝ) :
    empiricalLoss lossFn xs w = (N : ℝ)⁻¹ * ∑ k : Fin N, lossFn (xs k) w := by rfl

/-- Nonnegativity of `empiricalLoss` when each per-sample loss is nonnegative at `w`. -/
theorem empiricalLoss_nonneg {α : Type*} {N p : ℕ}
    {lossFn : α → (Fin p → ℝ) → ℝ} {xs : Fin N → α} {w : Fin p → ℝ}
    (hnn : ∀ k : Fin N, 0 ≤ lossFn (xs k) w) :
    0 ≤ empiricalLoss lossFn xs w :=
  mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg N)) (Finset.sum_nonneg fun k _ ↦ hnn k)

/-- Gradient descent parameter update `w_{t+1} = w_t - η • gradLoss w_t`. -/
def gdStep {p : ℕ} (gradLoss : (Fin p → ℝ) → (Fin p → ℝ)) (η : ℝ) (w : Fin p → ℝ) : Fin p → ℝ :=
  w - η • gradLoss w

/-- Function-level definitional identity for `gdStep`. -/
theorem gdStep_def {p : ℕ} (gradLoss : (Fin p → ℝ) → (Fin p → ℝ)) (η : ℝ) :
    gdStep gradLoss η = fun w ↦ w - η • gradLoss w := by rfl

/-- Coordinatewise evaluation of `gdStep`. -/
@[simp, grind =]
theorem gdStep_apply {p : ℕ} (gradLoss : (Fin p → ℝ) → (Fin p → ℝ))
    (η : ℝ) (w : Fin p → ℝ) (j : Fin p) :
    gdStep gradLoss η w j = w j - η * gradLoss w j := by rfl

/-- Full-batch empirical loss gradient `(N : ℝ)⁻¹ • ∑_{k : Fin N} sampleGrad k w`. -/
noncomputable def fullBatchGrad {N p : ℕ}
    (sampleGrad : Fin N → (Fin p → ℝ) → (Fin p → ℝ)) (w : Fin p → ℝ) : Fin p → ℝ :=
  (N : ℝ)⁻¹ • ∑ k : Fin N, sampleGrad k w

/-- Function-level definitional identity for `fullBatchGrad`. -/
theorem fullBatchGrad_def {N p : ℕ} (sampleGrad : Fin N → (Fin p → ℝ) → (Fin p → ℝ)) :
    fullBatchGrad sampleGrad = fun w ↦ (N : ℝ)⁻¹ • ∑ k : Fin N, sampleGrad k w := by rfl

/-- Evaluation formula for `fullBatchGrad` at weight vector `w`. -/
@[simp, grind =]
theorem fullBatchGrad_apply {N p : ℕ}
    (sampleGrad : Fin N → (Fin p → ℝ) → (Fin p → ℝ)) (w : Fin p → ℝ) :
    fullBatchGrad sampleGrad w = (N : ℝ)⁻¹ • ∑ k : Fin N, sampleGrad k w := by rfl

/-- Minibatch loss gradient `(|B| : ℝ)⁻¹ • ∑_{k ∈ B} sampleGrad k w` over `B : Finset (Fin N)`. -/
noncomputable def minibatchGrad {N p : ℕ} (sampleGrad : Fin N → (Fin p → ℝ) → (Fin p → ℝ))
    (B : Finset (Fin N)) (w : Fin p → ℝ) : Fin p → ℝ :=
  (B.card : ℝ)⁻¹ • ∑ k ∈ B, sampleGrad k w

/-- Function-level definitional identity for `minibatchGrad`. -/
theorem minibatchGrad_def {N p : ℕ} (sampleGrad : Fin N → (Fin p → ℝ) → (Fin p → ℝ))
    (B : Finset (Fin N)) :
    minibatchGrad sampleGrad B = fun w ↦ (B.card : ℝ)⁻¹ • ∑ k ∈ B, sampleGrad k w := by rfl

/-- Evaluation formula for `minibatchGrad` at weight vector `w`. -/
@[simp, grind =]
theorem minibatchGrad_apply {N p : ℕ} (sampleGrad : Fin N → (Fin p → ℝ) → (Fin p → ℝ))
    (B : Finset (Fin N)) (w : Fin p → ℝ) :
    minibatchGrad sampleGrad B w = (B.card : ℝ)⁻¹ • ∑ k ∈ B, sampleGrad k w := by rfl

/-- Stochastic gradient descent (SGD) parameter update `w_{t+1} = w_t - η • minibatchGrad`. -/
noncomputable def sgdStep {N p : ℕ} (sampleGrad : Fin N → (Fin p → ℝ) → (Fin p → ℝ))
    (B : Finset (Fin N)) (η : ℝ) (w : Fin p → ℝ) : Fin p → ℝ :=
  w - η • minibatchGrad sampleGrad B w

/-- Function-level definitional identity for `sgdStep`. -/
theorem sgdStep_def {N p : ℕ} (sampleGrad : Fin N → (Fin p → ℝ) → (Fin p → ℝ))
    (B : Finset (Fin N)) (η : ℝ) :
    sgdStep sampleGrad B η = fun w ↦ w - η • minibatchGrad sampleGrad B w := by rfl

/-- Coordinatewise evaluation of `sgdStep`. -/
@[simp, grind =]
theorem sgdStep_apply {N p : ℕ} (sampleGrad : Fin N → (Fin p → ℝ) → (Fin p → ℝ))
    (B : Finset (Fin N)) (η : ℝ) (w : Fin p → ℝ) (j : Fin p) :
    sgdStep sampleGrad B η w j = w j - η * minibatchGrad sampleGrad B w j := by rfl

/-- When the minibatch is `Finset.univ`, `minibatchGrad` coincides with `fullBatchGrad`. -/
theorem minibatchGrad_univ {N p : ℕ}
    (sampleGrad : Fin N → (Fin p → ℝ) → (Fin p → ℝ)) (w : Fin p → ℝ) :
    minibatchGrad sampleGrad Finset.univ w = fullBatchGrad sampleGrad w := by simp

/-- If `(N : ℝ) • gradLoss w = ∑ k, sampleGrad k w` (`0 < N`), `minibatchGrad` on `Finset.univ`
equals `gradLoss w`. -/
theorem minibatchGrad_univ_eq_of_sum {N p : ℕ} (hN : 0 < N)
    {sampleGrad : Fin N → (Fin p → ℝ) → (Fin p → ℝ)}
    {gradLoss : (Fin p → ℝ) → (Fin p → ℝ)} {w : Fin p → ℝ}
    (hgrad : (N : ℝ) • gradLoss w = ∑ k : Fin N, sampleGrad k w) :
    minibatchGrad sampleGrad Finset.univ w = gradLoss w := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  rw [minibatchGrad_univ, fullBatchGrad_apply, ← hgrad, inv_smul_smul₀ hN0]

/-- When `B = Finset.univ`, `sgdStep` coincides with `gdStep (fullBatchGrad sampleGrad)`. -/
theorem sgdStep_univ {N p : ℕ}
    (sampleGrad : Fin N → (Fin p → ℝ) → (Fin p → ℝ)) (η : ℝ) (w : Fin p → ℝ) :
    sgdStep sampleGrad Finset.univ η w = gdStep (fullBatchGrad sampleGrad) η w := by
  ext j; simp

/-- When `0 < N` and `(N : ℝ) • gradLoss w = ∑ k, sampleGrad k w`, the full-batch SGD step
equals `gdStep gradLoss η w`. -/
theorem sgdStep_univ_eq_gdStep_of_sum {N p : ℕ} (hN : 0 < N)
    {sampleGrad : Fin N → (Fin p → ℝ) → (Fin p → ℝ)}
    {gradLoss : (Fin p → ℝ) → (Fin p → ℝ)} {w : Fin p → ℝ} (η : ℝ)
    (hgrad : (N : ℝ) • gradLoss w = ∑ k : Fin N, sampleGrad k w) :
    sgdStep sampleGrad Finset.univ η w = gdStep gradLoss η w := by
  ext j; rw [sgdStep_apply, gdStep_apply, minibatchGrad_univ_eq_of_sum hN hgrad]

/-- Averaging singleton-minibatch gradients uniformly over `Fin N` recovers `fullBatchGrad`. -/
theorem average_singleton_minibatchGrad {N p : ℕ}
    (sampleGrad : Fin N → (Fin p → ℝ) → (Fin p → ℝ)) (w : Fin p → ℝ) :
    (N : ℝ)⁻¹ • ∑ k : Fin N, minibatchGrad sampleGrad {k} w = fullBatchGrad sampleGrad w := by
  simp

/-- Number of minibatch iterations `N / |B|` needed to cover `N` samples in one epoch. -/
def stepsPerEpoch {N : ℕ} (B : Finset (Fin N)) : ℕ := N / B.card

/-- Definitional evaluation of `stepsPerEpoch`. -/
@[simp, grind =]
theorem stepsPerEpoch_apply {N : ℕ} (B : Finset (Fin N)) : stepsPerEpoch B = N / B.card := by rfl

/-- Epoch coverage identity: when `B.card ∣ N`, `stepsPerEpoch B * B.card = N`. -/
theorem stepsPerEpoch_mul_card {N : ℕ} {B : Finset (Fin N)} (hdvd : B.card ∣ N) :
    stepsPerEpoch B * B.card = N ∧ (N / B.card) * B.card = N :=
  ⟨by rw [stepsPerEpoch_apply, Nat.div_mul_cancel hdvd], Nat.div_mul_cancel hdvd⟩

/-! ## Section 3.1: Deep Learning Score Building Blocks (Affine, ReLU, 2-Layer MLP, 1D Conv) -/

/-- Flattens a `b × c` grayscale image matrix into a vector in `ℝ^(b * c)`. -/
def flattenImage {b c : ℕ} (M : Matrix (Fin b) (Fin c) ℝ) : Fin (b * c) → ℝ :=
  fun k ↦ M (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2

/-- Coordinatewise evaluation of `flattenImage` at a paired pixel index. -/
@[simp, grind =]
theorem flattenImage_finProdFinEquiv {b c : ℕ} (M : Matrix (Fin b) (Fin c) ℝ)
    (r : Fin b) (s : Fin c) :
    flattenImage M (finProdFinEquiv (r, s)) = M r s := by simp [flattenImage]

/-- Affine transformation `x ↦ W *ᵥ x + b` from `ℝ^d` to `ℝ^n`. -/
def affineMap {d n : ℕ} (W : Matrix (Fin n) (Fin d) ℝ) (b : Fin n → ℝ)
    (x : Fin d → ℝ) : Fin n → ℝ :=
  W *ᵥ x + b

/-- Function-level definitional identity for `affineMap`. -/
theorem affineMap_def {d n : ℕ} (W : Matrix (Fin n) (Fin d) ℝ) (b : Fin n → ℝ) :
    affineMap W b = fun x ↦ W *ᵥ x + b := by rfl

/-- Coordinatewise evaluation of `affineMap`. -/
@[simp, grind =]
theorem affineMap_apply {d n : ℕ} (W : Matrix (Fin n) (Fin d) ℝ) (b : Fin n → ℝ)
    (x : Fin d → ℝ) (i : Fin n) :
    affineMap W b x i = (W *ᵥ x) i + b i := by rfl

/-- `affineMap W b x` agrees identically with `NeuralNetwork.AffineLayer.eval ⟨W, b⟩ x`. -/
theorem affineMap_eq_affineLayer_eval {d n : ℕ} (W : Matrix (Fin n) (Fin d) ℝ)
    (b : Fin n → ℝ) (x : Fin d → ℝ) :
    affineMap W b x = NeuralNetwork.AffineLayer.eval ⟨W, b⟩ x := by rfl

/-- Linear transformation `x ↦ W *ᵥ x` from `ℝ^d` to `ℝ^n` (affine map with zero bias). -/
def linearMap {d n : ℕ} (W : Matrix (Fin n) (Fin d) ℝ) (x : Fin d → ℝ) : Fin n → ℝ := W *ᵥ x

/-- Function-level definitional identity for `linearMap`. -/
theorem linearMap_def {d n : ℕ} (W : Matrix (Fin n) (Fin d) ℝ) :
    linearMap W = fun x ↦ W *ᵥ x := by rfl

/-- Coordinatewise evaluation of `linearMap`. -/
@[simp, grind =]
theorem linearMap_apply {d n : ℕ} (W : Matrix (Fin n) (Fin d) ℝ) (x : Fin d → ℝ) (i : Fin n) :
    linearMap W x i = (W *ᵥ x) i := by rfl

/-- `linearMap W` is the `b = 0` specialization of `affineMap W b`. -/
theorem linearMap_eq_affineMap_zero {d n : ℕ} (W : Matrix (Fin n) (Fin d) ℝ) (x : Fin d → ℝ) :
    linearMap W x = affineMap W 0 x := by ext i; simp

/-- Parameterized affine score function `s(x, θ) = (AffineLayer.ofParams θ).eval x`. -/
def affineScore {d C : ℕ} (x : Fin d → ℝ) (θ : Fin (C * (d + 1)) → ℝ) : Fin C → ℝ :=
  (NeuralNetwork.AffineLayer.ofParams θ).eval x

/-- A labelled dataset `(xs, ys)` in `ℝ^d` with labels in `Fin C` is linearly separable if some
affine map `affineMap W b` assigns every sample `xs k` a strictly higher score at `ys k` than at
every other class `j ≠ ys k`. -/
def IsLinearlySeparable {N d C : ℕ} (xs : Fin N → Fin d → ℝ) (ys : Fin N → Fin C) : Prop :=
  ∃ (W : Matrix (Fin C) (Fin d) ℝ) (b : Fin C → ℝ),
    ∀ k : Fin N, ∀ j : Fin C, j ≠ ys k →
      affineMap W b (xs k) j < affineMap W b (xs k) (ys k)

/-- Definitional characterization of `IsLinearlySeparable`. -/
@[simp]
theorem isLinearlySeparable_iff {N d C : ℕ} (xs : Fin N → Fin d → ℝ) (ys : Fin N → Fin C) :
    IsLinearlySeparable xs ys ↔
      ∃ (W : Matrix (Fin C) (Fin d) ℝ) (b : Fin C → ℝ),
        ∀ k : Fin N, ∀ j : Fin C, j ≠ ys k →
          affineMap W b (xs k) j < affineMap W b (xs k) (ys k) := by rfl

/-- On any linearly separable dataset, some packed parameter vector `θ : Fin (C * (d + 1)) → ℝ`
makes `topScoreClass affineScore θ` predict every sample label `ys k` accurately. -/
theorem IsLinearlySeparable.exists_topScoreClass_eq {N d C : ℕ} [NeZero C]
    {xs : Fin N → Fin d → ℝ} {ys : Fin N → Fin C} (hsep : IsLinearlySeparable xs ys) :
    ∃ θ : Fin (C * (d + 1)) → ℝ,
      ∀ k : Fin N, topScoreClass affineScore θ (xs k) = ys k := by
  rcases hsep with ⟨W, b, hW⟩
  obtain ⟨θ, hθ⟩ := NeuralNetwork.AffineLayer.ofParams_surjective ⟨W, b⟩
  refine ⟨θ, fun k ↦ topScoreClass_eq_of_strict_max fun j hj ↦ ?_⟩
  have heval : ∀ x, affineScore x θ = affineMap W b x := fun x ↦ by
    rw [affineScore, hθ, ← affineMap_eq_affineLayer_eval]
  rw [heval]
  exact hW k j hj

/-- Concrete 2D linearly separable dataset of four distinct points in opposite half-planes. -/
def halfplaneSamples2D : Fin 4 → Fin 2 → ℝ := ![![-1, -1], ![-2, -1], ![1, 1], ![2, 1]]

/-- Ground-truth binary class labels for `halfplaneSamples2D`. -/
def halfplaneLabels2D : Fin 4 → Fin 2 := ![0, 0, 1, 1]

/-- Concrete positive 2D witness: `(halfplaneSamples2D, halfplaneLabels2D)` is linearly
separable. -/
theorem isLinearlySeparable_halfplane2D :
    IsLinearlySeparable halfplaneSamples2D halfplaneLabels2D := by
  refine ⟨!![(-1 : ℝ), -1; 1, 1], ![0, 0], fun k j hj ↦ ?_⟩
  fin_cases k <;> fin_cases j <;> simp_all [halfplaneSamples2D, halfplaneLabels2D, affineMap] <;>
    norm_num

/-- Concrete 2D XOR dataset of four vertices `(±1, ±1)`. -/
def xorSamples2D : Fin 4 → Fin 2 → ℝ := ![![-1, -1], ![1, 1], ![1, -1], ![-1, 1]]

/-- Ground-truth binary XOR labels on `xorSamples2D`. -/
def xorLabels2D : Fin 4 → Fin 2 := ![0, 0, 1, 1]

/-- Concrete negative 2D witness: `(xorSamples2D, xorLabels2D)` is not linearly separable. -/
theorem not_isLinearlySeparable_xor2D : ¬ IsLinearlySeparable xorSamples2D xorLabels2D := by
  rintro ⟨W, b, hW⟩
  have h0 := hW 0 1 (by decide)
  have h1 := hW 1 1 (by decide)
  have h2 := hW 2 0 (by decide)
  have h3 := hW 3 0 (by decide)
  simp [xorSamples2D, xorLabels2D, affineMap_apply, Matrix.mulVec, dotProduct,
    Fin.sum_univ_two] at h0 h1 h2 h3
  linarith

/-- Coordinatewise Rectified Linear Unit `RELU(z)_i = max(0, z_i)` on `ℝ^m`. -/
def vecRelu {m : ℕ} (z : Fin m → ℝ) (i : Fin m) : ℝ := NeuralNetwork.relu (z i)

/-- Function-level definitional identity for `vecRelu`. -/
theorem vecRelu_def {m : ℕ} (z : Fin m → ℝ) :
    vecRelu z = NeuralNetwork.multidimAct NeuralNetwork.relu z := by rfl

/-- Coordinatewise evaluation of `vecRelu`. -/
@[simp, grind =]
theorem vecRelu_apply {m : ℕ} (z : Fin m → ℝ) (i : Fin m) :
    vecRelu z i = NeuralNetwork.relu (z i) := by rfl

/-- `vecRelu z i` equals `max 0 (z i)`. -/
theorem vecRelu_apply_eq_max {m : ℕ} (z : Fin m → ℝ) (i : Fin m) :
    vecRelu z i = max 0 (z i) := by
  rw [vecRelu_apply, NeuralNetwork.relu_def, max_comm]

/-- `NeuralNetwork.relu` is not differentiable at `0`. -/
theorem not_differentiableAt_relu_zero : ¬ DifferentiableAt ℝ NeuralNetwork.relu 0 := by
  intro hdiff
  have h1 := hdiff.hasDerivAt.tendsto_slope_zero
  have hleft := h1.mono_left (nhdsWithin_mono 0 (s := Set.Iio 0) fun _ hx ↦ ne_of_lt hx)
  have hright := h1.mono_left (nhdsWithin_mono 0 (s := Set.Ioi 0) fun _ hx ↦ ne_of_gt hx)
  have hleft0 : Filter.Tendsto
      (fun t : ℝ ↦ t⁻¹ • (NeuralNetwork.relu (0 + t) - NeuralNetwork.relu 0))
      (nhdsWithin 0 (Set.Iio 0)) (nhds 0) := by
    refine Filter.Tendsto.congr' ?_ tendsto_const_nhds
    filter_upwards [self_mem_nhdsWithin] with t ht
    simp [NeuralNetwork.relu_eq_zero_of_nonpos (le_of_lt ht), NeuralNetwork.relu_zero]
  have hright1 : Filter.Tendsto
      (fun t : ℝ ↦ t⁻¹ • (NeuralNetwork.relu (0 + t) - NeuralNetwork.relu 0))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
    refine Filter.Tendsto.congr' ?_ tendsto_const_nhds
    filter_upwards [self_mem_nhdsWithin] with t ht
    simp [NeuralNetwork.relu_eq_self_of_nonneg (le_of_lt ht), NeuralNetwork.relu_zero,
      smul_eq_mul, inv_mul_cancel₀ (ne_of_gt ht)]
  linarith [tendsto_nhds_unique hleft hleft0, tendsto_nhds_unique hright hright1]

/-- Two-layer zero-bias ReLU score map `s(x) = W₂ *ᵥ vecRelu (W₁ *ᵥ x)` from `ℝ^d` to `ℝ^C`. -/
def twoLayerReluScore {d h C : ℕ}
    (W₁ : Matrix (Fin h) (Fin d) ℝ) (W₂ : Matrix (Fin C) (Fin h) ℝ) (x : Fin d → ℝ) : Fin C → ℝ :=
  linearMap W₂ (vecRelu (linearMap W₁ x))

/-- Function-level definitional identity for `twoLayerReluScore`. -/
theorem twoLayerReluScore_def {d h C : ℕ}
    (W₁ : Matrix (Fin h) (Fin d) ℝ) (W₂ : Matrix (Fin C) (Fin h) ℝ) :
    twoLayerReluScore W₁ W₂ = fun x ↦ linearMap W₂ (vecRelu (linearMap W₁ x)) := by rfl

/-- `twoLayerReluScore W₁ W₂ x` agrees identically with
`(NeuralNetwork.ANN.singleHiddenLayerMulti W₁ 0 W₂).realize NeuralNetwork.relu x`. -/
@[simp, grind =]
theorem twoLayerReluScore_eq_realize_singleHiddenLayerMulti {d h C : ℕ}
    (W₁ : Matrix (Fin h) (Fin d) ℝ) (W₂ : Matrix (Fin C) (Fin h) ℝ) (x : Fin d → ℝ) :
    twoLayerReluScore W₁ W₂ x =
      (NeuralNetwork.ANN.singleHiddenLayerMulti W₁ 0 W₂).realize NeuralNetwork.relu x := by
  rw [NeuralNetwork.ANN.realize_singleHiddenLayerMulti, add_zero]; rfl

/-- A two-layer ReLU score function with hidden width `4` strictly separates `xorSamples2D`. -/
theorem exists_twoLayerReluScore_separates_xor2D :
    ∃ (W₁ : Matrix (Fin 4) (Fin 2) ℝ) (W₂ : Matrix (Fin 2) (Fin 4) ℝ),
      ∀ k : Fin 4, ∀ j : Fin 2, j ≠ xorLabels2D k →
        twoLayerReluScore W₁ W₂ (xorSamples2D k) j <
          twoLayerReluScore W₁ W₂ (xorSamples2D k) (xorLabels2D k) := by
  refine ⟨!![1, 1; -1, -1; 1, -1; -1, 1], !![1, 1, 0, 0; 0, 0, 1, 1], fun k j hj ↦ ?_⟩
  fin_cases k <;> fin_cases j <;> simp_all [twoLayerReluScore, linearMap, vecRelu,
    NeuralNetwork.relu_def, xorSamples2D, xorLabels2D, Matrix.mulVec, dotProduct,
    Fin.sum_univ_two, Fin.sum_univ_four]

/-- Simple 1D discrete convolution `(conv1d K x)_i = ∑_{j : Fin r} K_j x_{i + j}` mapping
`Fin d → ℝ` to `Fin (d - r) → ℝ`. -/
def simpleConv1d {d r : ℕ} (K : Fin r → ℝ) (x : Fin d → ℝ) : Fin (d - r) → ℝ :=
  fun i ↦ ∑ j : Fin r, K j * x ⟨i.1 + j.1, by omega⟩

/-- Function-level definitional identity for `simpleConv1d`. -/
theorem simpleConv1d_def {d r : ℕ} (K : Fin r → ℝ) (x : Fin d → ℝ) :
    simpleConv1d K x = fun i ↦ ∑ j : Fin r, K j * x ⟨i.1 + j.1, by omega⟩ := by rfl

/-- Coordinatewise evaluation of `simpleConv1d`. -/
@[simp, grind =]
theorem simpleConv1d_apply {d r : ℕ} (K : Fin r → ℝ) (x : Fin d → ℝ) (i : Fin (d - r)) :
    simpleConv1d K x i = ∑ j : Fin r, K j * x ⟨i.1 + j.1, by omega⟩ := by rfl

/-- `simpleConv1d K` is additive in the input signal `x`. -/
theorem simpleConv1d_add {d r : ℕ} (K : Fin r → ℝ) (x y : Fin d → ℝ) :
    simpleConv1d K (x + y) = simpleConv1d K x + simpleConv1d K y := by
  ext i; simp [simpleConv1d_apply, mul_add, Finset.sum_add_distrib]

/-- `simpleConv1d K` commutes with scalar multiplication in the input signal `x`. -/
theorem simpleConv1d_smul {d r : ℕ} (K : Fin r → ℝ) (c : ℝ) (x : Fin d → ℝ) :
    simpleConv1d K (c • x) = c • simpleConv1d K x := by
  ext i; simp only [simpleConv1d_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-! ## Section 3.2: Cross-Entropy Loss, One-Hot Ground Truth, and Kullback–Leibler Divergence -/

/-- Per-sample cross-entropy loss `L(x, w) = -log p_y(x, w)` at ground-truth label `y : Fin C`. -/
noncomputable def crossEntropyLoss {d p C : ℕ}
    (s : (Fin d → ℝ) → (Fin p → ℝ) → (Fin C → ℝ))
    (y : Fin C) (x : Fin d → ℝ) (w : Fin p → ℝ) : ℝ :=
  -Real.log (softmaxProb s x w y)

/-- Evaluation formula for `crossEntropyLoss`. -/
@[simp, grind =]
theorem crossEntropyLoss_apply {d p C : ℕ}
    (s : (Fin d → ℝ) → (Fin p → ℝ) → (Fin C → ℝ))
    (y : Fin C) (x : Fin d → ℝ) (w : Fin p → ℝ) :
    crossEntropyLoss s y x w = -Real.log (softmaxProb s x w y) := by rfl

/-- The cross-entropy loss `crossEntropyLoss s y x w` is always nonnegative. -/
theorem crossEntropyLoss_nonneg {d p C : ℕ}
    (s : (Fin d → ℝ) → (Fin p → ℝ) → (Fin C → ℝ))
    (y : Fin C) (x : Fin d → ℝ) (w : Fin p → ℝ) :
    0 ≤ crossEntropyLoss s y x w :=
  neg_nonneg.mpr (Real.log_nonpos (softmaxProb_nonneg s x w y) (softmaxProb_le_one s x w y))

/-- Log-sum-exp expansion `crossEntropyLoss s y x w = -s x w y + log (∑ j, exp (s x w j))`. -/
theorem crossEntropyLoss_eq_neg_score_add_log_sum_exp {d p C : ℕ}
    (s : (Fin d → ℝ) → (Fin p → ℝ) → (Fin C → ℝ))
    (y : Fin C) (x : Fin d → ℝ) (w : Fin p → ℝ) :
    crossEntropyLoss s y x w =
      -s x w y + Real.log (∑ j : Fin C, Real.exp (s x w j)) := by
  rw [crossEntropyLoss_apply, softmaxProb_apply,
    Finset.log_softmax ⟨y, Finset.mem_univ y⟩ (s x w) y, Finset.logSumExp_def]
  ring

/-- Discrete cross-entropy `H(q, p) = -∑_{i : Fin C} q_i log p_i` of `p` relative to `q`. -/
noncomputable def crossEntropy {C : ℕ} (q p : Fin C → ℝ) : ℝ :=
  -∑ i : Fin C, q i * Real.log (p i)

/-- Evaluation formula for `crossEntropy`. -/
@[simp, grind =]
theorem crossEntropy_apply {C : ℕ} (q p : Fin C → ℝ) :
    crossEntropy q p = -∑ i : Fin C, q i * Real.log (p i) := by rfl

/-- One-hot (point-mass) ground-truth probability distribution concentrated on `y : Fin C`. -/
def oneHotDist {C : ℕ} (y : Fin C) (i : Fin C) : ℝ := if i = y then 1 else 0

/-- Function-level definitional identity for `oneHotDist`. -/
theorem oneHotDist_def {C : ℕ} (y : Fin C) :
    oneHotDist y = fun i ↦ if i = y then 1 else 0 := by rfl

/-- Coordinatewise evaluation of `oneHotDist`. -/
@[simp, grind =]
theorem oneHotDist_apply {C : ℕ} (y i : Fin C) :
    oneHotDist y i = if i = y then 1 else 0 := by rfl

/-- `oneHotDist y` is nonnegative at every class `i : Fin C`. -/
theorem oneHotDist_nonneg {C : ℕ} (y i : Fin C) : 0 ≤ oneHotDist y i := by
  rw [oneHotDist_apply]; split_ifs <;> norm_num

/-- `oneHotDist y` sums to `1` over `Fin C`. -/
theorem sum_oneHotDist {C : ℕ} (y : Fin C) : ∑ i : Fin C, oneHotDist y i = 1 := by
  simp [oneHotDist_apply]

/-- Negative Shannon entropy `∑_{i : Fin C} q_i log q_i`. -/
noncomputable def negShannonEntropy {C : ℕ} (q : Fin C → ℝ) : ℝ :=
  ∑ i : Fin C, q i * Real.log (q i)

/-- Evaluation formula for `negShannonEntropy`. -/
@[simp, grind =]
theorem negShannonEntropy_apply {C : ℕ} (q : Fin C → ℝ) :
    negShannonEntropy q = ∑ i : Fin C, q i * Real.log (q i) := by rfl

/-- Discrete Kullback–Leibler divergence
`KL(q || p) = ∑_{i : Fin C} (if q_i = 0 then 0 else q_i log(q_i / p_i))`. -/
noncomputable def klDivergence {C : ℕ} (q p : Fin C → ℝ) : ℝ :=
  ∑ i : Fin C, if q i = 0 then 0 else q i * Real.log (q i / p i)

/-- Evaluation formula for `klDivergence`. -/
theorem klDivergence_def {C : ℕ} (q p : Fin C → ℝ) :
    klDivergence q p = ∑ i : Fin C, if q i = 0 then 0 else q i * Real.log (q i / p i) := by rfl

/-- `klDivergence q p` coincides with `InformationTheory.discreteKLDiv q p`. -/
@[simp, grind =]
theorem klDivergence_eq_discreteKLDiv {C : ℕ} (q p : Fin C → ℝ) :
    klDivergence q p = InformationTheory.discreteKLDiv q p :=
  (InformationTheory.discreteKLDiv_def q p).symm

/-- Unconditional sum representation `klDivergence q p = ∑ i, q i * log (q i / p i)`. -/
theorem klDivergence_eq_sum {C : ℕ} (q p : Fin C → ℝ) :
    klDivergence q p = ∑ i : Fin C, q i * Real.log (q i / p i) := by
  rw [klDivergence_eq_discreteKLDiv, InformationTheory.discreteKLDiv_eq_sum]

/-- Cross-entropy of `softmaxProb s x w` relative to `oneHotDist y` equals `crossEntropyLoss`. -/
theorem crossEntropy_oneHotDist_softmaxProb {d p C : ℕ}
    (s : (Fin d → ℝ) → (Fin p → ℝ) → (Fin C → ℝ))
    (y : Fin C) (x : Fin d → ℝ) (w : Fin p → ℝ) :
    crossEntropy (oneHotDist y) (softmaxProb s x w) = crossEntropyLoss s y x w := by
  simp [crossEntropy_apply, oneHotDist_apply, crossEntropyLoss_apply]

/-- Negative Shannon entropy vanishes on any one-hot distribution `oneHotDist y`. -/
theorem negShannonEntropy_oneHotDist {C : ℕ} (y : Fin C) :
    negShannonEntropy (oneHotDist y) = 0 := by
  rw [negShannonEntropy_apply]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [oneHotDist_apply]; split_ifs <;> simp

/-- For any `q` and positive `p` (`∀ i, 0 < p i`),
`klDivergence q p = negShannonEntropy q + crossEntropy q p`. -/
theorem klDivergence_eq_negShannonEntropy_add_crossEntropy {C : ℕ} (q : Fin C → ℝ)
    {p : Fin C → ℝ} (hp : ∀ i : Fin C, 0 < p i) :
    klDivergence q p = negShannonEntropy q + crossEntropy q p := by
  rw [klDivergence_def, negShannonEntropy_apply, crossEntropy_apply, ← sub_eq_add_neg,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  split_ifs with hqi
  · simp [hqi]
  · rw [Real.log_div hqi (hp i).ne', mul_sub]

/-- For one-hot ground truth `oneHotDist y` and `softmaxProb s x w`, `klDivergence` equals
`crossEntropyLoss s y x w`. -/
theorem klDivergence_oneHotDist_softmaxProb {d p C : ℕ}
    (s : (Fin d → ℝ) → (Fin p → ℝ) → (Fin C → ℝ))
    (y : Fin C) (x : Fin d → ℝ) (w : Fin p → ℝ) :
    klDivergence (oneHotDist y) (softmaxProb s x w) = crossEntropyLoss s y x w := by
  rw [klDivergence_eq_negShannonEntropy_add_crossEntropy (oneHotDist y) (softmaxProb_pos s x w),
    negShannonEntropy_oneHotDist, zero_add, crossEntropy_oneHotDist_softmaxProb]

/-- Gibbs' inequality: `0 ≤ klDivergence q p` for probability distributions `q, p : Fin C → ℝ`
with `supp(q) ⊆ supp(p)`. -/
theorem klDivergence_nonneg {C : ℕ} {q p : Fin C → ℝ}
    (hq₀ : ∀ i : Fin C, 0 ≤ q i) (hp₀ : ∀ i : Fin C, 0 ≤ p i)
    (hq₁ : ∑ i : Fin C, q i = 1) (hp₁ : ∑ i : Fin C, p i = 1)
    (hsupp : ∀ i : Fin C, p i = 0 → q i = 0) :
    0 ≤ klDivergence q p := by
  rw [klDivergence_eq_discreteKLDiv]
  exact InformationTheory.discreteKLDiv_nonneg hq₀ hp₀ hq₁ hp₁ hsupp

/-- Counterexample to the literal copy-paste display for `p_i(x, w)` in the loss subsection:
at zero scores `s = 0` on `Fin 2`, summing `-log(exp(s_y(x, w)) / ∑_j exp(s_j(x, w)))` over
`i : Fin 2` yields `2 * log 2 ≠ 1`, whereas `softmaxProb s x w` sums to `1`. -/
theorem errata_softmax_copy_paste_counterexample {d p : ℕ}
    (x : Fin d → ℝ) (w : Fin p → ℝ) (y : Fin 2) :
    let s : (Fin d → ℝ) → (Fin p → ℝ) → (Fin 2 → ℝ) := 0
    (∑ _i : Fin 2, -Real.log (Real.exp (s x w y) / ∑ j : Fin 2, Real.exp (s x w j)) =
      2 * Real.log 2) ∧
    2 * Real.log 2 ≠ 1 ∧
    (∑ _i : Fin 2, -Real.log (Real.exp (s x w y) / ∑ j : Fin 2, Real.exp (s x w j)) ≠ 1) ∧
    ∑ i : Fin 2, softmaxProb s x w i = 1 := by
  intro s
  have hsum_copy :
      ∑ _i : Fin 2, -Real.log (Real.exp (s x w y) / ∑ j : Fin 2, Real.exp (s x w j)) =
        2 * Real.log 2 := by
    simp only [s, Pi.zero_apply, Real.exp_zero, Fin.sum_univ_two, one_add_one_eq_two,
      one_div, Real.log_inv, neg_neg]
    ring
  have hne : 2 * Real.log 2 ≠ 1 := by linarith [Real.log_two_gt_d9]
  exact ⟨hsum_copy, hne, hsum_copy ▸ hne, sum_softmaxProb (by decide) s x w⟩

end Papers.arxiv_2305_05601

end
