module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ido Ben-Shaul, Tomer Galanti, Shai Dekel,
   "Exploring the Approximation Capabilities of Multiplicative Neural Networks for Smooth
   Functions", arXiv:2301.04605 (v1), https://arxiv.org/abs/2301.04605v1. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.NeuralNetwork.Operations
public import TauCeti.Geometry.Neuromanifold.MLP.Basic

/-!
# Multilayered Perceptrons, Multiplicative Neural Networks, and Polynomial Realization

This module formalizes the neural network architectures, complexity measures, composition and
parallel linear-combination operators, single-head self-attention quadratic inner-product gates,
and exact univariate polynomial realization by multiplicative networks for `arXiv:2301.04605v1`.

## Main declarations

- Multilayered perceptrons and canonical specification bridge:
  `Papers.arxiv_2301_04605.mlpNeuronCount`, `Papers.arxiv_2301_04605.annToMLPSpec`,
  `Papers.arxiv_2301_04605.annToMLPParameters`, `Papers.arxiv_2301_04605.mlpNeuronLayer`,
  `Papers.arxiv_2301_04605.ann_layer_recursion`,
  `Papers.arxiv_2301_04605.realize_annToMLPSpec`.
- Multiplicative layers, chains, networks, and architectural operations:
  `Papers.arxiv_2301_04605.MultiplicativeLayer`,
  `Papers.arxiv_2301_04605.MultiplicativeChain`,
  `Papers.arxiv_2301_04605.MultiplicativeNet`,
  `Papers.arxiv_2301_04605.MultiplicativeNet.prependAffine`,
  `Papers.arxiv_2301_04605.diagDotAffineLayer`,
  `Papers.arxiv_2301_04605.MultiplicativeNet.extendDepth`,
  `Papers.arxiv_2301_04605.MultiplicativeNet.linearCombSameLength`,
  `Papers.arxiv_2301_04605.MultiplicativeNet.linearCombBoundedLength`.
- Self-attention quadratic gates:
  `Papers.arxiv_2301_04605.softmax`, `Papers.arxiv_2301_04605.singleHeadSelfAttention`,
  `Papers.arxiv_2301_04605.queryKeyHadamardNet`, `Papers.arxiv_2301_04605.queryKeyInnerNet`,
  `Papers.arxiv_2301_04605.inner_query_key_realized_by_multiplicativeNet`.
- Univariate polynomial realization:
  `Papers.arxiv_2301_04605.polyPartialSum`, `Papers.arxiv_2301_04605.polyMultiplicativeNet`,
  `Papers.arxiv_2301_04605.polyMultiplicativeNetDiag`,
  `Papers.arxiv_2301_04605.poly_realization`,
  `Papers.arxiv_2301_04605.polyMultiplicativeNet_deg_two_diagram`.

## Source correspondence

From `arxiv_version.tex` (`arXiv:2301.04605v1`):

-  (Section 2.2, Definition 1, lines 370–383): `mlpNeuronCount`,
  `mlpNeuronCount_eq_sum_dimAt`, `relu_eq_max_zero`, `annToMLPSpec`, `annToMLPParameters`,
  `mlpNeuronLayer`, `ann_layer_recursion`, `realize_annToMLPSpec`.
-  (Section 2.2, Definition 2, lines 386–396): `MultiplicativeLayer`,
  `MultiplicativeLayer.paramCount_eq_affine_add_outDim`,
  `MultiplicativeLayer.exists_index_pair_of_pos_inDim`, `MultiplicativeChain`,
  `MultiplicativeNet`, `MultiplicativeNet.neuronCount_eq_sum_dimAt`,
  `MultiplicativeNet.prependAffine`, `MultiplicativeNet.extendDepth`,
  `MultiplicativeNet.linearCombSameLength`, `MultiplicativeNet.linearCombBoundedLength`.
-  (Section 2.2, Self-Attention paragraph, lines 398–403): `softmax`,
  `singleHeadSelfAttention`, `queryKeyHadamardNet`, `queryKeyInnerNet`,
  `inner_query_key_realized_by_multiplicativeNet`.
-  (Section 3, Lemma 1 & Figure 2, lines 414–416, 724–817):
  `polyPartialSum`, `polyStepLayer`, `polyOutLayer`, `polyStateVec_invariant`,
  `polyMultiplicativeNet`, `polyMultiplicativeNetDiag`, `poly_realization`,
  `polyMultiplicativeNet_deg_two_diagram`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2301_04605

open scoped BigOperators
open NeuralNetwork TauCeti.Neuromanifold

/-! ### Multilayered Perceptrons and Canonical Specification Bridge -/

/-- Hidden-neuron count `G = ∑_{i=1}^{L-1} p_i` of a multilayered perceptron `Φ : ANN`. -/
def mlpNeuronCount (Φ : ANN) : ℕ := Φ.hiddenDim.sum

lemma mlpNeuronCount_def (Φ : ANN) : mlpNeuronCount Φ = Φ.hiddenDim.sum := by rfl
@[simp, grind =] lemma mlpNeuronCount_mk (m n : ℕ) (c : ANNChain m n) :
    mlpNeuronCount ⟨m, n, c⟩ = c.hiddenDim.sum := by rfl
@[simp, grind =] lemma mlpNeuronCount_single {m n : ℕ} (L : AffineLayer m n) :
    mlpNeuronCount (ANN.single L) = 0 := by rfl

private lemma annChain_hiddenDim_cons {m k n : ℕ} (head : AffineLayer m k) (tail : ANNChain k n) :
    (ANNChain.cons head tail).hiddenDim = k :: tail.hiddenDim := by
  cases tail with
  | single _ => rfl
  | cons _ t =>
    simp only [ANNChain.hiddenDim_cons, ANNChain.dims_cons]
    rw [List.dropLast_cons_of_ne_nil t.dims_ne_nil]

/-- The hidden-neuron count `mlpNeuronCount Φ` equals `∑ i ∈ Finset.Ico 1 Φ.length, Φ.dimAt i`. -/
theorem mlpNeuronCount_eq_sum_dimAt (Φ : ANN) :
    mlpNeuronCount Φ = ∑ i ∈ Finset.Ico 1 Φ.length, Φ.dimAt i := by
  rcases Φ with ⟨m, n, c⟩
  simp only [mlpNeuronCount_mk, ANN.length_mk, ANN.dimAt_mk]
  induction c with
  | single _ => simp
  | cons head tail ih =>
    rw [annChain_hiddenDim_cons, List.sum_cons, ih, ANNChain.length_cons]
    have hpos : 0 < tail.length := tail.one_le_length
    rw [← Finset.sum_Ico_add' (fun i ↦ (ANNChain.cons head tail).dimAt i) 0 tail.length 1,
      ← Finset.add_sum_erase _ _ (Finset.left_mem_Ico.mpr hpos)]
    simp only [ANNChain.dimAt_cons_succ, ANNChain.dimAt_zero, zero_add]
    have herase : (Finset.Ico 0 tail.length).erase 0 = Finset.Ico 1 tail.length := by
      ext j; simp only [Finset.mem_erase, Finset.mem_Ico]; omega
    rw [herase]

/-- Equivalence between `NeuralNetwork.relu x = max x 0` and `max 0 x`. -/
theorem relu_eq_max_zero (x : ℝ) : relu x = max 0 x := max_comm x 0

/-- Canonical `MLPSpec` associated to `Φ : ANN` with uniform hidden activation `σ : ℝ → ℝ`. -/
@[expose]
def annToMLPSpec (Φ : ANN) (σ : ℝ → ℝ) : MLPSpec ℝ Φ.length where
  width i := Φ.dimAt i.val
  activation _ := σ

lemma annToMLPSpec_def (Φ : ANN) (σ : ℝ → ℝ) :
    annToMLPSpec Φ σ = { width := fun i ↦ Φ.dimAt i.val, activation := fun _ ↦ σ } := by rfl
@[simp, grind =] lemma width_annToMLPSpec (Φ : ANN) (σ : ℝ → ℝ) (i : Fin (Φ.length + 1)) :
    (annToMLPSpec Φ σ).width i = Φ.dimAt i.val := by rfl
@[simp, grind =] lemma activation_annToMLPSpec (Φ : ANN) (σ : ℝ → ℝ) (j : Fin (Φ.length - 1)) :
    (annToMLPSpec Φ σ).activation j = σ := by rfl

/-- Parameter tuple of `annToMLPSpec Φ σ` extracted from the affine layers `Φ.layerAt i`. -/
def annToMLPParameters (Φ : ANN) (σ : ℝ → ℝ) : (annToMLPSpec Φ σ).Parameters :=
  fun (i : Fin Φ.length) ↦ ((Φ.layerAt i.val).weight, (Φ.layerAt i.val).bias)

lemma annToMLPParameters_def (Φ : ANN) (σ : ℝ → ℝ) :
    annToMLPParameters Φ σ =
      fun (i : Fin Φ.length) ↦ ((Φ.layerAt i.val).weight, (Φ.layerAt i.val).bias) := by rfl
@[simp, grind =] lemma annToMLPParameters_apply (Φ : ANN) (σ : ℝ → ℝ) (i : Fin Φ.length) :
    annToMLPParameters Φ σ i = ((Φ.layerAt i.val).weight, (Φ.layerAt i.val).bias) := by rfl

/-- Vector of neuron activations `y_i(x) ∈ ℝ^{p_i}` at level `0 ≤ i ≤ L` of an `ANN`. -/
def mlpNeuronLayer (Φ : ANN) (σ : ℝ → ℝ) (x : Fin Φ.inDim → ℝ)
    (i : Fin (Φ.length + 1)) : Fin (Φ.dimAt i.val) → ℝ :=
  (annToMLPSpec Φ σ).evalPrefix (annToMLPParameters Φ σ) x i

lemma mlpNeuronLayer_def (Φ : ANN) (σ : ℝ → ℝ) (x : Fin Φ.inDim → ℝ)
    (i : Fin (Φ.length + 1)) :
    mlpNeuronLayer Φ σ x i = (annToMLPSpec Φ σ).evalPrefix (annToMLPParameters Φ σ) x i := by rfl
@[simp, grind =] lemma mlpNeuronLayer_zero (Φ : ANN) (σ : ℝ → ℝ) (x : Fin Φ.inDim → ℝ) :
    mlpNeuronLayer Φ σ x 0 = x :=
  (annToMLPSpec Φ σ).evalPrefix_zero (annToMLPParameters Φ σ) x

/-- Layer-by-layer neuron recursion for a multilayered perceptron `Φ`: input coordinates at
level `0`, activated affine combinations at hidden levels `1 ≤ i < L`, and unactivated affine
combinations at the final level `L`. -/
theorem ann_layer_recursion (Φ : ANN) (σ : ℝ → ℝ) (x : Fin Φ.inDim → ℝ) :
    (∀ j : Fin Φ.inDim, mlpNeuronLayer Φ σ x 0 j = x j) ∧
    (∀ (i : Fin Φ.length), i.val + 1 < Φ.length → ∀ j : Fin (Φ.dimAt (i.val + 1)),
      mlpNeuronLayer Φ σ x i.succ j =
        σ (dotProduct ((Φ.layerAt i.val).weight j) (mlpNeuronLayer Φ σ x i.castSucc) +
          (Φ.layerAt i.val).bias j)) ∧
    (∀ (i : Fin Φ.length), i.val + 1 = Φ.length → ∀ j : Fin (Φ.dimAt (i.val + 1)),
      mlpNeuronLayer Φ σ x i.succ j =
        dotProduct ((Φ.layerAt i.val).weight j) (mlpNeuronLayer Φ σ x i.castSucc) +
          (Φ.layerAt i.val).bias j) := by
  refine ⟨fun j ↦ by simp, fun i hi j ↦ ?_, fun i hi j ↦ ?_⟩
  · erw [mlpNeuronLayer_def, MLPSpec.evalPrefix_succ]
    rw [MLPSpec.layerActivation_of_lt _ i hi]; rfl
  · erw [mlpNeuronLayer_def, MLPSpec.evalPrefix_succ]
    rw [MLPSpec.layerActivation_of_val_add_one_eq _ i hi]; rfl

private lemma evalPrefix_annToMLPSpec_cons {m k n : ℕ} (head : AffineLayer m k)
    (tail : ANNChain k n) (σ : ℝ → ℝ) (x : Fin m → ℝ) (i : Fin (tail.length + 1)) :
    (annToMLPSpec ⟨m, n, .cons head tail⟩ σ).evalPrefix
      (annToMLPParameters ⟨m, n, .cons head tail⟩ σ) x i.succ =
    (annToMLPSpec ⟨k, n, tail⟩ σ).evalPrefix
      (annToMLPParameters ⟨k, n, tail⟩ σ) (multidimAct σ (head.eval x)) i := by
  induction i using Fin.induction with
  | zero =>
    let i₀ : Fin (ANN.mk m n (.cons head tail)).length := ⟨0, by simp⟩
    refine (MLPSpec.evalPrefix_succ (annToMLPSpec ⟨m, n, .cons head tail⟩ σ)
      (annToMLPParameters ⟨m, n, .cons head tail⟩ σ) x i₀).trans
      (Eq.trans ?_ (MLPSpec.evalPrefix_zero (annToMLPSpec ⟨k, n, tail⟩ σ)
        (annToMLPParameters ⟨k, n, tail⟩ σ) (multidimAct σ (head.eval x))).symm)
    ext j
    have h₀ := MLPSpec.evalPrefix_zero (annToMLPSpec ⟨m, n, .cons head tail⟩ σ)
      (annToMLPParameters ⟨m, n, .cons head tail⟩ σ) x
    have hlt₀ : i₀.val + 1 < (ANN.mk m n (.cons head tail)).length := by
      have := tail.one_le_length; change 0 + 1 < tail.length + 1; omega
    have hact : (annToMLPSpec ⟨m, n, .cons head tail⟩ σ).layerActivation i₀ = σ :=
      (MLPSpec.layerActivation_of_lt _ i₀ hlt₀).trans rfl
    exact (congrFun hact _).trans
      (congrArg (fun v ↦ σ ((head.weight.mulVec v) j + head.bias j)) h₀)
  | succ i' ih =>
    let i₁ : Fin (ANN.mk m n (.cons head tail)).length := ⟨i'.val + 1, by simp⟩
    refine (MLPSpec.evalPrefix_succ (annToMLPSpec ⟨m, n, .cons head tail⟩ σ)
      (annToMLPParameters ⟨m, n, .cons head tail⟩ σ) x i₁).trans
      (Eq.trans ?_ (MLPSpec.evalPrefix_succ (annToMLPSpec ⟨k, n, tail⟩ σ)
        (annToMLPParameters ⟨k, n, tail⟩ σ) (multidimAct σ (head.eval x)) i').symm)
    ext j
    have hact : (annToMLPSpec ⟨m, n, .cons head tail⟩ σ).layerActivation i₁ =
        (annToMLPSpec ⟨k, n, tail⟩ σ).layerActivation i' := by
      by_cases hlt : i'.val + 1 < tail.length
      · have hlt₁ : i₁.val + 1 < (ANN.mk m n (.cons head tail)).length := by
          change (i'.val + 1) + 1 < tail.length + 1; omega
        exact ((MLPSpec.layerActivation_of_lt _ i₁ hlt₁).trans (rfl : _ = σ)).trans
          (MLPSpec.layerActivation_of_lt _ i' hlt).symm
      · have heq₁ : i₁.val + 1 = (ANN.mk m n (.cons head tail)).length := by
          change (i'.val + 1) + 1 = tail.length + 1; omega
        exact (MLPSpec.layerActivation_of_val_add_one_eq _ i₁ heq₁).trans
          (MLPSpec.layerActivation_of_val_add_one_eq _ i' (by omega)).symm
    let L' := tail.layerAt i'.val
    exact (congrFun hact _).trans
      (congrArg (fun v ↦ (annToMLPSpec ⟨k, n, tail⟩ σ).layerActivation i'
        ((L'.weight.mulVec v) j + L'.bias j)) ih)

/-- Realizing `annToMLPSpec Φ σ` on `annToMLPParameters Φ σ` computes the exact same map
`(Fin Φ.inDim → ℝ) → (Fin Φ.outDim → ℝ)` as `Φ.realize σ`. -/
theorem realize_annToMLPSpec (Φ : ANN) (σ : ℝ → ℝ) (x : Fin Φ.inDim → ℝ) :
    castVec Φ.dimAt_length.symm
      ((annToMLPSpec Φ σ).realize (annToMLPParameters Φ σ) x) = Φ.realize σ x := by
  rcases Φ with ⟨m, n, c⟩
  exact go σ c x
where
  /-- Structural recursion helper for `realize_annToMLPSpec` on `ANNChain`. -/
  go (σ : ℝ → ℝ) {m n : ℕ} (c : ANNChain m n) (x : Fin m → ℝ) :
      castVec (ANN.mk m n c).dimAt_length.symm
        ((annToMLPSpec ⟨m, n, c⟩ σ).realize (annToMLPParameters ⟨m, n, c⟩ σ) x) =
        (ANN.mk m n c).realize σ x := by
    induction c with
    | single L =>
      ext j
      let i₀ : Fin (ANN.mk _ _ (.single L)).length := ⟨0, by simp⟩
      have hr := MLPSpec.realize_def (annToMLPSpec ⟨_, _, .single L⟩ σ)
        (annToMLPParameters ⟨_, _, .single L⟩ σ) x
      have h₁ := MLPSpec.evalPrefix_succ (annToMLPSpec ⟨_, _, .single L⟩ σ)
        (annToMLPParameters ⟨_, _, .single L⟩ σ) x i₀
      have h₀ := MLPSpec.evalPrefix_zero (annToMLPSpec ⟨_, _, .single L⟩ σ)
        (annToMLPParameters ⟨_, _, .single L⟩ σ) x
      have hact : (annToMLPSpec ⟨_, _, .single L⟩ σ).layerActivation i₀ = id :=
        MLPSpec.layerActivation_of_val_add_one_eq _ i₀ rfl
      exact (congrFun hr (j.cast _)).trans ((congrFun h₁ (j.cast _)).trans
        ((congrFun hact _).trans (congrArg (fun v ↦ (L.weight.mulVec v) j + L.bias j) h₀)))
    | @cons m' k' n' head tail ih =>
      ext j
      have hr₁ := MLPSpec.realize_def (annToMLPSpec ⟨m', n', .cons head tail⟩ σ)
        (annToMLPParameters ⟨m', n', .cons head tail⟩ σ) x
      have hstep := evalPrefix_annToMLPSpec_cons head tail σ x (Fin.last tail.length)
      have hr₂ := MLPSpec.realize_def (annToMLPSpec ⟨k', n', tail⟩ σ)
        (annToMLPParameters ⟨k', n', tail⟩ σ) (multidimAct σ (head.eval x))
      exact (congrFun hr₁ (j.cast _)).trans ((congrFun hstep (j.cast _)).trans
        ((congrFun hr₂.symm (j.cast _)).trans (congrFun (ih (multidimAct σ (head.eval x))) j)))

/-! ### Multiplicative Layers, Chains, and Multiplicative Neural Networks -/

/-- A single multiplicative neural network layer mapping `ℝ^inDim` to `ℝ^outDim` via
`y_j(z) = ⟨w_j, z⟩ + a_j z_{j₁} z_{j₂} + b_j`. -/
@[ext]
structure MultiplicativeLayer (inDim outDim : ℕ) where
  /-- Linear weight matrix `W ∈ ℝ^{outDim × inDim}` whose `j`-th row is `w_j`. -/
  weight : Matrix (Fin outDim) (Fin inDim) ℝ
  /-- Quadratic multiplication-gate coefficients `a_j ∈ ℝ`. -/
  mulCoeff : Fin outDim → ℝ
  /-- Optional input coordinate pair `(j₁, j₂)` multiplied at output neuron `j`. -/
  mulPair : Fin outDim → Option (Fin inDim × Fin inDim)
  /-- Bias vector `b_j ∈ ℝ`. -/
  bias : Fin outDim → ℝ

namespace MultiplicativeLayer

/-- Quadratic gate contribution `a_j z_{j₁} z_{j₂}` (or `0` when `mulPair j = none`). -/
def quadTerm {m n : ℕ} (L : MultiplicativeLayer m n) (z : Fin m → ℝ) (j : Fin n) : ℝ :=
  match L.mulPair j with | none => 0 | some p => L.mulCoeff j * z p.1 * z p.2

lemma quadTerm_def {m n : ℕ} (L : MultiplicativeLayer m n) (z : Fin m → ℝ) (j : Fin n) :
    L.quadTerm z j =
      match L.mulPair j with | none => 0 | some p => L.mulCoeff j * z p.1 * z p.2 := by rfl

/-- Evaluation `z ↦ (⟨w_j, z⟩ + quadTerm z j + b_j)_j` of a `MultiplicativeLayer`. -/
def eval {m n : ℕ} (L : MultiplicativeLayer m n) (z : Fin m → ℝ) : Fin n → ℝ :=
  fun j ↦ (L.weight.mulVec z) j + L.quadTerm z j + L.bias j

lemma eval_def {m n : ℕ} (L : MultiplicativeLayer m n) (z : Fin m → ℝ) :
    L.eval z = fun j ↦ (L.weight.mulVec z) j + L.quadTerm z j + L.bias j := by rfl
lemma eval_apply {m n : ℕ} (L : MultiplicativeLayer m n) (z : Fin m → ℝ) (j : Fin n) :
    L.eval z j = (L.weight.mulVec z) j + L.quadTerm z j + L.bias j := by rfl

/-- Construct a `MultiplicativeLayer` from total coordinate-pair maps `idx₁, idx₂`. -/
def ofPairs {m n : ℕ} (weight : Matrix (Fin n) (Fin m) ℝ) (mulCoeff : Fin n → ℝ)
    (idx₁ idx₂ : Fin n → Fin m) (bias : Fin n → ℝ) : MultiplicativeLayer m n :=
  ⟨weight, mulCoeff, fun j ↦ some (idx₁ j, idx₂ j), bias⟩

lemma ofPairs_def {m n : ℕ} (weight : Matrix (Fin n) (Fin m) ℝ) (mulCoeff : Fin n → ℝ)
    (idx₁ idx₂ : Fin n → Fin m) (bias : Fin n → ℝ) :
    ofPairs weight mulCoeff idx₁ idx₂ bias =
      ⟨weight, mulCoeff, fun j ↦ some (idx₁ j, idx₂ j), bias⟩ := by rfl
@[simp, grind =] lemma eval_ofPairs {m n : ℕ} (weight : Matrix (Fin n) (Fin m) ℝ)
    (mulCoeff : Fin n → ℝ) (idx₁ idx₂ : Fin n → Fin m) (bias : Fin n → ℝ) (z : Fin m → ℝ) :
    (ofPairs weight mulCoeff idx₁ idx₂ bias).eval z =
      fun j ↦ (weight.mulVec z) j + mulCoeff j * z (idx₁ j) * z (idx₂ j) + bias j := by rfl
lemma eval_ofPairs_apply {m n : ℕ} (weight : Matrix (Fin n) (Fin m) ℝ) (mulCoeff : Fin n → ℝ)
    (idx₁ idx₂ : Fin n → Fin m) (bias : Fin n → ℝ) (z : Fin m → ℝ) (j : Fin n) :
    (ofPairs weight mulCoeff idx₁ idx₂ bias).eval z j =
      (weight.mulVec z) j + mulCoeff j * z (idx₁ j) * z (idx₂ j) + bias j := by rfl

/-- Whenever `1 ≤ m`, every `MultiplicativeLayer m n` evaluates identically to an `ofPairs`
layer with total coordinate-pair selections `(idx₁ j, idx₂ j) ∈ Fin m × Fin m`. -/
theorem exists_index_pair_of_pos_inDim {m n : ℕ} (hm : 1 ≤ m) (L : MultiplicativeLayer m n) :
    ∃ (a : Fin n → ℝ) (idx₁ idx₂ : Fin n → Fin m),
      (ofPairs L.weight a idx₁ idx₂ L.bias).eval = L.eval := by
  let i₀ : Fin m := ⟨0, hm⟩
  refine ⟨fun j ↦ match L.mulPair j with | none => 0 | some _ => L.mulCoeff j,
    fun j ↦ match L.mulPair j with | none => i₀ | some p => p.1,
    fun j ↦ match L.mulPair j with | none => i₀ | some p => p.2, ?_⟩
  ext z j; rw [eval_ofPairs_apply, eval_apply, quadTerm_def]; cases L.mulPair j <;> simp

/-- Every `MultiplicativeLayer` defines a continuous map `(Fin m → ℝ) → (Fin n → ℝ)`. -/
theorem continuous_eval {m n : ℕ} (L : MultiplicativeLayer m n) : Continuous L.eval := by
  refine continuous_pi fun j ↦ ?_
  have hq : Continuous (fun z : Fin m → ℝ ↦ L.quadTerm z j) := by
    simp only [quadTerm_def]
    cases L.mulPair j with | none => exact continuous_const | some _ => fun_prop
  have hl : Continuous (fun z : Fin m → ℝ ↦ (L.weight.mulVec z) j) := by
    change Continuous fun z : Fin m → ℝ ↦ ∑ k : Fin m, L.weight j k * z k; fun_prop
  exact (hl.add hq).add continuous_const

/-- Trainable scalar parameter count `outDim * inDim + 2 * outDim` of a `MultiplicativeLayer`. -/
def paramCount {m n : ℕ} (_ : MultiplicativeLayer m n) : ℕ := n * m + 2 * n

lemma paramCount_def {m n : ℕ} (L : MultiplicativeLayer m n) :
    L.paramCount = n * m + 2 * n := by rfl
@[simp, grind =] lemma paramCount_eq {m n : ℕ} (L : MultiplicativeLayer m n) :
    L.paramCount = n * m + 2 * n := by rfl

/-- A `MultiplicativeLayer m n` has `n` more trainable scalar parameters than an
`AffineLayer m n` (`n * m + 2 * n = n * (m + 1) + n`). -/
theorem paramCount_eq_affine_add_outDim {m n : ℕ} (L : MultiplicativeLayer m n)
    (L_aff : AffineLayer m n) : L.paramCount = L_aff.paramCount + n := by
  rw [paramCount_eq, AffineLayer.paramCount_eq]; ring

/-- Embed an `AffineLayer m n` as a `MultiplicativeLayer m n` with zero quadratic gates. -/
def ofAffine {m n : ℕ} (L : AffineLayer m n) : MultiplicativeLayer m n :=
  ⟨L.weight, 0, fun _ ↦ none, L.bias⟩

lemma ofAffine_def {m n : ℕ} (L : AffineLayer m n) :
    ofAffine L = ⟨L.weight, 0, fun _ ↦ none, L.bias⟩ := by rfl
@[simp, grind =] theorem eval_ofAffine {m n : ℕ} (L : AffineLayer m n) (z : Fin m → ℝ) :
    (ofAffine L).eval z = L.eval z := by ext j; simp [ofAffine, eval_apply, quadTerm_def]

/-- Identity `MultiplicativeLayer m m` realizing `z ↦ z`. -/
def idLayer (m : ℕ) : MultiplicativeLayer m m := ofAffine ⟨1, 0⟩

lemma idLayer_def (m : ℕ) : idLayer m = ofAffine ⟨1, 0⟩ := by rfl
@[simp, grind =] theorem eval_idLayer (m : ℕ) (z : Fin m → ℝ) : (idLayer m).eval z = z := by
  simp [idLayer, AffineLayer.eval_def]

/-- Transport a `MultiplicativeLayer` along `hm : m = m'` and `hn : n = n'`. -/
def cast {m n m' n' : ℕ} (hm : m = m') (hn : n = n') (L : MultiplicativeLayer m n) :
    MultiplicativeLayer m' n' := hm ▸ hn ▸ L

lemma cast_def {m n m' n' : ℕ} (hm : m = m') (hn : n = n') (L : MultiplicativeLayer m n) :
    L.cast hm hn = hm ▸ hn ▸ L := by rfl
@[simp, grind =] lemma eval_cast {m n m' n' : ℕ} (hm : m = m') (hn : n = n')
    (L : MultiplicativeLayer m n) (z : Fin m' → ℝ) :
    (L.cast hm hn).eval z = castVec hn.symm (L.eval (castVec hm z)) := by subst hm; subst hn; rfl

end MultiplicativeLayer

/-- Nonempty sequence of compatible multiplicative layers without intermediate activations. -/
inductive MultiplicativeChain : ℕ → ℕ → Type
  /-- Single multiplicative layer `ℝ^m → ℝ^n`. -/
  | single {m n : ℕ} (layer : MultiplicativeLayer m n) : MultiplicativeChain m n
  /-- Prepending `head : ℝ^m → ℝ^k` before `tail : ℝ^k → ℝ^n`. -/
  | cons {m k n : ℕ} (head : MultiplicativeLayer m k) (tail : MultiplicativeChain k n) :
      MultiplicativeChain m n

namespace MultiplicativeChain

/-- Depth `L ≥ 1` of a `MultiplicativeChain`. -/
def length : {m n : ℕ} → MultiplicativeChain m n → ℕ
  | _, _, single _ => 1
  | _, _, cons _ tail => tail.length + 1

@[simp, grind =] lemma length_single {m n : ℕ} (L : MultiplicativeLayer m n) :
    (single L).length = 1 := by rfl
@[simp, grind =] lemma length_cons {m k n : ℕ} (head : MultiplicativeLayer m k)
    (tail : MultiplicativeChain k n) : (cons head tail).length = tail.length + 1 := by rfl

/-- Every `MultiplicativeChain` has depth at least `1`. -/
theorem one_le_length {m n : ℕ} (c : MultiplicativeChain m n) : 1 ≤ c.length := by
  cases c <;> simp

/-- Full dimension list `[p_0, p_1, ..., p_L]` of a `MultiplicativeChain`. -/
def dims : {m n : ℕ} → MultiplicativeChain m n → List ℕ
  | m, n, single _ => [m, n]
  | m, _, cons _ tail => m :: tail.dims

@[simp, grind =] lemma dims_single {m n : ℕ} (L : MultiplicativeLayer m n) :
    (single L).dims = [m, n] := by rfl
@[simp, grind =] lemma dims_cons {m k n : ℕ} (head : MultiplicativeLayer m k)
    (tail : MultiplicativeChain k n) : (cons head tail).dims = m :: tail.dims := by rfl

/-- Hidden-layer width list `[p_1, ..., p_{L-1}]` of a `MultiplicativeChain`. -/
def hiddenDim : {m n : ℕ} → MultiplicativeChain m n → List ℕ
  | _, _, single _ => []
  | _, _, @cons _ k _ _ tail => k :: tail.hiddenDim

@[simp, grind =] lemma hiddenDim_single {m n : ℕ} (L : MultiplicativeLayer m n) :
    (single L).hiddenDim = [] := by rfl
@[simp, grind =] lemma hiddenDim_cons {m k n : ℕ} (head : MultiplicativeLayer m k)
    (tail : MultiplicativeChain k n) : (cons head tail).hiddenDim = k :: tail.hiddenDim := by rfl

/-- Width `p_i` at layer index `i` of a `MultiplicativeChain` (`0` for `i > c.length`). -/
def dimAt {m n : ℕ} (c : MultiplicativeChain m n) (i : ℕ) : ℕ := go i c
where
  /-- Recursive helper computing layer width at index `i`. -/
  go : ℕ → {m n : ℕ} → MultiplicativeChain m n → ℕ
    | 0, m, _, _ => m
    | i + 1, _, n, single _ => if i = 0 then n else 0
    | i + 1, _, _, cons _ tail => go i tail

@[simp, grind =] lemma dimAt_zero {m n : ℕ} (c : MultiplicativeChain m n) :
    c.dimAt 0 = m := by rfl
@[simp, grind =] lemma dimAt_cons_succ {m k n : ℕ} (head : MultiplicativeLayer m k)
    (tail : MultiplicativeChain k n) (i : ℕ) :
    (cons head tail).dimAt (i + 1) = tail.dimAt i := by rfl
@[simp, grind =] lemma dimAt_length {m n : ℕ} (c : MultiplicativeChain m n) :
    c.dimAt c.length = n := by
  induction c with | single _ => rfl | cons _ _ ih => simpa [dimAt, dimAt.go] using ih

/-- Realization `(Fin m → ℝ) → (Fin n → ℝ)` of a `MultiplicativeChain`. -/
def realize : {m n : ℕ} → MultiplicativeChain m n → (Fin m → ℝ) → (Fin n → ℝ)
  | _, _, single L, x => L.eval x
  | _, _, cons head tail, x => tail.realize (head.eval x)

@[simp, grind =] lemma realize_single {m n : ℕ} (L : MultiplicativeLayer m n) (x : Fin m → ℝ) :
    (single L).realize x = L.eval x := by rfl
@[simp, grind =] lemma realize_cons {m k n : ℕ} (head : MultiplicativeLayer m k)
    (tail : MultiplicativeChain k n) (x : Fin m → ℝ) :
    (cons head tail).realize x = tail.realize (head.eval x) := by rfl

/-- Every `MultiplicativeChain` realizes a continuous map `(Fin m → ℝ) → (Fin n → ℝ)`. -/
theorem continuous_realize {m n : ℕ} (c : MultiplicativeChain m n) : Continuous c.realize := by
  induction c with
  | single L => exact L.continuous_eval
  | cons h _ ih => exact ih.comp h.continuous_eval

/-- Append a final `MultiplicativeLayer k n` at the output end of a `MultiplicativeChain m k`. -/
def snoc : {m k n : ℕ} → MultiplicativeChain m k → MultiplicativeLayer k n →
    MultiplicativeChain m n
  | _, _, _, single L, last => cons L (single last)
  | _, _, _, cons head tail, last => cons head (tail.snoc last)

@[simp, grind =] lemma length_snoc {m k n : ℕ} (c : MultiplicativeChain m k)
    (last : MultiplicativeLayer k n) : (c.snoc last).length = c.length + 1 := by
  induction c with | single _ => rfl | cons _ _ ih => simp [snoc, ih]

@[simp, grind =] lemma hiddenDim_snoc {m k n : ℕ} (c : MultiplicativeChain m k)
    (last : MultiplicativeLayer k n) : (c.snoc last).hiddenDim = c.hiddenDim ++ [k] := by
  induction c with | single _ => simp [snoc] | cons _ _ ih => simp [snoc, ih]

@[simp, grind =] lemma realize_snoc {m k n : ℕ} (c : MultiplicativeChain m k)
    (last : MultiplicativeLayer k n) (x : Fin m → ℝ) :
    (c.snoc last).realize x = last.eval (c.realize x) := by
  induction c with | single _ => rfl | cons head _ ih => exact ih last (head.eval x)

end MultiplicativeChain

/-- Bundled multiplicative neural network recording `inDim`, `outDim`, and `chain`. -/
@[ext]
structure MultiplicativeNet where
  /-- Input dimension `p_0`. -/
  inDim : ℕ
  /-- Output dimension `p_L`. -/
  outDim : ℕ
  /-- Underlying chain of multiplicative layers mapping `ℝ^inDim` to `ℝ^outDim`. -/
  chain : MultiplicativeChain inDim outDim

namespace MultiplicativeNet

/-- Single-layer `MultiplicativeNet` wrapping one `MultiplicativeLayer m n`. -/
def single {m n : ℕ} (L : MultiplicativeLayer m n) : MultiplicativeNet := ⟨m, n, .single L⟩

lemma single_def {m n : ℕ} (L : MultiplicativeLayer m n) : single L = ⟨m, n, .single L⟩ := by rfl
@[simp, grind =] lemma inDim_single {m n : ℕ} (L : MultiplicativeLayer m n) :
    (single L).inDim = m := by rfl
@[simp, grind =] lemma outDim_single {m n : ℕ} (L : MultiplicativeLayer m n) :
    (single L).outDim = n := by rfl

/-- Depth `L ≥ 1` of a `MultiplicativeNet`. -/
def length (Φ : MultiplicativeNet) : ℕ := Φ.chain.length

lemma length_def (Φ : MultiplicativeNet) : Φ.length = Φ.chain.length := by rfl
@[simp, grind =] lemma length_mk (m n : ℕ) (c : MultiplicativeChain m n) :
    (MultiplicativeNet.mk m n c).length = c.length := by rfl
@[simp, grind =] lemma length_single {m n : ℕ} (L : MultiplicativeLayer m n) :
    (single L).length = 1 := by rfl

/-- Every `MultiplicativeNet` has depth `1 ≤ Φ.length`. -/
theorem one_le_length (Φ : MultiplicativeNet) : 1 ≤ Φ.length := Φ.chain.one_le_length

/-- Full dimension list `[p_0, p_1, ..., p_L]` of a `MultiplicativeNet`. -/
def dims (Φ : MultiplicativeNet) : List ℕ := Φ.chain.dims
lemma dims_def (Φ : MultiplicativeNet) : Φ.dims = Φ.chain.dims := by rfl

/-- Hidden-layer width list `[p_1, ..., p_{L-1}]` of a `MultiplicativeNet`. -/
def hiddenDim (Φ : MultiplicativeNet) : List ℕ := Φ.chain.hiddenDim

lemma hiddenDim_def (Φ : MultiplicativeNet) : Φ.hiddenDim = Φ.chain.hiddenDim := by rfl
@[simp, grind =] lemma hiddenDim_mk (m n : ℕ) (c : MultiplicativeChain m n) :
    (MultiplicativeNet.mk m n c).hiddenDim = c.hiddenDim := by rfl
@[simp, grind =] lemma hiddenDim_single {m n : ℕ} (L : MultiplicativeLayer m n) :
    (single L).hiddenDim = [] := by rfl

/-- Width `p_i` at layer index `i` of a `MultiplicativeNet`. -/
def dimAt (Φ : MultiplicativeNet) (i : ℕ) : ℕ := Φ.chain.dimAt i

lemma dimAt_def (Φ : MultiplicativeNet) (i : ℕ) : Φ.dimAt i = Φ.chain.dimAt i := by rfl
@[simp, grind =] lemma dimAt_zero (Φ : MultiplicativeNet) : Φ.dimAt 0 = Φ.inDim := by rfl
@[simp, grind =] lemma dimAt_length (Φ : MultiplicativeNet) :
    Φ.dimAt Φ.length = Φ.outDim := Φ.chain.dimAt_length

/-- Hidden-neuron count `G = ∑_{i=1}^{L-1} p_i` of a `MultiplicativeNet`. -/
def neuronCount (Φ : MultiplicativeNet) : ℕ := Φ.hiddenDim.sum

lemma neuronCount_def (Φ : MultiplicativeNet) : Φ.neuronCount = Φ.hiddenDim.sum := by rfl
@[simp, grind =] lemma neuronCount_mk (m n : ℕ) (c : MultiplicativeChain m n) :
    (MultiplicativeNet.mk m n c).neuronCount = c.hiddenDim.sum := by rfl
@[simp, grind =] lemma neuronCount_single {m n : ℕ} (L : MultiplicativeLayer m n) :
    (single L).neuronCount = 0 := by rfl

/-- `Φ.neuronCount` equals `∑ i ∈ Finset.Ico 1 Φ.length, Φ.dimAt i`. -/
theorem neuronCount_eq_sum_dimAt (Φ : MultiplicativeNet) :
    Φ.neuronCount = ∑ i ∈ Finset.Ico 1 Φ.length, Φ.dimAt i := by
  rcases Φ with ⟨m, n, c⟩
  simp only [neuronCount_mk, length_mk, dimAt_def]
  induction c with
  | single _ => simp
  | cons head tail ih =>
    rw [MultiplicativeChain.hiddenDim_cons, List.sum_cons, ih, MultiplicativeChain.length_cons]
    have hpos : 0 < tail.length := tail.one_le_length
    rw [← Finset.sum_Ico_add' (fun i ↦ (MultiplicativeChain.cons head tail).dimAt i)
      0 tail.length 1, ← Finset.add_sum_erase _ _ (Finset.left_mem_Ico.mpr hpos)]
    simp only [MultiplicativeChain.dimAt_cons_succ, MultiplicativeChain.dimAt_zero, zero_add]
    have herase : (Finset.Ico 0 tail.length).erase 0 = Finset.Ico 1 tail.length := by
      ext j; simp only [Finset.mem_erase, Finset.mem_Ico]; omega
    rw [herase]

/-- Vector realization `(Fin Φ.inDim → ℝ) → (Fin Φ.outDim → ℝ)` of a `MultiplicativeNet`. -/
def realize (Φ : MultiplicativeNet) (x : Fin Φ.inDim → ℝ) : Fin Φ.outDim → ℝ := Φ.chain.realize x

lemma realize_def (Φ : MultiplicativeNet) (x : Fin Φ.inDim → ℝ) :
    Φ.realize x = Φ.chain.realize x := by rfl
@[simp, grind =] lemma realize_mk (m n : ℕ) (c : MultiplicativeChain m n) (x : Fin m → ℝ) :
    (MultiplicativeNet.mk m n c).realize x = c.realize x := by rfl

/-- Every `MultiplicativeNet` realizes a continuous map `(Fin Φ.inDim → ℝ) → (Fin Φ.outDim → ℝ)`.
-/
theorem continuous_realize (Φ : MultiplicativeNet) : Continuous Φ.realize :=
  Φ.chain.continuous_realize

/-- Dimension-transported realization `(Fin m → ℝ) → (Fin n → ℝ)` of a `MultiplicativeNet`. -/
def realizeAt (Φ : MultiplicativeNet) {m n : ℕ}
    (hin : Φ.inDim = m) (hout : Φ.outDim = n) (x : Fin m → ℝ) : Fin n → ℝ :=
  castVec hout.symm (Φ.realize (castVec hin x))

lemma realizeAt_def (Φ : MultiplicativeNet) {m n : ℕ}
    (hin : Φ.inDim = m) (hout : Φ.outDim = n) (x : Fin m → ℝ) :
    Φ.realizeAt hin hout x = castVec hout.symm (Φ.realize (castVec hin x)) := by rfl
@[simp, grind =] lemma realizeAt_rfl (Φ : MultiplicativeNet) (x : Fin Φ.inDim → ℝ) :
    Φ.realizeAt rfl rfl x = Φ.realize x := by rfl

/-- Continuity of `Φ.realizeAt hin hout`. -/
theorem continuous_realizeAt (Φ : MultiplicativeNet) {m n : ℕ}
    (hin : Φ.inDim = m) (hout : Φ.outDim = n) : Continuous (Φ.realizeAt hin hout) :=
  (continuous_castVec hout.symm).comp (Φ.continuous_realize.comp (continuous_castVec hin))

/-- Scalar realization `(Fin d → ℝ) → ℝ` of a `MultiplicativeNet` with `Φ.outDim = 1`. -/
def realizeScalar (Φ : MultiplicativeNet) {d : ℕ}
    (hin : Φ.inDim = d) (hout : Φ.outDim = 1) (x : Fin d → ℝ) : ℝ :=
  Φ.realizeAt hin hout x 0

lemma realizeScalar_def (Φ : MultiplicativeNet) {d : ℕ}
    (hin : Φ.inDim = d) (hout : Φ.outDim = 1) (x : Fin d → ℝ) :
    Φ.realizeScalar hin hout x = Φ.realizeAt hin hout x 0 := by rfl

/-- Continuity of `Φ.realizeScalar hin hout` on `Fin d → ℝ`. -/
theorem continuous_realizeScalar (Φ : MultiplicativeNet) {d : ℕ}
    (hin : Φ.inDim = d) (hout : Φ.outDim = 1) : Continuous (Φ.realizeScalar hin hout) :=
  (continuous_apply (0 : Fin 1)).comp (Φ.continuous_realizeAt hin hout)

/-- Scalar realization `EuclideanSpace ℝ (Fin d) → ℝ` of a `MultiplicativeNet` (`outDim = 1`). -/
def realizeEuclid (Φ : MultiplicativeNet) {d : ℕ}
    (hin : Φ.inDim = d) (hout : Φ.outDim = 1) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  Φ.realizeScalar hin hout x.ofLp

lemma realizeEuclid_def (Φ : MultiplicativeNet) {d : ℕ}
    (hin : Φ.inDim = d) (hout : Φ.outDim = 1) (x : EuclideanSpace ℝ (Fin d)) :
    Φ.realizeEuclid hin hout x = Φ.realizeScalar hin hout x.ofLp := by rfl
@[simp, grind =] lemma realizeEuclid_apply (Φ : MultiplicativeNet) {d : ℕ}
    (hin : Φ.inDim = d) (hout : Φ.outDim = 1) (x : EuclideanSpace ℝ (Fin d)) :
    Φ.realizeEuclid hin hout x = Φ.realizeScalar hin hout x.ofLp := by rfl

/-- Continuity of `Φ.realizeEuclid hin hout` on `EuclideanSpace ℝ (Fin d)`. -/
theorem continuous_realizeEuclid (Φ : MultiplicativeNet) {d : ℕ}
    (hin : Φ.inDim = d) (hout : Φ.outDim = 1) : Continuous (Φ.realizeEuclid hin hout) :=
  (Φ.continuous_realizeScalar hin hout).comp (PiLp.continuous_ofLp 2 _)

/-! ### Architectural Operations on Multiplicative Networks -/

/-- Prepend an `AffineLayer d m` before `Φ` (`Φ.inDim = m`). -/
def prependAffine (Φ : MultiplicativeNet) {d m : ℕ} (L₀ : AffineLayer d m) (h : Φ.inDim = m) :
    MultiplicativeNet :=
  ⟨d, Φ.outDim, .cons (MultiplicativeLayer.ofAffine (L₀.cast rfl h.symm)) Φ.chain⟩

lemma prependAffine_def (Φ : MultiplicativeNet) {d m : ℕ} (L₀ : AffineLayer d m)
    (h : Φ.inDim = m) : Φ.prependAffine L₀ h =
      ⟨d, Φ.outDim, .cons (MultiplicativeLayer.ofAffine (L₀.cast rfl h.symm)) Φ.chain⟩ := by rfl
@[simp, grind =] lemma inDim_prependAffine (Φ : MultiplicativeNet) {d m : ℕ}
    (L₀ : AffineLayer d m) (h : Φ.inDim = m) : (Φ.prependAffine L₀ h).inDim = d := by rfl
@[simp, grind =] lemma outDim_prependAffine (Φ : MultiplicativeNet) {d m : ℕ}
    (L₀ : AffineLayer d m) (h : Φ.inDim = m) : (Φ.prependAffine L₀ h).outDim = Φ.outDim := by rfl
@[simp, grind =] lemma length_prependAffine (Φ : MultiplicativeNet) {d m : ℕ}
    (L₀ : AffineLayer d m) (h : Φ.inDim = m) :
    (Φ.prependAffine L₀ h).length = Φ.length + 1 := by rfl
@[simp, grind =] lemma neuronCount_prependAffine (Φ : MultiplicativeNet) {d m : ℕ}
    (L₀ : AffineLayer d m) (h : Φ.inDim = m) :
    (Φ.prependAffine L₀ h).neuronCount = m + Φ.neuronCount := by subst h; exact List.sum_cons

@[simp, grind =]
lemma realizeScalar_prependAffine (Φ : MultiplicativeNet) {d m : ℕ} (L₀ : AffineLayer d m)
    (h : Φ.inDim = m) {hin : (Φ.prependAffine L₀ h).inDim = d}
    {hout : (Φ.prependAffine L₀ h).outDim = 1} (houtΦ : Φ.outDim = 1) (x : Fin d → ℝ) :
    (Φ.prependAffine L₀ h).realizeScalar hin hout x = Φ.realizeScalar h houtΦ (L₀.eval x) := by
  dsimp only [prependAffine] at hin hout ⊢
  subst h; simp [realizeScalar, realizeAt, realize]

/-- Append a final `MultiplicativeLayer Φ.outDim n` after `Φ`. -/
def appendLayer (Φ : MultiplicativeNet) {n : ℕ} (last : MultiplicativeLayer Φ.outDim n) :
    MultiplicativeNet := ⟨Φ.inDim, n, Φ.chain.snoc last⟩

lemma appendLayer_def (Φ : MultiplicativeNet) {n : ℕ} (last : MultiplicativeLayer Φ.outDim n) :
    Φ.appendLayer last = ⟨Φ.inDim, n, Φ.chain.snoc last⟩ := by rfl
@[simp, grind =] lemma inDim_appendLayer (Φ : MultiplicativeNet) {n : ℕ}
    (last : MultiplicativeLayer Φ.outDim n) : (Φ.appendLayer last).inDim = Φ.inDim := by rfl
@[simp, grind =] lemma outDim_appendLayer (Φ : MultiplicativeNet) {n : ℕ}
    (last : MultiplicativeLayer Φ.outDim n) : (Φ.appendLayer last).outDim = n := by rfl
@[simp, grind =] lemma length_appendLayer (Φ : MultiplicativeNet) {n : ℕ}
    (last : MultiplicativeLayer Φ.outDim n) :
    (Φ.appendLayer last).length = Φ.length + 1 := Φ.chain.length_snoc last
@[simp, grind =] lemma neuronCount_appendLayer (Φ : MultiplicativeNet) {n : ℕ}
    (last : MultiplicativeLayer Φ.outDim n) :
    (Φ.appendLayer last).neuronCount = Φ.neuronCount + Φ.outDim := by
  simp [appendLayer, neuronCount, hiddenDim]

/-- Pad the depth of a `MultiplicativeNet` by `s` trailing identity layers of width `Φ.outDim`. -/
def extendDepth (Φ : MultiplicativeNet) : ℕ → MultiplicativeNet
  | 0 => Φ
  | s + 1 => (Φ.extendDepth s).appendLayer (MultiplicativeLayer.idLayer (Φ.extendDepth s).outDim)

@[simp, grind =] lemma extendDepth_zero (Φ : MultiplicativeNet) : Φ.extendDepth 0 = Φ := by rfl
lemma extendDepth_succ (Φ : MultiplicativeNet) (s : ℕ) :
    Φ.extendDepth (s + 1) =
      (Φ.extendDepth s).appendLayer (MultiplicativeLayer.idLayer (Φ.extendDepth s).outDim) := by
  rfl
@[simp, grind =] lemma inDim_extendDepth (Φ : MultiplicativeNet) (s : ℕ) :
    (Φ.extendDepth s).inDim = Φ.inDim := by induction s with | zero => rfl | succ _ ih => exact ih
@[simp, grind =] lemma outDim_extendDepth (Φ : MultiplicativeNet) (s : ℕ) :
    (Φ.extendDepth s).outDim = Φ.outDim := by
  induction s with | zero => rfl | succ _ ih => exact ih
@[simp, grind =] lemma length_extendDepth (Φ : MultiplicativeNet) (s : ℕ) :
    (Φ.extendDepth s).length = Φ.length + s := by
  induction s with | zero => simp | succ _ ih => simp [extendDepth, ih, Nat.add_assoc]
@[simp, grind =] lemma neuronCount_extendDepth (Φ : MultiplicativeNet) (s : ℕ) :
    (Φ.extendDepth s).neuronCount = Φ.neuronCount + s * Φ.outDim := by
  induction s with
  | zero => simp
  | succ _ ih => simp only [extendDepth, neuronCount_appendLayer, outDim_extendDepth, ih]; ring

@[simp, grind =]
lemma realize_extendDepth (Φ : MultiplicativeNet) (s : ℕ) {d n : ℕ}
    (hin : (Φ.extendDepth s).inDim = d) (hout : (Φ.extendDepth s).outDim = n)
    (hinΦ : Φ.inDim = d) (houtΦ : Φ.outDim = n) (x : Fin d → ℝ) :
    (Φ.extendDepth s).realizeAt hin hout x = Φ.realizeAt hinΦ houtΦ x := by
  induction s with
  | zero => dsimp only [extendDepth] at hin hout ⊢
  | succ s ih =>
    have hin_s : (Φ.extendDepth s).inDim = d := (inDim_extendDepth Φ s).trans hinΦ
    have hout_s : (Φ.extendDepth s).outDim = n := (outDim_extendDepth Φ s).trans houtΦ
    refine Eq.trans ?_ (ih hin_s hout_s)
    dsimp only [extendDepth, appendLayer] at hin hout ⊢
    ext j; simp [realizeAt, realize]

@[simp, grind =]
lemma realizeScalar_extendDepth (Φ : MultiplicativeNet) (s : ℕ) {d : ℕ}
    {hin : (Φ.extendDepth s).inDim = d} {hout : (Φ.extendDepth s).outDim = 1}
    (hinΦ : Φ.inDim = d) (houtΦ : Φ.outDim = 1) (x : Fin d → ℝ) :
    (Φ.extendDepth s).realizeScalar hin hout x = Φ.realizeScalar hinΦ houtΦ x := by
  simp [realizeScalar_def, realize_extendDepth Φ s hin hout hinΦ houtΦ x]

/-! #### Synchronous Parallelization and Linear Combination -/

private def layerAtChain : {m n : ℕ} → (c : MultiplicativeChain m n) → (j : ℕ) →
    MultiplicativeLayer (c.dimAt j) (c.dimAt (j + 1))
  | _, _, .single L, 0 => L
  | _, _, .single _, _ + 1 => ⟨0, 0, fun _ ↦ none, 0⟩
  | _, _, .cons head _, 0 => head
  | _, _, .cons _ tail, j + 1 => layerAtChain tail j

private def evalPrefixChain : {m n : ℕ} → (c : MultiplicativeChain m n) → (x : Fin m → ℝ) →
    (i : ℕ) → Fin (c.dimAt i) → ℝ
  | _, _, _, x, 0 => x
  | _, _, c, x, i + 1 => (layerAtChain c i).eval (evalPrefixChain c x i)

private lemma evalPrefixChain_cons_succ {m k n : ℕ} (head : MultiplicativeLayer m k)
    (tail : MultiplicativeChain k n) (x : Fin m → ℝ) (i : ℕ) :
    evalPrefixChain (.cons head tail) x (i + 1) = evalPrefixChain tail (head.eval x) i := by
  induction i with
  | zero => rfl
  | succ i' ih =>
    change (layerAtChain tail i').eval (evalPrefixChain (.cons head tail) x (i' + 1)) = _
    rw [ih]; rfl

private lemma evalPrefixChain_length {m n : ℕ} (c : MultiplicativeChain m n) (x : Fin m → ℝ) :
    evalPrefixChain c x c.length = castVec c.dimAt_length (c.realize x) := by
  induction c with
  | single _ => rfl
  | cons head tail ih =>
    exact (evalPrefixChain_cons_succ head tail x tail.length).trans (by rw [ih]; ext; rfl)

private lemma evalPrefixChain_eq_realizeScalar (Φ : MultiplicativeNet) {s d : ℕ}
    (hs : s = Φ.chain.length) (hin₀ : Φ.chain.dimAt 0 = d) (hin : Φ.inDim = d)
    (hout : Φ.outDim = 1) (x : Fin d → ℝ) (i₀ : Fin (Φ.chain.dimAt s)) :
    evalPrefixChain Φ.chain (castVec hin₀ x) s i₀ = Φ.realizeScalar hin hout x := by
  subst hs; rw [evalPrefixChain_length, castVec_apply]
  have hlt : i₀.val < 1 := i₀.isLt.trans_eq (Φ.chain.dimAt_length.trans hout)
  have hi : i₀.cast Φ.chain.dimAt_length = (0 : Fin 1).cast hout.symm :=
    Fin.ext (by simp; omega)
  rw [hi]; rfl

private def fanoutLayer {k d : ℕ} {outDim : Fin k → ℕ}
    (M₀ : (j : Fin k) → MultiplicativeLayer d (outDim j)) :
    MultiplicativeLayer d (∑ j : Fin k, outDim j) where
  weight := Matrix.of fun idx r ↦ (M₀ (finSigmaFinEquiv.symm idx).1).weight
    (finSigmaFinEquiv.symm idx).2 r
  mulCoeff := sigmaConcatVec (fun j ↦ (M₀ j).mulCoeff)
  mulPair idx := (M₀ (finSigmaFinEquiv.symm idx).1).mulPair (finSigmaFinEquiv.symm idx).2
  bias := sigmaConcatVec (fun j ↦ (M₀ j).bias)

private lemma eval_fanoutLayer {k d : ℕ} {outDim : Fin k → ℕ}
    (M₀ : (j : Fin k) → MultiplicativeLayer d (outDim j)) (x : Fin d → ℝ) :
    (fanoutLayer M₀).eval x = sigmaConcatVec (fun j ↦ (M₀ j).eval x) := by
  ext idx; obtain ⟨⟨j, i⟩, rfl⟩ := finSigmaFinEquiv.surjective idx
  rw [sigmaConcatVec_apply, MultiplicativeLayer.eval_apply]
  dsimp [MultiplicativeLayer.quadTerm, fanoutLayer, Matrix.mulVec, dotProduct]
  rw [Equiv.symm_apply_apply, sigmaConcatVec_apply, sigmaConcatVec_apply]; rfl

private def parallelizeLayer {k : ℕ} {inDim outDim : Fin k → ℕ}
    (M : (j : Fin k) → MultiplicativeLayer (inDim j) (outDim j)) :
    MultiplicativeLayer (∑ j : Fin k, inDim j) (∑ j : Fin k, outDim j) where
  weight := sigmaBlockDiagMatrix (fun j ↦ (M j).weight)
  mulCoeff := sigmaConcatVec (fun j ↦ (M j).mulCoeff)
  mulPair idx :=
    let p := finSigmaFinEquiv.symm idx
    ((M p.1).mulPair p.2).map fun ⟨i₁, i₂⟩ ↦
      (finSigmaFinEquiv ⟨p.1, i₁⟩, finSigmaFinEquiv ⟨p.1, i₂⟩)
  bias := sigmaConcatVec (fun j ↦ (M j).bias)

private lemma eval_parallelizeLayer {k : ℕ} {inDim outDim : Fin k → ℕ}
    (M : (j : Fin k) → MultiplicativeLayer (inDim j) (outDim j))
    (v : (j : Fin k) → Fin (inDim j) → ℝ) :
    (parallelizeLayer M).eval (sigmaConcatVec v) =
      sigmaConcatVec (fun j ↦ (M j).eval (v j)) := by
  have hmul := mulVec_sigmaBlockDiagMatrix (fun j ↦ (M j).weight) v
  ext idx; obtain ⟨⟨j, i⟩, rfl⟩ := finSigmaFinEquiv.surjective idx
  rw [sigmaConcatVec_apply, MultiplicativeLayer.eval_apply]
  dsimp only [parallelizeLayer]
  rw [congrFun hmul (finSigmaFinEquiv ⟨j, i⟩), sigmaConcatVec_apply, sigmaConcatVec_apply,
    MultiplicativeLayer.eval_apply]
  congr 2; dsimp [MultiplicativeLayer.quadTerm]
  rw [Equiv.symm_apply_apply, sigmaConcatVec_apply]
  cases (M j).mulPair i with
  | none => rfl
  | some p => dsimp [Option.map]; rw [sigmaConcatVec_apply, sigmaConcatVec_apply]

private def parallelPrefixChain {k : ℕ} (d : ℕ) (Φ : Fin k → MultiplicativeNet)
    (hin : ∀ j, (Φ j).inDim = d) :
    (m : ℕ) → MultiplicativeChain d (∑ j : Fin k, (Φ j).chain.dimAt (m + 1))
  | 0 => .single (fanoutLayer fun j ↦
      (layerAtChain (Φ j).chain 0).cast
        ((MultiplicativeChain.dimAt_zero (Φ j).chain).trans (hin j)) rfl)
  | m + 1 => (parallelPrefixChain d Φ hin m).snoc
      (parallelizeLayer fun j ↦ layerAtChain (Φ j).chain (m + 1))

private lemma length_parallelPrefixChain {k : ℕ} (d : ℕ) (Φ : Fin k → MultiplicativeNet)
    (hin : ∀ j, (Φ j).inDim = d) (m : ℕ) :
    (parallelPrefixChain d Φ hin m).length = m + 1 := by
  induction m with | zero => rfl | succ _ ih => simp [parallelPrefixChain, ih]

private lemma sum_hiddenDim_parallelPrefixChain {k : ℕ} (d : ℕ) (Φ : Fin k → MultiplicativeNet)
    (hin : ∀ j, (Φ j).inDim = d) (m : ℕ) :
    (parallelPrefixChain d Φ hin m).hiddenDim.sum =
      ∑ s ∈ Finset.Ico 1 (m + 1), ∑ j : Fin k, (Φ j).chain.dimAt s := by
  induction m with
  | zero => simp [parallelPrefixChain]
  | succ m ih =>
    simp [parallelPrefixChain, ih, Finset.sum_Ico_succ_top (by omega : 1 ≤ m + 1)]

private lemma realize_parallelPrefixChain {k : ℕ} (d : ℕ) (Φ : Fin k → MultiplicativeNet)
    (hin : ∀ j, (Φ j).inDim = d) (x : Fin d → ℝ) (m : ℕ) :
    (parallelPrefixChain d Φ hin m).realize x =
      sigmaConcatVec fun j ↦
        evalPrefixChain (Φ j).chain
          (castVec ((MultiplicativeChain.dimAt_zero (Φ j).chain).trans (hin j)) x) (m + 1) := by
  induction m with
  | zero =>
    change (fanoutLayer _).eval x = _
    rw [eval_fanoutLayer]
    ext idx; obtain ⟨⟨j, i⟩, rfl⟩ := finSigmaFinEquiv.surjective idx
    rw [sigmaConcatVec_apply, sigmaConcatVec_apply, MultiplicativeLayer.eval_cast, castVec_rfl]
    rfl
  | succ m ih =>
    rw [parallelPrefixChain, MultiplicativeChain.realize_snoc, ih, eval_parallelizeLayer]; rfl

private def sigmaWeightedSumLayer {k : ℕ} {outDim : Fin k → ℕ} (c : Fin k → ℝ) :
    MultiplicativeLayer (∑ j : Fin k, outDim j) 1 :=
  MultiplicativeLayer.ofAffine
    { weight := Matrix.of fun _ idx ↦ c (finSigmaFinEquiv.symm idx).1, bias := 0 }

private lemma eval_sigmaWeightedSumLayer {k : ℕ} {outDim : Fin k → ℕ} (c : Fin k → ℝ)
    (hout : ∀ j, outDim j = 1) (v : (j : Fin k) → Fin (outDim j) → ℝ) :
    (sigmaWeightedSumLayer c).eval (sigmaConcatVec v) 0 =
      ∑ j : Fin k, c j * v j ⟨0, by rw [hout j]; exact Nat.zero_lt_one⟩ := by
  simp only [sigmaWeightedSumLayer, MultiplicativeLayer.eval_ofAffine, AffineLayer.eval_apply,
    Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply, add_zero]
  rw [← Equiv.sum_comp finSigmaFinEquiv, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  let i₀ : Fin (outDim j) := ⟨0, by rw [hout j]; exact Nat.zero_lt_one⟩
  rw [Finset.sum_eq_single i₀]
  · rw [Equiv.symm_apply_apply, sigmaConcatVec_apply]
  · intro i _ hne; exact absurd (Fin.ext (by have := i.isLt; have := hout j; omega)) hne
  · intro hmem; exact (hmem (Finset.mem_univ i₀)).elim

/-- Synchronous parallel linear combination `x ↦ ∑ j : Fin k, c j * Φ_j(x)` of `k` equal-depth
scalar `MultiplicativeNet`s sharing input dimension `d` and depth `L ≥ 1`, realized with depth
`L + 1` and `(∑ j, (Φ j).neuronCount) + k` hidden neurons. -/
def linearCombSameLength {k : ℕ} (L d : ℕ) (c : Fin k → ℝ) (Φ : Fin k → MultiplicativeNet)
    (_hL_pos : 1 ≤ L) (hin : ∀ j, (Φ j).inDim = d) : MultiplicativeNet :=
  ⟨d, 1, (parallelPrefixChain d Φ hin (L - 1)).snoc (sigmaWeightedSumLayer c)⟩

@[simp, grind =] lemma inDim_linearCombSameLength {k : ℕ} (L d : ℕ) (c : Fin k → ℝ)
    (Φ : Fin k → MultiplicativeNet) (hL_pos : 1 ≤ L) (hin : ∀ j, (Φ j).inDim = d) :
    (linearCombSameLength L d c Φ hL_pos hin).inDim = d := by rfl
@[simp, grind =] lemma outDim_linearCombSameLength {k : ℕ} (L d : ℕ) (c : Fin k → ℝ)
    (Φ : Fin k → MultiplicativeNet) (hL_pos : 1 ≤ L) (hin : ∀ j, (Φ j).inDim = d) :
    (linearCombSameLength L d c Φ hL_pos hin).outDim = 1 := by rfl

/-- Depth of `linearCombSameLength` equals `L + 1`. -/
@[simp, grind =]
theorem length_linearCombSameLength {k : ℕ} (L d : ℕ) (c : Fin k → ℝ)
    (Φ : Fin k → MultiplicativeNet) (hL_pos : 1 ≤ L) (hin : ∀ j, (Φ j).inDim = d) :
    (linearCombSameLength L d c Φ hL_pos hin).length = L + 1 := by
  simp only [linearCombSameLength, length_mk, MultiplicativeChain.length_snoc,
    length_parallelPrefixChain]; omega

/-- Hidden-neuron count of `linearCombSameLength` equals `(∑ j, (Φ j).neuronCount) + k` when
each `Φ j` has depth `L` and scalar output `outDim = 1`. -/
theorem neuronCount_linearCombSameLength {k : ℕ} (L d : ℕ) (c : Fin k → ℝ)
    (Φ : Fin k → MultiplicativeNet) (hL_pos : 1 ≤ L) (hL : ∀ j, (Φ j).length = L)
    (hin : ∀ j, (Φ j).inDim = d) (hout : ∀ j, (Φ j).outDim = 1) :
    (linearCombSameLength L d c Φ hL_pos hin).neuronCount =
      (∑ j : Fin k, (Φ j).neuronCount) + k := by
  have hLm : L - 1 + 1 = L := by omega
  have hdimL : ∀ j, (Φ j).chain.dimAt L = 1 := fun j ↦ by
    rw [← dimAt_def, ← hL j, dimAt_length, hout j]
  simp only [linearCombSameLength, neuronCount_mk, MultiplicativeChain.hiddenDim_snoc,
    List.sum_append, sum_hiddenDim_parallelPrefixChain, List.sum_cons, List.sum_nil, add_zero,
    hLm, hdimL, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
  congr 1; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [neuronCount_eq_sum_dimAt, hL j]; rfl

/-- Scalar realization of `linearCombSameLength`: evaluates `∑ j : Fin k, c j * Φ_j(x)`. -/
@[simp, grind =]
theorem realizeScalar_linearCombSameLength {k : ℕ} (L d : ℕ) (c : Fin k → ℝ)
    (Φ : Fin k → MultiplicativeNet) (hL_pos : 1 ≤ L) (hL : ∀ j, (Φ j).length = L)
    (hin : ∀ j, (Φ j).inDim = d) (hout : ∀ j, (Φ j).outDim = 1)
    {hin_res : (linearCombSameLength L d c Φ hL_pos hin).inDim = d}
    {hout_res : (linearCombSameLength L d c Φ hL_pos hin).outDim = 1} (x : Fin d → ℝ) :
    (linearCombSameLength L d c Φ hL_pos hin).realizeScalar hin_res hout_res x =
      ∑ j : Fin k, c j * (Φ j).realizeScalar (hin j) (hout j) x := by
  dsimp only [linearCombSameLength] at hin_res hout_res ⊢
  have hin' : hin_res = rfl := Subsingleton.elim _ _
  have hout' : hout_res = rfl := Subsingleton.elim _ _
  subst hin'; subst hout'
  have hlen_eq : ∀ j, L - 1 + 1 = (Φ j).chain.length := fun j ↦ by
    have := (length_def (Φ j)).symm.trans (hL j); omega
  have hdim : ∀ j, (Φ j).chain.dimAt (L - 1 + 1) = 1 := fun j ↦ by
    rw [hlen_eq j, MultiplicativeChain.dimAt_length, hout j]
  change ((parallelPrefixChain d Φ hin (L - 1)).snoc (sigmaWeightedSumLayer c)).realize x 0 = _
  rw [MultiplicativeChain.realize_snoc, realize_parallelPrefixChain,
    eval_sigmaWeightedSumLayer c hdim]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [evalPrefixChain_eq_realizeScalar (Φ j) (hlen_eq j) _ (hin j) (hout j) x]

/-- Parallel linear combination of `k` scalar `MultiplicativeNet`s of bounded depth `≤ L`
(`1 ≤ L`), padding shorter branches via `extendDepth`. -/
def linearCombBoundedLength {k : ℕ} (L d : ℕ) (c : Fin k → ℝ) (Φ : Fin k → MultiplicativeNet)
    (hL_pos : 1 ≤ L) (hin : ∀ j, (Φ j).inDim = d) : MultiplicativeNet :=
  linearCombSameLength L d c (fun j ↦ (Φ j).extendDepth (L - (Φ j).length)) hL_pos
    (fun j ↦ (inDim_extendDepth (Φ j) _).trans (hin j))

@[simp, grind =] lemma inDim_linearCombBoundedLength {k : ℕ} (L d : ℕ) (c : Fin k → ℝ)
    (Φ : Fin k → MultiplicativeNet) (hL_pos : 1 ≤ L) (hin : ∀ j, (Φ j).inDim = d) :
    (linearCombBoundedLength L d c Φ hL_pos hin).inDim = d := by rfl
@[simp, grind =] lemma outDim_linearCombBoundedLength {k : ℕ} (L d : ℕ) (c : Fin k → ℝ)
    (Φ : Fin k → MultiplicativeNet) (hL_pos : 1 ≤ L) (hin : ∀ j, (Φ j).inDim = d) :
    (linearCombBoundedLength L d c Φ hL_pos hin).outDim = 1 := by rfl
@[simp, grind =] lemma length_linearCombBoundedLength {k : ℕ} (L d : ℕ) (c : Fin k → ℝ)
    (Φ : Fin k → MultiplicativeNet) (hL_pos : 1 ≤ L) (hin : ∀ j, (Φ j).inDim = d) :
    (linearCombBoundedLength L d c Φ hL_pos hin).length = L + 1 :=
  length_linearCombSameLength L d c _ hL_pos _

/-- Hidden-neuron bound for `linearCombBoundedLength`: at most
`(∑ j, ((Φ j).neuronCount + L)) + k`. -/
theorem neuronCount_linearCombBoundedLength_le {k : ℕ} (L d : ℕ) (c : Fin k → ℝ)
    (Φ : Fin k → MultiplicativeNet) (hL_pos : 1 ≤ L) (hL : ∀ j, (Φ j).length ≤ L)
    (hin : ∀ j, (Φ j).inDim = d) (hout : ∀ j, (Φ j).outDim = 1) :
    (linearCombBoundedLength L d c Φ hL_pos hin).neuronCount ≤
      (∑ j : Fin k, ((Φ j).neuronCount + L)) + k := by
  rw [linearCombBoundedLength, neuronCount_linearCombSameLength L d c _ hL_pos
    (fun j ↦ by rw [length_extendDepth]; have := hL j; omega)
    (fun j ↦ (inDim_extendDepth (Φ j) _).trans (hin j))
    (fun j ↦ (outDim_extendDepth (Φ j) _).trans (hout j))]
  refine Nat.add_le_add_right (Finset.sum_le_sum fun j _ ↦ ?_) k
  rw [neuronCount_extendDepth, hout j, Nat.mul_one]; omega

/-- Scalar realization of `linearCombBoundedLength`. -/
@[simp, grind =]
theorem realizeScalar_linearCombBoundedLength {k : ℕ} (L d : ℕ) (c : Fin k → ℝ)
    (Φ : Fin k → MultiplicativeNet) (hL_pos : 1 ≤ L) (hL : ∀ j, (Φ j).length ≤ L)
    (hin : ∀ j, (Φ j).inDim = d) (hout : ∀ j, (Φ j).outDim = 1)
    {hin_res : (linearCombBoundedLength L d c Φ hL_pos hin).inDim = d}
    {hout_res : (linearCombBoundedLength L d c Φ hL_pos hin).outDim = 1}
    (x : Fin d → ℝ) :
    (linearCombBoundedLength L d c Φ hL_pos hin).realizeScalar hin_res hout_res x =
      ∑ j : Fin k, c j * (Φ j).realizeScalar (hin j) (hout j) x := by
  dsimp only [linearCombBoundedLength] at hin_res hout_res ⊢
  rw [realizeScalar_linearCombSameLength L d c _ hL_pos
    (fun j ↦ by rw [length_extendDepth]; have := hL j; omega)
    (fun j ↦ (inDim_extendDepth (Φ j) _).trans (hin j))
    (fun j ↦ (outDim_extendDepth (Φ j) _).trans (hout j))]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [realizeScalar_extendDepth (Φ j) _ (hin j) (hout j)]

/-- Euclidean realization of `linearCombBoundedLength`. -/
theorem realizeEuclid_linearCombBoundedLength {k : ℕ} (L d : ℕ) (c : Fin k → ℝ)
    (Φ : Fin k → MultiplicativeNet) (hL_pos : 1 ≤ L) (hL : ∀ j, (Φ j).length ≤ L)
    (hin : ∀ j, (Φ j).inDim = d) (hout : ∀ j, (Φ j).outDim = 1)
    {hin_res : (linearCombBoundedLength L d c Φ hL_pos hin).inDim = d}
    {hout_res : (linearCombBoundedLength L d c Φ hL_pos hin).outDim = 1}
    (x : EuclideanSpace ℝ (Fin d)) :
    (linearCombBoundedLength L d c Φ hL_pos hin).realizeEuclid hin_res hout_res x =
      ∑ j : Fin k, c j * (Φ j).realizeEuclid (hin j) (hout j) x := by
  simp [realizeScalar_linearCombBoundedLength L d c Φ hL_pos hL hin hout x.ofLp]

end MultiplicativeNet

/-- Affine layer `ℝ^d → ℝ^3` replicating `⟪ω, x⟫_ℝ` across all three coordinates. -/
def diagDotAffineLayer {d : ℕ} (ω : EuclideanSpace ℝ (Fin d)) : AffineLayer d 3 where
  weight := Matrix.of fun _ r ↦ ω.ofLp r
  bias := 0

lemma diagDotAffineLayer_def {d : ℕ} (ω : EuclideanSpace ℝ (Fin d)) :
    diagDotAffineLayer ω = { weight := Matrix.of fun _ r ↦ ω.ofLp r, bias := 0 } := by rfl

@[simp, grind =]
theorem eval_diagDotAffineLayer {d : ℕ} (ω x : EuclideanSpace ℝ (Fin d)) :
    (diagDotAffineLayer ω).eval x.ofLp = ![inner ℝ ω x, inner ℝ ω x, inner ℝ ω x] := by
  ext i
  have hinner : (∑ r : Fin d, ω.ofLp r * x.ofLp r) = inner ℝ ω x := by
    rw [PiLp.inner_apply]; exact Finset.sum_congr rfl fun r _ ↦ by simp [mul_comm]
  fin_cases i <;> simp [diagDotAffineLayer, Matrix.mulVec, dotProduct, hinner]

/-- Euclidean realization of `Φ.prependAffine (diagDotAffineLayer ω) hin` evaluates `Φ` along the
replicated inner-product diagonal `(⟪ω, x⟫_ℝ, ⟪ω, x⟫_ℝ, ⟪ω, x⟫_ℝ)`. -/
theorem realizeEuclid_prependAffine_diagDot (Φ : MultiplicativeNet) {d : ℕ}
    (ω : EuclideanSpace ℝ (Fin d)) (hin : Φ.inDim = 3) (hout : Φ.outDim = 1)
    {hin' : (Φ.prependAffine (diagDotAffineLayer ω) hin).inDim = d}
    {hout' : (Φ.prependAffine (diagDotAffineLayer ω) hin).outDim = 1}
    (x : EuclideanSpace ℝ (Fin d)) :
    (Φ.prependAffine (diagDotAffineLayer ω) hin).realizeEuclid hin' hout' x =
      Φ.realizeScalar hin hout ![inner ℝ ω x, inner ℝ ω x, inner ℝ ω x] := by
  rw [MultiplicativeNet.realizeEuclid_def, MultiplicativeNet.realizeScalar_prependAffine
    Φ (diagDotAffineLayer ω) hin hout x.ofLp, eval_diagDotAffineLayer]

/-! ### Single-Head Self-Attention and Quadratic Query-Key Gates -/

/-- Softmax operator `softmax u j = exp (u j) / ∑ j', exp (u j')` on `Fin N → ℝ`. -/
noncomputable def softmax {N : ℕ} (u : Fin N → ℝ) (j : Fin N) : ℝ :=
  Real.exp (u j) / ∑ j' : Fin N, Real.exp (u j')

lemma softmax_def {N : ℕ} (u : Fin N → ℝ) (j : Fin N) :
    softmax u j = Real.exp (u j) / ∑ j' : Fin N, Real.exp (u j') := by rfl
@[simp, grind =] lemma softmax_apply {N : ℕ} (u : Fin N → ℝ) (j : Fin N) :
    softmax u j = Real.exp (u j) / ∑ j' : Fin N, Real.exp (u j') := by rfl

/-- For `1 ≤ N`, the entries of `softmax u` are nonnegative and sum to `1`. -/
theorem sum_softmax_eq_one {N : ℕ} (hN : 1 ≤ N) (u : Fin N → ℝ) :
    (∀ j, 0 ≤ softmax u j) ∧ (∑ j : Fin N, softmax u j) = 1 := by
  refine ⟨fun j ↦ div_nonneg (Real.exp_nonneg _) (Finset.sum_nonneg fun _ _ ↦ Real.exp_nonneg _),
    ?_⟩
  have hpos : 0 < ∑ j' : Fin N, Real.exp (u j') :=
    Finset.sum_pos (fun j' _ ↦ Real.exp_pos (u j')) ⟨⟨0, hN⟩, Finset.mem_univ _⟩
  simp only [softmax_def, ← Finset.sum_div]; exact div_self (ne_of_gt hpos)

/-- Single-head scaled dot-product self-attention output at token index `e ∈ Fin N`. -/
noncomputable def singleHeadSelfAttention {N d_x d_a : ℕ}
    (W_Q W_K W_V : Matrix (Fin d_a) (Fin d_x) ℝ)
    (tokens : Fin N → Fin d_x → ℝ) (e : Fin N) : Fin d_a → ℝ :=
  let scores : Fin N → ℝ := fun j ↦
    (1 / Real.sqrt d_a) * dotProduct (W_Q.mulVec (tokens e)) (W_K.mulVec (tokens j))
  ∑ j : Fin N, softmax scores j • W_V.mulVec (tokens j)

lemma singleHeadSelfAttention_def {N d_x d_a : ℕ}
    (W_Q W_K W_V : Matrix (Fin d_a) (Fin d_x) ℝ)
    (tokens : Fin N → Fin d_x → ℝ) (e : Fin N) :
    singleHeadSelfAttention W_Q W_K W_V tokens e =
      ∑ j : Fin N, softmax
        (fun j' ↦ (1 / Real.sqrt d_a) *
          dotProduct (W_Q.mulVec (tokens e)) (W_K.mulVec (tokens j')))
        j • W_V.mulVec (tokens j) := by rfl

/-- Depth-2 `MultiplicativeNet` with `2 * d_a` hidden neurons realizing the coordinatewise
query-key product `x ↦ ((W_Q *ᵥ x)_r * (W_K *ᵥ x)_r)_r` on a token `x ∈ ℝ^{d_x}`. -/
def queryKeyHadamardNet {d_x d_a : ℕ} (W_Q W_K : Matrix (Fin d_a) (Fin d_x) ℝ) :
    MultiplicativeNet :=
  let layer₁ : MultiplicativeLayer d_x (d_a + d_a) := MultiplicativeLayer.ofAffine
    { weight := Matrix.of fun idx s ↦ Fin.addCases (fun r ↦ W_Q r s) (fun r ↦ W_K r s) idx
      bias := 0 }
  let layer₂ : MultiplicativeLayer (d_a + d_a) d_a :=
    { weight := 0, mulCoeff := fun _ ↦ 1
      mulPair := fun r ↦ some (Fin.castAdd d_a r, Fin.natAdd d_a r), bias := 0 }
  ⟨d_x, d_a, .cons layer₁ (.single layer₂)⟩

@[simp, grind =] lemma inDim_queryKeyHadamardNet {d_x d_a : ℕ}
    (W_Q W_K : Matrix (Fin d_a) (Fin d_x) ℝ) : (queryKeyHadamardNet W_Q W_K).inDim = d_x := by rfl
@[simp, grind =] lemma outDim_queryKeyHadamardNet {d_x d_a : ℕ}
    (W_Q W_K : Matrix (Fin d_a) (Fin d_x) ℝ) :
    (queryKeyHadamardNet W_Q W_K).outDim = d_a := by rfl
@[simp, grind =] lemma length_queryKeyHadamardNet {d_x d_a : ℕ}
    (W_Q W_K : Matrix (Fin d_a) (Fin d_x) ℝ) : (queryKeyHadamardNet W_Q W_K).length = 2 := by rfl
@[simp, grind =] lemma neuronCount_queryKeyHadamardNet {d_x d_a : ℕ}
    (W_Q W_K : Matrix (Fin d_a) (Fin d_x) ℝ) :
    (queryKeyHadamardNet W_Q W_K).neuronCount = 2 * d_a := by simp [queryKeyHadamardNet]; omega

/-- `queryKeyHadamardNet W_Q W_K` computes `r ↦ (W_Q *ᵥ x) r * (W_K *ᵥ x) r` in depth `2`. -/
@[simp, grind =]
theorem realize_queryKeyHadamardNet {d_x d_a : ℕ} (W_Q W_K : Matrix (Fin d_a) (Fin d_x) ℝ)
    {hin : (queryKeyHadamardNet W_Q W_K).inDim = d_x}
    {hout : (queryKeyHadamardNet W_Q W_K).outDim = d_a} (x : Fin d_x → ℝ) (r : Fin d_a) :
    (queryKeyHadamardNet W_Q W_K).realizeAt hin hout x r =
      (W_Q.mulVec x) r * (W_K.mulVec x) r := by
  dsimp only [queryKeyHadamardNet] at hin hout ⊢
  have hin' : hin = rfl := Subsingleton.elim _ _
  have hout' : hout = rfl := Subsingleton.elim _ _
  subst hin'; subst hout'
  simp only [MultiplicativeNet.realizeAt, MultiplicativeNet.realize, castVec_rfl,
    MultiplicativeChain.realize_cons, MultiplicativeChain.realize_single,
    MultiplicativeLayer.eval_ofAffine, MultiplicativeLayer.eval_apply]
  dsimp only [MultiplicativeLayer.quadTerm]
  simp only [Matrix.zero_mulVec, Pi.zero_apply, zero_add, add_zero, one_mul,
    AffineLayer.eval_apply]
  simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Fin.addCases_left, Fin.addCases_right]

/-- Depth-3 `MultiplicativeNet` summing the coordinatewise query-key products to compute the
attention inner product `x ↦ ⟨W_Q *ᵥ x, W_K *ᵥ x⟩` with `3 * d_a` hidden neurons. -/
def queryKeyInnerNet {d_x d_a : ℕ} (W_Q W_K : Matrix (Fin d_a) (Fin d_x) ℝ) :
    MultiplicativeNet :=
  (queryKeyHadamardNet W_Q W_K).appendLayer
    (MultiplicativeLayer.ofAffine
      { weight := Matrix.of fun (_ : Fin 1) (_ : Fin d_a) ↦ (1 : ℝ), bias := 0 })

@[simp, grind =] lemma inDim_queryKeyInnerNet {d_x d_a : ℕ}
    (W_Q W_K : Matrix (Fin d_a) (Fin d_x) ℝ) : (queryKeyInnerNet W_Q W_K).inDim = d_x := by rfl
@[simp, grind =] lemma outDim_queryKeyInnerNet {d_x d_a : ℕ}
    (W_Q W_K : Matrix (Fin d_a) (Fin d_x) ℝ) : (queryKeyInnerNet W_Q W_K).outDim = 1 := by rfl
@[simp, grind =] lemma length_queryKeyInnerNet {d_x d_a : ℕ}
    (W_Q W_K : Matrix (Fin d_a) (Fin d_x) ℝ) : (queryKeyInnerNet W_Q W_K).length = 3 := by rfl
@[simp, grind =] lemma neuronCount_queryKeyInnerNet {d_x d_a : ℕ}
    (W_Q W_K : Matrix (Fin d_a) (Fin d_x) ℝ) :
    (queryKeyInnerNet W_Q W_K).neuronCount = 3 * d_a := by simp [queryKeyInnerNet]; omega

/-- Exact realization of `x ↦ dotProduct (W_Q.mulVec x) (W_K.mulVec x)` by `queryKeyInnerNet`. -/
theorem inner_query_key_realized_by_multiplicativeNet {d_x d_a : ℕ}
    (W_Q W_K : Matrix (Fin d_a) (Fin d_x) ℝ)
    {hin : (queryKeyInnerNet W_Q W_K).inDim = d_x}
    {hout : (queryKeyInnerNet W_Q W_K).outDim = 1} (x : Fin d_x → ℝ) :
    (queryKeyInnerNet W_Q W_K).realizeScalar hin hout x =
      dotProduct (W_Q.mulVec x) (W_K.mulVec x) := by
  dsimp only [queryKeyInnerNet, MultiplicativeNet.appendLayer] at hin hout ⊢
  have hin' : hin = rfl := Subsingleton.elim _ _
  have hout' : hout = rfl := Subsingleton.elim _ _
  subst hin'; subst hout'
  simp only [MultiplicativeNet.realizeScalar, MultiplicativeNet.realizeAt, castVec_rfl,
    MultiplicativeNet.realize_mk, MultiplicativeChain.realize_snoc,
    MultiplicativeLayer.eval_ofAffine, AffineLayer.eval_apply, Pi.zero_apply, add_zero]
  dsimp only [Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  erw [Matrix.of_apply, one_mul]
  exact realize_queryKeyHadamardNet W_Q W_K (hin := rfl) (hout := rfl) x r

/-! ### Exact Polynomial Realization by Multiplicative Neural Networks -/

/-- Degree-`j` partial sum `p_{n, j}(x) = ∑_{k=0}^j c_k x^k` of a univariate polynomial `p`. -/
noncomputable def polyPartialSum (p : Polynomial ℝ) (j : ℕ) (x : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (j + 1), p.coeff k * x ^ k

lemma polyPartialSum_def (p : Polynomial ℝ) (j : ℕ) (x : ℝ) :
    polyPartialSum p j x = ∑ k ∈ Finset.range (j + 1), p.coeff k * x ^ k := by rfl
@[simp, grind =] lemma polyPartialSum_zero (p : Polynomial ℝ) (x : ℝ) :
    polyPartialSum p 0 x = p.coeff 0 := by simp [polyPartialSum]
@[simp, grind =] lemma polyPartialSum_succ (p : Polynomial ℝ) (j : ℕ) (x : ℝ) :
    polyPartialSum p (j + 1) x = polyPartialSum p j x + p.coeff (j + 1) * x ^ (j + 1) := by
  simp [polyPartialSum, Finset.sum_range_succ]

/-- When `p.natDegree ≤ n`, `polyPartialSum p n x` equals `p.eval x`. -/
theorem polyPartialSum_eq_eval {p : Polynomial ℝ} {n : ℕ} (hp : p.natDegree ≤ n) (x : ℝ) :
    polyPartialSum p n x = p.eval x :=
  (Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hp) x).symm

/-- Three-neuron multiplicative layer mapping `(u, v, w)` to `(u, u * v, w + c * v)`. -/
def polyStepLayer (c : ℝ) : MultiplicativeLayer 3 3 where
  weight := Matrix.of fun j k ↦
    match j, k with | 0, 0 => 1 | 2, 1 => c | 2, 2 => 1 | _, _ => 0
  mulCoeff j := if j = 1 then 1 else 0
  mulPair j := if j = 1 then some (0, 1) else none
  bias := 0

@[simp, grind =]
theorem eval_polyStepLayer (c u v w : ℝ) :
    (polyStepLayer c).eval ![u, v, w] = ![u, u * v, w + c * v] := by
  ext j; fin_cases j <;>
    simp [polyStepLayer, MultiplicativeLayer.eval_apply, MultiplicativeLayer.quadTerm_def,
      Matrix.mulVec, dotProduct, Fin.sum_univ_three, add_comm]

/-- Output readout layer `ℝ^3 → ℝ^1` mapping `(u, v, w)` to `![w + c * v]`. -/
def polyOutLayer (c : ℝ) : MultiplicativeLayer 3 1 where
  weight := Matrix.of fun _ k ↦ match k with | 1 => c | 2 => 1 | _ => 0
  mulCoeff := 0
  mulPair _ := none
  bias := 0

@[simp, grind =]
theorem eval_polyOutLayer (c u v w : ℝ) :
    (polyOutLayer c).eval ![u, v, w] = ![w + c * v] := by
  ext j; fin_cases j
  simp [polyOutLayer, MultiplicativeLayer.eval_apply, MultiplicativeLayer.quadTerm_def,
    Matrix.mulVec, dotProduct, Fin.sum_univ_three, add_comm]

@[simp, grind =]
theorem eval_polyOutLayer_zero (c u v w : ℝ) :
    (polyOutLayer c).eval ![u, v, w] 0 = w + c * v := by simp

/-- Three-neuron intermediate state `(POL_n)_i(z)` after `i` steps of `polyStepLayer`. -/
noncomputable def polyStateVec (p : Polynomial ℝ) : ℕ → (Fin 3 → ℝ) → (Fin 3 → ℝ)
  | 0, z => z
  | i + 1, z => (polyStepLayer (p.coeff (i + 1))).eval (polyStateVec p i z)

@[simp, grind =] lemma polyStateVec_zero (p : Polynomial ℝ) (z : Fin 3 → ℝ) :
    polyStateVec p 0 z = z := by rfl
@[simp, grind =] lemma polyStateVec_succ (p : Polynomial ℝ) (i : ℕ) (z : Fin 3 → ℝ) :
    polyStateVec p (i + 1) z =
      (polyStepLayer (p.coeff (i + 1))).eval (polyStateVec p i z) := by rfl

/-- Three-neuron state invariant: after `i` steps from `(x, x, p.coeff 0)`, the neurons store
`(x, x ^ (i + 1), polyPartialSum p i x)`. -/
theorem polyStateVec_invariant (p : Polynomial ℝ) (i : ℕ) (x : ℝ) :
    polyStateVec p i ![x, x, p.coeff 0] = ![x, x ^ (i + 1), polyPartialSum p i x] := by
  induction i with
  | zero => simp
  | succ i ih => rw [polyStateVec_succ, ih, eval_polyStepLayer, ← pow_succ', polyPartialSum_succ]

private noncomputable def polyChainAux (p : Polynomial ℝ) (start : ℕ) :
    ℕ → MultiplicativeChain 3 1
  | 0 => .single (polyOutLayer (p.coeff start))
  | r + 1 => .cons (polyStepLayer (p.coeff start)) (polyChainAux p (start + 1) r)

private lemma length_polyChainAux (p : Polynomial ℝ) (start r : ℕ) :
    (polyChainAux p start r).length = r + 1 := by
  induction r generalizing start with | zero => rfl | succ _ ih => simp [polyChainAux, ih]

private lemma sum_hiddenDim_polyChainAux (p : Polynomial ℝ) (start r : ℕ) :
    (polyChainAux p start r).hiddenDim.sum = 3 * r := by
  induction r generalizing start with
  | zero => simp [polyChainAux]
  | succ _ ih =>
    simp only [polyChainAux, MultiplicativeChain.hiddenDim_cons, List.sum_cons, ih]; omega

private lemma realize_polyChainAux (p : Polynomial ℝ) (start r : ℕ) (x acc : ℝ) :
    (polyChainAux p start r).realize ![x, x ^ start, acc] 0 =
      acc + ∑ k ∈ Finset.Ico start (start + r + 1), p.coeff k * x ^ k := by
  induction r generalizing start acc with
  | zero => simp [polyChainAux]
  | succ r ih =>
    simp only [polyChainAux, MultiplicativeChain.realize_cons, eval_polyStepLayer, ← pow_succ']
    rw [ih (start + 1) (acc + p.coeff start * x ^ start)]
    have hmem : start ∈ Finset.Ico start (start + (r + 1) + 1) := by simp
    rw [← Finset.add_sum_erase _ _ hmem]
    have herase : (Finset.Ico start (start + (r + 1) + 1)).erase start =
        Finset.Ico (start + 1) (start + 1 + r + 1) := by
      ext k; simp only [Finset.mem_erase, Finset.mem_Ico]; omega
    rw [herase, add_assoc]

/-- Multiplicative neural network `POL_n : ℝ^3 → ℝ^1` realizing degree-`n` polynomials via
`(x, x, c_0) ↦ c_0 + ∑_{k=1}^n p.coeff k * x^k`. -/
noncomputable def polyMultiplicativeNet (n : ℕ) (p : Polynomial ℝ) : MultiplicativeNet :=
  match n with
  | 0 => MultiplicativeNet.single (polyOutLayer 0)
  | m + 1 => ⟨3, 1, polyChainAux p 1 m⟩

@[simp, grind =] lemma inDim_polyMultiplicativeNet (n : ℕ) (p : Polynomial ℝ) :
    (polyMultiplicativeNet n p).inDim = 3 := by cases n <;> rfl
@[simp, grind =] lemma outDim_polyMultiplicativeNet (n : ℕ) (p : Polynomial ℝ) :
    (polyMultiplicativeNet n p).outDim = 1 := by cases n <;> rfl
@[simp, grind =] theorem length_polyMultiplicativeNet (n : ℕ) (p : Polynomial ℝ) :
    (polyMultiplicativeNet n p).length = max 1 n := by
  cases n with
  | zero => rfl
  | succ m =>
    simp only [polyMultiplicativeNet, MultiplicativeNet.length_mk, length_polyChainAux]; omega

theorem length_polyMultiplicativeNet_of_pos {n : ℕ} (hn : 1 ≤ n) (p : Polynomial ℝ) :
    (polyMultiplicativeNet n p).length = n := by
  rw [length_polyMultiplicativeNet, max_eq_right hn]

@[simp, grind =] theorem neuronCount_polyMultiplicativeNet (n : ℕ) (p : Polynomial ℝ) :
    (polyMultiplicativeNet n p).neuronCount = 3 * (n - 1) := by
  cases n with
  | zero => simp [polyMultiplicativeNet]
  | succ m => simp [polyMultiplicativeNet, sum_hiddenDim_polyChainAux]

theorem neuronCount_polyMultiplicativeNet_le (n : ℕ) (p : Polynomial ℝ) :
    (polyMultiplicativeNet n p).neuronCount ≤ 3 * n := by
  rw [neuronCount_polyMultiplicativeNet]; omega

/-- For every `c₀ : ℝ` and `x : ℝ`, `polyMultiplicativeNet n p` evaluates `(x, x, c₀)` to
`c₀ + ∑ k ∈ Finset.Ico 1 (n + 1), p.coeff k * x ^ k`. -/
@[simp, grind =]
theorem realizeScalar_polyMultiplicativeNet_const (n : ℕ) (p : Polynomial ℝ)
    {hin : (polyMultiplicativeNet n p).inDim = 3}
    {hout : (polyMultiplicativeNet n p).outDim = 1} (c₀ x : ℝ) :
    (polyMultiplicativeNet n p).realizeScalar hin hout ![x, x, c₀] =
      c₀ + ∑ k ∈ Finset.Ico 1 (n + 1), p.coeff k * x ^ k := by
  cases n with
  | zero =>
    dsimp only [polyMultiplicativeNet, MultiplicativeNet.single] at hin hout ⊢
    simp [MultiplicativeNet.realizeScalar, MultiplicativeNet.realizeAt]
  | succ m =>
    dsimp only [polyMultiplicativeNet] at hin hout ⊢
    have heq : 1 + m + 1 = m + 1 + 1 := by omega
    simpa [MultiplicativeNet.realizeScalar, MultiplicativeNet.realizeAt, pow_one, heq] using
      realize_polyChainAux p 1 m x c₀

/-- At `(x, x, p.coeff 0)`, `polyMultiplicativeNet n p` evaluates to `polyPartialSum p n x`. -/
theorem realizeScalar_polyMultiplicativeNet_partialSum (n : ℕ) (p : Polynomial ℝ)
    {hin : (polyMultiplicativeNet n p).inDim = 3}
    {hout : (polyMultiplicativeNet n p).outDim = 1} (x : ℝ) :
    (polyMultiplicativeNet n p).realizeScalar hin hout ![x, x, p.coeff 0] =
      polyPartialSum p n x := by
  rw [realizeScalar_polyMultiplicativeNet_const, polyPartialSum_def]
  rw [← Finset.add_sum_erase _ _ (by simp : 0 ∈ Finset.range (n + 1))]
  simp only [pow_zero, mul_one]; congr 1
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext k; simp only [Finset.mem_erase, Finset.mem_range, Finset.mem_Ico]; omega

/-- Whenever `p.natDegree ≤ n`, `polyMultiplicativeNet n p` realizes `p.eval x` at
`![x, x, p.coeff 0]`. -/
theorem realizeScalar_polyMultiplicativeNet {n : ℕ} {p : Polynomial ℝ} (hp : p.natDegree ≤ n)
    {hin : (polyMultiplicativeNet n p).inDim = 3}
    {hout : (polyMultiplicativeNet n p).outDim = 1} (x : ℝ) :
    (polyMultiplicativeNet n p).realizeScalar hin hout ![x, x, p.coeff 0] = p.eval x :=
  (realizeScalar_polyMultiplicativeNet_partialSum n p x).trans (polyPartialSum_eq_eval hp x)

/-- Exact polynomial realization by a multiplicative neural network: for every degree bound
`n : ℕ` and polynomial `p : Polynomial ℝ` with `p.natDegree ≤ n`, there exists a
`MultiplicativeNet` `ℝ^3 → ℝ^1` of depth `max 1 n` (`= n` for `1 ≤ n`) and `3 * (n - 1)`
hidden neurons (`≤ 3 * n`) realizing `p.eval x` on `(x, x, p.coeff 0)`. -/
theorem poly_realization (n : ℕ) (p : Polynomial ℝ) (hp : p.natDegree ≤ n) :
    ∃ Φ : MultiplicativeNet,
      Φ.inDim = 3 ∧ Φ.outDim = 1 ∧ Φ.length = max 1 n ∧ Φ.neuronCount = 3 * (n - 1) ∧
      (∀ hin hout (x : ℝ), Φ.realizeScalar hin hout ![x, x, p.coeff 0] = p.eval x) ∧
      (∀ hin hout (c₀ x : ℝ),
        Φ.realizeScalar hin hout ![x, x, c₀] =
          c₀ + ∑ k ∈ Finset.Ico 1 (n + 1), p.coeff k * x ^ k) :=
  ⟨polyMultiplicativeNet n p, inDim_polyMultiplicativeNet n p, outDim_polyMultiplicativeNet n p,
    length_polyMultiplicativeNet n p, neuronCount_polyMultiplicativeNet n p,
    fun _ _ x ↦ realizeScalar_polyMultiplicativeNet hp x,
    fun _ _ c₀ x ↦ realizeScalar_polyMultiplicativeNet_const n p c₀ x⟩

/-- Explicit degree-`2` layer-by-layer trace verifying hidden layer `1` state
`(x, x^2, c_0 + c_1 x)`, second step `(x, x^3, c_0 + c_1 x + c_2 x^2)`, and output
`c_0 + c_1 x + c_2 x^2` with depth `2` and `3` hidden neurons. -/
theorem polyMultiplicativeNet_deg_two_diagram (p : Polynomial ℝ) (x : ℝ) :
    polyStateVec p 1 ![x, x, p.coeff 0] = ![x, x ^ 2, p.coeff 0 + p.coeff 1 * x] ∧
    polyStateVec p 2 ![x, x, p.coeff 0] =
      ![x, x ^ 3, p.coeff 0 + p.coeff 1 * x + p.coeff 2 * x ^ 2] ∧
    (polyMultiplicativeNet 2 p).length = 2 ∧
    (polyMultiplicativeNet 2 p).neuronCount = 3 ∧
    (polyMultiplicativeNet 2 p).realizeScalar
        (inDim_polyMultiplicativeNet 2 p) (outDim_polyMultiplicativeNet 2 p)
        ![x, x, p.coeff 0] =
      p.coeff 0 + p.coeff 1 * x + p.coeff 2 * x ^ 2 := by
  refine ⟨?_, ?_, by simp, by simp, ?_⟩
  · rw [polyStateVec_invariant]; simp [polyPartialSum, Finset.sum_range_succ]
  · rw [polyStateVec_invariant]; simp [polyPartialSum, Finset.sum_range_succ, add_assoc]
  · rw [realizeScalar_polyMultiplicativeNet_partialSum]
    simp [polyPartialSum, Finset.sum_range_succ, add_assoc]

/-- Diagonal-input polynomial `MultiplicativeNet` `ℝ^3 → ℝ^1` storing `p.coeff 0` in the
first-layer bias so that `(x, x, y) ↦ p.eval x` (in particular `(x, x, x) ↦ p.eval x`). -/
noncomputable def polyMultiplicativeNetDiag (n : ℕ) (p : Polynomial ℝ) : MultiplicativeNet :=
  match n with
  | 0 => MultiplicativeNet.single
      ({ weight := 0, mulCoeff := 0, mulPair := fun _ ↦ none
         bias := fun _ ↦ p.coeff 0 } : MultiplicativeLayer 3 1)
  | 1 => MultiplicativeNet.single
      ({ weight := Matrix.of fun (_ : Fin 1) (k : Fin 3) ↦ if k = 1 then p.coeff 1 else 0
         mulCoeff := 0, mulPair := fun _ ↦ none
         bias := fun _ ↦ p.coeff 0 } : MultiplicativeLayer 3 1)
  | m + 2 =>
    let first : MultiplicativeLayer 3 3 :=
      { weight := Matrix.of fun j k ↦
          match j, k with | 0, 0 => 1 | 2, 1 => p.coeff 1 | _, _ => 0
        mulCoeff := fun j ↦ if j = 1 then 1 else 0
        mulPair := fun j ↦ if j = 1 then some (0, 1) else none
        bias := fun j ↦ if j = 2 then p.coeff 0 else 0 }
    ⟨3, 1, .cons first (polyChainAux p 2 m)⟩

@[simp, grind =] lemma inDim_polyMultiplicativeNetDiag (n : ℕ) (p : Polynomial ℝ) :
    (polyMultiplicativeNetDiag n p).inDim = 3 := by match n with | 0 | 1 | _ + 2 => rfl
@[simp, grind =] lemma outDim_polyMultiplicativeNetDiag (n : ℕ) (p : Polynomial ℝ) :
    (polyMultiplicativeNetDiag n p).outDim = 1 := by match n with | 0 | 1 | _ + 2 => rfl
@[simp, grind =] theorem length_polyMultiplicativeNetDiag (n : ℕ) (p : Polynomial ℝ) :
    (polyMultiplicativeNetDiag n p).length = max 1 n := by
  match n with
  | 0 | 1 => rfl
  | m + 2 =>
    simp only [polyMultiplicativeNetDiag, MultiplicativeNet.length_mk,
      MultiplicativeChain.length_cons, length_polyChainAux]; omega

@[simp, grind =] theorem neuronCount_polyMultiplicativeNetDiag (n : ℕ) (p : Polynomial ℝ) :
    (polyMultiplicativeNetDiag n p).neuronCount = 3 * (n - 1) := by
  match n with
  | 0 | 1 => simp [polyMultiplicativeNetDiag]
  | m + 2 =>
    simp only [polyMultiplicativeNetDiag, MultiplicativeNet.neuronCount_mk,
      MultiplicativeChain.hiddenDim_cons, List.sum_cons, sum_hiddenDim_polyChainAux]; omega

theorem neuronCount_polyMultiplicativeNetDiag_le (n : ℕ) (p : Polynomial ℝ) :
    (polyMultiplicativeNetDiag n p).neuronCount ≤ 3 * n := by
  rw [neuronCount_polyMultiplicativeNetDiag]; omega

/-- On any `(x, x, y)` (in particular `(x, x, x)`), `polyMultiplicativeNetDiag n p` evaluates to
`polyPartialSum p n x`. -/
theorem realizeScalar_polyMultiplicativeNetDiag_partialSum (n : ℕ) (p : Polynomial ℝ)
    {hin : (polyMultiplicativeNetDiag n p).inDim = 3}
    {hout : (polyMultiplicativeNetDiag n p).outDim = 1} (x y : ℝ) :
    (polyMultiplicativeNetDiag n p).realizeScalar hin hout ![x, x, y] = polyPartialSum p n x := by
  match n with
  | 0 =>
    dsimp only [polyMultiplicativeNetDiag, MultiplicativeNet.single] at hin hout ⊢
    simp [MultiplicativeNet.realizeScalar, MultiplicativeNet.realizeAt,
      MultiplicativeLayer.eval_apply, MultiplicativeLayer.quadTerm_def]
  | 1 =>
    dsimp only [polyMultiplicativeNetDiag, MultiplicativeNet.single] at hin hout ⊢
    simp [MultiplicativeNet.realizeScalar, MultiplicativeNet.realizeAt,
      MultiplicativeLayer.eval_apply, MultiplicativeLayer.quadTerm_def, Matrix.mulVec, dotProduct,
      polyPartialSum, Finset.sum_range_succ, add_comm]
  | m + 2 =>
    dsimp only [polyMultiplicativeNetDiag] at hin hout ⊢
    have hin' : hin = rfl := Subsingleton.elim _ _
    have hout' : hout = rfl := Subsingleton.elim _ _
    subst hin'; subst hout'
    let first : MultiplicativeLayer 3 3 :=
      { weight := Matrix.of fun j k ↦
          match j, k with | 0, 0 => 1 | 2, 1 => p.coeff 1 | _, _ => 0
        mulCoeff := fun j ↦ if j = 1 then 1 else 0
        mulPair := fun j ↦ if j = 1 then some (0, 1) else none
        bias := fun j ↦ if j = 2 then p.coeff 0 else 0 }
    have hfirst : first.eval ![x, x, y] = ![x, x ^ 2, p.coeff 0 + p.coeff 1 * x] := by
      ext j; fin_cases j <;>
        simp [first, MultiplicativeLayer.eval_apply, MultiplicativeLayer.quadTerm_def,
          Matrix.mulVec, dotProduct, Fin.sum_univ_three, add_comm, sq]
    change (MultiplicativeChain.cons first (polyChainAux p 2 m)).realize ![x, x, y] 0 = _
    rw [MultiplicativeChain.realize_cons, hfirst,
      realize_polyChainAux p 2 m x (p.coeff 0 + p.coeff 1 * x), polyPartialSum_def]
    rw [← Finset.add_sum_erase _ _ (by simp : 0 ∈ Finset.range (m + 2 + 1)),
      ← Finset.add_sum_erase _ _ (by simp : 1 ∈ (Finset.range (m + 2 + 1)).erase 0)]
    simp only [pow_zero, mul_one, pow_one, ← add_assoc]; congr 1
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext k; simp only [Finset.mem_erase, Finset.mem_range, Finset.mem_Ico]; omega

/-- Whenever `p.natDegree ≤ n`, `polyMultiplicativeNetDiag n p` evaluates `(x, x, y)` (in
particular `(x, x, x)`) to `p.eval x`. -/
@[simp, grind =]
theorem realizeScalar_polyMultiplicativeNetDiag {n : ℕ} {p : Polynomial ℝ} (hp : p.natDegree ≤ n)
    {hin : (polyMultiplicativeNetDiag n p).inDim = 3}
    {hout : (polyMultiplicativeNetDiag n p).outDim = 1} (x y : ℝ) :
    (polyMultiplicativeNetDiag n p).realizeScalar hin hout ![x, x, y] = p.eval x :=
  (realizeScalar_polyMultiplicativeNetDiag_partialSum n p x y).trans (polyPartialSum_eq_eval hp x)

end Papers.arxiv_2301_04605
