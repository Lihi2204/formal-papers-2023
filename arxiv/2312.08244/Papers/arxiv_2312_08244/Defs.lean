module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mihailo Stojnic, "Capacity of the treelike
   sign perceptrons neural networks with one hidden layer – RDT based upper bounds",
   arXiv:2312.08244, https://arxiv.org/abs/2312.08244, DOI:
   https://doi.org/10.1109/tit.2026.3732615. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Probability.RandomMatrix.GaussianComparison
public import Mathlib.Basic.Real.ENatENNReal
public import Mathlib.Basic.Real.Sign
public import Mathlib.Probability.ProductMeasure
public import TauCeti.Analysis.SpecialFunctions.Erf.Basic
public import TauCeti.Data.Fin.Tuple.OrderStatistic

import TauCeti.MeasureTheory.Constructions.Pi

/-!
# Treelike Sign-Perceptron Committee Machines and Random Duality Definitions

Architectural, algebraic, and probabilistic definitions for one-hidden-layer treelike committee
machine sign-perceptron neural networks (TCM SPNNs), together with the algebraic saddle-point
characterization of data memorization under standard Lean axioms.

## Main declarations

* `FeedforwardNet`, `evalFeedforward`, `committeeFeedforwardNet`, `committeeOutput`,
  `SphericalTcmWeights`, `tcmWeightMatrix`, `MemorizesData`, `MemorizesAllOnes`.
* `frobeniusNorm`, `signDiscrepancy`, `randomPrimal`, `randomDual`,
  `memorizesAllOnes_iff_randomPrimal_eq_zero`, `lemma_one_not_memorizes_of_randomPrimal_pos`.
* `stdGaussianStream`, `memoryCapacity`, `asymptoticScaledCapacity`, `orderStatSqMoment`,
  `phiOneIntegral`, `rdtCapacityUpperBound`, `rdtCapacityUpperBoundThree`.

## Source correspondence

* `nncapsph2lay.tex` (`arXiv:2312.08244v1`):
  `\label{sec:model}`, `\label{eq:model1}`–`\label{eq:model4}`, `\label{sec:analysis}`,
  `\label{eq:ta1}`–`\label{eq:ta16}`, `\label{lemma:lemma1}`, `\label{lemma:lemma2}`,
  `\label{eq:ta31}`–`\label{eq:ta33}`, `\label{theorem:thm2}`, `\label{eq:34}`–`\label{eq:35}`.
-/

public section

namespace Papers.arxiv_2312_08244

open MeasureTheory ProbabilityTheory
open scoped ENNReal Matrix

/-! ### General feedforward architecture and one-hidden-layer committee machines -/

/-- Multi-layer feedforward neural network across layer widths `dims : Fin (L + 1) → ℕ`. -/
structure FeedforwardNet (L : ℕ) (dims : Fin (L + 1) → ℕ) where
  /-- Connection weight matrices mapping layer `i` to layer `i + 1`. -/
  weights : ∀ i : Fin L, Matrix (Fin (dims i.succ)) (Fin (dims i.castSucc)) ℝ
  /-- Neuron threshold vectors subtracted prior to activation at each transition. -/
  thresholds : ∀ i : Fin L, Fin (dims i.succ) → ℝ
  /-- Layerwise activation maps acting on pre-activation vectors. -/
  activations : ∀ i : Fin L, (Fin (dims i.succ) → ℝ) → Fin (dims i.succ) → ℝ
/-- Forward propagation map iterating `x ↦ f^{(i)}(W^{(i)} x - b^{(i)})` across `L` layers. -/
def evalFeedforward : ∀ {L : ℕ} {dims : Fin (L + 1) → ℕ},
    FeedforwardNet L dims → (Fin (dims 0) → ℝ) → Fin (dims (Fin.last L)) → ℝ
  | 0, _, _, x => x
  | L + 1, dims, net, x => evalFeedforward (L := L) (dims := fun i ↦ dims i.succ)
      ⟨fun i ↦ net.weights i.succ, fun i ↦ net.thresholds i.succ, fun i ↦ net.activations i.succ⟩
      (net.activations 0 (net.weights 0 *ᵥ x - net.thresholds 0))
/-- Zero-transition feedforward evaluation is the identity on the single layer. -/
@[simp] theorem evalFeedforward_zero {dims : Fin 1 → ℕ} (net : FeedforwardNet 0 dims)
    (x : Fin (dims 0) → ℝ) : evalFeedforward net x = x := by rfl
/-- Recursive unfolding of `evalFeedforward` peeling off the initial layer transition. -/
@[simp] theorem evalFeedforward_succ {L : ℕ} {dims : Fin (L + 2) → ℕ}
    (net : FeedforwardNet (L + 1) dims) (x : Fin (dims 0) → ℝ) : evalFeedforward net x =
      evalFeedforward (L := L) (dims := fun i ↦ dims i.succ)
        ⟨fun i ↦ net.weights i.succ, fun i ↦ net.thresholds i.succ,
          fun i ↦ net.activations i.succ⟩
        (net.activations 0 (net.weights 0 *ᵥ x - net.thresholds 0)) := by rfl
/-- Layer dimension profile `![n, n, d, 1]` of a one-hidden-layer committee machine. -/
abbrev committeeArchDims (n d : ℕ) : Fin 4 → ℕ
  | ⟨0, _⟩ => n | ⟨1, _⟩ => n | ⟨2, _⟩ => d | ⟨_ + 3, _⟩ => 1
/-- Explicit vector notation form `![n, n, d, 1]` of `committeeArchDims`. -/
theorem committeeArchDims_def (n d : ℕ) : committeeArchDims n d = ![n, n, d, 1] := by
  ext i; fin_cases i <;> rfl
/-- The output layer width `committeeArchDims n d (Fin.last 3) = 1` is nonzero. -/
instance instNeZeroCommitteeArchDimsLast (n d : ℕ) :
    NeZero (committeeArchDims n d (Fin.last 3)) := ⟨Nat.one_ne_zero⟩
/-- Zero-threshold one-hidden-layer sign-perceptron committee machine with weight matrix `W`. -/
noncomputable def committeeFeedforwardNet (n d : ℕ) (W : Matrix (Fin d) (Fin n) ℝ) :
    FeedforwardNet 3 (committeeArchDims n d) where
  weights
    | ⟨0, _⟩ => (1 : Matrix (Fin n) (Fin n) ℝ)
    | ⟨1, _⟩ => W
    | ⟨2, _⟩ => Matrix.of fun _ _ ↦ 1
  thresholds _ := 0
  activations
    | ⟨0, _⟩ => id
    | ⟨1, _⟩ => fun v j ↦ Real.sign (v j)
    | ⟨2, _⟩ => fun v j ↦ Real.sign (v j)
/-- Closed-form scalar output `sign(∑ j, sign((W *ᵥ x) j))` of a sign-perceptron committee. -/
noncomputable def committeeOutput {n d : ℕ} (W : Matrix (Fin d) (Fin n) ℝ) (x : Fin n → ℝ) : ℝ :=
  Real.sign (∑ j : Fin d, Real.sign ((W *ᵥ x) j))
/-- Unfolding formula for `committeeOutput`. -/
theorem committeeOutput_def {n d : ℕ} (W : Matrix (Fin d) (Fin n) ℝ) (x : Fin n → ℝ) :
    committeeOutput W x = Real.sign (∑ j : Fin d, Real.sign ((W *ᵥ x) j)) := by rfl
/-- Pointwise evaluation of `committeeOutput`. -/
@[simp] theorem committeeOutput_apply {n d : ℕ} (W : Matrix (Fin d) (Fin n) ℝ) (x : Fin n → ℝ) :
    committeeOutput W x = Real.sign (∑ j : Fin d, Real.sign ((W *ᵥ x) j)) := by rfl
/-- Evaluating `committeeFeedforwardNet` at its output node reproduces `committeeOutput`. -/
theorem evalFeedforward_committeeFeedforwardNet (n d : ℕ) (W : Matrix (Fin d) (Fin n) ℝ)
    (x : Fin n → ℝ) :
    evalFeedforward (committeeFeedforwardNet n d W) x 0 = committeeOutput W x := by
  simp [committeeFeedforwardNet, Matrix.mulVec, dotProduct]

/-! ### Treelike receptive-field sparsity, spherical weights, and data memorization -/

/-- Ambient column index `j * δ + u` in `Fin (d * δ)` for coordinate `u` of block `j`. -/
@[expose] def blockIndex {d δ : ℕ} (j : Fin d) (u : Fin δ) : Fin (d * δ) :=
  ⟨j.1 * δ + u.1, (Nat.add_lt_add_left u.2 _).trans_le
    ((Nat.succ_mul j.1 δ).symm ▸ Nat.mul_le_mul_right δ (Nat.succ_le_of_lt j.2))⟩
/-- Explicit `Fin` constructor form of `blockIndex`. -/
theorem blockIndex_def {d δ : ℕ} (j : Fin d) (u : Fin δ) :
    blockIndex j u = ⟨j.1 * δ + u.1, (blockIndex j u).2⟩ := rfl
/-- Underlying natural-number index of `blockIndex`. -/
@[simp] theorem blockIndex_val {d δ : ℕ} (j : Fin d) (u : Fin δ) :
    (blockIndex j u).1 = j.1 * δ + u.1 := rfl
private lemma blockIndex_div {d δ : ℕ} (j : Fin d) (u : Fin δ) :
    (blockIndex j u).1 / δ = j.1 := by
  rw [blockIndex_val, mul_comm j.1 δ, Nat.mul_add_div (Nat.zero_lt_of_lt u.2),
    Nat.div_eq_of_lt u.2, add_zero]
private lemma blockIndex_mod {d δ : ℕ} (j : Fin d) (u : Fin δ) :
    (blockIndex j u).1 % δ = u.1 := by
  rw [blockIndex_val, mul_comm j.1 δ, Nat.mul_add_mod, Nat.mod_eq_of_lt u.2]
/-- Sparsity condition characterizing treelike `d × (d * δ)` hidden weight matrices. -/
def IsTreelikeWeight (d δ : ℕ) (W : Matrix (Fin d) (Fin (d * δ)) ℝ) : Prop :=
  ∀ (j : Fin d) (c : Fin (d * δ)), c.1 / δ ≠ j.1 → W j c = 0
/-- Unfolding definition of `IsTreelikeWeight`. -/
theorem isTreelikeWeight_def (d δ : ℕ) (W : Matrix (Fin d) (Fin (d * δ)) ℝ) :
    IsTreelikeWeight d δ W ↔ ∀ (j : Fin d) (c : Fin (d * δ)), c.1 / δ ≠ j.1 → W j c = 0 := by rfl
/-- Characterization of `IsTreelikeWeight` by off-block vanishing. -/
@[simp] theorem isTreelikeWeight_iff {d δ : ℕ} {W : Matrix (Fin d) (Fin (d * δ)) ℝ} :
    IsTreelikeWeight d δ W ↔ ∀ (j : Fin d) (c : Fin (d * δ)), c.1 / δ ≠ j.1 → W j c = 0 := by rfl
/-- Submatrix `X^{(j)} ∈ ℝ^{m × δ}` extracting the `j`-th input block of `δ` columns from `X`. -/
def inputBlock (d δ m : ℕ) (X : Matrix (Fin m) (Fin (d * δ)) ℝ) (j : Fin d) :
    Matrix (Fin m) (Fin δ) ℝ := Matrix.of fun i u ↦ X i (blockIndex j u)
/-- Matrix constructor form of `inputBlock`. -/
theorem inputBlock_def (d δ m : ℕ) (X : Matrix (Fin m) (Fin (d * δ)) ℝ) (j : Fin d) :
    inputBlock d δ m X j = Matrix.of fun i u ↦ X i (blockIndex j u) := by rfl
/-- Entrywise evaluation of `inputBlock`. -/
@[simp] theorem inputBlock_apply (d δ m : ℕ) (X : Matrix (Fin m) (Fin (d * δ)) ℝ) (j : Fin d)
    (i : Fin m) (u : Fin δ) : inputBlock d δ m X j i u = X i (blockIndex j u) := by rfl
/-- Tuple of `d` unit-sphere weight vectors `z^{(j)} ∈ S^{δ - 1}` for a spherical TCM. -/
abbrev SphericalTcmWeights (d δ : ℕ) : Type :=
  Fin d → Metric.sphere (0 : EuclideanSpace ℝ (Fin δ)) 1
/-- Sparse `d × (d * δ)` hidden-layer weight matrix assembled from spherical block vectors `z`. -/
def tcmWeightMatrix {d δ : ℕ} (z : SphericalTcmWeights d δ) : Matrix (Fin d) (Fin (d * δ)) ℝ :=
  Matrix.of fun j c ↦ if h : c.1 / δ = j.1 ∧ 0 < δ then (z j).1 ⟨c.1 % δ, Nat.mod_lt _ h.2⟩ else 0
/-- Matrix constructor form of `tcmWeightMatrix`. -/
theorem tcmWeightMatrix_def {d δ : ℕ} (z : SphericalTcmWeights d δ) : tcmWeightMatrix z =
    Matrix.of fun j c ↦
      if h : c.1 / δ = j.1 ∧ 0 < δ then (z j).1 ⟨c.1 % δ, Nat.mod_lt _ h.2⟩ else 0 := by rfl
/-- Entrywise evaluation of `tcmWeightMatrix`. -/
@[simp] theorem tcmWeightMatrix_apply {d δ : ℕ} (z : SphericalTcmWeights d δ)
    (j : Fin d) (c : Fin (d * δ)) : tcmWeightMatrix z j c =
      if h : c.1 / δ = j.1 ∧ 0 < δ then (z j).1 ⟨c.1 % δ, Nat.mod_lt _ h.2⟩ else 0 := by rfl
/-- On-block entry evaluation of `tcmWeightMatrix` at `blockIndex j u`. -/
theorem tcmWeightMatrix_blockIndex {d δ : ℕ} (z : SphericalTcmWeights d δ)
    (j : Fin d) (u : Fin δ) : tcmWeightMatrix z j (blockIndex j u) = (z j).1 u := by
  have hcond : (blockIndex j u).1 / δ = j.1 ∧ 0 < δ := ⟨blockIndex_div j u, Nat.zero_lt_of_lt u.2⟩
  rw [tcmWeightMatrix_apply]; split_ifs
  exact congr_arg (z j).1.ofLp (Fin.ext (blockIndex_mod j u))
/-- Every weight matrix assembled by `tcmWeightMatrix` satisfies treelike block sparsity. -/
theorem isTreelikeWeight_tcmWeightMatrix {d δ : ℕ} (z : SphericalTcmWeights d δ) :
    IsTreelikeWeight d δ (tcmWeightMatrix z) := fun _ _ hc ↦ by simp [hc]
private lemma isTreelikeWeight_mulVec_apply {d δ : ℕ} {W : Matrix (Fin d) (Fin (d * δ)) ℝ}
    (hW : IsTreelikeWeight d δ W) (x : Fin (d * δ) → ℝ) (j : Fin d) :
    (W *ᵥ x) j = ∑ u : Fin δ, W j (blockIndex j u) * x (blockIndex j u) := by
  rcases Nat.eq_zero_or_pos δ with rfl | hδ
  · simp [Matrix.mulVec, dotProduct]
  · let e : Fin d × Fin δ ≃ Fin (d * δ) :=
      ⟨fun p ↦ blockIndex p.1 p.2, fun c ↦
        (⟨c.1 / δ, Nat.div_lt_of_lt_mul (Nat.mul_comm d δ ▸ c.2)⟩, ⟨c.1 % δ, Nat.mod_lt _ hδ⟩),
        fun ⟨j', u⟩ ↦ Prod.ext (Fin.ext (blockIndex_div j' u)) (Fin.ext (blockIndex_mod j' u)),
        fun c ↦ Fin.ext (Nat.div_add_mod' c.1 δ)⟩
    rw [Matrix.mulVec, dotProduct, ← Equiv.sum_comp e, Fintype.sum_prod_type,
      Finset.sum_eq_single j]
    · rfl
    · intro j' _ hj'
      refine Finset.sum_eq_zero fun u _ ↦ ?_
      change W j (blockIndex j' u) * x (blockIndex j' u) = 0
      rw [hW j (blockIndex j' u) ((blockIndex_div j' u).symm ▸ Fin.val_ne_of_ne hj'), zero_mul]
    · simp
/-- Multiplying `tcmWeightMatrix z` by `x` computes the `δ`-dimensional block inner product. -/
theorem tcmWeightMatrix_mulVec_apply {d δ : ℕ} (z : SphericalTcmWeights d δ)
    (x : Fin (d * δ) → ℝ) (j : Fin d) :
    (tcmWeightMatrix z *ᵥ x) j = ∑ u : Fin δ, x (blockIndex j u) * (z j).1 u := by
  rw [isTreelikeWeight_mulVec_apply (isTreelikeWeight_tcmWeightMatrix z)]
  exact Finset.sum_congr rfl fun u _ ↦ by rw [tcmWeightMatrix_blockIndex, mul_comm]
/-- Block-matrix multiplication `X^{(j)} z^{(j)}` equals `(tcmWeightMatrix z *ᵥ X i) j`. -/
@[simp] theorem inputBlock_mulVec_apply {d δ m : ℕ} (X : Matrix (Fin m) (Fin (d * δ)) ℝ)
    (z : SphericalTcmWeights d δ) (j : Fin d) (i : Fin m) :
    (inputBlock d δ m X j *ᵥ fun u ↦ (z j).1 u) i = (tcmWeightMatrix z *ᵥ X i) j := by
  rw [tcmWeightMatrix_mulVec_apply]; simp [Matrix.mulVec, dotProduct]
/-- Predicate asserting that a spherical TCM memorizes all `m` labeled samples `(X k, y k)`. -/
def MemorizesData (d δ m : ℕ) (X : Matrix (Fin m) (Fin (d * δ)) ℝ) (y : Fin m → ℝ) : Prop :=
  ∃ z : SphericalTcmWeights d δ, ∀ k : Fin m, committeeOutput (tcmWeightMatrix z) (X k) = y k
/-- Unfolding definition of `MemorizesData`. -/
theorem memorizesData_def (d δ m : ℕ) (X : Matrix (Fin m) (Fin (d * δ)) ℝ) (y : Fin m → ℝ) :
    MemorizesData d δ m X y ↔ ∃ z : SphericalTcmWeights d δ,
      ∀ k : Fin m, committeeOutput (tcmWeightMatrix z) (X k) = y k := by rfl
/-- Existential characterization of `MemorizesData`. -/
@[simp] theorem memorizesData_iff {d δ m : ℕ} {X : Matrix (Fin m) (Fin (d * δ)) ℝ}
    {y : Fin m → ℝ} : MemorizesData d δ m X y ↔ ∃ z : SphericalTcmWeights d δ,
      ∀ k : Fin m, committeeOutput (tcmWeightMatrix z) (X k) = y k := by rfl
/-- Predicate asserting that a spherical TCM memorizes `X` with all-ones labels. -/
def MemorizesAllOnes (d δ m : ℕ) (X : Matrix (Fin m) (Fin (d * δ)) ℝ) : Prop :=
  MemorizesData d δ m X (fun _ ↦ 1)
/-- Unfolding definition of `MemorizesAllOnes`. -/
theorem memorizesAllOnes_def (d δ m : ℕ) (X : Matrix (Fin m) (Fin (d * δ)) ℝ) :
    MemorizesAllOnes d δ m X ↔ MemorizesData d δ m X (fun _ ↦ 1) := by rfl
/-- Characterization of `MemorizesAllOnes` in terms of spherical weight tuples. -/
@[simp] theorem memorizesAllOnes_iff {d δ m : ℕ} {X : Matrix (Fin m) (Fin (d * δ)) ℝ} :
    MemorizesAllOnes d δ m X ↔ ∃ z : SphericalTcmWeights d δ,
      ∀ k : Fin m, committeeOutput (tcmWeightMatrix z) (X k) = 1 := by rfl
private lemma sign_mul_of_pos {a : ℝ} (ha : 0 < a) (b : ℝ) : Real.sign (a * b) = Real.sign b := by
  rcases lt_trichotomy b 0 with hb | rfl | hb
  · rw [Real.sign_of_neg (mul_neg_of_pos_of_neg ha hb), Real.sign_of_neg hb]
  · simp
  · rw [Real.sign_of_pos (mul_pos ha hb), Real.sign_of_pos hb]
/-- By positive scale invariance of `Real.sign`, spherical treelike memorization is equivalent to
memorization by a treelike hidden weight matrix whose rows are all nonzero. -/
theorem memorizesData_iff_exists_treelike_nonzero {d δ m : ℕ} (hδ : 1 ≤ δ)
    (X : Matrix (Fin m) (Fin (d * δ)) ℝ) (y : Fin m → ℝ) :
    MemorizesData d δ m X y ↔ ∃ W : Matrix (Fin d) (Fin (d * δ)) ℝ, IsTreelikeWeight d δ W ∧
      (∀ j : Fin d, W j ≠ 0) ∧ ∀ k : Fin m, committeeOutput W (X k) = y k := by
  constructor
  · rintro ⟨z, hz⟩
    refine ⟨tcmWeightMatrix z, isTreelikeWeight_tcmWeightMatrix z, fun j hj ↦ ?_, hz⟩
    have hnorm : ‖(z j).1‖ = 1 := mem_sphere_zero_iff_norm.mp (z j).2
    have hzero : (z j).1 = 0 := congr_arg (WithLp.toLp 2) <| funext fun u ↦ by
      rw [← tcmWeightMatrix_blockIndex z j u, hj]; rfl
    rw [hzero, norm_zero] at hnorm; exact zero_ne_one hnorm
  · rintro ⟨W, hW, hnz, hy⟩
    let v : Fin d → EuclideanSpace ℝ (Fin δ) :=
      fun j ↦ WithLp.toLp 2 (fun u ↦ W j (blockIndex j u))
    have hv : ∀ j : Fin d, v j ≠ 0 := fun j hvj ↦ hnz j <| funext fun c ↦ by
      by_cases hc : c.1 / δ = j.1
      · let u : Fin δ := ⟨c.1 % δ, Nat.mod_lt _ hδ⟩
        rw [show c = blockIndex j u from Fin.ext (by simp [u, ← hc, Nat.div_add_mod'])]
        exact congr_fun (congr_arg WithLp.ofLp hvj) u
      · exact hW j c hc
    let z : SphericalTcmWeights d δ := fun j ↦ ⟨‖v j‖⁻¹ • v j, by
      rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hv j))]⟩
    refine ⟨z, fun k ↦ ?_⟩
    rw [← hy k, committeeOutput_apply, committeeOutput_apply]; congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hmul : (tcmWeightMatrix z *ᵥ X k) j = ‖v j‖⁻¹ * (W *ᵥ X k) j := by
      rw [tcmWeightMatrix_mulVec_apply, isTreelikeWeight_mulVec_apply hW, Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      change X k (blockIndex j u) * (‖v j‖⁻¹ * W j (blockIndex j u)) =
        ‖v j‖⁻¹ * (W j (blockIndex j u) * X k (blockIndex j u)); ring
    rw [hmul, sign_mul_of_pos (inv_pos.mpr (norm_pos_iff.mpr (hv j)))]
/-- Binary-label memorization `(X, y)` with `y k ∈ {1, -1}` is equivalent to all-ones memorization
after absorbing each label `y k` into row `k` of `X`. -/
theorem memorizesData_iff_memorizesAllOnes_mul {d δ m : ℕ}
    (X : Matrix (Fin m) (Fin (d * δ)) ℝ) {y : Fin m → ℝ} (hy : ∀ k : Fin m, y k = 1 ∨ y k = -1) :
    MemorizesData d δ m X y ↔ MemorizesAllOnes d δ m (Matrix.of fun k c ↦ y k * X k c) := by
  simp only [memorizesData_iff, memorizesAllOnes_iff]
  refine exists_congr fun z ↦ forall_congr' fun k ↦ ?_
  rw [show (Matrix.of fun k c ↦ y k * X k c) k = y k • X k from rfl,
    committeeOutput_apply, committeeOutput_apply]
  rcases hy k with hk | hk
  · rw [hk, one_smul]
  · rw [hk, neg_one_smul, Matrix.mulVec_neg]
    simp_rw [Pi.neg_apply, Real.sign_neg, Finset.sum_neg_distrib, Real.sign_neg]
    exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-! ### Frobenius norm, sign discrepancy, random primal, and random dual -/

/-- Matrix Frobenius norm realized as the Euclidean `L²` norm on `Fin m × Fin k`. -/
noncomputable def frobeniusNorm {m k : ℕ} (M : Matrix (Fin m) (Fin k) ℝ) : ℝ :=
  ‖WithLp.toLp 2 fun p : Fin m × Fin k ↦ M p.1 p.2‖
/-- Unfolding definition of `frobeniusNorm`. -/
theorem frobeniusNorm_def {m k : ℕ} (M : Matrix (Fin m) (Fin k) ℝ) :
    frobeniusNorm M = ‖WithLp.toLp 2 fun p : Fin m × Fin k ↦ M p.1 p.2‖ := by rfl
/-- The Frobenius norm is nonnegative. -/
@[simp] theorem frobeniusNorm_nonneg {m k : ℕ} (M : Matrix (Fin m) (Fin k) ℝ) :
    0 ≤ frobeniusNorm M := norm_nonneg _
/-- The Frobenius norm of the zero matrix is zero. -/
@[simp] theorem frobeniusNorm_zero {m k : ℕ} :
    frobeniusNorm (0 : Matrix (Fin m) (Fin k) ℝ) = 0 := by rw [frobeniusNorm_def]; exact norm_zero
/-- The Frobenius norm vanishes if and only if the matrix is zero. -/
theorem frobeniusNorm_eq_zero_iff {m k : ℕ} {M : Matrix (Fin m) (Fin k) ℝ} :
    frobeniusNorm M = 0 ↔ M = 0 := by
  rw [frobeniusNorm_def, norm_eq_zero]
  exact ⟨fun h ↦ Matrix.ext fun i j ↦ congr_fun (congr_arg WithLp.ofLp h) (i, j), fun h ↦ h ▸ rfl⟩
/-- Squared Frobenius norm as the double sum of squared matrix entries. -/
theorem frobeniusNorm_sq {m k : ℕ} (M : Matrix (Fin m) (Fin k) ℝ) :
    frobeniusNorm M ^ 2 = ∑ i : Fin m, ∑ j : Fin k, (M i j) ^ 2 := by
  rw [frobeniusNorm_def, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
  simp [Real.norm_eq_abs, sq_abs]
/-- Explicit square-root formula for `frobeniusNorm`. -/
theorem frobeniusNorm_eq_sqrt {m k : ℕ} (M : Matrix (Fin m) (Fin k) ℝ) :
    frobeniusNorm M = √(∑ i : Fin m, ∑ j : Fin k, (M i j) ^ 2) := by
  rw [← frobeniusNorm_sq, Real.sqrt_sq (frobeniusNorm_nonneg M)]
/-- Cauchy–Schwarz inequality for the trace inner product `|(Aᵀ * B).trace|`. -/
theorem abs_trace_transpose_mul_le {m k : ℕ} (A B : Matrix (Fin m) (Fin k) ℝ) :
    |(Aᵀ * B).trace| ≤ frobeniusNorm A * frobeniusNorm B := by
  let u : EuclideanSpace ℝ (Fin m × Fin k) := WithLp.toLp 2 fun p ↦ A p.1 p.2
  let v : EuclideanSpace ℝ (Fin m × Fin k) := WithLp.toLp 2 fun p ↦ B p.1 p.2
  have htr : (Aᵀ * B).trace = @inner ℝ _ _ u v := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply,
      EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, u, v]
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  rw [htr, frobeniusNorm_def, frobeniusNorm_def]; exact abs_real_inner_le_norm u v
/-- Triangle inequality `frobeniusNorm (A - B) ≤ frobeniusNorm A + frobeniusNorm B`. -/
theorem frobeniusNorm_sub_le {m k : ℕ} (A B : Matrix (Fin m) (Fin k) ℝ) :
    frobeniusNorm (A - B) ≤ frobeniusNorm A + frobeniusNorm B := by
  rw [frobeniusNorm_def, frobeniusNorm_def, frobeniusNorm_def]
  exact norm_sub_le (WithLp.toLp 2 fun p : Fin m × Fin k ↦ A p.1 p.2)
    (WithLp.toLp 2 fun p : Fin m × Fin k ↦ B p.1 p.2)
/-- Reverse triangle inequality for `frobeniusNorm`. -/
theorem abs_frobeniusNorm_sub_le {m k : ℕ} (A B : Matrix (Fin m) (Fin k) ℝ) :
    |frobeniusNorm A - frobeniusNorm B| ≤ frobeniusNorm (A - B) := by
  rw [frobeniusNorm_def, frobeniusNorm_def, frobeniusNorm_def]
  exact abs_norm_sub_norm_le (WithLp.toLp 2 fun p : Fin m × Fin k ↦ A p.1 p.2)
    (WithLp.toLp 2 fun p : Fin m × Fin k ↦ B p.1 p.2)
/-- Euclidean discrepancy `‖1 - sign(sign(Q) 1)‖₂` measuring failure of pre-activations `Q`. -/
noncomputable def signDiscrepancy {m d : ℕ} (Q : Matrix (Fin m) (Fin d) ℝ) : ℝ :=
  √(∑ i : Fin m, (1 - Real.sign (∑ j : Fin d, Real.sign (Q i j))) ^ 2)
/-- Unfolding definition of `signDiscrepancy`. -/
theorem signDiscrepancy_def {m d : ℕ} (Q : Matrix (Fin m) (Fin d) ℝ) : signDiscrepancy Q =
    √(∑ i : Fin m, (1 - Real.sign (∑ j : Fin d, Real.sign (Q i j))) ^ 2) := by rfl
/-- `signDiscrepancy` is always nonnegative. -/
@[simp] theorem signDiscrepancy_nonneg {m d : ℕ} (Q : Matrix (Fin m) (Fin d) ℝ) :
    0 ≤ signDiscrepancy Q := Real.sqrt_nonneg _
/-- `signDiscrepancy Q = 0` holds if and only if every row's majority sign equals `1`. -/
theorem signDiscrepancy_eq_zero_iff {m d : ℕ} {Q : Matrix (Fin m) (Fin d) ℝ} :
    signDiscrepancy Q = 0 ↔ ∀ i : Fin m, Real.sign (∑ j : Fin d, Real.sign (Q i j)) = 1 := by
  rw [signDiscrepancy_def, Real.sqrt_eq_zero (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
    Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _]
  exact ⟨fun h i ↦ (eq_of_sub_eq_zero (sq_eq_zero_iff.mp (h i (Finset.mem_univ i)))).symm,
    fun h i _ ↦ by rw [h i, sub_self, sq, mul_zero]⟩
private lemma exists_int_eq_sum_real_sign {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    ∃ z : ℤ, (z : ℝ) = ∑ j ∈ s, Real.sign (f j) := by
  classical
  induction s using Finset.induction with
  | empty => exact ⟨0, by simp⟩
  | insert a s ha ih =>
      rcases Real.sign_apply_eq (f a) with h | h | h <;> rcases ih with ⟨zs, hzs⟩
      · exact ⟨-1 + zs, by rw [Finset.sum_insert ha, h, ← hzs]; push_cast; rfl⟩
      · exact ⟨0 + zs, by rw [Finset.sum_insert ha, h, ← hzs]; push_cast; rfl⟩
      · exact ⟨1 + zs, by rw [Finset.sum_insert ha, h, ← hzs]; push_cast; rfl⟩
/-- Since each row sum of signs is an integer, `signDiscrepancy Q = 0` is equivalent to every row
sum of signs being at least `1`. -/
theorem signDiscrepancy_eq_zero_iff_sum_ge_one {m d : ℕ} {Q : Matrix (Fin m) (Fin d) ℝ} :
    signDiscrepancy Q = 0 ↔ ∀ i : Fin m, 1 ≤ ∑ j : Fin d, Real.sign (Q i j) := by
  rw [signDiscrepancy_eq_zero_iff]; refine forall_congr' fun i ↦ ?_
  rcases exists_int_eq_sum_real_sign Finset.univ (fun j : Fin d ↦ Q i j) with ⟨z, hz⟩
  rw [← hz]; rcases lt_trichotomy z 0 with hzlt | rfl | hzgt
  · have hneg : (z : ℝ) < 0 := Int.cast_lt_zero.mpr hzlt
    rw [Real.sign_of_neg hneg]; exact ⟨by norm_num, fun h ↦ absurd h (by linarith)⟩
  · simp
  · rw [Real.sign_of_pos (Int.cast_pos.mpr hzgt)]
    exact ⟨fun _ ↦ by exact_mod_cast Int.add_one_le_iff.mpr hzgt, fun _ ↦ rfl⟩
/-- Lagrangian `L(z, Q, Λ)` enforcing `X^{(j)} z^{(j)} = Q_{:, j}` via multipliers `Λ`. -/
noncomputable def primalLagrangian {d δ m : ℕ} (X : Matrix (Fin m) (Fin (d * δ)) ℝ)
    (z : SphericalTcmWeights d δ) (Q Λ : Matrix (Fin m) (Fin d) ℝ) : ℝ :=
  signDiscrepancy Q +
    (∑ j : Fin d, ∑ i : Fin m, Λ i j * (inputBlock d δ m X j *ᵥ fun u ↦ (z j).1 u) i) -
    (Λᵀ * Q).trace
/-- Unfolding definition of `primalLagrangian`. -/
theorem primalLagrangian_def {d δ m : ℕ} (X : Matrix (Fin m) (Fin (d * δ)) ℝ)
    (z : SphericalTcmWeights d δ) (Q Λ : Matrix (Fin m) (Fin d) ℝ) :
    primalLagrangian X z Q Λ = signDiscrepancy Q +
      (∑ j : Fin d, ∑ i : Fin m, Λ i j * (inputBlock d δ m X j *ᵥ fun u ↦ (z j).1 u) i) -
      (Λᵀ * Q).trace := by rfl
/-- Normalized random primal objective `f_{rp}(X)` via the `EReal` saddle-point problem. -/
noncomputable def randomPrimal (d δ m : ℕ) (X : Matrix (Fin m) (Fin (d * δ)) ℝ) : ℝ :=
  (1 / √(d * δ : ℝ)) * (⨅ (z : SphericalTcmWeights d δ) (Q : Matrix (Fin m) (Fin d) ℝ),
    ⨆ Λ : Matrix (Fin m) (Fin d) ℝ, (primalLagrangian X z Q Λ : EReal)).toReal
/-- Unfolding definition of `randomPrimal`. -/
theorem randomPrimal_def (d δ m : ℕ) (X : Matrix (Fin m) (Fin (d * δ)) ℝ) :
    randomPrimal d δ m X = (1 / √(d * δ : ℝ)) *
      (⨅ (z : SphericalTcmWeights d δ) (Q : Matrix (Fin m) (Fin d) ℝ),
        ⨆ Λ : Matrix (Fin m) (Fin d) ℝ, (primalLagrangian X z Q Λ : EReal)).toReal := by rfl
private lemma primalLagrangian_eq_add_sum {d δ m : ℕ} (X : Matrix (Fin m) (Fin (d * δ)) ℝ)
    (z : SphericalTcmWeights d δ) (Q Λ : Matrix (Fin m) (Fin d) ℝ) :
    primalLagrangian X z Q Λ = signDiscrepancy Q +
      ∑ j : Fin d, ∑ i : Fin m,
        Λ i j * ((inputBlock d δ m X j *ᵥ fun u ↦ (z j).1 u) i - Q i j) := by
  rw [primalLagrangian_def, Matrix.trace]
  simp_rw [Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply, mul_sub,
    Finset.sum_sub_distrib]; ring
private lemma iInf_iSup_primalLagrangian_eq {d δ m : ℕ} (X : Matrix (Fin m) (Fin (d * δ)) ℝ)
    (z : SphericalTcmWeights d δ) : (⨅ Q : Matrix (Fin m) (Fin d) ℝ,
      ⨆ Λ : Matrix (Fin m) (Fin d) ℝ, (primalLagrangian X z Q Λ : EReal)) =
      (signDiscrepancy
        (Matrix.of fun i j ↦ (inputBlock d δ m X j *ᵥ fun u ↦ (z j).1 u) i) : EReal) := by
  let Q₀ : Matrix (Fin m) (Fin d) ℝ :=
    Matrix.of fun i j ↦ (inputBlock d δ m X j *ᵥ fun u ↦ (z j).1 u) i
  have hQ₀ : (⨆ Λ : Matrix (Fin m) (Fin d) ℝ, (primalLagrangian X z Q₀ Λ : EReal)) =
      (signDiscrepancy Q₀ : EReal) := by
    have hc : (fun Λ : Matrix (Fin m) (Fin d) ℝ ↦ (primalLagrangian X z Q₀ Λ : EReal)) =
        fun _ ↦ (signDiscrepancy Q₀ : EReal) := funext fun Λ ↦ by
      rw [primalLagrangian_eq_add_sum]
      have hz : ∀ j i, (inputBlock d δ m X j *ᵥ fun u ↦ (z j).1 u) i - Q₀ i j = 0 :=
        fun _ _ ↦ sub_self _
      simp only [hz, mul_zero, Finset.sum_const_zero, add_zero]
    rw [hc, iSup_const]
  refine le_antisymm (iInf_le_of_le Q₀ hQ₀.le) (le_iInf fun Q ↦ ?_)
  by_cases hQ : Q = Q₀
  · rw [hQ, hQ₀]
  · obtain ⟨i₀, j₀, hij⟩ : ∃ i₀ j₀, Q i₀ j₀ ≠ Q₀ i₀ j₀ := by
      by_contra! hall; exact hQ (Matrix.ext hall)
    cases hS : (⨆ Λ : Matrix (Fin m) (Fin d) ℝ, (primalLagrangian X z Q Λ : EReal)) using
      EReal.rec with
    | bot => exact False.elim (not_le_of_gt (EReal.bot_lt_coe _)
        (hS ▸ le_iSup (fun Λ ↦ (primalLagrangian X z Q Λ : EReal)) 0))
    | top => exact le_top
    | coe S =>
        exfalso; let Δ : ℝ := Q₀ i₀ j₀ - Q i₀ j₀
        have hΔsq : 0 < Δ ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hij.symm)
        let t : ℝ := (|S - signDiscrepancy Q| + 1) / Δ ^ 2
        let Λ₀ : Matrix (Fin m) (Fin d) ℝ :=
          Matrix.of fun i j ↦ (if i = i₀ then 1 else 0) * (if j = j₀ then t * Δ else 0)
        have hsum : (∑ j : Fin d, ∑ i : Fin m,
            Λ₀ i j * ((inputBlock d δ m X j *ᵥ fun u ↦ (z j).1 u) i - Q i j)) = t * Δ ^ 2 := by
          simp only [Λ₀, Matrix.of_apply, mul_assoc, ite_mul, one_mul, zero_mul,
            Finset.sum_ite_eq', Finset.mem_univ, ite_true]
          change t * (Δ * Δ) = t * Δ ^ 2; ring
        have hgt : S < primalLagrangian X z Q Λ₀ := by
          rw [primalLagrangian_eq_add_sum, hsum, div_mul_cancel₀ _ (ne_of_gt hΔsq)]
          linarith [le_abs_self (S - signDiscrepancy Q)]
        exact not_lt_of_ge (EReal.coe_le_coe_iff.mp
          (hS ▸ le_iSup (fun Λ ↦ (primalLagrangian X z Q Λ : EReal)) Λ₀)) hgt
private lemma finite_range_signDiscrepancy (m d : ℕ) :
    (Set.range (signDiscrepancy : Matrix (Fin m) (Fin d) ℝ → ℝ)).Finite := by
  let F : (Fin m → ({(0 : ℝ), 1, 4} : Finset ℝ)) → ℝ := fun f ↦ √(∑ i : Fin m, (f i : ℝ))
  refine (Set.finite_range F).subset ?_; rintro _ ⟨Q, rfl⟩
  refine ⟨fun i ↦ ⟨(1 - Real.sign (∑ j : Fin d, Real.sign (Q i j))) ^ 2, ?_⟩,
    by simp [F, signDiscrepancy_def]⟩
  rcases Real.sign_apply_eq (∑ j : Fin d, Real.sign (Q i j)) with h | h | h <;>
    rw [h] <;> norm_num
private lemma nonempty_sphericalTcmWeights (d : ℕ) {δ : ℕ} (hδ : 1 ≤ δ) :
    Nonempty (SphericalTcmWeights d δ) := ⟨fun _ ↦ ⟨EuclideanSpace.single ⟨0, hδ⟩ 1, by simp⟩⟩
/-- Eliminating `Q` and `Λ` reduces `randomPrimal` to the scaled infimum of `signDiscrepancy`,
which is attained on `SphericalTcmWeights d δ` by finite-valuedness of `signDiscrepancy`. -/
theorem randomPrimal_eq_inf_signDiscrepancy {d δ m : ℕ} (hd : 1 ≤ d) (hδ : 1 ≤ δ)
    (X : Matrix (Fin m) (Fin (d * δ)) ℝ) :
    randomPrimal d δ m X = (1 / √(d * δ : ℝ)) * ⨅ z : SphericalTcmWeights d δ,
      signDiscrepancy (Matrix.of fun i j ↦ (inputBlock d δ m X j *ᵥ fun u ↦ (z j).1 u) i) ∧
    ∃ z : SphericalTcmWeights d δ, randomPrimal d δ m X = (1 / √(d * δ : ℝ)) *
      signDiscrepancy (Matrix.of fun i j ↦ (inputBlock d δ m X j *ᵥ fun u ↦ (z j).1 u) i) := by
  have : Nonempty (SphericalTcmWeights d δ) := nonempty_sphericalTcmWeights d hδ
  let c : ℝ := 1 / √(d * δ : ℝ)
  have hc : 0 < c := one_div_pos.mpr (Real.sqrt_pos.mpr (by exact_mod_cast Nat.mul_pos hd hδ))
  let g : SphericalTcmWeights d δ → ℝ := fun z ↦
    signDiscrepancy (Matrix.of fun i j ↦ (inputBlock d δ m X j *ᵥ fun u ↦ (z j).1 u) i)
  have hfin : (Set.range g).Finite :=
    (finite_range_signDiscrepancy m d).subset (by rintro _ ⟨z, rfl⟩; exact ⟨_, rfl⟩)
  have hne : hfin.toFinset.Nonempty := hfin.toFinset_nonempty.mpr (Set.range_nonempty g)
  rcases hfin.mem_toFinset.mp (Finset.min'_mem _ hne) with ⟨z₀, hz₀⟩
  have hz₀_le : ∀ z : SphericalTcmWeights d δ, g z₀ ≤ g z := fun z ↦
    hz₀ ▸ Finset.min'_le _ _ (hfin.mem_toFinset.mpr ⟨z, rfl⟩)
  have hereal : (⨅ (z : SphericalTcmWeights d δ) (Q : Matrix (Fin m) (Fin d) ℝ),
      ⨆ Λ : Matrix (Fin m) (Fin d) ℝ, (primalLagrangian X z Q Λ : EReal)) = (g z₀ : EReal) := by
    simp_rw [iInf_iSup_primalLagrangian_eq]
    exact le_antisymm (iInf_le _ z₀) (le_iInf fun z ↦ EReal.coe_le_coe_iff.mpr (hz₀_le z))
  have hrp : randomPrimal d δ m X = c * g z₀ := by rw [randomPrimal_def, hereal, EReal.toReal_coe]
  have hreal : (⨅ z : SphericalTcmWeights d δ, g z) = c⁻¹ * randomPrimal d δ m X := by
    refine le_antisymm ((ciInf_le ⟨g z₀, by rintro _ ⟨z, rfl⟩; exact hz₀_le z⟩ z₀).trans ?_)
      (le_ciInf fun z ↦ ?_) <;> rw [hrp, inv_mul_cancel_left₀ hc.ne']
    exact hz₀_le z
  exact ⟨by rw [hreal, mul_inv_cancel_left₀ hc.ne'], z₀, hrp⟩
/-- The random primal objective `randomPrimal` is nonnegative. -/
theorem randomPrimal_nonneg {d δ m : ℕ} (hd : 1 ≤ d) (hδ : 1 ≤ δ)
    (X : Matrix (Fin m) (Fin (d * δ)) ℝ) : 0 ≤ randomPrimal d δ m X := by
  rcases (randomPrimal_eq_inf_signDiscrepancy hd hδ X).2 with ⟨z, hz⟩
  rw [hz]; exact mul_nonneg (by positivity) (signDiscrepancy_nonneg _)
/-- All-ones memorization holds if and only if the random primal objective vanishes. -/
theorem memorizesAllOnes_iff_randomPrimal_eq_zero {d δ m : ℕ} (hd : 1 ≤ d) (hδ : 1 ≤ δ)
    (X : Matrix (Fin m) (Fin (d * δ)) ℝ) :
    MemorizesAllOnes d δ m X ↔ randomPrimal d δ m X = 0 := by
  have hc : (1 / √(d * δ : ℝ)) ≠ 0 :=
    ne_of_gt (one_div_pos.mpr (Real.sqrt_pos.mpr (by exact_mod_cast Nat.mul_pos hd hδ)))
  let Q₀ : SphericalTcmWeights d δ → Matrix (Fin m) (Fin d) ℝ :=
    fun z ↦ Matrix.of fun i j ↦ (inputBlock d δ m X j *ᵥ fun u ↦ (z j).1 u) i
  have hQ₀_zero : ∀ z : SphericalTcmWeights d δ,
      signDiscrepancy (Q₀ z) = 0 ↔ ∀ k : Fin m, committeeOutput (tcmWeightMatrix z) (X k) = 1 :=
    fun z ↦ by rw [signDiscrepancy_eq_zero_iff]; simp [Q₀]
  refine ⟨fun ⟨z, hz⟩ ↦ ?_, fun hrp ↦ ?_⟩
  · have hle : randomPrimal d δ m X ≤ (1 / √(d * δ : ℝ)) * signDiscrepancy (Q₀ z) := by
      rw [(randomPrimal_eq_inf_signDiscrepancy hd hδ X).1]
      exact mul_le_mul_of_nonneg_left
        (ciInf_le ⟨0, by rintro _ ⟨w, rfl⟩; exact signDiscrepancy_nonneg _⟩ z) (by positivity)
    rw [(hQ₀_zero z).mpr hz, mul_zero] at hle
    exact le_antisymm hle (randomPrimal_nonneg hd hδ X)
  · rcases (randomPrimal_eq_inf_signDiscrepancy hd hδ X).2 with ⟨z, hz⟩
    exact ⟨z, (hQ₀_zero z).mp ((mul_eq_zero.mp (hrp ▸ hz).symm).resolve_left hc)⟩
/-- Algebraic memorization obstruction: if `0 < randomPrimal d δ m X`, the treelike committee
machine cannot memorize `(X, 1)`. -/
theorem lemma_one_not_memorizes_of_randomPrimal_pos {d δ m : ℕ}
    (X : Matrix (Fin m) (Fin (d * δ)) ℝ) (hpos : 0 < randomPrimal d δ m X) :
    ¬ MemorizesAllOnes d δ m X := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp [randomPrimal_def] at hpos
  · rcases Nat.eq_zero_or_pos δ with rfl | hδ
    · simp [randomPrimal_def] at hpos
    · exact fun hmem ↦
        lt_irrefl 0 ((memorizesAllOnes_iff_randomPrimal_eq_zero hd hδ X).mp hmem ▸ hpos)
/-- Inner bilinear-norm objective inside Gordon's random dual representation `f_{rd}(G, H)`. -/
noncomputable def randomDualObj {d δ m : ℕ} (G : Matrix (Fin m) (Fin d) ℝ)
    (H : Matrix (Fin δ) (Fin d) ℝ) (Q : Matrix (Fin m) (Fin d) ℝ)
    (z : SphericalTcmWeights d δ) (Λ : Matrix (Fin m) (Fin d) ℝ) : ℝ :=
  (Λᵀ * G).trace +
    (∑ j : Fin d, ‖WithLp.toLp 2 fun i ↦ Λ i j‖ * ∑ u : Fin δ, H u j * (z j).1 u) - (Λᵀ * Q).trace
/-- Unfolding definition of `randomDualObj`. -/
theorem randomDualObj_def {d δ m : ℕ} (G : Matrix (Fin m) (Fin d) ℝ)
    (H : Matrix (Fin δ) (Fin d) ℝ) (Q : Matrix (Fin m) (Fin d) ℝ)
    (z : SphericalTcmWeights d δ) (Λ : Matrix (Fin m) (Fin d) ℝ) :
    randomDualObj G H Q z Λ = (Λᵀ * G).trace +
      (∑ j : Fin d, ‖WithLp.toLp 2 fun i ↦ Λ i j‖ * ∑ u : Fin δ, H u j * (z j).1 u) -
      (Λᵀ * Q).trace := by rfl
/-- Random dual functional `f_{rd}(G, H)` over unit-Frobenius-norm multipliers `Λ`. -/
noncomputable def randomDual (d δ m : ℕ) (G : Matrix (Fin m) (Fin d) ℝ)
    (H : Matrix (Fin δ) (Fin d) ℝ) : ℝ :=
  (1 / √(d * δ : ℝ)) * ⨅ (Q : {Q : Matrix (Fin m) (Fin d) ℝ // signDiscrepancy Q = 0})
    (z : SphericalTcmWeights d δ),
    ⨆ Λ : {Λ : Matrix (Fin m) (Fin d) ℝ // frobeniusNorm Λ = 1}, randomDualObj G H Q.1 z Λ.1
/-- Unfolding definition of `randomDual`. -/
theorem randomDual_def (d δ m : ℕ) (G : Matrix (Fin m) (Fin d) ℝ)
    (H : Matrix (Fin δ) (Fin d) ℝ) : randomDual d δ m G H = (1 / √(d * δ : ℝ)) *
      ⨅ (Q : {Q : Matrix (Fin m) (Fin d) ℝ // signDiscrepancy Q = 0})
        (z : SphericalTcmWeights d δ),
        ⨆ Λ : {Λ : Matrix (Fin m) (Fin d) ℝ // frobeniusNorm Λ = 1},
          randomDualObj G H Q.1 z Λ.1 := by rfl

/-! ### Sample-stream Gaussian measures, memory capacity, and closed-form RDT bounds -/

/-- Infinite i.i.d. sequence of `n`-dimensional standard Gaussian sample vectors. -/
noncomputable def stdGaussianStream (n : ℕ) : Measure (ℕ → Fin n → ℝ) :=
  Measure.infinitePi fun _ : ℕ ↦ Measure.pi fun _ : Fin n ↦ gaussianReal 0 1
/-- Unfolding definition of `stdGaussianStream`. -/
theorem stdGaussianStream_def (n : ℕ) : stdGaussianStream n =
    Measure.infinitePi fun _ : ℕ ↦ Measure.pi fun _ : Fin n ↦ gaussianReal 0 1 := by rfl
/-- `stdGaussianStream n` is a probability measure. -/
instance isProbabilityMeasure_stdGaussianStream (n : ℕ) :
    IsProbabilityMeasure (stdGaussianStream n) := by rw [stdGaussianStream_def]; infer_instance
/-- First `m` sample vectors of `ω : ℕ → Fin n → ℝ` assembled as an `m × n` data matrix. -/
def prefixMatrix (n m : ℕ) (ω : ℕ → Fin n → ℝ) : Matrix (Fin m) (Fin n) ℝ :=
  Matrix.of fun k c ↦ ω k.1 c
/-- Matrix constructor form of `prefixMatrix`. -/
theorem prefixMatrix_def (n m : ℕ) (ω : ℕ → Fin n → ℝ) :
    prefixMatrix n m ω = Matrix.of fun k c ↦ ω k.1 c := by rfl
/-- Entrywise evaluation of `prefixMatrix`. -/
@[simp] theorem prefixMatrix_apply (n m : ℕ) (ω : ℕ → Fin n → ℝ) (k : Fin m) (c : Fin n) :
    prefixMatrix n m ω k c = ω k.1 c := by rfl
/-- Extracting the first `m` rows via `prefixMatrix n m` pushes `stdGaussianStream n` forward to
`TauCeti.Probability.stdGaussianMatrix m n`. -/
theorem measurePreserving_prefixMatrix (n m : ℕ) : MeasurePreserving (prefixMatrix n m)
    (stdGaussianStream n) (TauCeti.Probability.stdGaussianMatrix m n) := by
  let I : Finset ℕ := Finset.range m
  have h1 : MeasurePreserving I.restrict (stdGaussianStream n)
      (Measure.pi fun _ : I ↦ Measure.pi fun _ : Fin n ↦ gaussianReal 0 1) :=
    ⟨Finset.measurable_restrict I, by rw [stdGaussianStream_def, Measure.infinitePi_map_restrict]⟩
  let e : Fin m ↪ I := ⟨fun k ↦ ⟨k.1, Finset.mem_range.mpr k.2⟩,
    fun _ _ h ↦ Fin.ext (Subtype.mk.inj h)⟩
  have h2 := TauCeti.measurePreserving_pi_comp_embedding
    (fun _ : I ↦ Measure.pi fun _ : Fin n ↦ gaussianReal 0 1) e
  let ec := MeasurableEquiv.piCurry fun (_ : Fin m) (_ : Fin n) ↦ ℝ
  have h3 := MeasurePreserving.symm ec
    (TauCeti.measurePreserving_piCurry fun (_ : Fin m) (_ : Fin n) ↦ gaussianReal 0 1)
  let ep := (Equiv.sigmaEquivProd (Fin m) (Fin n)).symm
  have h4 := TauCeti.measurePreserving_pi_comp_embedding
    (fun _ : (_ : Fin m) × Fin n ↦ gaussianReal 0 1) ep.toEmbedding
  have hcomp := ((TauCeti.Probability.measurePreserving_of_pi_stdGaussianMatrix m n).comp h4).comp
    (h3.comp (h2.comp h1))
  have hfn : prefixMatrix n m = ((fun x : Fin m × Fin n → ℝ ↦ Matrix.of fun i j ↦ x (i, j)) ∘
      (fun f p ↦ f (ep p))) ∘ (ec.symm ∘ ((fun g k ↦ g (e k)) ∘ I.restrict)) := by
    ext ω k c; simp [prefixMatrix_apply, e, ec, ep]; rfl
  rw [hfn]; exact hcomp
/-- Sample-stream memory capacity `C(A([d * δ, d, 1]; sign))` defined in `ℕ∞`. -/
noncomputable def memoryCapacity (d δ : ℕ) (ω : ℕ → Fin (d * δ) → ℝ) : ℕ∞ :=
  sSup { m : ℕ∞ | ∃ m₀ : ℕ, m = m₀ ∧ MemorizesAllOnes d δ m₀ (prefixMatrix (d * δ) m₀ ω) }
/-- Unfolding definition of `memoryCapacity`. -/
theorem memoryCapacity_def (d δ : ℕ) (ω : ℕ → Fin (d * δ) → ℝ) : memoryCapacity d δ ω =
    sSup { m : ℕ∞ | ∃ m₀ : ℕ, m = m₀ ∧ MemorizesAllOnes d δ m₀ (prefixMatrix (d * δ) m₀ ω) } := by
  rfl
/-- An empty sample matrix (`m = 0`) is always memorized whenever `1 ≤ δ`. -/
theorem memorizesAllOnes_zero {d δ : ℕ} (hδ : 1 ≤ δ) (X : Matrix (Fin 0) (Fin (d * δ)) ℝ) :
    MemorizesAllOnes d δ 0 X :=
  let ⟨z⟩ := nonempty_sphericalTcmWeights d hδ; ⟨z, fun k ↦ Fin.elim0 k⟩
/-- All-ones memorization on sample prefixes is downward-closed in the sample count. -/
theorem memorizesAllOnes_prefixMatrix_anti {d δ m₁ m₂ : ℕ} (hm : m₁ ≤ m₂)
    (ω : ℕ → Fin (d * δ) → ℝ) (h : MemorizesAllOnes d δ m₂ (prefixMatrix (d * δ) m₂ ω)) :
    MemorizesAllOnes d δ m₁ (prefixMatrix (d * δ) m₁ ω) :=
  let ⟨z, hz⟩ := h; ⟨z, fun k ↦ hz ⟨k.1, lt_of_lt_of_le k.2 hm⟩⟩
/-- Monotonicity obstruction for `memoryCapacity`: if the first `m₀` samples fail to be memorized
when `1 ≤ δ`, then `memoryCapacity d δ ω < m₀`. -/
theorem memoryCapacity_lt_of_not_memorizesAllOnes {d δ m₀ : ℕ} (hδ : 1 ≤ δ)
    {ω : ℕ → Fin (d * δ) → ℝ} (hnot : ¬ MemorizesAllOnes d δ m₀ (prefixMatrix (d * δ) m₀ ω)) :
    memoryCapacity d δ ω < (m₀ : ℕ∞) := by
  have hm₀ : 1 ≤ m₀ := Nat.pos_of_ne_zero fun h ↦ hnot (h ▸ memorizesAllOnes_zero hδ _)
  refine lt_of_le_of_lt ?_ (Nat.cast_lt.mpr (Nat.sub_lt hm₀ zero_lt_one))
  rw [memoryCapacity_def]; refine sSup_le ?_; rintro _ ⟨m₁, rfl, hm₁⟩
  exact Nat.cast_le.mpr (Nat.le_sub_one_of_lt (lt_of_not_ge fun hge ↦
    hnot (memorizesAllOnes_prefixMatrix_anti hge ω hm₁)))
/-- Product Gaussian law across block dimensions `δ : ℕ` coupling independent sample streams. -/
noncomputable def stdGaussianScaleArray (d : ℕ) : Measure ((δ : ℕ) → ℕ → Fin (d * δ) → ℝ) :=
  Measure.infinitePi fun δ : ℕ ↦ stdGaussianStream (d * δ)
/-- Unfolding definition of `stdGaussianScaleArray`. -/
theorem stdGaussianScaleArray_def (d : ℕ) :
    stdGaussianScaleArray d = Measure.infinitePi fun δ : ℕ ↦ stdGaussianStream (d * δ) := by rfl
/-- `stdGaussianScaleArray d` is a probability measure. -/
instance isProbabilityMeasure_stdGaussianScaleArray (d : ℕ) :
    IsProbabilityMeasure (stdGaussianScaleArray d) := by
  rw [stdGaussianScaleArray_def]; infer_instance
/-- Asymptotic `n`-scaled memory capacity `limsup_{δ → ∞} C(A([d * δ, d, 1]; sign)) / (d * δ)`. -/
noncomputable def asymptoticScaledCapacity (d : ℕ) (ω : (δ : ℕ) → ℕ → Fin (d * δ) → ℝ) : ℝ≥0∞ :=
  Filter.limsup
    (fun δ : ℕ ↦ (memoryCapacity d δ (ω δ) : ℝ≥0∞) / ((d * δ : ℕ) : ℝ≥0∞)) Filter.atTop
/-- Unfolding definition of `asymptoticScaledCapacity`. -/
theorem asymptoticScaledCapacity_def (d : ℕ) (ω : (δ : ℕ) → ℕ → Fin (d * δ) → ℝ) :
    asymptoticScaledCapacity d ω = Filter.limsup
      (fun δ ↦ (memoryCapacity d δ (ω δ) : ℝ≥0∞) / ((d * δ : ℕ) : ℝ≥0∞)) Filter.atTop := by rfl
/-- Folded-Gaussian cumulative distribution factor `φ₄(g) = erf(|g| / √2)`. -/
noncomputable def phiFour (g : ℝ) : ℝ := TauCeti.Real.erf (|g| / √2)
/-- Unfolding definition of `phiFour`. -/
theorem phiFour_def (g : ℝ) : phiFour g = TauCeti.Real.erf (|g| / √2) := by rfl
/-- Truncated folded-Gaussian second-moment factor `φ₃(g)`. -/
noncomputable def phiThree (g : ℝ) : ℝ :=
  TauCeti.Real.erf (|g| / √2) - 2 * Real.exp (-|g| ^ 2 / 2) * |g| / √(2 * Real.pi)
/-- Unfolding definition of `phiThree`. -/
theorem phiThree_def (g : ℝ) : phiThree g =
    TauCeti.Real.erf (|g| / √2) - 2 * Real.exp (-|g| ^ 2 / 2) * |g| / √(2 * Real.pi) := by rfl
/-- Combinatorial order-statistic prefactor `φ₂(l; d) = l * C(⌊d / 2⌋ + l, l)`. -/
def phiTwo (l d : ℕ) : ℕ := l * Nat.choose (d / 2 + l) l
/-- Unfolding definition of `phiTwo`. -/
theorem phiTwo_def (l d : ℕ) : phiTwo l d = l * Nat.choose (d / 2 + l) l := by rfl
/-- Expected sum `φ₁(l; d)` of the `l` smallest squared coordinates among `⌊d / 2⌋ + l`
independent standard Gaussian variables. -/
noncomputable def orderStatSqMoment (l d : ℕ) : ℝ :=
  ∫ g : Fin (d / 2 + l) → ℝ, (∑ k : Fin l,
    (TauCeti.orderStatistic ⟨k.1, Nat.lt_of_lt_of_le k.2 (Nat.le_add_left l (d / 2))⟩
      (fun r ↦ |g r|)) ^ 2) ∂(Measure.pi fun _ ↦ gaussianReal 0 1)
/-- Unfolding definition of `orderStatSqMoment`. -/
theorem orderStatSqMoment_def (l d : ℕ) : orderStatSqMoment l d =
    ∫ g : Fin (d / 2 + l) → ℝ, (∑ k : Fin l,
      (TauCeti.orderStatistic ⟨k.1, Nat.lt_of_lt_of_le k.2 (Nat.le_add_left l (d / 2))⟩
        (fun r ↦ |g r|)) ^ 2) ∂(Measure.pi fun _ ↦ gaussianReal 0 1) := by rfl
/-- One-dimensional integral representation of `φ₁(l; d)` via `phiTwo`, `phiThree`, `phiFour`. -/
noncomputable def phiOneIntegral (l d : ℕ) : ℝ :=
  (phiTwo l d : ℝ) * (1 / √(2 * Real.pi)) * ∫ g : ℝ,
    (((l - 1 : ℕ) : ℝ) * phiThree g * phiFour g ^ (l - 2) + g ^ 2 * phiFour g ^ (l - 1)) *
      (1 - phiFour g) ^ (d / 2) * Real.exp (-g ^ 2 / 2)
/-- Unfolding definition of `phiOneIntegral`. -/
theorem phiOneIntegral_def (l d : ℕ) : phiOneIntegral l d =
    (phiTwo l d : ℝ) * (1 / √(2 * Real.pi)) * ∫ g : ℝ,
      (((l - 1 : ℕ) : ℝ) * phiThree g * phiFour g ^ (l - 2) + g ^ 2 * phiFour g ^ (l - 1)) *
        (1 - phiFour g) ^ (d / 2) * Real.exp (-g ^ 2 / 2) := by rfl
/-- Closed-form Random Duality Theory upper bound `ĉ(d; sign)` on the `n`-scaled capacity. -/
noncomputable def rdtCapacityUpperBound (d : ℕ) : ℝ :=
  1 / ((1 / (2 : ℝ) ^ d) * ∑ l ∈ Finset.Icc 1 ((d + 1) / 2),
    (Nat.choose d ((d + 1) / 2 - l) : ℝ) * phiOneIntegral l d)
/-- Unfolding definition of `rdtCapacityUpperBound`. -/
theorem rdtCapacityUpperBound_def (d : ℕ) : rdtCapacityUpperBound d =
    1 / ((1 / (2 : ℝ) ^ d) * ∑ l ∈ Finset.Icc 1 ((d + 1) / 2),
      (Nat.choose d ((d + 1) / 2 - l) : ℝ) * phiOneIntegral l d) := by rfl
/-- Auxiliary Gaussian integral constant `φ_g^{(1)}` appearing in the `d = 3` capacity formula. -/
noncomputable def phiGOne : ℝ :=
  (1 / √(2 * Real.pi)) * ∫ g : ℝ, g ^ 2 * TauCeti.Real.erfc (|g| / √2) * Real.exp (-g ^ 2 / 2)
/-- Unfolding definition of `phiGOne`. -/
theorem phiGOne_def : phiGOne =
    (1 / √(2 * Real.pi)) * ∫ g : ℝ,
      g ^ 2 * TauCeti.Real.erfc (|g| / √2) * Real.exp (-g ^ 2 / 2) := by rfl
/-- Auxiliary Gaussian integral constant `φ_g^{(2)}` appearing in the `d = 3` capacity formula. -/
noncomputable def phiGTwo : ℝ :=
  (1 / √(2 * Real.pi)) * ∫ g : ℝ,
    (TauCeti.Real.erf (|g| / √2) - 2 * Real.exp (-|g| ^ 2 / 2) * |g| / √(2 * Real.pi) +
      g ^ 2 * TauCeti.Real.erf (|g| / √2)) * TauCeti.Real.erfc (|g| / √2) * Real.exp (-g ^ 2 / 2)
/-- Unfolding definition of `phiGTwo`. -/
theorem phiGTwo_def : phiGTwo = (1 / √(2 * Real.pi)) * ∫ g : ℝ,
    (TauCeti.Real.erf (|g| / √2) - 2 * Real.exp (-|g| ^ 2 / 2) * |g| / √(2 * Real.pi) +
      g ^ 2 * TauCeti.Real.erf (|g| / √2)) * TauCeti.Real.erfc (|g| / √2) *
      Real.exp (-g ^ 2 / 2) := by rfl
/-- Explicit single-integral Random Duality Theory memory capacity upper bound `ĉ(3; sign)`. -/
noncomputable def rdtCapacityUpperBoundThree : ℝ :=
  4 / ((3 / √(2 * Real.pi)) * ∫ g : ℝ,
    (g ^ 2 + (1 + g ^ 2) * TauCeti.Real.erf (|g| / √2) -
      2 * Real.exp (-|g| ^ 2 / 2) * |g| / √(2 * Real.pi)) *
    TauCeti.Real.erfc (|g| / √2) * Real.exp (-g ^ 2 / 2))
/-- Unfolding definition of `rdtCapacityUpperBoundThree`. -/
theorem rdtCapacityUpperBoundThree_def : rdtCapacityUpperBoundThree =
    4 / ((3 / √(2 * Real.pi)) * ∫ g : ℝ,
      (g ^ 2 + (1 + g ^ 2) * TauCeti.Real.erf (|g| / √2) -
        2 * Real.exp (-|g| ^ 2 / 2) * |g| / √(2 * Real.pi)) *
      TauCeti.Real.erfc (|g| / √2) * Real.exp (-g ^ 2 / 2)) := by rfl

end Papers.arxiv_2312_08244
