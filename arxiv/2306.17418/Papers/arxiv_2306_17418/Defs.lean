module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yajing Liu, Christina M Cole, Chris
   Peterson, Michael Kirby, "ReLU Neural Networks, Polyhedral Decompositions, and Persistent
   Homology", arXiv:2306.17418, https://arxiv.org/abs/2306.17418v1. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Approximation.BarronRidge
public import PaperLib.Optimization.LatticeFree.Polyhedron
public import TauCeti.Geometry.Neuromanifold.MLP.Basic
public import TauCeti.Topology.PL.Map

/-!
# ReLU Feedforward Neural Networks, Binary Activation Vectors, and Polyhedral Models

Formalizes the `(L + 1)`-layer ReLU feedforward neural network architecture, coordinatewise ReLU
maps, binary activation vectors, effective layerwise linear models, closed activation polyhedra,
strict activation fibers, and cellwise affine realizations from Sections 2.1–2.3 of
Liu–Cole–Peterson–Kirby (`arXiv:2306.17418v1`, `arXiv.tex`).

## Main declarations

- **Architecture & evaluation**: `reluMLPSpec`, `continuous_reluActivation`,
  `isPiecewiseAffineOn_reluActivation`, `ReluFFNN`, `ReluFFNN.layerOutput`,
  `ReluFFNN.preActivation`, `ReluFFNN.layerOutput_succ_apply_relu`, `ReluFFNN.eval`,
  `ReluFFNN.eval_eq`.
- **Hidden nodes & binary vectors**: `ReluFFNN.HiddenNode`,
  `ReluFFNN.totalHiddenNodes`, `ReluFFNN.hiddenNodeEquiv`, `ReluFFNN.layerBitVec`,
  `ReluFFNN.bitVec`, `bitToReal`, `ReluFFNN.bitVecReal`, `ReluFFNN.layerOutput_succ_eq_ite_bitVec`,
  `ReluFFNN.card_bitPattern`, `ReluFFNN.ncard_range_bitVec_le`, `ReluFFNN.convex_bitVecFiber`.
- **Effective weights, polyhedra & piecewise-affine maps**: `signOfBit`,
  `ReluFFNN.effectivePrefixWeight`, `ReluFFNN.effectivePrefixBias`,
  `ReluFFNN.effectiveHiddenWeight`, `ReluFFNN.effectiveHiddenBias`, `ReluFFNN.constraintRow`,
  `ReluFFNN.constraintRHS`, `ReluFFNN.polyhedron`, `ReluFFNN.isConvexPolyhedron_polyhedron`,
  `ReluFFNN.ncard_range_polyhedron_le`, `ReluFFNN.iUnion_polyhedron_eq_univ`,
  `ReluFFNN.preActivation_eq_of_mem_polyhedron`, `ReluFFNN.layerOutput_succ_eq_of_mem_polyhedron`,
  `ReluFFNN.pieceAffineMap`, `ReluFFNN.eval_eq_pieceAffineMap_of_mem_polyhedron`,
  `ReluFFNN.pieceAffineMap_eq_on_inter_polyhedron`, `ReluFFNN.isPiecewiseAffineOn_eval`,
  `ReluFFNN.continuous_eval`.

## Source correspondence

- Section 2.1 (`\label{sec:not-and-def}`,
  `arXiv.tex` lines 147–180): `reluMLPSpec`, `ReluFFNN`, `TauCeti.Neuromanifold.reluActivation`,
  `continuous_reluActivation`, `isPiecewiseAffineOn_reluActivation`, `ReluFFNN.layerOutput`,
  `ReluFFNN.preActivation`, `ReluFFNN.eval`, `ReluFFNN.layerOutput_succ_apply`, `ReluFFNN.eval_eq`.
- Section 2.2 (`\label{subsec:bitvec}`,
  `arXiv.tex` lines 182–203): `ReluFFNN.HiddenNode`, `ReluFFNN.totalHiddenNodes`,
  `ReluFFNN.hiddenNodeEquiv`, `ReluFFNN.layerBitVec`, `ReluFFNN.bitVec`, `bitToReal`,
  `ReluFFNN.bitVecReal`, `ReluFFNN.layerOutput_succ_eq_ite_bitVec`, `ReluFFNN.card_bitPattern`,
  `ReluFFNN.ncard_range_bitVec_le`, `ReluFFNN.convex_bitVecFiber`.
- Section 2.3 (`\label{ineq:layer1}`,
  `arXiv.tex` lines 205–315): `signOfBit`, `ReluFFNN.effectiveHiddenWeight`,
  `ReluFFNN.effectiveHiddenBias`, `ReluFFNN.mem_polyhedron_iff_diagonal_mulVec_le`,
  `ReluFFNN.polyhedron`, `ReluFFNN.ncard_range_polyhedron_le`, `ReluFFNN.pieceAffineMap`,
  `ReluFFNN.isPiecewiseAffineOn_eval`, `ReluFFNN.continuous_eval`.

## Formalization notes

In Section 2.2 (`arXiv.tex` line 202), strict activation fibers `{x' | s(x') = s(x)}` are convex
(`ReluFFNN.convex_bitVecFiber`) but need not be closed; Section 2.3
replaces strict `>` constraints by closed half-spaces `Ax ≤ c` (`ReluFFNN.polyhedron`), which are
closed convex polyhedra covering `ℝ^m`. See `Papers/arxiv_2306_17418/README.md` (`## Formalization
Notes`) and `Papers/arxiv_2306_17418/ActivationRegions.lean` for the counterexample and closure
theorem.
-/

public section

noncomputable section
open Set Filter Topology Matrix
open scoped BigOperators

namespace Papers.arxiv_2306_17418

/-! ### 1. ReLU Feedforward Neural Networks -/

/-- MLP specification of depth `L + 1` over `ℝ` with `L` hidden ReLU layers and affine output. -/
@[expose] def reluMLPSpec (L : ℕ) (width : Fin (L + 2) → ℕ) :
    TauCeti.Neuromanifold.MLPSpec ℝ (L + 1) := ⟨width, fun _ ↦ Real.relu⟩

lemma reluMLPSpec_def (L : ℕ) (width : Fin (L + 2) → ℕ) :
    reluMLPSpec L width = ⟨width, fun _ ↦ Real.relu⟩ := rfl

@[simp, grind =] lemma reluMLPSpec_width (L : ℕ) (width : Fin (L + 2) → ℕ) :
    (reluMLPSpec L width).width = width := rfl

@[simp, grind =] lemma reluMLPSpec_activation (L : ℕ) (width : Fin (L + 2) → ℕ) (i : Fin L) :
    (reluMLPSpec L width).activation i = Real.relu := rfl

lemma layerActivation_reluMLPSpec_castSucc (L : ℕ) (width : Fin (L + 2) → ℕ) (i : Fin L) :
    (reluMLPSpec L width).layerActivation i.castSucc = Real.relu := by
  rw [(reluMLPSpec L width).layerActivation_castSucc, reluMLPSpec_activation]

lemma layerActivation_reluMLPSpec_last (L : ℕ) (width : Fin (L + 2) → ℕ) :
    (reluMLPSpec L width).layerActivation (Fin.last L) = id :=
  (reluMLPSpec L width).layerActivation_last

/-- The coordinatewise ReLU map `TauCeti.Neuromanifold.reluActivation ()` on `Fin d → ℝ` is
continuous. -/
theorem continuous_reluActivation {d : ℕ} :
    Continuous (TauCeti.Neuromanifold.reluActivation () : (Fin d → ℝ) → Fin d → ℝ) :=
  continuous_pi fun j ↦ by
    have h : (fun v : Fin d → ℝ ↦ TauCeti.Neuromanifold.reluActivation () v j) =
        fun v ↦ Real.relu (v j) := funext fun v ↦ by
      rw [TauCeti.Neuromanifold.reluActivation_apply, Real.relu_def]
    rw [h]; exact Real.continuous_relu.comp (continuous_apply j)

/-- The coordinatewise ReLU map `TauCeti.Neuromanifold.reluActivation ()` on `Fin d → ℝ` is
piecewise affine on `Set.univ`. -/
theorem isPiecewiseAffineOn_reluActivation {d : ℕ} :
    TauCeti.IsPiecewiseAffineOn
      (TauCeti.Neuromanifold.reluActivation () : (Fin d → ℝ) → Fin d → ℝ) Set.univ := by
  let g : (Fin d → Bool) → Fin d → ((Fin d → ℝ) →ᴬ[ℝ] ℝ) := fun s j ↦
    if s j then (-ContinuousLinearMap.proj j).toContinuousAffineMap
    else (ContinuousLinearMap.proj j).toContinuousAffineMap
  let C : (Fin d → Bool) → Set (Fin d → ℝ) := fun s ↦ {v | ∀ j, g s j v ≤ 0}
  let A : (Fin d → Bool) → ((Fin d → ℝ) →ᴬ[ℝ] (Fin d → ℝ)) := fun s ↦
    (ContinuousLinearMap.pi fun j ↦
      if s j then ContinuousLinearMap.proj j else 0).toContinuousAffineMap
  refine TauCeti.isPiecewiseAffineOn_of_finite (ι := Fin d → Bool) (C := C) (A := A)
    (fun s ↦ TauCeti.isConvexPolyhedron_setOf_forall (g s)) ?_ ?_
  · intro v _; refine mem_iUnion.mpr ⟨fun j ↦ decide (0 ≤ v j), fun j ↦ ?_⟩
    by_cases hv : 0 ≤ v j <;> [simp [g, hv]; simp [g, hv, le_of_not_ge hv]]
  · intro s v ⟨_, hv⟩; ext j; have hj := hv j
    rw [TauCeti.Neuromanifold.reluActivation_apply, ← Real.relu_def]
    cases hs : s j
    · simp only [g, hs, Bool.false_eq_true, ↓reduceIte,
        ContinuousLinearMap.coe_toContinuousAffineMap, ContinuousLinearMap.proj_apply] at hj
      simp [A, hs, Real.relu_of_nonpos hj]
    · simp only [g, hs, ↓reduceIte, ContinuousLinearMap.coe_toContinuousAffineMap,
        neg_apply, ContinuousLinearMap.proj_apply, neg_nonpos] at hj
      simp [A, hs, Real.relu_of_nonneg hj]

/-- An `(L + 1)`-layer ReLU feedforward neural network over `TauCeti.Neuromanifold.MLPSpec`. -/
@[ext] structure ReluFFNN (L : ℕ) where
  /-- Layer widths `h_0, h_1, …, h_L, h_{L+1}` from input layer `0` to output layer `L + 1`. -/
  width : Fin (L + 2) → ℕ
  /-- Affine layer parameters `(W_k, b_k)` for `k : Fin (L + 1)`. -/
  params : (reluMLPSpec L width).Parameters

namespace ReluFFNN

section Architecture
variable {L : ℕ} (N : ReluFFNN L)

/-- Input space dimension `m = h_0`. -/
abbrev inputDim : ℕ := N.width 0
lemma inputDim_def : N.inputDim = N.width 0 := rfl

/-- Output space dimension `n = h_{L+1}`. -/
abbrev outputDim : ℕ := N.width (Fin.last (L + 1))
lemma outputDim_def : N.outputDim = N.width (Fin.last (L + 1)) := rfl

/-- Number of hidden nodes `h_{i+1}` in hidden layer `i : Fin L`. -/
abbrev hiddenWidth (i : Fin L) : ℕ := N.width i.castSucc.succ
lemma hiddenWidth_def (i : Fin L) : N.hiddenWidth i = N.width i.castSucc.succ := rfl

/-- Weight matrix `W_{k+1}` of layer `k : Fin (L + 1)`. -/
@[expose] def weight (k : Fin (L + 1)) :
    Matrix (Fin (N.width k.succ)) (Fin (N.width k.castSucc)) ℝ := (N.params k).1
lemma weight_def (k : Fin (L + 1)) : N.weight k = (N.params k).1 := rfl

/-- Bias vector `b_{k+1}` of layer `k : Fin (L + 1)`. -/
@[expose] def bias (k : Fin (L + 1)) : Fin (N.width k.succ) → ℝ := (N.params k).2
lemma bias_def (k : Fin (L + 1)) : N.bias k = (N.params k).2 := rfl

/-- Hidden weight matrix `W_{i+1}` entering hidden layer `i : Fin L`. -/
@[expose] def hiddenWeight (i : Fin L) :
    Matrix (Fin (N.hiddenWidth i)) (Fin (N.width i.castSucc.castSucc)) ℝ := N.weight i.castSucc
lemma hiddenWeight_def (i : Fin L) : N.hiddenWeight i = N.weight i.castSucc := rfl

/-- Hidden bias vector `b_{i+1}` of hidden layer `i : Fin L`. -/
@[expose] def hiddenBias (i : Fin L) : Fin (N.hiddenWidth i) → ℝ := N.bias i.castSucc
lemma hiddenBias_def (i : Fin L) : N.hiddenBias i = N.bias i.castSucc := rfl

/-- Affine weight matrix `W_{L+1}` of the output layer. -/
@[expose] def outputWeight :
    Matrix (Fin N.outputDim) (Fin (N.width (Fin.last L).castSucc)) ℝ := N.weight (Fin.last L)
lemma outputWeight_def : N.outputWeight = N.weight (Fin.last L) := rfl

/-- Affine bias vector `b_{L+1}` of the output layer. -/
@[expose] def outputBias : Fin N.outputDim → ℝ := N.bias (Fin.last L)
lemma outputBias_def : N.outputBias = N.bias (Fin.last L) := rfl

/-- Transition weight matrix `W_{i+2}` from hidden layer `i` to hidden layer `i + 1`. -/
@[expose] def succHiddenWeight {L' : ℕ} (M : ReluFFNN (L' + 1)) (i : Fin L') :
    Matrix (Fin (M.hiddenWidth i.succ)) (Fin (M.hiddenWidth i.castSucc)) ℝ := M.hiddenWeight i.succ
lemma succHiddenWeight_def {L' : ℕ} (M : ReluFFNN (L' + 1)) (i : Fin L') :
    M.succHiddenWeight i = M.hiddenWeight i.succ := rfl

/-- Output weight matrix `W_{L'+2}` typed from the final hidden layer `Fin.last L'`. -/
@[expose] def lastHiddenOutputWeight {L' : ℕ} (M : ReluFFNN (L' + 1)) :
    Matrix (Fin M.outputDim) (Fin (M.hiddenWidth (Fin.last L'))) ℝ := M.outputWeight
lemma lastHiddenOutputWeight_def {L' : ℕ} (M : ReluFFNN (L' + 1)) :
    M.lastHiddenOutputWeight = M.outputWeight := rfl

/-- Post-activation output `F_k(x)` at layer `k : Fin (L + 1)`. -/
@[expose] def layerOutput (k : Fin (L + 1)) (x : Fin N.inputDim → ℝ) :
    Fin (N.width k.castSucc) → ℝ :=
  (reluMLPSpec L N.width).evalPrefix N.params x k.castSucc
lemma layerOutput_def (k : Fin (L + 1)) (x : Fin N.inputDim → ℝ) :
    N.layerOutput k x = (reluMLPSpec L N.width).evalPrefix N.params x k.castSucc := rfl

@[simp, grind =] lemma layerOutput_zero (x : Fin N.inputDim → ℝ) : N.layerOutput 0 x = x :=
  (reluMLPSpec L N.width).evalPrefix_zero N.params x

lemma layerOutput_castSucc_zero {L' : ℕ} (M : ReluFFNN (L' + 1))
    (x : Fin M.inputDim → ℝ) : M.layerOutput (0 : Fin (L' + 1)).castSucc x = x :=
  M.layerOutput_zero x

/-- Pre-activation affine vector `W_{i+1} F_i(x) + b_{i+1}` at hidden layer `i : Fin L`. -/
@[expose] def preActivation (i : Fin L) (x : Fin N.inputDim → ℝ) : Fin (N.hiddenWidth i) → ℝ :=
  N.hiddenWeight i *ᵥ N.layerOutput i.castSucc x + N.hiddenBias i
lemma preActivation_def (i : Fin L) (x : Fin N.inputDim → ℝ) :
    N.preActivation i x = N.hiddenWeight i *ᵥ N.layerOutput i.castSucc x + N.hiddenBias i := rfl

@[simp, grind =] lemma preActivation_apply (i : Fin L) (x : Fin N.inputDim → ℝ)
    (j : Fin (N.hiddenWidth i)) : N.preActivation i x j =
      N.hiddenWeight i j ⬝ᵥ N.layerOutput i.castSucc x + N.hiddenBias i j := rfl

lemma preActivation_zero_apply {L' : ℕ} (M : ReluFFNN (L' + 1))
    (x : Fin M.inputDim → ℝ) (j : Fin (M.hiddenWidth 0)) :
    M.preActivation 0 x j = M.hiddenWeight 0 j ⬝ᵥ x + M.hiddenBias 0 j := by
  rw [preActivation_apply, M.layerOutput_castSucc_zero]

/-- Recursive formula `F_{i+1}(x) = ReLU(W_{i+1} F_i(x) + b_{i+1})` for hidden layer outputs. -/
@[simp] theorem layerOutput_succ (i : Fin L) (x : Fin N.inputDim → ℝ) :
    N.layerOutput i.succ x =
      TauCeti.Neuromanifold.reluActivation () (N.preActivation i x) := by
  have h1 : N.layerOutput i.succ x = fun j ↦ Real.relu (N.preActivation i x j) :=
    ((reluMLPSpec L N.width).evalPrefix_succ N.params x i.castSucc).trans <| by
      rw [layerActivation_reluMLPSpec_castSucc]; rfl
  rw [h1]; ext j; rw [TauCeti.Neuromanifold.reluActivation_apply, Real.relu_def]

/-- Coordinatewise `ReLU` formula `F_{i+1}(x)_j = ReLU(preActivation i x j)`. -/
theorem layerOutput_succ_apply_relu (i : Fin L) (x : Fin N.inputDim → ℝ)
    (j : Fin (N.hiddenWidth i)) :
    N.layerOutput i.succ x j = Real.relu (N.preActivation i x j) := by
  rw [layerOutput_succ, TauCeti.Neuromanifold.reluActivation_apply, Real.relu_def]

/-- Coordinatewise `max 0` formula `F_{i+1}(x)_j = max 0 (w_{i+1,j} ⬝ᵥ F_i(x) + b_{i+1,j})`. -/
theorem layerOutput_succ_apply (i : Fin L) (x : Fin N.inputDim → ℝ) (j : Fin (N.hiddenWidth i)) :
    N.layerOutput i.succ x j =
      max 0 (N.hiddenWeight i j ⬝ᵥ N.layerOutput i.castSucc x + N.hiddenBias i j) := by
  rw [layerOutput_succ_apply_relu, Real.relu_def, preActivation_apply]

/-- Realization map `F : ℝ^m → ℝ^n` of the `(L + 1)`-layer ReLU feedforward neural network. -/
@[expose] def eval (x : Fin N.inputDim → ℝ) : Fin N.outputDim → ℝ :=
  (reluMLPSpec L N.width).realize N.params x
lemma eval_def (x : Fin N.inputDim → ℝ) :
    N.eval x = (reluMLPSpec L N.width).realize N.params x := rfl

/-- Output layer decomposition `F(x) = W_{L+1} F_L(x) + b_{L+1}`. -/
theorem eval_eq (x : Fin N.inputDim → ℝ) :
    N.eval x = N.outputWeight *ᵥ N.layerOutput (Fin.last L) x + N.outputBias :=
  (reluMLPSpec L N.width).realize_succ N.params x
end Architecture

end ReluFFNN

/-! ### 2. Hidden Nodes and Binary Activation Vectors -/

/-- Embedding of `Bool` into `ℝ` sending `true ↦ 1` and `false ↦ 0`. -/
@[expose] def bitToReal (b : Bool) : ℝ := if b then 1 else 0
lemma bitToReal_def (b : Bool) : bitToReal b = if b then 1 else 0 := rfl
@[simp, grind =] lemma bitToReal_true : bitToReal true = 1 := rfl
@[simp, grind =] lemma bitToReal_false : bitToReal false = 0 := rfl
lemma bitToReal_nonneg (b : Bool) : 0 ≤ bitToReal b := by cases b <;> norm_num [bitToReal_def]

namespace ReluFFNN

section BitVectors
variable {L : ℕ} (N : ReluFFNN L)

/-- Canonical index type `(i, j)` of all hidden nodes across layers `i : Fin L`. -/
abbrev HiddenNode : Type := Σ i : Fin L, Fin (N.hiddenWidth i)

/-- Total number of hidden nodes `h = ∑_{i=1}^L h_i`. -/
@[expose] def totalHiddenNodes : ℕ := ∑ i : Fin L, N.hiddenWidth i
lemma totalHiddenNodes_def : N.totalHiddenNodes = ∑ i : Fin L, N.hiddenWidth i := rfl

/-- The cardinality of `N.HiddenNode` equals `N.totalHiddenNodes`. -/
theorem card_hiddenNode : Fintype.card N.HiddenNode = N.totalHiddenNodes := by
  simp [HiddenNode, totalHiddenNodes_def]

/-- Canonical layer-stacked equivalence between `N.HiddenNode` and `Fin N.totalHiddenNodes`. -/
def hiddenNodeEquiv : N.HiddenNode ≃ Fin N.totalHiddenNodes := _root_.finSigmaFinEquiv

/-- Binary activation vector `s_i(x)` at hidden layer `i : Fin L`. -/
@[expose] def layerBitVec (i : Fin L) (x : Fin N.inputDim → ℝ) : Fin (N.hiddenWidth i) → Bool :=
  fun j ↦ decide (0 < N.preActivation i x j)
lemma layerBitVec_def (i : Fin L) (x : Fin N.inputDim → ℝ) :
    N.layerBitVec i x = fun j ↦ decide (0 < N.preActivation i x j) := rfl

@[simp, grind =] lemma layerBitVec_apply (i : Fin L) (x : Fin N.inputDim → ℝ)
    (j : Fin (N.hiddenWidth i)) : N.layerBitVec i x j = decide (0 < N.preActivation i x j) := rfl

/-- Stacked binary activation pattern `s(x) : N.HiddenNode → Bool` across all hidden nodes. -/
@[expose] def bitVec (x : Fin N.inputDim → ℝ) : N.HiddenNode → Bool :=
  fun p ↦ N.layerBitVec p.1 x p.2
lemma bitVec_def (x : Fin N.inputDim → ℝ) : N.bitVec x = fun p ↦ N.layerBitVec p.1 x p.2 := rfl

@[simp, grind =] lemma bitVec_apply (x : Fin N.inputDim → ℝ) (i : Fin L)
    (j : Fin (N.hiddenWidth i)) : N.bitVec x ⟨i, j⟩ = decide (0 < N.preActivation i x j) := rfl

@[simp] lemma bitVec_eq_true_iff {x : Fin N.inputDim → ℝ} {p : N.HiddenNode} :
    N.bitVec x p = true ↔ 0 < N.preActivation p.1 x p.2 := decide_eq_true_iff

@[simp] lemma bitVec_eq_false_iff {x : Fin N.inputDim → ℝ} {p : N.HiddenNode} :
    N.bitVec x p = false ↔ N.preActivation p.1 x p.2 ≤ 0 := by
  rw [← Bool.not_eq_true, bitVec_eq_true_iff, not_lt]

lemma bitVec_mk_eq_true_iff {x : Fin N.inputDim → ℝ} {i : Fin L} {j : Fin (N.hiddenWidth i)} :
    N.bitVec x ⟨i, j⟩ = true ↔ 0 < N.preActivation i x j := decide_eq_true_iff

lemma bitVec_mk_eq_false_iff {x : Fin N.inputDim → ℝ} {i : Fin L} {j : Fin (N.hiddenWidth i)} :
    N.bitVec x ⟨i, j⟩ = false ↔ N.preActivation i x j ≤ 0 := N.bitVec_eq_false_iff (p := ⟨i, j⟩)

/-- Stacked `{0, 1}`-valued binary vector `s(x) ∈ ℝ^h` indexed by `Fin N.totalHiddenNodes`. -/
@[expose] def bitVecReal (x : Fin N.inputDim → ℝ) : Fin N.totalHiddenNodes → ℝ :=
  fun k ↦ bitToReal (N.bitVec x (N.hiddenNodeEquiv.symm k))
lemma bitVecReal_def (x : Fin N.inputDim → ℝ) :
    N.bitVecReal x = fun k ↦ bitToReal (N.bitVec x (N.hiddenNodeEquiv.symm k)) := rfl

@[simp, grind =] lemma bitVecReal_apply (x : Fin N.inputDim → ℝ) (k : Fin N.totalHiddenNodes) :
    N.bitVecReal x k = bitToReal (N.bitVec x (N.hiddenNodeEquiv.symm k)) := rfl

lemma bitVecReal_hiddenNodeEquiv (x : Fin N.inputDim → ℝ) (p : N.HiddenNode) :
    N.bitVecReal x (N.hiddenNodeEquiv p) = bitToReal (N.bitVec x p) := by simp

/-- `N.layerOutput i.succ x j` equals `N.preActivation i x j` when `N.bitVec x ⟨i, j⟩ = true`, and
`0` otherwise. -/
theorem layerOutput_succ_eq_ite_bitVec (i : Fin L) (x : Fin N.inputDim → ℝ)
    (j : Fin (N.hiddenWidth i)) :
    N.layerOutput i.succ x j = if N.bitVec x ⟨i, j⟩ then N.preActivation i x j else 0 := by
  rw [layerOutput_succ_apply_relu]; cases hb : N.bitVec x ⟨i, j⟩
  · exact Real.relu_of_nonpos (N.bitVec_eq_false_iff.mp hb)
  · exact Real.relu_of_nonneg (N.bitVec_eq_true_iff.mp hb).le

/-- Scalar `bitToReal` form of `layerOutput_succ_eq_ite_bitVec`. -/
theorem layerOutput_succ_apply_eq_bitToReal_mul (i : Fin L) (x : Fin N.inputDim → ℝ)
    (j : Fin (N.hiddenWidth i)) :
    N.layerOutput i.succ x j = bitToReal (N.bitVec x ⟨i, j⟩) * N.preActivation i x j := by
  rw [layerOutput_succ_eq_ite_bitVec]; cases N.bitVec x ⟨i, j⟩ <;> simp

/-- There are `2 ^ h` binary patterns on the `h = N.totalHiddenNodes` hidden nodes. -/
theorem card_bitPattern : Fintype.card (N.HiddenNode → Bool) = 2 ^ N.totalHiddenNodes := by
  rw [Fintype.card_fun, Fintype.card_bool, N.card_hiddenNode]

/-- The number of binary activation vectors realized on `ℝ^m` is at most `2 ^ h`. -/
theorem ncard_range_bitVec_le : (Set.range N.bitVec).ncard ≤ 2 ^ N.totalHiddenNodes :=
  (Set.ncard_le_ncard (Set.subset_univ _) Set.finite_univ).trans_eq <| by
    rw [Set.ncard_univ, Nat.card_eq_fintype_card, N.card_bitPattern]
end BitVectors

end ReluFFNN

/-! ### 3. Sign Vectors, Effective Weights/Biases, and Closed Activation Polyhedra -/

/-- Sign encoding `s'_{i,j}` sending `true ↦ -1` and `false ↦ 1`. -/
@[expose] def signOfBit (b : Bool) : ℝ := if b then -1 else 1
lemma signOfBit_def (b : Bool) : signOfBit b = if b then -1 else 1 := rfl
@[simp, grind =] lemma signOfBit_true : signOfBit true = -1 := rfl
@[simp, grind =] lemma signOfBit_false : signOfBit false = 1 := rfl
@[simp, grind =] lemma signOfBit_not (b : Bool) : signOfBit (!b) = -signOfBit b := by
  cases b <;> norm_num
@[simp] lemma signOfBit_ne_zero (b : Bool) : signOfBit b ≠ 0 := by cases b <;> norm_num
@[simp] lemma signOfBit_mul_self (b : Bool) : signOfBit b * signOfBit b = 1 := by
  cases b <;> norm_num
lemma signOfBit_mul_nonpos_iff {b : Bool} {u : ℝ} :
    signOfBit b * u ≤ 0 ↔ (if b then 0 ≤ u else u ≤ 0) := by cases b <;> simp
lemma signOfBit_mul_neg_iff {b : Bool} {u : ℝ} :
    signOfBit b * u < 0 ↔ (if b then 0 < u else u < 0) := by cases b <;> simp

private lemma relu_eq_bitToReal_mul_of_signOfBit_nonpos {b : Bool} {u : ℝ}
    (h : signOfBit b * u ≤ 0) : Real.relu u = bitToReal b * u := by
  cases b
  · simp only [signOfBit_false, one_mul] at h; simp [Real.relu_of_nonpos h]
  · simp only [signOfBit_true, neg_mul, one_mul, neg_nonpos] at h; simp [Real.relu_of_nonneg h]

namespace ReluFFNN

section Polyhedra
variable {L : ℕ} (N : ReluFFNN L)

/-- Effective post-activation linear weight matrix from input `x` to layer `k` under `s`. -/
@[expose] def effectivePrefixWeight (s : N.HiddenNode → Bool) :
    (k : Fin (L + 1)) → Matrix (Fin (N.width k.castSucc)) (Fin N.inputDim) ℝ :=
  Fin.induction (1 : Matrix (Fin N.inputDim) (Fin N.inputDim) ℝ) fun i W ↦
    Matrix.diagonal (fun j ↦ bitToReal (s ⟨i, j⟩)) * (N.hiddenWeight i * W)

/-- Effective post-activation bias vector at layer `k` under `s`. -/
@[expose] def effectivePrefixBias (s : N.HiddenNode → Bool) :
    (k : Fin (L + 1)) → Fin (N.width k.castSucc) → ℝ :=
  Fin.induction (0 : Fin N.inputDim → ℝ) fun i b ↦
    Matrix.diagonal (fun j ↦ bitToReal (s ⟨i, j⟩)) *ᵥ (N.hiddenWeight i *ᵥ b + N.hiddenBias i)

/-- Effective pre-activation weight matrix `\hat{W}_{i+1} = W_{i+1} * effectivePrefixWeight s i`. -/
@[expose] def effectiveHiddenWeight (s : N.HiddenNode → Bool) (i : Fin L) :
    Matrix (Fin (N.hiddenWidth i)) (Fin N.inputDim) ℝ :=
  N.hiddenWeight i * N.effectivePrefixWeight s i.castSucc
lemma effectiveHiddenWeight_def (s : N.HiddenNode → Bool) (i : Fin L) :
    N.effectiveHiddenWeight s i = N.hiddenWeight i * N.effectivePrefixWeight s i.castSucc := rfl

/-- Effective pre-activation bias `\hat{b}_{i+1} = W_{i+1} *ᵥ effectivePrefixBias s i + b_{i+1}`. -/
@[expose] def effectiveHiddenBias (s : N.HiddenNode → Bool) (i : Fin L) :
    Fin (N.hiddenWidth i) → ℝ :=
  N.hiddenWeight i *ᵥ N.effectivePrefixBias s i.castSucc + N.hiddenBias i
lemma effectiveHiddenBias_def (s : N.HiddenNode → Bool) (i : Fin L) :
    N.effectiveHiddenBias s i =
      N.hiddenWeight i *ᵥ N.effectivePrefixBias s i.castSucc + N.hiddenBias i := rfl

@[simp, grind =] lemma effectivePrefixWeight_zero (s : N.HiddenNode → Bool) :
    N.effectivePrefixWeight s 0 = (1 : Matrix (Fin N.inputDim) (Fin N.inputDim) ℝ) := rfl

@[simp, grind =] lemma effectivePrefixBias_zero (s : N.HiddenNode → Bool) :
    N.effectivePrefixBias s 0 = (0 : Fin N.inputDim → ℝ) := rfl

@[simp] lemma effectivePrefixWeight_succ (s : N.HiddenNode → Bool) (i : Fin L) :
    N.effectivePrefixWeight s i.succ =
      Matrix.diagonal (fun j ↦ bitToReal (s ⟨i, j⟩)) * N.effectiveHiddenWeight s i := rfl

@[simp] lemma effectivePrefixBias_succ (s : N.HiddenNode → Bool) (i : Fin L) :
    N.effectivePrefixBias s i.succ =
      Matrix.diagonal (fun j ↦ bitToReal (s ⟨i, j⟩)) *ᵥ N.effectiveHiddenBias s i := rfl

/-- Base case `\hat{W}_1 = W_1` of the effective hidden weight recursion. -/
@[simp, grind =] theorem effectiveHiddenWeight_zero {L' : ℕ} (M : ReluFFNN (L' + 1))
    (s : M.HiddenNode → Bool) : M.effectiveHiddenWeight s 0 = M.hiddenWeight 0 :=
  Matrix.mul_one (M.hiddenWeight 0 : Matrix (Fin (M.hiddenWidth 0)) (Fin M.inputDim) ℝ)

/-- Base case `\hat{b}_1 = b_1` of the effective hidden bias recursion. -/
@[simp, grind =] theorem effectiveHiddenBias_zero {L' : ℕ} (M : ReluFFNN (L' + 1))
    (s : M.HiddenNode → Bool) : M.effectiveHiddenBias s 0 = M.hiddenBias 0 := by
  ext j; simp [effectiveHiddenBias_def, Matrix.mulVec, dotProduct]

/-- Layerwise recursion `\hat{W}_{i+2} = W_{i+2} \mathrm{diag}(s_{i+1}) \hat{W}_{i+1}`. -/
theorem effectiveHiddenWeight_succ {L' : ℕ} (M : ReluFFNN (L' + 1)) (s : M.HiddenNode → Bool)
    (i : Fin L') : M.effectiveHiddenWeight s i.succ =
      M.succHiddenWeight i * Matrix.diagonal (fun j ↦ bitToReal (s ⟨i.castSucc, j⟩)) *
        M.effectiveHiddenWeight s i.castSucc := by rw [Matrix.mul_assoc]; rfl

/-- Layerwise recursion `\hat{b}_{i+2} = W_{i+2} (\mathrm{diag}(s_{i+1}) \hat{b}_{i+1}) + b_{i+2}`.
-/
theorem effectiveHiddenBias_succ {L' : ℕ} (M : ReluFFNN (L' + 1)) (s : M.HiddenNode → Bool)
    (i : Fin L') : M.effectiveHiddenBias s i.succ =
      M.succHiddenWeight i *ᵥ (Matrix.diagonal (fun j ↦ bitToReal (s ⟨i.castSucc, j⟩)) *ᵥ
        M.effectiveHiddenBias s i.castSucc) + M.hiddenBias i.succ := rfl

/-- `N.effectivePrefixWeight s k` depends only on the bits of `s` strictly below layer `k`. -/
theorem effectivePrefixWeight_congr {s₁ s₂ : N.HiddenNode → Bool} {k : Fin (L + 1)}
    (h : ∀ i : Fin L, i.castSucc < k → ∀ j, s₁ ⟨i, j⟩ = s₂ ⟨i, j⟩) :
    N.effectivePrefixWeight s₁ k = N.effectivePrefixWeight s₂ k := by
  induction k using Fin.induction with
  | zero => simp
  | succ i ih =>
    rw [effectivePrefixWeight_succ, effectivePrefixWeight_succ, effectiveHiddenWeight_def,
      effectiveHiddenWeight_def, ih fun i' hi' ↦ h i' (hi'.trans (Fin.castSucc_lt_succ ..))]
    congr 2; ext j; rw [h i (Fin.castSucc_lt_succ ..) j]

/-- `N.effectivePrefixBias s k` depends only on the bits of `s` strictly below layer `k`. -/
theorem effectivePrefixBias_congr {s₁ s₂ : N.HiddenNode → Bool} {k : Fin (L + 1)}
    (h : ∀ i : Fin L, i.castSucc < k → ∀ j, s₁ ⟨i, j⟩ = s₂ ⟨i, j⟩) :
    N.effectivePrefixBias s₁ k = N.effectivePrefixBias s₂ k := by
  induction k using Fin.induction with
  | zero => simp
  | succ i ih =>
    rw [effectivePrefixBias_succ, effectivePrefixBias_succ, effectiveHiddenBias_def,
      effectiveHiddenBias_def, ih fun i' hi' ↦ h i' (hi'.trans (Fin.castSucc_lt_succ ..))]
    congr 2; ext j; rw [h i (Fin.castSucc_lt_succ ..) j]

/-- `N.effectiveHiddenWeight s i` depends only on the bits of `s` in earlier hidden layers `< i`. -/
theorem effectiveHiddenWeight_congr {s₁ s₂ : N.HiddenNode → Bool} {i : Fin L}
    (h : ∀ i' : Fin L, i' < i → ∀ j, s₁ ⟨i', j⟩ = s₂ ⟨i', j⟩) :
    N.effectiveHiddenWeight s₁ i = N.effectiveHiddenWeight s₂ i := by
  rw [effectiveHiddenWeight_def, effectiveHiddenWeight_def,
    N.effectivePrefixWeight_congr fun i' hi' ↦ h i' (Fin.castSucc_lt_castSucc_iff.mp hi')]

/-- `N.effectiveHiddenBias s i` depends only on the bits of `s` in earlier hidden layers `< i`. -/
theorem effectiveHiddenBias_congr {s₁ s₂ : N.HiddenNode → Bool} {i : Fin L}
    (h : ∀ i' : Fin L, i' < i → ∀ j, s₁ ⟨i', j⟩ = s₂ ⟨i', j⟩) :
    N.effectiveHiddenBias s₁ i = N.effectiveHiddenBias s₂ i := by
  rw [effectiveHiddenBias_def, effectiveHiddenBias_def,
    N.effectivePrefixBias_congr fun i' hi' ↦ h i' (Fin.castSucc_lt_castSucc_iff.mp hi')]

/-- Linear constraint normal row `a_p = s'_p • \hat{w}_p` at hidden node `p : N.HiddenNode`. -/
@[expose] def constraintRow (s : N.HiddenNode → Bool) (p : N.HiddenNode) : Fin N.inputDim → ℝ :=
  signOfBit (s p) • N.effectiveHiddenWeight s p.1 p.2
lemma constraintRow_def (s : N.HiddenNode → Bool) (p : N.HiddenNode) :
    N.constraintRow s p = signOfBit (s p) • N.effectiveHiddenWeight s p.1 p.2 := rfl

@[simp] lemma constraintRow_ne_zero_iff {s : N.HiddenNode → Bool} {p : N.HiddenNode} :
    N.constraintRow s p ≠ 0 ↔ N.effectiveHiddenWeight s p.1 p.2 ≠ 0 :=
  smul_ne_zero_iff.trans (and_iff_right (signOfBit_ne_zero (s p)))

/-- Right-hand side scalar `c_p = s'_p * (-\hat{b}_p)` at hidden node `p : N.HiddenNode`. -/
@[expose] def constraintRHS (s : N.HiddenNode → Bool) (p : N.HiddenNode) : ℝ :=
  signOfBit (s p) * (-N.effectiveHiddenBias s p.1 p.2)
lemma constraintRHS_def (s : N.HiddenNode → Bool) (p : N.HiddenNode) :
    N.constraintRHS s p = signOfBit (s p) * (-N.effectiveHiddenBias s p.1 p.2) := rfl

lemma constraintRow_dotProduct_le_iff {s : N.HiddenNode → Bool} {p : N.HiddenNode}
    {x : Fin N.inputDim → ℝ} : N.constraintRow s p ⬝ᵥ x ≤ N.constraintRHS s p ↔
      signOfBit (s p) *
        (N.effectiveHiddenWeight s p.1 p.2 ⬝ᵥ x + N.effectiveHiddenBias s p.1 p.2) ≤ 0 := by
  rw [constraintRow_def, constraintRHS_def, smul_dotProduct, smul_eq_mul]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

lemma constraintRow_dotProduct_lt_iff {s : N.HiddenNode → Bool} {p : N.HiddenNode}
    {x : Fin N.inputDim → ℝ} : N.constraintRow s p ⬝ᵥ x < N.constraintRHS s p ↔
      signOfBit (s p) *
        (N.effectiveHiddenWeight s p.1 p.2 ⬝ᵥ x + N.effectiveHiddenBias s p.1 p.2) < 0 := by
  rw [constraintRow_def, constraintRHS_def, smul_dotProduct, smul_eq_mul]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- Closed convex polyhedron `P_s = {x ∈ ℝ^m | A x ≤ c}` determined by binary pattern `s`. -/
@[expose] def polyhedron (s : N.HiddenNode → Bool) : Set (Fin N.inputDim → ℝ) :=
  Optimization.LatticeFree.halfspaceInter (N.constraintRow s) (N.constraintRHS s)
lemma polyhedron_def (s : N.HiddenNode → Bool) : N.polyhedron s =
    Optimization.LatticeFree.halfspaceInter (N.constraintRow s) (N.constraintRHS s) := rfl

@[simp, grind =] theorem mem_polyhedron_iff {s : N.HiddenNode → Bool} {x : Fin N.inputDim → ℝ} :
    x ∈ N.polyhedron s ↔ ∀ p : N.HiddenNode, N.constraintRow s p ⬝ᵥ x ≤ N.constraintRHS s p := by
  rw [polyhedron_def, Optimization.LatticeFree.mem_halfspaceInter_iff]

/-- Stacked matrix inequality characterization `A x ≤ c` of
`x ∈ N.polyhedron s`. -/
theorem mem_polyhedron_iff_mulVec_le {s : N.HiddenNode → Bool} {x : Fin N.inputDim → ℝ} :
    x ∈ N.polyhedron s ↔ Matrix.of (N.constraintRow s) *ᵥ x ≤ N.constraintRHS s := by
  rw [mem_polyhedron_iff, Pi.le_def]; rfl

/-- Layerwise diagonal sign-matrix characterization `\mathrm{diag}(s'_j)(\hat{W}_j x + \hat{b}_j)
≤ 0` of `x ∈ N.polyhedron s`. -/
theorem mem_polyhedron_iff_diagonal_mulVec_le {s : N.HiddenNode → Bool}
    {x : Fin N.inputDim → ℝ} : x ∈ N.polyhedron s ↔
      ∀ i : Fin L, Matrix.diagonal (fun j ↦ signOfBit (s ⟨i, j⟩)) *ᵥ
        (N.effectiveHiddenWeight s i *ᵥ x + N.effectiveHiddenBias s i) ≤ 0 := by
  rw [mem_polyhedron_iff, Sigma.forall]
  refine forall_congr' fun i ↦ ?_
  rw [Pi.le_def]
  refine forall_congr' fun j ↦ ?_
  rw [Matrix.mulVec_diagonal, Pi.zero_apply, Pi.add_apply, Matrix.mulVec,
    constraintRow_dotProduct_le_iff]

/-- Every activation region `N.polyhedron s` is a convex polyhedron. -/
theorem isConvexPolyhedron_polyhedron (s : N.HiddenNode → Bool) :
    TauCeti.IsConvexPolyhedron (N.polyhedron s) :=
  Optimization.LatticeFree.isConvexPolyhedron_halfspaceInter (N.constraintRow s) (N.constraintRHS s)

/-- Every activation region `N.polyhedron s` is convex. -/
theorem convex_polyhedron (s : N.HiddenNode → Bool) : Convex ℝ (N.polyhedron s) :=
  Optimization.LatticeFree.convex_halfspaceInter (N.constraintRow s) (N.constraintRHS s)

/-- Every activation region `N.polyhedron s` is closed. -/
theorem isClosed_polyhedron (s : N.HiddenNode → Bool) : IsClosed (N.polyhedron s) :=
  Optimization.LatticeFree.isClosed_halfspaceInter (N.constraintRow s) (N.constraintRHS s)

/-- The number of distinct polyhedra `N.polyhedron s` across all binary patterns is at most `2 ^ h`.
-/
theorem ncard_range_polyhedron_le : (Set.range N.polyhedron).ncard ≤ 2 ^ N.totalHiddenNodes := by
  rw [← Set.image_univ]; exact (Set.ncard_image_le Set.finite_univ).trans <| by
    rw [Set.ncard_univ, Nat.card_eq_fintype_card, N.card_bitPattern]

/-- On the entire closed polyhedron `N.polyhedron s`, every layer output `F_k(x)` agrees with the
effective prefix affine map `(effectivePrefixWeight s k, effectivePrefixBias s k)`. -/
theorem layerOutput_eq_of_mem_polyhedron {s : N.HiddenNode → Bool} {x : Fin N.inputDim → ℝ}
    (hx : x ∈ N.polyhedron s) (k : Fin (L + 1)) :
    N.layerOutput k x = N.effectivePrefixWeight s k *ᵥ x + N.effectivePrefixBias s k := by
  induction k using Fin.induction with
  | zero =>
    rw [layerOutput_zero]; change x = (1 : Matrix (Fin N.inputDim) (Fin N.inputDim) ℝ) *ᵥ x + 0
    rw [Matrix.one_mulVec, add_zero]
  | succ i ih =>
    have hpre : N.preActivation i x =
        N.effectiveHiddenWeight s i *ᵥ x + N.effectiveHiddenBias s i := by
      rw [preActivation_def, ih, Matrix.mulVec_add, Matrix.mulVec_mulVec,
        effectiveHiddenWeight_def, effectiveHiddenBias_def, add_assoc]
    ext j
    have hle : signOfBit (s ⟨i, j⟩) * (N.preActivation i x j) ≤ 0 := by
      have hp := (N.mem_polyhedron_iff.mp hx) ⟨i, j⟩; rw [constraintRow_dotProduct_le_iff] at hp
      have hprej : N.preActivation i x j =
          N.effectiveHiddenWeight s i j ⬝ᵥ x + N.effectiveHiddenBias s i j := congrFun hpre j
      rwa [hprej]
    rw [layerOutput_succ_apply_relu, relu_eq_bitToReal_mul_of_signOfBit_nonpos hle, hpre,
      effectivePrefixWeight_succ, effectivePrefixBias_succ, ← Matrix.mulVec_mulVec,
      ← Matrix.mulVec_add, Matrix.mulVec_diagonal]

/-- Every input `x` lies in the closed activation polyhedron of its own binary vector `N.bitVec x`.
-/
theorem mem_polyhedron_bitVec (x : Fin N.inputDim → ℝ) : x ∈ N.polyhedron (N.bitVec x) := by
  have hpref : ∀ k : Fin (L + 1), N.layerOutput k x =
      N.effectivePrefixWeight (N.bitVec x) k *ᵥ x + N.effectivePrefixBias (N.bitVec x) k := by
    intro k; induction k using Fin.induction with
    | zero =>
      rw [layerOutput_zero]; change x = (1 : Matrix (Fin N.inputDim) (Fin N.inputDim) ℝ) *ᵥ x + 0
      rw [Matrix.one_mulVec, add_zero]
    | succ i ih =>
      have hpre : N.preActivation i x =
          N.effectiveHiddenWeight (N.bitVec x) i *ᵥ x + N.effectiveHiddenBias (N.bitVec x) i := by
        rw [preActivation_def, ih, Matrix.mulVec_add, Matrix.mulVec_mulVec,
          effectiveHiddenWeight_def, effectiveHiddenBias_def, add_assoc]
      ext j; rw [layerOutput_succ_apply_eq_bitToReal_mul, hpre, effectivePrefixWeight_succ,
        effectivePrefixBias_succ, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_add,
        Matrix.mulVec_diagonal]
  rw [mem_polyhedron_iff]; rintro ⟨i, j⟩
  have hprej : N.effectiveHiddenWeight (N.bitVec x) i j ⬝ᵥ x +
      N.effectiveHiddenBias (N.bitVec x) i j = N.preActivation i x j := by
    have hpre : N.preActivation i x =
        N.effectiveHiddenWeight (N.bitVec x) i *ᵥ x + N.effectiveHiddenBias (N.bitVec x) i := by
      rw [preActivation_def, hpref i.castSucc, Matrix.mulVec_add, Matrix.mulVec_mulVec,
        effectiveHiddenWeight_def, effectiveHiddenBias_def, add_assoc]
    exact (congrFun hpre j).symm
  rw [constraintRow_dotProduct_le_iff, hprej, signOfBit_mul_nonpos_iff]
  cases hb : N.bitVec x ⟨i, j⟩
  · exact N.bitVec_eq_false_iff.mp hb
  · exact (N.bitVec_eq_true_iff.mp hb).le

/-- If `N.bitVec x = s`, then `x ∈ N.polyhedron s`. -/
theorem mem_polyhedron_of_bitVec_eq {x : Fin N.inputDim → ℝ} {s : N.HiddenNode → Bool}
    (h : N.bitVec x = s) : x ∈ N.polyhedron s := h ▸ N.mem_polyhedron_bitVec x

/-- The closed activation polyhedra `N.polyhedron s` cover the entire input space `ℝ^m`. -/
theorem iUnion_polyhedron_eq_univ : (⋃ s : N.HiddenNode → Bool, N.polyhedron s) = Set.univ :=
  Set.eq_univ_iff_forall.mpr fun x ↦ Set.mem_iUnion.mpr ⟨N.bitVec x, N.mem_polyhedron_bitVec x⟩

/-- For every `x ∈ N.polyhedron s`, `N.preActivation i x = \hat{W}_{i+1} x + \hat{b}_{i+1}`. -/
theorem preActivation_eq_of_mem_polyhedron {s : N.HiddenNode → Bool} {x : Fin N.inputDim → ℝ}
    (hx : x ∈ N.polyhedron s) (i : Fin L) :
    N.preActivation i x = N.effectiveHiddenWeight s i *ᵥ x + N.effectiveHiddenBias s i := by
  rw [preActivation_def, N.layerOutput_eq_of_mem_polyhedron hx i.castSucc, Matrix.mulVec_add,
    Matrix.mulVec_mulVec, effectiveHiddenWeight_def, effectiveHiddenBias_def, add_assoc]

/-- Coordinatewise form `N.preActivation i x j = \hat{w}_{i+1,j} ⬝ᵥ x + \hat{b}_{i+1,j}` on
`N.polyhedron s`. -/
theorem preActivation_apply_of_mem_polyhedron {s : N.HiddenNode → Bool} {x : Fin N.inputDim → ℝ}
    (hx : x ∈ N.polyhedron s) (i : Fin L) (j : Fin (N.hiddenWidth i)) :
    N.preActivation i x j = N.effectiveHiddenWeight s i j ⬝ᵥ x + N.effectiveHiddenBias s i j :=
  congrFun (N.preActivation_eq_of_mem_polyhedron hx i) j

/-- Every strict activation fiber `{x | N.bitVec x = s}` is convex in `ℝ^m` (an intersection of
open and closed affine half-spaces). -/
theorem convex_bitVecFiber (s : N.HiddenNode → Bool) :
    Convex ℝ {x : Fin N.inputDim → ℝ | N.bitVec x = s} := by
  intro x hx y hy a b ha hb hab
  have hxP : x ∈ N.polyhedron s := N.mem_polyhedron_of_bitVec_eq hx
  have hyP : y ∈ N.polyhedron s := N.mem_polyhedron_of_bitVec_eq hy
  have hzP : a • x + b • y ∈ N.polyhedron s := N.convex_polyhedron s hxP hyP ha hb hab
  ext p
  have hpx := N.preActivation_apply_of_mem_polyhedron hxP p.1 p.2
  have hpy := N.preActivation_apply_of_mem_polyhedron hyP p.1 p.2
  have hpz := N.preActivation_apply_of_mem_polyhedron hzP p.1 p.2
  have hlin : N.preActivation p.1 (a • x + b • y) p.2 =
      a * N.preActivation p.1 x p.2 + b * N.preActivation p.1 y p.2 := by
    rw [hpz, hpx, hpy, dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    linear_combination -N.effectiveHiddenBias s p.1 p.2 * hab
  have hbx : N.bitVec x p = s p := congrFun hx p
  have hby : N.bitVec y p = s p := congrFun hy p
  cases hsp : s p
  · rw [hsp] at hbx hby
    have hle_x := N.bitVec_eq_false_iff.mp hbx
    have hle_y := N.bitVec_eq_false_iff.mp hby
    exact N.bitVec_eq_false_iff.mpr (by rw [hlin]; nlinarith)
  · rw [hsp] at hbx hby
    have hlt_x := N.bitVec_eq_true_iff.mp hbx
    have hlt_y := N.bitVec_eq_true_iff.mp hby
    refine N.bitVec_eq_true_iff.mpr ?_
    rw [hlin]
    by_cases ha0 : a = 0
    · subst ha0; rw [zero_add] at hab; subst hab; linarith
    · have hapos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
      nlinarith [mul_pos hapos hlt_x, mul_nonneg hb hlt_y.le]

/-- For every `x ∈ N.polyhedron s`, `F_{i+1}(x) = \mathrm{diag}(s_{i+1}) (\hat{W}_{i+1} x +
\hat{b}_{i+1})`. -/
theorem layerOutput_succ_eq_of_mem_polyhedron {s : N.HiddenNode → Bool} {x : Fin N.inputDim → ℝ}
    (hx : x ∈ N.polyhedron s) (i : Fin L) : N.layerOutput i.succ x =
      Matrix.diagonal (fun j ↦ bitToReal (s ⟨i, j⟩)) *ᵥ
        (N.effectiveHiddenWeight s i *ᵥ x + N.effectiveHiddenBias s i) := by
  rw [N.layerOutput_eq_of_mem_polyhedron hx i.succ, effectivePrefixWeight_succ,
    effectivePrefixBias_succ, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_add]

/-- Linear matrix `A_P` of the affine map realizing `N.eval` on `N.polyhedron s`. -/
@[expose] def pieceWeight (s : N.HiddenNode → Bool) :
    Matrix (Fin N.outputDim) (Fin N.inputDim) ℝ :=
  N.outputWeight * N.effectivePrefixWeight s (Fin.last L)
lemma pieceWeight_def (s : N.HiddenNode → Bool) :
    N.pieceWeight s = N.outputWeight * N.effectivePrefixWeight s (Fin.last L) := rfl

/-- Translation vector `b_P` of the affine map realizing `N.eval` on `N.polyhedron s`. -/
@[expose] def pieceBias (s : N.HiddenNode → Bool) : Fin N.outputDim → ℝ :=
  N.outputWeight *ᵥ N.effectivePrefixBias s (Fin.last L) + N.outputBias
lemma pieceBias_def (s : N.HiddenNode → Bool) :
    N.pieceBias s = N.outputWeight *ᵥ N.effectivePrefixBias s (Fin.last L) + N.outputBias := rfl

/-- Continuous affine map `G_s : ℝ^m →ᴬ[ℝ] ℝ^n` agreeing with `N.eval` on `N.polyhedron s`. -/
def pieceAffineMap (s : N.HiddenNode → Bool) :
    (Fin N.inputDim → ℝ) →ᴬ[ℝ] (Fin N.outputDim → ℝ) :=
  (ContinuousLinearMap.pi fun j : Fin N.outputDim ↦
    ∑ k : Fin N.inputDim, N.pieceWeight s j k • ContinuousLinearMap.proj k).toContinuousAffineMap +
    ContinuousAffineMap.const ℝ (Fin N.inputDim → ℝ) (N.pieceBias s)

@[simp, grind =] lemma pieceAffineMap_apply (s : N.HiddenNode → Bool) (x : Fin N.inputDim → ℝ) :
    N.pieceAffineMap s x = N.pieceWeight s *ᵥ x + N.pieceBias s := by
  ext j; simp [pieceAffineMap, Matrix.mulVec, dotProduct]

/-- Explicit last-hidden-layer formula `W_{L'+2} \mathrm{diag}(s_{L'+1}) \hat{W}_{L'+1} x +
W_{L'+2} (\mathrm{diag}(s_{L'+1}) \hat{b}_{L'+1}) + b_{L'+2}` for `pieceAffineMap`. -/
theorem pieceAffineMap_succ_apply {L' : ℕ} (M : ReluFFNN (L' + 1)) (s : M.HiddenNode → Bool)
    (x : Fin M.inputDim → ℝ) : M.pieceAffineMap s x =
      (M.lastHiddenOutputWeight * Matrix.diagonal (fun j ↦ bitToReal (s ⟨Fin.last L', j⟩)) *
          M.effectiveHiddenWeight s (Fin.last L')) *ᵥ x +
        (M.lastHiddenOutputWeight *ᵥ
          (Matrix.diagonal (fun j ↦ bitToReal (s ⟨Fin.last L', j⟩)) *ᵥ
            M.effectiveHiddenBias s (Fin.last L')) + M.outputBias) := by
  rw [pieceAffineMap_apply, pieceWeight_def, pieceBias_def, Matrix.mul_assoc]; rfl

/-- For every `x ∈ N.polyhedron s`, `N.eval x = N.pieceAffineMap s x`. -/
theorem eval_eq_pieceAffineMap_of_mem_polyhedron {s : N.HiddenNode → Bool} {x : Fin N.inputDim → ℝ}
    (hx : x ∈ N.polyhedron s) : N.eval x = N.pieceAffineMap s x := by
  rw [eval_eq, N.layerOutput_eq_of_mem_polyhedron hx (Fin.last L), Matrix.mulVec_add,
    Matrix.mulVec_mulVec, pieceAffineMap_apply, pieceWeight_def, pieceBias_def, add_assoc]

/-- On `N.polyhedron s₁ ∩ N.polyhedron s₂`, `N.pieceAffineMap s₁` and `N.pieceAffineMap s₂` agree.
-/
theorem pieceAffineMap_eq_on_inter_polyhedron (s₁ s₂ : N.HiddenNode → Bool)
    {x : Fin N.inputDim → ℝ} (hx : x ∈ N.polyhedron s₁ ∩ N.polyhedron s₂) :
    N.pieceAffineMap s₁ x = N.pieceAffineMap s₂ x :=
  (N.eval_eq_pieceAffineMap_of_mem_polyhedron hx.1).symm.trans
    (N.eval_eq_pieceAffineMap_of_mem_polyhedron hx.2)

/-- Every ReLU feedforward neural network realizes a globally piecewise-affine map on `ℝ^m`. -/
theorem isPiecewiseAffineOn_eval : TauCeti.IsPiecewiseAffineOn N.eval Set.univ :=
  TauCeti.isPiecewiseAffineOn_of_finite (ι := N.HiddenNode → Bool)
    (C := N.polyhedron) (A := N.pieceAffineMap) N.isConvexPolyhedron_polyhedron
    N.iUnion_polyhedron_eq_univ.symm.subset
    fun _ _ hx ↦ N.eval_eq_pieceAffineMap_of_mem_polyhedron hx.2

/-- Every ReLU feedforward neural network realizes a continuous map `ℝ^m → ℝ^n`. -/
@[fun_prop] theorem continuous_eval : Continuous N.eval :=
  continuousOn_univ.mp N.isPiecewiseAffineOn_eval.continuousOn
end Polyhedra

end ReluFFNN

end Papers.arxiv_2306_17418
