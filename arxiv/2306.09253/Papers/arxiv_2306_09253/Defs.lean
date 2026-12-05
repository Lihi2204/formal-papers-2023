module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Winfried Lohmiller, Philipp Gassert,
   Jean-Jacques Slotine, "MinMax Networks", arXiv:2306.09253 (v1),
   https://arxiv.org/abs/2306.09253v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# MinMax Network Definitions and Parameter-Space Operators

This module defines the MinMax piecewise-linear network architecture, weighted quadratic cost,
active basic-neuron selection, edge-staying linear constraints, canonical stacked parameter space
`EuclideanSpace ℝ (ParamIdx K N)`, unconstrained gradient step, fixed-piece contraction operator,
and measurement-space Gram matrix for Lohmiller, Gassert, and Slotine, "MinMax Networks"
(`arXiv:2306.09253v1`), proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2306_09253.NeuronKind`, `basicNeuronEval`, `neuronEval`, `networkEval`, and
  `quadraticCost`: MinMax network architecture and weighted quadratic error cost.
- `Papers.arxiv_2306_09253.IsActiveBasicIndex`, `EdgeStayFeasible`, and `activationVec`:
  active basic-neuron selector, edge-staying linear constraints, and sparse activation vector.
- `Papers.arxiv_2306_09253.ParamIdx`, `paramPack`, `paramUnpack`, and `activationParamVec`:
  canonical stacked Hilbert parameter space and pack/unpack API.
- `Papers.arxiv_2306_09253.EdgeConstraintIdx`, `edgeConstraintNormal`,
  `unconstrainedGradStep`, `fixedPieceUnconstrainedStep`, `fixedPieceCost`,
  `paramContractionOp`, `paramContractionMatrix`, and `measurementGramMatrix`: edge-constraint
  normals, fixed-piece dynamics, and contraction operators.
-/

public section

namespace Papers.arxiv_2306_09253

open scoped RealInnerProductSpace Matrix

private theorem lp_sum_apply {ι α : Type*} (s : Finset ι)
    (f : ι → EuclideanSpace ℝ α) (a : α) :
    (∑ i ∈ s, f i) a = ∑ i ∈ s, f i a := by
  change WithLp.ofLp (∑ i ∈ s, f i) a = _
  rw [WithLp.ofLp_sum, Finset.sum_apply]

section Architecture

variable {N J M : ℕ}

/-- A MinMax neuron is either a `min` neuron (concave piecewise-linear) or a `max` neuron
(convex piecewise-linear). -/
inductive NeuronKind : Type where
  | minNeuron : NeuronKind
  | maxNeuron : NeuronKind
  deriving DecidableEq, Repr

/-- Evaluation of a linear basic neuron $\hat{z}_{jk}({\bf x}) = \langle {\bf x}, \hat{\bf w}_{jk}
\rangle$. -/
noncomputable def basicNeuronEval (x w : EuclideanSpace ℝ (Fin (N + 1))) : ℝ := ⟪x, w⟫

@[simp]
theorem basicNeuronEval_apply (x w : EuclideanSpace ℝ (Fin (N + 1))) :
    basicNeuronEval x w = ⟪x, w⟫ := by rfl

/-- Evaluation of a MinMax neuron with `K` linear basic neurons (`eq:neuronj`). -/
noncomputable def neuronEval {K : ℕ} [NeZero K] (kind : NeuronKind)
    (w : Fin K → EuclideanSpace ℝ (Fin (N + 1))) (x : EuclideanSpace ℝ (Fin (N + 1))) : ℝ :=
  match kind with
  | .minNeuron => Finset.univ.inf' Finset.univ_nonempty fun k ↦ basicNeuronEval x (w k)
  | .maxNeuron => Finset.univ.sup' Finset.univ_nonempty fun k ↦ basicNeuronEval x (w k)

@[simp]
theorem neuronEval_minNeuron {K : ℕ} [NeZero K] (w : Fin K → EuclideanSpace ℝ (Fin (N + 1)))
    (x : EuclideanSpace ℝ (Fin (N + 1))) :
    neuronEval .minNeuron w x = Finset.univ.inf' Finset.univ_nonempty fun k ↦ ⟪x, w k⟫ := by rfl

@[simp]
theorem neuronEval_maxNeuron {K : ℕ} [NeZero K] (w : Fin K → EuclideanSpace ℝ (Fin (N + 1)))
    (x : EuclideanSpace ℝ (Fin (N + 1))) :
    neuronEval .maxNeuron w x = Finset.univ.sup' Finset.univ_nonempty fun k ↦ ⟪x, w k⟫ := by rfl

/-- Total output of a MinMax network (`eq:minmax`, `eq:hatyx`) with `J` neurons. -/
noncomputable def networkEval (K : Fin J → ℕ) [∀ j, NeZero (K j)] (kind : Fin J → NeuronKind)
    (W : (j : Fin J) → Fin (K j) → EuclideanSpace ℝ (Fin (N + 1)))
    (x : EuclideanSpace ℝ (Fin (N + 1))) : ℝ :=
  ∑ j : Fin J, neuronEval (kind j) (W j) x

@[simp]
theorem networkEval_apply (K : Fin J → ℕ) [∀ j, NeZero (K j)] (kind : Fin J → NeuronKind)
    (W : (j : Fin J) → Fin (K j) → EuclideanSpace ℝ (Fin (N + 1)))
    (x : EuclideanSpace ℝ (Fin (N + 1))) :
    networkEval K kind W x = ∑ j : Fin J, neuronEval (kind j) (W j) x := by rfl

/-- Decomposition of `networkEval` (`eq:minmax`, `eq:hatyx`) into `min` and `max` neuron sums. -/
theorem networkEval_split_min_max (K : Fin J → ℕ) [∀ j, NeZero (K j)] (kind : Fin J → NeuronKind)
    (W : (j : Fin J) → Fin (K j) → EuclideanSpace ℝ (Fin (N + 1)))
    (x : EuclideanSpace ℝ (Fin (N + 1))) :
    networkEval K kind W x =
      (∑ j ∈ Finset.univ.filter (fun j ↦ kind j = .minNeuron), neuronEval .minNeuron (W j) x) +
      (∑ j ∈ Finset.univ.filter (fun j ↦ kind j = .maxNeuron), neuronEval .maxNeuron (W j) x) := by
  rw [networkEval_apply,
    ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j ↦ kind j = .minNeuron)
      (fun j ↦ neuronEval (kind j) (W j) x)]
  congr 1
  · exact Finset.sum_congr rfl fun j hj ↦ by rw [(Finset.mem_filter.mp hj).2]
  · have hfilt : Finset.univ.filter (fun j : Fin J ↦ ¬kind j = .minNeuron) =
        Finset.univ.filter (fun j : Fin J ↦ kind j = .maxNeuron) := by
      ext j; cases h : kind j <;> simp [h]
    rw [hfilt]
    exact Finset.sum_congr rfl fun j hj ↦ by rw [(Finset.mem_filter.mp hj).2]

/-- Weighted quadratic cost function (`eq:V`). -/
noncomputable def quadraticCost (K : Fin J → ℕ) [∀ j, NeZero (K j)] (kind : Fin J → NeuronKind)
    (W : (j : Fin J) → Fin (K j) → EuclideanSpace ℝ (Fin (N + 1)))
    (xMeas : Fin M → EuclideanSpace ℝ (Fin (N + 1))) (yMeas α : Fin M → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ m : Fin M, α m ^ 2 * (networkEval K kind W (xMeas m) - yMeas m) ^ 2

theorem quadraticCost_apply (K : Fin J → ℕ) [∀ j, NeZero (K j)] (kind : Fin J → NeuronKind)
    (W : (j : Fin J) → Fin (K j) → EuclideanSpace ℝ (Fin (N + 1)))
    (xMeas : Fin M → EuclideanSpace ℝ (Fin (N + 1))) (yMeas α : Fin M → ℝ) :
    quadraticCost K kind W xMeas yMeas α =
      (1 / 2 : ℝ) * ∑ m : Fin M, α m ^ 2 * (networkEval K kind W (xMeas m) - yMeas m) ^ 2 := by
  rfl

theorem quadraticCost_nonneg (K : Fin J → ℕ) [∀ j, NeZero (K j)] (kind : Fin J → NeuronKind)
    (W : (j : Fin J) → Fin (K j) → EuclideanSpace ℝ (Fin (N + 1)))
    (xMeas : Fin M → EuclideanSpace ℝ (Fin (N + 1))) (yMeas α : Fin M → ℝ) :
    0 ≤ quadraticCost K kind W xMeas yMeas α := by
  rw [quadraticCost_apply]
  exact mul_nonneg (by norm_num)
    (Finset.sum_nonneg fun m _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _))

end Architecture

section ActivationAndEdgeConstraints

variable {N : ℕ}

/-- Index `kStar` is active for neuron `kind` with weights `w` at input `x` when
$\langle {\bf x}, \hat{\bf w}_{k^*} \rangle = \hat{y}_j({\bf x})$. -/
noncomputable def IsActiveBasicIndex {K : ℕ} [NeZero K] (kind : NeuronKind)
    (w : Fin K → EuclideanSpace ℝ (Fin (N + 1))) (x : EuclideanSpace ℝ (Fin (N + 1)))
    (kStar : Fin K) : Prop :=
  basicNeuronEval x (w kStar) = neuronEval kind w x

@[simp]
theorem isActiveBasicIndex_iff {K : ℕ} [NeZero K] (kind : NeuronKind)
    (w : Fin K → EuclideanSpace ℝ (Fin (N + 1))) (x : EuclideanSpace ℝ (Fin (N + 1)))
    (kStar : Fin K) :
    IsActiveBasicIndex kind w x kStar ↔ ⟪x, w kStar⟫ = neuronEval kind w x := by rfl

/-- Existence of an active basic neuron index attaining the min or max of neuron `j`. -/
theorem exists_activeBasicIndex {K : ℕ} [NeZero K] (kind : NeuronKind)
    (w : Fin K → EuclideanSpace ℝ (Fin (N + 1))) (x : EuclideanSpace ℝ (Fin (N + 1))) :
    ∃ kStar : Fin K, IsActiveBasicIndex kind w x kStar := by
  cases kind with
  | minNeuron =>
    obtain ⟨kStar, _, hk⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
      (fun k : Fin K ↦ basicNeuronEval x (w k))
    exact ⟨kStar, hk.symm⟩
  | maxNeuron =>
    obtain ⟨kStar, _, hk⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
      (fun k : Fin K ↦ basicNeuronEval x (w k))
    exact ⟨kStar, hk.symm⟩

/-- Edge-staying linear inequality condition (`eq:xkxkdisx`) for neuron `j` at input `x`. -/
noncomputable def EdgeStayFeasible {K : ℕ} (kind : NeuronKind)
    (w : Fin K → EuclideanSpace ℝ (Fin (N + 1))) (x : EuclideanSpace ℝ (Fin (N + 1)))
    (kStar : Fin K) : Prop :=
  match kind with
  | .minNeuron => ∀ k : Fin K, ⟪x, w kStar⟫ - ⟪x, w k⟫ ≤ 0
  | .maxNeuron => ∀ k : Fin K, ⟪x, w k⟫ - ⟪x, w kStar⟫ ≤ 0

theorem edgeStayFeasible_min_iff {K : ℕ} (w : Fin K → EuclideanSpace ℝ (Fin (N + 1)))
    (x : EuclideanSpace ℝ (Fin (N + 1))) (kStar : Fin K) :
    EdgeStayFeasible .minNeuron w x kStar ↔ ∀ k : Fin K, ⟪x, w kStar⟫ - ⟪x, w k⟫ ≤ 0 := by rfl

theorem edgeStayFeasible_max_iff {K : ℕ} (w : Fin K → EuclideanSpace ℝ (Fin (N + 1)))
    (x : EuclideanSpace ℝ (Fin (N + 1))) (kStar : Fin K) :
    EdgeStayFeasible .maxNeuron w x kStar ↔ ∀ k : Fin K, ⟪x, w k⟫ - ⟪x, w kStar⟫ ≤ 0 := by rfl

/-- The linear inequality constraints (`eq:xkxkdisx`) hold iff `kStar` is active at `x`. -/
theorem edgeStayFeasible_iff_isActiveBasicIndex {K : ℕ} [NeZero K] (kind : NeuronKind)
    (w : Fin K → EuclideanSpace ℝ (Fin (N + 1))) (x : EuclideanSpace ℝ (Fin (N + 1)))
    (kStar : Fin K) :
    EdgeStayFeasible kind w x kStar ↔ IsActiveBasicIndex kind w x kStar := by
  cases kind with
  | minNeuron =>
    rw [edgeStayFeasible_min_iff, isActiveBasicIndex_iff, neuronEval_minNeuron]
    refine ⟨fun h ↦ le_antisymm ?_ (Finset.inf'_le _ (Finset.mem_univ kStar)), fun h k ↦ ?_⟩
    · exact (Finset.le_inf'_iff _ _).mpr fun k _ ↦ by linarith [h k]
    · have hle := Finset.inf'_le (fun r ↦ ⟪x, w r⟫) (Finset.mem_univ k); linarith
  | maxNeuron =>
    rw [edgeStayFeasible_max_iff, isActiveBasicIndex_iff, neuronEval_maxNeuron]
    refine ⟨fun h ↦ le_antisymm (Finset.le_sup' (fun r ↦ ⟪x, w r⟫) (Finset.mem_univ kStar)) ?_,
      fun h k ↦ ?_⟩
    · exact (Finset.sup'_le_iff _ _).mpr fun k _ ↦ by linarith [h k]
    · have hle := Finset.le_sup' (fun r ↦ ⟪x, w r⟫) (Finset.mem_univ k); linarith

/-- Sparse activation vector ${\bf A}_j({\bf x})$ (`eq:activation`): places ${\bf x}$ in slot
`kStar` and `0` in all other slots. -/
def activationVec {K : ℕ} (kStar : Fin K) (x : EuclideanSpace ℝ (Fin (N + 1))) :
    Fin K → EuclideanSpace ℝ (Fin (N + 1)) :=
  fun k ↦ if k = kStar then x else 0

theorem activationVec_apply {K : ℕ} (kStar : Fin K) (x : EuclideanSpace ℝ (Fin (N + 1)))
    (k : Fin K) : activationVec kStar x k = if k = kStar then x else 0 := by rfl

@[simp]
theorem activationVec_self {K : ℕ} (kStar : Fin K) (x : EuclideanSpace ℝ (Fin (N + 1))) :
    activationVec kStar x kStar = x := by
  simp [activationVec_apply]

@[simp]
theorem activationVec_of_ne {K : ℕ} {kStar k : Fin K} (hk : k ≠ kStar)
    (x : EuclideanSpace ℝ (Fin (N + 1))) :
    activationVec kStar x k = 0 := by
  simp [activationVec_apply, hk]

/-- Inner-product representation of a neuron evaluation via its activation vector. -/
theorem sum_inner_activationVec_eq_neuronEval {K : ℕ} [NeZero K] {kind : NeuronKind}
    {w : Fin K → EuclideanSpace ℝ (Fin (N + 1))} {x : EuclideanSpace ℝ (Fin (N + 1))}
    {kStar : Fin K} (hact : IsActiveBasicIndex kind w x kStar) :
    ∑ k : Fin K, ⟪activationVec kStar x k, w k⟫ = neuronEval kind w x := by
  rw [Finset.sum_eq_single kStar]
  · simpa using hact
  · intro k _ hk; simp [activationVec_of_ne hk]
  · intro hmem; exact absurd (Finset.mem_univ kStar) hmem

/-- Inner-product representation of the full MinMax network output. -/
theorem sum_inner_activationVec_eq_networkEval {J : ℕ} {K : Fin J → ℕ} [∀ j, NeZero (K j)]
    {kind : Fin J → NeuronKind} {W : (j : Fin J) → Fin (K j) → EuclideanSpace ℝ (Fin (N + 1))}
    {x : EuclideanSpace ℝ (Fin (N + 1))} {kStar : (j : Fin J) → Fin (K j)}
    (hact : ∀ j : Fin J, IsActiveBasicIndex (kind j) (W j) x (kStar j)) :
    ∑ j : Fin J, ∑ k : Fin (K j), ⟪activationVec (kStar j) x k, W j k⟫ =
      networkEval K kind W x := by
  rw [networkEval_apply]
  exact Finset.sum_congr rfl fun j _ ↦ sum_inner_activationVec_eq_neuronEval (hact j)

end ActivationAndEdgeConstraints

section ParameterSpace

/-- Stacked parameter index `(j, k, r)` across neurons `j`, basic neurons `k`, and coordinates
`r`. -/
abbrev ParamIdx {J : ℕ} (K : Fin J → ℕ) (N : ℕ) : Type :=
  (j : Fin J) × Fin (K j) × Fin (N + 1)

section PackUnpack

variable {N J : ℕ} {K : Fin J → ℕ}

/-- Pack basic-neuron weight vectors into `EuclideanSpace ℝ (ParamIdx K N)`. -/
noncomputable def paramPack (W : (j : Fin J) → Fin (K j) → EuclideanSpace ℝ (Fin (N + 1))) :
    EuclideanSpace ℝ (ParamIdx K N) :=
  WithLp.toLp 2 (fun p : ParamIdx K N ↦ W p.1 p.2.1 p.2.2)

/-- Unpack a stacked vector in `EuclideanSpace ℝ (ParamIdx K N)` into basic-neuron weights. -/
noncomputable def paramUnpack (v : EuclideanSpace ℝ (ParamIdx K N)) :
    (j : Fin J) → Fin (K j) → EuclideanSpace ℝ (Fin (N + 1)) :=
  fun j k ↦ WithLp.toLp 2 (fun r : Fin (N + 1) ↦ v ⟨j, k, r⟩)

@[simp] theorem paramPack_apply (W : (j : Fin J) → Fin (K j) → EuclideanSpace ℝ (Fin (N + 1)))
    (p : ParamIdx K N) : paramPack W p = W p.1 p.2.1 p.2.2 := by rfl

@[simp] theorem paramUnpack_apply (v : EuclideanSpace ℝ (ParamIdx K N)) (j : Fin J)
    (k : Fin (K j)) (r : Fin (N + 1)) : paramUnpack v j k r = v ⟨j, k, r⟩ := by rfl

@[simp] theorem paramUnpack_paramPack
    (W : (j : Fin J) → Fin (K j) → EuclideanSpace ℝ (Fin (N + 1))) :
    paramUnpack (paramPack W) = W := by funext j k; ext r; rfl

@[simp] theorem paramPack_paramUnpack (v : EuclideanSpace ℝ (ParamIdx K N)) :
    paramPack (paramUnpack v) = v := by ext ⟨j, k, r⟩; rfl

@[simp] theorem paramPack_zero :
    paramPack (K := K) (0 : (j : Fin J) → Fin (K j) → EuclideanSpace ℝ (Fin (N + 1))) = 0 := by
  ext p; rfl

@[simp] theorem paramPack_add (U V : (j : Fin J) → Fin (K j) → EuclideanSpace ℝ (Fin (N + 1))) :
    paramPack (U + V) = paramPack U + paramPack V := by ext p; rfl

@[simp] theorem paramPack_sub (U V : (j : Fin J) → Fin (K j) → EuclideanSpace ℝ (Fin (N + 1))) :
    paramPack (U - V) = paramPack U - paramPack V := by ext p; rfl

@[simp] theorem paramPack_smul (c : ℝ)
    (U : (j : Fin J) → Fin (K j) → EuclideanSpace ℝ (Fin (N + 1))) :
    paramPack (c • U) = c • paramPack U := by ext p; rfl

@[simp] theorem paramUnpack_zero :
    paramUnpack (K := K) (0 : EuclideanSpace ℝ (ParamIdx K N)) = 0 := by funext j k; ext r; rfl

@[simp] theorem paramUnpack_add (u v : EuclideanSpace ℝ (ParamIdx K N)) :
    paramUnpack (u + v) = paramUnpack u + paramUnpack v := by funext j k; ext r; rfl

@[simp] theorem paramUnpack_sub (u v : EuclideanSpace ℝ (ParamIdx K N)) :
    paramUnpack (u - v) = paramUnpack u - paramUnpack v := by funext j k; ext r; rfl

@[simp] theorem paramUnpack_smul (c : ℝ) (v : EuclideanSpace ℝ (ParamIdx K N)) :
    paramUnpack (c • v) = c • paramUnpack v := by funext j k; ext r; rfl

/-- Inner product on stacked parameter space equals the sum of basic-neuron inner products. -/
theorem inner_paramPack_eq_sum (U V : (j : Fin J) → Fin (K j) → EuclideanSpace ℝ (Fin (N + 1))) :
    ⟪paramPack U, paramPack V⟫ = ∑ j : Fin J, ∑ k : Fin (K j), ⟪U j k, V j k⟫ := by
  rw [PiLp.inner_apply, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [PiLp.inner_apply]; rfl

theorem inner_paramUnpack_eq_sum (u v : EuclideanSpace ℝ (ParamIdx K N)) :
    ⟪u, v⟫ = ∑ j : Fin J, ∑ k : Fin (K j), ⟪paramUnpack u j k, paramUnpack v j k⟫ := by
  conv_lhs => rw [← paramPack_paramUnpack u, ← paramPack_paramUnpack v]
  exact inner_paramPack_eq_sum (paramUnpack u) (paramUnpack v)

theorem norm_sq_paramPack (U : (j : Fin J) → Fin (K j) → EuclideanSpace ℝ (Fin (N + 1))) :
    ‖paramPack U‖ ^ 2 = ∑ j : Fin J, ∑ k : Fin (K j), ‖U j k‖ ^ 2 := by
  simp only [← real_inner_self_eq_norm_sq, inner_paramPack_eq_sum]

end PackUnpack

variable {N J : ℕ}

/-- Stacked activation vector in `EuclideanSpace ℝ (ParamIdx K N)` placing `x` in each
active slot `(j, kStar j)`. -/
noncomputable def activationParamVec (K : Fin J → ℕ) (kStar : (j : Fin J) → Fin (K j))
    (x : EuclideanSpace ℝ (Fin (N + 1))) : EuclideanSpace ℝ (ParamIdx K N) :=
  paramPack fun j ↦ activationVec (kStar j) x

theorem activationParamVec_def (K : Fin J → ℕ) (kStar : (j : Fin J) → Fin (K j))
    (x : EuclideanSpace ℝ (Fin (N + 1))) :
    activationParamVec K kStar x = paramPack fun j ↦ activationVec (kStar j) x := by rfl

@[simp]
theorem activationParamVec_apply {K : Fin J → ℕ} (kStar : (j : Fin J) → Fin (K j))
    (x : EuclideanSpace ℝ (Fin (N + 1))) (p : ParamIdx K N) :
    activationParamVec K kStar x p = if p.2.1 = kStar p.1 then x p.2.2 else 0 := by
  rw [activationParamVec_def, paramPack_apply, activationVec_apply]
  split_ifs <;> rfl

theorem inner_activationParamVec_eq_sum {K : Fin J → ℕ} (kStar : (j : Fin J) → Fin (K j))
    (x : EuclideanSpace ℝ (Fin (N + 1))) (v : EuclideanSpace ℝ (ParamIdx K N)) :
    ⟪activationParamVec K kStar x, v⟫ = ∑ j : Fin J, ⟪x, paramUnpack v j (kStar j)⟫ := by
  rw [activationParamVec_def, ← paramPack_paramUnpack v, inner_paramPack_eq_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.sum_eq_single (kStar j)]
  · simp [activationVec_self]
  · intro k _ hk; simp [activationVec_of_ne hk]
  · intro hmem; exact absurd (Finset.mem_univ (kStar j)) hmem

theorem inner_activationParamVec_paramPack {K : Fin J → ℕ} (kStar : (j : Fin J) → Fin (K j))
    (x : EuclideanSpace ℝ (Fin (N + 1)))
    (W : (j : Fin J) → Fin (K j) → EuclideanSpace ℝ (Fin (N + 1))) :
    ⟪activationParamVec K kStar x, paramPack W⟫ = ∑ j : Fin J, ⟪x, W j (kStar j)⟫ := by
  simp [inner_activationParamVec_eq_sum]

theorem inner_activationParamVec_eq_networkEval {K : Fin J → ℕ} [∀ j, NeZero (K j)]
    {kind : Fin J → NeuronKind} {W : (j : Fin J) → Fin (K j) → EuclideanSpace ℝ (Fin (N + 1))}
    {x : EuclideanSpace ℝ (Fin (N + 1))} {kStar : (j : Fin J) → Fin (K j)}
    (hact : ∀ j : Fin J, IsActiveBasicIndex (kind j) (W j) x (kStar j)) :
    ⟪activationParamVec K kStar x, paramPack W⟫ = networkEval K kind W x := by
  rw [activationParamVec_def, inner_paramPack_eq_sum]
  exact sum_inner_activationVec_eq_networkEval hact

theorem inner_activationParamVec_activationParamVec {K : Fin J → ℕ}
    (kStar₁ kStar₂ : (j : Fin J) → Fin (K j)) (x₁ x₂ : EuclideanSpace ℝ (Fin (N + 1))) :
    ⟪activationParamVec K kStar₁ x₁, activationParamVec K kStar₂ x₂⟫ =
      ∑ j : Fin J, ∑ k : Fin (K j),
        ⟪activationVec (kStar₁ j) x₁ k, activationVec (kStar₂ j) x₂ k⟫ := by
  rw [activationParamVec_def, activationParamVec_def, inner_paramPack_eq_sum]

end ParameterSpace

section EdgeNormalsAndOperators

variable {N J M : ℕ}

/-- Index type for edge-staying linear constraints `(m, j, k)` with `k ≠ kStar m j`. -/
@[expose] def EdgeConstraintIdx (K : Fin J → ℕ) (M : ℕ)
    (kStar : Fin M → (j : Fin J) → Fin (K j)) : Type :=
  { p : Fin M × (j : Fin J) × Fin (K j) // p.2.2 ≠ kStar p.1 p.2.1 }

instance instDecidableEqEdgeConstraintIdx (K : Fin J → ℕ) (M : ℕ)
    (kStar : Fin M → (j : Fin J) → Fin (K j)) :
    DecidableEq (EdgeConstraintIdx K M kStar) :=
  inferInstanceAs
    (DecidableEq { p : Fin M × (j : Fin J) × Fin (K j) // p.2.2 ≠ kStar p.1 p.2.1 })

instance instFintypeEdgeConstraintIdx (K : Fin J → ℕ) (M : ℕ)
    (kStar : Fin M → (j : Fin J) → Fin (K j)) :
    Fintype (EdgeConstraintIdx K M kStar) :=
  inferInstanceAs
    (Fintype { p : Fin M × (j : Fin J) × Fin (K j) // p.2.2 ≠ kStar p.1 p.2.1 })

private noncomputable def slotParamVec (K : Fin J → ℕ) (j : Fin J) (k : Fin (K j))
    (x : EuclideanSpace ℝ (Fin (N + 1))) : EuclideanSpace ℝ (ParamIdx K N) :=
  paramPack fun j' k' ↦ if (⟨j', k'⟩ : (r : Fin J) × Fin (K r)) = ⟨j, k⟩ then x else 0

private theorem inner_slotParamVec_paramPack (K : Fin J → ℕ) (j : Fin J) (k : Fin (K j))
    (x : EuclideanSpace ℝ (Fin (N + 1)))
    (W : (j : Fin J) → Fin (K j) → EuclideanSpace ℝ (Fin (N + 1))) :
    ⟪slotParamVec K j k x, paramPack W⟫ = ⟪x, W j k⟫ := by
  rw [slotParamVec, inner_paramPack_eq_sum]
  trans ∑ p : (r : Fin J) × Fin (K r), ⟪if p = ⟨j, k⟩ then x else 0, W p.1 p.2⟫
  · exact (Fintype.sum_sigma
      (fun p : (r : Fin J) × Fin (K r) ↦ ⟪if p = ⟨j, k⟩ then x else 0, W p.1 p.2⟫)).symm
  · rw [Finset.sum_eq_single (⟨j, k⟩ : (r : Fin J) × Fin (K r))]
    · simp
    · intro p _ hp; simp [hp]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem

/-- Edge-staying constraint normal in `EuclideanSpace ℝ (ParamIdx K N)` (`eq:xkxkdisx`). -/
noncomputable def edgeConstraintNormal (K : Fin J → ℕ) (kind : Fin J → NeuronKind)
    (xMeas : ℕ → Fin M → EuclideanSpace ℝ (Fin (N + 1)))
    (kStar : Fin M → (j : Fin J) → Fin (K j)) (i : ℕ)
    (l : EdgeConstraintIdx K M kStar) : EuclideanSpace ℝ (ParamIdx K N) :=
  let m := l.1.1; let j := l.1.2.1; let k := l.1.2.2; let x := xMeas i m
  match kind j with
  | .minNeuron => slotParamVec K j (kStar m j) x - slotParamVec K j k x
  | .maxNeuron => slotParamVec K j k x - slotParamVec K j (kStar m j) x

theorem inner_edgeConstraintNormal_paramPack (K : Fin J → ℕ) (kind : Fin J → NeuronKind)
    (xMeas : ℕ → Fin M → EuclideanSpace ℝ (Fin (N + 1)))
    (kStar : Fin M → (j : Fin J) → Fin (K j)) (i : ℕ) (l : EdgeConstraintIdx K M kStar)
    (W : (j : Fin J) → Fin (K j) → EuclideanSpace ℝ (Fin (N + 1))) :
    ⟪edgeConstraintNormal K kind xMeas kStar i l, paramPack W⟫ =
      match kind l.1.2.1 with
      | .minNeuron => ⟪xMeas i l.1.1, W l.1.2.1 (kStar l.1.1 l.1.2.1)⟫ -
          ⟪xMeas i l.1.1, W l.1.2.1 l.1.2.2⟫
      | .maxNeuron => ⟪xMeas i l.1.1, W l.1.2.1 l.1.2.2⟫ -
          ⟪xMeas i l.1.1, W l.1.2.1 (kStar l.1.1 l.1.2.1)⟫ := by
  dsimp only [edgeConstraintNormal]
  cases kind l.1.2.1 <;> simp only [inner_sub_left, inner_slotParamVec_paramPack]

theorem inner_edgeConstraintNormal (K : Fin J → ℕ) (kind : Fin J → NeuronKind)
    (xMeas : ℕ → Fin M → EuclideanSpace ℝ (Fin (N + 1)))
    (kStar : Fin M → (j : Fin J) → Fin (K j)) (i : ℕ) (l : EdgeConstraintIdx K M kStar)
    (v : EuclideanSpace ℝ (ParamIdx K N)) :
    ⟪edgeConstraintNormal K kind xMeas kStar i l, v⟫ =
      match kind l.1.2.1 with
      | .minNeuron => ⟪xMeas i l.1.1, paramUnpack v l.1.2.1 (kStar l.1.1 l.1.2.1)⟫ -
          ⟪xMeas i l.1.1, paramUnpack v l.1.2.1 l.1.2.2⟫
      | .maxNeuron => ⟪xMeas i l.1.1, paramUnpack v l.1.2.1 l.1.2.2⟫ -
          ⟪xMeas i l.1.1, paramUnpack v l.1.2.1 (kStar l.1.1 l.1.2.1)⟫ := by
  conv_lhs => rw [← paramPack_paramUnpack v]
  exact inner_edgeConstraintNormal_paramPack K kind xMeas kStar i l (paramUnpack v)

/-- Unconstrained gradient descent parameter step (`eq:unconlear`). -/
noncomputable def unconstrainedGradStep (K : Fin J → ℕ) [∀ j, NeZero (K j)]
    (kind : Fin J → NeuronKind) (xMeas : Fin M → EuclideanSpace ℝ (Fin (N + 1)))
    (yMeas α : Fin M → ℝ) (kStar : Fin M → (j : Fin J) → Fin (K j))
    (W : (j : Fin J) → Fin (K j) → EuclideanSpace ℝ (Fin (N + 1))) :
    (j : Fin J) → Fin (K j) → EuclideanSpace ℝ (Fin (N + 1)) :=
  fun j k ↦ W j k - ∑ m : Fin M,
    (α m ^ 2 * (networkEval K kind W (xMeas m) - yMeas m)) •
      activationVec (kStar m j) (xMeas m) k

theorem unconstrainedGradStep_apply (K : Fin J → ℕ) [∀ j, NeZero (K j)]
    (kind : Fin J → NeuronKind) (xMeas : Fin M → EuclideanSpace ℝ (Fin (N + 1)))
    (yMeas α : Fin M → ℝ) (kStar : Fin M → (j : Fin J) → Fin (K j))
    (W : (j : Fin J) → Fin (K j) → EuclideanSpace ℝ (Fin (N + 1))) (j : Fin J) (k : Fin (K j)) :
    unconstrainedGradStep K kind xMeas yMeas α kStar W j k =
      W j k - ∑ m : Fin M, (α m ^ 2 * (networkEval K kind W (xMeas m) - yMeas m)) •
        activationVec (kStar m j) (xMeas m) k := by rfl

/-- Fixed-piece affine gradient step in `EuclideanSpace ℝ (ParamIdx K N)`. -/
noncomputable def fixedPieceUnconstrainedStep (K : Fin J → ℕ)
    (xMeas : Fin M → EuclideanSpace ℝ (Fin (N + 1))) (yMeas α : Fin M → ℝ)
    (kStar : Fin M → (j : Fin J) → Fin (K j)) (v : EuclideanSpace ℝ (ParamIdx K N)) :
    EuclideanSpace ℝ (ParamIdx K N) :=
  v - ∑ m : Fin M, (α m ^ 2 * (⟪activationParamVec K (kStar m) (xMeas m), v⟫ - yMeas m)) •
    activationParamVec K (kStar m) (xMeas m)

theorem fixedPieceUnconstrainedStep_apply (K : Fin J → ℕ)
    (xMeas : Fin M → EuclideanSpace ℝ (Fin (N + 1))) (yMeas α : Fin M → ℝ)
    (kStar : Fin M → (j : Fin J) → Fin (K j)) (v : EuclideanSpace ℝ (ParamIdx K N)) :
    fixedPieceUnconstrainedStep K xMeas yMeas α kStar v =
      v - ∑ m : Fin M, (α m ^ 2 * (⟪activationParamVec K (kStar m) (xMeas m), v⟫ - yMeas m)) •
        activationParamVec K (kStar m) (xMeas m) := by rfl

theorem paramPack_unconstrainedGradStep_eq_fixedPiece (K : Fin J → ℕ) [∀ j, NeZero (K j)]
    (kind : Fin J → NeuronKind) (xMeas : Fin M → EuclideanSpace ℝ (Fin (N + 1)))
    (yMeas α : Fin M → ℝ) (kStar : Fin M → (j : Fin J) → Fin (K j))
    (W : (j : Fin J) → Fin (K j) → EuclideanSpace ℝ (Fin (N + 1)))
    (hact : ∀ m : Fin M, ∀ j : Fin J, IsActiveBasicIndex (kind j) (W j) (xMeas m) (kStar m j)) :
    paramPack (unconstrainedGradStep K kind xMeas yMeas α kStar W) =
      fixedPieceUnconstrainedStep K xMeas yMeas α kStar (paramPack W) := by
  ext ⟨j, k, r⟩
  simp only [paramPack_apply, unconstrainedGradStep_apply, fixedPieceUnconstrainedStep_apply,
    PiLp.sub_apply]
  congr 1
  rw [lp_sum_apply, lp_sum_apply]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  simp only [PiLp.smul_apply, smul_eq_mul, inner_activationParamVec_eq_networkEval (hact m),
    activationParamVec_apply, activationVec_apply]
  split_ifs <;> rfl

/-- Fixed-piece quadratic cost in `EuclideanSpace ℝ (ParamIdx K N)`. -/
noncomputable def fixedPieceCost (K : Fin J → ℕ)
    (xMeas : Fin M → EuclideanSpace ℝ (Fin (N + 1))) (yMeas α : Fin M → ℝ)
    (kStar : Fin M → (j : Fin J) → Fin (K j)) (v : EuclideanSpace ℝ (ParamIdx K N)) : ℝ :=
  (1 / 2 : ℝ) * ∑ m : Fin M, α m ^ 2 * (⟪activationParamVec K (kStar m) (xMeas m), v⟫ - yMeas m) ^ 2

theorem fixedPieceCost_apply (K : Fin J → ℕ) (xMeas : Fin M → EuclideanSpace ℝ (Fin (N + 1)))
    (yMeas α : Fin M → ℝ) (kStar : Fin M → (j : Fin J) → Fin (K j))
    (v : EuclideanSpace ℝ (ParamIdx K N)) :
    fixedPieceCost K xMeas yMeas α kStar v =
      (1 / 2 : ℝ) * ∑ m : Fin M,
        α m ^ 2 * (⟪activationParamVec K (kStar m) (xMeas m), v⟫ - yMeas m) ^ 2 := by rfl

theorem fixedPieceCost_nonneg (K : Fin J → ℕ) (xMeas : Fin M → EuclideanSpace ℝ (Fin (N + 1)))
    (yMeas α : Fin M → ℝ) (kStar : Fin M → (j : Fin J) → Fin (K j))
    (v : EuclideanSpace ℝ (ParamIdx K N)) :
    0 ≤ fixedPieceCost K xMeas yMeas α kStar v := by
  rw [fixedPieceCost_apply]
  exact mul_nonneg (by norm_num)
    (Finset.sum_nonneg fun m _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _))

theorem quadraticCost_eq_fixedPieceCost (K : Fin J → ℕ) [∀ j, NeZero (K j)]
    (kind : Fin J → NeuronKind) (xMeas : Fin M → EuclideanSpace ℝ (Fin (N + 1)))
    (yMeas α : Fin M → ℝ) (kStar : Fin M → (j : Fin J) → Fin (K j))
    (W : (j : Fin J) → Fin (K j) → EuclideanSpace ℝ (Fin (N + 1)))
    (hact : ∀ m : Fin M, ∀ j : Fin J, IsActiveBasicIndex (kind j) (W j) (xMeas m) (kStar m j)) :
    quadraticCost K kind W xMeas yMeas α = fixedPieceCost K xMeas yMeas α kStar (paramPack W) := by
  rw [quadraticCost_apply, fixedPieceCost_apply]
  congr 1
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [inner_activationParamVec_eq_networkEval (hact m)]

/-- Parameter-space contraction operator (`eq:Oii`) on `EuclideanSpace ℝ (ParamIdx K N)`. -/
noncomputable def paramContractionOp (K : Fin J → ℕ)
    (xMeas : Fin M → EuclideanSpace ℝ (Fin (N + 1))) (α : Fin M → ℝ)
    (kStar : Fin M → (j : Fin J) → Fin (K j)) :
    EuclideanSpace ℝ (ParamIdx K N) →L[ℝ] EuclideanSpace ℝ (ParamIdx K N) :=
  ({ toFun := fun v ↦ v - ∑ m : Fin M,
      (α m ^ 2 * ⟪activationParamVec K (kStar m) (xMeas m), v⟫) •
        activationParamVec K (kStar m) (xMeas m)
     map_add' := fun u v ↦ by
       simp only [inner_add_right, mul_add, add_smul, Finset.sum_add_distrib]; abel
     map_smul' := fun c v ↦ by
       simp only [RingHom.id_apply, inner_smul_right, smul_sub, Finset.smul_sum]
       congr 1
       refine Finset.sum_congr rfl fun m _ ↦ ?_
       rw [smul_smul]; congr 1; ring } :
    EuclideanSpace ℝ (ParamIdx K N) →ₗ[ℝ] EuclideanSpace ℝ (ParamIdx K N)).toContinuousLinearMap

theorem paramContractionOp_apply (K : Fin J → ℕ) (xMeas : Fin M → EuclideanSpace ℝ (Fin (N + 1)))
    (α : Fin M → ℝ) (kStar : Fin M → (j : Fin J) → Fin (K j))
    (v : EuclideanSpace ℝ (ParamIdx K N)) :
    paramContractionOp K xMeas α kStar v =
      v - ∑ m : Fin M, (α m ^ 2 * ⟪activationParamVec K (kStar m) (xMeas m), v⟫) •
        activationParamVec K (kStar m) (xMeas m) := by rfl

theorem fixedPieceUnconstrainedStep_sub (K : Fin J → ℕ)
    (xMeas : Fin M → EuclideanSpace ℝ (Fin (N + 1))) (yMeas α : Fin M → ℝ)
    (kStar : Fin M → (j : Fin J) → Fin (K j)) (u v : EuclideanSpace ℝ (ParamIdx K N)) :
    fixedPieceUnconstrainedStep K xMeas yMeas α kStar u -
        fixedPieceUnconstrainedStep K xMeas yMeas α kStar v =
      paramContractionOp K xMeas α kStar (u - v) := by
  simp only [fixedPieceUnconstrainedStep_apply, paramContractionOp_apply, inner_sub_right]
  rw [sub_sub_sub_comm, ← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [← sub_smul]; congr 1; ring

/-- Parameter-space contraction matrix (`eq:Oii`). -/
noncomputable def paramContractionMatrix (K : Fin J → ℕ)
    (xMeas : Fin M → EuclideanSpace ℝ (Fin (N + 1))) (α : Fin M → ℝ)
    (kStar : Fin M → (j : Fin J) → Fin (K j)) :
    Matrix (ParamIdx K N) (ParamIdx K N) ℝ :=
  Matrix.of fun p q ↦ (if p = q then (1 : ℝ) else 0) -
    ∑ m : Fin M, α m ^ 2 * activationParamVec K (kStar m) (xMeas m) p *
      activationParamVec K (kStar m) (xMeas m) q

theorem paramContractionMatrix_apply (K : Fin J → ℕ)
    (xMeas : Fin M → EuclideanSpace ℝ (Fin (N + 1))) (α : Fin M → ℝ)
    (kStar : Fin M → (j : Fin J) → Fin (K j)) (p q : ParamIdx K N) :
    paramContractionMatrix K xMeas α kStar p q =
      (if p = q then (1 : ℝ) else 0) -
        ∑ m : Fin M, α m ^ 2 * activationParamVec K (kStar m) (xMeas m) p *
          activationParamVec K (kStar m) (xMeas m) q := by rfl

/-- The Euclidean linear map of `paramContractionMatrix` equals `paramContractionOp`. -/
theorem toEuclideanLin_paramContractionMatrix (K : Fin J → ℕ)
    (xMeas : Fin M → EuclideanSpace ℝ (Fin (N + 1))) (α : Fin M → ℝ)
    (kStar : Fin M → (j : Fin J) → Fin (K j)) :
    Matrix.toEuclideanLin (paramContractionMatrix K xMeas α kStar) =
      (paramContractionOp K xMeas α kStar).toLinearMap := by
  ext v p
  change (paramContractionMatrix K xMeas α kStar *ᵥ v.ofLp) p =
    (paramContractionOp K xMeas α kStar v) p
  rw [Matrix.mulVec, dotProduct, paramContractionOp_apply, PiLp.sub_apply, lp_sum_apply]
  simp only [paramContractionMatrix_apply, PiLp.smul_apply, smul_eq_mul, sub_mul, ite_mul,
    one_mul, zero_mul, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  congr 1
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [PiLp.inner_apply, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [Real.inner_apply]
  change _ = _ * ((_ : ℝ) * (v q)) * _
  ring

/-- Measurement-space Gram matrix ${\bf K}$ (`eq:ii1al`). -/
noncomputable def measurementGramMatrix {K : Fin J → ℕ}
    (xMeas : Fin M → EuclideanSpace ℝ (Fin (N + 1))) (α : Fin M → ℝ)
    (kStar : Fin M → (j : Fin J) → Fin (K j)) : Matrix (Fin M) (Fin M) ℝ :=
  Matrix.of fun n m ↦ ∑ j : Fin J, ∑ k : Fin (K j),
    α n * ⟪activationVec (kStar n j) (xMeas n) k,
      activationVec (kStar m j) (xMeas m) k⟫ * α m

theorem measurementGramMatrix_apply {K : Fin J → ℕ}
    (xMeas : Fin M → EuclideanSpace ℝ (Fin (N + 1))) (α : Fin M → ℝ)
    (kStar : Fin M → (j : Fin J) → Fin (K j)) (n m : Fin M) :
    measurementGramMatrix xMeas α kStar n m =
      ∑ j : Fin J, ∑ k : Fin (K j), α n * ⟪activationVec (kStar n j) (xMeas n) k,
        activationVec (kStar m j) (xMeas m) k⟫ * α m := by rfl

theorem measurementGramMatrix_eq_inner_activationParamVec {K : Fin J → ℕ}
    (xMeas : Fin M → EuclideanSpace ℝ (Fin (N + 1))) (α : Fin M → ℝ)
    (kStar : Fin M → (j : Fin J) → Fin (K j)) (n m : Fin M) :
    measurementGramMatrix xMeas α kStar n m =
      α n * ⟪activationParamVec K (kStar n) (xMeas n),
        activationParamVec K (kStar m) (xMeas m)⟫ * α m := by
  rw [measurementGramMatrix_apply, inner_activationParamVec_activationParamVec,
    Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.mul_sum, Finset.sum_mul]

end EdgeNormalsAndOperators

end Papers.arxiv_2306_09253
