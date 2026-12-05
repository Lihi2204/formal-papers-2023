module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiao Li, Yutong Li, Anouck Girard, Ilya
   Kolmanovsky, "System-level Safety Guard: Safe Tracking Control through Uncertain Neural
   Network Dynamics Models", arXiv:2312.06810 (v1), https://arxiv.org/abs/2312.06810. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.NeuralNetwork.Defs
public import PaperLib.NumericalAnalysis.NeuralNetwork.Operations
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Algebra.Group.Pointwise.Set.Basic
public import Mathlib.Order.Interval.Set.Basic

/-!
# Definitions for System-Level Safety Guard via MILP

This module defines the state, control, uncertainty, neural-network dynamics, reachable-set,
and mixed-integer linear programming (MILP) constraint structures for robust trajectory tracking
under intrinsic prediction errors and extrinsic sensing and actuation disturbances.

## Main declarations

- `Papers.arxiv_2312_06810.box`, `Papers.arxiv_2312_06810.openBox`: closed `[a, b]` and
  open `(a, b)` coordinate hypercubes in `Fin n → ℝ`.
- `Papers.arxiv_2312_06810.errorBox`: symmetric hypercube `{w | ∀ i, |w i| ≤ ε i}` bounding
  extrinsic and intrinsic disturbances.
- `Papers.arxiv_2312_06810.minkowskiSum`, `Papers.arxiv_2312_06810.concatVec`: Minkowski
  sum of sets in `Fin n → ℝ` and state-control concatenation `[xᵀ, uᵀ]ᵀ`.
- `Papers.arxiv_2312_06810.safeSet`, `Papers.arxiv_2312_06810.stateUncertaintySet`,
  `Papers.arxiv_2312_06810.controlUncertaintySet`, `Papers.arxiv_2312_06810.nnReachableSet`,
  `Papers.arxiv_2312_06810.totalReachableSet`: feasible/safe sets and one-step reachable sets.
- `Papers.arxiv_2312_06810.InputFeasibilityConstraints`: MILP constraints embedding input
  feasibility.
- `Papers.arxiv_2312_06810.signSelectCol`, `Papers.arxiv_2312_06810.signSelectMatrix`,
  `Papers.arxiv_2312_06810.NNLayerStepConstraints`,
  `Papers.arxiv_2312_06810.NNChainConstraints`: MILP constraints propagating hypercube bounds
  through affine and ReLU layers of a `NeuralNetwork.ANNChain`.
- `Papers.arxiv_2312_06810.OutputBoxSafetyConstraints`,
  `Papers.arxiv_2312_06810.OutputMultiSafetyConstraints`,
  `Papers.arxiv_2312_06810.StrictOutputMultiSafetyConstraints`: MILP output reachable-box and
  obstacle-avoidance constraints.
- `Papers.arxiv_2312_06810.ObjectiveEpigraphConstraints`,
  `Papers.arxiv_2312_06810.TrackingMILPConstraints`,
  `Papers.arxiv_2312_06810.IsTrackingMILPOptimal`: $\ell_1$-tracking objective epigraph and
  complete MILP formulation.

## Source correspondence

From `arXiv:2312.06810v1`:

- `tex/problem.tex`: `nnPredict`, `stateUncertaintySet`,
  `controlUncertaintySet`, `nnReachableSet`, `totalReachableSet`.
- `tex/method.tex`:
  `errorBox`, `safeSet`, `InputFeasibilityConstraints`, `signSelectMatrix`,
  `NNChainConstraints`, `OutputBoxSafetyConstraints`, `OutputMultiSafetyConstraints`,
  `StrictOutputMultiSafetyConstraints`, `ObjectiveEpigraphConstraints`, `TrackingMILPConstraints`,
  `IsTrackingMILPOptimal`.
-/

public section

namespace Papers.arxiv_2312_06810

open NeuralNetwork

/-! ### Hypercubes, Uncertainty Sets, and Reachable Sets -/

section SetsAndVectors

/-- Closed coordinate hypercube `[a, b] = {x ∈ ℝ^n | a ≤ x ≤ b}` (`tex/problem.tex`). -/
@[expose] def box {n : ℕ} (a b : Fin n → ℝ) : Set (Fin n → ℝ) :=
  Set.Icc a b

lemma box_def {n : ℕ} (a b : Fin n → ℝ) : box a b = Set.Icc a b := rfl

@[simp, grind =]
lemma mem_box_iff {n : ℕ} {a b x : Fin n → ℝ} :
    x ∈ box a b ↔ (∀ i, a i ≤ x i) ∧ (∀ i, x i ≤ b i) := by
  simp [box, Pi.le_def]

/-- Open interior `(a, b) = {x ∈ ℝ^n | ∀ i, a i < x i ∧ x i < b i}` of a coordinate hypercube. -/
@[expose] def openBox {n : ℕ} (a b : Fin n → ℝ) : Set (Fin n → ℝ) :=
  {x | ∀ i, a i < x i ∧ x i < b i}

lemma openBox_def {n : ℕ} (a b : Fin n → ℝ) :
    openBox a b = {x | ∀ i, a i < x i ∧ x i < b i} := rfl

@[simp, grind =]
lemma mem_openBox_iff {n : ℕ} {a b x : Fin n → ℝ} :
    x ∈ openBox a b ↔ ∀ i, a i < x i ∧ x i < b i := Iff.rfl

/-- Symmetric coordinatewise uncertainty hypercube `{w ∈ ℝ^n | |w| ≤ ε}`. -/
@[expose] def errorBox {n : ℕ} (eps : Fin n → ℝ) : Set (Fin n → ℝ) :=
  {w | ∀ i, |w i| ≤ eps i}

lemma errorBox_def {n : ℕ} (eps : Fin n → ℝ) :
    errorBox eps = {w | ∀ i, |w i| ≤ eps i} := rfl

@[simp, grind =]
lemma mem_errorBox_iff {n : ℕ} {eps w : Fin n → ℝ} :
    w ∈ errorBox eps ↔ ∀ i, |w i| ≤ eps i := Iff.rfl

/-- Minkowski sum `A ⊕ B = {x + y | x ∈ A, y ∈ B}` of two subsets of `ℝ^n`. -/
@[expose] def minkowskiSum {n : ℕ} (A B : Set (Fin n → ℝ)) : Set (Fin n → ℝ) :=
  open Pointwise in A + B

lemma minkowskiSum_def {n : ℕ} (A B : Set (Fin n → ℝ)) :
    minkowskiSum A B = (open Pointwise in A + B) := rfl

@[simp, grind =]
lemma mem_minkowskiSum_iff {n : ℕ} {A B : Set (Fin n → ℝ)} {z : Fin n → ℝ} :
    z ∈ minkowskiSum A B ↔ ∃ x ∈ A, ∃ y ∈ B, x + y = z := by
  simp [minkowskiSum, Set.mem_add]

/-- Concatenation `[xᵀ, uᵀ]ᵀ ∈ ℝ^{n_x + n_u}` of state `x` and control `u`. -/
@[expose] def concatVec {nx nu : ℕ} (x : Fin nx → ℝ) (u : Fin nu → ℝ) : Fin (nx + nu) → ℝ :=
  Fin.append x u

lemma concatVec_def {nx nu : ℕ} (x : Fin nx → ℝ) (u : Fin nu → ℝ) :
    concatVec x u = Fin.append x u := rfl

@[simp, grind =]
lemma concatVec_castAdd {nx nu : ℕ} (x : Fin nx → ℝ) (u : Fin nu → ℝ) (i : Fin nx) :
    concatVec x u (Fin.castAdd nu i) = x i :=
  Fin.append_left x u i

@[simp, grind =]
lemma concatVec_natAdd {nx nu : ℕ} (x : Fin nx → ℝ) (u : Fin nu → ℝ) (j : Fin nu) :
    concatVec x u (Fin.natAdd nx j) = u j :=
  Fin.append_right x u j

/-- Safe state set `𝒳_s = 𝒳 \ 𝒳_u` where `𝒳 = [xLo, xHi]` and
`𝒳_u = ⋃ i, [xuLo i, xuHi i]` (`\label{eq:feasible_set}`, `tex/problem.tex`). -/
@[expose] def safeSet {nx : ℕ} {ι : Type*} (xLo xHi : Fin nx → ℝ)
    (xuLo xuHi : ι → Fin nx → ℝ) : Set (Fin nx → ℝ) :=
  box xLo xHi \ ⋃ i, box (xuLo i) (xuHi i)

lemma safeSet_def {nx : ℕ} {ι : Type*} (xLo xHi : Fin nx → ℝ)
    (xuLo xuHi : ι → Fin nx → ℝ) :
    safeSet xLo xHi xuLo xuHi = box xLo xHi \ ⋃ i, box (xuLo i) (xuHi i) := rfl

@[simp, grind =]
lemma mem_safeSet_iff {nx : ℕ} {ι : Type*} {xLo xHi : Fin nx → ℝ}
    {xuLo xuHi : ι → Fin nx → ℝ} {x : Fin nx → ℝ} :
    x ∈ safeSet xLo xHi xuLo xuHi ↔ x ∈ box xLo xHi ∧ ∀ i, x ∉ box (xuLo i) (xuHi i) := by
  simp [safeSet]

/-- Measurement-consistent state uncertainty set `𝒳_k = (y_k ⊕ (-𝒲_y)) ∩ 𝒳_s`. -/
@[expose] def stateUncertaintySet {nx : ℕ} {ι : Type*} (yk wyBound xLo xHi : Fin nx → ℝ)
    (xuLo xuHi : ι → Fin nx → ℝ) : Set (Fin nx → ℝ) :=
  minkowskiSum {yk} (Neg.neg '' errorBox wyBound) ∩ safeSet xLo xHi xuLo xuHi

lemma stateUncertaintySet_def {nx : ℕ} {ι : Type*} (yk wyBound xLo xHi : Fin nx → ℝ)
    (xuLo xuHi : ι → Fin nx → ℝ) :
    stateUncertaintySet yk wyBound xLo xHi xuLo xuHi =
      minkowskiSum {yk} (Neg.neg '' errorBox wyBound) ∩ safeSet xLo xHi xuLo xuHi := rfl

/-- Actuator-consistent control uncertainty set `𝒰_k(ũ_k) = (ũ_k ⊕ 𝒲_u) ∩ 𝒰`. -/
@[expose] def controlUncertaintySet {nu : ℕ} (uTilde wuBound uLo uHi : Fin nu → ℝ) :
    Set (Fin nu → ℝ) :=
  minkowskiSum {uTilde} (errorBox wuBound) ∩ box uLo uHi

lemma controlUncertaintySet_def {nu : ℕ} (uTilde wuBound uLo uHi : Fin nu → ℝ) :
    controlUncertaintySet uTilde wuBound uLo uHi =
      minkowskiSum {uTilde} (errorBox wuBound) ∩ box uLo uHi := rfl

/-- Learned ReLU neural-network prediction `f̃(x, u)`. -/
@[expose] def nnPredict {nx nu : ℕ} (net : ANNChain (nx + nu) nx)
    (x : Fin nx → ℝ) (u : Fin nu → ℝ) : Fin nx → ℝ :=
  net.realize relu (concatVec x u)

lemma nnPredict_def {nx nu : ℕ} (net : ANNChain (nx + nu) nx)
    (x : Fin nx → ℝ) (u : Fin nu → ℝ) :
    nnPredict net x u = net.realize relu (concatVec x u) := rfl

/-- One-step nominal NN reachable set `ℱ̃(𝒳_k, 𝒰_k) = {f̃(x, u) | x ∈ 𝒳_k, u ∈ 𝒰_k}`. -/
@[expose] def nnReachableSet {nx nu : ℕ} (net : ANNChain (nx + nu) nx)
    (Xk : Set (Fin nx → ℝ)) (Uk : Set (Fin nu → ℝ)) : Set (Fin nx → ℝ) :=
  {xNext | ∃ x ∈ Xk, ∃ u ∈ Uk, nnPredict net x u = xNext}

lemma nnReachableSet_def {nx nu : ℕ} (net : ANNChain (nx + nu) nx)
    (Xk : Set (Fin nx → ℝ)) (Uk : Set (Fin nu → ℝ)) :
    nnReachableSet net Xk Uk = {xNext | ∃ x ∈ Xk, ∃ u ∈ Uk, nnPredict net x u = xNext} := rfl

@[simp, grind =]
lemma mem_nnReachableSet_iff {nx nu : ℕ} {net : ANNChain (nx + nu) nx}
    {Xk : Set (Fin nx → ℝ)} {Uk : Set (Fin nu → ℝ)} {xNext : Fin nx → ℝ} :
    xNext ∈ nnReachableSet net Xk Uk ↔ ∃ x ∈ Xk, ∃ u ∈ Uk, nnPredict net x u = xNext := Iff.rfl

/-- Total one-step uncertain reachable set `ℱ(𝒳_k, 𝒰_k) = ℱ̃(𝒳_k, 𝒰_k) ⊕ 𝒲_x`. -/
@[expose] def totalReachableSet {nx nu : ℕ} (net : ANNChain (nx + nu) nx)
    (Xk : Set (Fin nx → ℝ)) (Uk : Set (Fin nu → ℝ)) (wxBound : Fin nx → ℝ) :
    Set (Fin nx → ℝ) :=
  minkowskiSum (nnReachableSet net Xk Uk) (errorBox wxBound)

lemma totalReachableSet_def {nx nu : ℕ} (net : ANNChain (nx + nu) nx)
    (Xk : Set (Fin nx → ℝ)) (Uk : Set (Fin nu → ℝ)) (wxBound : Fin nx → ℝ) :
    totalReachableSet net Xk Uk wxBound =
      minkowskiSum (nnReachableSet net Xk Uk) (errorBox wxBound) := rfl

end SetsAndVectors

/-! ### Section 3.1: Input Feasibility MILP Constraints -/

section InputConstraints

/-- Big-M diagonal entries `max(ε^u_j, ū_j - u̲_j - ε^u_j)` in `\label{eq:mip_input_u}`. -/
@[expose] def inputBigM {nu : ℕ} (uLo uHi wuBound : Fin nu → ℝ) (j : Fin nu) : ℝ :=
  max (wuBound j) (uHi j - uLo j - wuBound j)

lemma inputBigM_def {nu : ℕ} (uLo uHi wuBound : Fin nu → ℝ) (j : Fin nu) :
    inputBigM uLo uHi wuBound j = max (wuBound j) (uHi j - uLo j - wuBound j) := rfl

/-- MILP constraints embedding input feasibility (`\label{eq:mip_input_x}` and
`\label{eq:mip_input_u}` in Proposition 1). -/
structure InputFeasibilityConstraints {nx nu : ℕ}
    (yk wyBound xLo xHi : Fin nx → ℝ) (uLo uHi wuBound : Fin nu → ℝ) where
  /-- Nominal decision control `ũ_k ∈ ℝ^{n_u}`. -/
  uTilde : Fin nu → ℝ
  /-- Lower bound `a_0 ∈ ℝ^{n_x + n_u}` on the concatenated NN input. -/
  a0 : Fin (nx + nu) → ℝ
  /-- Upper bound `b_0 ∈ ℝ^{n_x + n_u}` on the concatenated NN input. -/
  b0 : Fin (nx + nu) → ℝ
  /-- Binary variables `δ^a ∈ {0, 1}^{n_u}` selecting the active lower control bound. -/
  deltaA : Fin nu → ℝ
  /-- Binary variables `δ^b ∈ {0, 1}^{n_u}` selecting the active upper control bound. -/
  deltaB : Fin nu → ℝ
  /-- State slice lower bound `a_{0, 1:n_x} = max(x̲, y_k - ε^y)`. -/
  state_lower_eq : ∀ i : Fin nx, a0 (Fin.castAdd nu i) = max (xLo i) (yk i - wyBound i)
  /-- State slice upper bound `b_{0, 1:n_x} = min(x̄, y_k + ε^y)`. -/
  state_upper_eq : ∀ i : Fin nx, b0 (Fin.castAdd nu i) = min (xHi i) (yk i + wyBound i)
  /-- Ordering `a_0 ≤ b_0`. -/
  bounds_le : ∀ idx : Fin (nx + nu), a0 idx ≤ b0 idx
  /-- Control admissibility `u̲ ≤ ũ_k ≤ ū`. -/
  uTilde_lower : ∀ j : Fin nu, uLo j ≤ uTilde j
  /-- Control admissibility `ũ_k ≤ ū`. -/
  uTilde_upper : ∀ j : Fin nu, uTilde j ≤ uHi j
  /-- Binary constraint `δ^a_j ∈ {0, 1}`. -/
  deltaA_binary : ∀ j : Fin nu, deltaA j = 0 ∨ deltaA j = 1
  /-- Binary constraint `δ^b_j ∈ {0, 1}`. -/
  deltaB_binary : ∀ j : Fin nu, deltaB j = 0 ∨ deltaB j = 1
  /-- `a_{0, n_x + j} ≥ u̲_j`. -/
  ctrl_lower_ge_uLo : ∀ j : Fin nu, uLo j ≤ a0 (Fin.natAdd nx j)
  /-- `a_{0, n_x + j} ≥ ũ_{k, j} - ε^u_j`. -/
  ctrl_lower_ge_shifted : ∀ j : Fin nu, uTilde j - wuBound j ≤ a0 (Fin.natAdd nx j)
  /-- `a_{0, n_x + j} ≤ u̲_j + M_{j,j}(1 - δ^a_j)`. -/
  ctrl_lower_le_uLo_bigM : ∀ j : Fin nu,
    a0 (Fin.natAdd nx j) ≤ uLo j + inputBigM uLo uHi wuBound j * (1 - deltaA j)
  /-- `a_{0, n_x + j} ≤ ũ_{k, j} - ε^u_j + M_{j,j} δ^a_j`. -/
  ctrl_lower_le_shifted_bigM : ∀ j : Fin nu,
    a0 (Fin.natAdd nx j) ≤ uTilde j - wuBound j + inputBigM uLo uHi wuBound j * deltaA j
  /-- `b_{0, n_x + j} ≤ ū_j`. -/
  ctrl_upper_le_uHi : ∀ j : Fin nu, b0 (Fin.natAdd nx j) ≤ uHi j
  /-- `b_{0, n_x + j} ≤ ũ_{k, j} + ε^u_j`. -/
  ctrl_upper_le_shifted : ∀ j : Fin nu, b0 (Fin.natAdd nx j) ≤ uTilde j + wuBound j
  /-- `b_{0, n_x + j} ≥ ū_j - M_{j,j}(1 - δ^b_j)`. -/
  ctrl_upper_ge_uHi_bigM : ∀ j : Fin nu,
    uHi j - inputBigM uLo uHi wuBound j * (1 - deltaB j) ≤ b0 (Fin.natAdd nx j)
  /-- `b_{0, n_x + j} ≥ ũ_{k, j} + ε^u_j - M_{j,j} δ^b_j`. -/
  ctrl_upper_ge_shifted_bigM : ∀ j : Fin nu,
    uTilde j + wuBound j - inputBigM uLo uHi wuBound j * deltaB j ≤ b0 (Fin.natAdd nx j)

end InputConstraints

/-! ### Section 3.2: Neural Network Structural MILP Constraints -/

section NNConstraints

/-- Selection column vector `s(w_q) ∈ ℝ^{2 m}` in `tex/method.tex`:
`[e_q; 0]` if `w_q ≥ 0` and `[0; e_q]` if `w_q < 0`. -/
@[expose] noncomputable def signSelectCol {m : ℕ} (wq : ℝ) (q : Fin m) (r : Fin (m + m)) : ℝ := by
  classical
  exact if 0 ≤ wq then
    if r = Fin.castAdd m q then 1 else 0
  else
    if r = Fin.natAdd m q then 1 else 0

lemma signSelectCol_of_nonneg {m : ℕ} {wq : ℝ} (hw : 0 ≤ wq) (q : Fin m) (r : Fin (m + m)) :
    signSelectCol wq q r = if r = Fin.castAdd m q then 1 else 0 := by
  classical
  simp [signSelectCol, hw]

lemma signSelectCol_of_neg {m : ℕ} {wq : ℝ} (hw : wq < 0) (q : Fin m) (r : Fin (m + m)) :
    signSelectCol wq q r = if r = Fin.natAdd m q then 1 else 0 := by
  classical
  simp [signSelectCol, not_le.mpr hw]

/-- Sign-switching selection matrix `S_i(w^T) ∈ ℝ^{m × 2 m}` whose `q`-th row is `s(w_q)^T`
(`tex/method.tex`). -/
@[expose] noncomputable def signSelectMatrix {m : ℕ} (w : Fin m → ℝ) :
    Matrix (Fin m) (Fin (m + m)) ℝ :=
  Matrix.of fun q r ↦ signSelectCol (w q) q r

lemma signSelectMatrix_def {m : ℕ} (w : Fin m → ℝ) :
    signSelectMatrix w = Matrix.of fun q r ↦ signSelectCol (w q) q r := rfl

@[simp, grind =]
lemma signSelectMatrix_apply {m : ℕ} (w : Fin m → ℝ) (q : Fin m) (r : Fin (m + m)) :
    signSelectMatrix w q r = signSelectCol (w q) q r := rfl

/-- Affine interval propagation expression
`w^{(i)}_j S_i((w^{(i)}_j)^T) [uᵀ, vᵀ]ᵀ + b^{(i)}_j`. -/
@[expose] noncomputable def affineIntervalBound {m n : ℕ} (L : AffineLayer m n)
    (u v : Fin m → ℝ) (j : Fin n) : ℝ :=
  dotProduct (L.weight j)
    ((signSelectMatrix (L.weight j)).mulVec (concatVec u v)) + L.bias j

lemma affineIntervalBound_def {m n : ℕ} (L : AffineLayer m n)
    (u v : Fin m → ℝ) (j : Fin n) :
    affineIntervalBound L u v j =
      dotProduct (L.weight j)
        ((signSelectMatrix (L.weight j)).mulVec (concatVec u v)) + L.bias j := rfl

/-- Single hidden-layer MILP constraints (`\label{eq:mip_struct_linear}` and
`\label{eq:mip_struct_relu}`) mapping `[a_{i-1}, b_{i-1}]` through affine layer `L : ℝ^m → ℝ^k`
and ReLU activation with pre-computed neuron bounds `[zHatLo, zHatHi]`. -/
structure NNLayerStepConstraints {m k : ℕ} (L : AffineLayer m k)
    (zHatLo zHatHi : Fin k → ℝ) (aPrev bPrev : Fin m → ℝ) where
  /-- Pre-activation lower bound `â_i ∈ ℝ^k`. -/
  aHat : Fin k → ℝ
  /-- Pre-activation upper bound `b̂_i ∈ ℝ^k`. -/
  bHat : Fin k → ℝ
  /-- Post-ReLU lower bound `a_i ∈ ℝ^k`. -/
  aNext : Fin k → ℝ
  /-- Post-ReLU upper bound `b_i ∈ ℝ^k`. -/
  bNext : Fin k → ℝ
  /-- Binary indicator `δ^{--}_i ∈ {0, 1}^k` for inactive ReLU regime `â ≤ b̂ ≤ 0`. -/
  deltaMM : Fin k → ℝ
  /-- Binary indicator `δ^{-+}_i ∈ {0, 1}^k` for crossing ReLU regime `â ≤ 0 ≤ b̂`. -/
  deltaMP : Fin k → ℝ
  /-- Binary indicator `δ^{++}_i ∈ {0, 1}^k` for active ReLU regime `0 ≤ â ≤ b̂`. -/
  deltaPP : Fin k → ℝ
  /-- Pre-activation lower bound equation. -/
  aHat_eq : ∀ j : Fin k, aHat j = affineIntervalBound L aPrev bPrev j
  /-- Pre-activation upper bound equation. -/
  bHat_eq : ∀ j : Fin k, bHat j = affineIntervalBound L bPrev aPrev j
  /-- Pre-computed lower bound `ẑ̲_i ≤ â_i`. -/
  zHatLo_le_aHat : ∀ j : Fin k, zHatLo j ≤ aHat j
  /-- Pre-activation ordering `â_i ≤ b̂_i`. -/
  aHat_le_bHat : ∀ j : Fin k, aHat j ≤ bHat j
  /-- Pre-computed upper bound `b̂_i ≤ z̄̂_i`. -/
  bHat_le_zHatHi : ∀ j : Fin k, bHat j ≤ zHatHi j
  /-- `a_i ≥ â_i`. -/
  aNext_ge_aHat : ∀ j : Fin k, aHat j ≤ aNext j
  /-- `a_i ≤ â_i - ẑ̲_i (δ^{--}_i + δ^{-+}_i)`. -/
  aNext_le_shifted : ∀ j : Fin k,
    aNext j ≤ aHat j - zHatLo j * (deltaMM j + deltaMP j)
  /-- `a_i ≤ z̄̂_i δ^{++}_i`. -/
  aNext_le_upper : ∀ j : Fin k, aNext j ≤ zHatHi j * deltaPP j
  /-- `b_i ≥ b̂_i`. -/
  bNext_ge_bHat : ∀ j : Fin k, bHat j ≤ bNext j
  /-- `b_i ≤ b̂_i - ẑ̲_i δ^{--}_i`. -/
  bNext_le_shifted : ∀ j : Fin k, bNext j ≤ bHat j - zHatLo j * deltaMM j
  /-- `b_i ≤ z̄̂_i (δ^{-+}_i + δ^{++}_i)`. -/
  bNext_le_upper : ∀ j : Fin k,
    bNext j ≤ zHatHi j * (deltaMP j + deltaPP j)
  /-- Nonnegativity `0 ≤ a_i`. -/
  zero_le_aNext : ∀ j : Fin k, 0 ≤ aNext j
  /-- Ordering `a_i ≤ b_i`. -/
  aNext_le_bNext : ∀ j : Fin k, aNext j ≤ bNext j
  /-- Binary constraint `δ^{--}_{i,j} ∈ {0, 1}`. -/
  deltaMM_binary : ∀ j : Fin k, deltaMM j = 0 ∨ deltaMM j = 1
  /-- Binary constraint `δ^{-+}_{i,j} ∈ {0, 1}`. -/
  deltaMP_binary : ∀ j : Fin k, deltaMP j = 0 ∨ deltaMP j = 1
  /-- Binary constraint `δ^{++}_{i,j} ∈ {0, 1}`. -/
  deltaPP_binary : ∀ j : Fin k, deltaPP j = 0 ∨ deltaPP j = 1
  /-- Regime partition `δ^{--}_{i,j} + δ^{-+}_{i,j} + δ^{++}_{i,j} = 1`. -/
  delta_sum_one : ∀ j : Fin k, deltaMM j + deltaMP j + deltaPP j = 1

/-- Inductive MILP constraints propagating `[a_0, b_0]` across all hidden ReLU layers and the
final linear output layer of a `NeuralNetwork.ANNChain`. -/
inductive NNChainConstraints :
    {m n : ℕ} → ANNChain m n → (Fin n → ℝ) → (Fin n → ℝ) →
    (Fin m → ℝ) → (Fin m → ℝ) → (Fin n → ℝ) → (Fin n → ℝ) → Type
  | single {m n : ℕ} (L : AffineLayer m n)
      (zOutLo zOutHi : Fin n → ℝ) (a0 b0 : Fin m → ℝ) (aOut bOut : Fin n → ℝ)
      (hLo : ∀ j : Fin n, zOutLo j ≤ aOut j)
      (hOrd : ∀ j : Fin n, aOut j ≤ bOut j)
      (hHi : ∀ j : Fin n, bOut j ≤ zOutHi j)
      (hAEq : ∀ j : Fin n, aOut j = affineIntervalBound L a0 b0 j)
      (hBEq : ∀ j : Fin n, bOut j = affineIntervalBound L b0 a0 j) :
      NNChainConstraints (ANNChain.single L) zOutLo zOutHi a0 b0 aOut bOut
  | cons {m k n : ℕ} (head : AffineLayer m k) (tail : ANNChain k n)
      {zHiddenLo zHiddenHi : Fin k → ℝ} {a0 b0 : Fin m → ℝ}
      {zTailLo zTailHi aOut bOut : Fin n → ℝ}
      (step : NNLayerStepConstraints head zHiddenLo zHiddenHi a0 b0)
      (rest : NNChainConstraints tail zTailLo zTailHi step.aNext step.bNext aOut bOut) :
      NNChainConstraints (ANNChain.cons head tail) zTailLo zTailHi a0 b0 aOut bOut

end NNConstraints

/-! ### Section 3.3 & 3.4: Output Safety and Tracking Objective MILP Constraints -/

section OutputAndObjective

/-- MILP constraints enforcing output reachable hypercube `[x̲_{k+1}, x̄_{k+1}] ⊂ 𝒳` and
avoidance of a single obstacle hypercube `[x̲_u, x̄_u]` (`\label{eq:mip_actual_reachable}`,
`\label{eq:mip_out_unsafe}` in Proposition 3). -/
structure OutputBoxSafetyConstraints {nx : ℕ}
    (xLo xHi xuLo xuHi wxBound aOut bOut : Fin nx → ℝ) where
  /-- Lower bound `x̲_{k+1} ∈ ℝ^{n_x}` on the total one-step reachable set. -/
  xNextLo : Fin nx → ℝ
  /-- Upper bound `x̄_{k+1} ∈ ℝ^{n_x}` on the total one-step reachable set. -/
  xNextHi : Fin nx → ℝ
  /-- Binary variables `δ^u_1 ∈ {0, 1}^{n_x}` placing `[x̲_{k+1}, x̄_{k+1}]` below `x̲_u`. -/
  deltaU1 : Fin nx → ℝ
  /-- Binary variables `δ^u_2 ∈ {0, 1}^{n_x}` placing `[x̲_{k+1}, x̄_{k+1}]` above `x̄_u`. -/
  deltaU2 : Fin nx → ℝ
  /-- State space lower bound `x̲ ≤ x̲_{k+1}`. -/
  xLo_le_xNextLo : ∀ j : Fin nx, xLo j ≤ xNextLo j
  /-- Reachable box ordering `x̲_{k+1} ≤ x̄_{k+1}`. -/
  xNextLo_le_xNextHi : ∀ j : Fin nx, xNextLo j ≤ xNextHi j
  /-- State space upper bound `x̄_{k+1} ≤ x̄`. -/
  xNextHi_le_xHi : ∀ j : Fin nx, xNextHi j ≤ xHi j
  /-- Minkowski inflation lower bound `x̲_{k+1} = a_{k+1} - ε^x`. -/
  xNextLo_eq : ∀ j : Fin nx, xNextLo j = aOut j - wxBound j
  /-- Minkowski inflation upper bound `x̄_{k+1} = b_{k+1} + ε^x`. -/
  xNextHi_eq : ∀ j : Fin nx, xNextHi j = bOut j + wxBound j
  /-- `x̄_{k+1, j} ≤ x̄_j + (x̲_{u, j} - x̄_j) δ^u_{1, j}`. -/
  hi_le_below_obstacle : ∀ j : Fin nx,
    xNextHi j ≤ xHi j + (xuLo j - xHi j) * deltaU1 j
  /-- `x̄_{k+1, j} ≥ x̲_{u, j} - (x̲_{u, j} - x̲_j) δ^u_{1, j}`. -/
  hi_ge_below_obstacle : ∀ j : Fin nx,
    xuLo j - (xuLo j - xLo j) * deltaU1 j ≤ xNextHi j
  /-- `x̲_{k+1, j} ≥ x̲_j + (x̄_{u, j} - x̲_j) δ^u_{2, j}`. -/
  lo_ge_above_obstacle : ∀ j : Fin nx,
    xLo j + (xuHi j - xLo j) * deltaU2 j ≤ xNextLo j
  /-- `x̲_{k+1, j} ≤ x̄_{u, j} - (x̄_{u, j} - x̄_j) δ^u_{2, j}`. -/
  lo_le_above_obstacle : ∀ j : Fin nx,
    xNextLo j ≤ xuHi j - (xuHi j - xHi j) * deltaU2 j
  /-- Binary constraint `δ^u_{1, j} ∈ {0, 1}`. -/
  deltaU1_binary : ∀ j : Fin nx, deltaU1 j = 0 ∨ deltaU1 j = 1
  /-- Binary constraint `δ^u_{2, j} ∈ {0, 1}`. -/
  deltaU2_binary : ∀ j : Fin nx, deltaU2 j = 0 ∨ deltaU2 j = 1
  /-- Mutual exclusion `δ^u_{1, j} + δ^u_{2, j} ≤ 1`. -/
  deltaU_sum_le_one : ∀ j : Fin nx, deltaU1 j + deltaU2 j ≤ 1
  /-- Disjointness activation `∑_j (δ^u_{1, j} + δ^u_{2, j}) ≥ 1`. -/
  deltaU_total_ge_one : 1 ≤ ∑ j : Fin nx, (deltaU1 j + deltaU2 j)

/-- Multi-obstacle extension of `OutputBoxSafetyConstraints` over a union of obstacle
hypercubes `𝒳_u = ⋃ i, [xuLo i, xuHi i]` (`tex/method.tex` lines 266 and 297). -/
structure OutputMultiSafetyConstraints {nx : ℕ} {ι : Type*} [Fintype ι]
    (xLo xHi wxBound aOut bOut : Fin nx → ℝ) (xuLo xuHi : ι → Fin nx → ℝ) where
  /-- Lower bound `x̲_{k+1} ∈ ℝ^{n_x}` on the total one-step reachable set. -/
  xNextLo : Fin nx → ℝ
  /-- Upper bound `x̄_{k+1} ∈ ℝ^{n_x}` on the total one-step reachable set. -/
  xNextHi : Fin nx → ℝ
  /-- Per-obstacle lower-side binary variables `δ^{u,(i)}_1 ∈ {0, 1}^{n_x}`. -/
  deltaU1 : ι → Fin nx → ℝ
  /-- Per-obstacle upper-side binary variables `δ^{u,(i)}_2 ∈ {0, 1}^{n_x}`. -/
  deltaU2 : ι → Fin nx → ℝ
  /-- State space lower bound `x̲ ≤ x̲_{k+1}`. -/
  xLo_le_xNextLo : ∀ j : Fin nx, xLo j ≤ xNextLo j
  /-- Reachable box ordering `x̲_{k+1} ≤ x̄_{k+1}`. -/
  xNextLo_le_xNextHi : ∀ j : Fin nx, xNextLo j ≤ xNextHi j
  /-- State space upper bound `x̄_{k+1} ≤ x̄`. -/
  xNextHi_le_xHi : ∀ j : Fin nx, xNextHi j ≤ xHi j
  /-- Minkowski inflation lower bound `x̲_{k+1} = a_{k+1} - ε^x`. -/
  xNextLo_eq : ∀ j : Fin nx, xNextLo j = aOut j - wxBound j
  /-- Minkowski inflation upper bound `x̄_{k+1} = b_{k+1} + ε^x`. -/
  xNextHi_eq : ∀ j : Fin nx, xNextHi j = bOut j + wxBound j
  /-- Per-obstacle constraint. -/
  hi_le_below_obstacle : ∀ (i : ι) (j : Fin nx),
    xNextHi j ≤ xHi j + (xuLo i j - xHi j) * deltaU1 i j
  /-- Per-obstacle constraint. -/
  hi_ge_below_obstacle : ∀ (i : ι) (j : Fin nx),
    xuLo i j - (xuLo i j - xLo j) * deltaU1 i j ≤ xNextHi j
  /-- Per-obstacle constraint. -/
  lo_ge_above_obstacle : ∀ (i : ι) (j : Fin nx),
    xLo j + (xuHi i j - xLo j) * deltaU2 i j ≤ xNextLo j
  /-- Per-obstacle constraint. -/
  lo_le_above_obstacle : ∀ (i : ι) (j : Fin nx),
    xNextLo j ≤ xuHi i j - (xuHi i j - xHi j) * deltaU2 i j
  /-- Binary constraint `δ^{u,(i)}_{1, j} ∈ {0, 1}`. -/
  deltaU1_binary : ∀ (i : ι) (j : Fin nx), deltaU1 i j = 0 ∨ deltaU1 i j = 1
  /-- Binary constraint `δ^{u,(i)}_{2, j} ∈ {0, 1}`. -/
  deltaU2_binary : ∀ (i : ι) (j : Fin nx), deltaU2 i j = 0 ∨ deltaU2 i j = 1
  /-- Mutual exclusion `δ^{u,(i)}_{1, j} + δ^{u,(i)}_{2, j} ≤ 1`. -/
  deltaU_sum_le_one : ∀ (i : ι) (j : Fin nx), deltaU1 i j + deltaU2 i j ≤ 1
  /-- Disjointness activation `∑_j (δ^{u,(i)}_{1, j} + δ^{u,(i)}_{2, j}) ≥ 1`. -/
  deltaU_total_ge_one : ∀ i : ι, 1 ≤ ∑ j : Fin nx, (deltaU1 i j + deltaU2 i j)

/-- Strict separation refinement of `OutputMultiSafetyConstraints` avoiding closed obstacle
boundaries (`\label{eq:mip_out_unsafe}` repaired for closed boxes `Set.Icc`). -/
structure StrictOutputMultiSafetyConstraints {nx : ℕ} {ι : Type*} [Fintype ι]
    (xLo xHi wxBound aOut bOut : Fin nx → ℝ) (xuLo xuHi : ι → Fin nx → ℝ) extends
    OutputMultiSafetyConstraints xLo xHi wxBound aOut bOut xuLo xuHi where
  /-- Strict separation when `δ^{u,(i)}_{1, j} = 1`. -/
  strict_below_obstacle : ∀ (i : ι) (j : Fin nx), deltaU1 i j = 1 → xNextHi j < xuLo i j
  /-- Strict separation when `δ^{u,(i)}_{2, j} = 1`. -/
  strict_above_obstacle : ∀ (i : ι) (j : Fin nx), deltaU2 i j = 1 → xuHi i j < xNextLo j

/-- Epigraph slack constraints `\label{eq:mip_objective}` linearizing the worst-case
`ℓ_1`-distance `max_{x ∈ [x̲_{k+1}, x̄_{k+1}]} ‖x - x^r‖_1`. -/
structure ObjectiveEpigraphConstraints {nx : ℕ}
    (xNextLo xNextHi xRef : Fin nx → ℝ) where
  /-- Nonnegative slack vector `λ ∈ ℝ^{n_x}`. -/
  slack : Fin nx → ℝ
  /-- `λ ≥ 0`. -/
  slack_nonneg : ∀ q : Fin nx, 0 ≤ slack q
  /-- `-λ ≤ x̲_{k+1} - x^r`. -/
  lo_ge_neg_slack : ∀ q : Fin nx, -slack q ≤ xNextLo q - xRef q
  /-- `x̲_{k+1} - x^r ≤ λ`. -/
  lo_le_slack : ∀ q : Fin nx, xNextLo q - xRef q ≤ slack q
  /-- `-λ ≤ x̄_{k+1} - x^r`. -/
  hi_ge_neg_slack : ∀ q : Fin nx, -slack q ≤ xNextHi q - xRef q
  /-- `x̄_{k+1} - x^r ≤ λ`. -/
  hi_le_slack : ∀ q : Fin nx, xNextHi q - xRef q ≤ slack q

/-- Complete feasible point of the Robust Constrained Tracking Control MILP. -/
structure TrackingMILPConstraints {nx nu : ℕ} {ι : Type*} [Fintype ι]
    (net : ANNChain (nx + nu) nx)
    (yk wyBound xLo xHi xRef wxBound zOutLo zOutHi : Fin nx → ℝ)
    (xuLo xuHi : ι → Fin nx → ℝ)
    (uLo uHi wuBound : Fin nu → ℝ) where
  /-- Input feasibility constraints. -/
  input : InputFeasibilityConstraints yk wyBound xLo xHi uLo uHi wuBound
  /-- Lower bound `a_{k+1} ∈ ℝ^{n_x}` on the nominal NN output reachable set. -/
  aOut : Fin nx → ℝ
  /-- Upper bound `b_{k+1} ∈ ℝ^{n_x}` on the nominal NN output reachable set. -/
  bOut : Fin nx → ℝ
  /-- NN structural constraints. -/
  nn : NNChainConstraints net zOutLo zOutHi input.a0 input.b0 aOut bOut
  /-- Output safety constraints. -/
  output : OutputMultiSafetyConstraints xLo xHi wxBound aOut bOut xuLo xuHi
  /-- Tracking objective epigraph constraints. -/
  objective : ObjectiveEpigraphConstraints output.xNextLo output.xNextHi xRef

/-- Objective value `∑_{q=1}^{n_x} λ_q` of a feasible point of MILP `\label{eq:mip}`. -/
@[expose] def TrackingMILPConstraints.objectiveValue {nx nu : ℕ} {ι : Type*} [Fintype ι]
    {net : ANNChain (nx + nu) nx}
    {yk wyBound xLo xHi xRef wxBound zOutLo zOutHi : Fin nx → ℝ}
    {xuLo xuHi : ι → Fin nx → ℝ}
    {uLo uHi wuBound : Fin nu → ℝ}
    (sol : TrackingMILPConstraints net yk wyBound xLo xHi xRef wxBound zOutLo zOutHi
      xuLo xuHi uLo uHi wuBound) : ℝ :=
  ∑ q : Fin nx, sol.objective.slack q

lemma TrackingMILPConstraints.objectiveValue_def {nx nu : ℕ} {ι : Type*} [Fintype ι]
    {net : ANNChain (nx + nu) nx}
    {yk wyBound xLo xHi xRef wxBound zOutLo zOutHi : Fin nx → ℝ}
    {xuLo xuHi : ι → Fin nx → ℝ}
    {uLo uHi wuBound : Fin nu → ℝ}
    (sol : TrackingMILPConstraints net yk wyBound xLo xHi xRef wxBound zOutLo zOutHi
      xuLo xuHi uLo uHi wuBound) :
    sol.objectiveValue = ∑ q : Fin nx, sol.objective.slack q := rfl

/-- Global optimality (`argmin` in `\label{eq:mip}`) of a feasible MILP solution `sol`. -/
def IsTrackingMILPOptimal {nx nu : ℕ} {ι : Type*} [Fintype ι]
    {net : ANNChain (nx + nu) nx}
    {yk wyBound xLo xHi xRef wxBound zOutLo zOutHi : Fin nx → ℝ}
    {xuLo xuHi : ι → Fin nx → ℝ}
    {uLo uHi wuBound : Fin nu → ℝ}
    (sol : TrackingMILPConstraints net yk wyBound xLo xHi xRef wxBound zOutLo zOutHi
      xuLo xuHi uLo uHi wuBound) : Prop :=
  ∀ other : TrackingMILPConstraints net yk wyBound xLo xHi xRef wxBound zOutLo zOutHi
      xuLo xuHi uLo uHi wuBound,
    sol.objectiveValue ≤ other.objectiveValue

end OutputAndObjective

end Papers.arxiv_2312_06810
