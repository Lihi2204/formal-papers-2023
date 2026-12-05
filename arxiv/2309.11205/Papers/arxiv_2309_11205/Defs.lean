module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adel Albshri, Ali Alzubaidi, Ellis
   Solaiman, "A Model-Based Machine Learning Approach for Assessing the Performance of
   Blockchain Applications", arXiv:2309.11205, https://arxiv.org/abs/2309.11205. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Algorithms.Lean.MergeSort.MergeSort
public import CslibFrontier.Foundations.Analysis.LpNorm
public import CslibFrontier.MachineLearning.LossMinimization.Basic
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Logic.Relation
public import Mathlib.Order.Prod.Lex.Basic

import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Core Definitions for Model-Based Blockchain Performance Evaluation (`arXiv:2309.11205`)

Core structures, distance metrics, $k$-NN regression (Algorithm 1), min-max normalization,
root mean square error (RMSE), Improved Salp Optimization (ISO) update equations, rough-set
approximations and goodness function (Definition 1), and ISO state/cost models for
Adel Albshri, Ali Alzubaidi, and Ellis Solaiman, *A Model-Based Machine Learning Approach for
Assessing the Performance of Blockchain Applications* (`arXiv:2309.11205`, `main.tex`).

## Main definitions

* `Sample`: a blockchain configuration vector in `EuclideanSpace ℝ (Fin d)` paired with `m`
  performance metric outputs (Section 3.1, `main.tex:191-209`).
* `euclideanDist`: Euclidean distance `l(u₀, uᵢ) = √((V_{u₀} - V_{uᵢ})ᵀ (V_{u₀} - V_{uᵢ}))`
  (Section 3.2, Eq. (1) `\label{EucMat}`, `main.tex:214-223`).
* `DistKey`, `knnKeys`, `knnSortTimed`, `knnSortedKeys`, `knnNeighbors`, `knnPredict`:
  $k$-NN regression algorithm (Algorithm 1 `\label{knnAlgo}`, `main.tex:225-256`), using
  `Cslib.Algorithms.Lean.TimeM.mergeSort` for verified sorting and comparison complexity.
* `featureMin`, `featureMax`, `minMaxNormalize`: min-max feature normalization
  (Section 4.2, `main.tex:572-581`).
* `rmse`, `mae`, `squaredLoss`: root mean square error and mean absolute error
  (Section 4.2, `main.tex:584-586`), connected to `Cslib.lpNorm` and
  `Cslib.MachineLearning.empiricalRisk`.
* `isoDecay`, `isoLeaderUpdate`, `isoMeanDiff`: ISO decay coefficient `r = 2 exp(-4m/L)`,
  leader update Eq. (2), and non-leader mean difference Eq. (3) (`\label{Diff2}`,
  `main.tex:280-293`).
* `goodSalps`, `ambiguousSalps`, `isoLiteralRel`, `isoTolRel`, `isoEqvRel`,
  `relNeighborhood`, `lowerApprox`, `upperApprox`, `boundaryApprox`, `goodness`,
  `classLowerApprox`, `classUpperApprox`, `classBoundaryApprox`, `classGoodness`:
  rough-set approximations and goodness function (Definition 1, `main.tex:296-321`).
* `IsoState`, `IsoStepConfig`, `isoStep`, `isoRun`: state-transition semantics for
  Algorithm 2 (`\label{algo:SO}`, `main.tex:323-382`).
-/

public section

open scoped Matrix

namespace Papers.arxiv_2309_11205

/-! ### Section 3.1–3.2: Configuration Samples and Euclidean Distance -/

/-- A blockchain configuration-performance observation consisting of `d` input configuration
parameters `params` and `m` observed performance metrics `metrics`
(Section 3.1–3.2, `main.tex:191-209`). -/
@[ext]
structure Sample (d m : ℕ) where
  /-- Input configuration parameter vector `V'_{u_i} ∈ ℝ^d`. -/
  params : EuclideanSpace ℝ (Fin d)
  /-- Observed performance metrics `(v_{i,1}, …, v_{i,m}) ∈ ℝ^m`. -/
  metrics : Fin m → ℝ

/-- Euclidean distance between two configuration parameter vectors as defined in Eq. (1)
(`\label{EucMat}`, `main.tex:214-218`):
`l(u₀, uᵢ) = √((V_{u₀} - V_{uᵢ})ᵀ (V_{u₀} - V_{uᵢ}))`. -/
noncomputable def euclideanDist {d : ℕ} (u v : EuclideanSpace ℝ (Fin d)) : ℝ :=
  Real.sqrt ((u.ofLp - v.ofLp) ⬝ᵥ (u.ofLp - v.ofLp))

/-- Eq. (1) agrees identically with Mathlib's `EuclideanSpace` metric
`dist u v`. -/
theorem euclideanDist_eq_dist {d : ℕ} (u v : EuclideanSpace ℝ (Fin d)) :
    euclideanDist u v = dist u v := by
  rw [euclideanDist, EuclideanSpace.dist_eq]
  congr 1
  simp only [dotProduct, Pi.sub_apply, Real.dist_eq, sq_abs]
  exact Finset.sum_congr rfl fun _ _ ↦ (sq _).symm

/-! ### Section 3.2: Algorithm 1 $k$-NN Regression -/

/-- A sample index paired with its Euclidean distance to a query point, ordered
lexicographically by `(distance, index)` for deterministic tie-breaking in Algorithm 1. -/
@[ext]
structure DistKey (N : ℕ) where
  /-- Distance from the query point to training sample `index`. -/
  distance : ℝ
  /-- Index of the training sample in `Fin N`. -/
  index : Fin N

/-- Lexicographic linear order on `DistKey N`, ordering primarily by ascending distance and
breaking ties deterministically by ascending sample index. -/
noncomputable instance instLinearOrderDistKey {N : ℕ} : LinearOrder (DistKey N) :=
  LinearOrder.lift' (fun k : DistKey N ↦ toLex (k.distance, k.index)) fun _ _ h ↦
    DistKey.ext (congrArg Prod.fst (toLex.injective h)) (congrArg Prod.snd (toLex.injective h))

/-- Characterization of the lexicographic order on `DistKey N`. -/
theorem distKey_le_iff {N : ℕ} (a b : DistKey N) :
    a ≤ b ↔ a.distance < b.distance ∨ (a.distance = b.distance ∧ a.index ≤ b.index) := by
  change toLex (a.distance, a.index) ≤ toLex (b.distance, b.index) ↔ _
  rw [Prod.Lex.le_iff]
  rfl

/-- Distance ordering is preserved monotonically by `DistKey` ordering. -/
theorem distKey_distance_le_of_le {N : ℕ} {a b : DistKey N} (h : a ≤ b) :
    a.distance ≤ b.distance := by
  rcases (distKey_le_iff a b).mp h with hlt | ⟨heq, _⟩
  · exact le_of_lt hlt
  · exact le_of_eq heq

/-- Strictly smaller Euclidean distance implies strict order on `DistKey`. -/
theorem distKey_lt_of_distance_lt {N : ℕ} {a b : DistKey N} (h : a.distance < b.distance) :
    a < b := by
  change toLex (a.distance, a.index) < toLex (b.distance, b.index)
  exact Prod.Lex.lt_iff.mpr (Or.inl h)

/-- Unsorted list of `(distance, index)` pairs computed in the first loop of Algorithm 1
(`\label{knnAlgo}`, `main.tex:238-241`). -/
noncomputable def knnKeys {N d m : ℕ} (D : Fin N → Sample d m)
    (u₀ : EuclideanSpace ℝ (Fin d)) : List (DistKey N) :=
  (List.finRange N).map (fun i ↦ ⟨euclideanDist u₀ (D i).params, i⟩)

/-- Timed merge sort of `knnKeys D u₀` in ascending distance order, reusing
`Cslib.Algorithms.Lean.TimeM.mergeSort` (Algorithm 1, `main.tex:243`). -/
noncomputable def knnSortTimed {N d m : ℕ} (D : Fin N → Sample d m)
    (u₀ : EuclideanSpace ℝ (Fin d)) : Cslib.Algorithms.Lean.TimeM ℕ (List (DistKey N)) :=
  Cslib.Algorithms.Lean.TimeM.mergeSort (knnKeys D u₀)

/-- Distance-sorted list of training keys produced by Algorithm 1 (`main.tex:243`). -/
noncomputable def knnSortedKeys {N d m : ℕ} (D : Fin N → Sample d m)
    (u₀ : EuclideanSpace ℝ (Fin d)) : List (DistKey N) :=
  (knnSortTimed D u₀).ret

/-- First `k` nearest neighbor keys selected by Algorithm 1 (`main.tex:245`). -/
noncomputable def knnNeighbors {N d m : ℕ} (D : Fin N → Sample d m)
    (u₀ : EuclideanSpace ℝ (Fin d)) (k : ℕ) : List (DistKey N) :=
  (knnSortedKeys D u₀).take k

/-- Predicted performance metric vector produced by Algorithm 1 (`\label{knnAlgo}`,
`main.tex:247-253`): average of the `k` nearest neighbors' metric values for each metric
`j ∈ Fin m`. -/
noncomputable def knnPredict {N d m : ℕ} (D : Fin N → Sample d m)
    (u₀ : EuclideanSpace ℝ (Fin d)) (k : ℕ) (j : Fin m) : ℝ :=
  ((knnNeighbors D u₀ k).map (fun e ↦ (D e.index).metrics j)).sum / (k : ℝ)

/-- Every key in `knnKeys D u₀` records the exact Euclidean distance to its indexed sample. -/
theorem mem_knnKeys_iff {N d m : ℕ} (D : Fin N → Sample d m)
    (u₀ : EuclideanSpace ℝ (Fin d)) (e : DistKey N) :
    e ∈ knnKeys D u₀ ↔ e.distance = euclideanDist u₀ (D e.index).params := by
  simp only [knnKeys, List.mem_map, List.mem_finRange, true_and]
  constructor
  · rintro ⟨i, rfl⟩
    rfl
  · intro h
    refine ⟨e.index, ?_⟩
    exact DistKey.ext h.symm rfl

/-- Length of `knnKeys D u₀` equals the dataset size `N`. -/
@[simp]
theorem length_knnKeys {N d m : ℕ} (D : Fin N → Sample d m)
    (u₀ : EuclideanSpace ℝ (Fin d)) :
    (knnKeys D u₀).length = N := by
  simp [knnKeys]

/-- Explicit formula for the `j`-th predicted metric of `knnPredict`. -/
theorem knnPredict_eq_sum_div {N d m : ℕ} (D : Fin N → Sample d m)
    (u₀ : EuclideanSpace ℝ (Fin d)) (k : ℕ) (j : Fin m) :
    knnPredict D u₀ k j =
      ((knnNeighbors D u₀ k).map (fun e ↦ (D e.index).metrics j)).sum / (k : ℝ) := by
  rw [knnPredict]

/-- `knnSortTimed D u₀` invokes `Cslib.Algorithms.Lean.TimeM.mergeSort` on `knnKeys D u₀`. -/
theorem knnSortTimed_eq_mergeSort {N d m : ℕ} (D : Fin N → Sample d m)
    (u₀ : EuclideanSpace ℝ (Fin d)) :
    knnSortTimed D u₀ = Cslib.Algorithms.Lean.TimeM.mergeSort (knnKeys D u₀) := by
  rw [knnSortTimed]

/-- `knnSortedKeys D u₀` is the returned list of `knnSortTimed D u₀`. -/
theorem knnSortedKeys_eq_ret {N d m : ℕ} (D : Fin N → Sample d m)
    (u₀ : EuclideanSpace ℝ (Fin d)) :
    knnSortedKeys D u₀ = (knnSortTimed D u₀).ret := by
  rw [knnSortedKeys]

/-- `knnNeighbors D u₀ k` takes the first `k` entries of `knnSortedKeys D u₀`. -/
theorem knnNeighbors_eq_take {N d m : ℕ} (D : Fin N → Sample d m)
    (u₀ : EuclideanSpace ℝ (Fin d)) (k : ℕ) :
    knnNeighbors D u₀ k = (knnSortedKeys D u₀).take k := by
  rw [knnNeighbors]

/-- `knnKeys D u₀` maps `List.finRange N` to distance-index keys. -/
theorem knnKeys_eq_map_finRange {N d m : ℕ} (D : Fin N → Sample d m)
    (u₀ : EuclideanSpace ℝ (Fin d)) :
    knnKeys D u₀ = (List.finRange N).map (fun i ↦ ⟨euclideanDist u₀ (D i).params, i⟩) := by
  rw [knnKeys]

/-! ### Section 4.2: Min-Max Feature Normalization and RMSE -/

/-- Minimum value of a feature vector `v : Fin N → ℝ` over a nonempty dataset (`0 < N`). -/
def featureMin {N : ℕ} (hN : 0 < N) (v : Fin N → ℝ) : ℝ :=
  Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hN⟩⟩) v

/-- Maximum value of a feature vector `v : Fin N → ℝ` over a nonempty dataset (`0 < N`). -/
def featureMax {N : ℕ} (hN : 0 < N) (v : Fin N → ℝ) : ℝ :=
  Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hN⟩⟩) v

/-- Min-max normalized feature value from Section 4.2 (`main.tex:573-577`):
`v̂_i = (v_i - min_k v_k) / (max_k v_k - min_k v_k)`. -/
noncomputable def minMaxNormalize {N : ℕ} (hN : 0 < N) (v : Fin N → ℝ) (i : Fin N) : ℝ :=
  (v i - featureMin hN v) / (featureMax hN v - featureMin hN v)

/-- `featureMin` is a lower bound for all feature entries. -/
theorem featureMin_le {N : ℕ} (hN : 0 < N) (v : Fin N → ℝ) (i : Fin N) :
    featureMin hN v ≤ v i :=
  Finset.inf'_le v (Finset.mem_univ i)

/-- `featureMax` is an upper bound for all feature entries. -/
theorem le_featureMax {N : ℕ} (hN : 0 < N) (v : Fin N → ℝ) (i : Fin N) :
    v i ≤ featureMax hN v :=
  Finset.le_sup' v (Finset.mem_univ i)

/-- `featureMin` is attained by some sample index. -/
theorem exists_eq_featureMin {N : ℕ} (hN : 0 < N) (v : Fin N → ℝ) :
    ∃ i : Fin N, v i = featureMin hN v := by
  have hne : (Finset.univ : Finset (Fin N)).Nonempty :=
    Finset.univ_nonempty_iff.mpr ⟨⟨0, hN⟩⟩
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_inf' hne v
  exact ⟨i, hi.symm⟩

/-- `featureMax` is attained by some sample index. -/
theorem exists_eq_featureMax {N : ℕ} (hN : 0 < N) (v : Fin N → ℝ) :
    ∃ i : Fin N, v i = featureMax hN v := by
  have hne : (Finset.univ : Finset (Fin N)).Nonempty :=
    Finset.univ_nonempty_iff.mpr ⟨⟨0, hN⟩⟩
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' hne v
  exact ⟨i, hi.symm⟩

/-- Explicit quotient form of `minMaxNormalize`. -/
theorem minMaxNormalize_eq_div {N : ℕ} (hN : 0 < N) (v : Fin N → ℝ) (i : Fin N) :
    minMaxNormalize hN v i = (v i - featureMin hN v) / (featureMax hN v - featureMin hN v) := by
  rw [minMaxNormalize]

/-- Squared error loss `‖y - yHat‖²` on a normed additive group `E`, for connecting RMSE to
`Cslib.MachineLearning.empiricalRisk`. -/
def squaredLoss {X E : Type*} [NormedAddCommGroup E] (f : X → E) (z : X × E) : ℝ :=
  ‖z.2 - f z.1‖ ^ 2

/-- Root Mean Square Error (RMSE) from Section 4.2 (`main.tex:584-586`), defined directly
via `Cslib.lpNorm 2` on pointwise residual norms `‖y i - yHat i‖`. -/
noncomputable def rmse {N : ℕ} {E : Type*} [NormedAddCommGroup E] (y yHat : Fin N → E) : ℝ :=
  Cslib.lpNorm 2 (fun i ↦ ‖y i - yHat i‖)

/-- Mean Absolute Error (MAE), defined via `Cslib.lpNorm 1` on pointwise residual norms. -/
noncomputable def mae {N : ℕ} {E : Type*} [NormedAddCommGroup E] (y yHat : Fin N → E) : ℝ :=
  Cslib.lpNorm 1 (fun i ↦ ‖y i - yHat i‖)

/-- `rmse` coincides with `Cslib.lpNorm 2` of the residual norms. -/
theorem rmse_eq_lpNorm {N : ℕ} {E : Type*} [NormedAddCommGroup E] (y yHat : Fin N → E) :
    rmse y yHat = Cslib.lpNorm 2 (fun i ↦ ‖y i - yHat i‖) := by
  rw [rmse]

/-- `mae` coincides with `Cslib.lpNorm 1` of the residual norms. -/
theorem mae_eq_lpNorm {N : ℕ} {E : Type*} [NormedAddCommGroup E] (y yHat : Fin N → E) :
    mae y yHat = Cslib.lpNorm 1 (fun i ↦ ‖y i - yHat i‖) := by
  rw [mae]

/-- `squaredLoss` evaluates to the squared norm of the residual. -/
theorem squaredLoss_apply {X E : Type*} [NormedAddCommGroup E] (f : X → E) (z : X × E) :
    squaredLoss f z = ‖z.2 - f z.1‖ ^ 2 := by
  rw [squaredLoss]

/-! ### Section 3.3: ISO Parameter Updates and Rough-Set Approximations (Definition 1) -/

/-- Decay coefficient `r = 2 exp(-4m / L)` from Section 3.3 (`main.tex:291-293`). -/
noncomputable def isoDecay (m L : ℝ) : ℝ :=
  2 * Real.exp (-(4 * m / L))

/-- Explicit exponential expression for `isoDecay`. -/
theorem isoDecay_eq (m L : ℝ) : isoDecay m L = 2 * Real.exp (-(4 * m / L)) := by
  rw [isoDecay]

/-- Leader salp position update from Eq. (2) (`main.tex:280-282`):
`S_{i_k} = S_{i_{k-1}} + r² (ub - lb) + r lb`. -/
noncomputable def isoLeaderUpdate {d : ℕ} (s lb ub : EuclideanSpace ℝ (Fin d)) (r : ℝ) :
    EuclideanSpace ℝ (Fin d) :=
  s + r ^ 2 • (ub - lb) + r • lb

/-- Coordinate formula for the leader salp update Eq. (2). -/
theorem isoLeaderUpdate_apply {d : ℕ} (s lb ub : EuclideanSpace ℝ (Fin d)) (r : ℝ) (c : Fin d) :
    (isoLeaderUpdate s lb ub r) c = s c + r ^ 2 * (ub c - lb c) + r * lb c := by
  simp [isoLeaderUpdate]

/-- Non-leader mean difference vector `D_i` from Eq. (3) (`\label{Diff2}`, `main.tex:286-289`):
`D_i = (1 / m) ∑_{j ∈ P_k} (r₁ S_i - S_j)` where `m = |P_k|` is the number of leaders. -/
noncomputable def isoMeanDiff {P d : ℕ} (s : EuclideanSpace ℝ (Fin d)) (r₁ : ℝ)
    (leaders : Finset (Fin P)) (pos : Fin P → EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  (1 / (leaders.card : ℝ)) • ∑ j ∈ leaders, (r₁ • s - pos j)

/-- Explicit scaled-sum form of `isoMeanDiff`. -/
theorem isoMeanDiff_eq_smul_sum {P d : ℕ} (s : EuclideanSpace ℝ (Fin d)) (r₁ : ℝ)
    (leaders : Finset (Fin P)) (pos : Fin P → EuclideanSpace ℝ (Fin d)) :
    isoMeanDiff s r₁ leaders pos =
      (1 / (leaders.card : ℝ)) • ∑ j ∈ leaders, (r₁ • s - pos j) := by
  rw [isoMeanDiff]

/-- Set of good salps `S⁺_j = { i | f_{S_{i_j}} > τ }` exceeding threshold `τ`
(Section 3.3, `main.tex:296`). -/
noncomputable def goodSalps {P : ℕ} (fitness : Fin P → ℝ) (τ : ℝ) : Finset (Fin P) :=
  @Finset.filter (Fin P) (fun i ↦ τ < fitness i) (Classical.decPred _) Finset.univ

/-- Set of ambiguous salps `S⁻_j = { i | f_{S_{i_j}} ≤ τ }` (Section 3.3, `main.tex:296`). -/
noncomputable def ambiguousSalps {P : ℕ} (fitness : Fin P → ℝ) (τ : ℝ) : Finset (Fin P) :=
  @Finset.filter (Fin P) (fun i ↦ fitness i ≤ τ) (Classical.decPred _) Finset.univ

/-- Membership in `goodSalps`. -/
theorem mem_goodSalps_iff {P : ℕ} (fitness : Fin P → ℝ) (τ : ℝ) (i : Fin P) :
    i ∈ goodSalps fitness τ ↔ τ < fitness i := by
  simp [goodSalps]

/-- Membership in `ambiguousSalps`. -/
theorem mem_ambiguousSalps_iff {P : ℕ} (fitness : Fin P → ℝ) (τ : ℝ) (i : Fin P) :
    i ∈ ambiguousSalps fitness τ ↔ fitness i ≤ τ := by
  simp [ambiguousSalps]

/-- Literal relation `E` from Definition 1 Eq. (4) (`main.tex:298-301`):
`l(S_i, S_k) < (1/2) * ‖D_i - D_k‖`. -/
def isoLiteralRel {P d : ℕ} (pos D : Fin P → EuclideanSpace ℝ (Fin d)) (i k : Fin P) : Prop :=
  euclideanDist (pos i) (pos k) < (1 / 2 : ℝ) * dist (D i) (D k)

/-- Non-strict tolerance relaxation of Eq. (4): `l(S_i, S_k) ≤ (1/2) * ‖D_i - D_k‖`. -/
def isoTolRel {P d : ℕ} (pos D : Fin P → EuclideanSpace ℝ (Fin d)) (i k : Fin P) : Prop :=
  euclideanDist (pos i) (pos k) ≤ (1 / 2 : ℝ) * dist (D i) (D k)

/-- Equivalence relation generated by `isoLiteralRel` via `Relation.EqvGen`, providing a
canonical Pawlak equivalence-relation repair for Definition 1. -/
def isoEqvRel {P d : ℕ} (pos D : Fin P → EuclideanSpace ℝ (Fin d)) : Fin P → Fin P → Prop :=
  Relation.EqvGen (isoLiteralRel pos D)

/-- Characterization of `isoLiteralRel` using `EuclideanSpace` distance. -/
theorem isoLiteralRel_iff {P d : ℕ} (pos D : Fin P → EuclideanSpace ℝ (Fin d)) (i k : Fin P) :
    isoLiteralRel pos D i k ↔ dist (pos i) (pos k) < (1 / 2 : ℝ) * dist (D i) (D k) := by
  rw [isoLiteralRel, euclideanDist_eq_dist]

/-- Characterization of `isoTolRel` using `EuclideanSpace` distance. -/
theorem isoTolRel_iff {P d : ℕ} (pos D : Fin P → EuclideanSpace ℝ (Fin d)) (i k : Fin P) :
    isoTolRel pos D i k ↔ dist (pos i) (pos k) ≤ (1 / 2 : ℝ) * dist (D i) (D k) := by
  rw [isoTolRel, euclideanDist_eq_dist]

/-- Characterization of `isoEqvRel` as the equivalence relation generated by `isoLiteralRel`. -/
theorem isoEqvRel_iff {P d : ℕ} (pos D : Fin P → EuclideanSpace ℝ (Fin d)) (i k : Fin P) :
    isoEqvRel pos D i k ↔ Relation.EqvGen (isoLiteralRel pos D) i k := by
  rw [isoEqvRel]

/-- `isoEqvRel pos D` is genuinely an equivalence relation on `Fin P`. -/
theorem isoEqvRel_equivalence {P d : ℕ} (pos D : Fin P → EuclideanSpace ℝ (Fin d)) :
    Equivalence (isoEqvRel pos D) :=
  Relation.EqvGen.is_equivalence (isoLiteralRel pos D)

/-- Neighborhood `E_i = { k | R i k }` of salp `i` under relation `R` (Eq. (4)). -/
noncomputable def relNeighborhood {P : ℕ} (R : Fin P → Fin P → Prop) (i : Fin P) :
    Finset (Fin P) :=
  @Finset.filter (Fin P) (fun k ↦ R i k) (Classical.decPred _) Finset.univ

/-- Membership in `relNeighborhood R i`. -/
theorem mem_relNeighborhood_iff {P : ℕ} (R : Fin P → Fin P → Prop) (i k : Fin P) :
    k ∈ relNeighborhood R i ↔ R i k := by
  simp [relNeighborhood]

/-- Point-level Pawlak lower approximation `{ i | E_i ⊆ S }` (Eq. (5) `\label{eq:lw}`). -/
noncomputable def lowerApprox {P : ℕ} (R : Fin P → Fin P → Prop) (S : Finset (Fin P)) :
    Finset (Fin P) :=
  @Finset.filter (Fin P) (fun i ↦ relNeighborhood R i ⊆ S) (Classical.decPred _) Finset.univ

/-- Point-level Pawlak upper approximation `{ i | (E_i ∩ S).Nonempty }`
(Eq. (6) `\label{eq:}`). -/
noncomputable def upperApprox {P : ℕ} (R : Fin P → Fin P → Prop) (S : Finset (Fin P)) :
    Finset (Fin P) :=
  @Finset.filter (Fin P) (fun i ↦ (relNeighborhood R i ∩ S).Nonempty)
    (Classical.decPred _) Finset.univ

/-- Point-level rough-set boundary region `BND(S) = upperApprox R S \ lowerApprox R S`
(Eq. (7) `\label{bnd}`). -/
noncomputable def boundaryApprox {P : ℕ} (R : Fin P → Fin P → Prop) (S : Finset (Fin P)) :
    Finset (Fin P) :=
  upperApprox R S \ lowerApprox R S

/-- Point-level goodness function `γ = |lowerApprox R S| / P` (Eq. (8), `main.tex:318-320`). -/
noncomputable def goodness {P : ℕ} (R : Fin P → Fin P → Prop) (S : Finset (Fin P)) : ℝ :=
  ((lowerApprox R S).card : ℝ) / (P : ℝ)

/-- Class-family lower approximation `{ E_i | E_i ⊆ S }` matching the literal set-of-sets
notation of Eq. (5) (`\label{eq:lw}`, `main.tex:305-308`). -/
noncomputable def classLowerApprox {P : ℕ} (R : Fin P → Fin P → Prop) (S : Finset (Fin P)) :
    Finset (Finset (Fin P)) :=
  @Finset.filter (Finset (Fin P)) (fun E ↦ E ⊆ S) (Classical.decPred _)
    (Finset.univ.image (relNeighborhood R))

/-- Class-family upper approximation `{ E_i | (E_i ∩ S).Nonempty }` matching the literal
set-of-sets notation of Eq. (6) (`main.tex:309-312`). -/
noncomputable def classUpperApprox {P : ℕ} (R : Fin P → Fin P → Prop) (S : Finset (Fin P)) :
    Finset (Finset (Fin P)) :=
  @Finset.filter (Finset (Fin P)) (fun E ↦ (E ∩ S).Nonempty) (Classical.decPred _)
    (Finset.univ.image (relNeighborhood R))

/-- Class-family boundary region `classUpperApprox R S \ classLowerApprox R S`
(Eq. (7) `\label{bnd}`, `main.tex:313-316`). -/
noncomputable def classBoundaryApprox {P : ℕ} (R : Fin P → Fin P → Prop) (S : Finset (Fin P)) :
    Finset (Finset (Fin P)) :=
  classUpperApprox R S \ classLowerApprox R S

/-- Class-family goodness `γ_cls = |classLowerApprox R S| / P` (Eq. (8), `main.tex:318-320`). -/
noncomputable def classGoodness {P : ℕ} (R : Fin P → Fin P → Prop) (S : Finset (Fin P)) : ℝ :=
  ((classLowerApprox R S).card : ℝ) / (P : ℝ)

/-- Membership characterization for `lowerApprox`. -/
theorem mem_lowerApprox_iff {P : ℕ} (R : Fin P → Fin P → Prop) (S : Finset (Fin P)) (i : Fin P) :
    i ∈ lowerApprox R S ↔ relNeighborhood R i ⊆ S := by
  simp [lowerApprox]

/-- Membership characterization for `upperApprox`. -/
theorem mem_upperApprox_iff {P : ℕ} (R : Fin P → Fin P → Prop) (S : Finset (Fin P)) (i : Fin P) :
    i ∈ upperApprox R S ↔ (relNeighborhood R i ∩ S).Nonempty := by
  simp [upperApprox]

/-- Membership characterization for `boundaryApprox`. -/
theorem mem_boundaryApprox_iff {P : ℕ} (R : Fin P → Fin P → Prop) (S : Finset (Fin P))
    (i : Fin P) :
    i ∈ boundaryApprox R S ↔ i ∈ upperApprox R S ∧ i ∉ lowerApprox R S := by
  simp [boundaryApprox]

/-- Explicit ratio formula for `goodness`. -/
theorem goodness_eq_card_div {P : ℕ} (R : Fin P → Fin P → Prop) (S : Finset (Fin P)) :
    goodness R S = ((lowerApprox R S).card : ℝ) / (P : ℝ) := by
  rw [goodness]

/-- Membership characterization for `classLowerApprox`. -/
theorem mem_classLowerApprox_iff {P : ℕ} (R : Fin P → Fin P → Prop) (S : Finset (Fin P))
    (E : Finset (Fin P)) :
    E ∈ classLowerApprox R S ↔ (∃ i : Fin P, relNeighborhood R i = E) ∧ E ⊆ S := by
  simp [classLowerApprox]

/-- Membership characterization for `classUpperApprox`. -/
theorem mem_classUpperApprox_iff {P : ℕ} (R : Fin P → Fin P → Prop) (S : Finset (Fin P))
    (E : Finset (Fin P)) :
    E ∈ classUpperApprox R S ↔
      (∃ i : Fin P, relNeighborhood R i = E) ∧ (E ∩ S).Nonempty := by
  simp [classUpperApprox]

/-- Membership characterization for `classBoundaryApprox`. -/
theorem mem_classBoundaryApprox_iff {P : ℕ} (R : Fin P → Fin P → Prop) (S : Finset (Fin P))
    (E : Finset (Fin P)) :
    E ∈ classBoundaryApprox R S ↔ E ∈ classUpperApprox R S ∧ E ∉ classLowerApprox R S := by
  simp [classBoundaryApprox]

/-- Explicit ratio formula for `classGoodness`. -/
theorem classGoodness_eq_card_div {P : ℕ} (R : Fin P → Fin P → Prop) (S : Finset (Fin P)) :
    classGoodness R S = ((classLowerApprox R S).card : ℝ) / (P : ℝ) := by
  rw [classGoodness]

/-! ### Section 3.3: Algorithm 2 Execution State -/

/-- State of the Improved Salp Optimization (ISO) algorithm (Algorithm 2 `\label{algo:SO}`,
`main.tex:323-382`) at iteration `iter`. -/
@[ext]
structure IsoState (P d : ℕ) where
  /-- Current iteration counter `k` (initialized at `k = 1`). -/
  iter : ℕ
  /-- Parameter vectors `S_{i_k}` of the `P` salps. -/
  pos : Fin P → EuclideanSpace ℝ (Fin d)
  /-- Fitness evaluations `f_{S_{i_k}}` obtained via Algorithm 1 ($k$NN). -/
  fitness : Fin P → ℝ
  /-- Index set `L_k` of currently tagged leader salps. -/
  leaders : Finset (Fin P)
  /-- Highest fitness `Hfit` recorded at the current iteration. -/
  hfit : ℝ
  /-- Best salp parameter vector achieving `hfit`. -/
  bestSalp : EuclideanSpace ℝ (Fin d)

/-- Deterministic update parameters for one exploitation step of Algorithm 2
(`\label{algo:SO}`, `main.tex:356-379`). -/
structure IsoStepConfig (P d : ℕ) where
  /-- Fitness oracle (in Algorithm 2, the $k$NN regressor for the target metric). -/
  fitnessFn : EuclideanSpace ℝ (Fin d) → ℝ
  /-- Decay scaling parameter `r₁` used in Eq. (3). -/
  r₁ : ℝ
  /-- Threshold `τ` separating good salps `S⁺` from ambiguous salps `S⁻`. -/
  threshold : ℝ
  /-- Regeneration map replacing boundary salps with respect to current leaders. -/
  regenerate : Finset (Fin P) → (Fin P → EuclideanSpace ℝ (Fin d)) → Fin P →
    EuclideanSpace ℝ (Fin d)
  /-- Leader selection rule choosing the leader index subset from the fitness vector. -/
  selectLeaders : (Fin P → ℝ) → Finset (Fin P)

/-- One exploitation iteration (`k ↦ k + 1`) of Algorithm 2 (`\label{algo:SO}`,
`main.tex:358-379`), using the equivalence relation `isoEqvRel` for boundary pruning and
recording the exact argmax fitness `Hfit` and corresponding best salp. -/
noncomputable def isoStep {P d : ℕ} (hP : 0 < P) (cfg : IsoStepConfig P d)
    (st : IsoState P d) : IsoState P d :=
  let rawPos : Fin P → EuclideanSpace ℝ (Fin d) := fun i ↦
    if i ∈ st.leaders then st.pos i
    else isoMeanDiff (st.pos i) cfg.r₁ st.leaders st.pos
  let diffVec : Fin P → EuclideanSpace ℝ (Fin d) := fun i ↦
    isoMeanDiff (rawPos i) cfg.r₁ st.leaders rawPos
  let rawFit : Fin P → ℝ := fun i ↦ cfg.fitnessFn (rawPos i)
  let bnd : Finset (Fin P) :=
    boundaryApprox (isoEqvRel rawPos diffVec) (goodSalps rawFit cfg.threshold)
  let nextPos : Fin P → EuclideanSpace ℝ (Fin d) := fun i ↦
    if i ∈ bnd then cfg.regenerate st.leaders rawPos i else rawPos i
  let nextFit : Fin P → ℝ := fun i ↦ cfg.fitnessFn (nextPos i)
  let nextLeaders : Finset (Fin P) := cfg.selectLeaders nextFit
  let hne : (Finset.univ : Finset (Fin P)).Nonempty :=
    Finset.univ_nonempty_iff.mpr ⟨⟨0, hP⟩⟩
  let bestIdx : Fin P :=
    (Finset.exists_max_image Finset.univ nextFit hne).choose
  { iter := st.iter + 1
    pos := nextPos
    fitness := nextFit
    leaders := nextLeaders
    hfit := nextFit bestIdx
    bestSalp := nextPos bestIdx }

/-- Full execution of Algorithm 2 (`\label{algo:SO}`, `main.tex:356-379`) from initial state
`st₀` (at `k = 1`) for total iteration budget `R`: runs the `do ... while (k < R)` loop
`R - 1` times. -/
noncomputable def isoRun {P d : ℕ} (hP : 0 < P) (cfg : IsoStepConfig P d)
    (R : ℕ) (st₀ : IsoState P d) : IsoState P d :=
  (isoStep hP cfg)^[R - 1] st₀

/-- Iteration counter increases by `1` on each `isoStep`. -/
theorem isoStep_iter {P d : ℕ} (hP : 0 < P) (cfg : IsoStepConfig P d)
    (st : IsoState P d) :
    (isoStep hP cfg st).iter = st.iter + 1 := by
  rw [isoStep]

/-- `isoStep` evaluates `fitness` consistently with `cfg.fitnessFn` on `pos`. -/
theorem isoStep_fitness_eq {P d : ℕ} (hP : 0 < P) (cfg : IsoStepConfig P d)
    (st : IsoState P d) (i : Fin P) :
    (isoStep hP cfg st).fitness i = cfg.fitnessFn ((isoStep hP cfg st).pos i) := by
  rw [isoStep]

/-- `isoStep` updates `leaders` via `cfg.selectLeaders` applied to the updated fitnesses. -/
theorem isoStep_leaders_eq {P d : ℕ} (hP : 0 < P) (cfg : IsoStepConfig P d)
    (st : IsoState P d) :
    (isoStep hP cfg st).leaders = cfg.selectLeaders (isoStep hP cfg st).fitness := by
  rw [isoStep]

/-- `isoRun` iterates `isoStep` exactly `R - 1` times. -/
theorem isoRun_eq_iterate {P d : ℕ} (hP : 0 < P) (cfg : IsoStepConfig P d)
    (R : ℕ) (st₀ : IsoState P d) :
    isoRun hP cfg R st₀ = (isoStep hP cfg)^[R - 1] st₀ := by
  rw [isoRun]

/-- In every `isoStep`, `hfit` is an upper bound on all salp fitnesses and equals
`cfg.fitnessFn bestSalp`. -/
theorem isoStep_hfit_spec {P d : ℕ} (hP : 0 < P) (cfg : IsoStepConfig P d)
    (st : IsoState P d) :
    (∀ i : Fin P, (isoStep hP cfg st).fitness i ≤ (isoStep hP cfg st).hfit) ∧
      (isoStep hP cfg st).hfit = cfg.fitnessFn (isoStep hP cfg st).bestSalp := by
  dsimp only [isoStep]
  set hne : (Finset.univ : Finset (Fin P)).Nonempty :=
    Finset.univ_nonempty_iff.mpr ⟨⟨0, hP⟩⟩
  set nextPos : Fin P → EuclideanSpace ℝ (Fin d) := _
  set nextFit : Fin P → ℝ := fun i ↦ cfg.fitnessFn (nextPos i)
  have hspec := (Finset.exists_max_image Finset.univ nextFit hne).choose_spec
  exact ⟨fun i ↦ hspec.2 i (Finset.mem_univ i), rfl⟩

end Papers.arxiv_2309_11205
