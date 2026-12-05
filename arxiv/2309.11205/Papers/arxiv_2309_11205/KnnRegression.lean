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

public import Papers.arxiv_2309_11205.Defs
public import Mathlib.Topology.EMetricSpace.Lipschitz

import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Data.List.TakeDrop
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# $k$-NN Regression, Min-Max Normalization, and RMSE (`arXiv:2309.11205`, Sections 3.2 & 4.2)

Formalizes the Euclidean distance (Eq. (1) `\label{EucMat}`), the $k$-NN regression algorithm
(Algorithm 1 `\label{knnAlgo}`), min-max feature normalization (`main.tex:572-581`), and root
mean square error (`main.tex:584-586`) from Albshri, Alzubaidi, and Solaiman
(`arXiv:2309.11205`, `main.tex`).

## Main results

* `euclideanDist_le_sqrt_dim`: normalized vectors in `[0, 1]^d` have Euclidean distance at
  most `√d`.
* `minMaxNormalize_mem_Icc`, `minMaxNormalize_attains_zero_and_one`,
  `minMaxNormalize_lt_iff`, `minMaxNormalize_affine`: sharp `[0, 1]` range guarantee, endpoint
  attainment, order preservation, and positive-affine invariance under `featureMin < featureMax`.
* `minMaxNormalize_denom_eq_zero_iff_const`: formalization note characterizing denominator
  vanishing on constant features (such as `P₅, P₆, P₇` in Tables 1 and 3).
* `knnSortedKeys_correct`, `knnSortTimed_time_le`: sorting correctness and `N * ⌈log₂ N⌉`
  comparison bound via `Cslib.Algorithms.Lean.TimeM.mergeSort`.
* `knnNeighbors_distance_le_unselected`: optimality of the `k` selected nearest neighbors.
* `knnPredict_mem_Icc_min_max`, `knnPredict_const`, `knnPredict_one_exact`,
  `knnPredict_all_eq_mean`, `knnPredict_lipschitz_error`: range preservation, exact 1-NN
  interpolation, global-mean identity at `k = N`, and Lipschitz error bound.
* `rmse_eq_sqrt_sum_div`, `rmse_eq_sqrt_empiricalRisk`, `rmse_eq_zero_iff`, `rmse_triangle`,
  `mae_le_rmse`, `rmse_le_max_err`, `knn_test_rmse_le_lipschitz`: exact RMSE characterization,
  `Cslib.MachineLearning.empiricalRisk` equivalence, metric properties, MAE/RMSE ordering, and
  test-set RMSE bound for $k$-NN on Lipschitz targets.
-/

public section

namespace Papers.arxiv_2309_11205

/-! ### Section 3.2: Metric Properties of Euclidean Distance Eq. (1) -/

/-- Euclidean distance Eq. (1) is nonnegative. -/
theorem euclideanDist_nonneg {d : ℕ} (u v : EuclideanSpace ℝ (Fin d)) :
    0 ≤ euclideanDist u v := by
  rw [euclideanDist_eq_dist]
  exact dist_nonneg

/-- Euclidean distance Eq. (1) vanishes on identical vectors. -/
@[simp]
theorem euclideanDist_self {d : ℕ} (u : EuclideanSpace ℝ (Fin d)) :
    euclideanDist u u = 0 := by
  rw [euclideanDist_eq_dist, dist_self]

/-- Euclidean distance Eq. (1) is symmetric. -/
theorem euclideanDist_comm {d : ℕ} (u v : EuclideanSpace ℝ (Fin d)) :
    euclideanDist u v = euclideanDist v u := by
  rw [euclideanDist_eq_dist, euclideanDist_eq_dist, dist_comm]

/-- Euclidean distance Eq. (1) vanishes if and only if the two parameter vectors coincide. -/
theorem euclideanDist_eq_zero_iff {d : ℕ} (u v : EuclideanSpace ℝ (Fin d)) :
    euclideanDist u v = 0 ↔ u = v := by
  rw [euclideanDist_eq_dist, dist_eq_zero]

/-- Triangle inequality for Euclidean distance Eq. (1). -/
theorem euclideanDist_triangle {d : ℕ} (u v w : EuclideanSpace ℝ (Fin d)) :
    euclideanDist u w ≤ euclideanDist u v + euclideanDist v w := by
  simp only [euclideanDist_eq_dist]
  exact dist_triangle u v w

/-- Translation invariance of Euclidean distance Eq. (1). -/
theorem euclideanDist_add_right {d : ℕ} (u v a : EuclideanSpace ℝ (Fin d)) :
    euclideanDist (u + a) (v + a) = euclideanDist u v := by
  rw [euclideanDist_eq_dist, euclideanDist_eq_dist, dist_add_right]

/-- Any two normalized parameter vectors with coordinates in `[0, 1]` have Euclidean distance
at most `√d`. -/
theorem euclideanDist_le_sqrt_dim {d : ℕ} {u v : EuclideanSpace ℝ (Fin d)}
    (hu : ∀ c : Fin d, u c ∈ Set.Icc (0 : ℝ) 1)
    (hv : ∀ c : Fin d, v c ∈ Set.Icc (0 : ℝ) 1) :
    euclideanDist u v ≤ Real.sqrt (d : ℝ) := by
  rw [euclideanDist_eq_dist, EuclideanSpace.dist_eq]
  apply Real.sqrt_le_sqrt
  have hterm : ∀ c : Fin d, dist (u c) (v c) ^ 2 ≤ (1 : ℝ) := by
    intro c
    have huc := hu c
    have hvc := hv c
    rw [Real.dist_eq]
    have habs : |u c - v c| ≤ 1 := abs_sub_le_iff.mpr ⟨by linarith [huc.2, hvc.1],
      by linarith [hvc.2, huc.1]⟩
    nlinarith [abs_nonneg (u c - v c), sq_abs (u c - v c)]
  calc
    ∑ c : Fin d, dist (u c) (v c) ^ 2 ≤ ∑ _c : Fin d, (1 : ℝ) :=
      Finset.sum_le_sum fun c _ ↦ hterm c
    _ = (d : ℝ) := by simp

/-! ### Section 4.2: Min-Max Feature Normalization -/

/-- Min-max normalization guarantees `v̂_i ∈ [0, 1]` for every non-constant feature
(`featureMin < featureMax`), proving the sharp form of Section 4.2 (`main.tex:573-581`). -/
theorem minMaxNormalize_mem_Icc {N : ℕ} (hN : 0 < N) {v : Fin N → ℝ}
    (hspread : featureMin hN v < featureMax hN v) (i : Fin N) :
    minMaxNormalize hN v i ∈ Set.Icc (0 : ℝ) 1 := by
  rw [minMaxNormalize_eq_div]
  have hden : 0 < featureMax hN v - featureMin hN v := sub_pos.mpr hspread
  have hlo : 0 ≤ v i - featureMin hN v := sub_nonneg.mpr (featureMin_le hN v i)
  have hhi : v i - featureMin hN v ≤ featureMax hN v - featureMin hN v :=
    sub_le_sub_right (le_featureMax hN v i) _
  exact ⟨div_nonneg hlo hden.le, (div_le_one hden).mpr hhi⟩

/-- Normalized values attain both endpoints `0` and `1` on every non-constant feature. -/
theorem minMaxNormalize_attains_zero_and_one {N : ℕ} (hN : 0 < N) {v : Fin N → ℝ}
    (hspread : featureMin hN v < featureMax hN v) :
    (∃ i : Fin N, minMaxNormalize hN v i = 0) ∧
      (∃ j : Fin N, minMaxNormalize hN v j = 1) := by
  have hden : featureMax hN v - featureMin hN v ≠ 0 := sub_ne_zero.mpr (ne_of_gt hspread)
  obtain ⟨i, hi⟩ := exists_eq_featureMin hN v
  obtain ⟨j, hj⟩ := exists_eq_featureMax hN v
  refine ⟨⟨i, ?_⟩, ⟨j, ?_⟩⟩
  · rw [minMaxNormalize_eq_div, hi, sub_self, zero_div]
  · rw [minMaxNormalize_eq_div, hj, div_self hden]

/-- Min-max normalization strictly preserves the order of feature values when
`featureMin < featureMax`. -/
theorem minMaxNormalize_lt_iff {N : ℕ} (hN : 0 < N) {v : Fin N → ℝ}
    (hspread : featureMin hN v < featureMax hN v) (i j : Fin N) :
    minMaxNormalize hN v i < minMaxNormalize hN v j ↔ v i < v j := by
  have hden : 0 < featureMax hN v - featureMin hN v := sub_pos.mpr hspread
  rw [minMaxNormalize_eq_div, minMaxNormalize_eq_div, div_lt_div_iff_of_pos_right hden]
  exact sub_lt_sub_iff_right (featureMin hN v)

/-- Min-max normalization is invariant under strictly positive affine rescalings `x ↦ a x + b`. -/
theorem minMaxNormalize_affine {N : ℕ} (hN : 0 < N) (v : Fin N → ℝ) {a : ℝ} (ha : 0 < a)
    (b : ℝ) (i : Fin N) :
    minMaxNormalize hN (fun k ↦ a * v k + b) i = minMaxNormalize hN v i := by
  have hmin : featureMin hN (fun k ↦ a * v k + b) = a * featureMin hN v + b := by
    apply le_antisymm
    · obtain ⟨k, hk⟩ := exists_eq_featureMin hN v
      rw [← hk]
      exact featureMin_le hN (fun k ↦ a * v k + b) k
    · obtain ⟨k, hk⟩ := exists_eq_featureMin hN (fun k ↦ a * v k + b)
      rw [← hk]
      have hle : featureMin hN v ≤ v k := featureMin_le hN v k
      nlinarith
  have hmax : featureMax hN (fun k ↦ a * v k + b) = a * featureMax hN v + b := by
    apply le_antisymm
    · obtain ⟨k, hk⟩ := exists_eq_featureMax hN (fun k ↦ a * v k + b)
      rw [← hk]
      have hle : v k ≤ featureMax hN v := le_featureMax hN v k
      nlinarith
    · obtain ⟨k, hk⟩ := exists_eq_featureMax hN v
      rw [← hk]
      exact le_featureMax hN (fun k ↦ a * v k + b) k
  rw [minMaxNormalize_eq_div, minMaxNormalize_eq_div, hmin, hmax]
  have hnum : a * v i + b - (a * featureMin hN v + b) = a * (v i - featureMin hN v) := by ring
  have hden : a * featureMax hN v + b - (a * featureMin hN v + b) =
      a * (featureMax hN v - featureMin hN v) := by ring
  rw [hnum, hden, mul_div_mul_left _ _ (ne_of_gt ha)]

/-- Formalization note (Section 4.2, `main.tex:573-581`, Tables 1 and 3): the denominator of
min-max normalization vanishes if and only if the feature is constant across all samples. -/
theorem minMaxNormalize_denom_eq_zero_iff_const {N : ℕ} (hN : 0 < N) (v : Fin N → ℝ) :
    featureMax hN v - featureMin hN v = 0 ↔ ∀ i j : Fin N, v i = v j := by
  constructor
  · intro h i j
    have hEq : featureMax hN v = featureMin hN v := sub_eq_zero.mp h
    have hi : v i = featureMin hN v :=
      le_antisymm (hEq ▸ le_featureMax hN v i) (featureMin_le hN v i)
    have hj : v j = featureMin hN v :=
      le_antisymm (hEq ▸ le_featureMax hN v j) (featureMin_le hN v j)
    exact hi.trans hj.symm
  · intro hconst
    obtain ⟨i, hi⟩ := exists_eq_featureMin hN v
    obtain ⟨j, hj⟩ := exists_eq_featureMax hN v
    rw [← hi, ← hj, hconst j i, sub_self]

/-- Concrete witness using the constant feature `P₆ = 0.064` from Table 1 (`main.tex:424`) and
Table 3 (`main.tex:502`): the min-max denominator is `0`. -/
theorem minMaxNormalize_const_feature_witness :
    let v : Fin 3 → ℝ := fun _ ↦ (0.064 : ℝ)
    featureMax (by decide : 0 < 3) v - featureMin (by decide : 0 < 3) v = 0 := by
  intro v
  exact (minMaxNormalize_denom_eq_zero_iff_const (by decide : 0 < 3) v).mpr fun _ _ ↦ rfl

/-! ### Section 3.2: Algorithm 1 Correctness, Optimality, and Accuracy -/

/-- Algorithm 1's timed merge sort produces a sorted permutation of `knnKeys D u₀`, directly
instantiating `Cslib.Algorithms.Lean.TimeM.mergeSort_correct`. -/
theorem knnSortedKeys_correct {N d m : ℕ} (D : Fin N → Sample d m)
    (u₀ : EuclideanSpace ℝ (Fin d)) :
    List.Pairwise (· ≤ ·) (knnSortedKeys D u₀) ∧ (knnSortedKeys D u₀).Perm (knnKeys D u₀) := by
  rw [knnSortedKeys_eq_ret, knnSortTimed_eq_mergeSort]
  exact Cslib.Algorithms.Lean.TimeM.mergeSort_correct (knnKeys D u₀)

/-- Comparison complexity of Algorithm 1's sorting step (`main.tex:243`): at most
`N * ⌈log₂ N⌉` comparisons, directly via `Cslib.Algorithms.Lean.TimeM.mergeSort_time`. -/
theorem knnSortTimed_time_le {N d m : ℕ} (D : Fin N → Sample d m)
    (u₀ : EuclideanSpace ℝ (Fin d)) :
    (knnSortTimed D u₀).time ≤ N * Nat.clog 2 N := by
  rw [knnSortTimed_eq_mergeSort]
  simpa [length_knnKeys] using Cslib.Algorithms.Lean.TimeM.mergeSort_time (knnKeys D u₀)

/-- Length of `knnSortedKeys D u₀` equals the training dataset size `N`. -/
@[simp]
theorem length_knnSortedKeys {N d m : ℕ} (D : Fin N → Sample d m)
    (u₀ : EuclideanSpace ℝ (Fin d)) :
    (knnSortedKeys D u₀).length = N := by
  rw [(knnSortedKeys_correct D u₀).2.length_eq, length_knnKeys]

/-- For `k ≤ N`, `knnNeighbors D u₀ k` selects exactly `k` neighbors. -/
theorem length_knnNeighbors {N d m : ℕ} (D : Fin N → Sample d m)
    (u₀ : EuclideanSpace ℝ (Fin d)) {k : ℕ} (hk : k ≤ N) :
    (knnNeighbors D u₀ k).length = k := by
  rw [knnNeighbors_eq_take, List.length_take, length_knnSortedKeys, Nat.min_eq_left hk]

/-- Every key in `knnSortedKeys D u₀` stores the exact Euclidean distance to its sample. -/
theorem mem_knnSortedKeys_iff {N d m : ℕ} (D : Fin N → Sample d m)
    (u₀ : EuclideanSpace ℝ (Fin d)) (e : DistKey N) :
    e ∈ knnSortedKeys D u₀ ↔ e.distance = euclideanDist u₀ (D e.index).params := by
  rw [(knnSortedKeys_correct D u₀).2.mem_iff, mem_knnKeys_iff]

/-- Every key in `knnNeighbors D u₀ k` records the exact Euclidean distance to its sample. -/
theorem distance_eq_of_mem_knnNeighbors {N d m : ℕ} (D : Fin N → Sample d m)
    (u₀ : EuclideanSpace ℝ (Fin d)) {k : ℕ} {e : DistKey N}
    (he : e ∈ knnNeighbors D u₀ k) :
    e.distance = euclideanDist u₀ (D e.index).params := by
  rw [knnNeighbors_eq_take] at he
  exact (mem_knnSortedKeys_iff D u₀ e).mp (List.mem_of_mem_take he)

/-- Nearest-neighbor optimality of Algorithm 1 (`main.tex:243-245`): every selected neighbor in
the first `k` entries has Euclidean distance less than or equal to every unselected training
sample in the remaining `N - k` entries. -/
theorem knnNeighbors_distance_le_unselected {N d m : ℕ} (D : Fin N → Sample d m)
    (u₀ : EuclideanSpace ℝ (Fin d)) (k : ℕ) {a b : DistKey N}
    (ha : a ∈ knnNeighbors D u₀ k) (hb : b ∈ (knnSortedKeys D u₀).drop k) :
    euclideanDist u₀ (D a.index).params ≤ euclideanDist u₀ (D b.index).params := by
  have hsorted : List.Pairwise (· ≤ ·) (knnSortedKeys D u₀) := (knnSortedKeys_correct D u₀).1
  rw [knnNeighbors_eq_take] at ha
  have hsplit : (knnSortedKeys D u₀).take k ++ (knnSortedKeys D u₀).drop k =
      knnSortedKeys D u₀ := List.take_append_drop k (knnSortedKeys D u₀)
  rw [← hsplit, List.pairwise_append] at hsorted
  have hle : a ≤ b := hsorted.2.2 a ha b hb
  have hda : a.distance = euclideanDist u₀ (D a.index).params :=
    (mem_knnSortedKeys_iff D u₀ a).mp (List.mem_of_mem_take ha)
  have hdb : b.distance = euclideanDist u₀ (D b.index).params :=
    (mem_knnSortedKeys_iff D u₀ b).mp (List.mem_of_mem_drop hb)
  rw [← hda, ← hdb]
  exact distKey_distance_le_of_le hle

private theorem list_sum_le_length_mul {α : Type*} (l : List α) (f : α → ℝ) (B : ℝ)
    (h : ∀ x ∈ l, f x ≤ B) :
    (l.map f).sum ≤ (l.length : ℝ) * B := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
    have hx : f x ≤ B := h x (List.mem_cons_self ..)
    have hxs : (xs.map f).sum ≤ (xs.length : ℝ) * B :=
      ih fun y hy ↦ h y (List.mem_cons_of_mem x hy)
    linarith

private theorem length_mul_le_list_sum {α : Type*} (l : List α) (f : α → ℝ) (A : ℝ)
    (h : ∀ x ∈ l, A ≤ f x) :
    (l.length : ℝ) * A ≤ (l.map f).sum := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
    have hx : A ≤ f x := h x (List.mem_cons_self ..)
    have hxs : (xs.length : ℝ) * A ≤ (xs.map f).sum :=
      ih fun y hy ↦ h y (List.mem_cons_of_mem x hy)
    linarith

private theorem abs_list_sum_sub_le {α : Type*} (l : List α) (f g : α → ℝ) (c : ℝ)
    (h : ∀ x ∈ l, |f x - c| ≤ g x) :
    |(l.map f).sum - (l.length : ℝ) * c| ≤ (l.map g).sum := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
    have hsplit : f x + (xs.map f).sum - ((xs.length : ℝ) + 1) * c =
        (f x - c) + ((xs.map f).sum - (xs.length : ℝ) * c) := by ring
    rw [hsplit]
    have hx : |f x - c| ≤ g x := h x (List.mem_cons_self ..)
    have hxs : |(xs.map f).sum - (xs.length : ℝ) * c| ≤ (xs.map g).sum :=
      ih fun y hy ↦ h y (List.mem_cons_of_mem x hy)
    exact (abs_add_le _ _).trans (add_le_add hx hxs)

/-- Range preservation of Algorithm 1 ($k$-NN regression): for `1 ≤ k ≤ N`, the predicted
value of metric `j` lies within `[min_i v_{i,j}, max_i v_{i,j}]`. -/
theorem knnPredict_mem_Icc_min_max {N d m : ℕ} (hN : 0 < N) (D : Fin N → Sample d m)
    (u₀ : EuclideanSpace ℝ (Fin d)) {k : ℕ} (hk0 : 0 < k) (hkN : k ≤ N) (j : Fin m) :
    knnPredict D u₀ k j ∈
      Set.Icc (featureMin hN (fun i ↦ (D i).metrics j))
        (featureMax hN (fun i ↦ (D i).metrics j)) := by
  rw [knnPredict_eq_sum_div]
  have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk0
  have hlen : ((knnNeighbors D u₀ k).length : ℝ) = (k : ℝ) := by
    rw [length_knnNeighbors D u₀ hkN]
  have hlo : (k : ℝ) * featureMin hN (fun i ↦ (D i).metrics j) ≤
      ((knnNeighbors D u₀ k).map (fun e ↦ (D e.index).metrics j)).sum := by
    rw [← hlen]
    exact length_mul_le_list_sum _ _ _ fun e _ ↦
      featureMin_le hN (fun i ↦ (D i).metrics j) e.index
  have hhi : ((knnNeighbors D u₀ k).map (fun e ↦ (D e.index).metrics j)).sum ≤
      (k : ℝ) * featureMax hN (fun i ↦ (D i).metrics j) := by
    rw [← hlen]
    exact list_sum_le_length_mul _ _ _ fun e _ ↦
      le_featureMax hN (fun i ↦ (D i).metrics j) e.index
  exact ⟨(le_div_iff₀ hkpos).mpr (by linarith), (div_le_iff₀ hkpos).mpr (by linarith)⟩

/-- Constant-target exactness: if all training samples share metric value `c`, Algorithm 1
predicts `c` for every `1 ≤ k ≤ N` and every query `u₀`. -/
theorem knnPredict_const {N d m : ℕ} (D : Fin N → Sample d m)
    (u₀ : EuclideanSpace ℝ (Fin d)) {k : ℕ} (hk0 : 0 < k) (hkN : k ≤ N) (j : Fin m)
    (c : ℝ) (hconst : ∀ i : Fin N, (D i).metrics j = c) :
    knnPredict D u₀ k j = c := by
  rw [knnPredict_eq_sum_div]
  have hmap : (knnNeighbors D u₀ k).map (fun e ↦ (D e.index).metrics j) =
      List.replicate k c := by
    have hlen := length_knnNeighbors D u₀ hkN
    apply List.ext_getElem
    · simp [hlen]
    · intro idx h1 h2
      simp [hconst]
  rw [hmap, List.sum_replicate, nsmul_eq_mul, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr hk0.ne')]

/-- Exact 1-NN interpolation: if the query `u₀` equals a training configuration `(D i₀).params`
whose parameter vector is distinct from all other training samples, then `1`-NN predicts the
exact metric `(D i₀).metrics j`. -/
theorem knnPredict_one_exact {N d m : ℕ} (D : Fin N → Sample d m) (i₀ : Fin N)
    (huniq : ∀ i : Fin N, i ≠ i₀ → (D i).params ≠ (D i₀).params) (j : Fin m) :
    knnPredict D (D i₀).params 1 j = (D i₀).metrics j := by
  have hsorted := knnSortedKeys_correct D (D i₀).params
  have hlen : (knnSortedKeys D (D i₀).params).length = N := length_knnSortedKeys D _
  have hpos : 0 < N := Fin.pos i₀
  cases hlist : knnSortedKeys D (D i₀).params with
  | nil =>
    rw [hlist] at hlen
    simp only [List.length_nil] at hlen
    omega
  | cons head tail =>
    have hhead_mem : head ∈ knnSortedKeys D (D i₀).params := by
      rw [hlist]
      exact List.mem_cons_self ..
    have hhead_dist : head.distance = euclideanDist (D i₀).params (D head.index).params :=
      (mem_knnSortedKeys_iff D _ head).mp hhead_mem
    have hkey0_mem : (⟨0, i₀⟩ : DistKey N) ∈ knnSortedKeys D (D i₀).params := by
      rw [mem_knnSortedKeys_iff]
      exact (euclideanDist_self _).symm
    have hhead_le : head ≤ ⟨0, i₀⟩ := by
      rw [hlist] at hkey0_mem
      rcases List.mem_cons.mp hkey0_mem with heq | hmem_tail
      · exact le_of_eq heq.symm
      · have hpw := hsorted.1
        rw [hlist, List.pairwise_cons] at hpw
        exact hpw.1 ⟨0, i₀⟩ hmem_tail
    have hdist_le : head.distance ≤ 0 := distKey_distance_le_of_le hhead_le
    have hdist_zero : euclideanDist (D i₀).params (D head.index).params = 0 :=
      le_antisymm (hhead_dist ▸ hdist_le) (euclideanDist_nonneg _ _)
    have hparams_eq : (D i₀).params = (D head.index).params :=
      (euclideanDist_eq_zero_iff _ _).mp hdist_zero
    have hidx_eq : head.index = i₀ := by
      by_contra hne
      exact huniq head.index hne hparams_eq.symm
    rw [knnPredict_eq_sum_div, knnNeighbors_eq_take, hlist]
    simp [hidx_eq]

/-- When `k = N`, Algorithm 1 returns the exact global sample mean independently of query `u₀`. -/
theorem knnPredict_all_eq_mean {N d m : ℕ} (D : Fin N → Sample d m)
    (u₀ : EuclideanSpace ℝ (Fin d)) (j : Fin m) :
    knnPredict D u₀ N j = (∑ i : Fin N, (D i).metrics j) / (N : ℝ) := by
  rw [knnPredict_eq_sum_div, knnNeighbors_eq_take]
  have htake : (knnSortedKeys D u₀).take N = knnSortedKeys D u₀ := by
    rw [List.take_of_length_le (le_of_eq (length_knnSortedKeys D u₀))]
  rw [htake]
  have hperm : ((knnSortedKeys D u₀).map (fun e ↦ (D e.index).metrics j)).Perm
      ((knnKeys D u₀).map (fun e ↦ (D e.index).metrics j)) :=
    (knnSortedKeys_correct D u₀).2.map _
  rw [hperm.sum_eq, knnKeys_eq_map_finRange, List.map_map]
  have hcomp : ((fun e : DistKey N ↦ (D e.index).metrics j) ∘
      fun i : Fin N ↦ (⟨euclideanDist u₀ (D i).params, i⟩ : DistKey N)) =
      fun i ↦ (D i).metrics j := rfl
  rw [hcomp, ← Fin.sum_univ_def]

/-- Lipschitz accuracy bound for Algorithm 1 ($k$-NN regression): if training labels are
generated by an `L`-Lipschitz metric function `g`, the prediction error at `u₀` is bounded by
`L` times the average Euclidean distance to the `k` nearest neighbors. -/
theorem knnPredict_lipschitz_error {N d m : ℕ} (D : Fin N → Sample d m)
    (u₀ : EuclideanSpace ℝ (Fin d)) {k : ℕ} (hk0 : 0 < k) (hkN : k ≤ N) (j : Fin m)
    {L : NNReal} {g : EuclideanSpace ℝ (Fin d) → ℝ} (hL : LipschitzWith L g)
    (hdata : ∀ i : Fin N, (D i).metrics j = g (D i).params) :
    |knnPredict D u₀ k j - g u₀| ≤
      (L : ℝ) * (((knnNeighbors D u₀ k).map (fun e ↦ e.distance)).sum / (k : ℝ)) := by
  rw [knnPredict_eq_sum_div]
  have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk0
  have hlen : ((knnNeighbors D u₀ k).length : ℝ) = (k : ℝ) := by
    rw [length_knnNeighbors D u₀ hkN]
  have hsub : ((knnNeighbors D u₀ k).map (fun e ↦ (D e.index).metrics j)).sum / (k : ℝ) - g u₀ =
      (((knnNeighbors D u₀ k).map (fun e ↦ (D e.index).metrics j)).sum -
        ((knnNeighbors D u₀ k).length : ℝ) * g u₀) / (k : ℝ) := by
    rw [hlen, sub_div, mul_div_cancel_left₀ _ (ne_of_gt hkpos)]
  rw [hsub, abs_div, abs_of_pos hkpos]
  have hpt : ∀ e ∈ knnNeighbors D u₀ k,
      |(D e.index).metrics j - g u₀| ≤ (L : ℝ) * e.distance := by
    intro e he
    rw [hdata e.index, distance_eq_of_mem_knnNeighbors D u₀ he, euclideanDist_eq_dist,
      dist_comm u₀ (D e.index).params, ← Real.dist_eq]
    exact hL.dist_le_mul (D e.index).params u₀
  have hsum :
      |((knnNeighbors D u₀ k).map (fun e ↦ (D e.index).metrics j)).sum -
        ((knnNeighbors D u₀ k).length : ℝ) * g u₀| ≤
        ((knnNeighbors D u₀ k).map (fun e ↦ (L : ℝ) * e.distance)).sum :=
    abs_list_sum_sub_le _ _ _ _ hpt
  have hfactor : ((knnNeighbors D u₀ k).map (fun e ↦ (L : ℝ) * e.distance)).sum =
      (L : ℝ) * ((knnNeighbors D u₀ k).map (fun e ↦ e.distance)).sum := by
    induction knnNeighbors D u₀ k with
    | nil => simp
    | cons x xs ih =>
      simp only [List.map_cons, List.sum_cons, ih]
      ring
  rw [hfactor] at hsum
  calc
    |((knnNeighbors D u₀ k).map (fun e ↦ (D e.index).metrics j)).sum -
        ((knnNeighbors D u₀ k).length : ℝ) * g u₀| / (k : ℝ)
      ≤ ((L : ℝ) * ((knnNeighbors D u₀ k).map (fun e ↦ e.distance)).sum) / (k : ℝ) :=
        div_le_div_of_nonneg_right hsum hkpos.le
    _ = (L : ℝ) * (((knnNeighbors D u₀ k).map (fun e ↦ e.distance)).sum / (k : ℝ)) :=
        mul_div_assoc _ _ _

/-! ### Section 4.2: Root Mean Square Error (RMSE) -/

/-- Exact formula for RMSE matching Section 4.2 (`main.tex:584-586`):
`RMSE(y, yHat) = √((∑ i, ‖y i - yHat i‖²) / N)`. -/
theorem rmse_eq_sqrt_sum_div {N : ℕ} {E : Type*} [NormedAddCommGroup E] (y yHat : Fin N → E) :
    rmse y yHat = Real.sqrt ((∑ i : Fin N, ‖y i - yHat i‖ ^ 2) / (N : ℝ)) := by
  rw [rmse_eq_lpNorm, Cslib.lpNorm_two, Fintype.expect_eq_sum_div_card, Fintype.card_fin]

/-- Bridge between Section 4.2's RMSE and `Cslib.MachineLearning.empiricalRisk` under
`squaredLoss`. -/
theorem rmse_eq_sqrt_empiricalRisk {N : ℕ} {X E : Type*} [NormedAddCommGroup E]
    (x : Fin N → X) (y : Fin N → E) (f : X → E) :
    rmse y (fun i ↦ f (x i)) =
      Real.sqrt (Cslib.MachineLearning.empiricalRisk squaredLoss (fun i ↦ (x i, y i)) f) := by
  rw [rmse_eq_sqrt_sum_div, Cslib.MachineLearning.empiricalRisk_eq_sum_div]
  simp only [squaredLoss_apply]

/-- RMSE is always nonnegative. -/
theorem rmse_nonneg {N : ℕ} {E : Type*} [NormedAddCommGroup E] (y yHat : Fin N → E) :
    0 ≤ rmse y yHat := by
  rw [rmse_eq_lpNorm]
  exact Cslib.lpNorm_nonneg 2 _

/-- RMSE is symmetric in observations and predictions. -/
theorem rmse_comm {N : ℕ} {E : Type*} [NormedAddCommGroup E] (y yHat : Fin N → E) :
    rmse y yHat = rmse yHat y := by
  rw [rmse_eq_sqrt_sum_div, rmse_eq_sqrt_sum_div]
  congr 2
  exact Finset.sum_congr rfl fun i _ ↦ by rw [norm_sub_rev]

/-- On a nonempty dataset (`0 < N`), RMSE vanishes if and only if every prediction is exact. -/
theorem rmse_eq_zero_iff {N : ℕ} (hN : 0 < N) {E : Type*} [NormedAddCommGroup E]
    (y yHat : Fin N → E) :
    rmse y yHat = 0 ↔ y = yHat := by
  rw [rmse_eq_sqrt_sum_div]
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hsum_nonneg : 0 ≤ ∑ i : Fin N, ‖y i - yHat i‖ ^ 2 :=
    Finset.sum_nonneg fun i _ ↦ sq_nonneg _
  rw [Real.sqrt_eq_zero (div_nonneg hsum_nonneg hNpos.le), div_eq_zero_iff]
  simp only [ne_of_gt hNpos, or_false]
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ sq_nonneg _)]
  constructor
  · intro h
    funext i
    have hi : ‖y i - yHat i‖ ^ 2 = 0 := h i (Finset.mem_univ i)
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hi))
  · intro h i _
    rw [h, sub_self, norm_zero, zero_pow two_ne_zero]

/-- Positive-homogeneous scaling of RMSE under scalar multiplication. -/
theorem rmse_const_mul {N : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (c : ℝ) (y yHat : Fin N → E) :
    rmse (fun i ↦ c • y i) (fun i ↦ c • yHat i) = |c| * rmse y yHat := by
  rw [rmse_eq_lpNorm, rmse_eq_lpNorm]
  have hfn : (fun i : Fin N ↦ ‖c • y i - c • yHat i‖) =
      fun i ↦ |c| * ‖y i - yHat i‖ := by
    funext i
    rw [← smul_sub, norm_smul, Real.norm_eq_abs]
  rw [hfn, Cslib.lpNorm_const_mul two_ne_zero, abs_abs]

/-- Triangle inequality for RMSE, proved via the `EuclideanSpace ℝ (Fin N)` norm. -/
theorem rmse_triangle {N : ℕ} {E : Type*} [NormedAddCommGroup E] (y w z : Fin N → E) :
    rmse y z ≤ rmse y w + rmse w z := by
  by_cases hN : N = 0
  · subst hN
    simp [rmse_eq_sqrt_sum_div]
  · have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN)
    let a : EuclideanSpace ℝ (Fin N) := WithLp.toLp 2 (fun i ↦ ‖y i - w i‖)
    let b : EuclideanSpace ℝ (Fin N) := WithLp.toLp 2 (fun i ↦ ‖w i - z i‖)
    let c : EuclideanSpace ℝ (Fin N) := WithLp.toLp 2 (fun i ↦ ‖y i - z i‖)
    have hnorm : ∀ f : Fin N → ℝ, (∀ i, 0 ≤ f i) →
        ‖(WithLp.toLp 2 f : EuclideanSpace ℝ (Fin N))‖ =
          Real.sqrt (∑ i : Fin N, f i ^ 2) := by
      intro f _
      rw [EuclideanSpace.norm_eq]
      congr 1
      exact Finset.sum_congr rfl fun i _ ↦ by rw [Real.norm_eq_abs, sq_abs]
    have hcle : ‖c‖ ≤ ‖a + b‖ := by
      rw [hnorm _ (fun i ↦ norm_nonneg _)]
      have hab_nonneg : ∀ i : Fin N, 0 ≤ (a + b) i := fun i ↦
        add_nonneg (norm_nonneg _) (norm_nonneg _)
      have hab_norm : ‖a + b‖ = Real.sqrt (∑ i : Fin N, ((a + b) i) ^ 2) := by
        rw [EuclideanSpace.norm_eq]
        congr 1
        exact Finset.sum_congr rfl fun i _ ↦ by rw [Real.norm_eq_abs, sq_abs]
      rw [hab_norm]
      apply Real.sqrt_le_sqrt
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have htri : ‖y i - z i‖ ≤ ‖y i - w i‖ + ‖w i - z i‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      have hnonneg : 0 ≤ ‖y i - z i‖ := norm_nonneg _
      change ‖y i - z i‖ ^ 2 ≤ (‖y i - w i‖ + ‖w i - z i‖) ^ 2
      nlinarith
    have hmink : ‖c‖ ≤ ‖a‖ + ‖b‖ := hcle.trans (norm_add_le a b)
    have hsqrt_div : ∀ f : Fin N → E,
        rmse f z = ‖(WithLp.toLp 2 (fun i ↦ ‖f i - z i‖) : EuclideanSpace ℝ (Fin N))‖ /
          Real.sqrt (N : ℝ) := fun f ↦ by
      rw [rmse_eq_sqrt_sum_div, Real.sqrt_div (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
        hnorm _ (fun _ ↦ norm_nonneg _)]
    have hEqA : rmse y w = ‖a‖ / Real.sqrt (N : ℝ) := by
      rw [rmse_eq_sqrt_sum_div, Real.sqrt_div (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
        hnorm _ (fun _ ↦ norm_nonneg _)]
    rw [hsqrt_div y, hEqA, hsqrt_div w, ← add_div]
    exact div_le_div_of_nonneg_right hmink (Real.sqrt_nonneg _)

/-- MAE is bounded above by RMSE, directly from `Cslib.lpNorm_le_lpNorm_of_exponent_le`. -/
theorem mae_le_rmse {N : ℕ} {E : Type*} [NormedAddCommGroup E] (y yHat : Fin N → E) :
    mae y yHat ≤ rmse y yHat := by
  rw [mae_eq_lpNorm, rmse_eq_lpNorm]
  exact Cslib.lpNorm_le_lpNorm_of_exponent_le one_pos one_le_two _

/-- If every pointwise residual norm is bounded by `B ≥ 0`, then `RMSE ≤ B`. -/
theorem rmse_le_of_forall_norm_le {N : ℕ} {E : Type*} [NormedAddCommGroup E]
    (y yHat : Fin N → E) {B : ℝ} (hB : 0 ≤ B) (h : ∀ i : Fin N, ‖y i - yHat i‖ ≤ B) :
    rmse y yHat ≤ B := by
  rw [rmse_eq_sqrt_sum_div]
  by_cases hN : N = 0
  · subst hN
    simpa using hB
  · have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN)
    have hsum : ∑ i : Fin N, ‖y i - yHat i‖ ^ 2 ≤ (N : ℝ) * B ^ 2 := by
      calc
        ∑ i : Fin N, ‖y i - yHat i‖ ^ 2 ≤ ∑ _i : Fin N, B ^ 2 :=
          Finset.sum_le_sum fun i _ ↦ by
            have hi := h i
            have h0 := norm_nonneg (y i - yHat i)
            nlinarith
        _ = (N : ℝ) * B ^ 2 := by simp
    have hdiv : (∑ i : Fin N, ‖y i - yHat i‖ ^ 2) / (N : ℝ) ≤ B ^ 2 :=
      (div_le_iff₀ hNpos).mpr (by linarith)
    calc
      Real.sqrt ((∑ i : Fin N, ‖y i - yHat i‖ ^ 2) / (N : ℝ)) ≤ Real.sqrt (B ^ 2) :=
        Real.sqrt_le_sqrt hdiv
      _ = B := Real.sqrt_sq hB

/-- Test-set RMSE bound for Algorithm 1 ($k$-NN regression) on an `L`-Lipschitz metric
function: if every test query's `k` nearest neighbors lie within radius `r ≥ 0`, then
`RMSE ≤ L * r`. -/
theorem knn_test_rmse_le_lipschitz {N M d m : ℕ} (D : Fin N → Sample d m)
    (queries : Fin M → EuclideanSpace ℝ (Fin d)) {k : ℕ} (hk0 : 0 < k) (hkN : k ≤ N)
    (j : Fin m) {L : NNReal} {g : EuclideanSpace ℝ (Fin d) → ℝ} (hL : LipschitzWith L g)
    (hdata : ∀ i : Fin N, (D i).metrics j = g (D i).params)
    {r : ℝ} (hr : 0 ≤ r)
    (hball : ∀ (t : Fin M) (e : DistKey N), e ∈ knnNeighbors D (queries t) k → e.distance ≤ r) :
    rmse (fun t ↦ g (queries t)) (fun t ↦ knnPredict D (queries t) k j) ≤ (L : ℝ) * r := by
  apply rmse_le_of_forall_norm_le _ _ (mul_nonneg L.coe_nonneg hr)
  intro t
  rw [Real.norm_eq_abs, abs_sub_comm]
  have herr := knnPredict_lipschitz_error D (queries t) hk0 hkN j hL hdata
  have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk0
  have hlen : ((knnNeighbors D (queries t) k).length : ℝ) = (k : ℝ) := by
    rw [length_knnNeighbors D (queries t) hkN]
  have havg : ((knnNeighbors D (queries t) k).map (fun e ↦ e.distance)).sum / (k : ℝ) ≤ r := by
    rw [div_le_iff₀ hkpos]
    have hsum := list_sum_le_length_mul (knnNeighbors D (queries t) k) (fun e ↦ e.distance) r
      (fun e he ↦ hball t e he)
    rw [hlen] at hsum
    linarith
  exact herr.trans (mul_le_mul_of_nonneg_left havg L.coe_nonneg)

/-! ### Joint Non-Vacuity Witness on a Concrete Blockchain Configuration Dataset -/

/-- Non-degenerate intended-domain witness for Algorithm 1, min-max normalization, and RMSE on
a 4-sample, 3-parameter, 2-metric configuration dataset (`d = 3, N = 4, m = 2, k = 2`). -/
theorem knn_regression_nonvacuity_witness :
    ∃ (D : Fin 4 → Sample 3 2) (u₀ : EuclideanSpace ℝ (Fin 3)) (g : EuclideanSpace ℝ (Fin 3) → ℝ),
      featureMin (by decide : 0 < 4) (fun i ↦ (D i).params 0) <
        featureMax (by decide : 0 < 4) (fun i ↦ (D i).params 0) ∧
      LipschitzWith 2 g ∧
      (∀ i : Fin 4, (D i).metrics 0 = g (D i).params) ∧
      (∀ i : Fin 4, i ≠ 0 → (D i).params ≠ (D 0).params) ∧
      knnPredict D (D 0).params 1 0 = (D 0).metrics 0 ∧
      |knnPredict D u₀ 2 0 - g u₀| ≤
        (2 : ℝ) * (((knnNeighbors D u₀ 2).map (fun e ↦ e.distance)).sum / 2) := by
  let g : EuclideanSpace ℝ (Fin 3) → ℝ := fun x ↦ 2 * x 0
  let mkPt : ℝ → ℝ → ℝ → EuclideanSpace ℝ (Fin 3) := fun a b c ↦
    WithLp.toLp 2 ![a, b, c]
  let D : Fin 4 → Sample 3 2 := ![
    ⟨mkPt 3 100 0.05, ![6, 0.03]⟩,
    ⟨mkPt 6 400 0.06, ![12, 0.04]⟩,
    ⟨mkPt 9 800 0.07, ![18, 0.05]⟩,
    ⟨mkPt 15 1200 0.09, ![30, 0.08]⟩
  ]
  let u₀ : EuclideanSpace ℝ (Fin 3) := mkPt 7 500 0.065
  have hL : LipschitzWith 2 g := by
    rw [lipschitzWith_iff_dist_le_mul]
    intro x y
    change dist (2 * x 0) (2 * y 0) ≤ (2 : ℝ) * dist x y
    rw [Real.dist_eq, ← mul_sub, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hcoord : |x 0 - y 0| ≤ dist x y := by
      have hpi := norm_le_pi_norm (x - y) 0
      simpa [dist_eq_norm, Real.norm_eq_abs] using
        (PiLp.norm_apply_le (x - y) (0 : Fin 3))
    linarith
  have hdata : ∀ i : Fin 4, (D i).metrics 0 = g (D i).params := by
    intro i
    fin_cases i <;> simp [D, g, mkPt] <;> norm_num
  have huniq : ∀ i : Fin 4, i ≠ 0 → (D i).params ≠ (D 0).params := by
    intro i hi heq
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) heq
    fin_cases i
    · exact hi rfl
    · simp [D, mkPt] at h0
    · simp [D, mkPt] at h0
    · simp [D, mkPt] at h0
  have hspread : featureMin (by decide : 0 < 4) (fun i ↦ (D i).params 0) <
      featureMax (by decide : 0 < 4) (fun i ↦ (D i).params 0) := by
    have hle0 : featureMin (by decide : 0 < 4) (fun i ↦ (D i).params 0) ≤ (D 0).params 0 :=
      featureMin_le (by decide : 0 < 4) (fun i ↦ (D i).params 0) 0
    have hge3 : (D 3).params 0 ≤ featureMax (by decide : 0 < 4) (fun i ↦ (D i).params 0) :=
      le_featureMax (by decide : 0 < 4) (fun i ↦ (D i).params 0) 3
    have h0val : (D 0).params 0 = 3 := by simp [D, mkPt]
    have h3val : (D 3).params 0 = 15 := by simp [D, mkPt]
    linarith
  refine ⟨D, u₀, g, hspread, hL, hdata, huniq, knnPredict_one_exact D 0 huniq 0, ?_⟩
  simpa using knnPredict_lipschitz_error D u₀ (by decide : 0 < 2) (by decide : 2 ≤ 4) 0 hL hdata

end Papers.arxiv_2309_11205
