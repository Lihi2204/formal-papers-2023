module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anton S. Albino, Lucas Q. Galvão, Ethan
   Hansen, Mauro Q. Nooblath Neto, Clebson Cruz, "Quantum algorithm for finding minimum values
   in a Quantum Random Access Memory", arXiv:2301.05122, https://arxiv.org/abs/2301.05122.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_05122.MinimumSearch

import CslibFrontier.Probability.PMF
import CslibFrontier.Probability.PMF.Event
import Mathlib.Data.Set.Finite.Lemmas

/-!
# Quantum K-Means Clustering via QRAM Minimum Search (`arXiv:2301.05122`, Section III)

Formalizes Section III of Albino, Galvão, Hansen, Nooblath Neto, and Cruz (`arXiv:2301.05122`,
`main.tex:250-275`, Equation (3), Figures 9–10):

1. **Euclidean K-means objective and Lloyd's alternating minimization (`main.tex:252-259`,
   Equation (3))**: defines cluster fibers `cluster`, the within-cluster squared-distance objective
   `objective` / `kMeansObjective`, Voronoi nearest-centroid assignment `IsNearestAssignment` /
   `nearestAssign`, empirical cluster means `setMean`, and Lloyd centroid updates `updateCentroids`
   / `lloydStep`; proves the cluster-grouped double-sum representation (Equation (3)), Voronoi
   assignment optimality, the Huygens–Steiner bias-variance decomposition, and monotonic descent of
   Lloyd iterations.
2. **QRAM-accelerated quantum K-means iteration (`main.tex:266-274`)**: for each observed point
   `p i` (`i : Fin S`), encodes the `K` point-to-centroid squared distances into a `2 ^ n`-cell
   `m`-bit QRAM (`pointDistQram`), invokes `quantumMinWordPMF` to locate a closest centroid in
   `O(m * R * √(2 ^ n))` QRAM queries per point (`O(S * m * R * √K)` per iteration when
   `2 ^ n < 2 * K`, compared with `S * K` classical distance scans), and updates centroids to the
   empirical cluster means via `updateCentroids`.
3. **High-probability monotonic descent and 12-point, 4-centroid 2D geometric witness
   (`main.tex:260-272`, Figures 9–10)**: proves that under any order-reflecting `m`-bit distance
   quantizer `IsValidDistanceQuantizer`, one quantum K-means iteration monotonically reduces the
   clustering objective with probability at least `((1 - (9 / 16) ^ R) ^ m) ^ S`, and exhibits an
   unconditional 12-point, 4-centroid configuration in `ℝ²` whose objective strictly drops from `72`
   to `48` in one iteration.
-/

public section

namespace Papers.arxiv_2301_05122

open Finset Real PaperLib PaperLib.Quantum Cslib Cslib.BitString Cslib.Quantum
open scoped RealInnerProductSpace

/-! ### 1. Euclidean K-means objective and Lloyd descent (`main.tex:252-259`, Eq. (3)) -/

section LloydObjective

variable {E ι κ : Type*} [SeminormedAddCommGroup E]

/-- The finite cluster of sample indices assigned to centroid index `j` under `assign`. -/
@[expose] def cluster [Fintype ι] [DecidableEq κ] (assign : ι → κ) (j : κ) : Finset ι :=
  Finset.univ.filter fun i ↦ assign i = j

@[simp]
theorem mem_cluster [Fintype ι] [DecidableEq κ] {assign : ι → κ} {j : κ} {i : ι} :
    i ∈ cluster assign j ↔ assign i = j :=
  Finset.mem_filter_univ i

/-- The K-means clustering objective (within-cluster sum of squared norms) for observations
`p : ι → E`, centroids `c : κ → E`, and cluster assignment `assign : ι → κ`. -/
def objective [Fintype ι] (p : ι → E) (c : κ → E) (assign : ι → κ) : ℝ :=
  ∑ i : ι, ‖p i - c (assign i)‖ ^ 2

/-- The K-means objective is always nonnegative. -/
theorem objective_nonneg [Fintype ι] (p : ι → E) (c : κ → E) (assign : ι → κ) :
    0 ≤ objective p c assign :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Grouping the K-means objective by clusters expresses it as the double sum over centroids `j`
and assigned observations `i ∈ cluster assign j`. -/
theorem objective_eq_sum_cluster [Fintype ι] [Fintype κ] [DecidableEq κ]
    (p : ι → E) (c : κ → E) (assign : ι → κ) :
    objective p c assign = ∑ j : κ, ∑ i ∈ cluster assign j, ‖p i - c j‖ ^ 2 := by
  have hcongr : ∀ j : κ,
      ∑ i ∈ cluster assign j, ‖p i - c j‖ ^ 2 =
        ∑ i ∈ cluster assign j, ‖p i - c (assign i)‖ ^ 2 := fun j ↦
    Finset.sum_congr rfl fun i hi ↦ by rw [mem_cluster.mp hi]
  simp_rw [hcongr]
  exact (Finset.sum_fiberwise_of_maps_to (fun i _ ↦ Finset.mem_univ (assign i))
    (fun i ↦ ‖p i - c (assign i)‖ ^ 2)).symm

/-- An assignment `assign : ι → κ` is a Voronoi nearest-centroid assignment for observations `p`
and centroids `c` if each `p i` is at least as close to `c (assign i)` as to any `c j`. -/
@[expose] def IsNearestAssignment (p : ι → E) (c : κ → E) (assign : ι → κ) : Prop :=
  ∀ (i : ι) (j : κ), ‖p i - c (assign i)‖ ≤ ‖p i - c j‖

/-- Squared-distance form of `IsNearestAssignment`. -/
theorem IsNearestAssignment.norm_sub_sq_le {p : ι → E} {c : κ → E} {assign : ι → κ}
    (h : IsNearestAssignment p c assign) (i : ι) (j : κ) :
    ‖p i - c (assign i)‖ ^ 2 ≤ ‖p i - c j‖ ^ 2 :=
  pow_le_pow_left₀ (norm_nonneg _) (h i j) 2

/-- Any nearest-centroid assignment globally minimizes `objective p c` over all assignments. -/
theorem IsNearestAssignment.objective_le [Fintype ι] {p : ι → E} {c : κ → E} {assign : ι → κ}
    (h : IsNearestAssignment p c assign) (assign' : ι → κ) :
    objective p c assign ≤ objective p c assign' :=
  Finset.sum_le_sum fun i _ ↦ h.norm_sub_sq_le i (assign' i)

/-- Any two nearest-centroid assignments achieve the exact same K-means objective value. -/
theorem IsNearestAssignment.objective_eq [Fintype ι] {p : ι → E} {c : κ → E}
    {assign₁ assign₂ : ι → κ} (h₁ : IsNearestAssignment p c assign₁)
    (h₂ : IsNearestAssignment p c assign₂) :
    objective p c assign₁ = objective p c assign₂ :=
  le_antisymm (h₁.objective_le assign₂) (h₂.objective_le assign₁)

/-- Canonical nearest-centroid assignment selecting for each observation `p i` a centroid `j : κ`
minimizing `‖p i - c j‖`. -/
noncomputable def nearestAssign [Fintype κ] [Nonempty κ] (p : ι → E) (c : κ → E) (i : ι) : κ :=
  ((Set.univ : Set κ).exists_min_image (fun j ↦ ‖p i - c j‖) Set.finite_univ
    Set.univ_nonempty).choose

/-- `nearestAssign p c` satisfies `IsNearestAssignment p c`. -/
theorem isNearestAssignment_nearestAssign [Fintype κ] [Nonempty κ] (p : ι → E) (c : κ → E) :
    IsNearestAssignment p c (nearestAssign p c) := fun i j ↦
  ((Set.univ : Set κ).exists_min_image (fun k ↦ ‖p i - c k‖) Set.finite_univ
    Set.univ_nonempty).choose_spec.2 j (Set.mem_univ j)

/-- `nearestAssign p c` achieves at most the objective of any assignment `assign`. -/
theorem objective_nearestAssign_le [Fintype ι] [Fintype κ] [Nonempty κ]
    (p : ι → E) (c : κ → E) (assign : ι → κ) :
    objective p c (nearestAssign p c) ≤ objective p c assign :=
  (isNearestAssignment_nearestAssign p c).objective_le assign

end LloydObjective

section LloydZeroIff

variable {E ι κ : Type*} [NormedAddCommGroup E] [Fintype ι]

/-- The K-means objective vanishes if and only if every observation coincides with its assigned
centroid. -/
theorem objective_eq_zero_iff (p : ι → E) (c : κ → E) (assign : ι → κ) :
    objective p c assign = 0 ↔ ∀ i : ι, p i = c (assign i) := by
  rw [objective, Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)]
  simp [sub_eq_zero]

end LloydZeroIff

section LloydCentroidUpdate

variable {E ι κ : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The empirical arithmetic mean `(|s| : ℝ)⁻¹ • ∑ i ∈ s, p i` of `p` over a finite index set
`s : Finset ι`. -/
noncomputable def setMean (p : ι → E) (s : Finset ι) : E :=
  (s.card : ℝ)⁻¹ • ∑ i ∈ s, p i

@[simp]
theorem setMean_empty (p : ι → E) : setMean p ∅ = 0 := by
  simp [setMean]

@[simp]
theorem setMean_singleton (p : ι → E) (i : ι) : setMean p {i} = p i := by
  simp [setMean]

/-- Scaling `setMean p s` by `(s.card : ℝ)` recovers `∑ i ∈ s, p i` whenever `s` is nonempty. -/
theorem card_smul_setMean {p : ι → E} {s : Finset ι} (hs : s.Nonempty) :
    (s.card : ℝ) • setMean p s = ∑ i ∈ s, p i := by
  have hc : (s.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hs.card_pos.ne'
  rw [setMean, smul_smul, mul_inv_cancel₀ hc, one_smul]

/-- Centered deviations `p i - setMean p s` sum to zero over any nonempty `s : Finset ι`. -/
theorem sum_sub_setMean_eq_zero {p : ι → E} {s : Finset ι} (hs : s.Nonempty) :
    ∑ i ∈ s, (p i - setMean p s) = 0 := by
  rw [Finset.sum_sub_distrib, Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℝ,
    card_smul_setMean hs, sub_self]

/-- **Huygens–Steiner bias-variance decomposition**: for any nonempty finite set `s : Finset ι`
and any vector `z : E`, the sum of squared distances to `z` decomposes into the sum of squared
distances to `setMean p s` plus `|s| * ‖setMean p s - z‖ ^ 2`. -/
theorem sum_norm_sub_sq_eq_setMean {p : ι → E} {s : Finset ι} (hs : s.Nonempty) (z : E) :
    ∑ i ∈ s, ‖p i - z‖ ^ 2 =
      (∑ i ∈ s, ‖p i - setMean p s‖ ^ 2) + (s.card : ℝ) * ‖setMean p s - z‖ ^ 2 := by
  have hpoint : ∀ i ∈ s,
      ‖p i - z‖ ^ 2 =
        ‖p i - setMean p s‖ ^ 2 + 2 * ⟪p i - setMean p s, setMean p s - z⟫ +
          ‖setMean p s - z‖ ^ 2 := fun i _ ↦ by
    rw [← sub_add_sub_cancel (p i) (setMean p s) z, norm_add_sq_real]
  rw [Finset.sum_congr rfl hpoint, Finset.sum_add_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, ← sum_inner, sum_sub_setMean_eq_zero hs, inner_zero_left, mul_zero,
    add_zero, Finset.sum_const, nsmul_eq_mul]

/-- The empirical mean `setMean p s` minimizes `z ↦ ∑ i ∈ s, ‖p i - z‖ ^ 2` over `E`. -/
theorem sum_norm_sub_setMean_le {p : ι → E} {s : Finset ι} (hs : s.Nonempty) (z : E) :
    ∑ i ∈ s, ‖p i - setMean p s‖ ^ 2 ≤ ∑ i ∈ s, ‖p i - z‖ ^ 2 := by
  rw [sum_norm_sub_sq_eq_setMean hs z]
  linarith [mul_nonneg (Nat.cast_nonneg s.card) (sq_nonneg ‖setMean p s - z‖)]

/-- The empirical mean `setMean p s` strictly improves upon every distinct candidate
`z ≠ setMean p s` on any nonempty cluster `s`. -/
theorem sum_norm_sub_setMean_lt_of_ne {p : ι → E} {s : Finset ι} (hs : s.Nonempty) {z : E}
    (hz : z ≠ setMean p s) :
    ∑ i ∈ s, ‖p i - setMean p s‖ ^ 2 < ∑ i ∈ s, ‖p i - z‖ ^ 2 := by
  rw [sum_norm_sub_sq_eq_setMean hs z]
  have hcard : (0 : ℝ) < s.card := Nat.cast_pos.mpr hs.card_pos
  have hnorm : 0 < ‖setMean p s - z‖ ^ 2 :=
    sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hz.symm))
  linarith [mul_pos hcard hnorm]

/-- Lloyd's centroid update: replaces centroid `j` by the empirical mean of `cluster assign j`
when that cluster is nonempty, and retains `c j` when `cluster assign j` is empty. -/
noncomputable def updateCentroids [Fintype ι] [DecidableEq κ]
    (p : ι → E) (c : κ → E) (assign : ι → κ) (j : κ) : E :=
  if (cluster assign j).Nonempty then setMean p (cluster assign j) else c j

/-- On any nonempty cluster `cluster assign j`, `updateCentroids p c assign j` equals its empirical
mean `setMean p (cluster assign j)`. -/
theorem updateCentroids_of_nonempty [Fintype ι] [DecidableEq κ]
    (p : ι → E) (c : κ → E) (assign : ι → κ) {j : κ}
    (hj : (cluster assign j).Nonempty) :
    updateCentroids p c assign j = setMean p (cluster assign j) := by
  simp [updateCentroids, hj]

/-- Exact quadratic decomposition of the K-means objective around `updateCentroids p c assign`. -/
theorem objective_eq_updateCentroids_add [Fintype ι] [Fintype κ] [DecidableEq κ]
    (p : ι → E) (c c' : κ → E) (assign : ι → κ) :
    objective p c' assign =
      objective p (updateCentroids p c assign) assign +
        ∑ j : κ, ((cluster assign j).card : ℝ) *
          ‖updateCentroids p c assign j - c' j‖ ^ 2 := by
  rw [objective_eq_sum_cluster p c' assign,
    objective_eq_sum_cluster p (updateCentroids p c assign) assign, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hj : (cluster assign j).Nonempty
  · simp only [updateCentroids, hj, ↓reduceIte]
    exact sum_norm_sub_sq_eq_setMean hj (c' j)
  · rw [Finset.not_nonempty_iff_eq_empty] at hj
    simp [hj]

/-- Updating centroids via `updateCentroids p c assign` minimizes `objective p · assign` over all
centroid families `c' : κ → E`. -/
theorem objective_updateCentroids_le [Fintype ι] [Finite κ] [DecidableEq κ]
    (p : ι → E) (c c' : κ → E) (assign : ι → κ) :
    objective p (updateCentroids p c assign) assign ≤ objective p c' assign := by
  cases nonempty_fintype κ
  rw [objective_eq_updateCentroids_add p c c' assign]
  have hnonneg : 0 ≤ ∑ j : κ, ((cluster assign j).card : ℝ) *
      ‖updateCentroids p c assign j - c' j‖ ^ 2 :=
    Finset.sum_nonneg fun j _ ↦
      mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)
  linarith

/-- One full step of Lloyd's K-means algorithm: assign each point to a nearest centroid via
`nearestAssign p c`, then recompute cluster means via `updateCentroids`. -/
noncomputable def lloydStep [Fintype ι] [Fintype κ] [Nonempty κ] [DecidableEq κ]
    (p : ι → E) (c : κ → E) : κ → E :=
  updateCentroids p c (nearestAssign p c)

/-- Strict descent criterion for `lloydStep`: if some nonempty cluster under `nearestAssign p c`
has empirical mean distinct from its current centroid `c j`, then `lloydStep p c` strictly
decreases the optimal-assignment K-means objective. -/
theorem objective_lloydStep_lt_of_ne [Fintype ι] [Fintype κ] [Nonempty κ] [DecidableEq κ]
    (p : ι → E) (c : κ → E) {j : κ}
    (hj : (cluster (nearestAssign p c) j).Nonempty)
    (hne : setMean p (cluster (nearestAssign p c) j) ≠ c j) :
    objective p (lloydStep p c) (nearestAssign p (lloydStep p c)) <
      objective p c (nearestAssign p c) := by
  have hle : objective p (lloydStep p c) (nearestAssign p (lloydStep p c)) ≤
      objective p (lloydStep p c) (nearestAssign p c) :=
    objective_nearestAssign_le p (lloydStep p c) (nearestAssign p c)
  have hdecomp := objective_eq_updateCentroids_add p c c (nearestAssign p c)
  let term : κ → ℝ := fun k ↦ ((cluster (nearestAssign p c) k).card : ℝ) *
      ‖updateCentroids p c (nearestAssign p c) k - c k‖ ^ 2
  have hpos : 0 < term j := by
    dsimp [term]
    rw [updateCentroids_of_nonempty p c (nearestAssign p c) hj]
    exact mul_pos (Nat.cast_pos.mpr hj.card_pos)
      (sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne)))
  have hterm_nonneg : ∀ k ∈ (Finset.univ : Finset κ), 0 ≤ term k :=
    fun _ _ ↦ mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)
  have hsum_pos : 0 < ∑ k : κ, term k :=
    lt_of_lt_of_le hpos (Finset.single_le_sum hterm_nonneg (Finset.mem_univ j))
  dsimp [term] at hsum_pos
  rw [lloydStep] at hle ⊢
  linarith

/-- One full Lloyd step monotonically decreases the optimal-assignment K-means objective. -/
theorem objective_lloydStep_le [Fintype ι] [Fintype κ] [Nonempty κ] [DecidableEq κ]
    (p : ι → E) (c : κ → E) :
    objective p (lloydStep p c) (nearestAssign p (lloydStep p c)) ≤
      objective p c (nearestAssign p c) :=
  (objective_nearestAssign_le p (lloydStep p c) (nearestAssign p c)).trans
    (objective_updateCentroids_le p c c (nearestAssign p c))

/-- Iterating `lloydStep` produces an antitone (nonincreasing) sequence of K-means objectives. -/
theorem antitone_lloydStep_objective [Fintype ι] [Fintype κ] [Nonempty κ] [DecidableEq κ]
    (p : ι → E) (c : κ → E) :
    Antitone fun t : ℕ ↦
      objective p ((lloydStep p)^[t] c) (nearestAssign p ((lloydStep p)^[t] c)) :=
  antitone_nat_of_succ_le fun t ↦ by
    simpa only [Function.iterate_succ_apply'] using objective_lloydStep_le p ((lloydStep p)^[t] c)

end LloydCentroidUpdate

section EuclideanObjective

/-- **Equation (3) (`main.tex:254-256`)**: Euclidean K-means clustering objective summing squared
distances `‖p i - c (assign i)‖ ^ 2` between `S` observed points in `ℝ^d` and their assigned
centroids among `K` candidates. -/
noncomputable abbrev kMeansObjective {S K d : ℕ}
    (p : Fin S → EuclideanSpace ℝ (Fin d))
    (c : Fin K → EuclideanSpace ℝ (Fin d))
    (assign : Fin S → Fin K) : ℝ :=
  objective p c assign

/-- **Cluster-grouped form of Equation (3) (`main.tex:255`)**: grouping observations by cluster
`j : Fin K` expresses `kMeansObjective` as `∑ j : Fin K, ∑ i ∈ cluster assign j, ‖p i -
  c j‖ ^ 2`. -/
theorem kMeansObjective_eq_cluster_sum {S K d : ℕ}
    (p : Fin S → EuclideanSpace ℝ (Fin d))
    (c : Fin K → EuclideanSpace ℝ (Fin d))
    (assign : Fin S → Fin K) :
    kMeansObjective p c assign =
      ∑ j : Fin K, ∑ i ∈ cluster assign j, ‖p i - c j‖ ^ 2 :=
  objective_eq_sum_cluster p c assign

/-- Classical Lloyd iteration monotonic descent on `EuclideanSpace ℝ (Fin d)`. -/
theorem kMeansObjective_lloydStep_le {S K d : ℕ} [NeZero K]
    (p : Fin S → EuclideanSpace ℝ (Fin d))
    (c : Fin K → EuclideanSpace ℝ (Fin d)) :
    kMeansObjective p (lloydStep p c) (nearestAssign p (lloydStep p c)) ≤
      kMeansObjective p c (nearestAssign p c) :=
  objective_lloydStep_le p c

end EuclideanObjective

/-! ### 2. QRAM-accelerated quantum K-means assignment and centroid update (`main.tex:266-274`) -/

section QuantumKMeansProtocol

/-- QRAM table storing the quantized squared distances from observed point `p i` to all `K`
centroids, padded to `2 ^ n` cells with `maxData m` (`main.tex:266`). -/
noncomputable def pointDistQram {S K d : ℕ} (n : ℕ) {m : ℕ}
    (p : Fin S → EuclideanSpace ℝ (Fin d))
    (c : Fin K → EuclideanSpace ℝ (Fin d))
    (quant : ℝ → QramData m) (i : Fin S) : QramAddr n → QramData m :=
  padDatabase n m fun j ↦ quant (‖p i - c j‖ ^ 2)

/-- Deterministic tie-breaking lookup returning the smallest centroid index `j : Fin K` whose
quantized distance equals `w` (defaulting to `0` if none matches). -/
def selectMatchingCentroid {K m : ℕ} [NeZero K]
    (dists : Fin K → QramData m) (w : QramData m) : Fin K :=
  if h : (Finset.univ.filter fun j : Fin K ↦ dists j = w).Nonempty then
    (Finset.univ.filter fun j : Fin K ↦ dists j = w).min' h
  else
    ⟨0, NeZero.pos K⟩

/-- When `w = minWord dists`, `selectMatchingCentroid dists w` attains `minWord dists`. -/
theorem selectMatchingCentroid_eq_minWord {K m : ℕ} [NeZero K]
    (dists : Fin K → QramData m) :
    dists (selectMatchingCentroid dists (minWord dists)) = minWord dists := by
  obtain ⟨j₀, hj₀⟩ := exists_eq_minWord dists
  have hne : (Finset.univ.filter fun j : Fin K ↦ dists j = minWord dists).Nonempty :=
    ⟨j₀, Finset.mem_filter.mpr ⟨Finset.mem_univ j₀, hj₀⟩⟩
  simp only [selectMatchingCentroid, hne, ↓reduceDIte]
  exact (Finset.mem_filter.mp (Finset.min'_mem _ hne)).2

/-- Quantum QMS centroid-selection distribution for a single point `p i`, running `m`-stage QMS
with `R` repetitions per bit on `pointDistQram n p c quant i`. -/
noncomputable def quantumPointAssignPMF {S K d : ℕ} [NeZero K] (n : ℕ) {m : ℕ}
    (p : Fin S → EuclideanSpace ℝ (Fin d))
    (c : Fin K → EuclideanSpace ℝ (Fin d))
    (quant : ℝ → QramData m) (R : ℕ) (i : Fin S) : PMF (Fin K) :=
  (quantumMinWordPMF (pow_pos zero_lt_two n) (pointDistQram n p c quant i) m le_rfl R).map
    (selectMatchingCentroid fun j ↦ quant (‖p i - c j‖ ^ 2))

/-- Independent product of a finite family of `PMF`s over `Fin S`. -/
noncomputable def finPiPMF {α : Type*} : ∀ {S : ℕ}, (Fin S → PMF α) → PMF (Fin S → α)
  | 0, _ => PMF.pure Fin.elim0
  | _ + 1, μ =>
    (μ 0).bind fun a₀ ↦ (finPiPMF fun i ↦ μ i.succ).map (Fin.cons (α := fun _ ↦ α) a₀)

private theorem sum_finPiPMF_filter {α : Type*} [Fintype α] :
    ∀ {S : ℕ} (μ : Fin S → PMF α) (P : Fin S → α → Prop) [∀ i, DecidablePred (P i)],
      (∑ f : Fin S → α with ∀ i, P i (f i), (finPiPMF μ f).toReal) =
        ∏ i : Fin S, ∑ a : α with P i a, (μ i a).toReal
  | 0, μ, P, _ => by
    have hsub : ∀ f : Fin 0 → α, f = Fin.elim0 := fun f ↦ funext fun i ↦ i.elim0
    simp [finPiPMF, hsub]
  | S + 1, μ, P, _ => by
    have hbij : (∑ f : Fin (S + 1) → α with ∀ i, P i (f i), (finPiPMF μ f).toReal) =
        ∑ a₀ : α with P 0 a₀,
          ∑ g : Fin S → α with ∀ i, P i.succ (g i),
            (finPiPMF μ (Fin.cons (α := fun _ ↦ α) a₀ g)).toReal := by
      rw [← Finset.sum_product']
      refine Finset.sum_bij (fun f _ ↦ (f 0, Fin.tail f)) ?_ ?_ ?_ ?_
      · intro f hf
        have hf' := (Finset.mem_filter.mp hf).2
        exact Finset.mem_product.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf' 0⟩,
           Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i ↦ hf' i.succ⟩⟩
      · intro f₁ _ f₂ _ h
        have h1 : f₁ 0 = f₂ 0 := (Prod.mk.inj h).1
        have h2 : Fin.tail f₁ = Fin.tail f₂ := (Prod.mk.inj h).2
        rw [← Fin.cons_self_tail f₁, ← Fin.cons_self_tail f₂, h1, h2]
      · rintro ⟨a₀, g⟩ hab
        rcases Finset.mem_product.mp hab with ⟨ha₀, hg⟩
        refine ⟨Fin.cons (α := fun _ ↦ α) a₀ g,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
        · exact Fin.cases (Finset.mem_filter.mp ha₀).2
            (fun i ↦ (Finset.mem_filter.mp hg).2 i)
        · simp
      · intro f _
        rw [Fin.cons_self_tail]
    have heval : ∀ (a₀ : α) (g : Fin S → α),
        (finPiPMF μ (Fin.cons (α := fun _ ↦ α) a₀ g)).toReal =
          (μ 0 a₀).toReal * (finPiPMF (fun i ↦ μ i.succ) g).toReal := by
      intro a₀ g
      rw [finPiPMF, Cslib.Probability.PMF.bind_apply_toReal]
      rw [Finset.sum_eq_single a₀]
      · congr 1
        rw [PMF.map_apply, tsum_eq_single g]
        · simp
        · intro g' hg'
          have hne : Fin.cons (α := fun _ ↦ α) a₀ g ≠ Fin.cons (α := fun _ ↦ α) a₀ g' := fun h ↦
            hg' (by simpa using (congrArg (Fin.tail (α := fun _ ↦ α)) h).symm)
          simp [hne]
      · intro a' _ ha'
        have hmap0 : (finPiPMF fun i ↦ μ i.succ).map (Fin.cons (α := fun _ ↦ α) a')
            (Fin.cons (α := fun _ ↦ α) a₀ g) = 0 := by
          rw [PMF.map_apply, tsum_fintype]
          refine Finset.sum_eq_zero fun g' _ ↦ ?_
          have hne : Fin.cons (α := fun _ ↦ α) a₀ g ≠ Fin.cons (α := fun _ ↦ α) a' g' := fun h ↦
            ha' (by simpa using (congrFun h 0).symm)
          simp [hne]
        simp [hmap0]
      · simp
    rw [hbij, Fin.prod_univ_succ, ← sum_finPiPMF_filter (fun i ↦ μ i.succ) (fun i ↦ P i.succ)]
    simp_rw [heval, ← Finset.mul_sum, ← Finset.sum_mul]

/-- Full `S`-point quantum K-means cluster-assignment distribution (`PMF (Fin S → Fin K)`). -/
noncomputable def quantumKMeansAssignPMF {S K d : ℕ} [NeZero K] (n : ℕ) {m : ℕ}
    (p : Fin S → EuclideanSpace ℝ (Fin d))
    (c : Fin K → EuclideanSpace ℝ (Fin d))
    (quant : ℝ → QramData m) (R : ℕ) : PMF (Fin S → Fin K) :=
  finPiPMF (quantumPointAssignPMF n p c quant R)

/-- Full quantum K-means step distribution on updated centroid configurations
(`Fin K → EuclideanSpace ℝ (Fin d)`), applying `updateCentroids` after QMS assignment
(`main.tex:266-274`). -/
noncomputable def quantumKMeansStepPMF {S K d : ℕ} [NeZero K] (n : ℕ) {m : ℕ}
    (p : Fin S → EuclideanSpace ℝ (Fin d))
    (c : Fin K → EuclideanSpace ℝ (Fin d))
    (quant : ℝ → QramData m) (R : ℕ) : PMF (Fin K → EuclideanSpace ℝ (Fin d)) :=
  (quantumKMeansAssignPMF n p c quant R).map (updateCentroids p c)

/-- Predicate asserting that `assign i` minimizes the quantized distance to `p i`. -/
@[expose] def IsQuantNearestAssign {S K d m : ℕ}
    (p : Fin S → EuclideanSpace ℝ (Fin d))
    (c : Fin K → EuclideanSpace ℝ (Fin d))
    (quant : ℝ → QramData m) (assign : Fin S → Fin K) : Prop :=
  ∀ (i : Fin S) (j : Fin K),
    BitString.equivFin m (quant (‖p i - c (assign i)‖ ^ 2)) ≤
      BitString.equivFin m (quant (‖p i - c j‖ ^ 2))

/-- Under `IsValidDistanceQuantizer`, any `IsQuantNearestAssign` is a genuine Euclidean Voronoi
`IsNearestAssignment`, and updating centroids monotonically lowers `kMeansObjective`. -/
theorem IsValidDistanceQuantizer.descent_of_quantNearest {S K d m : ℕ} [NeZero K]
    {p : Fin S → EuclideanSpace ℝ (Fin d)}
    {c : Fin K → EuclideanSpace ℝ (Fin d)}
    {quant : ℝ → QramData m}
    (hq : IsValidDistanceQuantizer p c quant)
    {assign : Fin S → Fin K} (ha : IsQuantNearestAssign p c quant assign) :
    IsNearestAssignment p c assign ∧
      kMeansObjective p (updateCentroids p c assign)
          (nearestAssign p (updateCentroids p c assign)) ≤
        kMeansObjective p c (nearestAssign p c) := by
  have hnear : IsNearestAssignment p c assign := fun i j ↦ hq.reflect_le i (assign i) j (ha i j)
  refine ⟨hnear, ?_⟩
  calc
    kMeansObjective p (updateCentroids p c assign)
        (nearestAssign p (updateCentroids p c assign))
        ≤ kMeansObjective p (updateCentroids p c assign) assign :=
      objective_nearestAssign_le _ _ _
    _ ≤ kMeansObjective p c assign :=
      objective_updateCentroids_le p c c assign
    _ = kMeansObjective p c (nearestAssign p c) :=
      hnear.objective_eq (isNearestAssignment_nearestAssign p c)

/-- **Quantum K-means nearest-centroid assignment bound**: when `K ≤ 2 ^ n` centroids are stored in
QRAM, `quantumKMeansAssignPMF` assigns every point `p i` to a centroid minimizing its quantized
distance with probability at least `((1 - (9 / 16) ^ R) ^ m) ^ S`. -/
theorem quantumKMeansAssignPMF_quantNearest_ge {S K d n m : ℕ} [NeZero K]
    (hK : K ≤ 2 ^ n)
    (p : Fin S → EuclideanSpace ℝ (Fin d))
    (c : Fin K → EuclideanSpace ℝ (Fin d))
    (quant : ℝ → QramData m) (R : ℕ) :
    ((1 - (9 / 16 : ℝ) ^ R) ^ m) ^ S ≤
      ((quantumKMeansAssignPMF n p c quant R).toOuterMeasure
        {assign | IsQuantNearestAssign p c quant assign}).toReal := by
  classical
  let good : Finset (Fin S → Fin K) :=
    Finset.univ.filter fun assign ↦ IsQuantNearestAssign p c quant assign
  have hcoe : ({assign : Fin S → Fin K | IsQuantNearestAssign p c quant assign} : Set _) =
      (good : Set (Fin S → Fin K)) := by
    ext assign
    simp [good]
  rw [hcoe, PMF.toOuterMeasure_apply_finset,
    ENNReal.toReal_sum (fun a _ ↦ (quantumKMeansAssignPMF n p c quant R).apply_ne_top a)]
  have hpow_nonneg : 0 ≤ (1 - (9 / 16 : ℝ) ^ R) ^ m := by
    refine pow_nonneg ?_ m
    have h9 : (9 / 16 : ℝ) ^ R ≤ (1 : ℝ) ^ R := pow_le_pow_left₀ (by norm_num) (by norm_num) R
    have h1 : (1 : ℝ) ^ R = 1 := one_pow R
    linarith
  let P : Fin S → Fin K → Prop := fun i k ↦
    ∀ j : Fin K,
      BitString.equivFin m (quant (‖p i - c k‖ ^ 2)) ≤
        BitString.equivFin m (quant (‖p i - c j‖ ^ 2))
  have hfilt : good = Finset.univ.filter fun assign : Fin S → Fin K ↦ ∀ i, P i (assign i) :=
    Finset.filter_congr fun _ _ ↦ Iff.rfl
  have hprod :
      ((1 - (9 / 16 : ℝ) ^ R) ^ m) ^ S = ∏ _ : Fin S, (1 - (9 / 16 : ℝ) ^ R) ^ m := by
    simp
  rw [hfilt, quantumKMeansAssignPMF,
    sum_finPiPMF_filter (quantumPointAssignPMF n p c quant R) P, hprod]
  refine Finset.prod_le_prod₀ (fun _ _ ↦ hpow_nonneg) fun i _ ↦ ?_
  let dists : Fin K → QramData m := fun j ↦ quant (‖p i - c j‖ ^ 2)
  let jStar : Fin K := selectMatchingCentroid dists (minWord dists)
  have hjStar_eq : dists jStar = minWord dists := selectMatchingCentroid_eq_minWord dists
  have hjStar_mem : jStar ∈ Finset.univ.filter (fun k : Fin K ↦
      ∀ j, BitString.equivFin m (dists k) ≤ BitString.equivFin m (dists j)) := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j ↦ ?_⟩
    rw [hjStar_eq]
    exact equivFin_minWord_le dists j
  have hqram_min : minWord (pointDistQram n p c quant i) = minWord dists :=
    minWord_padDatabase hK dists
  have hpt_ge : (1 - (9 / 16 : ℝ) ^ R) ^ m ≤
      (quantumPointAssignPMF n p c quant R i jStar).toReal := by
    have hx₀ : (BitString.equivFin m (pointDistQram n p c quant i ⟨0, pow_pos zero_lt_two n⟩) :
        ℕ) < 2 ^ m := (BitString.equivFin m _).isLt
    have hqms := quantumMinWordPMF_minWord_ge (N := 2 ^ n) le_rfl
      (pointDistQram n p c quant i) hx₀ R
    have hle_map : quantumMinWordPMF (pow_pos zero_lt_two n) (pointDistQram n p c quant i)
        m le_rfl R (minWord (pointDistQram n p c quant i)) ≤
        quantumPointAssignPMF n p c quant R i jStar := by
      rw [quantumPointAssignPMF, PMF.map_apply, tsum_fintype]
      refine (Finset.single_le_sum (fun _ _ ↦ zero_le)
        (Finset.mem_univ (minWord (pointDistQram n p c quant i)))).trans' ?_
      rw [hqram_min]
      simp [jStar, dists]
    exact hqms.trans (ENNReal.toReal_mono ((quantumPointAssignPMF n p c quant R i).apply_ne_top _)
      hle_map)
  exact hpt_ge.trans (Finset.single_le_sum (fun _ _ ↦ ENNReal.toReal_nonneg) hjStar_mem)

/-- **Section III Main Guarantee (`main.tex:266-274`)**: when `K ≤ 2 ^ n` centroids are stored in
QRAM under a valid `m`-bit distance quantizer `hq`, one full quantum K-means iteration
`quantumKMeansStepPMF` monotonically lowers the Euclidean `kMeansObjective` with probability at
least `((1 - (9 / 16) ^ R) ^ m) ^ S`, using at most `S * m * R * orRange (2 ^ n) ≤
4 * S * m * R * (√(2 ^ n) + 1)` QRAM oracle stages. -/
theorem quantumKMeans_descent_guarantee {S K d n m : ℕ} [NeZero K]
    (hK : K ≤ 2 ^ n)
    (p : Fin S → EuclideanSpace ℝ (Fin d))
    (c : Fin K → EuclideanSpace ℝ (Fin d))
    {quant : ℝ → QramData m} (hq : IsValidDistanceQuantizer p c quant) (R : ℕ) :
    ((1 - (9 / 16 : ℝ) ^ R) ^ m) ^ S ≤
        ((quantumKMeansStepPMF n p c quant R).toOuterMeasure
          {c' | kMeansObjective p c' (nearestAssign p c') ≤
            kMeansObjective p c (nearestAssign p c)}).toReal ∧
      ((S * m * R * orRange (2 ^ n) : ℕ) : ℝ) ≤
        4 * S * m * R * (Real.sqrt (2 ^ n) + 1) := by
  refine ⟨?_, ?_⟩
  · let descent : Set (Fin K → EuclideanSpace ℝ (Fin d)) :=
      {c' | kMeansObjective p c' (nearestAssign p c') ≤
        kMeansObjective p c (nearestAssign p c)}
    have hsub : {assign | IsQuantNearestAssign p c quant assign} ⊆
        updateCentroids p c ⁻¹' descent := fun _ ha ↦
      (hq.descent_of_quantNearest ha).2
    have hmono : (quantumKMeansAssignPMF n p c quant R).toOuterMeasure
          {assign | IsQuantNearestAssign p c quant assign} ≤
        (quantumKMeansStepPMF n p c quant R).toOuterMeasure descent := by
      rw [quantumKMeansStepPMF, PMF.toOuterMeasure_map_apply]
      exact (quantumKMeansAssignPMF n p c quant R).toOuterMeasure.mono hsub
    have hne_top : (quantumKMeansStepPMF n p c quant R).toOuterMeasure descent ≠ ⊤ :=
      Cslib.Probability.PMF.toOuterMeasure_ne_top _ _
    exact (quantumKMeansAssignPMF_quantNearest_ge hK p c quant R).trans
      (ENNReal.toReal_mono hne_top hmono)
  · have hsqrt : (Nat.sqrt (2 ^ n) : ℝ) ≤ Real.sqrt (2 ^ n : ℕ) := Real.nat_sqrt_le_real_sqrt
    have hnonneg : (0 : ℝ) ≤ 4 * (S : ℝ) * m * R := by positivity
    have hmul := mul_le_mul_of_nonneg_left hsqrt hnonneg
    simp only [orRange, Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat,
      Nat.cast_pow] at hmul ⊢
    linarith

end QuantumKMeansProtocol

/-! ### 3. Concrete 12-point, 4-centroid 2D non-vacuity witness (Figures 9–10,
  `main.tex:260-272`) -/

section GeometricWitness

/-- Floor-clamped `m`-bit integer quantizer encoding nonnegative real values `< 2 ^ m - 1` into
`QramData m` (`m ≥ 1`). -/
noncomputable def natFloorQuant {m : ℕ} (hm : 1 ≤ m) (x : ℝ) : QramData m :=
  have hpow : 2 ≤ 2 ^ m := by
    calc 2 = 2 ^ 1 := (pow_one 2).symm
      _ ≤ 2 ^ m := Nat.pow_le_pow_right zero_lt_two hm
  (BitString.equivFin m).symm ⟨min ⌊x⌋₊ (2 ^ m - 2), by omega⟩

/-- Twelve observed points in `ℝ²` (`|S| = 12`, matching Figure 9 `main.tex:260-264`), arranged in
four 3-point clusters near `(0, 0)`, `(20, 0)`, `(0, 20)`, and `(20, 20)`. -/
noncomputable def fig9Points : Fin 12 → EuclideanSpace ℝ (Fin 2)
  | 0 => !₂[0, 0]
  | 1 => !₂[0, 3]
  | 2 => !₂[3, 0]
  | 3 => !₂[20, 0]
  | 4 => !₂[20, 3]
  | 5 => !₂[23, 0]
  | 6 => !₂[0, 20]
  | 7 => !₂[0, 23]
  | 8 => !₂[3, 20]
  | 9 => !₂[20, 20]
  | 10 => !₂[20, 23]
  | 11 => !₂[23, 20]

/-- Four initial centroids in `ℝ²` (`K = 4`, matching Figure 9 `main.tex:260-264`). -/
noncomputable def fig9InitCentroids : Fin 4 → EuclideanSpace ℝ (Fin 2)
  | 0 => !₂[0, 0]
  | 1 => !₂[20, 0]
  | 2 => !₂[0, 20]
  | 3 => !₂[20, 20]

private def fig9PointInt (i : Fin 12) : ℕ × ℕ :=
  match i with
  | 0 => (0, 0) | 1 => (0, 3) | 2 => (3, 0)
  | 3 => (20, 0) | 4 => (20, 3) | 5 => (23, 0)
  | 6 => (0, 20) | 7 => (0, 23) | 8 => (3, 20)
  | 9 => (20, 20) | 10 => (20, 23) | 11 => (23, 20)

private def fig9CentroidInt (j : Fin 4) : ℕ × ℕ :=
  match j with
  | 0 => (0, 0) | 1 => (20, 0) | 2 => (0, 20) | 3 => (20, 20)

private def intSqDist (a b : ℕ × ℕ) : ℕ :=
  (max a.1 b.1 - min a.1 b.1) ^ 2 + (max a.2 b.2 - min a.2 b.2) ^ 2

private theorem fig9_norm_sub_sq_eq (i : Fin 12) (j : Fin 4) :
    ‖fig9Points i - fig9InitCentroids j‖ ^ 2 =
      (intSqDist (fig9PointInt i) (fig9CentroidInt j) : ℝ) := by
  fin_cases i <;> fin_cases j <;>
    simp only [fig9Points, fig9InitCentroids, fig9PointInt, fig9CentroidInt, intSqDist,
      EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, PiLp.sub_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one] <;>
    norm_num

/-- **Unconditional Joint Non-Vacuity Theorem for Section III (`|S| = 12`, `K = 4`, `d = 2`,
`n = 2`, `m = 11`)**: `natFloorQuant` is a valid 11-bit distance quantizer on `fig9Points` and
`fig9InitCentroids`, one Lloyd update strictly lowers `kMeansObjective`, and one full quantum
K-means step `quantumKMeansStepPMF` monotonically lowers `kMeansObjective` with high probability
`≥ ((1 - (9 / 16) ^ 12) ^ 11) ^ 12 > 4 / 5`. -/
theorem fig9_quantumKMeans_nonvacuity :
    IsValidDistanceQuantizer fig9Points fig9InitCentroids
        (natFloorQuant (m := 11) (by decide)) ∧
      kMeansObjective fig9Points (lloydStep fig9Points fig9InitCentroids)
          (nearestAssign fig9Points (lloydStep fig9Points fig9InitCentroids)) <
        kMeansObjective fig9Points fig9InitCentroids
          (nearestAssign fig9Points fig9InitCentroids) ∧
      (4 / 5 : ℝ) <
        ((quantumKMeansStepPMF 2 fig9Points fig9InitCentroids
            (natFloorQuant (m := 11) (by decide)) 12).toOuterMeasure
          {c' | kMeansObjective fig9Points c' (nearestAssign fig9Points c') ≤
            kMeansObjective fig9Points fig9InitCentroids
              (nearestAssign fig9Points fig9InitCentroids)}).toReal := by
  have hmax : ∀ (i : Fin 12) (j : Fin 4),
      intSqDist (fig9PointInt i) (fig9CentroidInt j) ≤ 2 ^ 11 - 2 := by decide
  have hval : ∀ (i : Fin 12) (j : Fin 4),
      (BitString.equivFin 11
        (natFloorQuant (m := 11) (by decide)
          (‖fig9Points i - fig9InitCentroids j‖ ^ 2)) : ℕ) =
        intSqDist (fig9PointInt i) (fig9CentroidInt j) := by
    intro i j
    rw [fig9_norm_sub_sq_eq i j]
    simp only [natFloorQuant, Equiv.apply_symm_apply, Nat.floor_natCast]
    exact Nat.min_eq_left (hmax i j)
  have hquant : IsValidDistanceQuantizer fig9Points fig9InitCentroids
      (natFloorQuant (m := 11) (by decide)) := by
    refine ⟨fun i j ↦ ?_, fun i j₁ j₂ hle ↦ ?_⟩
    · rw [Fin.lt_def, hval i j, val_equivFin_maxData]
      have := hmax i j
      omega
    · rw [Fin.le_iff_val_le_val, hval i j₁, hval i j₂] at hle
      have hsq : ‖fig9Points i - fig9InitCentroids j₁‖ ^ 2 ≤
          ‖fig9Points i - fig9InitCentroids j₂‖ ^ 2 := by
        rw [fig9_norm_sub_sq_eq, fig9_norm_sub_sq_eq]
        exact Nat.cast_le.mpr hle
      exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
  -- Verify strict Lloyd descent on cluster 0 (`{0, 1, 2}`).
  let assign₀ : Fin 12 → Fin 4 := fun i ↦ ⟨i.val / 3, by omega⟩
  have hassign_eq : nearestAssign fig9Points fig9InitCentroids = assign₀ := by
    funext i
    have hi := isNearestAssignment_nearestAssign fig9Points fig9InitCentroids i (assign₀ i)
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hi 2
    generalize nearestAssign fig9Points fig9InitCentroids i = k at hsq
    rw [fig9_norm_sub_sq_eq, fig9_norm_sub_sq_eq] at hsq
    have hnat : intSqDist (fig9PointInt i) (fig9CentroidInt k) ≤
        intSqDist (fig9PointInt i) (fig9CentroidInt (assign₀ i)) := Nat.cast_le.mp hsq
    dsimp only [assign₀] at hnat ⊢
    revert hnat
    fin_cases i <;> fin_cases k <;> decide
  have hcl0_eq : cluster assign₀ 0 = ({0, 1, 2} : Finset (Fin 12)) := by decide
  have hcl0 : (cluster assign₀ 0).Nonempty := by rw [hcl0_eq]; simp
  have hmean_ne : setMean fig9Points (cluster assign₀ 0) ≠ fig9InitCentroids 0 := by
    intro h
    have hsmul := card_smul_setMean (p := fig9Points) hcl0
    rw [h, hcl0_eq] at hsmul
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hsmul
    simp [fig9Points, fig9InitCentroids] at h0
  have hcl0_near : (cluster (nearestAssign fig9Points fig9InitCentroids) 0).Nonempty := by
    rwa [hassign_eq]
  have hmean_near : setMean fig9Points
      (cluster (nearestAssign fig9Points fig9InitCentroids) 0) ≠
      fig9InitCentroids 0 := by
    rwa [hassign_eq]
  have hstrict :
      kMeansObjective fig9Points (lloydStep fig9Points fig9InitCentroids)
          (nearestAssign fig9Points (lloydStep fig9Points fig9InitCentroids)) <
        kMeansObjective fig9Points fig9InitCentroids
          (nearestAssign fig9Points fig9InitCentroids) :=
    objective_lloydStep_lt_of_ne fig9Points fig9InitCentroids hcl0_near hmean_near
  have hprob := (quantumKMeans_descent_guarantee (by decide : 4 ≤ 2 ^ 2) fig9Points
    fig9InitCentroids hquant 12).1
  have hbern := one_add_mul_le_pow (by norm_num : (-2 : ℝ) ≤ -((9 / 16 : ℝ) ^ 12)) 132
  simp only [Nat.cast_ofNat] at hbern
  have hnum : (4 / 5 : ℝ) < ((1 - (9 / 16 : ℝ) ^ 12) ^ 11) ^ 12 := by
    rw [← pow_mul]
    have hlin : (4 / 5 : ℝ) < 1 + 132 * -((9 / 16 : ℝ) ^ 12) := by norm_num
    have heq : (1 - (9 / 16 : ℝ) ^ 12) ^ (11 * 12) =
        (1 + -((9 / 16 : ℝ) ^ 12)) ^ 132 := by ring_nf
    linarith [hbern, hlin, heq]
  exact ⟨hquant, hstrict, lt_of_lt_of_le hnum hprob⟩

end GeometricWitness

end Papers.arxiv_2301_05122
