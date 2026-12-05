module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hristo Papazov, "The Role of Dimension in
   the Online Chasing Problem", arXiv:2307.09350, https://arxiv.org/abs/2307.09350. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Body
public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.Topology.MetricSpace.Lipschitz
public import Mathlib.Topology.MetricSpace.Infsep
public import TauCeti.Analysis.Normed.Module.BanachMazur

import Mathlib.Analysis.Convex.Hull
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Basic.ENNReal.Operations
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Online Chasing Problem and Metric Embedding Transfer Bounds

This module formalizes the deterministic online chasing framework from Sections 1–2 of
Hristo Papazov, *"The Role of Dimension in the Online Chasing Problem"* (`arXiv:2307.09350`).

## Main definitions

* `Papers.arxiv_2307_09350.ChasingAlgorithm` and `NestedChasingAlgorithm`: deterministic online
  chasing algorithms over a metric space `(X, d)` and request family `C ⊆ Set X`.
* `Papers.arxiv_2307_09350.pathCost` and `optCost`: movement cost of a trajectory and offline
  optimal movement cost.
* `Papers.arxiv_2307_09350.competitiveRatio`, `nestedCompetitiveRatio`, `chasingRatio`, and
  `nestedChasingRatio`: competitive ratios `C(A)`, `R(X, d, C)`, and `R̂(X, d, C)`.
* `Papers.arxiv_2307_09350.ballFamily` and `convexBodyFamily`: the closed-ball and convex-body
  request families.

## Main results

* `Papers.arxiv_2307_09350.nestedChasingRatio_le_chasingRatio`: `R̂(X, C) ≤ R(X, C)`.
* `Papers.arxiv_2307_09350.transfer_competitiveRatio` and `transfer_nestedCompetitiveRatio`
  (Lemma 2.1): bi-Lipschitz embeddings transfer competitive ratio bounds with
  distortion factor `Lip(f) * Lip(f⁻¹)`.
* `Papers.arxiv_2307_09350.chasingRatio_le_distortion_mul` and
  `nestedChasingRatio_le_distortion_mul` (Eq. `\ref{metric_distortion}`): metric distortion bounds.
* `Papers.arxiv_2307_09350.chasingRatio_le_banachMazurDist_mul` and
  `nestedChasingRatio_le_banachMazurDist_mul` (Eq. `\ref{vector_distortion}`): Banach–Mazur
  distance transfer bounds for convex body chasing on finite-dimensional real normed spaces.
* `Papers.arxiv_2307_09350.unitCube_nestedChasingRatio_ge`: the Friedman–Linial unit-cube lower
  bound `d^(1 - 1/p) ≤ R̂(ℓ_p^d)` for `d ≥ 1` and `p ∈ [1, ∞]`.
-/

public section

namespace Papers.arxiv_2307_09350

open scoped ENNReal NNReal

/-- A list of requested sets is nested (`K₁ ⊇ K₂ ⊇ ⋯ ⊇ K_T`). -/
def IsNested {X : Type*} (ks : List (Set X)) : Prop :=
  ks.Pairwise fun A B ↦ B ⊆ A

/-- The empty request sequence is nested. -/
theorem IsNested.nil {X : Type*} : IsNested ([] : List (Set X)) :=
  List.Pairwise.nil

/-- Any singleton request sequence is nested. -/
theorem IsNested.singleton {X : Type*} (K : Set X) : IsNested [K] :=
  List.pairwise_singleton _ K

/-- Any sublist of a nested request sequence is nested. -/
theorem IsNested.sublist {X : Type*} {ks₁ ks₂ : List (Set X)} (h : IsNested ks₂)
    (hsub : List.Sublist ks₁ ks₂) : IsNested ks₁ :=
  List.Pairwise.sublist hsub h

/-- Any prefix of a nested request sequence is nested. -/
theorem IsNested.take {X : Type*} {ks : List (Set X)} (h : IsNested ks) (n : ℕ) :
    IsNested (ks.take n) :=
  h.sublist (List.take_sublist n ks)

/-- Mapping an arbitrary function over a nested list preserves nesting. -/
theorem IsNested.map_image {X Y : Type*} (f : X → Y) {ks : List (Set X)} (h : IsNested ks) :
    IsNested (ks.map (f '' ·)) := by
  unfold IsNested at h ⊢
  rw [List.pairwise_map]
  exact h.imp fun hsub ↦ Set.image_mono hsub

/-- If `ks` is nested, then the last set is contained in every set of `ks`. -/
theorem IsNested.getLast_subset {X : Type*} {ks : List (Set X)} (h : IsNested ks)
    (hne : ks ≠ []) {K : Set X} (hK : K ∈ ks) : ks.getLast hne ⊆ K := by
  have heq : ks.dropLast ++ [ks.getLast hne] = ks := List.dropLast_append_getLast hne
  set a := ks.getLast hne
  rw [← heq] at h hK
  rw [List.mem_append, List.mem_singleton] at hK
  rcases hK with hK | rfl
  · unfold IsNested at h
    rw [List.pairwise_append] at h
    exact h.2.2 K hK a (List.mem_singleton_self a)
  · exact Set.Subset.rfl

/-- Appending a subset of all previous sets preserves nesting. -/
theorem IsNested.append_singleton {X : Type*} {ks : List (Set X)} (h : IsNested ks)
    (A : Set X) (hA : ∀ K ∈ ks, A ⊆ K) : IsNested (ks ++ [A]) := by
  unfold IsNested at h ⊢
  rw [List.pairwise_append]
  refine ⟨h, List.pairwise_singleton _ _, ?_⟩
  intro K hK B hB
  rw [List.mem_singleton] at hB
  subst hB
  exact hA K hK

/-- A deterministic online chasing algorithm over `(X, C)`. At each turn it depends only on the
starting point and the prefix of requests received so far. -/
structure ChasingAlgorithm (X : Type*) (C : Set (Set X)) where
  /-- Online selector outputting a point in the last set of a nonempty request prefix. -/
  choose : X → (ks : List (Set X)) → ks ≠ [] → (∀ K ∈ ks, K ∈ C) → X
  /-- Feasibility: the chosen point lies in the current request. -/
  choose_mem : ∀ (x₀ : X) (ks : List (Set X)) (hne : ks ≠ []) (hC : ∀ K ∈ ks, K ∈ C),
    choose x₀ ks hne hC ∈ ks.getLast hne

/-- A deterministic online algorithm for the nested chasing problem over `(X, C)`. -/
structure NestedChasingAlgorithm (X : Type*) (C : Set (Set X)) where
  /-- Online selector outputting a point in the last set of a nonempty nested prefix. -/
  choose : X → (ks : List (Set X)) → ks ≠ [] → (∀ K ∈ ks, K ∈ C) → IsNested ks → X
  /-- Feasibility: the chosen point lies in the current request. -/
  choose_mem : ∀ (x₀ : X) (ks : List (Set X)) (hne : ks ≠ []) (hC : ∀ K ∈ ks, K ∈ C)
    (hN : IsNested ks), choose x₀ ks hne hC hN ∈ ks.getLast hne

/-- Every general chasing algorithm restricts to a nested chasing algorithm. -/
def ChasingAlgorithm.toNested {X : Type*} {C : Set (Set X)}
    (alg : ChasingAlgorithm X C) : NestedChasingAlgorithm X C where
  choose x₀ ks hne hC _ := alg.choose x₀ ks hne hC
  choose_mem x₀ ks hne hC _ := alg.choose_mem x₀ ks hne hC

private theorem take_ne_nil_of_pos {α : Type*} {ks : List α} {k : ℕ}
    (hk0 : k ≠ 0) (hk : k ≤ ks.length) : ks.take k ≠ [] := by
  intro hnil
  have hlen := congrArg List.length hnil
  simp only [List.length_take, List.length_nil] at hlen
  omega

/-- The trajectory `(x₀, x₁, ..., x_T)` produced by a chasing algorithm on requests `ks`. -/
def ChasingAlgorithm.trajectory {X : Type*} {C : Set (Set X)} (alg : ChasingAlgorithm X C)
    (x₀ : X) (ks : List (Set X)) (hC : ∀ K ∈ ks, K ∈ C) : Fin (ks.length + 1) → X :=
  fun i ↦
    if hi : i.val = 0 then x₀
    else
      alg.choose x₀ (ks.take i.val)
        (take_ne_nil_of_pos hi (Nat.le_of_lt_succ i.isLt))
        (fun K hK ↦ hC K (List.mem_of_mem_take hK))

/-- The trajectory `(x₀, x₁, ..., x_T)` produced by a nested chasing algorithm on `ks`. -/
def NestedChasingAlgorithm.trajectory {X : Type*} {C : Set (Set X)}
    (alg : NestedChasingAlgorithm X C) (x₀ : X) (ks : List (Set X)) (hC : ∀ K ∈ ks, K ∈ C)
    (hN : IsNested ks) : Fin (ks.length + 1) → X :=
  fun i ↦
    if hi : i.val = 0 then x₀
    else
      alg.choose x₀ (ks.take i.val)
        (take_ne_nil_of_pos hi (Nat.le_of_lt_succ i.isLt))
        (fun K hK ↦ hC K (List.mem_of_mem_take hK))
        (hN.take i.val)

/-- The trajectory of a nested chasing algorithm starts at `x₀`. -/
theorem NestedChasingAlgorithm.trajectory_zero {X : Type*} {C : Set (Set X)}
    (alg : NestedChasingAlgorithm X C) (x₀ : X) (ks : List (Set X)) (hC : ∀ K ∈ ks, K ∈ C)
    (hN : IsNested ks) {i : Fin (ks.length + 1)} (hi : i.val = 0) :
    alg.trajectory x₀ ks hC hN i = x₀ := by
  simp [NestedChasingAlgorithm.trajectory, hi]

/-- For positive index `i`, the trajectory equals `alg.choose` on the length-`i` prefix. -/
theorem NestedChasingAlgorithm.trajectory_of_ne_zero {X : Type*} {C : Set (Set X)}
    (alg : NestedChasingAlgorithm X C) (x₀ : X) (ks : List (Set X)) (hC : ∀ K ∈ ks, K ∈ C)
    (hN : IsNested ks) {i : Fin (ks.length + 1)} (hi : i.val ≠ 0) (hne : ks.take i.val ≠ []) :
    alg.trajectory x₀ ks hC hN i =
      alg.choose x₀ (ks.take i.val) hne
        (fun K hK ↦ hC K (List.mem_of_mem_take hK))
        (hN.take i.val) := by
  simp [NestedChasingAlgorithm.trajectory, hi]

/-- A trajectory `y : Fin (T + 1) → X` is valid for `(x₀, ks)` if it starts at `x₀` and visits
`ks[i]` at step `i + 1`. -/
def IsValidTrajectory {X : Type*} (x₀ : X) (ks : List (Set X))
    (y : Fin (ks.length + 1) → X) : Prop :=
  y 0 = x₀ ∧ ∀ i : Fin ks.length, y i.succ ∈ ks[i]

/-- A valid trajectory starts at `x₀`. -/
theorem IsValidTrajectory.zero {X : Type*} {x₀ : X} {ks : List (Set X)}
    {y : Fin (ks.length + 1) → X} (h : IsValidTrajectory x₀ ks y) : y 0 = x₀ :=
  h.1

/-- At step `i + 1`, a valid trajectory visits `ks[i]`. -/
theorem IsValidTrajectory.mem_getElem {X : Type*} {x₀ : X} {ks : List (Set X)}
    {y : Fin (ks.length + 1) → X} (h : IsValidTrajectory x₀ ks y) (i : Fin ks.length) :
    y i.succ ∈ ks[i] :=
  h.2 i

/-- The online trajectory of a `ChasingAlgorithm` is always valid. -/
theorem ChasingAlgorithm.trajectory_valid {X : Type*} {C : Set (Set X)}
    (alg : ChasingAlgorithm X C) (x₀ : X) (ks : List (Set X)) (hC : ∀ K ∈ ks, K ∈ C) :
    IsValidTrajectory x₀ ks (alg.trajectory x₀ ks hC) := by
  refine ⟨by simp [ChasingAlgorithm.trajectory], fun i ↦ ?_⟩
  simp only [ChasingAlgorithm.trajectory, Fin.val_succ, Nat.succ_ne_zero, ↓reduceDIte]
  have hne := take_ne_nil_of_pos (Nat.succ_ne_zero i.val) (Nat.succ_le_of_lt i.isLt)
  have hmem := alg.choose_mem x₀ (ks.take (i.val + 1)) hne
    (fun K hK ↦ hC K (List.mem_of_mem_take hK))
  have hlast : (ks.take (i.val + 1)).getLast hne = ks[i] := by
    rw [List.getLast_eq_getElem]
    simp only [List.getElem_take, List.length_take]
    congr 1
    omega
  rwa [hlast] at hmem

/-- The online trajectory of a `NestedChasingAlgorithm` is always valid. -/
theorem NestedChasingAlgorithm.trajectory_valid {X : Type*} {C : Set (Set X)}
    (alg : NestedChasingAlgorithm X C) (x₀ : X) (ks : List (Set X)) (hC : ∀ K ∈ ks, K ∈ C)
    (hN : IsNested ks) : IsValidTrajectory x₀ ks (alg.trajectory x₀ ks hC hN) := by
  refine ⟨by simp [NestedChasingAlgorithm.trajectory], fun i ↦ ?_⟩
  simp only [NestedChasingAlgorithm.trajectory, Fin.val_succ, Nat.succ_ne_zero, ↓reduceDIte]
  have hne := take_ne_nil_of_pos (Nat.succ_ne_zero i.val) (Nat.succ_le_of_lt i.isLt)
  have hmem := alg.choose_mem x₀ (ks.take (i.val + 1)) hne
    (fun K hK ↦ hC K (List.mem_of_mem_take hK)) (hN.take (i.val + 1))
  have hlast : (ks.take (i.val + 1)).getLast hne = ks[i] := by
    rw [List.getLast_eq_getElem]
    simp only [List.getElem_take, List.length_take]
    congr 1
    omega
  rwa [hlast] at hmem

/-- Total movement cost `∑_{t=1}^T d(x_{t-1}, x_t)` of a trajectory. -/
def pathCost {X : Type*} [PseudoMetricSpace X] {n : ℕ} (x : Fin (n + 1) → X) : ℝ :=
  ∑ i : Fin n, dist (x i.castSucc) (x i.succ)

/-- Explicit sum formula for `pathCost`. -/
theorem pathCost_eq_sum {X : Type*} [PseudoMetricSpace X] {n : ℕ} (x : Fin (n + 1) → X) :
    pathCost x = ∑ i : Fin n, dist (x i.castSucc) (x i.succ) := by
  rfl

/-- A 0-step trajectory has zero movement cost. -/
theorem pathCost_zero {X : Type*} [PseudoMetricSpace X] (x : Fin 1 → X) :
    pathCost x = 0 := by
  simp [pathCost]

/-- The movement cost of any trajectory is nonnegative. -/
theorem pathCost_nonneg {X : Type*} [PseudoMetricSpace X] {n : ℕ} (x : Fin (n + 1) → X) :
    0 ≤ pathCost x :=
  Finset.sum_nonneg fun _ _ ↦ dist_nonneg

/-- Triangle inequality along a trajectory: `d(x₀, x_n) ≤ pathCost x`. -/
theorem dist_zero_last_le_pathCost {X : Type*} [PseudoMetricSpace X] :
    ∀ {n : ℕ} (x : Fin (n + 1) → X), dist (x 0) (x (Fin.last n)) ≤ pathCost x
  | 0, x => by simp [pathCost]
  | n + 1, x => by
    have ih := dist_zero_last_le_pathCost (fun i : Fin (n + 1) ↦ x i.castSucc)
    simp only [Fin.castSucc_zero] at ih
    have hsum : pathCost x =
        pathCost (fun i : Fin (n + 1) ↦ x i.castSucc) +
          dist (x (Fin.last n).castSucc) (x (Fin.last (n + 1))) := by
      unfold pathCost
      rw [Fin.sum_univ_castSucc]
      rfl
    rw [hsum]
    calc dist (x 0) (x (Fin.last (n + 1)))
        ≤ dist (x 0) (x (Fin.last n).castSucc) +
            dist (x (Fin.last n).castSucc) (x (Fin.last (n + 1))) := dist_triangle _ _ _
      _ ≤ pathCost (fun i : Fin (n + 1) ↦ x i.castSucc) +
            dist (x (Fin.last n).castSucc) (x (Fin.last (n + 1))) := by linarith

private theorem pathCost_jump_and_stay {X : Type*} [PseudoMetricSpace X] :
    ∀ {n : ℕ} (_ : 0 < n) (x₀ z : X),
      pathCost (fun i : Fin (n + 1) ↦ if i.val = 0 then x₀ else z) = dist x₀ z
  | 0, hn, _, _ => absurd hn (Nat.lt_irrefl 0)
  | m + 1, _, x₀, z => by
    unfold pathCost
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_castSucc, Fin.val_zero, ↓reduceIte, Fin.val_succ, Nat.succ_ne_zero]
    have htail : ∑ _i : Fin m, dist z z = 0 := by simp
    linarith

/-- Optimal offline movement cost for `(x₀, ks)`. -/
noncomputable def optCost {X : Type*} [PseudoMetricSpace X] (x₀ : X) (ks : List (Set X)) : ℝ :=
  sInf { c : ℝ | ∃ y, IsValidTrajectory x₀ ks y ∧ pathCost y = c }

/-- The offline optimal cost is always nonnegative. -/
theorem optCost_nonneg {X : Type*} [PseudoMetricSpace X] (x₀ : X) (ks : List (Set X)) :
    0 ≤ optCost x₀ ks := by
  apply Real.sInf_nonneg
  rintro c ⟨y, _, rfl⟩
  exact pathCost_nonneg y

/-- Every valid trajectory has movement cost at least `optCost`. -/
theorem optCost_le_pathCost {X : Type*} [PseudoMetricSpace X] {x₀ : X} {ks : List (Set X)}
    {y : Fin (ks.length + 1) → X} (hy : IsValidTrajectory x₀ ks y) :
    optCost x₀ ks ≤ pathCost y := by
  apply csInf_le
  · refine ⟨0, ?_⟩
    rintro c ⟨z, _, rfl⟩
    exact pathCost_nonneg z
  · exact ⟨y, hy, rfl⟩

/-- For a nonempty nested request sequence `ks`, the offline optimal cost is at most `d(x₀, z)`
for any `z` in the final request `ks.getLast`. -/
theorem optCost_le_dist_of_mem_getLast {X : Type*} [PseudoMetricSpace X] {x₀ : X}
    {ks : List (Set X)} (hne : ks ≠ []) (hN : IsNested ks) {z : X} (hz : z ∈ ks.getLast hne) :
    optCost x₀ ks ≤ dist x₀ z := by
  let y : Fin (ks.length + 1) → X := fun i ↦ if i.val = 0 then x₀ else z
  have hy : IsValidTrajectory x₀ ks y := by
    refine ⟨by simp [y], fun i ↦ ?_⟩
    simp only [y, Fin.val_succ, Nat.succ_ne_zero, ↓reduceIte]
    exact hN.getLast_subset hne (List.getElem_mem i.isLt) hz
  have hcost : pathCost y = dist x₀ z :=
    pathCost_jump_and_stay (List.length_pos_iff.mpr hne) x₀ z
  calc optCost x₀ ks ≤ pathCost y := optCost_le_pathCost hy
    _ = dist x₀ z := hcost

/-- For a nonempty nested request sequence `ks` whose final set is nonempty,
`optCost x₀ ks = Metric.infDist x₀ (ks.getLast hne)`. -/
theorem optCost_eq_infDist_getLast {X : Type*} [PseudoMetricSpace X] (x₀ : X)
    {ks : List (Set X)} (hne : ks ≠ []) (hN : IsNested ks) (hlast : (ks.getLast hne).Nonempty) :
    optCost x₀ ks = Metric.infDist x₀ (ks.getLast hne) := by
  apply le_antisymm
  · rw [Metric.infDist_eq_iInf]
    have : Nonempty (ks.getLast hne) := hlast.to_subtype
    exact le_ciInf fun z ↦ optCost_le_dist_of_mem_getLast hne hN z.2
  · obtain ⟨z₀, hz₀⟩ := hlast
    have hne_set : { c : ℝ | ∃ y, IsValidTrajectory x₀ ks y ∧ pathCost y = c }.Nonempty := by
      let y : Fin (ks.length + 1) → X := fun i ↦ if i.val = 0 then x₀ else z₀
      refine ⟨pathCost y, y, ⟨by simp [y], fun i ↦ ?_⟩, rfl⟩
      simp only [y, Fin.val_succ, Nat.succ_ne_zero, ↓reduceIte]
      exact hN.getLast_subset hne (List.getElem_mem i.isLt) hz₀
    apply le_csInf hne_set
    rintro c ⟨y, hy, rfl⟩
    have hpos : 0 < ks.length := List.length_pos_iff.mpr hne
    let lastIdx : Fin ks.length := ⟨ks.length - 1, Nat.sub_lt hpos Nat.one_pos⟩
    have hmem : y (Fin.last ks.length) ∈ ks.getLast hne := by
      have heq : Fin.last ks.length = lastIdx.succ := by
        ext
        simp [lastIdx]
        omega
      rw [heq, List.getLast_eq_getElem]
      exact hy.2 lastIdx
    calc Metric.infDist x₀ (ks.getLast hne)
        ≤ dist x₀ (y (Fin.last ks.length)) := Metric.infDist_le_dist_of_mem hmem
      _ = dist (y 0) (y (Fin.last ks.length)) := by rw [hy.1]
      _ ≤ pathCost y := dist_zero_last_le_pathCost y

/-- The competitive ratio `C(A) ∈ [0, ∞]` of a deterministic online chasing algorithm `A`. -/
noncomputable def competitiveRatio {X : Type*} [PseudoMetricSpace X] {C : Set (Set X)}
    (alg : ChasingAlgorithm X C) : ℝ≥0∞ :=
  sInf { r : ℝ≥0∞ | ∃ c : ℝ≥0, r = (c : ℝ≥0∞) ∧
    ∀ (x₀ : X) (ks : List (Set X)) (hC : ∀ K ∈ ks, K ∈ C),
      pathCost (alg.trajectory x₀ ks hC) ≤ (c : ℝ) * optCost x₀ ks }

/-- The competitive ratio `Ĉ(A) ∈ [0, ∞]` of a deterministic online nested chasing algorithm. -/
noncomputable def nestedCompetitiveRatio {X : Type*} [PseudoMetricSpace X] {C : Set (Set X)}
    (alg : NestedChasingAlgorithm X C) : ℝ≥0∞ :=
  sInf { r : ℝ≥0∞ | ∃ c : ℝ≥0, r = (c : ℝ≥0∞) ∧
    ∀ (x₀ : X) (ks : List (Set X)) (hC : ∀ K ∈ ks, K ∈ C) (hN : IsNested ks),
      pathCost (alg.trajectory x₀ ks hC hN) ≤ (c : ℝ) * optCost x₀ ks }

/-- Characterization of `competitiveRatio alg ≤ c` for a finite nonnegative constant `c`. -/
theorem competitiveRatio_le_iff {X : Type*} [PseudoMetricSpace X] {C : Set (Set X)}
    (alg : ChasingAlgorithm X C) (c : ℝ≥0) :
    competitiveRatio alg ≤ (c : ℝ≥0∞) ↔
      ∀ (x₀ : X) (ks : List (Set X)) (hC : ∀ K ∈ ks, K ∈ C),
        pathCost (alg.trajectory x₀ ks hC) ≤ (c : ℝ) * optCost x₀ ks := by
  constructor
  · intro hle x₀ ks hC
    by_contra hlt
    push Not at hlt
    rcases lt_or_eq_of_le (optCost_nonneg x₀ ks) with hpos | hzero
    · set δ : ℝ := (pathCost (alg.trajectory x₀ ks hC) - (c : ℝ) * optCost x₀ ks) /
        (2 * optCost x₀ ks)
      have hδ : 0 < δ := by positivity
      let c' : ℝ≥0 := c + ⟨δ, hδ.le⟩
      have hlt_c' : competitiveRatio alg < (c' : ℝ≥0∞) := by
        refine lt_of_le_of_lt hle ?_
        have hlt_nn : c < c' := by
          change (c : ℝ) < (c : ℝ) + δ
          linarith
        exact ENNReal.coe_lt_coe.mpr hlt_nn
      rw [competitiveRatio, sInf_lt_iff] at hlt_c'
      rcases hlt_c' with ⟨r, ⟨c₂, rfl, hc₂⟩, hrlt⟩
      have hc₂_lt : (c₂ : ℝ) < (c : ℝ) + δ := by
        have h1 : c₂ < c' := ENNReal.coe_lt_coe.mp hrlt
        exact h1
      have hbound := hc₂ x₀ ks hC
      have hmul : δ * optCost x₀ ks =
          (pathCost (alg.trajectory x₀ ks hC) - (c : ℝ) * optCost x₀ ks) / 2 := by
        dsimp only [δ]
        field_simp [hpos.ne']
      nlinarith
    · rw [← hzero, mul_zero] at hlt
      have hlt_top : competitiveRatio alg < ⊤ := lt_of_le_of_lt hle ENNReal.coe_lt_top
      rw [competitiveRatio, sInf_lt_iff] at hlt_top
      rcases hlt_top with ⟨r, ⟨c₂, rfl, hc₂⟩, _⟩
      have hbound := hc₂ x₀ ks hC
      rw [← hzero, mul_zero] at hbound
      linarith
  · intro h
    exact sInf_le ⟨c, rfl, h⟩

/-- Characterization of `nestedCompetitiveRatio alg ≤ c` for a finite nonnegative constant `c`. -/
theorem nestedCompetitiveRatio_le_iff {X : Type*} [PseudoMetricSpace X] {C : Set (Set X)}
    (alg : NestedChasingAlgorithm X C) (c : ℝ≥0) :
    nestedCompetitiveRatio alg ≤ (c : ℝ≥0∞) ↔
      ∀ (x₀ : X) (ks : List (Set X)) (hC : ∀ K ∈ ks, K ∈ C) (hN : IsNested ks),
        pathCost (alg.trajectory x₀ ks hC hN) ≤ (c : ℝ) * optCost x₀ ks := by
  constructor
  · intro hle x₀ ks hC hN
    by_contra hlt
    push Not at hlt
    rcases lt_or_eq_of_le (optCost_nonneg x₀ ks) with hpos | hzero
    · set δ : ℝ := (pathCost (alg.trajectory x₀ ks hC hN) - (c : ℝ) * optCost x₀ ks) /
        (2 * optCost x₀ ks)
      have hδ : 0 < δ := by positivity
      let c' : ℝ≥0 := c + ⟨δ, hδ.le⟩
      have hlt_c' : nestedCompetitiveRatio alg < (c' : ℝ≥0∞) := by
        refine lt_of_le_of_lt hle ?_
        have hlt_nn : c < c' := by
          change (c : ℝ) < (c : ℝ) + δ
          linarith
        exact ENNReal.coe_lt_coe.mpr hlt_nn
      rw [nestedCompetitiveRatio, sInf_lt_iff] at hlt_c'
      rcases hlt_c' with ⟨r, ⟨c₂, rfl, hc₂⟩, hrlt⟩
      have hc₂_lt : (c₂ : ℝ) < (c : ℝ) + δ := by
        have h1 : c₂ < c' := ENNReal.coe_lt_coe.mp hrlt
        exact h1
      have hbound := hc₂ x₀ ks hC hN
      have hmul : δ * optCost x₀ ks =
          (pathCost (alg.trajectory x₀ ks hC hN) - (c : ℝ) * optCost x₀ ks) / 2 := by
        dsimp only [δ]
        field_simp [hpos.ne']
      nlinarith
    · rw [← hzero, mul_zero] at hlt
      have hlt_top : nestedCompetitiveRatio alg < ⊤ := lt_of_le_of_lt hle ENNReal.coe_lt_top
      rw [nestedCompetitiveRatio, sInf_lt_iff] at hlt_top
      rcases hlt_top with ⟨r, ⟨c₂, rfl, hc₂⟩, _⟩
      have hbound := hc₂ x₀ ks hC hN
      rw [← hzero, mul_zero] at hbound
      linarith
  · intro h
    exact sInf_le ⟨c, rfl, h⟩

/-- Helper to establish a lower bound on `nestedCompetitiveRatio alg` from a single hard nested
instance `(x₀, ks)` with positive optimal cost. -/
theorem le_nestedCompetitiveRatio_of_instance {X : Type*} [PseudoMetricSpace X]
    {C : Set (Set X)} (alg : NestedChasingAlgorithm X C) {b : ℝ≥0}
    (x₀ : X) (ks : List (Set X)) (hC : ∀ K ∈ ks, K ∈ C) (hN : IsNested ks)
    (hopt : 0 < optCost x₀ ks)
    (hcost : (b : ℝ) * optCost x₀ ks ≤ pathCost (alg.trajectory x₀ ks hC hN)) :
    (b : ℝ≥0∞) ≤ nestedCompetitiveRatio alg := by
  apply le_sInf
  rintro r ⟨c, rfl, hc⟩
  have h1 := hc x₀ ks hC hN
  have h2 : (b : ℝ) * optCost x₀ ks ≤ (c : ℝ) * optCost x₀ ks := le_trans hcost h1
  have h3 : (b : ℝ) ≤ (c : ℝ) := le_of_mul_le_mul_right h2 hopt
  exact ENNReal.coe_le_coe.mpr h3

/-- The competitive ratio `R(X, d, C)` of the `(X, d, C)`-chasing problem (Definition 1.1). -/
noncomputable def chasingRatio (X : Type*) [PseudoMetricSpace X] (C : Set (Set X)) : ℝ≥0∞ :=
  ⨅ alg : ChasingAlgorithm X C, competitiveRatio alg

/-- The competitive ratio `R̂(X, d, C)` of the nested `(X, d, C)`-chasing problem
(Definition 1.1). -/
noncomputable def nestedChasingRatio (X : Type*) [PseudoMetricSpace X] (C : Set (Set X)) :
    ℝ≥0∞ :=
  ⨅ alg : NestedChasingAlgorithm X C, nestedCompetitiveRatio alg

/-- Any nested chasing algorithm upper-bounds `nestedChasingRatio`. -/
theorem nestedChasingRatio_le {X : Type*} [PseudoMetricSpace X] {C : Set (Set X)}
    (alg : NestedChasingAlgorithm X C) :
    nestedChasingRatio X C ≤ nestedCompetitiveRatio alg :=
  iInf_le _ alg

/-- Lower-bounding `nestedChasingRatio` by bounding every nested chasing algorithm. -/
theorem le_nestedChasingRatio {X : Type*} [PseudoMetricSpace X] {C : Set (Set X)} {r : ℝ≥0∞}
    (h : ∀ alg : NestedChasingAlgorithm X C, r ≤ nestedCompetitiveRatio alg) :
    r ≤ nestedChasingRatio X C :=
  le_iInf h

/-- Restricting a chasing algorithm to nested sequences cannot increase its competitive ratio. -/
theorem nestedCompetitiveRatio_toNested_le {X : Type*} [PseudoMetricSpace X] {C : Set (Set X)}
    (alg : ChasingAlgorithm X C) :
    nestedCompetitiveRatio alg.toNested ≤ competitiveRatio alg := by
  apply le_sInf
  rintro r ⟨c, rfl, hc⟩
  exact sInf_le ⟨c, rfl, fun x₀ ks hC _ ↦ hc x₀ ks hC⟩

/-- The nested competitive ratio never exceeds the general competitive ratio:
`R̂(X, d, C) ≤ R(X, d, C)`. -/
theorem nestedChasingRatio_le_chasingRatio (X : Type*) [PseudoMetricSpace X] (C : Set (Set X)) :
    nestedChasingRatio X C ≤ chasingRatio X C := by
  refine le_iInf fun alg ↦ ?_
  exact le_trans (iInf_le _ alg.toNested) (nestedCompetitiveRatio_toNested_le alg)

/-- The family of closed balls `B̄(x, r)` with `r ≥ 0` (Definition 1.3 / Ball Chasing). -/
def ballFamily (X : Type*) [PseudoMetricSpace X] : Set (Set X) :=
  { s | ∃ (x : X) (r : ℝ), 0 ≤ r ∧ s = Metric.closedBall x r }

/-- Membership characterization for `ballFamily`. -/
theorem mem_ballFamily_iff {X : Type*} [PseudoMetricSpace X] {K : Set X} :
    K ∈ ballFamily X ↔ ∃ (x : X) (r : ℝ), 0 ≤ r ∧ K = Metric.closedBall x r := by
  rfl

/-- The family of convex bodies (nonempty compact convex sets) in a real topological vector space
(Convex Body Chasing). -/
def convexBodyFamily (E : Type*) [TopologicalSpace E] [AddCommGroup E] [Module ℝ E] :
    Set (Set E) :=
  { s | ∃ K : ConvexBody E, (K : Set E) = s }

/-- Every closed ball with nonnegative radius is nonempty. -/
theorem nonempty_of_mem_ballFamily {X : Type*} [PseudoMetricSpace X] {K : Set X}
    (hK : K ∈ ballFamily X) : K.Nonempty := by
  rcases hK with ⟨x, r, hr, rfl⟩
  exact ⟨x, Metric.mem_closedBall_self hr⟩

/-- Every convex body in `convexBodyFamily` is nonempty. -/
theorem nonempty_of_mem_convexBodyFamily {E : Type*} [TopologicalSpace E] [AddCommGroup E]
    [Module ℝ E] {K : Set E} (hK : K ∈ convexBodyFamily E) : K.Nonempty := by
  rcases hK with ⟨K', rfl⟩
  exact K'.nonempty

/-! ### Section 2: Competitive Ratio Bounds through Metric Embeddings -/

/-- Pullback of a general chasing algorithm along a map `f : X → Y` preserving the chasing family
(Lemma 2.1). -/
noncomputable def pullbackAlgorithm {X Y : Type*} {C_X : Set (Set X)} {C_Y : Set (Set Y)}
    {f : X → Y} (hf_fam : ∀ K ∈ C_X, f '' K ∈ C_Y)
    (algY : ChasingAlgorithm Y C_Y) : ChasingAlgorithm X C_X where
  choose x₀ ks hne hC :=
    have hmem : algY.choose (f x₀) (ks.map (f '' ·)) (mt List.map_eq_nil_iff.mp hne)
        (by
          intro S hS
          rcases List.mem_map.mp hS with ⟨K, hK, rfl⟩
          exact hf_fam K (hC K hK)) ∈ f '' ks.getLast hne := by
      have h := algY.choose_mem (f x₀) (ks.map (f '' ·)) (mt List.map_eq_nil_iff.mp hne)
        (by
          intro S hS
          rcases List.mem_map.mp hS with ⟨K, hK, rfl⟩
          exact hf_fam K (hC K hK))
      rwa [List.getLast_map] at h
    hmem.choose
  choose_mem x₀ ks hne hC := by
    have hmem : algY.choose (f x₀) (ks.map (f '' ·)) (mt List.map_eq_nil_iff.mp hne)
        (by
          intro S hS
          rcases List.mem_map.mp hS with ⟨K, hK, rfl⟩
          exact hf_fam K (hC K hK)) ∈ f '' ks.getLast hne := by
      have h := algY.choose_mem (f x₀) (ks.map (f '' ·)) (mt List.map_eq_nil_iff.mp hne)
        (by
          intro S hS
          rcases List.mem_map.mp hS with ⟨K, hK, rfl⟩
          exact hf_fam K (hC K hK))
      rwa [List.getLast_map] at h
    exact hmem.choose_spec.1

/-- Pullback of a nested chasing algorithm along a map `f : X → Y` preserving the chasing family
(Lemma 2.1). -/
noncomputable def pullbackNestedAlgorithm {X Y : Type*} {C_X : Set (Set X)} {C_Y : Set (Set Y)}
    {f : X → Y} (hf_fam : ∀ K ∈ C_X, f '' K ∈ C_Y)
    (algY : NestedChasingAlgorithm Y C_Y) : NestedChasingAlgorithm X C_X where
  choose x₀ ks hne hC hN :=
    have hmem : algY.choose (f x₀) (ks.map (f '' ·)) (mt List.map_eq_nil_iff.mp hne)
        (by
          intro S hS
          rcases List.mem_map.mp hS with ⟨K, hK, rfl⟩
          exact hf_fam K (hC K hK))
        (hN.map_image f) ∈ f '' ks.getLast hne := by
      have h := algY.choose_mem (f x₀) (ks.map (f '' ·)) (mt List.map_eq_nil_iff.mp hne)
        (by
          intro S hS
          rcases List.mem_map.mp hS with ⟨K, hK, rfl⟩
          exact hf_fam K (hC K hK))
        (hN.map_image f)
      rwa [List.getLast_map] at h
    hmem.choose
  choose_mem x₀ ks hne hC hN := by
    have hmem : algY.choose (f x₀) (ks.map (f '' ·)) (mt List.map_eq_nil_iff.mp hne)
        (by
          intro S hS
          rcases List.mem_map.mp hS with ⟨K, hK, rfl⟩
          exact hf_fam K (hC K hK))
        (hN.map_image f) ∈ f '' ks.getLast hne := by
      have h := algY.choose_mem (f x₀) (ks.map (f '' ·)) (mt List.map_eq_nil_iff.mp hne)
        (by
          intro S hS
          rcases List.mem_map.mp hS with ⟨K, hK, rfl⟩
          exact hf_fam K (hC K hK))
        (hN.map_image f)
      rwa [List.getLast_map] at h
    exact hmem.choose_spec.1

private theorem pullbackAlgorithm_trajectory_image {X Y : Type*} {C_X : Set (Set X)}
    {C_Y : Set (Set Y)} {f : X → Y} (hf_fam : ∀ K ∈ C_X, f '' K ∈ C_Y)
    (algY : ChasingAlgorithm Y C_Y) (x₀ : X) (ks : List (Set X)) (hC : ∀ K ∈ ks, K ∈ C_X)
    (hCY : ∀ S ∈ ks.map (f '' ·), S ∈ C_Y) (i : Fin (ks.length + 1)) :
    f ((pullbackAlgorithm hf_fam algY).trajectory x₀ ks hC i) =
      algY.trajectory (f x₀) (ks.map (f '' ·)) hCY (i.cast (by simp)) := by
  by_cases hi : i.val = 0
  · simp [ChasingAlgorithm.trajectory, hi]
  · simp only [ChasingAlgorithm.trajectory, Fin.val_cast, hi, ↓reduceDIte, pullbackAlgorithm]
    have hne := take_ne_nil_of_pos hi (Nat.le_of_lt_succ i.isLt)
    have hspec := (show algY.choose (f x₀) ((ks.take i.val).map (f '' ·))
        (mt List.map_eq_nil_iff.mp hne)
        (by
          intro S hS
          rcases List.mem_map.mp hS with ⟨K, hK, rfl⟩
          exact hf_fam K (hC K (List.mem_of_mem_take hK))) ∈
        f '' (ks.take i.val).getLast hne by
      have h := algY.choose_mem (f x₀) ((ks.take i.val).map (f '' ·))
        (mt List.map_eq_nil_iff.mp hne)
        (by
          intro S hS
          rcases List.mem_map.mp hS with ⟨K, hK, rfl⟩
          exact hf_fam K (hC K (List.mem_of_mem_take hK)))
      rwa [List.getLast_map] at h).choose_spec.2
    rw [hspec]
    congr 1
    exact List.map_take

private theorem pullbackNestedAlgorithm_trajectory_image {X Y : Type*} {C_X : Set (Set X)}
    {C_Y : Set (Set Y)} {f : X → Y} (hf_fam : ∀ K ∈ C_X, f '' K ∈ C_Y)
    (algY : NestedChasingAlgorithm Y C_Y) (x₀ : X) (ks : List (Set X)) (hC : ∀ K ∈ ks, K ∈ C_X)
    (hN : IsNested ks) (hCY : ∀ S ∈ ks.map (f '' ·), S ∈ C_Y) (i : Fin (ks.length + 1)) :
    f ((pullbackNestedAlgorithm hf_fam algY).trajectory x₀ ks hC hN i) =
      algY.trajectory (f x₀) (ks.map (f '' ·)) hCY (hN.map_image f) (i.cast (by simp)) := by
  by_cases hi : i.val = 0
  · simp [NestedChasingAlgorithm.trajectory, hi]
  · simp only [NestedChasingAlgorithm.trajectory, Fin.val_cast, hi, ↓reduceDIte,
      pullbackNestedAlgorithm]
    have hne := take_ne_nil_of_pos hi (Nat.le_of_lt_succ i.isLt)
    have hspec := (show algY.choose (f x₀) ((ks.take i.val).map (f '' ·))
        (mt List.map_eq_nil_iff.mp hne)
        (by
          intro S hS
          rcases List.mem_map.mp hS with ⟨K, hK, rfl⟩
          exact hf_fam K (hC K (List.mem_of_mem_take hK)))
        ((hN.take i.val).map_image f) ∈
        f '' (ks.take i.val).getLast hne by
      have h := algY.choose_mem (f x₀) ((ks.take i.val).map (f '' ·))
        (mt List.map_eq_nil_iff.mp hne)
        (by
          intro S hS
          rcases List.mem_map.mp hS with ⟨K, hK, rfl⟩
          exact hf_fam K (hC K (List.mem_of_mem_take hK)))
        ((hN.take i.val).map_image f)
      rwa [List.getLast_map] at h).choose_spec.2
    rw [hspec]
    congr 1
    exact List.map_take

private theorem pathCost_pullback_le {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {f : X → Y} {L₂ : ℝ≥0} (hf_anti : AntilipschitzWith L₂ f)
    {n m : ℕ} (hnm : n = m) (x : Fin (n + 1) → X) (y : Fin (m + 1) → Y)
    (hxy : ∀ i, f (x i) = y (i.cast (by rw [hnm]))) :
    pathCost x ≤ (L₂ : ℝ) * pathCost y := by
  subst hnm
  unfold pathCost
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  have h1 : f (x i.castSucc) = y i.castSucc := by simpa using hxy i.castSucc
  have h2 : f (x i.succ) = y i.succ := by simpa using hxy i.succ
  have hdist := hf_anti.le_mul_dist (x i.castSucc) (x i.succ)
  rw [h1, h2] at hdist
  exact hdist

private theorem optCost_map_le_mul {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {f : X → Y} {L₁ : ℝ≥0} (hf_lip : LipschitzWith L₁ f)
    (x₀ : X) (ks : List (Set X))
    (hvalid : ∃ y, IsValidTrajectory x₀ ks y) :
    optCost (f x₀) (ks.map (f '' ·)) ≤ (L₁ : ℝ) * optCost x₀ ks := by
  by_cases hL₁ : L₁ = 0
  · subst hL₁
    simp only [NNReal.coe_zero, zero_mul]
    obtain ⟨y, hy⟩ := hvalid
    let fy : Fin ((ks.map (f '' ·)).length + 1) → Y :=
      fun i ↦ f (y (i.cast (by simp)))
    have hfy : IsValidTrajectory (f x₀) (ks.map (f '' ·)) fy := by
      refine ⟨by simp [fy, hy.1], fun i ↦ ?_⟩
      simp only [fy, Fin.getElem_fin, List.getElem_map]
      refine ⟨y (Fin.cast (by simp) i).succ, ?_, rfl⟩
      simpa using hy.2 (Fin.cast (by simp) i)
    have hcost0 : pathCost fy = 0 := by
      unfold pathCost
      apply Finset.sum_eq_zero
      intro i _
      have h := hf_lip.dist_le_mul (y ((i.castSucc).cast (by simp)))
        (y ((i.succ).cast (by simp)))
      simp only [NNReal.coe_zero, zero_mul] at h
      exact le_antisymm h dist_nonneg
    calc optCost (f x₀) (ks.map (f '' ·)) ≤ pathCost fy := optCost_le_pathCost hfy
      _ = 0 := hcost0
  · have hL₁_pos : (0 : ℝ) < L₁ := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hL₁)
    rw [← div_le_iff₀' hL₁_pos]
    apply le_csInf
    · obtain ⟨y, hy⟩ := hvalid
      exact ⟨pathCost y, y, hy, rfl⟩
    · rintro c ⟨y, hy, rfl⟩
      rw [div_le_iff₀' hL₁_pos]
      let fy : Fin ((ks.map (f '' ·)).length + 1) → Y :=
        fun i ↦ f (y (i.cast (by simp)))
      have hfy : IsValidTrajectory (f x₀) (ks.map (f '' ·)) fy := by
        refine ⟨by simp [fy, hy.1], fun i ↦ ?_⟩
        simp only [fy, Fin.getElem_fin, List.getElem_map]
        refine ⟨y (Fin.cast (by simp) i).succ, ?_, rfl⟩
        simpa using hy.2 (Fin.cast (by simp) i)
      have hpath : pathCost fy ≤ (L₁ : ℝ) * pathCost y := by
        unfold pathCost
        rw [Finset.mul_sum]
        have heq :
            ∑ i : Fin (ks.map (f '' ·)).length, dist (fy i.castSucc) (fy i.succ) =
              ∑ i : Fin ks.length, dist (f (y i.castSucc)) (f (y i.succ)) := by
          refine Fintype.sum_equiv (finCongr (List.length_map _)) _ _ ?_
          intro i
          simp [fy, finCongr]
        rw [heq]
        exact Finset.sum_le_sum fun i _ ↦ hf_lip.dist_le_mul (y i.castSucc) (y i.succ)
      exact le_trans (optCost_le_pathCost hfy) hpath

/-- **Lemma 2.1** (`\label{transfer}`, general chasing): A bi-Lipschitz embedding
`f : (X, d_X) → (Y, d_Y)` with distortion `D(f) = L₁ * L₂` mapping `C_X` into `C_Y` pulls back any
algorithm `algY` on `Y` to an algorithm `algX` on `X` with `C(algX) ≤ C(algY) * (L₁ * L₂)`. -/
theorem transfer_competitiveRatio {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {C_X : Set (Set X)} {C_Y : Set (Set Y)} {f : X → Y} {L₁ L₂ : ℝ≥0}
    (hf_lip : LipschitzWith L₁ f) (hf_anti : AntilipschitzWith L₂ f)
    (hf_fam : ∀ K ∈ C_X, f '' K ∈ C_Y) (algY : ChasingAlgorithm Y C_Y) :
    ∃ algX : ChasingAlgorithm X C_X,
      competitiveRatio algX ≤ competitiveRatio algY * ((L₁ * L₂ : ℝ≥0) : ℝ≥0∞) := by
  refine ⟨pullbackAlgorithm hf_fam algY, ?_⟩
  by_cases htop : competitiveRatio algY = ⊤
  · by_cases hD : L₁ * L₂ = 0
    · have hzero : competitiveRatio (pullbackAlgorithm hf_fam algY) = 0 := by
        rw [← le_zero_iff, ← ENNReal.coe_zero, competitiveRatio_le_iff]
        intro x₀ ks hC
        simp only [NNReal.coe_zero, zero_mul]
        rcases mul_eq_zero.mp hD with rfl | rfl
        · have hL2 : ∀ i : Fin ks.length,
              dist ((pullbackAlgorithm hf_fam algY).trajectory x₀ ks hC i.castSucc)
                ((pullbackAlgorithm hf_fam algY).trajectory x₀ ks hC i.succ) = 0 := by
            intro i
            have h1 := hf_anti.le_mul_dist
              ((pullbackAlgorithm hf_fam algY).trajectory x₀ ks hC i.castSucc)
              ((pullbackAlgorithm hf_fam algY).trajectory x₀ ks hC i.succ)
            have h2 := hf_lip.dist_le_mul
              ((pullbackAlgorithm hf_fam algY).trajectory x₀ ks hC i.castSucc)
              ((pullbackAlgorithm hf_fam algY).trajectory x₀ ks hC i.succ)
            simp only [NNReal.coe_zero, zero_mul] at h2
            have h3 : dist (f _) (f _) = 0 := le_antisymm h2 dist_nonneg
            rw [h3, mul_zero] at h1
            exact le_antisymm h1 dist_nonneg
          unfold pathCost
          rw [Finset.sum_eq_zero fun i _ ↦ hL2 i]
        · have hcost := pathCost_pullback_le hf_anti (List.length_map _).symm
            ((pullbackAlgorithm hf_fam algY).trajectory x₀ ks hC)
            (algY.trajectory (f x₀) (ks.map (f '' ·)) (by
              intro S hS
              rcases List.mem_map.mp hS with ⟨K, hK, rfl⟩
              exact hf_fam K (hC K hK)))
            (pullbackAlgorithm_trajectory_image hf_fam algY x₀ ks hC _)
          simpa only [NNReal.coe_zero, zero_mul] using hcost
      simp [hzero]
    · rw [htop, ENNReal.top_mul (ENNReal.coe_ne_zero.mpr hD)]
      exact le_top
  · lift competitiveRatio algY to ℝ≥0 using htop with cY hcY
    rw [← ENNReal.coe_mul, competitiveRatio_le_iff]
    have hY := (competitiveRatio_le_iff algY cY).mp hcY.symm.le
    intro x₀ ks hC
    have hCY : ∀ S ∈ ks.map (f '' ·), S ∈ C_Y := by
      intro S hS
      rcases List.mem_map.mp hS with ⟨K, hK, rfl⟩
      exact hf_fam K (hC K hK)
    have h1 := pathCost_pullback_le hf_anti (List.length_map _).symm
      ((pullbackAlgorithm hf_fam algY).trajectory x₀ ks hC)
      (algY.trajectory (f x₀) (ks.map (f '' ·)) hCY)
      (pullbackAlgorithm_trajectory_image hf_fam algY x₀ ks hC hCY)
    have h2 := hY (f x₀) (ks.map (f '' ·)) hCY
    have h3 := optCost_map_le_mul hf_lip x₀ ks
      ⟨_, (pullbackAlgorithm hf_fam algY).trajectory_valid x₀ ks hC⟩
    have hcY_nn : (0 : ℝ) ≤ cY := cY.coe_nonneg
    have hL2_nn : (0 : ℝ) ≤ L₂ := L₂.coe_nonneg
    calc pathCost ((pullbackAlgorithm hf_fam algY).trajectory x₀ ks hC)
        ≤ (L₂ : ℝ) * pathCost (algY.trajectory (f x₀) (ks.map (f '' ·)) hCY) := h1
      _ ≤ (L₂ : ℝ) * ((cY : ℝ) * optCost (f x₀) (ks.map (f '' ·))) :=
          mul_le_mul_of_nonneg_left h2 hL2_nn
      _ ≤ (L₂ : ℝ) * ((cY : ℝ) * ((L₁ : ℝ) * optCost x₀ ks)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h3 hcY_nn) hL2_nn
      _ = ((cY * (L₁ * L₂) : ℝ≥0) : ℝ) * optCost x₀ ks := by push_cast; ring

/-- **Lemma 2.1** (`\label{transfer}`, nested chasing): A bi-Lipschitz embedding
`f : (X, d_X) → (Y, d_Y)` with distortion `D(f) = L₁ * L₂` mapping `C_X` into `C_Y` pulls back any
nested algorithm `algY` on `Y` to a nested algorithm `algX` on `X` with
`Ĉ(algX) ≤ Ĉ(algY) * (L₁ * L₂)`. -/
theorem transfer_nestedCompetitiveRatio {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {C_X : Set (Set X)} {C_Y : Set (Set Y)} {f : X → Y} {L₁ L₂ : ℝ≥0}
    (hf_lip : LipschitzWith L₁ f) (hf_anti : AntilipschitzWith L₂ f)
    (hf_fam : ∀ K ∈ C_X, f '' K ∈ C_Y) (algY : NestedChasingAlgorithm Y C_Y) :
    ∃ algX : NestedChasingAlgorithm X C_X,
      nestedCompetitiveRatio algX ≤ nestedCompetitiveRatio algY * ((L₁ * L₂ : ℝ≥0) : ℝ≥0∞) := by
  refine ⟨pullbackNestedAlgorithm hf_fam algY, ?_⟩
  by_cases htop : nestedCompetitiveRatio algY = ⊤
  · by_cases hD : L₁ * L₂ = 0
    · have hzero : nestedCompetitiveRatio (pullbackNestedAlgorithm hf_fam algY) = 0 := by
        rw [← le_zero_iff, ← ENNReal.coe_zero, nestedCompetitiveRatio_le_iff]
        intro x₀ ks hC hN
        simp only [NNReal.coe_zero, zero_mul]
        rcases mul_eq_zero.mp hD with rfl | rfl
        · have hL2 : ∀ i : Fin ks.length,
              dist ((pullbackNestedAlgorithm hf_fam algY).trajectory x₀ ks hC hN i.castSucc)
                ((pullbackNestedAlgorithm hf_fam algY).trajectory x₀ ks hC hN i.succ) = 0 := by
            intro i
            have h1 := hf_anti.le_mul_dist
              ((pullbackNestedAlgorithm hf_fam algY).trajectory x₀ ks hC hN i.castSucc)
              ((pullbackNestedAlgorithm hf_fam algY).trajectory x₀ ks hC hN i.succ)
            have h2 := hf_lip.dist_le_mul
              ((pullbackNestedAlgorithm hf_fam algY).trajectory x₀ ks hC hN i.castSucc)
              ((pullbackNestedAlgorithm hf_fam algY).trajectory x₀ ks hC hN i.succ)
            simp only [NNReal.coe_zero, zero_mul] at h2
            have h3 : dist (f _) (f _) = 0 := le_antisymm h2 dist_nonneg
            rw [h3, mul_zero] at h1
            exact le_antisymm h1 dist_nonneg
          unfold pathCost
          rw [Finset.sum_eq_zero fun i _ ↦ hL2 i]
        · have hcost := pathCost_pullback_le hf_anti (List.length_map _).symm
            ((pullbackNestedAlgorithm hf_fam algY).trajectory x₀ ks hC hN)
            (algY.trajectory (f x₀) (ks.map (f '' ·)) (by
              intro S hS
              rcases List.mem_map.mp hS with ⟨K, hK, rfl⟩
              exact hf_fam K (hC K hK)) (hN.map_image f))
            (pullbackNestedAlgorithm_trajectory_image hf_fam algY x₀ ks hC hN _)
          simpa only [NNReal.coe_zero, zero_mul] using hcost
      simp [hzero]
    · rw [htop, ENNReal.top_mul (ENNReal.coe_ne_zero.mpr hD)]
      exact le_top
  · lift nestedCompetitiveRatio algY to ℝ≥0 using htop with cY hcY
    rw [← ENNReal.coe_mul, nestedCompetitiveRatio_le_iff]
    have hY := (nestedCompetitiveRatio_le_iff algY cY).mp hcY.symm.le
    intro x₀ ks hC hN
    have hCY : ∀ S ∈ ks.map (f '' ·), S ∈ C_Y := by
      intro S hS
      rcases List.mem_map.mp hS with ⟨K, hK, rfl⟩
      exact hf_fam K (hC K hK)
    have h1 := pathCost_pullback_le hf_anti (List.length_map _).symm
      ((pullbackNestedAlgorithm hf_fam algY).trajectory x₀ ks hC hN)
      (algY.trajectory (f x₀) (ks.map (f '' ·)) hCY (hN.map_image f))
      (pullbackNestedAlgorithm_trajectory_image hf_fam algY x₀ ks hC hN hCY)
    have h2 := hY (f x₀) (ks.map (f '' ·)) hCY (hN.map_image f)
    have h3 := optCost_map_le_mul hf_lip x₀ ks
      ⟨_, (pullbackNestedAlgorithm hf_fam algY).trajectory_valid x₀ ks hC hN⟩
    have hcY_nn : (0 : ℝ) ≤ cY := cY.coe_nonneg
    have hL2_nn : (0 : ℝ) ≤ L₂ := L₂.coe_nonneg
    calc pathCost ((pullbackNestedAlgorithm hf_fam algY).trajectory x₀ ks hC hN)
        ≤ (L₂ : ℝ) * pathCost (algY.trajectory (f x₀) (ks.map (f '' ·)) hCY (hN.map_image f)) := h1
      _ ≤ (L₂ : ℝ) * ((cY : ℝ) * optCost (f x₀) (ks.map (f '' ·))) :=
          mul_le_mul_of_nonneg_left h2 hL2_nn
      _ ≤ (L₂ : ℝ) * ((cY : ℝ) * ((L₁ : ℝ) * optCost x₀ ks)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h3 hcY_nn) hL2_nn
      _ = ((cY * (L₁ * L₂) : ℝ≥0) : ℝ) * optCost x₀ ks := by push_cast; ring

private theorem dist_eq_zero_of_mul_lip_zero {X Y : Type*} [PseudoMetricSpace X]
    [PseudoMetricSpace Y] {f : X → Y} {L₁ L₂ : ℝ≥0}
    (hf_lip : LipschitzWith L₁ f) (hf_anti : AntilipschitzWith L₂ f) (hD : L₁ * L₂ = 0)
    (a b : X) : dist a b = 0 := by
  have h1 := hf_anti.le_mul_dist a b
  have h2 := hf_lip.dist_le_mul a b
  rcases mul_eq_zero.mp hD with rfl | rfl
  · simp only [NNReal.coe_zero, zero_mul] at h2
    have h3 : dist (f a) (f b) = 0 := le_antisymm h2 dist_nonneg
    rw [h3, mul_zero] at h1
    exact le_antisymm h1 dist_nonneg
  · simp only [NNReal.coe_zero, zero_mul] at h1
    exact le_antisymm h1 dist_nonneg

/-- Metric embedding transfer bound for `R(X, d_X, C_X)` (Eq. `\ref{metric_distortion}`):
`R(X) ≤ D(f) * R(Y)` whenever `C_X` consists of nonempty sets. -/
theorem chasingRatio_le_distortion_mul {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {C_X : Set (Set X)} {C_Y : Set (Set Y)} {f : X → Y} {L₁ L₂ : ℝ≥0}
    (hf_lip : LipschitzWith L₁ f) (hf_anti : AntilipschitzWith L₂ f)
    (hf_fam : ∀ K ∈ C_X, f '' K ∈ C_Y) (hC_ne : ∀ K ∈ C_X, K.Nonempty) :
    chasingRatio X C_X ≤ ((L₁ * L₂ : ℝ≥0) : ℝ≥0∞) * chasingRatio Y C_Y := by
  by_cases hD : L₁ * L₂ = 0
  · let alg0 : ChasingAlgorithm X C_X :=
      ⟨fun _ ks hne hC ↦ (hC_ne _ (hC _ (List.getLast_mem hne))).some,
       fun _ ks hne hC ↦ (hC_ne _ (hC _ (List.getLast_mem hne))).some_mem⟩
    have hzero : competitiveRatio alg0 = 0 := by
      rw [← le_zero_iff, ← ENNReal.coe_zero, competitiveRatio_le_iff]
      intro x₀ ks hC
      simp only [NNReal.coe_zero, zero_mul, pathCost]
      rw [Finset.sum_eq_zero fun i _ ↦ dist_eq_zero_of_mul_lip_zero hf_lip hf_anti hD _ _]
    calc chasingRatio X C_X ≤ competitiveRatio alg0 := iInf_le _ alg0
      _ = 0 := hzero
      _ ≤ _ := zero_le
  · conv_rhs => rw [chasingRatio]
    rw [ENNReal.mul_iInf_of_ne (ENNReal.coe_ne_zero.mpr hD) ENNReal.coe_ne_top]
    refine le_iInf fun algY ↦ ?_
    obtain ⟨algX, halgX⟩ := transfer_competitiveRatio hf_lip hf_anti hf_fam algY
    calc chasingRatio X C_X ≤ competitiveRatio algX := iInf_le _ algX
      _ ≤ competitiveRatio algY * ((L₁ * L₂ : ℝ≥0) : ℝ≥0∞) := halgX
      _ = ((L₁ * L₂ : ℝ≥0) : ℝ≥0∞) * competitiveRatio algY := mul_comm _ _

/-- Metric embedding transfer bound for `R̂(X, d_X, C_X)` (Eq. `\ref{metric_distortion}`):
`R̂(X) ≤ D(f) * R̂(Y)` whenever `C_X` consists of nonempty sets. -/
theorem nestedChasingRatio_le_distortion_mul {X Y : Type*} [PseudoMetricSpace X]
    [PseudoMetricSpace Y] {C_X : Set (Set X)} {C_Y : Set (Set Y)} {f : X → Y} {L₁ L₂ : ℝ≥0}
    (hf_lip : LipschitzWith L₁ f) (hf_anti : AntilipschitzWith L₂ f)
    (hf_fam : ∀ K ∈ C_X, f '' K ∈ C_Y) (hC_ne : ∀ K ∈ C_X, K.Nonempty) :
    nestedChasingRatio X C_X ≤ ((L₁ * L₂ : ℝ≥0) : ℝ≥0∞) * nestedChasingRatio Y C_Y := by
  by_cases hD : L₁ * L₂ = 0
  · let alg0 : NestedChasingAlgorithm X C_X :=
      ⟨fun _ ks hne hC _ ↦ (hC_ne _ (hC _ (List.getLast_mem hne))).some,
       fun _ ks hne hC _ ↦ (hC_ne _ (hC _ (List.getLast_mem hne))).some_mem⟩
    have hzero : nestedCompetitiveRatio alg0 = 0 := by
      rw [← le_zero_iff, ← ENNReal.coe_zero, nestedCompetitiveRatio_le_iff]
      intro x₀ ks hC hN
      simp only [NNReal.coe_zero, zero_mul, pathCost]
      rw [Finset.sum_eq_zero fun i _ ↦ dist_eq_zero_of_mul_lip_zero hf_lip hf_anti hD _ _]
    calc nestedChasingRatio X C_X ≤ nestedCompetitiveRatio alg0 := iInf_le _ alg0
      _ = 0 := hzero
      _ ≤ _ := zero_le
  · conv_rhs => rw [nestedChasingRatio]
    rw [ENNReal.mul_iInf_of_ne (ENNReal.coe_ne_zero.mpr hD) ENNReal.coe_ne_top]
    refine le_iInf fun algY ↦ ?_
    obtain ⟨algX, halgX⟩ := transfer_nestedCompetitiveRatio hf_lip hf_anti hf_fam algY
    calc nestedChasingRatio X C_X ≤ nestedCompetitiveRatio algX := iInf_le _ algX
      _ ≤ nestedCompetitiveRatio algY * ((L₁ * L₂ : ℝ≥0) : ℝ≥0∞) := halgX
      _ = ((L₁ * L₂ : ℝ≥0) : ℝ≥0∞) * nestedCompetitiveRatio algY := mul_comm _ _

/-- Any continuous linear map preserves `convexBodyFamily`. -/
theorem image_mem_convexBodyFamily {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] (T : E →L[ℝ] F) {K : Set E}
    (hK : K ∈ convexBodyFamily E) : T '' K ∈ convexBodyFamily F := by
  rcases hK with ⟨K', rfl⟩
  refine ⟨⟨T '' (K' : Set E), K'.convex.linear_image T.toLinearMap,
    K'.isCompact.image T.continuous, K'.nonempty.image T⟩, rfl⟩

/-- **Equation (`\ref{vector_distortion}`)**: Banach–Mazur distance transfer bound for general
convex body chasing: `R(X) ≤ d_BM(X, Y) * R(Y)`. -/
theorem chasingRatio_le_banachMazurDist_mul (E F : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ E]
    (hiso : Nonempty (E ≃L[ℝ] F)) :
    chasingRatio E (convexBodyFamily E) ≤
      ENNReal.ofReal (TauCeti.banachMazurDist ℝ E F) * chasingRatio F (convexBodyFamily F) := by
  obtain ⟨T, hT⟩ := TauCeti.exists_norm_mul_norm_symm_eq_banachMazurDist (𝕜 := ℝ) hiso
  have hlip : LipschitzWith ‖(T : E →L[ℝ] F)‖₊ T := T.toContinuousLinearMap.lipschitzWith
  have hanti : AntilipschitzWith ‖(T.symm : F →L[ℝ] E)‖₊ T := by
    refine AntilipschitzWith.of_le_mul_dist fun x y ↦ ?_
    have h := T.symm.toContinuousLinearMap.lipschitzWith.dist_le_mul (T x) (T y)
    simpa only [ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.symm_apply_apply] using h
  have hbound := chasingRatio_le_distortion_mul hlip hanti
    (fun K hK ↦ image_mem_convexBodyFamily T.toContinuousLinearMap hK)
    (fun _ hK ↦ nonempty_of_mem_convexBodyFamily hK)
  have hdist :
      ((‖(T : E →L[ℝ] F)‖₊ * ‖(T.symm : F →L[ℝ] E)‖₊ : ℝ≥0) : ℝ≥0∞) =
        ENNReal.ofReal (TauCeti.banachMazurDist ℝ E F) := by
    rw [← hT, ENNReal.ofReal_eq_coe_nnreal (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
    rfl
  rwa [hdist] at hbound

/-- **Equation (`\ref{vector_distortion}`)**: Banach–Mazur distance transfer bound for nested
convex body chasing: `R̂(X) ≤ d_BM(X, Y) * R̂(Y)`. -/
theorem nestedChasingRatio_le_banachMazurDist_mul (E F : Type*) [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ E]
    (hiso : Nonempty (E ≃L[ℝ] F)) :
    nestedChasingRatio E (convexBodyFamily E) ≤
      ENNReal.ofReal (TauCeti.banachMazurDist ℝ E F) *
        nestedChasingRatio F (convexBodyFamily F) := by
  obtain ⟨T, hT⟩ := TauCeti.exists_norm_mul_norm_symm_eq_banachMazurDist (𝕜 := ℝ) hiso
  have hlip : LipschitzWith ‖(T : E →L[ℝ] F)‖₊ T := T.toContinuousLinearMap.lipschitzWith
  have hanti : AntilipschitzWith ‖(T.symm : F →L[ℝ] E)‖₊ T := by
    refine AntilipschitzWith.of_le_mul_dist fun x y ↦ ?_
    have h := T.symm.toContinuousLinearMap.lipschitzWith.dist_le_mul (T x) (T y)
    simpa only [ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.symm_apply_apply] using h
  have hbound := nestedChasingRatio_le_distortion_mul hlip hanti
    (fun K hK ↦ image_mem_convexBodyFamily T.toContinuousLinearMap hK)
    (fun _ hK ↦ nonempty_of_mem_convexBodyFamily hK)
  have hdist :
      ((‖(T : E →L[ℝ] F)‖₊ * ‖(T.symm : F →L[ℝ] E)‖₊ : ℝ≥0) : ℝ≥0∞) =
        ENNReal.ofReal (TauCeti.banachMazurDist ℝ E F) := by
    rw [← hT, ENNReal.ofReal_eq_coe_nnreal (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
    rfl
  rwa [hdist] at hbound

/-- In any nontrivial real normed space, the nested convex body chasing competitive ratio is at
least `1`. -/
theorem one_le_nestedChasingRatio_convexBody (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Nontrivial E] :
    (1 : ℝ≥0∞) ≤ nestedChasingRatio E (convexBodyFamily E) := by
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  refine le_iInf fun alg ↦ ?_
  let K : ConvexBody E := ⟨{v}, convex_singleton v, isCompact_singleton, Set.singleton_nonempty v⟩
  let ks : List (Set E) := [(K : Set E)]
  have hC : ∀ S ∈ ks, S ∈ convexBodyFamily E := by
    intro S hS
    simp only [ks, List.mem_singleton] at hS
    exact ⟨K, hS.symm⟩
  have hN : IsNested ks := List.pairwise_singleton _ _
  have hopt : optCost (0 : E) ks = ‖v‖ := by
    rw [optCost_eq_infDist_getLast 0 (by simp [ks]) hN (by simp [ks, K])]
    simp [ks, K, Metric.infDist_singleton, dist_zero_left]
  have hopt_pos : 0 < optCost (0 : E) ks := by
    rw [hopt]
    exact norm_pos_iff.mpr hv
  have hcost : (1 : ℝ≥0) * optCost (0 : E) ks ≤ pathCost (alg.trajectory 0 ks hC hN) := by
    simp only [NNReal.coe_one, one_mul]
    exact optCost_le_pathCost (alg.trajectory_valid 0 ks hC hN)
  simpa only [ENNReal.coe_one] using
    le_nestedCompetitiveRatio_of_instance alg 0 ks hC hN hopt_pos hcost

/-! ### Friedman–Linial Unit-Cube Lower Bound for `ℓ_p^d` -/

private def cubeFace {d : ℕ} {p : ℝ≥0∞} (k : ℕ) (hk : k ≤ d) (s : Fin k → ℝ) :
    Set (PiLp p (fun _ : Fin d ↦ ℝ)) :=
  { x | (∀ i : Fin d, |x i| ≤ 1) ∧ ∀ j : Fin k, x ⟨j.val, lt_of_lt_of_le j.isLt hk⟩ = s j }

private theorem cubeFace_mem_convexBodyFamily {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (k : ℕ) (hk : k ≤ d) (s : Fin k → ℝ) (hs : ∀ j, |s j| ≤ 1) :
    cubeFace (p := p) k hk s ∈ convexBodyFamily (PiLp p (fun _ : Fin d ↦ ℝ)) := by
  have hconv : Convex ℝ (cubeFace (p := p) k hk s) := by
    intro x hx y hy a b ha hb hab
    refine ⟨fun i ↦ ?_, fun j ↦ ?_⟩
    · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      calc |a * x i + b * y i| ≤ |a * x i| + |b * y i| := abs_add_le _ _
        _ = a * |x i| + b * |y i| := by
            rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
        _ ≤ a * 1 + b * 1 := by
            gcongr
            · exact hx.1 i
            · exact hy.1 i
        _ = 1 := by linarith
    · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hx.2 j, hy.2 j]
      calc a * s j + b * s j = (a + b) * s j := by ring
        _ = s j := by rw [hab, one_mul]
  have hclosed : IsClosed (cubeFace (p := p) k hk s) := by
    have h1 : IsClosed { x : PiLp p (fun _ : Fin d ↦ ℝ) | ∀ i : Fin d, |x i| ≤ 1 } := by
      have : { x : PiLp p (fun _ : Fin d ↦ ℝ) | ∀ i : Fin d, |x i| ≤ 1 } =
          ⋂ i : Fin d, (fun x : PiLp p (fun _ : Fin d ↦ ℝ) ↦ |x i|) ⁻¹' Set.Iic 1 := by
        ext x; simp
      rw [this]
      exact isClosed_iInter fun i ↦ isClosed_Iic.preimage ((PiLp.continuous_apply p _ i).abs)
    have h2 : IsClosed { x : PiLp p (fun _ : Fin d ↦ ℝ) |
        ∀ j : Fin k, x ⟨j.val, lt_of_lt_of_le j.isLt hk⟩ = s j } := by
      have : { x : PiLp p (fun _ : Fin d ↦ ℝ) |
          ∀ j : Fin k, x ⟨j.val, lt_of_lt_of_le j.isLt hk⟩ = s j } =
          ⋂ j : Fin k, (fun x : PiLp p (fun _ : Fin d ↦ ℝ) ↦
            x ⟨j.val, lt_of_lt_of_le j.isLt hk⟩) ⁻¹' {s j} := by
        ext x; simp
      rw [this]
      exact isClosed_iInter fun j ↦ isClosed_singleton.preimage (PiLp.continuous_apply p _ _)
    exact h1.inter h2
  have hbdd : Bornology.IsBounded (cubeFace (p := p) k hk s) := by
    rw [Metric.isBounded_iff_subset_closedBall 0]
    refine ⟨(d : ℝ) + 1, fun x hx ↦ ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    rcases eq_or_ne d 0 with rfl | hd
    · have hx0 : x = 0 := Subsingleton.elim x 0
      simp [hx0]
    · have : Nonempty (Fin d) := ⟨⟨0, Nat.pos_of_ne_zero hd⟩⟩
      by_cases hp : p = ⊤
      · subst hp
        rw [PiLp.norm_eq_ciSup]
        refine ciSup_le fun i ↦ ?_
        have hi : |x i| ≤ 1 := hx.1 i
        calc ‖x i‖ = |x i| := Real.norm_eq_abs _
          _ ≤ 1 := hi
          _ ≤ (d : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) d]
      · have h1 : (1 : ℝ≥0∞) ≤ p := Fact.out
        have hp_pos : 0 < p.toReal :=
          ENNReal.toReal_pos (ne_of_gt (lt_of_lt_of_le zero_lt_one h1)) hp
        have hp_ge1 : 1 ≤ p.toReal := by
          rw [← ENNReal.toReal_one]
          exact ENNReal.toReal_mono hp h1
        rw [PiLp.norm_eq_sum hp_pos]
        have hsum : ∑ i : Fin d, ‖x i‖ ^ p.toReal ≤ (d : ℝ) := by
          calc ∑ i : Fin d, ‖x i‖ ^ p.toReal
              ≤ ∑ _i : Fin d, (1 : ℝ) := by
                refine Finset.sum_le_sum fun i _ ↦ ?_
                have hle : ‖x i‖ ≤ 1 := by simpa [Real.norm_eq_abs] using hx.1 i
                exact Real.rpow_le_one (norm_nonneg _) hle hp_pos.le
            _ = (d : ℝ) := by simp
        calc (∑ i : Fin d, ‖x i‖ ^ p.toReal) ^ (1 / p.toReal)
            ≤ ((d : ℝ) + 1) ^ (1 / p.toReal) := by
              apply Real.rpow_le_rpow
                (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
              · linarith
              · positivity
          _ ≤ ((d : ℝ) + 1) ^ (1 : ℝ) := by
              apply Real.rpow_le_rpow_of_exponent_le (by linarith [Nat.cast_nonneg (α := ℝ) d])
              rw [div_le_one hp_pos]
              exact hp_ge1
          _ = (d : ℝ) + 1 := Real.rpow_one _
  have hcomp : IsCompact (cubeFace (p := p) k hk s) :=
    Metric.isCompact_of_isClosed_isBounded hclosed hbdd
  have hne : (cubeFace (p := p) k hk s).Nonempty := by
    refine ⟨WithLp.toLp p (fun i : Fin d ↦ if h : i.val < k then s ⟨i.val, h⟩ else 0), ?_, ?_⟩
    · intro i
      dsimp only
      split_ifs with h
      · exact hs ⟨i.val, h⟩
      · simp
    · intro j
      simp [j.isLt]
  exact ⟨⟨cubeFace k hk s, hconv, hcomp, hne⟩, rfl⟩

private theorem norm_sign_vec {d : ℕ} (hd : 0 < d) {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (s : Fin d → ℝ) (hs : ∀ i, |s i| = 1) :
    ‖WithLp.toLp p s‖ = (d : ℝ) ^ p⁻¹.toReal := by
  by_cases hp : p = ⊤
  · subst hp
    simp only [ENNReal.inv_top, ENNReal.toReal_zero, Real.rpow_zero]
    rw [PiLp.norm_eq_ciSup]
    have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
    have hconst : ∀ i : Fin d, ‖(WithLp.toLp ⊤ s) i‖ = 1 := fun i ↦ by
      simp [Real.norm_eq_abs, hs i]
    simp [hconst]
  · have h1 : (1 : ℝ≥0∞) ≤ p := Fact.out
    have hp_pos : 0 < p.toReal := ENNReal.toReal_pos (ne_of_gt (lt_of_lt_of_le zero_lt_one h1)) hp
    rw [PiLp.norm_eq_sum hp_pos, ENNReal.toReal_inv, inv_eq_one_div]
    simp [Real.norm_eq_abs, hs]

/-- **Friedman–Linial unit-cube lower bound**: for every `d ≥ 1` and `p ∈ [1, ∞]`,
`d^(1 - 1/p) ≤ R̂(ℓ_p^d)`. -/
theorem unitCube_nestedChasingRatio_ge (d : ℕ) (hd : 0 < d) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    ENNReal.ofReal ((d : ℝ) ^ (1 - p⁻¹.toReal)) ≤
      nestedChasingRatio (PiLp p (fun _ : Fin d ↦ ℝ))
        (convexBodyFamily (PiLp p (fun _ : Fin d ↦ ℝ))) := by
  let E := PiLp p (fun _ : Fin d ↦ ℝ)
  refine le_iInf fun alg ↦ ?_
  have hadv : ∀ t (ht : t ≤ d),
      ∃ (s : Fin t → ℝ) (ks : List (Set E)) (hC : ∀ K ∈ ks, K ∈ convexBodyFamily E)
        (hN : IsNested ks),
        (∀ j, |s j| = 1) ∧ ks.length = t ∧
        (∀ hne : ks ≠ [], ks.getLast hne = cubeFace (p := p) t ht s) ∧
        (t : ℝ) ≤ pathCost (alg.trajectory 0 ks hC hN) := by
    intro t
    induction t with
    | zero =>
      intro ht
      refine ⟨Fin.elim0, [], by simp, List.Pairwise.nil, fun j ↦ j.elim0, rfl,
        fun h ↦ absurd rfl h, by simp [pathCost]⟩
    | succ m ih =>
      intro hm
      obtain ⟨s, ks, hC, hN, hs_abs, hlen, hlast, hcost⟩ := ih (Nat.le_of_succ_le hm)
      let prev : E := alg.trajectory 0 ks hC hN (Fin.last ks.length)
      let idx : Fin d := ⟨m, hm⟩
      let a : ℝ := if prev idx ≤ 0 then 1 else -1
      have ha_abs : |a| = 1 := by
        dsimp only [a]
        split_ifs <;> norm_num
      let s' : Fin (m + 1) → ℝ := Fin.snoc s a
      have hs'_abs : ∀ j : Fin (m + 1), |s' j| = 1 := by
        intro j
        refine Fin.lastCases ?_ (fun i ↦ ?_) j
        · simpa [s'] using ha_abs
        · simpa [s'] using hs_abs i
      let A : Set E := cubeFace (p := p) (m + 1) hm s'
      have hA_fam : A ∈ convexBodyFamily E :=
        cubeFace_mem_convexBodyFamily (m + 1) hm s' fun j ↦ (hs'_abs j).le
      have hA_sub : ∀ K ∈ ks, A ⊆ K := by
        intro K hK
        have hne : ks ≠ [] := List.ne_nil_of_mem hK
        have hsub_last : A ⊆ cubeFace (p := p) m (Nat.le_of_succ_le hm) s := by
          intro x hx
          refine ⟨hx.1, fun j ↦ ?_⟩
          have hj := hx.2 j.castSucc
          simpa [s', Fin.snoc_castSucc] using hj
        rw [← hlast hne] at hsub_last
        exact hsub_last.trans (hN.getLast_subset hne hK)
      let ks' : List (Set E) := ks ++ [A]
      have hC' : ∀ K ∈ ks', K ∈ convexBodyFamily E := by
        intro K hK
        rw [List.mem_append, List.mem_singleton] at hK
        rcases hK with hK | rfl
        · exact hC K hK
        · exact hA_fam
      have hN' : IsNested ks' := hN.append_singleton A hA_sub
      refine ⟨s', ks', hC', hN', hs'_abs, by simp [ks', hlen], fun _ ↦ by simp [ks', A], ?_⟩
      have hlen' : ks'.length = ks.length + 1 := by simp [ks']
      let y := alg.trajectory 0 ks' hC' hN'
      let prevIdx : Fin (ks'.length + 1) :=
        Fin.cast (by rw [hlen']) (Fin.last ks.length).castSucc
      have hprefix : ∀ i : Fin (ks.length + 1),
          y (Fin.cast (by rw [hlen']) i.castSucc) = alg.trajectory 0 ks hC hN i := by
        intro i
        by_cases hi : i.val = 0
        · simp [y, NestedChasingAlgorithm.trajectory, hi]
        · simp only [y, NestedChasingAlgorithm.trajectory, Fin.val_cast, Fin.val_castSucc,
            hi, ↓reduceDIte]
          have htake : ks'.take i.val = ks.take i.val := by
            dsimp only [ks']
            rw [List.take_append_of_le_length (Nat.le_of_lt_succ i.isLt)]
          congr 1
      have hnext_mem : y (Fin.last ks'.length) ∈ A := by
        have hv := alg.trajectory_valid 0 ks' hC' hN'
        let lastI : Fin ks'.length := ⟨ks.length, by simp [ks']⟩
        have hlast_eq : Fin.last ks'.length = lastI.succ := by
          ext; simp [lastI, ks']
        rw [hlast_eq]
        have hmem := hv.2 lastI
        simpa [ks', lastI] using hmem
      have hstep : 1 ≤ dist (y prevIdx) (y (Fin.last ks'.length)) := by
        have hprev_eq : y prevIdx = prev := hprefix (Fin.last ks.length)
        rw [hprev_eq]
        have hcoord : y (Fin.last ks'.length) idx = a := by
          have hj := hnext_mem.2 (Fin.last m)
          simpa [s', idx] using hj
        have h1 : 1 ≤ |prev idx - y (Fin.last ks'.length) idx| := by
          rw [hcoord]
          dsimp only [a]
          split_ifs with hle
          · rw [abs_of_nonpos (by linarith)]; linarith
          · push Not at hle
            rw [abs_of_nonneg (by linarith)]; linarith
        have h2 : ‖(prev - y (Fin.last ks'.length)) idx‖ ≤ ‖prev - y (Fin.last ks'.length)‖ :=
          PiLp.norm_apply_le _ idx
        rw [dist_eq_norm]
        simpa only [PiLp.sub_apply, Real.norm_eq_abs] using h1.trans h2
      have hsum_eq : pathCost y =
          pathCost (alg.trajectory 0 ks hC hN) +
            dist (y prevIdx) (y (Fin.last ks'.length)) := by
        unfold pathCost
        have hcast :
            ∑ i : Fin ks'.length, dist (y i.castSucc) (y i.succ) =
              ∑ i : Fin (ks.length + 1),
                dist (y (i.cast hlen'.symm).castSucc) (y (i.cast hlen'.symm).succ) := by
          refine Fintype.sum_equiv (finCongr hlen') _ _ fun i ↦ ?_
          simp [finCongr]
        rw [hcast, Fin.sum_univ_castSucc]
        congr 1
        · apply Finset.sum_congr rfl
          intro i _
          have h1 : (i.castSucc.cast hlen'.symm).castSucc =
              Fin.cast (by rw [hlen']) i.castSucc.castSucc := by ext; simp
          have h2 : (i.castSucc.cast hlen'.symm).succ =
              Fin.cast (by rw [hlen']) i.succ.castSucc := by ext; simp
          rw [h1, h2, hprefix i.castSucc, hprefix i.succ]
        · have h1 : ((Fin.last ks.length).cast hlen'.symm).castSucc = prevIdx := by
            ext; simp [prevIdx]
          have h2 : ((Fin.last ks.length).cast hlen'.symm).succ = Fin.last ks'.length := by
            ext; simp [hlen']
          rw [h1, h2]
      rw [hsum_eq]
      push_cast
      linarith
  obtain ⟨s, ks, hC, hN, hs_abs, hlen, hlast, hcost⟩ := hadv d le_rfl
  have hne : ks ≠ [] := by
    intro h
    rw [h, List.length_nil] at hlen
    omega
  have hopt_le : optCost (0 : E) ks ≤ (d : ℝ) ^ p⁻¹.toReal := by
    let v : E := WithLp.toLp p s
    have hv_mem : v ∈ ks.getLast hne := by
      rw [hlast hne]
      exact ⟨fun i ↦ by simpa [v] using (hs_abs i).le, fun j ↦ by simp [v]⟩
    calc optCost (0 : E) ks ≤ dist (0 : E) v := optCost_le_dist_of_mem_getLast hne hN hv_mem
      _ = ‖v‖ := dist_zero_left v
      _ = (d : ℝ) ^ p⁻¹.toReal := norm_sign_vec hd s hs_abs
  have hopt_pos : 0 < optCost (0 : E) ks := by
    have hlast_ne : (ks.getLast hne).Nonempty := by
      refine ⟨WithLp.toLp p s, ?_⟩
      rw [hlast hne]
      exact ⟨fun i ↦ by simpa using (hs_abs i).le, fun j ↦ by simp⟩
    rw [optCost_eq_infDist_getLast 0 hne hN hlast_ne, Metric.infDist_eq_iInf]
    have : Nonempty (ks.getLast hne) := hlast_ne.to_subtype
    have hge1 : (1 : ℝ) ≤ ⨅ z : ks.getLast hne, dist (0 : E) z := by
      refine le_ciInf fun z ↦ ?_
      let zval : E := z.1
      have hz : zval ∈ ks.getLast hne := z.2
      rw [hlast hne] at hz
      have h0 : |zval ⟨0, hd⟩| = 1 := by
        rw [hz.2 ⟨0, hd⟩]
        exact hs_abs ⟨0, hd⟩
      have hle := PiLp.norm_apply_le zval ⟨0, hd⟩
      rw [dist_zero_left]
      simpa [Real.norm_eq_abs, h0, zval] using hle
    linarith
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  let b : ℝ≥0 := ⟨(d : ℝ) ^ (1 - p⁻¹.toReal), Real.rpow_nonneg hd_pos.le _⟩
  have hmul : (b : ℝ) * optCost (0 : E) ks ≤ pathCost (alg.trajectory 0 ks hC hN) := by
    calc (b : ℝ) * optCost (0 : E) ks
        ≤ (d : ℝ) ^ (1 - p⁻¹.toReal) * (d : ℝ) ^ p⁻¹.toReal :=
          mul_le_mul_of_nonneg_left hopt_le (Real.rpow_nonneg hd_pos.le _)
      _ = (d : ℝ) ^ ((1 - p⁻¹.toReal) + p⁻¹.toReal) := (Real.rpow_add hd_pos _ _).symm
      _ = (d : ℝ) := by ring_nf; exact Real.rpow_one _
      _ ≤ pathCost (alg.trajectory 0 ks hC hN) := hcost
  have hcoe : ENNReal.ofReal ((d : ℝ) ^ (1 - p⁻¹.toReal)) = (b : ℝ≥0∞) := by
    rw [ENNReal.ofReal_eq_coe_nnreal (Real.rpow_nonneg hd_pos.le _)]
    rfl
  rw [hcoe]
  exact le_nestedCompetitiveRatio_of_instance alg 0 ks hC hN hopt_pos hmul

end Papers.arxiv_2307_09350
