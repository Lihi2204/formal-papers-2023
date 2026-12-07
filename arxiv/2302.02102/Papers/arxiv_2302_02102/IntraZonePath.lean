module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaotong Guo, Baichuan Mo, Qingyi Wang,
   "Amazon Last-Mile Delivery Trajectory Prediction Using Hierarchical TSP with Customized Cost
   Matrix", arXiv:2302.02102, https://arxiv.org/abs/2302.02102. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.Combinatorial.TravelingSalesman.Path
public import Papers.arxiv_2302_02102.ZoneTSP

import Mathlib.Tactic.Linarith

/-!
# Intra-Zone Path-TSP and Algorithm 1 Complete Sequence Generation

Formalization of the intra-zonal Path-TSP formulation (Eqs. 3a–3i, `lines 190–210`) and
Algorithm 1 (`CompletePathGeneration`, `lines 211–234`) from Section 3.2 of Xiaotong Guo,
Baichuan Mo, and Qingyi Wang, *Amazon Last-Mile Delivery Trajectory Prediction Using Hierarchical
TSP with Customized Cost Matrix* (`arXiv:2302.02102`, `main.tex`).

## Main declarations

* **Literal Eq. (3) feasibility and infeasibility proof (`lines 193–208`)**:
  - `Papers.arxiv_2302_02102.IsLiteralEq3PathTSPFeasible`,
    `Papers.arxiv_2302_02102.isLiteralEq3PathTSPFeasible_def`,
    `Papers.arxiv_2302_02102.isLiteralEq3PathTSPFeasible_iff`,
    `Papers.arxiv_2302_02102.not_exists_literal_eq3_feasible`,
    `Papers.arxiv_2302_02102.literal_eq3_fin3_counterexample`.
* **Repaired intra-zone Path-TSP on `↥(I.zoneStopSet z)`**:
  - `Papers.arxiv_2302_02102.DeliveryInstance.zoneTravelTimeMatrix`,
    `Papers.arxiv_2302_02102.IsIntraZonePathFeasible`,
    `Papers.arxiv_2302_02102.isIntraZonePathFeasible_def`,
    `Papers.arxiv_2302_02102.isIntraZonePathFeasible_iff`,
    `Papers.arxiv_2302_02102.exists_optimal_intraZonePath`,
    `Papers.arxiv_2302_02102.optimalIntraZonePath`,
    `Papers.arxiv_2302_02102.optimalIntraZonePath_spec`,
    `Papers.arxiv_2302_02102.mem_optimalIntraZonePath`.
* **Algorithm 1 neighbor locations, `k`-nearest candidate endpoint sets, and distinct-pair repair**:
  - `Papers.arxiv_2302_02102.paperDefaultK`, `Papers.arxiv_2302_02102.prevLocation`,
    `Papers.arxiv_2302_02102.nextLocation`,
    `Papers.arxiv_2302_02102.DeliveryInstance.avgTravelTimeFromLoc`,
    `Papers.arxiv_2302_02102.DeliveryInstance.avgTravelTimeToLoc`,
    `Papers.arxiv_2302_02102.DeliveryInstance.entryCandidateSet`,
    `Papers.arxiv_2302_02102.DeliveryInstance.exitCandidateSet`,
    `Papers.arxiv_2302_02102.distinctEndpointPairs`.
  - `Papers.arxiv_2302_02102.alg1_singleton_failure`,
    `Papers.arxiv_2302_02102.alg1_pigeonhole_overlap`,
    `Papers.arxiv_2302_02102.alg1_distinctEndpointPairs_nonempty`.
* **Complete stop sequence generation and first-appearance zone recovery**:
  - `Papers.arxiv_2302_02102.DeliveryInstance.alg1ZoneStopSequence`,
    `Papers.arxiv_2302_02102.alg1ZoneStopSequence_nodup`,
    `Papers.arxiv_2302_02102.mem_alg1ZoneStopSequence_iff`,
    `Papers.arxiv_2302_02102.alg1ZoneStopSequence_length`,
    `Papers.arxiv_2302_02102.alg1ZoneStopSequence_singleton`,
    `Papers.arxiv_2302_02102.alg1ZoneStopSequence_optimal_of_nonempty`,
    `Papers.arxiv_2302_02102.alg1ZoneStopSequence_optimal`.
  - `Papers.arxiv_2302_02102.completeStopSequence`,
    `Papers.arxiv_2302_02102.completeStopSequence_head?`,
    `Papers.arxiv_2302_02102.zero_notMem_completeStopSequence_tail`,
    `Papers.arxiv_2302_02102.completeStopSequence_nodup`,
    `Papers.arxiv_2302_02102.completeStopSequence_perm`,
    `Papers.arxiv_2302_02102.completeStopSequence_length`,
    `Papers.arxiv_2302_02102.stopZoneSeq`,
    `Papers.arxiv_2302_02102.firstAppearanceZones_completeStopSequence_eq`,
    `Papers.arxiv_2302_02102.hierarchicalRouteStops`.
* **Non-vacuity and Algorithm 1 overlap witnesses on `sampleDeliveryInstance`**:
  - `Papers.arxiv_2302_02102.sampleDeliveryInstance_alg1_overlap_witness`,
    `Papers.arxiv_2302_02102.sampleDeliveryInstance_alg1_k1_distinct_witness`,
    `Papers.arxiv_2302_02102.sampleDeliveryInstance_completeStopSequence_witness`.

## Source correspondence

* `main.tex` (Section 3.2, `lines 190–234`):
  - Path-TSP cutset ILP formulation (Eqs. 3a–3i, `lines 193–208`):
    `Papers.arxiv_2302_02102.IsLiteralEq3PathTSPFeasible`,
    `Papers.arxiv_2302_02102.not_exists_literal_eq3_feasible`,
    `Papers.arxiv_2302_02102.IsIntraZonePathFeasible`.
  - Algorithm 1 (`CompletePathGeneration`, `lines 213–231`, `k = 3` at `line 211`):
    `Papers.arxiv_2302_02102.paperDefaultK`,
    `Papers.arxiv_2302_02102.DeliveryInstance.entryCandidateSet`,
    `Papers.arxiv_2302_02102.DeliveryInstance.exitCandidateSet`,
    `Papers.arxiv_2302_02102.DeliveryInstance.alg1ZoneStopSequence`,
    `Papers.arxiv_2302_02102.completeStopSequence`.

## Formalization Notes

* **Unconstrained subtour cutsets in Eqs. (3f)–(3g) (`lines 203–204`)**: The compiled LaTeX
  applies subtour-elimination cutsets to all proper nonempty subsets `S ⊂ V`, including `{v_d}`
  and `{v₀}`. Taking `S = {v_d}` (`|V| ≥ 2`) or using `v₀ = v_d` (`|V| = 1`) renders the literal
  system unsatisfiable for every vertex set (`not_exists_literal_eq3_feasible`). Restricting Eq.
  (3f) to `v_d ∉ S` and Eq. (3g) to `v₀ ∉ S` (`IsIntraZonePathFeasible`) restores feasibility and
  exact correspondence with Hamiltonian directed paths (`literal_eq3_fin3_counterexample`).
* **Unfiltered candidate pairs in Algorithm 1 (`lines 222–224`)**: Solving `k²` Path-TSPs over
  all pairs in `M × N` fails on singleton zones (`|s_i| = 1`, where `|M × N| = 1 < k²` and
  `v₀ = v_d`) and whenever `M ∩ N ≠ ∅` (forced by Pigeonhole whenever `2 ≤ |s_i| < 2 min k |s_i|`,
  e.g. `2 ≤ |s_i| ≤ 5` for `k = 3`), because diagonal pairs `(v, v)` are Path-TSP infeasible.
  Filtering to `distinctEndpointPairs M N` (`v₀ ≠ v_d`) is nonempty whenever `2 ≤ |s_i|` and
  `2 ≤ k` (and also whenever `k = 1` with `M ≠ N`), while empty-pair/singleton zones fall back to
  `(I.zoneStopSet z).toList` (`[v]` for singletons).
-/

public section

namespace Papers.arxiv_2302_02102

open PaperLib

/-! ### Literal Eq. (3) Disproof and Repaired Intra-Zone Path-TSP -/

section IntraZonePathTSP

/-- Literal Path-TSP feasibility predicate from Eq. (3) (`lines 196–207`), using the unrestricted
Tour-TSP cutset inequalities `SatisfiesOutCutset` and `SatisfiesInCutset` for all proper nonempty
subsets `S ⊂ V`. -/
@[expose]
def IsLiteralEq3PathTSPFeasible {V R : Type*} [Fintype V] [DecidableEq V] [AddCommMonoid R]
    [One R] [LE R] (v₀ v_d : V) (x : Matrix V V R) : Prop :=
  Optimization.TravelingSalesman.SatisfiesPathDegree v₀ v_d x ∧
    Optimization.TravelingSalesman.SatisfiesOutCutset x ∧
    Optimization.TravelingSalesman.SatisfiesInCutset x ∧
    Optimization.TravelingSalesman.HasZeroDiagonal x ∧
    UnitCommitment.IsBinaryMatrix x

/-- Definitional equality for `IsLiteralEq3PathTSPFeasible`. -/
lemma isLiteralEq3PathTSPFeasible_def {V R : Type*} [Fintype V] [DecidableEq V] [AddCommMonoid R]
    [One R] [LE R] (v₀ v_d : V) (x : Matrix V V R) :
    IsLiteralEq3PathTSPFeasible v₀ v_d x =
      (Optimization.TravelingSalesman.SatisfiesPathDegree v₀ v_d x ∧
        Optimization.TravelingSalesman.SatisfiesOutCutset x ∧
        Optimization.TravelingSalesman.SatisfiesInCutset x ∧
        Optimization.TravelingSalesman.HasZeroDiagonal x ∧
        UnitCommitment.IsBinaryMatrix x) :=
  rfl

/-- Characterization of `IsLiteralEq3PathTSPFeasible`. -/
@[simp, grind =]
lemma isLiteralEq3PathTSPFeasible_iff {V R : Type*} [Fintype V] [DecidableEq V] [AddCommMonoid R]
    [One R] [LE R] {v₀ v_d : V} {x : Matrix V V R} :
    IsLiteralEq3PathTSPFeasible v₀ v_d x ↔
      Optimization.TravelingSalesman.SatisfiesPathDegree v₀ v_d x ∧
        Optimization.TravelingSalesman.SatisfiesOutCutset x ∧
        Optimization.TravelingSalesman.SatisfiesInCutset x ∧
        Optimization.TravelingSalesman.HasZeroDiagonal x ∧
        UnitCommitment.IsBinaryMatrix x :=
  Iff.rfl

/-- **Universal Infeasibility of Literal Eqs. (3f)–(3g)**: for every finite vertex type `V`, every
pair of endpoints `v₀, v_d : V`, and every linearly ordered commutative ring `R`, the literal Eq.
(3) Path-TSP constraints have no feasible solution. -/
theorem not_exists_literal_eq3_feasible {V R : Type*} [Fintype V] [DecidableEq V]
    [CommRing R] [LinearOrder R] [IsStrictOrderedRing R] (v₀ v_d : V) :
    ¬ ∃ x : Matrix V V R, IsLiteralEq3PathTSPFeasible v₀ v_d x := by
  rintro ⟨x, hx⟩
  by_cases hcard : Fintype.card V ≤ 1
  · have hsub : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp hcard
    exact Optimization.TravelingSalesman.not_satisfiesPathDegree_of_eq (hsub.elim v₀ v_d) x hx.1
  · have hcard2 : 2 ≤ Fintype.card V := by omega
    have hSne : ({v_d} : Finset V).Nonempty := Finset.singleton_nonempty v_d
    have hSuniv : ({v_d} : Finset V) ≠ Finset.univ := by
      intro hEq
      have hc : ({v_d} : Finset V).card = (Finset.univ : Finset V).card :=
        congrArg Finset.card hEq
      simp only [Finset.card_singleton, Finset.card_univ] at hc
      omega
    have hcut : (1 : R) ≤ ∑ i ∈ ({v_d} : Finset V), ∑ j ∈ ({v_d} : Finset V)ᶜ, x i j :=
      hx.2.1 {v_d} hSne hSuniv
    have hnonneg : ∀ i j : V, 0 ≤ x i j := fun i j ↦
      ((UnitCommitment.isUnitBoxMatrix_iff x).mp hx.2.2.2.2.isUnitBoxMatrix i j).1
    have hrow0 : ∀ j : V, x v_d j = 0 := hx.1.row_end_eq_zero hnonneg
    have hsum0 : (∑ i ∈ ({v_d} : Finset V), ∑ j ∈ ({v_d} : Finset V)ᶜ, x i j) = 0 := by
      simp [hrow0]
    rw [hsum0] at hcut
    exact not_le_of_gt (zero_lt_one : (0 : R) < 1) hcut

/-- Concrete `Fin 3` witness separating the literal Eq. (3) formulation from the repaired
endpoint-avoiding formulation: the Hamiltonian path `[0, 1, 2]` satisfies `IsPathILPFeasible 0 2`
and minimizes `tourCost fin3PathCostMatrix` (`= 2`), yet fails `IsLiteralEq3PathTSPFeasible 0 2`.
-/
theorem literal_eq3_fin3_counterexample :
    let x : Matrix (Fin 3) (Fin 3) ℝ :=
      Optimization.TravelingSalesman.pathToMatrix ([0, 1, 2] : List (Fin 3))
    Optimization.TravelingSalesman.IsPathILPFeasible (0 : Fin 3) 2 x ∧
      Optimization.TravelingSalesman.tourCost
          (Optimization.TravelingSalesman.fin3PathCostMatrix : Matrix (Fin 3) (Fin 3) ℝ) x = 2 ∧
      ¬ IsLiteralEq3PathTSPFeasible (0 : Fin 3) 2 x ∧
      (∑ i ∈ ({2} : Finset (Fin 3)), ∑ j ∈ ({2} : Finset (Fin 3))ᶜ, x i j = 0) ∧
      (∑ i ∈ ({0} : Finset (Fin 3))ᶜ, ∑ j ∈ ({0} : Finset (Fin 3)), x i j = 0) := by
  intro x
  refine ⟨Optimization.TravelingSalesman.isPathILPFeasible_fin3Path ℝ,
    (Optimization.TravelingSalesman.tourCost_fin3PathCostMatrix_fin3Path ℝ).1,
    fun hlit ↦ not_exists_literal_eq3_feasible (0 : Fin 3) 2 ⟨x, hlit⟩, ?_, ?_⟩
  · have hcompl : ({2} : Finset (Fin 3))ᶜ = {0, 1} := by decide
    rw [hcompl]
    simp [x, Optimization.TravelingSalesman.pathToMatrix_apply]
  · have hcompl : ({0} : Finset (Fin 3))ᶜ = {1, 2} := by decide
    rw [hcompl]
    simp [x, Optimization.TravelingSalesman.pathToMatrix_apply]

namespace DeliveryInstance

/-- Intra-zone stop travel-time matrix restricted to the subtype `↥(I.zoneStopSet z)` of stops
belonging to zone `z`. -/
@[expose]
def zoneTravelTimeMatrix (I : DeliveryInstance) (z : Fin I.numZones) :
    Matrix ↥(I.zoneStopSet z) ↥(I.zoneStopSet z) ℝ :=
  Matrix.of fun u v ↦ I.stopTravelTime u.1 v.1

/-- Definitional equality for `zoneTravelTimeMatrix`. -/
lemma zoneTravelTimeMatrix_def (I : DeliveryInstance) (z : Fin I.numZones) :
    I.zoneTravelTimeMatrix z =
      Matrix.of (fun u v : ↥(I.zoneStopSet z) ↦ I.stopTravelTime u.1 v.1) :=
  rfl

@[simp, grind =]
lemma zoneTravelTimeMatrix_apply (I : DeliveryInstance) (z : Fin I.numZones)
    (u v : ↥(I.zoneStopSet z)) :
    I.zoneTravelTimeMatrix z u v = I.stopTravelTime u.1 v.1 :=
  rfl

end DeliveryInstance

/-- Repaired intra-zone Path-TSP ILP feasibility on `↥(I.zoneStopSet z)` from `v₀` to `v_d`
(`IsPathILPFeasible v₀ v_d x`, restricting Eq. (3f) to `v_d ∉ S` and Eq. (3g) to `v₀ ∉ S`). -/
@[expose]
def IsIntraZonePathFeasible (I : DeliveryInstance) (z : Fin I.numZones)
    (v₀ v_d : ↥(I.zoneStopSet z))
    (x : Matrix ↥(I.zoneStopSet z) ↥(I.zoneStopSet z) ℝ) : Prop :=
  Optimization.TravelingSalesman.IsPathILPFeasible v₀ v_d x

/-- Definitional equality for `IsIntraZonePathFeasible`. -/
lemma isIntraZonePathFeasible_def (I : DeliveryInstance) (z : Fin I.numZones)
    (v₀ v_d : ↥(I.zoneStopSet z))
    (x : Matrix ↥(I.zoneStopSet z) ↥(I.zoneStopSet z) ℝ) :
    IsIntraZonePathFeasible I z v₀ v_d x =
      Optimization.TravelingSalesman.IsPathILPFeasible v₀ v_d x :=
  rfl

/-- Characterization of `IsIntraZonePathFeasible`. -/
@[simp, grind =]
lemma isIntraZonePathFeasible_iff (I : DeliveryInstance) (z : Fin I.numZones)
    {v₀ v_d : ↥(I.zoneStopSet z)}
    {x : Matrix ↥(I.zoneStopSet z) ↥(I.zoneStopSet z) ℝ} :
    IsIntraZonePathFeasible I z v₀ v_d x ↔
      Optimization.TravelingSalesman.IsPathILPFeasible v₀ v_d x :=
  Iff.of_eq (isIntraZonePathFeasible_def I z v₀ v_d x)

/-- Existence of an optimal intra-zone Hamiltonian directed path from `v₀` to `v_d` whenever
`v₀ ≠ v_d` in `↥(I.zoneStopSet z)`. -/
theorem exists_optimal_intraZonePath (I : DeliveryInstance) (z : Fin I.numZones)
    {v₀ v_d : ↥(I.zoneStopSet z)} (hne : v₀ ≠ v_d) :
    ∃ P : List ↥(I.zoneStopSet z),
      (⊤ : Digraph ↥(I.zoneStopSet z)).loopless.IsDirectedPathFromTo P v₀ v_d ∧
      P.length = (I.zoneStopSet z).card ∧
      IsIntraZonePathFeasible I z v₀ v_d (Optimization.TravelingSalesman.pathToMatrix P) ∧
      Optimization.TravelingSalesman.tourCost (I.zoneTravelTimeMatrix z)
          (Optimization.TravelingSalesman.pathToMatrix P) =
        Optimization.TravelingSalesman.pathListCost (I.zoneTravelTimeMatrix z) P ∧
      ∀ x : Matrix ↥(I.zoneStopSet z) ↥(I.zoneStopSet z) ℝ,
        IsIntraZonePathFeasible I z v₀ v_d x →
        Optimization.TravelingSalesman.pathListCost (I.zoneTravelTimeMatrix z) P ≤
          Optimization.TravelingSalesman.tourCost (I.zoneTravelTimeMatrix z) x := by
  have h := Optimization.TravelingSalesman.exists_optimal_directedPathFromTo hne
    (I.zoneTravelTimeMatrix z)
  rw [Fintype.card_coe] at h
  exact h

/-- Canonical optimal intra-zone Hamiltonian path from `v₀` to `v_d` (`v₀ ≠ v_d`). -/
noncomputable def optimalIntraZonePath (I : DeliveryInstance) (z : Fin I.numZones)
    {v₀ v_d : ↥(I.zoneStopSet z)} (hne : v₀ ≠ v_d) : List ↥(I.zoneStopSet z) :=
  (exists_optimal_intraZonePath I z hne).choose

/-- Specification of `optimalIntraZonePath`: spanning directed path, length
`(I.zoneStopSet z).card`, Path-ILP feasibility, exact cost formula, and global optimality. -/
theorem optimalIntraZonePath_spec (I : DeliveryInstance) (z : Fin I.numZones)
    {v₀ v_d : ↥(I.zoneStopSet z)} (hne : v₀ ≠ v_d) :
    let P := optimalIntraZonePath I z hne
    (⊤ : Digraph ↥(I.zoneStopSet z)).loopless.IsDirectedPathFromTo P v₀ v_d ∧
      P.length = (I.zoneStopSet z).card ∧
      IsIntraZonePathFeasible I z v₀ v_d (Optimization.TravelingSalesman.pathToMatrix P) ∧
      Optimization.TravelingSalesman.tourCost (I.zoneTravelTimeMatrix z)
          (Optimization.TravelingSalesman.pathToMatrix P) =
        Optimization.TravelingSalesman.pathListCost (I.zoneTravelTimeMatrix z) P ∧
      ∀ x : Matrix ↥(I.zoneStopSet z) ↥(I.zoneStopSet z) ℝ,
        IsIntraZonePathFeasible I z v₀ v_d x →
        Optimization.TravelingSalesman.pathListCost (I.zoneTravelTimeMatrix z) P ≤
          Optimization.TravelingSalesman.tourCost (I.zoneTravelTimeMatrix z) x :=
  (exists_optimal_intraZonePath I z hne).choose_spec

/-- Every stop in `I.zoneStopSet z` appears in `optimalIntraZonePath I z hne`. -/
lemma mem_optimalIntraZonePath (I : DeliveryInstance) (z : Fin I.numZones)
    {v₀ v_d : ↥(I.zoneStopSet z)} (hne : v₀ ≠ v_d) (u : ↥(I.zoneStopSet z)) :
    u ∈ optimalIntraZonePath I z hne := by
  have hspec := optimalIntraZonePath_spec I z hne
  have huniv : (optimalIntraZonePath I z hne).toFinset = Finset.univ := by
    apply Finset.eq_univ_of_card
    rw [List.toFinset_card_of_nodup hspec.1.isDirectedPath.nodup, hspec.2.1, Fintype.card_coe]
  exact List.mem_toFinset.mp (huniv ▸ Finset.mem_univ u)

end IntraZonePathTSP

/-! ### Algorithm 1 Candidate Sets and Endpoint-Overlap Analysis -/

section Algorithm1Candidates

/-- Paper default candidate-endpoint count `k = 3` from Section 3.2 (`line 211`). -/
@[expose]
def paperDefaultK : ℕ := 3

/-- Previous zone-level vertex `s_{i-1}` in the anchored zone cycle `(0, s_1, ..., s_n)` (`0` when
`i = 0`, otherwise `zoneSeq[i - 1].succ`). -/
@[expose]
def prevLocation {n : ℕ} (zoneSeq : List (Fin n)) (i : Fin zoneSeq.length) : Fin (n + 1) :=
  if h : i.1 = 0 then 0 else (zoneSeq[i.1 - 1]'(by omega)).succ

/-- Next zone-level vertex `s_{i+1}` in the anchored zone cycle `(0, s_1, ..., s_n)` (`0` when
`i` is the last zone, closing back to `INIT`, otherwise `zoneSeq[i + 1].succ`). -/
@[expose]
def nextLocation {n : ℕ} (zoneSeq : List (Fin n)) (i : Fin zoneSeq.length) : Fin (n + 1) :=
  if h : i.1 + 1 < zoneSeq.length then (zoneSeq[i.1 + 1]'h).succ else 0

@[simp]
lemma prevLocation_zero {n : ℕ} (zoneSeq : List (Fin n)) (h : 0 < zoneSeq.length) :
    prevLocation zoneSeq ⟨0, h⟩ = 0 := by
  simp [prevLocation]

lemma prevLocation_succ {n : ℕ} (zoneSeq : List (Fin n)) {j : ℕ}
    (hj : j + 1 < zoneSeq.length) :
    prevLocation zoneSeq ⟨j + 1, hj⟩ = (zoneSeq[j]'(by omega)).succ := by
  simp [prevLocation]

lemma nextLocation_lt {n : ℕ} (zoneSeq : List (Fin n)) (i : Fin zoneSeq.length)
    (hi : i.1 + 1 < zoneSeq.length) :
    nextLocation zoneSeq i = (zoneSeq[i.1 + 1]'hi).succ := by
  simp [nextLocation, hi]

lemma nextLocation_last {n : ℕ} (zoneSeq : List (Fin n)) (h : 0 < zoneSeq.length) :
    nextLocation zoneSeq ⟨zoneSeq.length - 1, by omega⟩ = 0 := by
  have hnot : ¬ (zoneSeq.length - 1 + 1 < zoneSeq.length) := by omega
  simp [nextLocation, hnot]

namespace DeliveryInstance

/-- Average travel time from all stops in `I.locationStopSet u` to candidate stop `v`. -/
@[expose]
noncomputable def avgTravelTimeFromLoc (I : DeliveryInstance) (u : Fin (I.numZones + 1))
    (v : Fin (I.numStops + 1)) : ℝ :=
  I.avgPairTravelTime (I.locationStopSet u) {v}

lemma avgTravelTimeFromLoc_def (I : DeliveryInstance) (u : Fin (I.numZones + 1))
    (v : Fin (I.numStops + 1)) :
    I.avgTravelTimeFromLoc u v = I.avgPairTravelTime (I.locationStopSet u) {v} :=
  rfl

/-- Explicit sum-over-zone formula for `avgTravelTimeFromLoc`. -/
lemma avgTravelTimeFromLoc_eq (I : DeliveryInstance) (u : Fin (I.numZones + 1))
    (v : Fin (I.numStops + 1)) :
    I.avgTravelTimeFromLoc u v =
      (∑ a ∈ I.locationStopSet u, I.stopTravelTime a v) / ((I.locationStopSet u).card : ℝ) := by
  simp [avgTravelTimeFromLoc_def I, avgPairTravelTime_def I]

/-- Average travel time from candidate stop `v` to all stops in `I.locationStopSet u`. -/
@[expose]
noncomputable def avgTravelTimeToLoc (I : DeliveryInstance) (v : Fin (I.numStops + 1))
    (u : Fin (I.numZones + 1)) : ℝ :=
  I.avgPairTravelTime {v} (I.locationStopSet u)

lemma avgTravelTimeToLoc_def (I : DeliveryInstance) (v : Fin (I.numStops + 1))
    (u : Fin (I.numZones + 1)) :
    I.avgTravelTimeToLoc v u = I.avgPairTravelTime {v} (I.locationStopSet u) :=
  rfl

/-- Explicit sum-over-zone formula for `avgTravelTimeToLoc`. -/
lemma avgTravelTimeToLoc_eq (I : DeliveryInstance) (v : Fin (I.numStops + 1))
    (u : Fin (I.numZones + 1)) :
    I.avgTravelTimeToLoc v u =
      (∑ b ∈ I.locationStopSet u, I.stopTravelTime v b) / ((I.locationStopSet u).card : ℝ) := by
  simp [avgTravelTimeToLoc_def I, avgPairTravelTime_def I]

/-- Under symmetric stop travel times, `avgTravelTimeFromLoc` and `avgTravelTimeToLoc` agree. -/
lemma avgTravelTimeFromLoc_eq_toLoc_of_symm (I : DeliveryInstance)
    (hsymm : ∀ a b, I.stopTravelTime a b = I.stopTravelTime b a)
    (u : Fin (I.numZones + 1)) (v : Fin (I.numStops + 1)) :
    I.avgTravelTimeFromLoc u v = I.avgTravelTimeToLoc v u := by
  rw [avgTravelTimeFromLoc_eq I, avgTravelTimeToLoc_eq I]
  simp only [hsymm]

/-- Candidate entry-stop finset `M ⊆ I.zoneStopSet z` of size `min k (I.zoneStopSet z).card`,
selecting the `k` stops in zone `z` nearest to previous location `prevLoc` (`line 222`). -/
@[expose]
noncomputable def entryCandidateSet (I : DeliveryInstance) (z : Fin I.numZones)
    (prevLoc : Fin (I.numZones + 1)) (k : ℕ) : Finset (Fin (I.numStops + 1)) :=
  kSmallestFinset (I.zoneStopSet z) (I.avgTravelTimeFromLoc prevLoc) k

lemma entryCandidateSet_def (I : DeliveryInstance) (z : Fin I.numZones)
    (prevLoc : Fin (I.numZones + 1)) (k : ℕ) :
    I.entryCandidateSet z prevLoc k =
      kSmallestFinset (I.zoneStopSet z) (I.avgTravelTimeFromLoc prevLoc) k :=
  rfl

lemma entryCandidateSet_subset (I : DeliveryInstance) (z : Fin I.numZones)
    (prevLoc : Fin (I.numZones + 1)) (k : ℕ) :
    I.entryCandidateSet z prevLoc k ⊆ I.zoneStopSet z :=
  kSmallestFinset_subset (I.zoneStopSet z) _ _

lemma card_entryCandidateSet (I : DeliveryInstance) (z : Fin I.numZones)
    (prevLoc : Fin (I.numZones + 1)) (k : ℕ) :
    (I.entryCandidateSet z prevLoc k).card = min k (I.zoneStopSet z).card :=
  card_kSmallestFinset (I.zoneStopSet z) _ _

lemma isKSmallestSubset_entryCandidateSet (I : DeliveryInstance) (z : Fin I.numZones)
    (prevLoc : Fin (I.numZones + 1)) (k : ℕ) :
    IsKSmallestSubset (I.zoneStopSet z) (I.avgTravelTimeFromLoc prevLoc) k
      (I.entryCandidateSet z prevLoc k) :=
  isKSmallestSubset_kSmallestFinset (I.zoneStopSet z) _ _

/-- Candidate exit-stop finset `N ⊆ I.zoneStopSet z` of size `min k (I.zoneStopSet z).card`,
selecting the `k` stops in zone `z` nearest to next location `nextLoc` (`line 223`). -/
@[expose]
noncomputable def exitCandidateSet (I : DeliveryInstance) (z : Fin I.numZones)
    (nextLoc : Fin (I.numZones + 1)) (k : ℕ) : Finset (Fin (I.numStops + 1)) :=
  kSmallestFinset (I.zoneStopSet z) (fun v ↦ I.avgTravelTimeToLoc v nextLoc) k

lemma exitCandidateSet_def (I : DeliveryInstance) (z : Fin I.numZones)
    (nextLoc : Fin (I.numZones + 1)) (k : ℕ) :
    I.exitCandidateSet z nextLoc k =
      kSmallestFinset (I.zoneStopSet z) (fun v ↦ I.avgTravelTimeToLoc v nextLoc) k :=
  rfl

lemma exitCandidateSet_subset (I : DeliveryInstance) (z : Fin I.numZones)
    (nextLoc : Fin (I.numZones + 1)) (k : ℕ) :
    I.exitCandidateSet z nextLoc k ⊆ I.zoneStopSet z :=
  kSmallestFinset_subset (I.zoneStopSet z) _ _

lemma card_exitCandidateSet (I : DeliveryInstance) (z : Fin I.numZones)
    (nextLoc : Fin (I.numZones + 1)) (k : ℕ) :
    (I.exitCandidateSet z nextLoc k).card = min k (I.zoneStopSet z).card :=
  card_kSmallestFinset (I.zoneStopSet z) _ _

lemma isKSmallestSubset_exitCandidateSet (I : DeliveryInstance) (z : Fin I.numZones)
    (nextLoc : Fin (I.numZones + 1)) (k : ℕ) :
    IsKSmallestSubset (I.zoneStopSet z) (fun v ↦ I.avgTravelTimeToLoc v nextLoc) k
      (I.exitCandidateSet z nextLoc k) :=
  isKSmallestSubset_kSmallestFinset (I.zoneStopSet z) _ _

end DeliveryInstance

/-- Off-diagonal candidate endpoint pairs `(v₀, v_d) ∈ M × N` with `v₀ ≠ v_d`. -/
@[expose]
def distinctEndpointPairs {α : Type*} [DecidableEq α] (M N : Finset α) : Finset (α × α) :=
  (M ×ˢ N).filter fun p ↦ p.1 ≠ p.2

lemma distinctEndpointPairs_def {α : Type*} [DecidableEq α] (M N : Finset α) :
    distinctEndpointPairs M N = (M ×ˢ N).filter (fun p ↦ p.1 ≠ p.2) :=
  rfl

@[simp, grind =]
lemma mem_distinctEndpointPairs_iff {α : Type*} [DecidableEq α] (M N : Finset α) (p : α × α) :
    p ∈ distinctEndpointPairs M N ↔ p.1 ∈ M ∧ p.2 ∈ N ∧ p.1 ≠ p.2 := by
  simp [distinctEndpointPairs_def, and_assoc]

/-- **Singleton-Zone Failure of Unfiltered Algorithm 1**: whenever zone `z` contains a single stop
(`I.zoneStopSet z = {v}`) and `1 ≤ k`, both candidate sets collapse to `{v}`, `M ×ˢ N` has
cardinality `1` (`< k^2` whenever `2 ≤ k`), and every pair `(v₀, v_d) ∈ M ×ˢ N` has `v₀ = v_d`
so intra-zone Path-TSP is infeasible. -/
theorem alg1_singleton_failure (I : DeliveryInstance) (z : Fin I.numZones)
    (prevLoc nextLoc : Fin (I.numZones + 1)) {k : ℕ} (hk : 1 ≤ k)
    {v : Fin (I.numStops + 1)} (hsingle : I.zoneStopSet z = {v}) :
    let M := I.entryCandidateSet z prevLoc k
    let N := I.exitCandidateSet z nextLoc k
    M = {v} ∧ N = {v} ∧ (M ×ˢ N).card = 1 ∧
      ∀ p ∈ M ×ˢ N, ∀ hp₁ : p.1 ∈ I.zoneStopSet z, ∀ hp₂ : p.2 ∈ I.zoneStopSet z,
        ∀ x : Matrix ↥(I.zoneStopSet z) ↥(I.zoneStopSet z) ℝ,
          ¬ IsIntraZonePathFeasible I z ⟨p.1, hp₁⟩ ⟨p.2, hp₂⟩ x := by
  intro M N
  have hcard : (I.zoneStopSet z).card = 1 := by simp [hsingle]
  have hMsub : M ⊆ {v} := hsingle ▸ I.entryCandidateSet_subset z prevLoc k
  have hNsub : N ⊆ {v} := hsingle ▸ I.exitCandidateSet_subset z nextLoc k
  have hMcard : M.card = 1 := by
    rw [DeliveryInstance.card_entryCandidateSet, hcard]; omega
  have hNcard : N.card = 1 := by
    rw [DeliveryInstance.card_exitCandidateSet, hcard]; omega
  have hMeq : M = {v} := by
    obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hMcard
    have hav : a = v := Finset.mem_singleton.mp (hMsub (ha ▸ Finset.mem_singleton_self a))
    exact ha.trans (by subst hav; rfl)
  have hNeq : N = {v} := by
    obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hNcard
    have hav : a = v := Finset.mem_singleton.mp (hNsub (ha ▸ Finset.mem_singleton_self a))
    exact ha.trans (by subst hav; rfl)
  refine ⟨hMeq, hNeq, ?_, ?_⟩
  · simp [hMeq, hNeq]
  · intro p hp hp₁ hp₂ x hfeas
    rw [Finset.mem_product, hMeq, hNeq, Finset.mem_singleton, Finset.mem_singleton] at hp
    have heq : (⟨p.1, hp₁⟩ : ↥(I.zoneStopSet z)) = ⟨p.2, hp₂⟩ :=
      Subtype.ext (hp.1.trans hp.2.symm)
    exact Optimization.TravelingSalesman.not_isPathILPFeasible_of_eq heq x hfeas

/-- **Pigeonhole Candidate Overlap in Unfiltered Algorithm 1**: whenever
`(I.zoneStopSet z).card < 2 * min k (I.zoneStopSet z).card` (in particular, for `k = 3`, whenever
`2 ≤ (I.zoneStopSet z).card ≤ 5`), `M` and `N` overlap and contain a diagonal pair `(v, v) ∈ M ×ˢ N`
for which Path-TSP is infeasible. -/
theorem alg1_pigeonhole_overlap (I : DeliveryInstance) (z : Fin I.numZones)
    (prevLoc nextLoc : Fin (I.numZones + 1)) (k : ℕ)
    (hlt : (I.zoneStopSet z).card < 2 * min k (I.zoneStopSet z).card) :
    let M := I.entryCandidateSet z prevLoc k
    let N := I.exitCandidateSet z nextLoc k
    (M ∩ N).Nonempty ∧
      ∃ v ∈ M, v ∈ N ∧ ∃ hv : v ∈ I.zoneStopSet z,
        ∀ x : Matrix ↥(I.zoneStopSet z) ↥(I.zoneStopSet z) ℝ,
          ¬ IsIntraZonePathFeasible I z ⟨v, hv⟩ ⟨v, hv⟩ x := by
  intro M N
  have hMcard : M.card = min k (I.zoneStopSet z).card := I.card_entryCandidateSet z prevLoc k
  have hNcard : N.card = min k (I.zoneStopSet z).card := I.card_exitCandidateSet z nextLoc k
  have hUsub : M ∪ N ⊆ I.zoneStopSet z :=
    Finset.union_subset (I.entryCandidateSet_subset z prevLoc k)
      (I.exitCandidateSet_subset z nextLoc k)
  have hUcard : (M ∪ N).card ≤ (I.zoneStopSet z).card := Finset.card_le_card hUsub
  have hIU := Finset.card_inter_add_card_union M N
  have hIpos : 0 < (M ∩ N).card := by omega
  obtain ⟨v, hv⟩ := Finset.card_pos.mp hIpos
  have hv' := Finset.mem_inter.mp hv
  have hvZ : v ∈ I.zoneStopSet z := I.entryCandidateSet_subset z prevLoc k hv'.1
  refine ⟨⟨v, hv⟩, v, hv'.1, hv'.2, hvZ, fun x hx ↦ ?_⟩
  exact Optimization.TravelingSalesman.not_isPathILPFeasible_of_eq rfl x hx

/-- Whenever zone `z` has at least `2` stops and `2 ≤ k`, the filtered off-diagonal pair set
`distinctEndpointPairs M N` is guaranteed nonempty. -/
theorem alg1_distinctEndpointPairs_nonempty (I : DeliveryInstance) (z : Fin I.numZones)
    (prevLoc nextLoc : Fin (I.numZones + 1)) {k : ℕ} (hk : 2 ≤ k)
    (hcard : 2 ≤ (I.zoneStopSet z).card) :
    (distinctEndpointPairs (I.entryCandidateSet z prevLoc k)
      (I.exitCandidateSet z nextLoc k)).Nonempty := by
  set M := I.entryCandidateSet z prevLoc k
  set N := I.exitCandidateSet z nextLoc k
  have hM2 : 2 ≤ M.card := by rw [DeliveryInstance.card_entryCandidateSet]; omega
  have hN2 : 2 ≤ N.card := by rw [DeliveryInstance.card_exitCandidateSet]; omega
  obtain ⟨u, hu⟩ := Finset.card_pos.mp (by omega : 0 < M.card)
  have hN_erase_pos : 0 < (N.erase u).card := by
    have := Finset.pred_card_le_card_erase (s := N) (a := u)
    omega
  obtain ⟨w, hw⟩ := Finset.card_pos.mp hN_erase_pos
  rw [Finset.mem_erase] at hw
  exact ⟨(u, w), (mem_distinctEndpointPairs_iff M N (u, w)).mpr ⟨hu, hw.2, hw.1.symm⟩⟩

end Algorithm1Candidates

/-! ### Algorithm 1 Intra-Zone Selection, Complete Sequence, and Zone Recovery -/

section CompleteSequence

namespace DeliveryInstance

/-- Intra-zone path travel-time objective for candidate pair `p = (v₀, v_d)` in zone `z` when
`v₀, v_d ∈ I.zoneStopSet z` and `v₀ ≠ v_d` (defaulting to `0` off-domain). -/
noncomputable def alg1CandidatePathCost (I : DeliveryInstance) (z : Fin I.numZones)
    (p : Fin (I.numStops + 1) × Fin (I.numStops + 1)) : ℝ :=
  if h : p.1 ∈ I.zoneStopSet z ∧ p.2 ∈ I.zoneStopSet z ∧ p.1 ≠ p.2 then
    Optimization.TravelingSalesman.pathListCost (I.zoneTravelTimeMatrix z)
      (optimalIntraZonePath I z (v₀ := ⟨p.1, h.1⟩) (v_d := ⟨p.2, h.2.1⟩)
        (Subtype.coe_ne_coe.mp h.2.2))
  else 0

/-- Optimal intra-zone stop sequence (`line 225` of Algorithm 1) for zone `z` given adjacent
locations `prevLoc`, `nextLoc`, and candidate parameter `k`: minimizes optimal Path-TSP travel time
over all off-diagonal pairs in `distinctEndpointPairs M N` whenever `distinctEndpointPairs M N` is
nonempty (in particular whenever `2 ≤ (I.zoneStopSet z).card` and `2 ≤ k`, as well as `k = 1`
when `M ≠ N`), and otherwise falls back to `(I.zoneStopSet z).toList` (`[v]` for singletons). -/
noncomputable def alg1ZoneStopSequence (I : DeliveryInstance) (z : Fin I.numZones)
    (prevLoc nextLoc : Fin (I.numZones + 1)) (k : ℕ) : List (Fin (I.numStops + 1)) :=
  let M := I.entryCandidateSet z prevLoc k
  let N := I.exitCandidateSet z nextLoc k
  let pairs := distinctEndpointPairs M N
  if hne : pairs.Nonempty then
    let pStar := (pairs.exists_min_image (I.alg1CandidatePathCost z) hne).choose
    have hpStar : pStar ∈ pairs :=
      (pairs.exists_min_image (I.alg1CandidatePathCost z) hne).choose_spec.1
    have hpM : pStar.1 ∈ M := ((mem_distinctEndpointPairs_iff M N pStar).mp hpStar).1
    have hpN : pStar.2 ∈ N := ((mem_distinctEndpointPairs_iff M N pStar).mp hpStar).2.1
    have hpNe : pStar.1 ≠ pStar.2 := ((mem_distinctEndpointPairs_iff M N pStar).mp hpStar).2.2
    have hv₀ : pStar.1 ∈ I.zoneStopSet z := I.entryCandidateSet_subset z prevLoc k hpM
    have hv_d : pStar.2 ∈ I.zoneStopSet z := I.exitCandidateSet_subset z nextLoc k hpN
    (optimalIntraZonePath I z (v₀ := ⟨pStar.1, hv₀⟩) (v_d := ⟨pStar.2, hv_d⟩)
      (Subtype.coe_ne_coe.mp hpNe)).map Subtype.val
  else (I.zoneStopSet z).toList

/-- Singleton characterization of `alg1ZoneStopSequence`: if `I.zoneStopSet z = {v}`,
`alg1ZoneStopSequence` returns `[v]`. -/
lemma alg1ZoneStopSequence_singleton (I : DeliveryInstance) (z : Fin I.numZones)
    (prevLoc nextLoc : Fin (I.numZones + 1)) (k : ℕ) {v : Fin (I.numStops + 1)}
    (hsing : I.zoneStopSet z = {v}) :
    I.alg1ZoneStopSequence z prevLoc nextLoc k = [v] := by
  have hnot : ¬ (distinctEndpointPairs (I.entryCandidateSet z prevLoc k)
      (I.exitCandidateSet z nextLoc k)).Nonempty := by
    rintro ⟨p, hp⟩
    rw [mem_distinctEndpointPairs_iff] at hp
    have hp1 : p.1 = v := Finset.mem_singleton.mp
      (hsing ▸ I.entryCandidateSet_subset z prevLoc k hp.1)
    have hp2 : p.2 = v := Finset.mem_singleton.mp
      (hsing ▸ I.exitCandidateSet_subset z nextLoc k hp.2.1)
    exact hp.2.2 (hp1.trans hp2.symm)
  simp [alg1ZoneStopSequence, hnot, hsing]

/-- `alg1ZoneStopSequence` always has no duplicate stops. -/
lemma alg1ZoneStopSequence_nodup (I : DeliveryInstance) (z : Fin I.numZones)
    (prevLoc nextLoc : Fin (I.numZones + 1)) (k : ℕ) :
    (I.alg1ZoneStopSequence z prevLoc nextLoc k).Nodup := by
  rw [alg1ZoneStopSequence]
  split_ifs with h
  · exact ((optimalIntraZonePath_spec I z _).1.isDirectedPath.nodup).map Subtype.val_injective
  · exact (I.zoneStopSet z).nodup_toList

/-- Membership characterization of `alg1ZoneStopSequence`: it visits precisely `I.zoneStopSet z`. -/
@[simp, grind =]
lemma mem_alg1ZoneStopSequence_iff (I : DeliveryInstance) (z : Fin I.numZones)
    (prevLoc nextLoc : Fin (I.numZones + 1)) (k : ℕ) (v : Fin (I.numStops + 1)) :
    v ∈ I.alg1ZoneStopSequence z prevLoc nextLoc k ↔ v ∈ I.zoneStopSet z := by
  rw [alg1ZoneStopSequence]
  split_ifs with h
  · simp only [List.mem_map]
    constructor
    · rintro ⟨u, _, rfl⟩
      exact u.2
    · intro hv
      exact ⟨⟨v, hv⟩, mem_optimalIntraZonePath I z _ ⟨v, hv⟩, rfl⟩
  · exact Finset.mem_toList

/-- Length of `alg1ZoneStopSequence` equals `(I.zoneStopSet z).card`. -/
@[simp]
lemma alg1ZoneStopSequence_length (I : DeliveryInstance) (z : Fin I.numZones)
    (prevLoc nextLoc : Fin (I.numZones + 1)) (k : ℕ) :
    (I.alg1ZoneStopSequence z prevLoc nextLoc k).length = (I.zoneStopSet z).card := by
  rw [alg1ZoneStopSequence]
  split_ifs with h
  · rw [List.length_map, (optimalIntraZonePath_spec I z _).2.1]
  · exact Finset.length_toList _

/-- **Optimality of Algorithm 1 intra-zone selection** whenever `distinctEndpointPairs M N` is
nonempty (covering both `2 ≤ k, 2 ≤ |s_i|` and `k = 1` with distinct endpoints `M ≠ N`):
`I.alg1ZoneStopSequence z prevLoc nextLoc k` is the `Subtype.val`-projection of a spanning
intra-zone directed path `PStar` from `v₀Star ∈ entryCandidateSet` to `v_dStar ∈ exitCandidateSet`
(`v₀Star ≠ v_dStar`) whose path travel time is at most the `tourCost` of every `(v₀, v_d)`
Path-ILP feasible matrix across all distinct endpoint pairs `(v₀, v_d) ∈ M × N`. -/
theorem alg1ZoneStopSequence_optimal_of_nonempty (I : DeliveryInstance) (z : Fin I.numZones)
    (prevLoc nextLoc : Fin (I.numZones + 1)) (k : ℕ)
    (hne_pairs : (distinctEndpointPairs (I.entryCandidateSet z prevLoc k)
      (I.exitCandidateSet z nextLoc k)).Nonempty) :
    ∃ (v₀Star v_dStar : ↥(I.zoneStopSet z)) (hne : v₀Star ≠ v_dStar),
      v₀Star.1 ∈ I.entryCandidateSet z prevLoc k ∧
      v_dStar.1 ∈ I.exitCandidateSet z nextLoc k ∧
      I.alg1ZoneStopSequence z prevLoc nextLoc k = (optimalIntraZonePath I z hne).map Subtype.val ∧
      ∀ (v₀ v_d : ↥(I.zoneStopSet z)),
        v₀.1 ∈ I.entryCandidateSet z prevLoc k →
        v_d.1 ∈ I.exitCandidateSet z nextLoc k →
        v₀ ≠ v_d →
        ∀ x : Matrix ↥(I.zoneStopSet z) ↥(I.zoneStopSet z) ℝ,
          IsIntraZonePathFeasible I z v₀ v_d x →
          Optimization.TravelingSalesman.pathListCost (I.zoneTravelTimeMatrix z)
              (optimalIntraZonePath I z hne) ≤
            Optimization.TravelingSalesman.tourCost (I.zoneTravelTimeMatrix z) x := by
  let M := I.entryCandidateSet z prevLoc k
  let N := I.exitCandidateSet z nextLoc k
  let pairs := distinctEndpointPairs M N
  let pStar := (pairs.exists_min_image (I.alg1CandidatePathCost z) hne_pairs).choose
  have hpStar_spec := (pairs.exists_min_image (I.alg1CandidatePathCost z) hne_pairs).choose_spec
  have hpStar_mem : pStar ∈ pairs := hpStar_spec.1
  have hpM : pStar.1 ∈ M := ((mem_distinctEndpointPairs_iff M N pStar).mp hpStar_mem).1
  have hpN : pStar.2 ∈ N := ((mem_distinctEndpointPairs_iff M N pStar).mp hpStar_mem).2.1
  have hpNe : pStar.1 ≠ pStar.2 := ((mem_distinctEndpointPairs_iff M N pStar).mp hpStar_mem).2.2
  have hv₀ : pStar.1 ∈ I.zoneStopSet z := I.entryCandidateSet_subset z prevLoc k hpM
  have hv_d : pStar.2 ∈ I.zoneStopSet z := I.exitCandidateSet_subset z nextLoc k hpN
  let v₀Star : ↥(I.zoneStopSet z) := ⟨pStar.1, hv₀⟩
  let v_dStar : ↥(I.zoneStopSet z) := ⟨pStar.2, hv_d⟩
  have hneStar : v₀Star ≠ v_dStar := Subtype.coe_ne_coe.mp hpNe
  have hseq : I.alg1ZoneStopSequence z prevLoc nextLoc k =
      (optimalIntraZonePath I z hneStar).map Subtype.val := by
    simp only [alg1ZoneStopSequence, hne_pairs, ↓reduceDIte]
  refine ⟨v₀Star, v_dStar, hneStar, hpM, hpN, hseq, ?_⟩
  intro v₀ v_d hv₀M hv_dN hne_sub x hx
  have hmem_pair : (v₀.1, v_d.1) ∈ pairs :=
    (mem_distinctEndpointPairs_iff M N (v₀.1, v_d.1)).mpr
      ⟨hv₀M, hv_dN, fun hEq ↦ hne_sub (Subtype.ext hEq)⟩
  have hmin := hpStar_spec.2 (v₀.1, v_d.1) hmem_pair
  have hc_star : I.alg1CandidatePathCost z pStar =
      Optimization.TravelingSalesman.pathListCost (I.zoneTravelTimeMatrix z)
        (optimalIntraZonePath I z hneStar) := by
    simp [alg1CandidatePathCost, hv₀, hv_d, hpNe, v₀Star, v_dStar]
  have hc_other : I.alg1CandidatePathCost z (v₀.1, v_d.1) =
      Optimization.TravelingSalesman.pathListCost (I.zoneTravelTimeMatrix z)
        (optimalIntraZonePath I z hne_sub) := by
    have hcoe_ne : v₀.1 ≠ v_d.1 := fun hEq ↦ hne_sub (Subtype.ext hEq)
    simp [alg1CandidatePathCost, v₀.2, v_d.2, hcoe_ne]
  have hopt_other := (optimalIntraZonePath_spec I z hne_sub).2.2.2.2 x hx
  rw [hc_star, hc_other] at hmin
  exact hmin.trans hopt_other

/-- **Optimality of Algorithm 1 intra-zone selection**: when `2 ≤ (I.zoneStopSet z).card` and
`2 ≤ k`, `I.alg1ZoneStopSequence z prevLoc nextLoc k` is the `Subtype.val`-projection of a spanning
intra-zone directed path `PStar` from `v₀Star ∈ entryCandidateSet` to `v_dStar ∈ exitCandidateSet`
(`v₀Star ≠ v_dStar`) whose path travel time is at most the `tourCost` of every `(v₀, v_d)`
Path-ILP feasible matrix across all distinct endpoint pairs `(v₀, v_d) ∈ M × N`. -/
theorem alg1ZoneStopSequence_optimal (I : DeliveryInstance) (z : Fin I.numZones)
    (prevLoc nextLoc : Fin (I.numZones + 1)) {k : ℕ} (hk : 2 ≤ k)
    (hcard : 2 ≤ (I.zoneStopSet z).card) :
    ∃ (v₀Star v_dStar : ↥(I.zoneStopSet z)) (hne : v₀Star ≠ v_dStar),
      v₀Star.1 ∈ I.entryCandidateSet z prevLoc k ∧
      v_dStar.1 ∈ I.exitCandidateSet z nextLoc k ∧
      I.alg1ZoneStopSequence z prevLoc nextLoc k = (optimalIntraZonePath I z hne).map Subtype.val ∧
      ∀ (v₀ v_d : ↥(I.zoneStopSet z)),
        v₀.1 ∈ I.entryCandidateSet z prevLoc k →
        v_d.1 ∈ I.exitCandidateSet z nextLoc k →
        v₀ ≠ v_d →
        ∀ x : Matrix ↥(I.zoneStopSet z) ↥(I.zoneStopSet z) ℝ,
          IsIntraZonePathFeasible I z v₀ v_d x →
          Optimization.TravelingSalesman.pathListCost (I.zoneTravelTimeMatrix z)
              (optimalIntraZonePath I z hne) ≤
            Optimization.TravelingSalesman.tourCost (I.zoneTravelTimeMatrix z) x :=
  I.alg1ZoneStopSequence_optimal_of_nonempty z prevLoc nextLoc k
    (alg1_distinctEndpointPairs_nonempty I z prevLoc nextLoc hk hcard)

end DeliveryInstance

/-- **Algorithm 1 (`CompletePathGeneration`, lines 217–229)**: given a zone sequence `zoneSeq` and
parameter `k`, starts from depot `0` and concatenates the optimal intra-zone stop sequence for
each consecutive zone `s_i` relative to its neighbors `s_{i-1}` and `s_{i+1}`. -/
@[expose]
noncomputable def completeStopSequence (I : DeliveryInstance) (zoneSeq : List (Fin I.numZones))
    (k : ℕ) : List (Fin (I.numStops + 1)) :=
  0 :: (List.finRange zoneSeq.length).flatMap fun i ↦
    I.alg1ZoneStopSequence zoneSeq[i] (prevLocation zoneSeq i) (nextLocation zoneSeq i) k

lemma completeStopSequence_def (I : DeliveryInstance) (zoneSeq : List (Fin I.numZones))
    (k : ℕ) :
    completeStopSequence I zoneSeq k =
      0 :: (List.finRange zoneSeq.length).flatMap (fun i ↦
        I.alg1ZoneStopSequence zoneSeq[i] (prevLocation zoneSeq i) (nextLocation zoneSeq i) k) :=
  rfl

@[simp]
lemma completeStopSequence_head? (I : DeliveryInstance) (zoneSeq : List (Fin I.numZones))
    (k : ℕ) :
    (completeStopSequence I zoneSeq k).head? = some 0 :=
  rfl

lemma completeStopSequence_ne_nil (I : DeliveryInstance) (zoneSeq : List (Fin I.numZones))
    (k : ℕ) :
    completeStopSequence I zoneSeq k ≠ [] := by
  rw [completeStopSequence_def I]
  exact List.cons_ne_nil _ _

lemma zero_notMem_completeStopSequence_tail (I : DeliveryInstance)
    (zoneSeq : List (Fin I.numZones)) (k : ℕ) :
    (0 : Fin (I.numStops + 1)) ∉ (completeStopSequence I zoneSeq k).tail := by
  simp only [completeStopSequence_def, List.tail_cons, List.mem_flatMap, List.mem_finRange,
    true_and, DeliveryInstance.mem_alg1ZoneStopSequence_iff, not_exists]
  intro i
  exact I.zero_notMem_zoneStopSet zoneSeq[i]

/-- Whenever `zoneSeq` has no duplicate zones, `completeStopSequence I zoneSeq k` has no duplicate
stops. -/
theorem completeStopSequence_nodup (I : DeliveryInstance) {zoneSeq : List (Fin I.numZones)}
    (hnd : zoneSeq.Nodup) (k : ℕ) :
    (completeStopSequence I zoneSeq k).Nodup := by
  rw [completeStopSequence_def, List.nodup_cons]
  refine ⟨?_, ?_⟩
  · simp
  · rw [List.nodup_flatMap]
    refine ⟨fun i _ ↦ I.alg1ZoneStopSequence_nodup _ _ _ k, ?_⟩
    rw [List.pairwise_iff_getElem]
    intro i j hi hj hij
    simp only [List.length_finRange] at hi hj
    simp only [List.getElem_finRange, Fin.cast_mk]
    intro v hv₁ hv₂
    rw [DeliveryInstance.mem_alg1ZoneStopSequence_iff] at hv₁ hv₂
    have hne_z : zoneSeq[i] ≠ zoneSeq[j] := fun hEq ↦ by
      have hidx : (⟨i, hi⟩ : Fin zoneSeq.length) = ⟨j, hj⟩ :=
        (List.nodup_iff_injective_getElem.mp hnd) hEq
      have hval : i = j := Fin.mk.inj hidx
      omega
    exact Finset.disjoint_left.mp (I.pairwise_disjoint_zoneStopSet hne_z) hv₁ hv₂

/-- Whenever `zoneSeq` is a valid zone sequence, `completeStopSequence I zoneSeq k` contains every
vertex of `Fin (I.numStops + 1)`. -/
theorem mem_completeStopSequence (I : DeliveryInstance) {zoneSeq : List (Fin I.numZones)}
    (hval : IsValidZoneSequence I zoneSeq) (k : ℕ) (v : Fin (I.numStops + 1)) :
    v ∈ completeStopSequence I zoneSeq k := by
  rw [completeStopSequence_def, List.mem_cons]
  induction v using Fin.cases with
  | zero => left; rfl
  | succ s =>
    right
    rw [List.mem_flatMap]
    obtain ⟨i, hi, hzi⟩ := List.getElem_of_mem (hval.mem (I.stopZone s))
    refine ⟨⟨i, hi⟩, List.mem_finRange _, ?_⟩
    have hzi' : zoneSeq[(⟨i, hi⟩ : Fin zoneSeq.length)] = I.stopZone s := hzi
    rw [DeliveryInstance.mem_alg1ZoneStopSequence_iff, hzi']
    exact (I.succ_mem_zoneStopSet_iff _ s).mpr rfl

/-- **Route Permutation Theorem (Algorithm 1)**: whenever `zoneSeq` is a valid zone sequence,
`completeStopSequence I zoneSeq k` is a permutation of `List.finRange (I.numStops + 1)`. -/
theorem completeStopSequence_perm (I : DeliveryInstance) {zoneSeq : List (Fin I.numZones)}
    (hval : IsValidZoneSequence I zoneSeq) (k : ℕ) :
    (completeStopSequence I zoneSeq k).Perm (List.finRange (I.numStops + 1)) := by
  refine (List.perm_ext_iff_of_nodup (completeStopSequence_nodup I hval.1 k)
    (List.nodup_finRange _)).mpr fun v ↦ ?_
  simp [mem_completeStopSequence I hval k v, List.mem_finRange]

/-- Length of `completeStopSequence I zoneSeq k` equals `I.numStops + 1` whenever `zoneSeq` is
valid. -/
theorem completeStopSequence_length (I : DeliveryInstance) {zoneSeq : List (Fin I.numZones)}
    (hval : IsValidZoneSequence I zoneSeq) (k : ℕ) :
    (completeStopSequence I zoneSeq k).length = I.numStops + 1 :=
  (completeStopSequence_perm I hval k).length_eq.trans List.length_finRange

/-- Extracts the sequence of delivery zone indices visited by a stop list (skipping depot `0`). -/
@[expose]
def stopZoneSeq (I : DeliveryInstance) (L : List (Fin (I.numStops + 1))) :
    List (Fin I.numZones) :=
  L.filterMap (Fin.cases none fun s ↦ some (I.stopZone s))

lemma stopZoneSeq_def (I : DeliveryInstance) (L : List (Fin (I.numStops + 1))) :
    stopZoneSeq I L = L.filterMap (Fin.cases none fun s ↦ some (I.stopZone s)) :=
  rfl

@[simp]
lemma stopZoneSeq_nil (I : DeliveryInstance) :
    stopZoneSeq I [] = [] :=
  rfl

@[simp]
lemma stopZoneSeq_cons_zero (I : DeliveryInstance) (L : List (Fin (I.numStops + 1))) :
    stopZoneSeq I (0 :: L) = stopZoneSeq I L := by
  rw [stopZoneSeq_def, List.filterMap_cons_none rfl]
  rfl

@[simp]
lemma stopZoneSeq_cons_succ (I : DeliveryInstance) (s : Fin I.numStops)
    (L : List (Fin (I.numStops + 1))) :
    stopZoneSeq I (s.succ :: L) = I.stopZone s :: stopZoneSeq I L := by
  simp [stopZoneSeq_def]

lemma stopZoneSeq_append (I : DeliveryInstance) (L₁ L₂ : List (Fin (I.numStops + 1))) :
    stopZoneSeq I (L₁ ++ L₂) = stopZoneSeq I L₁ ++ stopZoneSeq I L₂ := by
  rw [stopZoneSeq_def I, stopZoneSeq_def I, stopZoneSeq_def I]
  exact List.filterMap_append

private lemma filterMap_flatMap_eq {α β γ : Type*} (f : α → List β) (g : β → Option γ)
    (l : List α) :
    (l.flatMap f).filterMap g = l.flatMap (fun a ↦ (f a).filterMap g) := by
  induction l with
  | nil => rfl
  | cons a rest ih => simp [List.flatMap_cons, List.filterMap_append, ih]

private lemma firstAppearanceZones_replicate_cons_append {α : Type*} [DecidableEq α] (a : α) :
    ∀ (m : ℕ) (T : List α),
      firstAppearanceZones (List.replicate (m + 1) a ++ T) =
        a :: (firstAppearanceZones T).filter (· != a)
  | 0, T => by simp [firstAppearanceZones_cons]
  | m + 1, T => by
    rw [List.replicate_succ, List.cons_append, firstAppearanceZones_cons,
      firstAppearanceZones_replicate_cons_append a m T]
    simp

private lemma firstAppearanceZones_constant_blocks {α : Type*} [DecidableEq α]
    (g : α → List α) :
    ∀ (L : List α),
      L.Nodup →
      (∀ a ∈ L, g a ≠ [] ∧ ∀ x ∈ g a, x = a) →
      firstAppearanceZones (L.flatMap g) = L
  | [], _, _ => rfl
  | a :: rest, hnd, hblk => by
    rw [List.nodup_cons] at hnd
    have ha := hblk a (List.mem_cons_self)
    have hrest : ∀ b ∈ rest, g b ≠ [] ∧ ∀ x ∈ g b, x = b := fun b hb ↦
      hblk b (List.mem_cons_of_mem a hb)
    have ih := firstAppearanceZones_constant_blocks g rest hnd.2 hrest
    have hlen : 1 ≤ (g a).length := List.length_pos_of_ne_nil ha.1
    have hga : g a = List.replicate ((g a).length - 1 + 1) a := by
      have hlen1 : (g a).length = (g a).length - 1 + 1 := by omega
      rw [← hlen1]
      exact List.eq_replicate_iff.mpr ⟨rfl, ha.2⟩
    rw [List.flatMap_cons, hga, firstAppearanceZones_replicate_cons_append, ih]
    congr 1
    exact List.filter_eq_self.mpr fun x hx ↦ bne_iff_ne.mpr fun hxa ↦ hnd.1 (hxa ▸ hx)

/-- **Section 3.1 – Algorithm 1 Zone-Recovery Theorem**: under `I.IsNonemptyZones`, applying
`firstAppearanceZones` to the zone IDs of `completeStopSequence I zoneSeq k` recovers `zoneSeq`
exactly for every `Nodup` zone sequence `zoneSeq`. -/
theorem firstAppearanceZones_completeStopSequence_eq (I : DeliveryInstance)
    (hne : I.IsNonemptyZones) {zoneSeq : List (Fin I.numZones)} (hnd : zoneSeq.Nodup) (k : ℕ) :
    firstAppearanceZones (stopZoneSeq I (completeStopSequence I zoneSeq k)) = zoneSeq := by
  rw [completeStopSequence_def, stopZoneSeq_cons_zero, stopZoneSeq_def, filterMap_flatMap_eq]
  let g : Fin zoneSeq.length → List (Fin I.numZones) := fun i ↦
    (I.alg1ZoneStopSequence zoneSeq[i] (prevLocation zoneSeq i) (nextLocation zoneSeq i)
      k).filterMap (Fin.cases none fun s ↦ some (I.stopZone s))
  change firstAppearanceZones ((List.finRange zoneSeq.length).flatMap g) = zoneSeq
  have hmap : ((List.finRange zoneSeq.length).map fun i ↦ zoneSeq[i]) = zoneSeq := by
    refine List.ext_getElem (by simp) fun i hi₁ hi₂ ↦ by simp
  let blk : Fin I.numZones → List (Fin I.numZones) := fun z ↦
    if hmem : z ∈ zoneSeq then g ⟨zoneSeq.idxOf z, List.idxOf_lt_length_of_mem hmem⟩ else [z]
  have hflat : (List.finRange zoneSeq.length).flatMap g = zoneSeq.flatMap blk := by
    conv_rhs => rw [← hmap]
    rw [List.flatMap_map]
    congr 1
    funext i
    have hmem : zoneSeq[i] ∈ zoneSeq := List.getElem_mem i.2
    have hidx : zoneSeq.idxOf zoneSeq[i] = i.1 := List.Nodup.idxOf_getElem hnd i.1 i.2
    have hfin : (⟨zoneSeq.idxOf zoneSeq[i], List.idxOf_lt_length_of_mem hmem⟩ :
        Fin zoneSeq.length) = i := Fin.ext hidx
    simp only [blk, hmem, ↓reduceDIte, hfin]
  rw [hflat]
  refine firstAppearanceZones_constant_blocks blk zoneSeq hnd fun z hz ↦ ?_
  have hidx_z : zoneSeq[(⟨zoneSeq.idxOf z, List.idxOf_lt_length_of_mem hz⟩ :
      Fin zoneSeq.length)] = z :=
    List.getElem_idxOf (List.idxOf_lt_length_of_mem hz)
  simp only [blk, hz, ↓reduceDIte]
  refine ⟨?_, ?_⟩
  · intro hem
    obtain ⟨v, hv⟩ := hne z
    have hv' : v ∈ I.alg1ZoneStopSequence
        zoneSeq[(⟨zoneSeq.idxOf z, List.idxOf_lt_length_of_mem hz⟩ : Fin zoneSeq.length)]
        (prevLocation zoneSeq ⟨zoneSeq.idxOf z, List.idxOf_lt_length_of_mem hz⟩)
        (nextLocation zoneSeq ⟨zoneSeq.idxOf z, List.idxOf_lt_length_of_mem hz⟩) k := by
      rw [DeliveryInstance.mem_alg1ZoneStopSequence_iff, hidx_z]
      exact hv
    obtain ⟨s, rfl, _⟩ := (I.mem_zoneStopSet_iff z v).mp hv
    have hmem_z : I.stopZone s ∈ g ⟨zoneSeq.idxOf z, List.idxOf_lt_length_of_mem hz⟩ :=
      List.mem_filterMap.mpr ⟨s.succ, hv', rfl⟩
    rw [hem] at hmem_z
    simp at hmem_z
  · intro x hx
    rw [List.mem_filterMap] at hx
    obtain ⟨v, hv, hfx⟩ := hx
    rw [DeliveryInstance.mem_alg1ZoneStopSequence_iff, hidx_z,
      I.mem_zoneStopSet_iff] at hv
    obtain ⟨s, rfl, hsz⟩ := hv
    simp only [Fin.cases_succ, Option.some.injEq] at hfx
    exact hfx ▸ hsz

/-- End-to-end Section 3.2 hierarchical TSP stop sequence combining `optimalZoneSequence` and
`completeStopSequence`. -/
noncomputable def hierarchicalRouteStops (I : DeliveryInstance) (hpos : 1 ≤ I.numZones)
    (p : ZoneHeuristicParams) (k : ℕ) : List (Fin (I.numStops + 1)) :=
  completeStopSequence I (optimalZoneSequence I hpos p) k

/-- `hierarchicalRouteStops` starts at depot `0`, visits every stop exactly once (permutation of
`List.finRange (I.numStops + 1)`), and recovers `optimalZoneSequence I hpos p` under
`firstAppearanceZones`. -/
theorem hierarchicalRouteStops_spec (I : DeliveryInstance) (hpos : 1 ≤ I.numZones)
    (hne : I.IsNonemptyZones) (p : ZoneHeuristicParams) (k : ℕ) :
    let seq := hierarchicalRouteStops I hpos p k
    seq.head? = some 0 ∧
      seq.Perm (List.finRange (I.numStops + 1)) ∧
      firstAppearanceZones (stopZoneSeq I seq) = optimalZoneSequence I hpos p := by
  have hspec := optimalZoneSequence_spec I hpos p
  exact ⟨completeStopSequence_head? I _ k, completeStopSequence_perm I hspec.1 k,
    firstAppearanceZones_completeStopSequence_eq I hne hspec.1.1 k⟩

end CompleteSequence

/-! ### Non-Vacuity and Algorithm 1 Overlap Witnesses on `sampleDeliveryInstance` -/

section Witnesses

/-- Concrete Algorithm 1 overlap and repair witness on `sampleDeliveryInstance` with `k = 3`:
since every zone has cardinality `2 < 2 * min 3 2 = 4`, candidate sets `M` and `N` overlap with
size `2`, creating infeasible diagonal pairs, whereas `distinctEndpointPairs M N` is nonempty
(size `2`), so `alg1ZoneStopSequence` yields an optimal intra-zone path of length `2`. -/
theorem sampleDeliveryInstance_alg1_overlap_witness (z : Fin sampleDeliveryInstance.numZones)
    (prevLoc nextLoc : Fin (sampleDeliveryInstance.numZones + 1)) :
    let M := sampleDeliveryInstance.entryCandidateSet z prevLoc paperDefaultK
    let N := sampleDeliveryInstance.exitCandidateSet z nextLoc paperDefaultK
    (M ∩ N).Nonempty ∧
      (distinctEndpointPairs M N).Nonempty ∧
      (sampleDeliveryInstance.alg1ZoneStopSequence z prevLoc nextLoc paperDefaultK).length = 2 := by
  have hcard : (sampleDeliveryInstance.zoneStopSet z).card = 2 :=
    sampleDeliveryInstance_card_zoneStopSet z
  have hlt : (sampleDeliveryInstance.zoneStopSet z).card <
      2 * min paperDefaultK (sampleDeliveryInstance.zoneStopSet z).card := by
    rw [hcard]; decide
  have hov := alg1_pigeonhole_overlap sampleDeliveryInstance z prevLoc nextLoc paperDefaultK hlt
  have hne := alg1_distinctEndpointPairs_nonempty sampleDeliveryInstance z prevLoc nextLoc
    (by decide : 2 ≤ paperDefaultK) (by omega)
  exact ⟨hov.1, hne, by simp [hcard]⟩

/-- Witness for `k = 1` with disjoint entry/exit candidates on `sampleDeliveryInstance`: for zone
`0` (`{1, 2}`) between depot `0` and zone `1` (`{3, 4}`), `entryCandidateSet` selects `{1}` and
`exitCandidateSet` selects `{2}`, so `distinctEndpointPairs M N` is nonempty even at `k = 1` and
`alg1ZoneStopSequence` selects the optimal `(1, 2)` path. -/
theorem sampleDeliveryInstance_alg1_k1_distinct_witness :
    let z0 : Fin sampleDeliveryInstance.numZones := ⟨0, by decide⟩
    let M := sampleDeliveryInstance.entryCandidateSet z0 0 1
    let N := sampleDeliveryInstance.exitCandidateSet z0 2 1
    (distinctEndpointPairs M N).Nonempty ∧
      ∃ (v₀ v_d : ↥(sampleDeliveryInstance.zoneStopSet z0)) (hne : v₀ ≠ v_d),
        v₀.1 ∈ M ∧ v_d.1 ∈ N ∧
        sampleDeliveryInstance.alg1ZoneStopSequence z0 0 2 1 =
          (optimalIntraZonePath sampleDeliveryInstance z0 hne).map Subtype.val := by
  intro z0 M N
  have h1mem : (1 : Fin (sampleDeliveryInstance.numStops + 1)) ∈
      sampleDeliveryInstance.zoneStopSet z0 := by
    exact (DeliveryInstance.succ_mem_zoneStopSet_iff sampleDeliveryInstance z0 ⟨0, by decide⟩).mpr
      rfl
  have h2mem : (2 : Fin (sampleDeliveryInstance.numStops + 1)) ∈
      sampleDeliveryInstance.zoneStopSet z0 := by
    exact (DeliveryInstance.succ_mem_zoneStopSet_iff sampleDeliveryInstance z0 ⟨1, by decide⟩).mpr
      rfl
  have hMsub := sampleDeliveryInstance.entryCandidateSet_subset z0 0 1
  have hNsub := sampleDeliveryInstance.exitCandidateSet_subset z0 2 1
  have hMcard : M.card = 1 := by
    rw [DeliveryInstance.card_entryCandidateSet, sampleDeliveryInstance_card_zoneStopSet]
    decide
  have hNcard : N.card = 1 := by
    rw [DeliveryInstance.card_exitCandidateSet, sampleDeliveryInstance_card_zoneStopSet]
    decide
  obtain ⟨u, huM⟩ := Finset.card_pos.mp (by omega : 0 < M.card)
  obtain ⟨w, hwN⟩ := Finset.card_pos.mp (by omega : 0 < N.card)
  have huZ : u ∈ sampleDeliveryInstance.zoneStopSet z0 := hMsub huM
  have hwZ : w ∈ sampleDeliveryInstance.zoneStopSet z0 := hNsub hwN
  have hst : ∀ i j : Fin 7,
      sampleDeliveryInstance.stopTravelTime i j = (Int.natAbs ((i : ℤ) - (j : ℤ)) : ℝ) :=
    fun _ _ ↦ rfl
  have hfrom1 : sampleDeliveryInstance.avgTravelTimeFromLoc 0 1 = 1 := by
    rw [DeliveryInstance.avgTravelTimeFromLoc_eq, DeliveryInstance.locationStopSet_zero,
      Finset.sum_singleton, Finset.card_singleton, Nat.cast_one, div_one]
    exact (hst 0 1).trans (by norm_num)
  have hfrom2 : sampleDeliveryInstance.avgTravelTimeFromLoc 0 2 = 2 := by
    rw [DeliveryInstance.avgTravelTimeFromLoc_eq, DeliveryInstance.locationStopSet_zero,
      Finset.sum_singleton, Finset.card_singleton, Nat.cast_one, div_one]
    exact (hst 0 2).trans (by norm_num)
  have h2notM : (2 : Fin (sampleDeliveryInstance.numStops + 1)) ∉ M := by
    intro h2M
    have hle := (sampleDeliveryInstance.isKSmallestSubset_entryCandidateSet z0 0 1).2.2
      2 h2M 1 h1mem ?_
    · rw [hfrom1, hfrom2] at hle; norm_num at hle
    · intro h1M
      have hsub : {1, 2} ⊆ M :=
        Finset.insert_subset_iff.mpr ⟨h1M, Finset.singleton_subset_iff.mpr h2M⟩
      have hc := Finset.card_le_card hsub
      rw [Finset.card_pair (by decide), hMcard] at hc
      omega
  have hz1_set : sampleDeliveryInstance.zoneStopSet ⟨1, by decide⟩ = {3, 4} := by
    ext v
    rw [DeliveryInstance.mem_zoneStopSet_iff]
    fin_cases v <;> decide
  have hto1 : sampleDeliveryInstance.avgTravelTimeToLoc 1 2 = 5 / 2 := by
    rw [DeliveryInstance.avgTravelTimeToLoc_eq]
    have hloc2 : sampleDeliveryInstance.locationStopSet 2 = {3, 4} := hz1_set
    rw [hloc2, Finset.sum_pair (by decide), Finset.card_pair (by decide)]
    have ha : sampleDeliveryInstance.stopTravelTime 1 3 = 2 := (hst 1 3).trans (by norm_num)
    have hb : sampleDeliveryInstance.stopTravelTime 1 4 = 3 := (hst 1 4).trans (by norm_num)
    rw [ha, hb]; norm_num
  have hto2 : sampleDeliveryInstance.avgTravelTimeToLoc 2 2 = 3 / 2 := by
    rw [DeliveryInstance.avgTravelTimeToLoc_eq]
    have hloc2 : sampleDeliveryInstance.locationStopSet 2 = {3, 4} := hz1_set
    rw [hloc2, Finset.sum_pair (by decide), Finset.card_pair (by decide)]
    have ha : sampleDeliveryInstance.stopTravelTime 2 3 = 1 := (hst 2 3).trans (by norm_num)
    have hb : sampleDeliveryInstance.stopTravelTime 2 4 = 2 := (hst 2 4).trans (by norm_num)
    rw [ha, hb]; norm_num
  have h1notN : (1 : Fin (sampleDeliveryInstance.numStops + 1)) ∉ N := by
    intro h1N
    have hle := (sampleDeliveryInstance.isKSmallestSubset_exitCandidateSet z0 2 1).2.2
      1 h1N 2 h2mem ?_
    · dsimp only at hle
      rw [hto1, hto2] at hle; norm_num at hle
    · intro h2N
      have hsub : {1, 2} ⊆ N :=
        Finset.insert_subset_iff.mpr ⟨h1N, Finset.singleton_subset_iff.mpr h2N⟩
      have hc := Finset.card_le_card hsub
      rw [Finset.card_pair (by decide), hNcard] at hc
      omega
  have hz0_set : sampleDeliveryInstance.zoneStopSet z0 = {1, 2} := by
    ext v
    rw [DeliveryInstance.mem_zoneStopSet_iff]
    fin_cases v <;> decide
  have hu1 : u = 1 := by
    rw [hz0_set, Finset.mem_insert, Finset.mem_singleton] at huZ
    rcases huZ with rfl | rfl
    · rfl
    · exact False.elim (h2notM huM)
  have hw2 : w = 2 := by
    rw [hz0_set, Finset.mem_insert, Finset.mem_singleton] at hwZ
    rcases hwZ with rfl | rfl
    · exact False.elim (h1notN hwN)
    · rfl
  have hne_pairs : (distinctEndpointPairs M N).Nonempty :=
    ⟨(u, w), (mem_distinctEndpointPairs_iff M N (u, w)).mpr ⟨huM, hwN, by subst hu1 hw2; decide⟩⟩
  obtain ⟨v₀, v_d, hne, hv₀M, hv_dN, hseq, _⟩ :=
    sampleDeliveryInstance.alg1ZoneStopSequence_optimal_of_nonempty z0 0 2 1 hne_pairs
  exact ⟨hne_pairs, v₀, v_d, hne, hv₀M, hv_dN, hseq⟩

/-- End-to-end Section 3.2 witness on `sampleDeliveryInstance`: `hierarchicalRouteStops` with
`paperDefaultZoneParams` and `paperDefaultK = 3` produces a 7-stop route starting at depot `0`,
permuting `List.finRange 7`, and recovering the optimal 3-zone sequence via `firstAppearanceZones`.
-/
theorem sampleDeliveryInstance_completeStopSequence_witness :
    let seq := hierarchicalRouteStops sampleDeliveryInstance (by decide)
      paperDefaultZoneParams paperDefaultK
    seq.head? = some 0 ∧
      seq.length = 7 ∧
      seq.Perm (List.finRange (sampleDeliveryInstance.numStops + 1)) ∧
      firstAppearanceZones (stopZoneSeq sampleDeliveryInstance seq) =
        optimalZoneSequence sampleDeliveryInstance (by decide) paperDefaultZoneParams := by
  have hspec := hierarchicalRouteStops_spec sampleDeliveryInstance (by decide)
    isNonemptyZones_sampleDeliveryInstance paperDefaultZoneParams paperDefaultK
  have hlen : (hierarchicalRouteStops sampleDeliveryInstance (by decide)
      paperDefaultZoneParams paperDefaultK).length = 7 := by
    rw [hspec.2.1.length_eq, List.length_finRange]
    rfl
  exact ⟨hspec.1, hlen, hspec.2.1, hspec.2.2⟩

end Witnesses

end Papers.arxiv_2302_02102
