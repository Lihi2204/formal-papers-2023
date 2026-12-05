module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammed S. Al-Abiad, Md. Zoheb Hassan, Md.
   Jahangir Hossain, "Decentralized Model Dissemination Empowered Federated Learning in mmWave
   Aerial-Terrestrial Integrated Networks", arXiv:2303.00032 (v1),
   https://arxiv.org/abs/2303.00032v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Papers.arxiv_2303_00032.Defs

/-!
# ATIN Problem Formulation, Decomposition, and Uplink Clustering Conflict Graph

Formalization of the joint energy-minimization problem `P0`, its decomposition into `P1` and `P2`,
constraints `C1`--`C8`, additive network energy decomposition, the UAV--UD conflict clustering
graph and Theorem 2, the sequential greedy minimum-weight maximal independent set heuristic, and
genuine-carrier clustering counterexamples from `arXiv:2303.00032v1` under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2303_00032.scheduledClusterUsers`,
  `Papers.arxiv_2303_00032.scheduledLosUsers`,
  `Papers.arxiv_2303_00032.scheduledNonLosUsers`,
  `Papers.arxiv_2303_00032.IsConflictFreeUplinkSchedule`,
  `Papers.arxiv_2303_00032.IsConflictFreeD2DSchedule`,
  `Papers.arxiv_2303_00032.IsFeasibleP1Schedule`,
  `Papers.arxiv_2303_00032.IsFeasibleP2Schedule`,
  `Papers.arxiv_2303_00032.IsFeasibleP0Schedule`,
  `Papers.arxiv_2303_00032.networkTotalEnergy_decomposition`: constraints `C1`--`C8`, subproblem
  feasibility predicates, and additive network energy decomposition.
* `Papers.arxiv_2303_00032.clusteringConflictGraph`,
  `Papers.arxiv_2303_00032.clusteringVertexWeight`,
  `Papers.arxiv_2303_00032.isIndepSet_clusteringConflictGraph_iff`,
  `Papers.arxiv_2303_00032.isFeasibleP1Schedule_iff_isIndepSet`,
  `Papers.arxiv_2303_00032.p1_energy_min_iff_weight_min`,
  `Papers.arxiv_2303_00032.p1_feasible_energy_min_iff_weight_min`,
  `Papers.arxiv_2303_00032.greedyMinWeightMIS`,
  `Papers.arxiv_2303_00032.maximal_induce_greedyMinWeightMIS`,
  `Papers.arxiv_2303_00032.empty_clustering_strict_min_weight_of_pos`,
  `Papers.arxiv_2303_00032.greedy_clustering_suboptimal_counterexample`,
  `Papers.arxiv_2303_00032.variable_uav_hover_energy_counterexample`,
  `Papers.arxiv_2303_00032.LiteralClusteringCC1`,
  `Papers.arxiv_2303_00032.literalClusteringCC1_disagrees`: uplink clustering conflict
  graph, Theorem 2 equivalence, greedy heuristic maximality, and clustering counterexamples.

## Source correspondence

From `UAV_V5_archived.tex` (`arXiv:2303.00032v1`):

* Sections IV-B and IV-C (`P0`, `P1`, `P2` and `C1`--`C8`, lines 635--699):
  `scheduledClusterUsers`, `scheduledLosUsers`, `scheduledNonLosUsers`,
  `IsConflictFreeUplinkSchedule`, `pairwiseDisjoint_scheduledClusterUsers`,
  `IsConflictFreeD2DSchedule`, `SatisfiesUplinkCoverage`, `SatisfiesRelaySlotBound`,
  `SatisfiesRelayIdleBound`, `SatisfiesLiteralSourceIdleBound`, `SatisfiesLatencyDeadline`,
  `IsFeasibleP1Schedule`, `IsFeasibleP2Schedule`, `IsFeasibleP0Schedule`, `networkTotalEnergy`,
  `networkTotalEnergy_decomposition`.
* Section V-A (conflict clustering graph, `CC1`--`CC2`, Theorem 2 , and greedy
  MWIS heuristic, lines 705--723): `clusteringConflictGraph`, `clusteringVertexWeight`,
  `isIndepSet_clusteringConflictGraph_iff`, `isFeasibleP1Schedule_iff_isIndepSet`,
  `card_le_mul_of_isIndepSet_clusteringConflictGraph`, `p1_energy_min_iff_weight_min`,
  `p1_feasible_energy_min_iff_weight_min`, `greedyMinWeightMIS`,
  `maximal_induce_greedyMinWeightMIS`, `empty_clustering_strict_min_weight_of_pos`,
  `greedy_clustering_suboptimal_counterexample`, `variable_uav_hover_energy_counterexample`,
  `LiteralClusteringCC1`, `literalClusteringCC1_disagrees`.

## Formalization notes

* Section V-A (`CC1`, line 710, `$u = u'$ and $z = z'$ or $k = k'$`): `CC1` has both missing
  parentheses and `=` in place of `≠`. The left-parenthesized `LiteralClusteringCC1`
  (`(u = u' ∧ z = z') ∨ k = k'`) both misses same-user conflicts across distinct `(k, z)` pairs
  and falsely conflicts distinct users on orthogonal RRBs of the same UAV, and even the
  right-parenthesized `u = u' ∧ (z = z' ∨ k = k')` still misses same-user conflicts across
  distinct UAVs and distinct RRBs (`literalClusteringCC1_disagrees`), whereas
  `clusteringConflictGraph` captures conflict-free uplink schedules
  (`isIndepSet_clusteringConflictGraph_iff`).
* Section V-A (Theorem 2 , lines 708--722): unconstrained MWIS over positive
  weights selects `∅` (`empty_clustering_strict_min_weight_of_pos`), greedy sequential vertex
  selection is a maximal independent set that can fail global cardinality-constrained optimality
  (`greedy_clustering_suboptimal_counterexample`), and vertex weights excluding UAV hovering energy
  can misorder total network energy when `τ_k` varies (`variable_uav_hover_energy_counterexample`);
  fixed-cardinality, fixed-UAV-energy feasibility equivalence is proved in
  `p1_feasible_energy_min_iff_weight_min`.
-/

public section

noncomputable section

namespace Papers.arxiv_2303_00032

open scoped BigOperators

variable {K Z U α : Type*}

/-! ### Sections IV-B and IV-C: Scheduling Constraints, Problem Decomposition, and Energy -/

/-- Set of line-of-sight user devices scheduled to UAV `k` under an association set `Γ`. -/
def scheduledClusterUsers [DecidableEq K] [DecidableEq U] (Γ : Finset (K × Z × U)) (k : K) :
    Finset U := (Γ.filter (fun v ↦ v.1 = k)).image (fun v ↦ v.2.2)

theorem scheduledClusterUsers_def [DecidableEq K] [DecidableEq U] (Γ : Finset (K × Z × U))
    (k : K) : scheduledClusterUsers Γ k = (Γ.filter (fun v ↦ v.1 = k)).image (fun v ↦ v.2.2) := by
  rfl

@[simp]
theorem mem_scheduledClusterUsers_iff [DecidableEq K] [DecidableEq U] {Γ : Finset (K × Z × U)}
    {k : K} {u : U} : u ∈ scheduledClusterUsers Γ k ↔ ∃ z, (k, z, u) ∈ Γ := by
  rw [scheduledClusterUsers_def, Finset.mem_image]
  exact ⟨fun ⟨⟨_, z, _⟩, h, rfl⟩ ↦ ⟨z, (Finset.mem_filter.1 h).2 ▸ (Finset.mem_filter.1 h).1⟩,
    fun ⟨z, h⟩ ↦ ⟨(k, z, u), Finset.mem_filter.2 ⟨h, rfl⟩, rfl⟩⟩

/-- Aggregate set of line-of-sight user devices scheduled across all UAVs and RRBs in `Γ`. -/
def scheduledLosUsers [DecidableEq U] (Γ : Finset (K × Z × U)) : Finset U :=
  Γ.image (fun v ↦ v.2.2)

theorem scheduledLosUsers_def [DecidableEq U] (Γ : Finset (K × Z × U)) :
    scheduledLosUsers Γ = Γ.image (fun v ↦ v.2.2) := by rfl

@[simp]
theorem mem_scheduledLosUsers_iff [DecidableEq U] {Γ : Finset (K × Z × U)} {u : U} :
    u ∈ scheduledLosUsers Γ ↔ ∃ k z, (k, z, u) ∈ Γ := by
  rw [scheduledLosUsers_def, Finset.mem_image]
  exact ⟨fun ⟨⟨k, z, _⟩, h, rfl⟩ ↦ ⟨k, z, h⟩, fun ⟨k, z, h⟩ ↦ ⟨(k, z, u), h, rfl⟩⟩

/-- Set of non-line-of-sight user devices scheduled for D2D relay forwarding in `Δ`. -/
def scheduledNonLosUsers [DecidableEq U] (Δ : Finset (U × U)) : Finset U := Δ.image Prod.snd

theorem scheduledNonLosUsers_def [DecidableEq U] (Δ : Finset (U × U)) :
    scheduledNonLosUsers Δ = Δ.image Prod.snd := by rfl

@[simp]
theorem mem_scheduledNonLosUsers_iff [DecidableEq U] {Δ : Finset (U × U)} {u : U} :
    u ∈ scheduledNonLosUsers Δ ↔ ∃ uBar, (uBar, u) ∈ Δ := by
  rw [scheduledNonLosUsers_def, Finset.mem_image]
  exact ⟨fun ⟨⟨uBar, _⟩, h, rfl⟩ ↦ ⟨uBar, h⟩, fun ⟨uBar, h⟩ ↦ ⟨(uBar, u), h, rfl⟩⟩

/-- Conflict-free UAV--RRB--UD uplink association schedule: each user device is assigned to at
most one `(UAV, RRB)` pair, and each `(UAV, RRB)` resource block serves at most one user. -/
def IsConflictFreeUplinkSchedule (Γ : Finset (K × Z × U)) : Prop :=
  (∀ v ∈ Γ, ∀ v' ∈ Γ, v.2.2 = v'.2.2 → v = v') ∧
    (∀ v ∈ Γ, ∀ v' ∈ Γ, v.1 = v'.1 ∧ v.2.1 = v'.2.1 → v = v')

@[simp]
theorem isConflictFreeUplinkSchedule_iff {Γ : Finset (K × Z × U)} :
    IsConflictFreeUplinkSchedule Γ ↔
      (∀ v ∈ Γ, ∀ v' ∈ Γ, v.2.2 = v'.2.2 → v = v') ∧
        (∀ v ∈ Γ, ∀ v' ∈ Γ, v.1 = v'.1 ∧ v.2.1 = v'.2.1 → v = v') := by rfl

/-- Under a conflict-free uplink schedule, the user clusters scheduled to distinct UAVs are
pairwise disjoint. -/
theorem pairwiseDisjoint_scheduledClusterUsers [DecidableEq K] [DecidableEq U]
    {Γ : Finset (K × Z × U)} (hC1 : IsConflictFreeUplinkSchedule Γ) :
    (Set.univ : Set K).PairwiseDisjoint (scheduledClusterUsers Γ) := by
  intro k _ k' _ hne
  change Disjoint (scheduledClusterUsers Γ k) (scheduledClusterUsers Γ k')
  rw [Finset.disjoint_left]
  intro u hk hk'
  obtain ⟨z, hz⟩ := mem_scheduledClusterUsers_iff.1 hk
  obtain ⟨z', hz'⟩ := mem_scheduledClusterUsers_iff.1 hk'
  exact hne (congrArg Prod.fst ((isConflictFreeUplinkSchedule_iff.1 hC1).1 _ hz _ hz' rfl))

/-- Conflict-free D2D relay matching relative to scheduled line-of-sight users `Ulos`. -/
def IsConflictFreeD2DSchedule (Ulos : Finset U) (Δ : Finset (U × U)) : Prop :=
  (∀ e ∈ Δ, e.1 ∈ Ulos) ∧ (∀ e ∈ Δ, e.2 ∉ Ulos) ∧
    (∀ e ∈ Δ, ∀ e' ∈ Δ, e.2 = e'.2 → e = e') ∧ (∀ e ∈ Δ, ∀ e' ∈ Δ, e.1 = e'.1 → e = e')

@[simp]
theorem isConflictFreeD2DSchedule_iff {Ulos : Finset U} {Δ : Finset (U × U)} :
    IsConflictFreeD2DSchedule Ulos Δ ↔
      (∀ e ∈ Δ, e.1 ∈ Ulos) ∧ (∀ e ∈ Δ, e.2 ∉ Ulos) ∧
        (∀ e ∈ Δ, ∀ e' ∈ Δ, e.2 = e'.2 → e = e') ∧
        (∀ e ∈ Δ, ∀ e' ∈ Δ, e.1 = e'.1 → e = e') := by rfl

/-- Under a conflict-free D2D schedule, `Ulos` and `scheduledNonLosUsers Δ` are disjoint. -/
theorem disjoint_scheduledLos_scheduledNonLos [DecidableEq U] {Ulos : Finset U}
    {Δ : Finset (U × U)} (hD2D : IsConflictFreeD2DSchedule Ulos Δ) :
    Disjoint Ulos (scheduledNonLosUsers Δ) := by
  rw [Finset.disjoint_right]
  intro u hu
  obtain ⟨uBar, he⟩ := mem_scheduledNonLosUsers_iff.1 hu
  exact (isConflictFreeD2DSchedule_iff.1 hD2D).2.1 (uBar, u) he

/-- Uplink rate coverage constraint requiring every scheduled association in `Γ` to meet `R0`. -/
def SatisfiesUplinkCoverage (Γ : Finset (K × Z × U)) (R_ul : K → Z → U → ℝ) (R0 : ℝ) : Prop :=
  ∀ v ∈ Γ, MeetsRateThreshold (R_ul v.1 v.2.1 v.2.2) R0

theorem satisfiesUplinkCoverage_def (Γ : Finset (K × Z × U)) (R_ul : K → Z → U → ℝ) (R0 : ℝ) :
    SatisfiesUplinkCoverage Γ R_ul R0 =
      ∀ v ∈ Γ, MeetsRateThreshold (R_ul v.1 v.2.1 v.2.2) R0 := by rfl

@[simp]
theorem satisfiesUplinkCoverage_iff {Γ : Finset (K × Z × U)} {R_ul : K → Z → U → ℝ} {R0 : ℝ} :
    SatisfiesUplinkCoverage Γ R_ul R0 ↔ ∀ v ∈ Γ, R0 ≤ R_ul v.1 v.2.1 v.2.2 := by
  simp [satisfiesUplinkCoverage_def]

/-- Two-hop D2D delivery deadline within the bottleneck uplink slot `txDuration s Rmin`. -/
def SatisfiesRelaySlotBound (Δ : Finset (U × U)) (s : ℝ) (R_d2d : U → U → ℝ) (R_relay : U → ℝ)
    (Rmin : ℝ) : Prop :=
  ∀ e ∈ Δ, relayTxDuration s (R_d2d e.1 e.2) (R_relay e.1) ≤ txDuration s Rmin

@[simp]
theorem satisfiesRelaySlotBound_iff {Δ : Finset (U × U)} {s : ℝ} {R_d2d : U → U → ℝ}
    {R_relay : U → ℝ} {Rmin : ℝ} :
    SatisfiesRelaySlotBound Δ s R_d2d R_relay Rmin ↔
      ∀ e ∈ Δ, relayTxDuration s (R_d2d e.1 e.2) (R_relay e.1) ≤ txDuration s Rmin := by rfl

/-- Relay idle-window constraint fitting each relayed transmission inside `relayIdleTime`. -/
def SatisfiesRelayIdleBound (Δ : Finset (U × U)) (s : ℝ) (R_d2d : U → U → ℝ) (R_relay : U → ℝ)
    (Rmin : ℝ) : Prop :=
  ∀ e ∈ Δ, relayTxDuration s (R_d2d e.1 e.2) (R_relay e.1) ≤ relayIdleTime s (R_relay e.1) Rmin

@[simp]
theorem satisfiesRelayIdleBound_iff {Δ : Finset (U × U)} {s : ℝ} {R_d2d : U → U → ℝ}
    {R_relay : U → ℝ} {Rmin : ℝ} :
    SatisfiesRelayIdleBound Δ s R_d2d R_relay Rmin ↔
      ∀ e ∈ Δ, relayTxDuration s (R_d2d e.1 e.2) (R_relay e.1) ≤
        relayIdleTime s (R_relay e.1) Rmin := by rfl

/-- Literal prose idle-time constraint using `sourceIdleTime s (R_relay e.1) Rmin`. -/
def SatisfiesLiteralSourceIdleBound (Δ : Finset (U × U)) (s : ℝ) (R_d2d : U → U → ℝ)
    (R_relay : U → ℝ) (Rmin : ℝ) : Prop :=
  ∀ e ∈ Δ, relayTxDuration s (R_d2d e.1 e.2) (R_relay e.1) ≤ sourceIdleTime s (R_relay e.1) Rmin

theorem satisfiesLiteralSourceIdleBound_iff {Δ : Finset (U × U)} {s : ℝ} {R_d2d : U → U → ℝ}
    {R_relay : U → ℝ} {Rmin : ℝ} :
    SatisfiesLiteralSourceIdleBound Δ s R_d2d R_relay Rmin ↔
      ∀ e ∈ Δ, relayTxDuration s (R_d2d e.1 e.2) (R_relay e.1) ≤
        sourceIdleTime s (R_relay e.1) Rmin := by rfl

/-- When every scheduled relay has nonnegative uplink transmission duration, fitting inside
`relayIdleTime` automatically implies fitting inside `txDuration s Rmin`. -/
theorem satisfiesRelaySlotBound_of_satisfiesRelayIdleBound {Δ : Finset (U × U)} {s : ℝ}
    {R_d2d : U → U → ℝ} {R_relay : U → ℝ} {Rmin : ℝ}
    (hIdle : SatisfiesRelayIdleBound Δ s R_d2d R_relay Rmin)
    (hDur : ∀ e ∈ Δ, 0 ≤ txDuration s (R_relay e.1)) :
    SatisfiesRelaySlotBound Δ s R_d2d R_relay Rmin := by
  rw [satisfiesRelaySlotBound_iff]
  intro e he
  have h1 := satisfiesRelayIdleBound_iff.1 hIdle e he
  rw [relayIdleTime_def] at h1
  linarith [hDur e he]

/-- Global FL latency deadline `τ ≤ Tmax`. -/
def SatisfiesLatencyDeadline (τ Tmax : ℝ) : Prop := τ ≤ Tmax

@[simp]
theorem satisfiesLatencyDeadline_iff {τ Tmax : ℝ} :
    SatisfiesLatencyDeadline τ Tmax ↔ τ ≤ Tmax := by rfl

/-- Feasibility of an uplink UAV--RRB--UD clustering schedule. -/
def IsFeasibleP1Schedule (Γ : Finset (K × Z × U)) (R_ul : K → Z → U → ℝ) (R0 τ Tmax : ℝ) : Prop :=
  IsConflictFreeUplinkSchedule Γ ∧ SatisfiesUplinkCoverage Γ R_ul R0 ∧
    SatisfiesLatencyDeadline τ Tmax

theorem isFeasibleP1Schedule_def (Γ : Finset (K × Z × U)) (R_ul : K → Z → U → ℝ) (R0 τ Tmax : ℝ) :
    IsFeasibleP1Schedule Γ R_ul R0 τ Tmax = (IsConflictFreeUplinkSchedule Γ ∧
      SatisfiesUplinkCoverage Γ R_ul R0 ∧ SatisfiesLatencyDeadline τ Tmax) := by rfl

/-- Feasibility of a D2D relay schedule relative to scheduled line-of-sight users `Ulos`. -/
def IsFeasibleP2Schedule (Ulos : Finset U) (Δ : Finset (U × U)) (s : ℝ) (R_d2d : U → U → ℝ)
    (R_relay : U → ℝ) (Rmin : ℝ) : Prop :=
  IsConflictFreeD2DSchedule Ulos Δ ∧ SatisfiesRelaySlotBound Δ s R_d2d R_relay Rmin ∧
    SatisfiesRelayIdleBound Δ s R_d2d R_relay Rmin

theorem isFeasibleP2Schedule_def (Ulos : Finset U) (Δ : Finset (U × U)) (s : ℝ)
    (R_d2d : U → U → ℝ) (R_relay : U → ℝ) (Rmin : ℝ) :
    IsFeasibleP2Schedule Ulos Δ s R_d2d R_relay Rmin =
      (IsConflictFreeD2DSchedule Ulos Δ ∧ SatisfiesRelaySlotBound Δ s R_d2d R_relay Rmin ∧
        SatisfiesRelayIdleBound Δ s R_d2d R_relay Rmin) := by rfl

/-- Joint feasibility of an ATIN uplink association schedule `Γ` and a D2D relay schedule `Δ`. -/
def IsFeasibleP0Schedule [DecidableEq U] (Γ : Finset (K × Z × U)) (Δ : Finset (U × U))
    (R_ul : K → Z → U → ℝ) (R0 s : ℝ) (R_d2d : U → U → ℝ) (R_relay : U → ℝ) (Rmin τ Tmax : ℝ) :
    Prop :=
  IsFeasibleP1Schedule Γ R_ul R0 τ Tmax ∧
    IsFeasibleP2Schedule (scheduledLosUsers Γ) Δ s R_d2d R_relay Rmin

theorem isFeasibleP0Schedule_def [DecidableEq U] (Γ : Finset (K × Z × U)) (Δ : Finset (U × U))
    (R_ul : K → Z → U → ℝ) (R0 s : ℝ) (R_d2d : U → U → ℝ) (R_relay : U → ℝ) (Rmin τ Tmax : ℝ) :
    IsFeasibleP0Schedule Γ Δ R_ul R0 s R_d2d R_relay Rmin τ Tmax =
      (IsFeasibleP1Schedule Γ R_ul R0 τ Tmax ∧
        IsFeasibleP2Schedule (scheduledLosUsers Γ) Δ s R_d2d R_relay Rmin) := by rfl

/-- Total network energy consumption `(∑ k ∈ Kset, Euav k) + (∑ u ∈ Uset, Eud u)`. -/
def networkTotalEnergy (Kset : Finset K) (Uset : Finset U) (Euav : K → ℝ) (Eud : U → ℝ) : ℝ :=
  (∑ k ∈ Kset, Euav k) + (∑ u ∈ Uset, Eud u)

theorem networkTotalEnergy_def (Kset : Finset K) (Uset : Finset U) (Euav : K → ℝ) (Eud : U → ℝ) :
    networkTotalEnergy Kset Uset Euav Eud = (∑ k ∈ Kset, Euav k) + (∑ u ∈ Uset, Eud u) := by rfl

/-- Additive decomposition of total network energy into UAV energy, scheduled line-of-sight user
energy over `Γ`, and scheduled non-line-of-sight D2D user energy over `Δ`. -/
theorem networkTotalEnergy_decomposition [DecidableEq U] {Kset : Finset K} {Uset : Finset U}
    {Γ : Finset (K × Z × U)} {Δ : Finset (U × U)} (hC1 : IsConflictFreeUplinkSchedule Γ)
    (hD2D : IsConflictFreeD2DSchedule (scheduledLosUsers Γ) Δ)
    (hLosSub : scheduledLosUsers Γ ⊆ Uset) (hNonSub : scheduledNonLosUsers Δ ⊆ Uset)
    {Euav : K → ℝ} {Eud : U → ℝ} {T : ℝ} {Ecomp : U → ℝ}
    {Ecom_ul : K × Z × U → ℝ} {Ecom_d2d : U × U → ℝ}
    (hE_los : ∀ v ∈ Γ, Eud v.2.2 = udTotalEnergy T (Ecomp v.2.2) (Ecom_ul v))
    (hE_d2d : ∀ e ∈ Δ, Eud e.2 = udTotalEnergy T (Ecomp e.2) (Ecom_d2d e))
    (hE_idle : ∀ u ∈ Uset, u ∉ scheduledLosUsers Γ → u ∉ scheduledNonLosUsers Δ → Eud u = 0) :
    networkTotalEnergy Kset Uset Euav Eud =
      (∑ k ∈ Kset, Euav k) + (∑ v ∈ Γ, udTotalEnergy T (Ecomp v.2.2) (Ecom_ul v)) +
        (∑ e ∈ Δ, udTotalEnergy T (Ecomp e.2) (Ecom_d2d e)) := by
  rw [networkTotalEnergy_def]
  have hSumU : ∑ u ∈ Uset, Eud u =
      ∑ u ∈ scheduledLosUsers Γ ∪ scheduledNonLosUsers Δ, Eud u := by
    refine (Finset.sum_subset (Finset.union_subset hLosSub hNonSub) fun u hu hnot ↦ ?_).symm
    rw [Finset.mem_union, not_or] at hnot; exact hE_idle u hu hnot.1 hnot.2
  rw [hSumU, Finset.sum_union (disjoint_scheduledLos_scheduledNonLos hD2D)]
  have hLos : ∑ u ∈ scheduledLosUsers Γ, Eud u =
      ∑ v ∈ Γ, udTotalEnergy T (Ecomp v.2.2) (Ecom_ul v) := by
    rw [scheduledLosUsers_def, Finset.sum_image
      (fun v hv v' hv' h ↦ (isConflictFreeUplinkSchedule_iff.1 hC1).1 v hv v' hv' h)]
    exact Finset.sum_congr rfl hE_los
  have hD2DSum : ∑ u ∈ scheduledNonLosUsers Δ, Eud u =
      ∑ e ∈ Δ, udTotalEnergy T (Ecomp e.2) (Ecom_d2d e) := by
    rw [scheduledNonLosUsers_def, Finset.sum_image
      (fun e he e' he' h ↦ (isConflictFreeD2DSchedule_iff.1 hD2D).2.2.1 e he e' he' h)]
    exact Finset.sum_congr rfl hE_d2d
  rw [hLos, hD2DSum, add_assoc]

/-! ### Section V-A: Conflict Clustering Graph, Theorem 2, Greedy MIS, and Counterexamples -/

/-- Conflict clustering graph on `(UAV, RRB, UD)` triples `K × Z × U`: two distinct associations
are adjacent when they schedule the same user device or occupy the same `(UAV, RRB)` resource. -/
def clusteringConflictGraph (K Z U : Type*) : SimpleGraph (K × Z × U) where
  Adj v v' := v ≠ v' ∧ (v.2.2 = v'.2.2 ∨ (v.1 = v'.1 ∧ v.2.1 = v'.2.1))
  symm := ⟨fun _ _ ⟨hne, h⟩ ↦ ⟨hne.symm, h.imp Eq.symm fun ⟨hk, hz⟩ ↦ ⟨hk.symm, hz.symm⟩⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

@[simp]
theorem clusteringConflictGraph_adj (v v' : K × Z × U) :
    (clusteringConflictGraph K Z U).Adj v v' ↔
      v ≠ v' ∧ (v.2.2 = v'.2.2 ∨ (v.1 = v'.1 ∧ v.2.1 = v'.2.1)) := by rfl

/-- Decidable adjacency relation on `clusteringConflictGraph K Z U`. -/
instance instDecidableRelClusteringConflictGraphAdj [DecidableEq K] [DecidableEq Z]
    [DecidableEq U] : DecidableRel (clusteringConflictGraph K Z U).Adj :=
  fun v v' ↦ decidable_of_iff' _ (clusteringConflictGraph_adj v v')

/-- Per-iteration vertex weight `Ecomp u + Ecom (k, z, u)` on the conflict clustering graph. -/
def clusteringVertexWeight (Ecomp : U → ℝ) (Ecom : K × Z × U → ℝ) (v : K × Z × U) : ℝ :=
  Ecomp v.2.2 + Ecom v

theorem clusteringVertexWeight_def (Ecomp : U → ℝ) (Ecom : K × Z × U → ℝ) (v : K × Z × U) :
    clusteringVertexWeight Ecomp Ecom v = Ecomp v.2.2 + Ecom v := by rfl

/-- Exact equivalence between independent sets in `clusteringConflictGraph` and conflict-free
uplink association schedules. -/
theorem isIndepSet_clusteringConflictGraph_iff {Γ : Finset (K × Z × U)} :
    (clusteringConflictGraph K Z U).IsIndepSet (Γ : Set (K × Z × U)) ↔
      IsConflictFreeUplinkSchedule Γ := by
  rw [SimpleGraph.isIndepSet_iff, isConflictFreeUplinkSchedule_iff]
  refine ⟨fun hInd ↦ ⟨fun v hv v' hv' hu ↦ ?_, fun v hv v' hv' hkz ↦ ?_⟩,
    fun ⟨hU, hKZ⟩ v hv v' hv' hne ⟨_, h⟩ ↦ h.elim (hne ∘ hU v hv v' hv') (hne ∘ hKZ v hv v' hv')⟩
  · by_contra hne; exact hInd hv hv' hne ⟨hne, Or.inl hu⟩
  · by_contra hne; exact hInd hv hv' hne ⟨hne, Or.inr hkz⟩

/-- Exact equivalence between feasible uplink clustering schedules and independent sets supported
on coverage-admissible associations under the latency deadline. -/
theorem isFeasibleP1Schedule_iff_isIndepSet {Γ : Finset (K × Z × U)} {R_ul : K → Z → U → ℝ}
    {R0 τ Tmax : ℝ} :
    IsFeasibleP1Schedule Γ R_ul R0 τ Tmax ↔
      (clusteringConflictGraph K Z U).IsIndepSet (Γ : Set (K × Z × U)) ∧
        (Γ : Set (K × Z × U)) ⊆ {v | MeetsRateThreshold (R_ul v.1 v.2.1 v.2.2) R0} ∧
        SatisfiesLatencyDeadline τ Tmax := by
  rw [isFeasibleP1Schedule_def, isIndepSet_clusteringConflictGraph_iff,
    satisfiesUplinkCoverage_def, Set.subset_def]
  simp only [Finset.mem_coe, Set.mem_ofPred]

/-- Every finite independent set in `clusteringConflictGraph K Z U` contains at most
`Fintype.card K * Fintype.card Z` vertices. -/
theorem card_le_mul_of_isIndepSet_clusteringConflictGraph [Fintype K] [Fintype Z]
    {Γ : Finset (K × Z × U)}
    (hΓ : (clusteringConflictGraph K Z U).IsIndepSet (Γ : Set (K × Z × U))) :
    Γ.card ≤ Fintype.card K * Fintype.card Z := by
  have hC1 := (isIndepSet_clusteringConflictGraph_iff.1 hΓ).2
  have hle := Finset.card_le_card_of_injOn (fun v : K × Z × U ↦ (v.1, v.2.1))
    (fun _ _ ↦ Finset.mem_univ _) (fun v hv v' hv' heq ↦ hC1 v hv v' hv' (Prod.mk.inj heq))
  simpa [Fintype.card_prod] using hle

/-- Sum of total user energies over `Γ` equals `T` times the sum of clustering vertex weights. -/
theorem sum_udTotalEnergy_eq_mul_sum_clusteringVertexWeight (Γ : Finset (K × Z × U)) (T : ℝ)
    (Ecomp : U → ℝ) (Ecom : K × Z × U → ℝ) :
    (∑ v ∈ Γ, udTotalEnergy T (Ecomp v.2.2) (Ecom v)) =
      T * ∑ v ∈ Γ, clusteringVertexWeight Ecomp Ecom v := by
  simp only [udTotalEnergy_def, clusteringVertexWeight_def, Finset.mul_sum]

/-- For positive iteration count `T`, fixed aggregate UAV energy `EuavTotal`, and fixed schedule
cardinality `m`, minimizing total uplink network energy over `m`-element feasible schedules is
equivalent to minimizing the sum of `clusteringVertexWeight` over `m`-independent sets. -/
theorem p1_energy_min_iff_weight_min {T : ℝ} (hT : 0 < T) (EuavTotal : ℝ)
    (feas : Set (K × Z × U)) (m : ℕ) (Ecomp : U → ℝ) (Ecom : K × Z × U → ℝ)
    (Γ : Finset (K × Z × U)) :
    ((Γ : Set (K × Z × U)) ⊆ feas ∧ (clusteringConflictGraph K Z U).IsNIndepSet m Γ ∧
        ∀ Γ' : Finset (K × Z × U), (Γ' : Set (K × Z × U)) ⊆ feas →
          (clusteringConflictGraph K Z U).IsNIndepSet m Γ' →
          EuavTotal + (∑ v ∈ Γ, udTotalEnergy T (Ecomp v.2.2) (Ecom v)) ≤
            EuavTotal + (∑ v ∈ Γ', udTotalEnergy T (Ecomp v.2.2) (Ecom v))) ↔
      ((Γ : Set (K × Z × U)) ⊆ feas ∧ (clusteringConflictGraph K Z U).IsNIndepSet m Γ ∧
        ∀ Γ' : Finset (K × Z × U), (Γ' : Set (K × Z × U)) ⊆ feas →
          (clusteringConflictGraph K Z U).IsNIndepSet m Γ' →
          (∑ v ∈ Γ, clusteringVertexWeight Ecomp Ecom v) ≤
            (∑ v ∈ Γ', clusteringVertexWeight Ecomp Ecom v)) := by
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ forall_congr' fun Γ' ↦ ?_
  refine imp_congr_right fun _ ↦ imp_congr_right fun _ ↦ ?_
  rw [sum_udTotalEnergy_eq_mul_sum_clusteringVertexWeight,
    sum_udTotalEnergy_eq_mul_sum_clusteringVertexWeight, add_le_add_iff_left,
    mul_le_mul_iff_right₀ hT]

/-- Among `m`-element uplink schedules satisfying `IsFeasibleP1Schedule` with fixed positive
iteration count `T` and fixed aggregate UAV energy `EuavTotal`, minimizing total network energy is
strictly equivalent to minimizing `∑ v ∈ Γ, clusteringVertexWeight Ecomp Ecom v` over `m`-element
independent sets of `clusteringConflictGraph K Z U` supported on coverage-admissible pairs. -/
theorem p1_feasible_energy_min_iff_weight_min {T : ℝ} (hT : 0 < T) (EuavTotal : ℝ)
    (R_ul : K → Z → U → ℝ) (R0 τ Tmax : ℝ) (hLat : SatisfiesLatencyDeadline τ Tmax) (m : ℕ)
    (Ecomp : U → ℝ) (Ecom : K × Z × U → ℝ) (Γ : Finset (K × Z × U)) :
    (IsFeasibleP1Schedule Γ R_ul R0 τ Tmax ∧ Γ.card = m ∧
        ∀ Γ' : Finset (K × Z × U), IsFeasibleP1Schedule Γ' R_ul R0 τ Tmax → Γ'.card = m →
          EuavTotal + (∑ v ∈ Γ, udTotalEnergy T (Ecomp v.2.2) (Ecom v)) ≤
            EuavTotal + (∑ v ∈ Γ', udTotalEnergy T (Ecomp v.2.2) (Ecom v))) ↔
      ((Γ : Set (K × Z × U)) ⊆ {v | MeetsRateThreshold (R_ul v.1 v.2.1 v.2.2) R0} ∧
        (clusteringConflictGraph K Z U).IsNIndepSet m Γ ∧
        ∀ Γ' : Finset (K × Z × U),
          (Γ' : Set (K × Z × U)) ⊆ {v | MeetsRateThreshold (R_ul v.1 v.2.1 v.2.2) R0} →
          (clusteringConflictGraph K Z U).IsNIndepSet m Γ' →
          (∑ v ∈ Γ, clusteringVertexWeight Ecomp Ecom v) ≤
            (∑ v ∈ Γ', clusteringVertexWeight Ecomp Ecom v)) := by
  have hfeas : ∀ A : Finset (K × Z × U),
      (IsFeasibleP1Schedule A R_ul R0 τ Tmax ∧ A.card = m) ↔
        ((A : Set (K × Z × U)) ⊆ {v | MeetsRateThreshold (R_ul v.1 v.2.1 v.2.2) R0} ∧
          (clusteringConflictGraph K Z U).IsNIndepSet m A) := by
    intro A
    rw [isFeasibleP1Schedule_iff_isIndepSet, SimpleGraph.isNIndepSet_iff]
    exact ⟨fun ⟨⟨hInd, hSub, _⟩, hCard⟩ ↦ ⟨hSub, hInd, hCard⟩,
      fun ⟨hSub, hInd, hCard⟩ ↦ ⟨⟨hInd, hSub, hLat⟩, hCard⟩⟩
  have hAll :
      (∀ Γ' : Finset (K × Z × U), IsFeasibleP1Schedule Γ' R_ul R0 τ Tmax → Γ'.card = m →
          EuavTotal + (∑ v ∈ Γ, udTotalEnergy T (Ecomp v.2.2) (Ecom v)) ≤
            EuavTotal + (∑ v ∈ Γ', udTotalEnergy T (Ecomp v.2.2) (Ecom v))) ↔
        (∀ Γ' : Finset (K × Z × U),
          (Γ' : Set (K × Z × U)) ⊆ {v | MeetsRateThreshold (R_ul v.1 v.2.1 v.2.2) R0} →
          (clusteringConflictGraph K Z U).IsNIndepSet m Γ' →
          EuavTotal + (∑ v ∈ Γ, udTotalEnergy T (Ecomp v.2.2) (Ecom v)) ≤
            EuavTotal + (∑ v ∈ Γ', udTotalEnergy T (Ecomp v.2.2) (Ecom v))) := by
    refine forall_congr' fun Γ' ↦ ?_
    simpa only [and_imp] using imp_congr_left (hfeas Γ')
  calc
    (IsFeasibleP1Schedule Γ R_ul R0 τ Tmax ∧ Γ.card = m ∧
        ∀ Γ' : Finset (K × Z × U), IsFeasibleP1Schedule Γ' R_ul R0 τ Tmax → Γ'.card = m →
          EuavTotal + (∑ v ∈ Γ, udTotalEnergy T (Ecomp v.2.2) (Ecom v)) ≤
            EuavTotal + (∑ v ∈ Γ', udTotalEnergy T (Ecomp v.2.2) (Ecom v)))
      ↔ ((IsFeasibleP1Schedule Γ R_ul R0 τ Tmax ∧ Γ.card = m) ∧
          ∀ Γ' : Finset (K × Z × U), IsFeasibleP1Schedule Γ' R_ul R0 τ Tmax → Γ'.card = m →
            EuavTotal + (∑ v ∈ Γ, udTotalEnergy T (Ecomp v.2.2) (Ecom v)) ≤
              EuavTotal + (∑ v ∈ Γ', udTotalEnergy T (Ecomp v.2.2) (Ecom v))) :=
        and_assoc.symm
    _ ↔ (((Γ : Set (K × Z × U)) ⊆ {v | MeetsRateThreshold (R_ul v.1 v.2.1 v.2.2) R0} ∧
            (clusteringConflictGraph K Z U).IsNIndepSet m Γ) ∧
          ∀ Γ' : Finset (K × Z × U),
            (Γ' : Set (K × Z × U)) ⊆ {v | MeetsRateThreshold (R_ul v.1 v.2.1 v.2.2) R0} →
            (clusteringConflictGraph K Z U).IsNIndepSet m Γ' →
            EuavTotal + (∑ v ∈ Γ, udTotalEnergy T (Ecomp v.2.2) (Ecom v)) ≤
              EuavTotal + (∑ v ∈ Γ', udTotalEnergy T (Ecomp v.2.2) (Ecom v))) :=
        and_congr (hfeas Γ) hAll
    _ ↔ ((Γ : Set (K × Z × U)) ⊆ {v | MeetsRateThreshold (R_ul v.1 v.2.1 v.2.2) R0} ∧
          (clusteringConflictGraph K Z U).IsNIndepSet m Γ ∧
          ∀ Γ' : Finset (K × Z × U),
            (Γ' : Set (K × Z × U)) ⊆ {v | MeetsRateThreshold (R_ul v.1 v.2.1 v.2.2) R0} →
            (clusteringConflictGraph K Z U).IsNIndepSet m Γ' →
            EuavTotal + (∑ v ∈ Γ, udTotalEnergy T (Ecomp v.2.2) (Ecom v)) ≤
              EuavTotal + (∑ v ∈ Γ', udTotalEnergy T (Ecomp v.2.2) (Ecom v))) :=
        and_assoc
    _ ↔ _ :=
        p1_energy_min_iff_weight_min hT EuavTotal
          {v | MeetsRateThreshold (R_ul v.1 v.2.1 v.2.2) R0} m Ecomp Ecom Γ

/-- Minimum-weight vertex selection from a nonempty finite candidate set `V`. -/
def pickMinWeightVertex (w : α → ℝ) (V : Finset α) (hV : V.Nonempty) : α :=
  (Finset.exists_min_image V w hV).choose

theorem pickMinWeightVertex_mem (w : α → ℝ) (V : Finset α) (hV : V.Nonempty) :
    pickMinWeightVertex w V hV ∈ V := (Finset.exists_min_image V w hV).choose_spec.1

theorem pickMinWeightVertex_le (w : α → ℝ) (V : Finset α) (hV : V.Nonempty) {u : α} (hu : u ∈ V) :
    w (pickMinWeightVertex w V hV) ≤ w u := (Finset.exists_min_image V w hV).choose_spec.2 u hu

theorem pickMinWeightVertex_eq_of_strict_min {w : α → ℝ} {V : Finset α} (hV : V.Nonempty) {v₀ : α}
    (hv₀ : v₀ ∈ V) (hstrict : ∀ u ∈ V, u ≠ v₀ → w v₀ < w u) :
    pickMinWeightVertex w V hV = v₀ := by
  by_contra hne
  exact not_lt_of_ge (pickMinWeightVertex_le w V hV hv₀)
    (hstrict _ (pickMinWeightVertex_mem w V hV) hne)

private lemma filter_nonAdj_ssubset [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj]
    (V : Finset α) {v : α} (hv : v ∈ V) : V.filter (fun u ↦ u ≠ v ∧ ¬ G.Adj v u) ⊂ V := by
  rw [Finset.ssubset_iff_of_subset (Finset.filter_subset _ _)]; exact ⟨v, hv, by simp⟩

/-- Sequential greedy minimum-weight maximal independent set construction: repeatedly choose a
minimum-weight vertex in `V`, remove it together with all of its neighbors in `G`, and recurse. -/
def greedyMinWeightMIS [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj] (w : α → ℝ)
    (V : Finset α) : Finset α :=
  if hV : V.Nonempty then
    let v := pickMinWeightVertex w V hV
    insert v (greedyMinWeightMIS G w (V.filter (fun u ↦ u ≠ v ∧ ¬ G.Adj v u)))
  else ∅
termination_by V.card
decreasing_by
  exact Finset.card_lt_card (filter_nonAdj_ssubset G V (pickMinWeightVertex_mem w V hV))

@[simp]
theorem greedyMinWeightMIS_empty [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj]
    (w : α → ℝ) : greedyMinWeightMIS G w ∅ = ∅ := by rw [greedyMinWeightMIS]; simp

theorem greedyMinWeightMIS_of_nonempty [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj]
    (w : α → ℝ) {V : Finset α} (hV : V.Nonempty) :
    greedyMinWeightMIS G w V = insert (pickMinWeightVertex w V hV)
      (greedyMinWeightMIS G w (V.filter (fun u ↦ u ≠ pickMinWeightVertex w V hV ∧
        ¬ G.Adj (pickMinWeightVertex w V hV) u))) := by
  rw [greedyMinWeightMIS, dite_eq_left_of_eq_true (eq_true hV)]

private lemma greedyMinWeightMIS_props [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj]
    (w : α → ℝ) (V : Finset α) :
    greedyMinWeightMIS G w V ⊆ V ∧ G.IsIndepSet (greedyMinWeightMIS G w V : Set α) ∧
      ∀ u ∈ V, u ∈ greedyMinWeightMIS G w V ∨ ∃ v ∈ greedyMinWeightMIS G w V, G.Adj v u := by
  induction V using Finset.strongInduction with
  | H V ih =>
    by_cases hV : V.Nonempty
    · rw [greedyMinWeightMIS_of_nonempty G w hV]
      set v := pickMinWeightVertex w V hV
      set V' := V.filter (fun u ↦ u ≠ v ∧ ¬ G.Adj v u)
      obtain ⟨hSub, hInd, hDom⟩ :=
        ih V' (filter_nonAdj_ssubset G V (pickMinWeightVertex_mem w V hV))
      refine ⟨Finset.insert_subset_iff.2
        ⟨pickMinWeightVertex_mem w V hV, hSub.trans (Finset.filter_subset _ _)⟩, ?_, ?_⟩
      · rw [SimpleGraph.isIndepSet_iff]
        intro x hx y hy hxy
        simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hx hy
        rcases hx with rfl | hx'
        · rcases hy with rfl | hy'
          · exact (hxy rfl).elim
          · exact (Finset.mem_filter.1 (hSub hy')).2.2
        · rcases hy with rfl | hy'
          · exact fun hadj ↦ (Finset.mem_filter.1 (hSub hx')).2.2 (G.adj_symm hadj)
          · exact hInd hx' hy' hxy
      · intro u hu
        by_cases huv : u = v
        · exact Or.inl (by simp [huv])
        · by_cases hadj : G.Adj v u
          · exact Or.inr ⟨v, Finset.mem_insert_self _ _, hadj⟩
          · rcases hDom u (Finset.mem_filter.2 ⟨hu, huv, hadj⟩) with hmem | ⟨w', hw', hadj'⟩
            · exact Or.inl (Finset.mem_insert_of_mem hmem)
            · exact Or.inr ⟨w', Finset.mem_insert_of_mem hw', hadj'⟩
    · rw [Finset.not_nonempty_iff_eq_empty.1 hV, greedyMinWeightMIS_empty]
      simp [SimpleGraph.isIndepSet_iff]

/-- Every vertex selected by `greedyMinWeightMIS G w V` belongs to `V`. -/
theorem greedyMinWeightMIS_subset [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj]
    (w : α → ℝ) (V : Finset α) : greedyMinWeightMIS G w V ⊆ V :=
  (greedyMinWeightMIS_props G w V).1

/-- The output of `greedyMinWeightMIS G w V` is always an independent set in `G`. -/
theorem isIndepSet_greedyMinWeightMIS [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj]
    (w : α → ℝ) (V : Finset α) : G.IsIndepSet (greedyMinWeightMIS G w V : Set α) :=
  (greedyMinWeightMIS_props G w V).2.1

private lemma maximal_induce_of_dominating {G : SimpleGraph α} {V M : Finset α} (hSub : M ⊆ V)
    (hInd : G.IsIndepSet (M : Set α)) (hDom : ∀ u ∈ V, u ∈ M ∨ ∃ v ∈ M, G.Adj v u) :
    Maximal (G.induce (V : Set α)).IsIndepSet {x : (V : Set α) | (x : α) ∈ M} := by
  rw [SimpleGraph.isMaximalIndepSet_iff]
  refine ⟨fun x hx y hy hxy ↦ hInd hx hy (Subtype.coe_ne_coe.2 hxy), fun T hT hM x hxT ↦ ?_⟩
  rcases hDom x.1 x.2 with hmem | ⟨v, hv, hadj⟩
  · exact hmem
  · have hne : (⟨v, hSub hv⟩ : (V : Set α)) ≠ x :=
      fun heq ↦ G.ne_of_adj hadj (congrArg Subtype.val heq)
    exact (hT (hM hv) hxT hne hadj).elim

private lemma maximal_of_dominating_univ [Fintype α] {G : SimpleGraph α} {M : Finset α}
    (hInd : G.IsIndepSet (M : Set α))
    (hDom : ∀ u ∈ (Finset.univ : Finset α), u ∈ M ∨ ∃ v ∈ M, G.Adj v u) :
    Maximal G.IsIndepSet (M : Set α) := by
  rw [SimpleGraph.isMaximalIndepSet_iff]
  refine ⟨hInd, fun T hT hM u huT ↦ ?_⟩
  rcases hDom u (Finset.mem_univ u) with hmem | ⟨v, hv, hadj⟩
  · exact hmem
  · exact (hT (hM hv) huT (G.ne_of_adj hadj) hadj).elim

/-- Soundness of the sequential greedy heuristic: `greedyMinWeightMIS G w V` always forms a
maximal independent set of the induced subgraph `G.induce (V : Set α)`. -/
theorem maximal_induce_greedyMinWeightMIS [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj]
    (w : α → ℝ) (V : Finset α) :
    Maximal (G.induce (V : Set α)).IsIndepSet
      {x : (V : Set α) | (x : α) ∈ greedyMinWeightMIS G w V} :=
  maximal_induce_of_dominating (greedyMinWeightMIS_props G w V).1
    (greedyMinWeightMIS_props G w V).2.1 (greedyMinWeightMIS_props G w V).2.2

/-- On a finite vertex type, `greedyMinWeightMIS G w Finset.univ` is a maximal independent set. -/
theorem maximal_isIndepSet_greedyMinWeightMIS_univ [Fintype α] [DecidableEq α] (G : SimpleGraph α)
    [DecidableRel G.Adj] (w : α → ℝ) :
    Maximal G.IsIndepSet (greedyMinWeightMIS G w Finset.univ : Set α) :=
  maximal_of_dominating_univ (greedyMinWeightMIS_props G w Finset.univ).2.1
    (greedyMinWeightMIS_props G w Finset.univ).2.2

/-- Unconstrained minimum-weight independent-set triviality on `clusteringConflictGraph K Z U`:
when all computation-plus-communication vertex weights `clusteringVertexWeight Ecomp Ecom` are
strictly positive, the empty schedule strictly achieves smaller total weight than every nonempty
conflict-free uplink schedule. -/
theorem empty_clustering_strict_min_weight_of_pos {Ecomp : U → ℝ} {Ecom : K × Z × U → ℝ}
    (hw : ∀ v, 0 < clusteringVertexWeight Ecomp Ecom v) :
    (clusteringConflictGraph K Z U).IsIndepSet ((∅ : Finset (K × Z × U)) : Set (K × Z × U)) ∧
      ∀ Γ : Finset (K × Z × U), Γ.Nonempty →
        (∑ v ∈ (∅ : Finset (K × Z × U)), clusteringVertexWeight Ecomp Ecom v) <
          ∑ v ∈ Γ, clusteringVertexWeight Ecomp Ecom v :=
  ⟨by simp [SimpleGraph.isIndepSet_iff],
    fun _ hΓ ↦ by simpa using Finset.sum_pos (fun v _ ↦ hw v) hΓ⟩

private def c4UplinkRate (k : Fin 2) (_ : Fin 1) (u : Fin 2) : ℝ :=
  if k = 0 then (if u = 0 then 2 else 2 / 3) else (if u = 0 then 2 / 3 else 2 / 199)

private def c4Ecom (v : Fin 2 × Fin 1 × Fin 2) : ℝ :=
  commEnergy 1 (txDuration 1 (c4UplinkRate v.1 v.2.1 v.2.2))

/-- Genuine 2-UAV, 1-RRB, 2-UD clustering counterexample: all associations meet the positive
coverage threshold, positive computation and communication energies induce clustering weights
`1, 2, 2, 100` on the 4-cycle conflict graph, both `{(0,0,0), (1,0,1)}` and `{(0,0,1), (1,0,0)}`
are maximal independent sets of size `Z * K = 2`, yet `greedyMinWeightMIS` uniquely selects the
weight-`101` schedule whereas the alternative maximal independent set has weight `4 < 101`. -/
theorem greedy_clustering_suboptimal_counterexample :
    ∃ (R_ul : Fin 2 → Fin 1 → Fin 2 → ℝ) (Ecomp : Fin 2 → ℝ)
      (Ecom : Fin 2 × Fin 1 × Fin 2 → ℝ) (M₁ M₂ : Finset (Fin 2 × Fin 1 × Fin 2)),
      let G := clusteringConflictGraph (Fin 2) (Fin 1) (Fin 2)
      let w := clusteringVertexWeight Ecomp Ecom
      (∀ u, 0 < Ecomp u) ∧ (∀ v, 0 < Ecom v) ∧
        SatisfiesUplinkCoverage Finset.univ R_ul (1 / 100) ∧
        Maximal G.IsIndepSet (M₁ : Set (Fin 2 × Fin 1 × Fin 2)) ∧
        Maximal G.IsIndepSet (M₂ : Set (Fin 2 × Fin 1 × Fin 2)) ∧
        G.IsNIndepSet 2 M₁ ∧ G.IsNIndepSet 2 M₂ ∧ greedyMinWeightMIS G w Finset.univ = M₁ ∧
        (∑ v ∈ M₁, w v) = 101 ∧ (∑ v ∈ M₂, w v) = 4 ∧ (∑ v ∈ M₂, w v) < ∑ v ∈ M₁, w v := by
  let G := clusteringConflictGraph (Fin 2) (Fin 1) (Fin 2)
  let Ecomp : Fin 2 → ℝ := fun _ ↦ 1 / 2
  let w := clusteringVertexWeight Ecomp c4Ecom
  let M₁ : Finset (Fin 2 × Fin 1 × Fin 2) := {(0, 0, 0), (1, 0, 1)}
  let M₂ : Finset (Fin 2 × Fin 1 × Fin 2) := {(0, 0, 1), (1, 0, 0)}
  have hS1 : (∑ v ∈ M₁, w v) = 101 := by
    have hne : ((0 : Fin 2), (0 : Fin 1), (0 : Fin 2)) ≠ (1, 0, 1) := by decide
    simp only [M₁, Finset.sum_pair hne]
    norm_num [w, clusteringVertexWeight_def, Ecomp, c4Ecom, c4UplinkRate, commEnergy_def,
      txDuration_def]
  have hS2 : (∑ v ∈ M₂, w v) = 4 := by
    have hne : ((0 : Fin 2), (0 : Fin 1), (1 : Fin 2)) ≠ (1, 0, 0) := by decide
    simp only [M₂, Finset.sum_pair hne]
    norm_num [w, clusteringVertexWeight_def, Ecomp, c4Ecom, c4UplinkRate, commEnergy_def,
      txDuration_def]
  refine ⟨c4UplinkRate, Ecomp, c4Ecom, M₁, M₂, fun _ ↦ by norm_num [Ecomp], ?_, ?_,
    maximal_of_dominating_univ (by decide) (by decide),
    maximal_of_dominating_univ (by decide) (by decide), by decide, by decide, ?_, hS1, hS2,
    by linarith⟩
  · rintro ⟨k, z, u⟩; fin_cases k <;> fin_cases z <;> fin_cases u <;>
      norm_num [c4Ecom, c4UplinkRate, commEnergy_def, txDuration_def]
  · rw [satisfiesUplinkCoverage_iff]; rintro ⟨k, z, u⟩ _
    fin_cases k <;> fin_cases z <;> fin_cases u <;> norm_num [c4UplinkRate]
  · have hUniv : (Finset.univ : Finset (Fin 2 × Fin 1 × Fin 2)).Nonempty :=
      ⟨(0, 0, 0), Finset.mem_univ _⟩
    have hPick1 : pickMinWeightVertex w Finset.univ hUniv = (0, 0, 0) := by
      apply pickMinWeightVertex_eq_of_strict_min hUniv (Finset.mem_univ _)
      rintro ⟨k, z, u⟩ _ hne; fin_cases k <;> fin_cases z <;> fin_cases u
      · exact (hne rfl).elim
      all_goals norm_num [w, clusteringVertexWeight_def, Ecomp, c4Ecom, c4UplinkRate,
        commEnergy_def, txDuration_def]
    rw [greedyMinWeightMIS_of_nonempty G w hUniv, hPick1]
    have hF1 : (Finset.univ : Finset (Fin 2 × Fin 1 × Fin 2)).filter
        (fun u ↦ u ≠ (0, 0, 0) ∧ ¬ G.Adj (0, 0, 0) u) = {(1, 0, 1)} := by decide
    rw [hF1]
    have hSing : ({(1, 0, 1)} : Finset (Fin 2 × Fin 1 × Fin 2)).Nonempty :=
      Finset.singleton_nonempty _
    have hPick2 : pickMinWeightVertex w {(1, 0, 1)} hSing = (1, 0, 1) :=
      Finset.mem_singleton.1 (pickMinWeightVertex_mem w {(1, 0, 1)} hSing)
    rw [greedyMinWeightMIS_of_nonempty G w hSing, hPick2]
    have hF2 : ({(1, 0, 1)} : Finset (Fin 2 × Fin 1 × Fin 2)).filter
        (fun u ↦ u ≠ (1, 0, 1) ∧ ¬ G.Adj (1, 0, 1) u) = ∅ := by decide
    rw [hF2, greedyMinWeightMIS_empty]; decide

/-- Genuine 1-UAV, 1-RRB, 2-UD hovering-energy counterexample: user `0` has strictly smaller
clustering vertex weight `Ecomp + Ecom` (`1 < 2`), yet its slower uplink rate (`1 < 2`) lengthens
the UAV cluster duration `uavClusterTime` (`3 > 5 / 2`), increasing UAV hovering energy enough
that scheduling user `1` yields strictly lower total network energy (`28 < 32`). -/
theorem variable_uav_hover_energy_counterexample :
    ∃ (R_ul : Fin 1 → Fin 1 → Fin 2 → ℝ) (Tcomp Ecomp : Fin 2 → ℝ)
      (Ecom : Fin 1 × Fin 1 × Fin 2 → ℝ) (phov s Rdl EcomUav : ℝ),
      let Γ₀ : Finset (Fin 1 × Fin 1 × Fin 2) := {(0, 0, 0)}
      let Γ₁ : Finset (Fin 1 × Fin 1 × Fin 2) := {(0, 0, 1)}
      let τ₀ := uavClusterTime ({0} : Finset (Fin 2)) (Finset.singleton_nonempty _) Tcomp
        (fun u ↦ txDuration s (R_ul 0 0 u)) s Rdl
      let τ₁ := uavClusterTime ({1} : Finset (Fin 2)) (Finset.singleton_nonempty _) Tcomp
        (fun u ↦ txDuration s (R_ul 0 0 u)) s Rdl
      let Enet₀ := networkTotalEnergy (Finset.univ : Finset (Fin 1))
        (Finset.univ : Finset (Fin 2))
        (fun _ ↦ uavTotalEnergy 1 (uavHoverEnergy phov τ₀) EcomUav)
        (fun u ↦ if u = 0 then udTotalEnergy 1 (Ecomp 0) (Ecom (0, 0, 0)) else 0)
      let Enet₁ := networkTotalEnergy (Finset.univ : Finset (Fin 1))
        (Finset.univ : Finset (Fin 2))
        (fun _ ↦ uavTotalEnergy 1 (uavHoverEnergy phov τ₁) EcomUav)
        (fun u ↦ if u = 1 then udTotalEnergy 1 (Ecomp 1) (Ecom (0, 0, 1)) else 0)
      0 < phov ∧ 0 < s ∧ 0 < Rdl ∧ 0 < EcomUav ∧
        (∀ u, 0 < Tcomp u) ∧ (∀ u, 0 < Ecomp u) ∧ (∀ v, 0 < Ecom v) ∧
        IsFeasibleP1Schedule Γ₀ R_ul (1 / 2) τ₀ 10 ∧
        IsFeasibleP1Schedule Γ₁ R_ul (1 / 2) τ₁ 10 ∧
        (∑ v ∈ Γ₀, clusteringVertexWeight Ecomp Ecom v) <
          (∑ v ∈ Γ₁, clusteringVertexWeight Ecomp Ecom v) ∧ Enet₁ < Enet₀ := by
  let R_ul : Fin 1 → Fin 1 → Fin 2 → ℝ := fun _ _ u ↦ if u = 0 then 1 else 2
  let Tcomp : Fin 2 → ℝ := fun _ ↦ 1
  let Ecomp : Fin 2 → ℝ := fun u ↦ if u = 0 then 1 / 2 else 1
  let Ecom : Fin 1 × Fin 1 × Fin 2 → ℝ := fun v ↦
    commEnergy (if v.2.2 = 0 then 1 / 2 else 2) (txDuration 1 (R_ul v.1 v.2.1 v.2.2))
  refine ⟨R_ul, Tcomp, Ecomp, Ecom, 10, 1, 1, 1, ?_⟩
  have hτ0 : uavClusterTime ({0} : Finset (Fin 2)) (Finset.singleton_nonempty _) Tcomp
      (fun u ↦ txDuration 1 (R_ul 0 0 u)) 1 1 = 3 := by
    norm_num [uavClusterTime_def, Tcomp, R_ul, txDuration_def]
  have hτ1 : uavClusterTime ({1} : Finset (Fin 2)) (Finset.singleton_nonempty _) Tcomp
      (fun u ↦ txDuration 1 (R_ul 0 0 u)) 1 1 = 5 / 2 := by
    norm_num [uavClusterTime_def, Tcomp, R_ul, txDuration_def]
  have hEcompPos : ∀ u : Fin 2, 0 < Ecomp u := by
    intro u; fin_cases u <;> norm_num [Ecomp]
  have hEcomPos : ∀ v : Fin 1 × Fin 1 × Fin 2, 0 < Ecom v := by
    rintro ⟨k, z, u⟩; fin_cases u <;> norm_num [Ecom, R_ul, commEnergy_def, txDuration_def]
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num,
    fun _ ↦ by norm_num [Tcomp], hEcompPos, hEcomPos, ?_, ?_, ?_, ?_⟩
  · rw [isFeasibleP1Schedule_def, hτ0]
    exact ⟨by simp [isConflictFreeUplinkSchedule_iff],
      by norm_num [satisfiesUplinkCoverage_iff, R_ul], by norm_num [satisfiesLatencyDeadline_iff]⟩
  · rw [isFeasibleP1Schedule_def, hτ1]
    exact ⟨by simp [isConflictFreeUplinkSchedule_iff],
      by norm_num [satisfiesUplinkCoverage_iff, R_ul], by norm_num [satisfiesLatencyDeadline_iff]⟩
  · norm_num [clusteringVertexWeight_def, Ecomp, Ecom, R_ul, commEnergy_def, txDuration_def]
  · rw [hτ0, hτ1]
    norm_num [networkTotalEnergy_def, Fin.sum_univ_one, Fin.sum_univ_two, uavTotalEnergy_def,
      uavHoverEnergy_def, udTotalEnergy_def, Ecomp, Ecom, R_ul, commEnergy_def, txDuration_def]

/-- Literal left-parenthesization `(v.2.2 = v'.2.2 ∧ v.2.1 = v'.2.1) ∨ v.1 = v'.1` of CC1 in
Section V-A (`UAV_V5_archived.tex:710`). -/
def LiteralClusteringCC1 {K Z U : Type*} (v v' : K × Z × U) : Prop :=
  (v.2.2 = v'.2.2 ∧ v.2.1 = v'.2.1) ∨ v.1 = v'.1

theorem literalClusteringCC1_def {K Z U : Type*} (v v' : K × Z × U) :
    LiteralClusteringCC1 v v' = ((v.2.2 = v'.2.2 ∧ v.2.1 = v'.2.1) ∨ v.1 = v'.1) := by
  rfl

/-- Concrete 2-UAV, 2-RRB, 2-UD witness showing that `LiteralClusteringCC1` both misses
conflicts when the same user is assigned to two distinct UAVs on distinct RRBs and falsely
conflicts distinct users assigned to distinct orthogonal RRBs of the same UAV, and that even the
right-parenthesized reading `v.2.2 = v'.2.2 ∧ (v.2.1 = v'.2.1 ∨ v.1 = v'.1)` still misses
same-user conflicts across distinct UAVs and distinct RRBs. -/
theorem literalClusteringCC1_disagrees :
    (∃ v v' : Fin 2 × Fin 2 × Fin 2,
      v ≠ v' ∧ (clusteringConflictGraph (Fin 2) (Fin 2) (Fin 2)).Adj v v' ∧
        v.2.2 = v'.2.2 ∧ ¬ LiteralClusteringCC1 v v') ∧
    (∃ v v' : Fin 2 × Fin 2 × Fin 2,
      v ≠ v' ∧ ¬ (clusteringConflictGraph (Fin 2) (Fin 2) (Fin 2)).Adj v v' ∧
        LiteralClusteringCC1 v v') ∧
    (∃ v v' : Fin 2 × Fin 2 × Fin 2,
      v ≠ v' ∧ (clusteringConflictGraph (Fin 2) (Fin 2) (Fin 2)).Adj v v' ∧
        v.2.2 = v'.2.2 ∧ ¬ (v.2.2 = v'.2.2 ∧ (v.2.1 = v'.2.1 ∨ v.1 = v'.1))) := by
  refine ⟨⟨(0, 0, 0), (1, 1, 0), by decide, by decide, rfl,
      by simp [LiteralClusteringCC1]⟩,
    ⟨(0, 0, 0), (0, 1, 1), by decide, by decide, by simp [LiteralClusteringCC1]⟩,
    ⟨(0, 0, 0), (1, 1, 0), by decide, by decide, rfl, by decide⟩⟩

end Papers.arxiv_2303_00032
