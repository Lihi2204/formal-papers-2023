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

public import PaperLib.Optimization.Combinatorial.TravelingSalesman.Tour
public import Papers.arxiv_2302_02102.Zones

import Mathlib.Tactic.Linarith

/-!
# Zone-Level Average Travel Times, Heuristic Cost Matrix, and Zone Tour-TSP

Formalization of the zone-level Traveling Salesman Problem and customized
zone cost matrix heuristics from Section 3.2 (`lines 146–190`) of Xiaotong Guo, Baichuan Mo, and
Qingyi Wang, *Amazon Last-Mile Delivery Trajectory Prediction Using Hierarchical TSP with Customized
Cost Matrix* (`arXiv:2302.02102`, `main.tex`).

## Main declarations

* **`k`-closest selection API**:
  - `Papers.arxiv_2302_02102.IsAmongKClosestBy`,
    `Papers.arxiv_2302_02102.isAmongKClosestBy_def`,
    `Papers.arxiv_2302_02102.isAmongKClosestBy_iff`,
    `Papers.arxiv_2302_02102.isAmongKClosestBy_iff_card_filter`,
    `Papers.arxiv_2302_02102.isAmongKClosestBy_zero`,
    `Papers.arxiv_2302_02102.isAmongKClosestBy_of_card_le`,
    `Papers.arxiv_2302_02102.IsAmongKClosestBy.le_of_not`.
  - `Papers.arxiv_2302_02102.IsKSmallestSubset`,
    `Papers.arxiv_2302_02102.isKSmallestSubset_def`,
    `Papers.arxiv_2302_02102.isKSmallestSubset_iff`,
    `Papers.arxiv_2302_02102.IsKSmallestSubset.unique_of_injOn`,
    `Papers.arxiv_2302_02102.scoreLexRel`, `Papers.arxiv_2302_02102.kSmallestFinset`,
    `Papers.arxiv_2302_02102.isKSmallestSubset_kSmallestFinset`,
    `Papers.arxiv_2302_02102.kSmallestFinset_eq_filter_of_injOn`.
* **Zone-level average travel time matrix**:
  - `Papers.arxiv_2302_02102.DeliveryInstance.locationStopSet`,
    `Papers.arxiv_2302_02102.DeliveryInstance.avgPairTravelTime`,
    `Papers.arxiv_2302_02102.DeliveryInstance.zoneAvgTravelTime`,
    `Papers.arxiv_2302_02102.DeliveryInstance.zoneAvgTravelTime_self`,
    `Papers.arxiv_2302_02102.DeliveryInstance.zoneAvgTravelTime_zero_succ`,
    `Papers.arxiv_2302_02102.DeliveryInstance.zoneAvgTravelTime_succ_zero`,
    `Papers.arxiv_2302_02102.DeliveryInstance.zoneAvgTravelTime_succ_succ`,
    `Papers.arxiv_2302_02102.DeliveryInstance.zoneAvgTravelTime_nonneg`,
    `Papers.arxiv_2302_02102.tourCost_eq_of_offDiag_eq`.
* **Customized zone cost matrix heuristics (`lines 179–187`)**:
  - `Papers.arxiv_2302_02102.ZoneHeuristicParams`,
    `Papers.arxiv_2302_02102.paperDefaultZoneParams`,
    `Papers.arxiv_2302_02102.DeliveryInstance.zoneCentroidDistFromDepot`,
    `Papers.arxiv_2302_02102.DeliveryInstance.InDepotTopH`,
    `Papers.arxiv_2302_02102.DeliveryInstance.modifiedZoneTravelTime`,
    `Papers.arxiv_2302_02102.DeliveryInstance.zoneAvgTravelTime_le_modifiedZoneTravelTime`,
    `DeliveryInstance.tourCost_modifiedZoneTravelTime_eq_of_isInnerAdjacent`.
* **Zone Tour-TSP (Eqs. 2a–2g) and optimal zone sequence**:
  - `Papers.arxiv_2302_02102.IsZoneTourFeasible`, `Papers.arxiv_2302_02102.IsValidZoneSequence`,
    `Papers.arxiv_2302_02102.anchorZoneCycle`,
    `Papers.arxiv_2302_02102.isDirectedCycle_anchorZoneCycle_iff`,
    `Papers.arxiv_2302_02102.existsUnique_zoneSeq_of_anchoredCycle`,
    `Papers.arxiv_2302_02102.exists_optimal_zoneSeq`,
    `Papers.arxiv_2302_02102.optimalZoneSequence`,
    `Papers.arxiv_2302_02102.optimalZoneSequence_spec`.
* **Concrete non-vacuity and heuristic separation witnesses**:
  - `Papers.arxiv_2302_02102.sampleDeliveryInstance_inDepotTopH`,
    `Papers.arxiv_2302_02102.sampleDeliveryInstance_modifiedZoneTravelTime_0_1`,
    `Papers.arxiv_2302_02102.sampleDeliveryInstance_modifiedZoneTravelTime_1_2`,
    `Papers.arxiv_2302_02102.sampleDeliveryInstance_zoneTour_witness`,
    `Papers.arxiv_2302_02102.heuristic1_alpha_penalty_witness`,
    `Papers.arxiv_2302_02102.heuristic3_gamma_penalty_witness`.

## Source correspondence

* `main.tex` (Section 3.2, `lines 146–190`):
  - Zone-level vertex set `V = {0, 1, ..., n}` and pairwise average travel time `t_{ij}`
    (`lines 148–152`): `Papers.arxiv_2302_02102.DeliveryInstance.locationStopSet`,
    `Papers.arxiv_2302_02102.DeliveryInstance.avgPairTravelTime`,
    `Papers.arxiv_2302_02102.DeliveryInstance.zoneAvgTravelTime`.
  - Tour-TSP cutset ILP formulation (Eqs. 2a–2g, `lines 156–169`):
    `Papers.arxiv_2302_02102.IsZoneTourFeasible` (backed by
    `Optimization.TravelingSalesman.IsTourILPFeasible`).
  - Zone cost matrix modification heuristics 1–3 and grid-searched hyperparameters
    `h = 9`, `α = 1.04`, `β = 3.8`, `γ = 2.5` (`lines 179–187`):
    `Papers.arxiv_2302_02102.ZoneHeuristicParams`,
    `Papers.arxiv_2302_02102.paperDefaultZoneParams`,
    `Papers.arxiv_2302_02102.DeliveryInstance.InDepotTopH`,
    `Papers.arxiv_2302_02102.DeliveryInstance.modifiedZoneTravelTime`.
  - Optimal anchored zone sequence `S^* = (0, s_1, ..., s_n)` (`line 189`):
    `Papers.arxiv_2302_02102.exists_optimal_zoneSeq`,
    `Papers.arxiv_2302_02102.optimalZoneSequence`.

## Formalization Notes

Section 3.2 (`line 182`) refers to Euclidean distances from the depot to each zone without
specifying how stop coordinates are aggregated per zone; `InDepotTopH` measures the Euclidean
distance from `stopCoord 0` to `zoneCentroid z` (`zoneCentroidDistFromDepot`).
-/

public section

namespace Papers.arxiv_2302_02102

open PaperLib

/-! ### `k`-Closest Selection and Extremal Subsets -/

section KClosestSelection

/-- Tie-invariant rank predicate: `x` lies in `S` and strictly fewer than `k` elements of `S`
have strictly smaller `score` than `x`. When `score` is injective on `S`, this selects precisely the
`min k S.card` elements of `S` with smallest `score`. -/
@[expose]
def IsAmongKClosestBy {α : Type*} (S : Finset α) (score : α → ℝ) (k : ℕ) (x : α) : Prop :=
  x ∈ S ∧ Nat.card {y : α // y ∈ S ∧ score y < score x} < k

/-- Definitional equality for `IsAmongKClosestBy`. -/
lemma isAmongKClosestBy_def {α : Type*} (S : Finset α) (score : α → ℝ) (k : ℕ) (x : α) :
    IsAmongKClosestBy S score k x =
      (x ∈ S ∧ Nat.card {y : α // y ∈ S ∧ score y < score x} < k) :=
  rfl

/-- Characterization of `IsAmongKClosestBy`. -/
@[simp, grind =]
lemma isAmongKClosestBy_iff {α : Type*} {S : Finset α} {score : α → ℝ} {k : ℕ} {x : α} :
    IsAmongKClosestBy S score k x ↔
      x ∈ S ∧ Nat.card {y : α // y ∈ S ∧ score y < score x} < k :=
  Iff.rfl

/-- Filter-cardinality characterization of `IsAmongKClosestBy`. -/
lemma isAmongKClosestBy_iff_card_filter {α : Type*} (S : Finset α) (score : α → ℝ) (k : ℕ)
    (x : α) [DecidablePred fun y ↦ score y < score x] :
    IsAmongKClosestBy S score k x ↔
      x ∈ S ∧ (S.filter fun y ↦ score y < score x).card < k := by
  have heq : {y : α // y ∈ S ∧ score y < score x} ≃ ↥(S.filter fun y ↦ score y < score x) :=
    ⟨fun y ↦ ⟨y.1, Finset.mem_filter.mpr y.2⟩,
      fun y ↦ ⟨y.1, Finset.mem_filter.mp y.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  have hcard : Nat.card {y : α // y ∈ S ∧ score y < score x} =
      (S.filter fun y ↦ score y < score x).card := by
    rw [Nat.card_congr heq, Nat.card_eq_fintype_card, Fintype.card_coe]
  rw [isAmongKClosestBy_iff, hcard]

/-- No element is among the `0` closest elements. -/
lemma isAmongKClosestBy_zero {α : Type*} (S : Finset α) (score : α → ℝ) (x : α) :
    ¬ IsAmongKClosestBy S score 0 x := by
  intro h
  exact Nat.not_lt_zero _ h.2

/-- Monotonicity of `IsAmongKClosestBy` in the threshold `k`. -/
lemma IsAmongKClosestBy.mono {α : Type*} {S : Finset α} {score : α → ℝ} {k₁ k₂ : ℕ} {x : α}
    (h : IsAmongKClosestBy S score k₁ x) (hle : k₁ ≤ k₂) :
    IsAmongKClosestBy S score k₂ x :=
  ⟨h.1, lt_of_lt_of_le h.2 hle⟩

/-- If `S.card ≤ k`, every element of `S` satisfies `IsAmongKClosestBy S score k`. -/
lemma isAmongKClosestBy_of_card_le {α : Type*} {S : Finset α} (score : α → ℝ) {k : ℕ}
    (hle : S.card ≤ k) {x : α} (hx : x ∈ S) :
    IsAmongKClosestBy S score k x := by
  classical
  rw [isAmongKClosestBy_iff_card_filter]
  refine ⟨hx, ?_⟩
  have hsub : (S.filter fun y ↦ score y < score x) ⊆ S.erase x := by
    intro y hy
    simp only [Finset.mem_filter] at hy
    exact Finset.mem_erase.mpr ⟨fun heq ↦ lt_irrefl (score x) (heq ▸ hy.2), hy.1⟩
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_erase_of_mem hx] at hcard
  have hpos : 0 < S.card := Finset.card_pos.mpr ⟨x, hx⟩
  omega

/-- Every element in `IsAmongKClosestBy S score k` has score at most that of any element in `S`
failing `IsAmongKClosestBy S score k`. -/
lemma IsAmongKClosestBy.le_of_not {α : Type*} {S : Finset α} {score : α → ℝ} {k : ℕ}
    {a b : α} (ha : IsAmongKClosestBy S score k a) (hb : b ∈ S)
    (hb_not : ¬ IsAmongKClosestBy S score k b) :
    score a ≤ score b := by
  classical
  by_contra! hlt
  apply hb_not
  rw [isAmongKClosestBy_iff_card_filter] at ha ⊢
  refine ⟨hb, lt_of_le_of_lt (Finset.card_le_card ?_) ha.2⟩
  intro y hy
  simp only [Finset.mem_filter] at hy ⊢
  exact ⟨hy.1, hy.2.trans hlt⟩

/-- Predicate expressing that `M` is an exact-size `min k S.card` subset of `S` whose elements all
have `score` at most those in `S` outside `M`. -/
@[expose]
def IsKSmallestSubset {α : Type*} (S : Finset α) (score : α → ℝ) (k : ℕ) (M : Finset α) :
    Prop :=
  M ⊆ S ∧ M.card = min k S.card ∧ ∀ a ∈ M, ∀ b ∈ S, b ∉ M → score a ≤ score b

/-- Definitional equality for `IsKSmallestSubset`. -/
lemma isKSmallestSubset_def {α : Type*} (S : Finset α) (score : α → ℝ) (k : ℕ) (M : Finset α) :
    IsKSmallestSubset S score k M =
      (M ⊆ S ∧ M.card = min k S.card ∧ ∀ a ∈ M, ∀ b ∈ S, b ∉ M → score a ≤ score b) :=
  rfl

/-- Characterization of `IsKSmallestSubset`. -/
@[simp, grind =]
lemma isKSmallestSubset_iff {α : Type*} {S : Finset α} {score : α → ℝ} {k : ℕ} {M : Finset α} :
    IsKSmallestSubset S score k M ↔
      M ⊆ S ∧ M.card = min k S.card ∧ ∀ a ∈ M, ∀ b ∈ S, b ∉ M → score a ≤ score b :=
  Iff.rfl

/-- When `score` is injective on `S`, any two `k`-smallest subsets coincide. -/
lemma IsKSmallestSubset.unique_of_injOn {α : Type*} {S : Finset α} {score : α → ℝ} {k : ℕ}
    {M₁ M₂ : Finset α} (hinj : Set.InjOn score (S : Set α))
    (h₁ : IsKSmallestSubset S score k M₁) (h₂ : IsKSmallestSubset S score k M₂) :
    M₁ = M₂ := by
  classical
  by_contra hne
  have hcardEq : M₁.card = M₂.card := h₁.2.1.trans h₂.2.1.symm
  have hex₁ : (M₁ \ M₂).Nonempty := by
    by_contra hem
    rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hem
    exact hne (Finset.eq_of_subset_of_card_le hem hcardEq.ge)
  have hex₂ : (M₂ \ M₁).Nonempty := by
    by_contra hem
    rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hem
    exact hne (Finset.eq_of_subset_of_card_le hem hcardEq.le).symm
  obtain ⟨a, ha⟩ := hex₁
  obtain ⟨b, hb⟩ := hex₂
  rw [Finset.mem_sdiff] at ha hb
  have hab : score a ≤ score b := h₁.2.2 a ha.1 b (h₂.1 hb.1) hb.2
  have hba : score b ≤ score a := h₂.2.2 b hb.1 a (h₁.1 ha.1) ha.2
  have heq : a = b := hinj (h₁.1 ha.1) (h₂.1 hb.1) (le_antisymm hab hba)
  exact ha.2 (heq ▸ hb.1)

/-- Lexicographic order relation comparing real `score` first and breaking ties by
`LinearOrder α`. -/
def scoreLexRel {α : Type*} [LinearOrder α] (score : α → ℝ) (a b : α) : Prop :=
  score a < score b ∨ (score a = score b ∧ a ≤ b)

/-- Transitivity of `scoreLexRel`. -/
lemma isTrans_scoreLexRel {α : Type*} [LinearOrder α] (score : α → ℝ) :
    IsTrans α (scoreLexRel score) where
  trans a b c hab hbc := by
    rcases hab with hab | ⟨hab, hale⟩ <;> rcases hbc with hbc | ⟨hbc, hble⟩
    · exact Or.inl (hab.trans hbc)
    · exact Or.inl (lt_of_lt_of_eq hab hbc)
    · exact Or.inl (lt_of_eq_of_lt hab hbc)
    · exact Or.inr ⟨hab.trans hbc, hale.trans hble⟩

/-- Antisymmetry of `scoreLexRel`. -/
lemma antisymm_scoreLexRel {α : Type*} [LinearOrder α] (score : α → ℝ) :
    Std.Antisymm (scoreLexRel score) where
  antisymm a b hab hba := by
    rcases hab with hlt1 | ⟨heq1, hale⟩ <;> rcases hba with hlt2 | ⟨heq2, hble⟩
    · exact False.elim (lt_asymm hlt1 hlt2)
    · exact False.elim (hlt1.ne heq2.symm)
    · exact False.elim (hlt2.ne heq1.symm)
    · exact le_antisymm hale hble

/-- Totality of `scoreLexRel`. -/
lemma total_scoreLexRel {α : Type*} [LinearOrder α] (score : α → ℝ) :
    Std.Total (scoreLexRel score) where
  total a b := by
    rcases lt_trichotomy (score a) (score b) with hlt | heq | hgt
    · exact Or.inl (Or.inl hlt)
    · rcases le_total a b with hle | hge
      · exact Or.inl (Or.inr ⟨heq, hle⟩)
      · exact Or.inr (Or.inr ⟨heq.symm, hge⟩)
    · exact Or.inr (Or.inl hgt)

/-- Canonical `min k S.card` smallest-score subset of `S` (breaking ties by `LinearOrder α`). -/
noncomputable def kSmallestFinset {α : Type*} [LinearOrder α] (S : Finset α) (score : α → ℝ)
    (k : ℕ) : Finset α :=
  let _ : DecidableRel (scoreLexRel score) := Classical.decRel _
  let _ : IsTrans α (scoreLexRel score) := isTrans_scoreLexRel score
  let _ : Std.Antisymm (scoreLexRel score) := antisymm_scoreLexRel score
  let _ : Std.Total (scoreLexRel score) := total_scoreLexRel score
  ((S.sort (scoreLexRel score)).take k).toFinset

/-- `kSmallestFinset S score k` satisfies `IsKSmallestSubset S score k`. -/
lemma isKSmallestSubset_kSmallestFinset {α : Type*} [LinearOrder α] (S : Finset α)
    (score : α → ℝ) (k : ℕ) :
    IsKSmallestSubset S score k (kSmallestFinset S score k) := by
  let _ : DecidableRel (scoreLexRel score) := Classical.decRel _
  let _ : IsTrans α (scoreLexRel score) := isTrans_scoreLexRel score
  let _ : Std.Antisymm (scoreLexRel score) := antisymm_scoreLexRel score
  let _ : Std.Total (scoreLexRel score) := total_scoreLexRel score
  set L : List α := S.sort (scoreLexRel score)
  have hL_nodup : L.Nodup := S.sort_nodup (scoreLexRel score)
  have hL_len : L.length = S.card := S.length_sort (scoreLexRel score)
  have hL_pair : L.Pairwise (scoreLexRel score) := S.pairwise_sort (scoreLexRel score)
  have htake_nd : (L.take k).Nodup := hL_nodup.sublist (List.take_sublist k L)
  change IsKSmallestSubset S score k (L.take k).toFinset
  refine ⟨?_, ?_, ?_⟩
  · intro a ha
    rw [List.mem_toFinset] at ha
    exact (S.mem_sort (scoreLexRel score)).mp (List.mem_of_mem_take ha)
  · rw [List.toFinset_card_of_nodup htake_nd, List.length_take, hL_len]
  · intro a ha b hbS hbNot
    rw [List.mem_toFinset] at ha
    rw [List.mem_toFinset] at hbNot
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
    have hbL : b ∈ L := (S.mem_sort (scoreLexRel score)).mpr hbS
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hbL
    have hi_take : i < min k L.length := by simpa [List.length_take] using hi
    have hi_L : i < L.length := lt_of_lt_of_le hi_take (Nat.min_le_right _ _)
    have hij : i < j := by
      by_contra! hji
      have hj_take : j < (L.take k).length := by
        rw [List.length_take]
        exact lt_of_le_of_lt hji hi_take
      have hget : (L.take k)[j]'hj_take = L[j]'hj := List.getElem_take
      exact hbNot (hget ▸ List.getElem_mem hj_take)
    have hrel : scoreLexRel score (L[i]'hi_L) (L[j]'hj) :=
      (List.pairwise_iff_getElem.mp hL_pair) i j hi_L hj hij
    have hget_eq : (L.take k)[i]'hi = L[i]'hi_L := List.getElem_take
    rw [hget_eq]
    rcases hrel with hlt | ⟨heq, _⟩
    · exact hlt.le
    · exact heq.le

/-- `kSmallestFinset S score k` is contained in `S`. -/
lemma kSmallestFinset_subset {α : Type*} [LinearOrder α] (S : Finset α) (score : α → ℝ) (k : ℕ) :
    kSmallestFinset S score k ⊆ S :=
  (isKSmallestSubset_kSmallestFinset S score k).1

/-- Cardinality of `kSmallestFinset S score k` equals `min k S.card`. -/
lemma card_kSmallestFinset {α : Type*} [LinearOrder α] (S : Finset α) (score : α → ℝ) (k : ℕ) :
    (kSmallestFinset S score k).card = min k S.card :=
  (isKSmallestSubset_kSmallestFinset S score k).2.1

/-- Elements of `kSmallestFinset S score k` have score at most any element of `S` outside it. -/
lemma le_of_mem_kSmallestFinset {α : Type*} [LinearOrder α] {S : Finset α} {score : α → ℝ}
    {k : ℕ} {a b : α} (ha : a ∈ kSmallestFinset S score k)
    (hbS : b ∈ S) (hbNot : b ∉ kSmallestFinset S score k) :
    score a ≤ score b :=
  (isKSmallestSubset_kSmallestFinset S score k).2.2 a ha b hbS hbNot

/-- Under `Set.InjOn score S`, `kSmallestFinset S score k` coincides with
`S.filter (IsAmongKClosestBy S score k)`. -/
lemma kSmallestFinset_eq_filter_of_injOn {α : Type*} [LinearOrder α] {S : Finset α}
    {score : α → ℝ} (hinj : Set.InjOn score (S : Set α)) (k : ℕ)
    [DecidablePred (IsAmongKClosestBy S score k)] :
    kSmallestFinset S score k = S.filter (IsAmongKClosestBy S score k) := by
  classical
  have hspec := isKSmallestSubset_kSmallestFinset S score k
  set M := kSmallestFinset S score k
  ext x
  rw [Finset.mem_filter]
  constructor
  · intro hxM
    have hxS : x ∈ S := hspec.1 hxM
    refine ⟨hxS, ?_⟩
    rw [isAmongKClosestBy_iff_card_filter]
    refine ⟨hxS, ?_⟩
    have hsub : (S.filter fun y ↦ score y < score x) ⊆ M.erase x := by
      intro y hy
      simp only [Finset.mem_filter] at hy
      refine Finset.mem_erase.mpr ⟨fun heq ↦ lt_irrefl (score x) (heq ▸ hy.2), ?_⟩
      by_contra hyM
      have hle := hspec.2.2 x hxM y hy.1 hyM
      exact not_le_of_gt hy.2 hle
    have hcard_le := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem hxM] at hcard_le
    have hMpos : 0 < M.card := Finset.card_pos.mpr ⟨x, hxM⟩
    have hMk : M.card ≤ k := hspec.2.1 ▸ Nat.min_le_left k S.card
    omega
  · rintro ⟨hxS, hxK⟩
    by_contra hxM
    rw [isAmongKClosestBy_iff_card_filter] at hxK
    have hsub : M ⊆ S.filter fun y ↦ score y < score x := by
      intro y hyM
      refine Finset.mem_filter.mpr ⟨hspec.1 hyM, ?_⟩
      have hle := hspec.2.2 y hyM x hxS hxM
      have hne : y ≠ x := fun heq ↦ hxM (heq ▸ hyM)
      exact lt_of_le_of_ne hle fun heq ↦ hne (hinj (hspec.1 hyM) hxS heq)
    have hcard_le := Finset.card_le_card hsub
    have hM_lt_S : M.card < S.card := by
      rw [← Finset.card_sdiff_add_card_eq_card hspec.1]
      have hsdiff_pos : 0 < (S \ M).card :=
        Finset.card_pos.mpr ⟨x, Finset.mem_sdiff.mpr ⟨hxS, hxM⟩⟩
      omega
    have hMcard : M.card = min k S.card := hspec.2.1
    omega

end KClosestSelection

/-! ### Zone-Level Average Travel Time Matrix -/

section ZoneAvgTravelTime

namespace DeliveryInstance

/-- Stop finset associated with each zone-level vertex `u : Fin (I.numZones + 1)`: `{0}` for the
depot `INIT` (`u = 0`) and `I.zoneStopSet z` for zone `u = z.succ`. -/
@[expose]
def locationStopSet (I : DeliveryInstance) (u : Fin (I.numZones + 1)) :
    Finset (Fin (I.numStops + 1)) :=
  Fin.cases {0} I.zoneStopSet u

/-- Definitional equality for `locationStopSet`. -/
lemma locationStopSet_def (I : DeliveryInstance) (u : Fin (I.numZones + 1)) :
    I.locationStopSet u = Fin.cases {0} I.zoneStopSet u :=
  rfl

@[simp]
lemma locationStopSet_zero (I : DeliveryInstance) :
    I.locationStopSet 0 = {0} :=
  rfl

@[simp]
lemma locationStopSet_succ (I : DeliveryInstance) (z : Fin I.numZones) :
    I.locationStopSet z.succ = I.zoneStopSet z :=
  rfl

/-- Under `I.IsNonemptyZones`, every zone-level vertex `u` has a nonempty stop set. -/
lemma locationStopSet_nonempty {I : DeliveryInstance} (h : I.IsNonemptyZones)
    (u : Fin (I.numZones + 1)) :
    (I.locationStopSet u).Nonempty := by
  induction u using Fin.cases with
  | zero => simp
  | succ z => exact h z

/-- Distinct zone-level vertices have disjoint stop sets. -/
lemma pairwise_disjoint_locationStopSet (I : DeliveryInstance) :
    Pairwise (Function.onFun Disjoint I.locationStopSet) := by
  intro u₁ u₂ hne
  induction u₁ using Fin.cases <;> induction u₂ using Fin.cases
  · exact False.elim (hne rfl)
  · simp [Function.onFun]
  · simp [Function.onFun]
  · exact I.pairwise_disjoint_zoneStopSet (fun heq ↦ hne (congrArg Fin.succ heq))

/-- The union of `I.locationStopSet u` over all `u : Fin (I.numZones + 1)` equals `Finset.univ`.
-/
lemma biUnion_locationStopSet_eq_univ (I : DeliveryInstance) :
    (Finset.univ : Finset (Fin (I.numZones + 1))).biUnion I.locationStopSet = Finset.univ := by
  ext v
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true]
  induction v using Fin.cases with
  | zero => exact ⟨0, by simp⟩
  | succ s => exact ⟨(I.stopZone s).succ, by simp⟩

/-- Average pairwise travel time from stop set `A` to stop set `B`. -/
@[expose]
noncomputable def avgPairTravelTime (I : DeliveryInstance)
    (A B : Finset (Fin (I.numStops + 1))) : ℝ :=
  (∑ a ∈ A, ∑ b ∈ B, I.stopTravelTime a b) / ((A.card : ℝ) * (B.card : ℝ))

/-- Definitional equality for `avgPairTravelTime`. -/
lemma avgPairTravelTime_def (I : DeliveryInstance) (A B : Finset (Fin (I.numStops + 1))) :
    I.avgPairTravelTime A B =
      (∑ a ∈ A, ∑ b ∈ B, I.stopTravelTime a b) / ((A.card : ℝ) * (B.card : ℝ)) :=
  rfl

/-- If `I.stopTravelTime` is nonnegative, then `avgPairTravelTime` is nonnegative. -/
lemma avgPairTravelTime_nonneg (I : DeliveryInstance)
    (ht : ∀ a b, 0 ≤ I.stopTravelTime a b) (A B : Finset (Fin (I.numStops + 1))) :
    0 ≤ I.avgPairTravelTime A B := by
  rw [avgPairTravelTime_def I]
  exact div_nonneg (Finset.sum_nonneg fun a _ ↦ Finset.sum_nonneg fun b _ ↦ ht a b)
    (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))

/-- Lower bound on `avgPairTravelTime` when every pairwise travel time is at least `c`. -/
lemma le_avgPairTravelTime_of_forall_le (I : DeliveryInstance)
    {A B : Finset (Fin (I.numStops + 1))} (hA : A.Nonempty) (hB : B.Nonempty) {c : ℝ}
    (hc : ∀ a ∈ A, ∀ b ∈ B, c ≤ I.stopTravelTime a b) :
    c ≤ I.avgPairTravelTime A B := by
  have hden : 0 < (A.card : ℝ) * (B.card : ℝ) :=
    mul_pos (Nat.cast_pos.mpr (Finset.card_pos.mpr hA))
      (Nat.cast_pos.mpr (Finset.card_pos.mpr hB))
  rw [avgPairTravelTime_def, le_div_iff₀ hden]
  calc
    c * ((A.card : ℝ) * (B.card : ℝ)) = ∑ _a ∈ A, ∑ _b ∈ B, c := by
      simp [Finset.sum_const, nsmul_eq_mul]
      ring
    _ ≤ ∑ a ∈ A, ∑ b ∈ B, I.stopTravelTime a b :=
      Finset.sum_le_sum fun a ha ↦ Finset.sum_le_sum fun b hb ↦ hc a ha b hb

/-- Upper bound on `avgPairTravelTime` when every pairwise travel time is at most `c`. -/
lemma avgPairTravelTime_le_of_forall_le (I : DeliveryInstance)
    {A B : Finset (Fin (I.numStops + 1))} (hA : A.Nonempty) (hB : B.Nonempty) {c : ℝ}
    (hc : ∀ a ∈ A, ∀ b ∈ B, I.stopTravelTime a b ≤ c) :
    I.avgPairTravelTime A B ≤ c := by
  have hden : 0 < (A.card : ℝ) * (B.card : ℝ) :=
    mul_pos (Nat.cast_pos.mpr (Finset.card_pos.mpr hA))
      (Nat.cast_pos.mpr (Finset.card_pos.mpr hB))
  rw [avgPairTravelTime_def, div_le_iff₀ hden]
  calc
    ∑ a ∈ A, ∑ b ∈ B, I.stopTravelTime a b ≤ ∑ _a ∈ A, ∑ _b ∈ B, c :=
      Finset.sum_le_sum fun a ha ↦ Finset.sum_le_sum fun b hb ↦ hc a ha b hb
    _ = c * ((A.card : ℝ) * (B.card : ℝ)) := by
      simp [Finset.sum_const, nsmul_eq_mul]
      ring

/-- Zone-level travel time matrix `t : Matrix (Fin (I.numZones + 1)) (Fin (I.numZones + 1)) ℝ`,
defined as `0` on the diagonal `u = v` and as the average pairwise travel time between
`I.locationStopSet u` and `I.locationStopSet v` for `u ≠ v`. -/
@[expose]
noncomputable def zoneAvgTravelTime (I : DeliveryInstance) :
    Matrix (Fin (I.numZones + 1)) (Fin (I.numZones + 1)) ℝ :=
  Matrix.of fun u v ↦
    if u = v then 0 else I.avgPairTravelTime (I.locationStopSet u) (I.locationStopSet v)

/-- Definitional equality for `zoneAvgTravelTime`. -/
lemma zoneAvgTravelTime_def (I : DeliveryInstance) :
    I.zoneAvgTravelTime = Matrix.of (fun u v ↦
      if u = v then 0 else I.avgPairTravelTime (I.locationStopSet u) (I.locationStopSet v)) :=
  rfl

@[simp, grind =]
lemma zoneAvgTravelTime_apply (I : DeliveryInstance) (u v : Fin (I.numZones + 1)) :
    I.zoneAvgTravelTime u v =
      if u = v then 0 else I.avgPairTravelTime (I.locationStopSet u) (I.locationStopSet v) :=
  rfl

/-- Self-travel-time on the diagonal vanishes in `zoneAvgTravelTime`. -/
lemma zoneAvgTravelTime_self (I : DeliveryInstance) (u : Fin (I.numZones + 1)) :
    I.zoneAvgTravelTime u u = 0 := by
  rw [zoneAvgTravelTime_apply I]
  simp

/-- Travel time from the depot `0` to zone `z.succ` is the average travel time from `0` to all
stops in `I.zoneStopSet z`. -/
lemma zoneAvgTravelTime_zero_succ (I : DeliveryInstance) (z : Fin I.numZones) :
    I.zoneAvgTravelTime 0 z.succ =
      (∑ s ∈ I.zoneStopSet z, I.stopTravelTime 0 s) / (I.zoneStopSet z).card := by
  rw [zoneAvgTravelTime_apply I]
  simp [avgPairTravelTime_def I, (Fin.succ_ne_zero z).symm]

/-- Travel time from zone `z.succ` to the depot `0` is the average travel time from all stops in
`I.zoneStopSet z` to `0`. -/
lemma zoneAvgTravelTime_succ_zero (I : DeliveryInstance) (z : Fin I.numZones) :
    I.zoneAvgTravelTime z.succ 0 =
      (∑ s ∈ I.zoneStopSet z, I.stopTravelTime s 0) / (I.zoneStopSet z).card := by
  rw [zoneAvgTravelTime_apply I]
  simp [avgPairTravelTime_def I, Fin.succ_ne_zero z]

/-- Travel time between distinct zones `z₁ ≠ z₂` is the average travel time over all stop pairs
in `I.zoneStopSet z₁ × I.zoneStopSet z₂`. -/
lemma zoneAvgTravelTime_succ_succ (I : DeliveryInstance) {z₁ z₂ : Fin I.numZones}
    (hne : z₁ ≠ z₂) :
    I.zoneAvgTravelTime z₁.succ z₂.succ =
      (∑ a ∈ I.zoneStopSet z₁, ∑ b ∈ I.zoneStopSet z₂, I.stopTravelTime a b) /
        (((I.zoneStopSet z₁).card : ℝ) * ((I.zoneStopSet z₂).card : ℝ)) := by
  have hne' : z₁.succ ≠ z₂.succ := fun h ↦ hne (Fin.succ_inj.mp h)
  rw [zoneAvgTravelTime_apply I]
  simp [avgPairTravelTime_def I, hne']

/-- Nonnegativity of `I.zoneAvgTravelTime` under nonnegative `I.stopTravelTime`. -/
lemma zoneAvgTravelTime_nonneg (I : DeliveryInstance)
    (ht : ∀ a b, 0 ≤ I.stopTravelTime a b) (u v : Fin (I.numZones + 1)) :
    0 ≤ I.zoneAvgTravelTime u v := by
  rw [zoneAvgTravelTime_apply]
  split_ifs
  · exact le_rfl
  · exact I.avgPairTravelTime_nonneg ht _ _

end DeliveryInstance

/-- Changing only diagonal entries of a cost matrix does not affect `tourCost t x` when `x` has
zero diagonal. -/
theorem tourCost_eq_of_offDiag_eq {V R : Type*} [Fintype V] [NonUnitalNonAssocSemiring R]
    {t t' x : Matrix V V R} (hdiag : Optimization.TravelingSalesman.HasZeroDiagonal x)
    (hoff : ∀ i j, i ≠ j → t i j = t' i j) :
    Optimization.TravelingSalesman.tourCost t x =
      Optimization.TravelingSalesman.tourCost t' x := by
  rw [Optimization.TravelingSalesman.tourCost_def, Optimization.TravelingSalesman.tourCost_def]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hij : i = j
  · subst hij
    rw [hdiag i, mul_zero, mul_zero]
  · rw [hoff i j hij]

end ZoneAvgTravelTime

/-! ### Customized Zone Cost Matrix Heuristics (`lines 179–187`) -/

section CustomizedCostMatrix

/-- Hyperparameters `(h, α, β, γ)` for the three zone-level cost-matrix modification heuristics of
Section 3.2 (`lines 181–187`). -/
@[ext]
structure ZoneHeuristicParams where
  /-- Number of closest zones from the depot exempted from the first-zone penalty `α`. -/
  h : ℕ
  /-- Multiplicative penalty factor `α` applied to `t_{0i}` outside the top `h` depot zones. -/
  α : ℝ
  /-- Multiplicative penalty factor `β` applied between zones of different major zone IDs. -/
  β : ℝ
  /-- Multiplicative penalty factor `γ` applied within a major zone when inner diff `≠ 1`. -/
  γ : ℝ

/-- Finalized grid-search hyperparameters from Section 3.2 (`line 187`): `h = 9`, `α = 1.04`,
`β = 3.8`, `γ = 2.5`. -/
@[expose]
def paperDefaultZoneParams : ZoneHeuristicParams :=
  ⟨9, 1.04, 3.8, 2.5⟩

namespace DeliveryInstance

/-- Euclidean distance from the initial delivery station (`stopCoord 0`) to the centroid of zone
`z`. -/
@[expose]
noncomputable def zoneCentroidDistFromDepot (I : DeliveryInstance) (z : Fin I.numZones) : ℝ :=
  dist (I.stopCoord 0) (I.zoneCentroid z)

/-- Definitional equality for `zoneCentroidDistFromDepot`. -/
lemma zoneCentroidDistFromDepot_def (I : DeliveryInstance) (z : Fin I.numZones) :
    I.zoneCentroidDistFromDepot z = dist (I.stopCoord 0) (I.zoneCentroid z) :=
  rfl

/-- Heuristic 1 exemption predicate: zone `z` lies within either the `h` closest zones from the
initial station regarding travel times `t_{0, z}` or the `h` closest zones regarding Euclidean
distances. -/
@[expose]
def InDepotTopH (I : DeliveryInstance) (h : ℕ) (z : Fin I.numZones) : Prop :=
  IsAmongKClosestBy Finset.univ (fun w : Fin I.numZones ↦ I.zoneAvgTravelTime 0 w.succ) h z ∨
    IsAmongKClosestBy Finset.univ I.zoneCentroidDistFromDepot h z

/-- Definitional equality for `InDepotTopH`. -/
lemma inDepotTopH_def (I : DeliveryInstance) (h : ℕ) (z : Fin I.numZones) :
    I.InDepotTopH h z =
      (IsAmongKClosestBy Finset.univ (fun w : Fin I.numZones ↦ I.zoneAvgTravelTime 0 w.succ) h z ∨
        IsAmongKClosestBy Finset.univ I.zoneCentroidDistFromDepot h z) :=
  rfl

/-- Characterization of `InDepotTopH`. -/
@[simp, grind =]
lemma inDepotTopH_iff (I : DeliveryInstance) (h : ℕ) (z : Fin I.numZones) :
    I.InDepotTopH h z ↔
      IsAmongKClosestBy Finset.univ (fun w : Fin I.numZones ↦ I.zoneAvgTravelTime 0 w.succ) h z ∨
        IsAmongKClosestBy Finset.univ I.zoneCentroidDistFromDepot h z :=
  Iff.of_eq (inDepotTopH_def I h z)

/-- If `I.numZones ≤ h`, every zone satisfies `InDepotTopH I h z`. -/
lemma inDepotTopH_of_numZones_le {I : DeliveryInstance} {h : ℕ} (hle : I.numZones ≤ h)
    (z : Fin I.numZones) :
    I.InDepotTopH h z :=
  Or.inl <| isAmongKClosestBy_of_card_le _ (by simpa using hle) (Finset.mem_univ z)

/-- No zone satisfies `InDepotTopH I 0 z`. -/
lemma not_inDepotTopH_zero (I : DeliveryInstance) (z : Fin I.numZones) :
    ¬ I.InDepotTopH 0 z := by
  rw [inDepotTopH_iff I]
  simp

/-- Customized zone travel-time matrix applying Heuristics 1–3 (`lines 181–185`) with parameters
`p : ZoneHeuristicParams` to `I.zoneAvgTravelTime`. -/
@[expose]
noncomputable def modifiedZoneTravelTime (I : DeliveryInstance) (p : ZoneHeuristicParams) :
    Matrix (Fin (I.numZones + 1)) (Fin (I.numZones + 1)) ℝ :=
  let _ : DecidablePred (I.InDepotTopH p.h) := Classical.decPred _
  Matrix.of fun u v ↦
    Fin.cases
      (Fin.cases 0
        (fun z ↦
          if I.InDepotTopH p.h z then I.zoneAvgTravelTime 0 z.succ
          else I.zoneAvgTravelTime 0 z.succ * p.α)
        v)
      (fun z₁ ↦
        Fin.cases (I.zoneAvgTravelTime z₁.succ 0)
          (fun z₂ ↦
            if z₁ = z₂ then 0
            else if ¬ IsSameMajorZone (I.zoneId z₁) (I.zoneId z₂) then
              I.zoneAvgTravelTime z₁.succ z₂.succ * p.β
            else if ¬ HasInnerDiffOne (I.zoneId z₁).inner (I.zoneId z₂).inner then
              I.zoneAvgTravelTime z₁.succ z₂.succ * p.γ
            else I.zoneAvgTravelTime z₁.succ z₂.succ)
          v)
      u

private lemma modifiedZoneTravelTime_apply_eq (I : DeliveryInstance) (p : ZoneHeuristicParams)
    (u v : Fin (I.numZones + 1)) :
    I.modifiedZoneTravelTime p u v =
      (let _ : DecidablePred (I.InDepotTopH p.h) := Classical.decPred _
      Fin.cases
        (Fin.cases 0
          (fun z ↦
            if I.InDepotTopH p.h z then I.zoneAvgTravelTime 0 z.succ
            else I.zoneAvgTravelTime 0 z.succ * p.α)
          v)
        (fun z₁ ↦
          Fin.cases (I.zoneAvgTravelTime z₁.succ 0)
            (fun z₂ ↦
              if z₁ = z₂ then 0
              else if ¬ IsSameMajorZone (I.zoneId z₁) (I.zoneId z₂) then
                I.zoneAvgTravelTime z₁.succ z₂.succ * p.β
              else if ¬ HasInnerDiffOne (I.zoneId z₁).inner (I.zoneId z₂).inner then
                I.zoneAvgTravelTime z₁.succ z₂.succ * p.γ
              else I.zoneAvgTravelTime z₁.succ z₂.succ)
            v)
        u) :=
  rfl

/-- Diagonal entries of `modifiedZoneTravelTime` vanish. -/
@[simp]
lemma modifiedZoneTravelTime_self (I : DeliveryInstance) (p : ZoneHeuristicParams)
    (u : Fin (I.numZones + 1)) :
    I.modifiedZoneTravelTime p u u = 0 := by
  rw [modifiedZoneTravelTime_apply_eq I]
  induction u using Fin.cases with
  | zero => simp
  | succ z => simp

/-- Depot-to-zone entry when `I.InDepotTopH p.h z` holds: unmodified travel time `t_{0, z}`. -/
lemma modifiedZoneTravelTime_zero_succ_of_inTopH (I : DeliveryInstance) (p : ZoneHeuristicParams)
    {z : Fin I.numZones} (hz : I.InDepotTopH p.h z) :
    I.modifiedZoneTravelTime p 0 z.succ = I.zoneAvgTravelTime 0 z.succ := by
  rw [modifiedZoneTravelTime_apply_eq I]
  simp only [Fin.cases_zero, Fin.cases_succ, ite_eq_left_iff]
  intro hnot
  exact False.elim (hnot hz)

/-- Depot-to-zone entry when `¬ I.InDepotTopH p.h z`: penalized travel time `t_{0, z} * p.α`. -/
lemma modifiedZoneTravelTime_zero_succ_of_not_inTopH (I : DeliveryInstance)
    (p : ZoneHeuristicParams) {z : Fin I.numZones} (hz : ¬ I.InDepotTopH p.h z) :
    I.modifiedZoneTravelTime p 0 z.succ = I.zoneAvgTravelTime 0 z.succ * p.α := by
  rw [modifiedZoneTravelTime_apply_eq I]
  simp only [Fin.cases_zero, Fin.cases_succ, ite_eq_right_iff]
  intro h
  exact False.elim (hz h)

/-- Return-to-depot entry `t_{z, 0}` is unmodified. -/
@[simp]
lemma modifiedZoneTravelTime_succ_zero (I : DeliveryInstance) (p : ZoneHeuristicParams)
    (z : Fin I.numZones) :
    I.modifiedZoneTravelTime p z.succ 0 = I.zoneAvgTravelTime z.succ 0 := by
  rw [modifiedZoneTravelTime_apply_eq I]
  simp

/-- Inter-zone entry across distinct major zones is penalized by `p.β` (Heuristic 2). -/
lemma modifiedZoneTravelTime_succ_succ_of_not_sameMajor (I : DeliveryInstance)
    (p : ZoneHeuristicParams) {z₁ z₂ : Fin I.numZones}
    (hmaj : ¬ IsSameMajorZone (I.zoneId z₁) (I.zoneId z₂)) :
    I.modifiedZoneTravelTime p z₁.succ z₂.succ = I.zoneAvgTravelTime z₁.succ z₂.succ * p.β := by
  have hne : z₁ ≠ z₂ := fun heq ↦ hmaj (heq ▸ IsSameMajorZone.refl _)
  rw [modifiedZoneTravelTime_apply_eq I]
  simp only [Fin.cases_succ, hne, ↓reduceIte, hmaj, not_false_eq_true]

/-- Inter-zone entry within the same major zone with inner difference `≠ 1` (for `z₁ ≠ z₂`) is
penalized by `p.γ` (Heuristic 3). -/
lemma modifiedZoneTravelTime_succ_succ_of_sameMajor_not_diffOne (I : DeliveryInstance)
    (p : ZoneHeuristicParams) {z₁ z₂ : Fin I.numZones} (hne : z₁ ≠ z₂)
    (hmaj : IsSameMajorZone (I.zoneId z₁) (I.zoneId z₂))
    (hdiff : ¬ HasInnerDiffOne (I.zoneId z₁).inner (I.zoneId z₂).inner) :
    I.modifiedZoneTravelTime p z₁.succ z₂.succ = I.zoneAvgTravelTime z₁.succ z₂.succ * p.γ := by
  rw [modifiedZoneTravelTime_apply_eq I]
  simp only [Fin.cases_succ, hne, ↓reduceIte, hmaj, not_true_eq_false, hdiff,
    not_false_eq_true]

/-- Inner-adjacent inter-zone entry (`IsInnerAdjacent`) is unmodified (for `z₁ ≠ z₂`, which follows
automatically from irreflexivity of `IsInnerAdjacent`). -/
lemma modifiedZoneTravelTime_succ_succ_of_isInnerAdjacent (I : DeliveryInstance)
    (p : ZoneHeuristicParams) {z₁ z₂ : Fin I.numZones}
    (hadj : IsInnerAdjacent (I.zoneId z₁) (I.zoneId z₂)) :
    I.modifiedZoneTravelTime p z₁.succ z₂.succ = I.zoneAvgTravelTime z₁.succ z₂.succ := by
  have hne : z₁ ≠ z₂ := fun heq ↦ IsInnerAdjacent.irrefl (I.zoneId z₁) (heq ▸ hadj)
  unfold modifiedZoneTravelTime
  simp only [Matrix.of_apply, Fin.cases_succ, hne, ↓reduceIte, hadj.isSameMajorZone,
    not_true_eq_false, hadj.2]

/-- Under nonnegative stop travel times and nonnegative penalty parameters,
`I.modifiedZoneTravelTime p` is entrywise nonnegative. -/
lemma modifiedZoneTravelTime_nonneg (I : DeliveryInstance) (p : ZoneHeuristicParams)
    (ht : ∀ a b, 0 ≤ I.stopTravelTime a b) (hα : 0 ≤ p.α) (hβ : 0 ≤ p.β) (hγ : 0 ≤ p.γ)
    (u v : Fin (I.numZones + 1)) :
    0 ≤ I.modifiedZoneTravelTime p u v := by
  induction u using Fin.cases with
  | zero =>
    induction v using Fin.cases with
    | zero => simp
    | succ z =>
      by_cases hz : I.InDepotTopH p.h z
      · rw [modifiedZoneTravelTime_zero_succ_of_inTopH I p hz]
        exact I.zoneAvgTravelTime_nonneg ht 0 z.succ
      · rw [modifiedZoneTravelTime_zero_succ_of_not_inTopH I p hz]
        exact mul_nonneg (I.zoneAvgTravelTime_nonneg ht 0 z.succ) hα
  | succ z₁ =>
    induction v using Fin.cases with
    | zero =>
      rw [modifiedZoneTravelTime_succ_zero]
      exact I.zoneAvgTravelTime_nonneg ht z₁.succ 0
    | succ z₂ =>
      by_cases hne : z₁ = z₂
      · subst hne; simp
      · by_cases hmaj : IsSameMajorZone (I.zoneId z₁) (I.zoneId z₂)
        · by_cases hdiff : HasInnerDiffOne (I.zoneId z₁).inner (I.zoneId z₂).inner
          · rw [modifiedZoneTravelTime_succ_succ_of_isInnerAdjacent I p ⟨hmaj, hdiff⟩]
            exact I.zoneAvgTravelTime_nonneg ht z₁.succ z₂.succ
          · rw [modifiedZoneTravelTime_succ_succ_of_sameMajor_not_diffOne I p hne hmaj hdiff]
            exact mul_nonneg (I.zoneAvgTravelTime_nonneg ht z₁.succ z₂.succ) hγ
        · rw [modifiedZoneTravelTime_succ_succ_of_not_sameMajor I p hmaj]
          exact mul_nonneg (I.zoneAvgTravelTime_nonneg ht z₁.succ z₂.succ) hβ

/-- Under nonnegative stop travel times and penalty factors `≥ 1`, every entry of
`I.modifiedZoneTravelTime p` dominates `I.zoneAvgTravelTime`. -/
lemma zoneAvgTravelTime_le_modifiedZoneTravelTime (I : DeliveryInstance) (p : ZoneHeuristicParams)
    (ht : ∀ a b, 0 ≤ I.stopTravelTime a b) (hα : 1 ≤ p.α) (hβ : 1 ≤ p.β) (hγ : 1 ≤ p.γ)
    (u v : Fin (I.numZones + 1)) :
    I.zoneAvgTravelTime u v ≤ I.modifiedZoneTravelTime p u v := by
  induction u using Fin.cases with
  | zero =>
    induction v using Fin.cases with
    | zero => simp
    | succ z =>
      by_cases hz : I.InDepotTopH p.h z
      · rw [modifiedZoneTravelTime_zero_succ_of_inTopH I p hz]
      · rw [modifiedZoneTravelTime_zero_succ_of_not_inTopH I p hz]
        exact le_mul_of_one_le_right (I.zoneAvgTravelTime_nonneg ht 0 z.succ) hα
  | succ z₁ =>
    induction v using Fin.cases with
    | zero => rw [modifiedZoneTravelTime_succ_zero]
    | succ z₂ =>
      by_cases hne : z₁ = z₂
      · subst hne; simp
      · by_cases hmaj : IsSameMajorZone (I.zoneId z₁) (I.zoneId z₂)
        · by_cases hdiff : HasInnerDiffOne (I.zoneId z₁).inner (I.zoneId z₂).inner
          · rw [modifiedZoneTravelTime_succ_succ_of_isInnerAdjacent I p ⟨hmaj, hdiff⟩]
          · rw [modifiedZoneTravelTime_succ_succ_of_sameMajor_not_diffOne I p hne hmaj hdiff]
            exact le_mul_of_one_le_right (I.zoneAvgTravelTime_nonneg ht z₁.succ z₂.succ) hγ
        · rw [modifiedZoneTravelTime_succ_succ_of_not_sameMajor I p hmaj]
          exact le_mul_of_one_le_right (I.zoneAvgTravelTime_nonneg ht z₁.succ z₂.succ) hβ

/-- Under nonnegative stop travel times and penalty factors `≥ 1`, the modified zone tour cost
is at least the unmodified average zone tour cost for every Tour-LP feasible (and in particular
every Tour-ILP feasible) matrix `x`. -/
theorem tourCost_modifiedZoneTravelTime_ge_zoneAvgTravelTime (I : DeliveryInstance)
    (p : ZoneHeuristicParams) (ht : ∀ a b, 0 ≤ I.stopTravelTime a b)
    (hα : 1 ≤ p.α) (hβ : 1 ≤ p.β) (hγ : 1 ≤ p.γ)
    {x : Matrix (Fin (I.numZones + 1)) (Fin (I.numZones + 1)) ℝ}
    (hx : Optimization.TravelingSalesman.IsTourLPFeasible x) :
    Optimization.TravelingSalesman.tourCost I.zoneAvgTravelTime x ≤
      Optimization.TravelingSalesman.tourCost (I.modifiedZoneTravelTime p) x := by
  rw [Optimization.TravelingSalesman.tourCost_def, Optimization.TravelingSalesman.tourCost_def]
  refine Finset.sum_le_sum fun u _ ↦ Finset.sum_le_sum fun v _ ↦ ?_
  have hx0 : 0 ≤ x u v := ((UnitCommitment.isUnitBoxMatrix_iff x).mp hx.2.2.2.2 u v).1
  exact mul_le_mul_of_nonneg_right
    (I.zoneAvgTravelTime_le_modifiedZoneTravelTime p ht hα hβ hγ u v) hx0

private lemma zipWith_modifiedZoneTravelTime_eq (I : DeliveryInstance) (p : ZoneHeuristicParams) :
    ∀ (z₀ : Fin I.numZones) (rest : List (Fin I.numZones)),
      (z₀ :: rest).IsChain (fun a b ↦ IsInnerAdjacent (I.zoneId a) (I.zoneId b)) →
      (List.zipWith (fun i j ↦ I.modifiedZoneTravelTime p i j)
          (z₀.succ :: rest.map Fin.succ) (rest.map Fin.succ)).sum =
        (List.zipWith (fun i j ↦ I.zoneAvgTravelTime i j)
          (z₀.succ :: rest.map Fin.succ) (rest.map Fin.succ)).sum
  | _, [], _ => rfl
  | z₀, z₁ :: ts, hadj => by
    rw [List.isChain_cons_cons] at hadj
    simp only [List.map_cons, List.zipWith_cons_cons, List.sum_cons,
      modifiedZoneTravelTime_succ_succ_of_isInnerAdjacent I p hadj.1,
      zipWith_modifiedZoneTravelTime_eq I p z₁ ts hadj.2]

private lemma getLast_anchorZoneCycle {n : ℕ} (z₀ : Fin n) (rest : List (Fin n)) :
    (0 :: (z₀ :: rest).map Fin.succ).getLast (List.cons_ne_nil _ _) =
      ((z₀ :: rest).getLast (List.cons_ne_nil _ _)).succ := by
  rw [List.map_cons, List.getLast_cons (List.cons_ne_nil _ _)]
  induction rest generalizing z₀ with
  | nil => rfl
  | cons z₁ ts ih =>
    simpa only [List.map_cons, List.getLast_cons (List.cons_ne_nil _ _)] using ih z₁

/-- When `I.numZones ≤ p.h`, if every consecutive zone transition in a zone sequence `zoneSeq`
satisfies `IsInnerAdjacent`, then the modified zone tour cost equals the unmodified zone tour
cost. -/
theorem tourCost_modifiedZoneTravelTime_eq_of_isInnerAdjacent (I : DeliveryInstance)
    (p : ZoneHeuristicParams) (hle : I.numZones ≤ p.h) {zoneSeq : List (Fin I.numZones)}
    (hadj : zoneSeq.IsChain fun z₁ z₂ ↦ IsInnerAdjacent (I.zoneId z₁) (I.zoneId z₂)) :
    Optimization.TravelingSalesman.tourListCost (I.modifiedZoneTravelTime p)
        (0 :: zoneSeq.map Fin.succ) =
      Optimization.TravelingSalesman.tourListCost I.zoneAvgTravelTime
        (0 :: zoneSeq.map Fin.succ) := by
  cases zoneSeq with
  | nil => simp [Optimization.TravelingSalesman.tourListCost_def]
  | cons z₀ rest =>
    have hne : (0 :: (z₀ :: rest).map Fin.succ) ≠ [] := List.cons_ne_nil _ _
    rw [Optimization.TravelingSalesman.tourListCost_eq_sum_chain_add_closing _ hne]
    rw [Optimization.TravelingSalesman.tourListCost_eq_sum_chain_add_closing _ hne]
    have hlast : (0 :: (z₀ :: rest).map Fin.succ).getLast hne =
        ((z₀ :: rest).getLast (List.cons_ne_nil _ _)).succ :=
      getLast_anchorZoneCycle z₀ rest
    have hhead : (0 :: (z₀ :: rest).map Fin.succ).head hne = 0 := rfl
    rw [hlast, hhead, modifiedZoneTravelTime_succ_zero]
    congr 1
    simp only [List.map_cons, List.tail_cons, List.zipWith_cons_cons, List.sum_cons,
      modifiedZoneTravelTime_zero_succ_of_inTopH I p (I.inDepotTopH_of_numZones_le hle z₀)]
    congr 1
    exact zipWith_modifiedZoneTravelTime_eq I p z₀ rest hadj

end DeliveryInstance

end CustomizedCostMatrix

/-! ### Zone Tour-TSP and Anchored Cycle Extraction -/

section ZoneTourTSP

/-- Zone-level Tour-TSP ILP feasibility on `Fin (I.numZones + 1)` (Eqs. 2b–2g, `lines 162–167`). -/
@[expose]
def IsZoneTourFeasible (I : DeliveryInstance)
    (x : Matrix (Fin (I.numZones + 1)) (Fin (I.numZones + 1)) ℝ) : Prop :=
  Optimization.TravelingSalesman.IsTourILPFeasible x

/-- Definitional equality for `IsZoneTourFeasible`. -/
lemma isZoneTourFeasible_def (I : DeliveryInstance)
    (x : Matrix (Fin (I.numZones + 1)) (Fin (I.numZones + 1)) ℝ) :
    IsZoneTourFeasible I x = Optimization.TravelingSalesman.IsTourILPFeasible x :=
  rfl

/-- Characterization of `IsZoneTourFeasible`. -/
@[simp, grind =]
lemma isZoneTourFeasible_iff (I : DeliveryInstance)
    {x : Matrix (Fin (I.numZones + 1)) (Fin (I.numZones + 1)) ℝ} :
    IsZoneTourFeasible I x ↔ Optimization.TravelingSalesman.IsTourILPFeasible x :=
  Iff.of_eq (isZoneTourFeasible_def I x)

/-- A zone sequence `zoneSeq : List (Fin I.numZones)` is valid when it visits each of the
`I.numZones` delivery zones exactly once (`Nodup` and length `I.numZones`). -/
@[expose]
def IsValidZoneSequence (I : DeliveryInstance) (zoneSeq : List (Fin I.numZones)) : Prop :=
  zoneSeq.Nodup ∧ zoneSeq.length = I.numZones

/-- Definitional equality for `IsValidZoneSequence`. -/
lemma isValidZoneSequence_def (I : DeliveryInstance) (zoneSeq : List (Fin I.numZones)) :
    IsValidZoneSequence I zoneSeq = (zoneSeq.Nodup ∧ zoneSeq.length = I.numZones) :=
  rfl

/-- Characterization of `IsValidZoneSequence`. -/
@[simp, grind =]
lemma isValidZoneSequence_iff (I : DeliveryInstance) {zoneSeq : List (Fin I.numZones)} :
    IsValidZoneSequence I zoneSeq ↔ zoneSeq.Nodup ∧ zoneSeq.length = I.numZones :=
  Iff.of_eq (isValidZoneSequence_def I zoneSeq)

/-- A list `zoneSeq : List (Fin I.numZones)` satisfies `IsValidZoneSequence` if and only if it is
a permutation of `List.finRange I.numZones`. -/
lemma isValidZoneSequence_iff_perm (I : DeliveryInstance) {zoneSeq : List (Fin I.numZones)} :
    IsValidZoneSequence I zoneSeq ↔ zoneSeq.Perm (List.finRange I.numZones) := by
  rw [isValidZoneSequence_iff]
  constructor
  · rintro ⟨hnd, hlen⟩
    have hfinset : zoneSeq.toFinset = Finset.univ := by
      apply Finset.eq_univ_of_card
      rw [List.toFinset_card_of_nodup hnd, hlen, Fintype.card_fin]
    refine (List.perm_ext_iff_of_nodup hnd (List.nodup_finRange _)).mpr fun z ↦ ?_
    rw [← List.mem_toFinset, hfinset]
    simp [List.mem_finRange]
  · intro hperm
    exact ⟨hperm.nodup_iff.mpr (List.nodup_finRange _),
      hperm.length_eq.trans List.length_finRange⟩

/-- Every zone `z : Fin I.numZones` appears in any valid zone sequence. -/
lemma IsValidZoneSequence.mem {I : DeliveryInstance} {zoneSeq : List (Fin I.numZones)}
    (h : IsValidZoneSequence I zoneSeq) (z : Fin I.numZones) :
    z ∈ zoneSeq :=
  ((isValidZoneSequence_iff_perm I).mp h).mem_iff.mpr (List.mem_finRange z)

/-- Anchors a list of zone indices `zoneSeq : List (Fin n)` at the initial station `0` to form
`(0, s₁, ..., sₙ) : List (Fin (n + 1))`. -/
@[expose]
def anchorZoneCycle (n : ℕ) (zoneSeq : List (Fin n)) : List (Fin (n + 1)) :=
  0 :: zoneSeq.map Fin.succ

lemma anchorZoneCycle_def (n : ℕ) (zoneSeq : List (Fin n)) :
    anchorZoneCycle n zoneSeq = 0 :: zoneSeq.map Fin.succ :=
  rfl

@[simp]
lemma anchorZoneCycle_length (n : ℕ) (zoneSeq : List (Fin n)) :
    (anchorZoneCycle n zoneSeq).length = zoneSeq.length + 1 := by
  simp [anchorZoneCycle_def]

@[simp]
lemma anchorZoneCycle_head? (n : ℕ) (zoneSeq : List (Fin n)) :
    (anchorZoneCycle n zoneSeq).head? = some 0 :=
  rfl

/-- `anchorZoneCycle n zoneSeq` is a spanning directed cycle starting at `0` in
`(⊤ : Digraph (Fin (n + 1))).loopless` if and only if `1 ≤ n` and `zoneSeq` is `Nodup` of length
`n`. -/
theorem isDirectedCycle_anchorZoneCycle_iff (n : ℕ) (zoneSeq : List (Fin n)) :
    ((⊤ : Digraph (Fin (n + 1))).loopless.IsDirectedCycle (anchorZoneCycle n zoneSeq) ∧
      (anchorZoneCycle n zoneSeq).length = Fintype.card (Fin (n + 1)) ∧
      (anchorZoneCycle n zoneSeq).head? = some 0) ↔
      1 ≤ n ∧ zoneSeq.Nodup ∧ zoneSeq.length = n := by
  constructor
  · rintro ⟨hC, hlen, _⟩
    have hcard2 := hC.two_le_length_of_isLoopless (Digraph.isLoopless_loopless ⊤)
    simp only [anchorZoneCycle_length, Fintype.card_fin] at hlen hcard2
    have hnd : zoneSeq.Nodup :=
      (List.nodup_map_iff (Fin.succ_injective n)).mp (List.nodup_cons.mp hC.nodup).2
    exact ⟨by omega, hnd, by omega⟩
  · rintro ⟨hn, hnd, hlen⟩
    have hCnd : (anchorZoneCycle n zoneSeq).Nodup := by
      rw [anchorZoneCycle_def, List.nodup_cons]
      refine ⟨?_, hnd.map (Fin.succ_injective n)⟩
      simp [Fin.succ_ne_zero]
    have hchain : (anchorZoneCycle n zoneSeq).IsChain (⊤ : Digraph (Fin (n + 1))).loopless.Adj := by
      rw [List.isChain_iff_getElem]
      intro i hi
      refine (Digraph.loopless_adj ⊤ _ _).mpr ⟨trivial, fun heq ↦ ?_⟩
      have hidx : (⟨i, by omega⟩ : Fin (anchorZoneCycle n zoneSeq).length) = ⟨i + 1, hi⟩ :=
        (List.nodup_iff_injective_getElem.mp hCnd) heq
      have hval : i = i + 1 := Fin.mk.inj hidx
      omega
    have hne : anchorZoneCycle n zoneSeq ≠ [] := List.cons_ne_nil _ _
    have hclose : (⊤ : Digraph (Fin (n + 1))).loopless.Adj
        ((anchorZoneCycle n zoneSeq).getLast hne) ((anchorZoneCycle n zoneSeq).head hne) := by
      refine (Digraph.loopless_adj ⊤ _ _).mpr ⟨trivial, fun heq ↦ ?_⟩
      cases zoneSeq with
      | nil => simp at hlen; omega
      | cons z zs =>
        have hgl : (anchorZoneCycle n (z :: zs)).getLast hne =
            ((z :: zs).getLast (List.cons_ne_nil _ _)).succ :=
          DeliveryInstance.getLast_anchorZoneCycle z zs
        rw [hgl] at heq
        exact Fin.succ_ne_zero _ heq
    refine ⟨⟨hne, hCnd, hchain, hclose⟩, ?_, rfl⟩
    simp [hlen]

/-- Any spanning directed cycle `C` in `(⊤ : Digraph (Fin (n + 1))).loopless` anchored at `0`
decomposes uniquely as `anchorZoneCycle n zoneSeq` for a `Nodup` list `zoneSeq : List (Fin n)` of
length `n`. -/
theorem existsUnique_zoneSeq_of_anchoredCycle {n : ℕ} {C : List (Fin (n + 1))}
    (hC : (⊤ : Digraph (Fin (n + 1))).loopless.IsDirectedCycle C)
    (hlen : C.length = Fintype.card (Fin (n + 1))) (hhead : C.head? = some 0) :
    ∃! zoneSeq : List (Fin n),
      zoneSeq.Nodup ∧ zoneSeq.length = n ∧ anchorZoneCycle n zoneSeq = C := by
  cases C with
  | nil => simp at hhead
  | cons a rest =>
    have ha : a = 0 := by simpa using hhead
    subst ha
    have hnd_a : (0 : Fin (n + 1)) ∉ rest ∧ rest.Nodup := List.nodup_cons.mp hC.nodup
    have hpred : ∀ x ∈ rest, x ≠ 0 := fun x hx heq ↦ hnd_a.1 (heq ▸ hx)
    let zoneSeq : List (Fin n) := rest.pmap Fin.pred hpred
    have hmap : zoneSeq.map Fin.succ = rest := by
      refine List.ext_getElem (by simp [zoneSeq]) fun i hi _ ↦ ?_
      simp [zoneSeq, Fin.succ_pred]
    have hanchor : anchorZoneCycle n zoneSeq = 0 :: rest := by
      rw [anchorZoneCycle_def, hmap]
    have hnd_z : zoneSeq.Nodup :=
      (List.nodup_map_iff (Fin.succ_injective n)).mp (hmap.symm ▸ hnd_a.2)
    have hlen_z : zoneSeq.length = n := by
      have hlen' : (0 :: rest).length = n + 1 := by simpa using hlen
      have hlen_map : (zoneSeq.map Fin.succ).length = rest.length := congrArg List.length hmap
      rw [List.length_map] at hlen_map
      simp only [List.length_cons] at hlen'
      omega
    refine ⟨zoneSeq, ⟨hnd_z, hlen_z, hanchor⟩, ?_⟩
    rintro zoneSeq' ⟨_, _, heq'⟩
    have hmap' : zoneSeq'.map Fin.succ = rest := by
      have hcons := heq'.trans hanchor.symm
      rw [anchorZoneCycle_def, anchorZoneCycle_def] at hcons
      exact (List.cons.inj hcons).2.trans hmap
    exact List.map_injective_iff.mpr (Fin.succ_injective n) (hmap'.trans hmap.symm)

/-- **Optimal Zone Tour Existence**: whenever `1 ≤ I.numZones`, there
exists a valid zone sequence `zoneSeq` whose anchored cycle `0 :: zoneSeq.map Fin.succ` gives a
Tour-ILP feasible matrix minimizing `tourCost (I.modifiedZoneTravelTime p)` over all feasible
zone tours. -/
theorem exists_optimal_zoneSeq (I : DeliveryInstance) (hpos : 1 ≤ I.numZones)
    (p : ZoneHeuristicParams) :
    ∃ zoneSeq : List (Fin I.numZones),
      IsValidZoneSequence I zoneSeq ∧
      IsZoneTourFeasible I
        (Optimization.TravelingSalesman.cycleToMatrix (anchorZoneCycle I.numZones zoneSeq)) ∧
      Optimization.TravelingSalesman.tourCost (I.modifiedZoneTravelTime p)
          (Optimization.TravelingSalesman.cycleToMatrix (anchorZoneCycle I.numZones zoneSeq)) =
        Optimization.TravelingSalesman.tourListCost (I.modifiedZoneTravelTime p)
          (anchorZoneCycle I.numZones zoneSeq) ∧
      ∀ x : Matrix (Fin (I.numZones + 1)) (Fin (I.numZones + 1)) ℝ,
        IsZoneTourFeasible I x →
        Optimization.TravelingSalesman.tourListCost (I.modifiedZoneTravelTime p)
            (anchorZoneCycle I.numZones zoneSeq) ≤
          Optimization.TravelingSalesman.tourCost (I.modifiedZoneTravelTime p) x := by
  have hcard : 2 ≤ Fintype.card (Fin (I.numZones + 1)) := by
    simp; omega
  obtain ⟨CStar, hC, hlen, hhead, hfeas, hcost, hmin⟩ :=
    Optimization.TravelingSalesman.exists_optimal_anchored_directedCycle hcard
      (0 : Fin (I.numZones + 1)) (I.modifiedZoneTravelTime p)
  obtain ⟨zoneSeq, ⟨hnd, hlen_z, hEq⟩, _⟩ :=
    existsUnique_zoneSeq_of_anchoredCycle hC hlen hhead
  subst hEq
  exact ⟨zoneSeq, ⟨hnd, hlen_z⟩, hfeas, hcost, hmin⟩

/-- Canonical optimal zone sequence `S^*` obtained by solving the modified zone-level Tour-TSP. -/
noncomputable def optimalZoneSequence (I : DeliveryInstance) (hpos : 1 ≤ I.numZones)
    (p : ZoneHeuristicParams) : List (Fin I.numZones) :=
  (exists_optimal_zoneSeq I hpos p).choose

/-- Specification of `optimalZoneSequence`: validity, Tour-ILP feasibility, and global optimality
for `I.modifiedZoneTravelTime p`. -/
theorem optimalZoneSequence_spec (I : DeliveryInstance) (hpos : 1 ≤ I.numZones)
    (p : ZoneHeuristicParams) :
    let zoneSeq := optimalZoneSequence I hpos p
    IsValidZoneSequence I zoneSeq ∧
      IsZoneTourFeasible I
        (Optimization.TravelingSalesman.cycleToMatrix (anchorZoneCycle I.numZones zoneSeq)) ∧
      Optimization.TravelingSalesman.tourCost (I.modifiedZoneTravelTime p)
          (Optimization.TravelingSalesman.cycleToMatrix (anchorZoneCycle I.numZones zoneSeq)) =
        Optimization.TravelingSalesman.tourListCost (I.modifiedZoneTravelTime p)
          (anchorZoneCycle I.numZones zoneSeq) ∧
      ∀ x : Matrix (Fin (I.numZones + 1)) (Fin (I.numZones + 1)) ℝ,
        IsZoneTourFeasible I x →
        Optimization.TravelingSalesman.tourListCost (I.modifiedZoneTravelTime p)
            (anchorZoneCycle I.numZones zoneSeq) ≤
          Optimization.TravelingSalesman.tourCost (I.modifiedZoneTravelTime p) x :=
  (exists_optimal_zoneSeq I hpos p).choose_spec

end ZoneTourTSP

/-! ### Concrete Non-Vacuity and Heuristic Separation Witnesses -/

section Witnesses

private lemma sample_filter_eq (z : Fin sampleDeliveryInstance.numZones)
    (a b : Fin sampleDeliveryInstance.numStops)
    (ha : sampleDeliveryInstance.stopZone a = z)
    (hb : sampleDeliveryInstance.stopZone b = z)
    (hother : ∀ s : Fin sampleDeliveryInstance.numStops,
      sampleDeliveryInstance.stopZone s = z → s = a ∨ s = b) :
    Finset.univ.filter (fun s : Fin sampleDeliveryInstance.numStops ↦
      sampleDeliveryInstance.stopZone s = z) = {a, b} := by
  ext s
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
  exact ⟨hother s, fun hs ↦ hs.elim (· ▸ ha) (· ▸ hb)⟩

private lemma sample_zoneStopSet_0_eq :
    Finset.univ.filter (fun s : Fin sampleDeliveryInstance.numStops ↦
      sampleDeliveryInstance.stopZone s = ⟨0, by decide⟩) =
      {⟨0, by decide⟩, ⟨1, by decide⟩} := by
  refine sample_filter_eq ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩ rfl rfl fun s hs ↦ ?_
  rcases s with ⟨si, hsi⟩
  have h6 : sampleDeliveryInstance.numStops = 6 := rfl
  rw [h6] at hsi
  have hval : (sampleDeliveryInstance.stopZone ⟨si, hsi⟩).1 = 0 := congrArg Fin.val hs
  interval_cases si
  · left; rfl
  · right; rfl
  · exfalso; change (1 : ℕ) = 0 at hval; omega
  · exfalso; change (1 : ℕ) = 0 at hval; omega
  · exfalso; change (2 : ℕ) = 0 at hval; omega
  · exfalso; change (2 : ℕ) = 0 at hval; omega

private lemma sample_zoneStopSet_1_eq :
    Finset.univ.filter (fun s : Fin sampleDeliveryInstance.numStops ↦
      sampleDeliveryInstance.stopZone s = ⟨1, by decide⟩) =
      {⟨2, by decide⟩, ⟨3, by decide⟩} := by
  refine sample_filter_eq ⟨1, by decide⟩ ⟨2, by decide⟩ ⟨3, by decide⟩ rfl rfl fun s hs ↦ ?_
  rcases s with ⟨si, hsi⟩
  have h6 : sampleDeliveryInstance.numStops = 6 := rfl
  rw [h6] at hsi
  have hval : (sampleDeliveryInstance.stopZone ⟨si, hsi⟩).1 = 1 := congrArg Fin.val hs
  interval_cases si
  · exfalso; change (0 : ℕ) = 1 at hval; omega
  · exfalso; change (0 : ℕ) = 1 at hval; omega
  · left; rfl
  · right; rfl
  · exfalso; change (2 : ℕ) = 1 at hval; omega
  · exfalso; change (2 : ℕ) = 1 at hval; omega

private lemma sample_zoneStopSet_2_eq :
    Finset.univ.filter (fun s : Fin sampleDeliveryInstance.numStops ↦
      sampleDeliveryInstance.stopZone s = ⟨2, by decide⟩) =
      {⟨4, by decide⟩, ⟨5, by decide⟩} := by
  refine sample_filter_eq ⟨2, by decide⟩ ⟨4, by decide⟩ ⟨5, by decide⟩ rfl rfl fun s hs ↦ ?_
  rcases s with ⟨si, hsi⟩
  have h6 : sampleDeliveryInstance.numStops = 6 := rfl
  rw [h6] at hsi
  have hval : (sampleDeliveryInstance.stopZone ⟨si, hsi⟩).1 = 2 := congrArg Fin.val hs
  interval_cases si
  · exfalso; change (0 : ℕ) = 2 at hval; omega
  · exfalso; change (0 : ℕ) = 2 at hval; omega
  · exfalso; change (1 : ℕ) = 2 at hval; omega
  · exfalso; change (1 : ℕ) = 2 at hval; omega
  · left; rfl
  · right; rfl

private lemma sample_stopTravelTime_eq (i j : Fin 7) :
    sampleDeliveryInstance.stopTravelTime i j = (Int.natAbs ((i : ℤ) - (j : ℤ)) : ℝ) :=
  rfl

/-- Under `paperDefaultZoneParams` (`h = 9`), all 3 zones of `sampleDeliveryInstance` lie within
the top `9` closest zones from the depot (`InDepotTopH`). -/
theorem sampleDeliveryInstance_inDepotTopH (z : Fin sampleDeliveryInstance.numZones) :
    sampleDeliveryInstance.InDepotTopH paperDefaultZoneParams.h z :=
  DeliveryInstance.inDepotTopH_of_numZones_le (by decide) z

/-- In `sampleDeliveryInstance`, zones `0` (`"A-2.2A"`) and `1` (`"A-2.1A"`) are inner-adjacent,
so Heuristic 2/3 leave `modifiedZoneTravelTime` unmodified (`(2 : ℝ)`). -/
theorem sampleDeliveryInstance_modifiedZoneTravelTime_0_1 :
    sampleDeliveryInstance.modifiedZoneTravelTime paperDefaultZoneParams 1 2 =
      sampleDeliveryInstance.zoneAvgTravelTime 1 2 ∧
    sampleDeliveryInstance.modifiedZoneTravelTime paperDefaultZoneParams 1 2 = (2 : ℝ) := by
  let z0 : Fin sampleDeliveryInstance.numZones := ⟨0, by decide⟩
  let z1 : Fin sampleDeliveryInstance.numZones := ⟨1, by decide⟩
  let s0 : Fin sampleDeliveryInstance.numStops := ⟨0, by decide⟩
  let s1 : Fin sampleDeliveryInstance.numStops := ⟨1, by decide⟩
  let s2 : Fin sampleDeliveryInstance.numStops := ⟨2, by decide⟩
  let s3 : Fin sampleDeliveryInstance.numStops := ⟨3, by decide⟩
  have hz0 : sampleDeliveryInstance.zoneId z0 = zoneA2Dot2A := rfl
  have hz1 : sampleDeliveryInstance.zoneId z1 = zoneA2Dot1A := rfl
  have hadj : IsInnerAdjacent (sampleDeliveryInstance.zoneId z0)
      (sampleDeliveryInstance.zoneId z1) := by
    rw [hz0, hz1]
    exact isInnerAdjacent_A2_2A_A2_1A
  have hmod : sampleDeliveryInstance.modifiedZoneTravelTime paperDefaultZoneParams z0.succ z1.succ =
      sampleDeliveryInstance.zoneAvgTravelTime z0.succ z1.succ :=
    DeliveryInstance.modifiedZoneTravelTime_succ_succ_of_isInnerAdjacent
      sampleDeliveryInstance paperDefaultZoneParams hadj
  have h1 : (1 : Fin (sampleDeliveryInstance.numZones + 1)) = z0.succ := rfl
  have h2 : (2 : Fin (sampleDeliveryInstance.numZones + 1)) = z1.succ := rfl
  rw [h1, h2]
  refine ⟨hmod, ?_⟩
  rw [hmod, DeliveryInstance.zoneAvgTravelTime_succ_succ _ (by decide : z0 ≠ z1)]
  rw [DeliveryInstance.sum_zoneStopSet, DeliveryInstance.card_zoneStopSet]
  have h0eq : (Finset.univ.filter fun s : Fin sampleDeliveryInstance.numStops ↦
      sampleDeliveryInstance.stopZone s = z0) = {s0, s1} := sample_zoneStopSet_0_eq
  have h1eq : (Finset.univ.filter fun s : Fin sampleDeliveryInstance.numStops ↦
      sampleDeliveryInstance.stopZone s = z1) = {s2, s3} := sample_zoneStopSet_1_eq
  have hne01 : s0 ≠ s1 := by decide
  have hne23 : s2 ≠ s3 := by decide
  rw [h0eq, Finset.sum_pair hne01, Finset.card_pair hne01]
  simp only [DeliveryInstance.sum_zoneStopSet, DeliveryInstance.card_zoneStopSet, h1eq]
  rw [Finset.sum_pair hne23, Finset.sum_pair hne23, Finset.card_pair hne23]
  have ht02 : sampleDeliveryInstance.stopTravelTime s0.succ s2.succ = 2 :=
    sample_stopTravelTime_eq 1 3 ▸ by norm_num
  have ht03 : sampleDeliveryInstance.stopTravelTime s0.succ s3.succ = 3 :=
    sample_stopTravelTime_eq 1 4 ▸ by norm_num
  have ht12 : sampleDeliveryInstance.stopTravelTime s1.succ s2.succ = 1 :=
    sample_stopTravelTime_eq 2 3 ▸ by norm_num
  have ht13 : sampleDeliveryInstance.stopTravelTime s1.succ s3.succ = 2 :=
    sample_stopTravelTime_eq 2 4 ▸ by norm_num
  rw [ht02, ht03, ht12, ht13]
  norm_num

/-- In `sampleDeliveryInstance`, zones `1` (`"A-2.1A"`) and `2` (`"A-1.1A"`) lie in distinct
major zones, so Heuristic 2 multiplies `zoneAvgTravelTime` by `β = 3.8` (`2 * 3.8 = 38 / 5`). -/
theorem sampleDeliveryInstance_modifiedZoneTravelTime_1_2 :
    sampleDeliveryInstance.modifiedZoneTravelTime paperDefaultZoneParams 2 3 =
      sampleDeliveryInstance.zoneAvgTravelTime 2 3 * 3.8 ∧
    sampleDeliveryInstance.modifiedZoneTravelTime paperDefaultZoneParams 2 3 = (38 / 5 : ℝ) := by
  let z1 : Fin sampleDeliveryInstance.numZones := ⟨1, by decide⟩
  let z2 : Fin sampleDeliveryInstance.numZones := ⟨2, by decide⟩
  let s2 : Fin sampleDeliveryInstance.numStops := ⟨2, by decide⟩
  let s3 : Fin sampleDeliveryInstance.numStops := ⟨3, by decide⟩
  let s4 : Fin sampleDeliveryInstance.numStops := ⟨4, by decide⟩
  let s5 : Fin sampleDeliveryInstance.numStops := ⟨5, by decide⟩
  have hz1 : sampleDeliveryInstance.zoneId z1 = zoneA2Dot1A := rfl
  have hz2 : sampleDeliveryInstance.zoneId z2 = zoneA1Dot1A := rfl
  have hmaj : ¬ IsSameMajorZone (sampleDeliveryInstance.zoneId z1)
      (sampleDeliveryInstance.zoneId z2) := by
    rw [hz1, hz2, isSameMajorZone_iff]
    decide
  have hmod : sampleDeliveryInstance.modifiedZoneTravelTime paperDefaultZoneParams z1.succ z2.succ =
      sampleDeliveryInstance.zoneAvgTravelTime z1.succ z2.succ * 3.8 :=
    DeliveryInstance.modifiedZoneTravelTime_succ_succ_of_not_sameMajor
      sampleDeliveryInstance paperDefaultZoneParams hmaj
  have h2 : (2 : Fin (sampleDeliveryInstance.numZones + 1)) = z1.succ := rfl
  have h3 : (3 : Fin (sampleDeliveryInstance.numZones + 1)) = z2.succ := rfl
  rw [h2, h3]
  refine ⟨hmod, ?_⟩
  rw [hmod, DeliveryInstance.zoneAvgTravelTime_succ_succ _ (by decide : z1 ≠ z2)]
  rw [DeliveryInstance.sum_zoneStopSet, DeliveryInstance.card_zoneStopSet]
  have h1eq : (Finset.univ.filter fun s : Fin sampleDeliveryInstance.numStops ↦
      sampleDeliveryInstance.stopZone s = z1) = {s2, s3} := sample_zoneStopSet_1_eq
  have h2eq : (Finset.univ.filter fun s : Fin sampleDeliveryInstance.numStops ↦
      sampleDeliveryInstance.stopZone s = z2) = {s4, s5} := sample_zoneStopSet_2_eq
  have hne23 : s2 ≠ s3 := by decide
  have hne45 : s4 ≠ s5 := by decide
  rw [h1eq, Finset.sum_pair hne23, Finset.card_pair hne23]
  simp only [DeliveryInstance.sum_zoneStopSet, DeliveryInstance.card_zoneStopSet, h2eq]
  rw [Finset.sum_pair hne45, Finset.sum_pair hne45, Finset.card_pair hne45]
  have ht24 : sampleDeliveryInstance.stopTravelTime s2.succ s4.succ = 2 :=
    sample_stopTravelTime_eq 3 5 ▸ by norm_num
  have ht25 : sampleDeliveryInstance.stopTravelTime s2.succ s5.succ = 3 :=
    sample_stopTravelTime_eq 3 6 ▸ by norm_num
  have ht34 : sampleDeliveryInstance.stopTravelTime s3.succ s4.succ = 1 :=
    sample_stopTravelTime_eq 4 5 ▸ by norm_num
  have ht35 : sampleDeliveryInstance.stopTravelTime s3.succ s5.succ = 2 :=
    sample_stopTravelTime_eq 4 6 ▸ by norm_num
  rw [ht24, ht25, ht34, ht35]
  norm_num

/-- Non-degenerate zone tour witness on `sampleDeliveryInstance`: `optimalZoneSequence` yields a
valid 3-zone permutation anchored at `0` with Tour-ILP feasibility and cost bounded above by the
canonical tour `[0, 1, 2]`. -/
theorem sampleDeliveryInstance_zoneTour_witness :
    let zoneSeq := optimalZoneSequence sampleDeliveryInstance (by decide) paperDefaultZoneParams
    let refSeq : List (Fin sampleDeliveryInstance.numZones) :=
      [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩]
    IsValidZoneSequence sampleDeliveryInstance zoneSeq ∧
      IsZoneTourFeasible sampleDeliveryInstance
        (Optimization.TravelingSalesman.cycleToMatrix
          (anchorZoneCycle sampleDeliveryInstance.numZones zoneSeq)) ∧
      Optimization.TravelingSalesman.tourListCost
          (sampleDeliveryInstance.modifiedZoneTravelTime paperDefaultZoneParams)
          (anchorZoneCycle sampleDeliveryInstance.numZones zoneSeq) ≤
        Optimization.TravelingSalesman.tourListCost
          (sampleDeliveryInstance.modifiedZoneTravelTime paperDefaultZoneParams)
          (anchorZoneCycle sampleDeliveryInstance.numZones refSeq) := by
  intro zoneSeq refSeq
  have hspec := optimalZoneSequence_spec sampleDeliveryInstance (by decide) paperDefaultZoneParams
  have hcyc := (isDirectedCycle_anchorZoneCycle_iff sampleDeliveryInstance.numZones refSeq).mpr
    ⟨by decide, by decide, rfl⟩
  have hC : IsZoneTourFeasible sampleDeliveryInstance
      (Optimization.TravelingSalesman.cycleToMatrix
        (anchorZoneCycle sampleDeliveryInstance.numZones refSeq)) :=
    (Optimization.TravelingSalesman.isTourILPFeasible_cycleToMatrix hcyc.1 hcyc.2.1).1
  have hcost_ref : Optimization.TravelingSalesman.tourCost
      (sampleDeliveryInstance.modifiedZoneTravelTime paperDefaultZoneParams)
      (Optimization.TravelingSalesman.cycleToMatrix
        (anchorZoneCycle sampleDeliveryInstance.numZones refSeq)) =
      Optimization.TravelingSalesman.tourListCost
        (sampleDeliveryInstance.modifiedZoneTravelTime paperDefaultZoneParams)
        (anchorZoneCycle sampleDeliveryInstance.numZones refSeq) :=
    Optimization.TravelingSalesman.tourCost_cycleToMatrix _ hcyc.1.nodup
  exact ⟨hspec.1, hspec.2.1, hcost_ref ▸ hspec.2.2.2 _ hC⟩

/-- Heuristic 1 (`α = 1.04`) separation witness: on `sampleDeliveryInstance` with threshold
`h = 1`, zone `0` (closest to depot with `t_{0, 1} = 3/2` and Euclidean distance `2√2`) is
unmodified whereas zone `1` (`t_{0, 2} = 7/2`, distance `√29`) fails `InDepotTopH` and incurs
factor `1.04`. -/
theorem heuristic1_alpha_penalty_witness :
    let p : ZoneHeuristicParams := ⟨1, 1.04, 3.8, 2.5⟩
    let z0 : Fin sampleDeliveryInstance.numZones := ⟨0, by decide⟩
    let z1 : Fin sampleDeliveryInstance.numZones := ⟨1, by decide⟩
    sampleDeliveryInstance.InDepotTopH p.h z0 ∧
      ¬ sampleDeliveryInstance.InDepotTopH p.h z1 ∧
      sampleDeliveryInstance.modifiedZoneTravelTime p 0 2 =
        sampleDeliveryInstance.zoneAvgTravelTime 0 2 * 1.04 := by
  intro p z0 z1
  let z2 : Fin sampleDeliveryInstance.numZones := ⟨2, by decide⟩
  let s0 : Fin sampleDeliveryInstance.numStops := ⟨0, by decide⟩
  let s1 : Fin sampleDeliveryInstance.numStops := ⟨1, by decide⟩
  let s2 : Fin sampleDeliveryInstance.numStops := ⟨2, by decide⟩
  let s3 : Fin sampleDeliveryInstance.numStops := ⟨3, by decide⟩
  let s4 : Fin sampleDeliveryInstance.numStops := ⟨4, by decide⟩
  let s5 : Fin sampleDeliveryInstance.numStops := ⟨5, by decide⟩
  have h0eq : (Finset.univ.filter fun s : Fin sampleDeliveryInstance.numStops ↦
      sampleDeliveryInstance.stopZone s = z0) = {s0, s1} := sample_zoneStopSet_0_eq
  have h1eq : (Finset.univ.filter fun s : Fin sampleDeliveryInstance.numStops ↦
      sampleDeliveryInstance.stopZone s = z1) = {s2, s3} := sample_zoneStopSet_1_eq
  have h2eq : (Finset.univ.filter fun s : Fin sampleDeliveryInstance.numStops ↦
      sampleDeliveryInstance.stopZone s = z2) = {s4, s5} := sample_zoneStopSet_2_eq
  have hne01 : s0 ≠ s1 := by decide
  have hne23 : s2 ≠ s3 := by decide
  have hne45 : s4 ≠ s5 := by decide
  have ht0 : sampleDeliveryInstance.zoneAvgTravelTime 0 z0.succ = 3 / 2 := by
    rw [DeliveryInstance.zoneAvgTravelTime_zero_succ, DeliveryInstance.sum_zoneStopSet,
      DeliveryInstance.card_zoneStopSet, h0eq, Finset.sum_pair hne01, Finset.card_pair hne01]
    have h00 : sampleDeliveryInstance.stopTravelTime 0 s0.succ = 1 :=
      sample_stopTravelTime_eq 0 1 ▸ by norm_num
    have h01 : sampleDeliveryInstance.stopTravelTime 0 s1.succ = 2 :=
      sample_stopTravelTime_eq 0 2 ▸ by norm_num
    rw [h00, h01]; norm_num
  have ht1 : sampleDeliveryInstance.zoneAvgTravelTime 0 z1.succ = 7 / 2 := by
    rw [DeliveryInstance.zoneAvgTravelTime_zero_succ, DeliveryInstance.sum_zoneStopSet,
      DeliveryInstance.card_zoneStopSet, h1eq, Finset.sum_pair hne23, Finset.card_pair hne23]
    have h02 : sampleDeliveryInstance.stopTravelTime 0 s2.succ = 3 :=
      sample_stopTravelTime_eq 0 3 ▸ by norm_num
    have h03 : sampleDeliveryInstance.stopTravelTime 0 s3.succ = 4 :=
      sample_stopTravelTime_eq 0 4 ▸ by norm_num
    rw [h02, h03]; norm_num
  have ht2 : sampleDeliveryInstance.zoneAvgTravelTime 0 z2.succ = 11 / 2 := by
    rw [DeliveryInstance.zoneAvgTravelTime_zero_succ, DeliveryInstance.sum_zoneStopSet,
      DeliveryInstance.card_zoneStopSet, h2eq, Finset.sum_pair hne45, Finset.card_pair hne45]
    have h04 : sampleDeliveryInstance.stopTravelTime 0 s4.succ = 5 :=
      sample_stopTravelTime_eq 0 5 ▸ by norm_num
    have h05 : sampleDeliveryInstance.stopTravelTime 0 s5.succ = 6 :=
      sample_stopTravelTime_eq 0 6 ▸ by norm_num
    rw [h04, h05]; norm_num
  have hcoord0 : sampleDeliveryInstance.stopCoord 0 = WithLp.toLp 2 ![0, 0] := by
    ext k; fin_cases k <;> rfl
  have hdistSq0 : dist (sampleDeliveryInstance.stopCoord 0)
      (sampleDeliveryInstance.zoneCentroid z0) ^ 2 = 8 := by
    rw [sampleDeliveryInstance_centroids z0, hcoord0, dist_eq_norm,
      EuclideanSpace.norm_sq_eq]
    simp [z0, Fin.sum_univ_two]; norm_num
  have hdistSq1 : dist (sampleDeliveryInstance.stopCoord 0)
      (sampleDeliveryInstance.zoneCentroid z1) ^ 2 = 29 := by
    rw [sampleDeliveryInstance_centroids z1, hcoord0, dist_eq_norm,
      EuclideanSpace.norm_sq_eq]
    simp [z1, Fin.sum_univ_two]; norm_num
  have hdist0_lt_1 : sampleDeliveryInstance.zoneCentroidDistFromDepot z0 <
      sampleDeliveryInstance.zoneCentroidDistFromDepot z1 := by
    change dist (sampleDeliveryInstance.stopCoord 0) (sampleDeliveryInstance.zoneCentroid z0) <
      dist (sampleDeliveryInstance.stopCoord 0) (sampleDeliveryInstance.zoneCentroid z1)
    nlinarith [dist_nonneg (x := sampleDeliveryInstance.stopCoord 0)
      (y := sampleDeliveryInstance.zoneCentroid z0),
      dist_nonneg (x := sampleDeliveryInstance.stopCoord 0)
        (y := sampleDeliveryInstance.zoneCentroid z1)]
  have hin0 : sampleDeliveryInstance.InDepotTopH 1 z0 := by
    classical
    rw [DeliveryInstance.inDepotTopH_iff]
    left
    rw [isAmongKClosestBy_iff_card_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    have hfilt : (Finset.univ.filter fun w : Fin sampleDeliveryInstance.numZones ↦
        sampleDeliveryInstance.zoneAvgTravelTime 0 w.succ <
          sampleDeliveryInstance.zoneAvgTravelTime 0 z0.succ) = ∅ := by
      ext w
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false,
        not_lt]
      rcases w with ⟨wi, hwi⟩
      have hnz : sampleDeliveryInstance.numZones = 3 := rfl
      rw [hnz] at hwi
      interval_cases wi
      · exact le_rfl
      · change sampleDeliveryInstance.zoneAvgTravelTime 0 z0.succ ≤
          sampleDeliveryInstance.zoneAvgTravelTime 0 z1.succ
        linarith [ht0, ht1]
      · change sampleDeliveryInstance.zoneAvgTravelTime 0 z0.succ ≤
          sampleDeliveryInstance.zoneAvgTravelTime 0 z2.succ
        linarith [ht0, ht2]
    rw [hfilt]
    simp
  have hnot1 : ¬ sampleDeliveryInstance.InDepotTopH 1 z1 := by
    classical
    rw [DeliveryInstance.inDepotTopH_iff, not_or]
    refine ⟨?_, ?_⟩
    · rw [isAmongKClosestBy_iff_card_filter]
      rintro ⟨_, hlt⟩
      have h0mem : z0 ∈ Finset.univ.filter fun w : Fin sampleDeliveryInstance.numZones ↦
          sampleDeliveryInstance.zoneAvgTravelTime 0 w.succ <
            sampleDeliveryInstance.zoneAvgTravelTime 0 z1.succ := by
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        linarith [ht0, ht1]
      have h1pos : 1 ≤ (Finset.univ.filter fun w : Fin sampleDeliveryInstance.numZones ↦
          sampleDeliveryInstance.zoneAvgTravelTime 0 w.succ <
            sampleDeliveryInstance.zoneAvgTravelTime 0 z1.succ).card :=
        Finset.card_pos.mpr ⟨z0, h0mem⟩
      omega
    · rw [isAmongKClosestBy_iff_card_filter]
      rintro ⟨_, hlt⟩
      have h0mem : z0 ∈ Finset.univ.filter fun w : Fin sampleDeliveryInstance.numZones ↦
          sampleDeliveryInstance.zoneCentroidDistFromDepot w <
            sampleDeliveryInstance.zoneCentroidDistFromDepot z1 := by
        rw [Finset.mem_filter]
        exact ⟨Finset.mem_univ _, hdist0_lt_1⟩
      have h1pos : 1 ≤ (Finset.univ.filter fun w : Fin sampleDeliveryInstance.numZones ↦
          sampleDeliveryInstance.zoneCentroidDistFromDepot w <
            sampleDeliveryInstance.zoneCentroidDistFromDepot z1).card :=
        Finset.card_pos.mpr ⟨z0, h0mem⟩
      omega
  refine ⟨hin0, hnot1, ?_⟩
  have h2 : (2 : Fin (sampleDeliveryInstance.numZones + 1)) = z1.succ := rfl
  rw [h2]
  exact DeliveryInstance.modifiedZoneTravelTime_zero_succ_of_not_inTopH sampleDeliveryInstance p
    hnot1

/-- Heuristic 3 (`γ = 2.5`) separation witness: for two zones `"A-2.1A"` and `"A-2.2B"` in the
same major zone `"A-2"` whose inner zones have distance `2 ≠ 1`, `modifiedZoneTravelTime`
multiplies the average travel time by `γ = 2.5`. -/
theorem heuristic3_gamma_penalty_witness :
    let z₁ : ZoneId := ⟨⟨"A", 2⟩, innerZone1A⟩
    let z₂ : ZoneId := ⟨⟨"A", 2⟩, innerZone2B⟩
    let I : DeliveryInstance := {
      numZones := 2
      numStops := 2
      zoneId := fun i ↦ if i = 0 then z₁ else z₂
      stopZone := id
      stopTravelTime := Matrix.of fun i j ↦ (Int.natAbs ((i : ℤ) - (j : ℤ)) : ℝ)
      stopCoord := fun _ ↦ 0
      plannedServiceTime := fun _ ↦ 30
      packageDims := fun _ ↦ [(10, 8, 6)]
    }
    I.modifiedZoneTravelTime paperDefaultZoneParams (0 : Fin 2).succ (1 : Fin 2).succ =
      I.zoneAvgTravelTime (0 : Fin 2).succ (1 : Fin 2).succ * 2.5 := by
  intro z₁ z₂ I
  have hmaj : IsSameMajorZone (I.zoneId 0) (I.zoneId 1) := (isSameMajorZone_iff _ _).mpr rfl
  have hdiff : ¬ HasInnerDiffOne (I.zoneId 0).inner (I.zoneId 1).inner :=
    not_hasInnerDiffOne_1A_2B
  have hmod := DeliveryInstance.modifiedZoneTravelTime_succ_succ_of_sameMajor_not_diffOne I
    paperDefaultZoneParams (by decide : (0 : Fin 2) ≠ 1) hmaj hdiff
  simpa [paperDefaultZoneParams] using hmod

end Witnesses

end Papers.arxiv_2302_02102
