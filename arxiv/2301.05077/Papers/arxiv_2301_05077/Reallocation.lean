module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Carlo Filippi, Gianfranco Guastaroba,
   Lorenzo Peirano, and M. Grazia Speranza, "Incorporating time-dependent demand patterns in the
   optimal location of capacitated charging stations", arXiv:2301.05077 (v1),
   https://arxiv.org/abs/2301.05077v1. Original paper copyright (c) 2023 Carlo Filippi,
   Gianfranco Guastaroba, Lorenzo Peirano, and M. Grazia Speranza, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2301_05077.GreedyService
public import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Three-Stage Demand Reallocation Procedure and Service Loss Metrics

This module formalizes the sequential three-stage demand modification and reallocation procedure
evaluating single-period `SP-CFL` deployments `(y, x)` against multi-period arrivals `d`, together
with the percentage statistics `Reall%`, `Lost%`, and `Max Lost%`.

## Main declarations

- `reallocateChunk_props`, `reallocateNode_props`, `periodVacBefore_props`,
  `periodVacBefore_le_of_le`, `sum_period_node_flow_eq_sub`, `pairwise_stage2Types`,
  `pairwise_stage3Stations`, `pairwise_sortedTypesByVacancy`: Priority-ordering verification and
  node/period invariance, monotonicity, and telescoping identities.
- `periodPoolAlloc`, `periodVacInit`, `reallocationDirectServed`, `reallocatedDemand`,
  `lostDemand`, `reallocationPartialAlloc`, `reallPct`, `lostPct`, `maxLostPct`: Node-period
  outputs, induced partial allocation, and `Reall%`, `Lost%`, `Max Lost%` evaluation statistics.

## Source correspondence

- Three-stage sequential demand reallocation procedure, Stage-2/Stage-3 sorting rules, and
  statistics `Reall%`, `Lost%`, and `Max Lost%`: `\label{sec:CompRes}` and
  `\label{t:solutions_1}` (Section 5.3, lines 935–939 and 1046–1062) of `arXiv:2301.05077v1`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2301_05077

/-! ### Three-Stage Greedy Vacancy Allocation and Period Operators -/

section Operators

variable {nI nJ nK : ℕ}

private lemma sum_sub_split (f g h : Fin nJ → Fin nK → ℝ) :
    (∑ j, ∑ k, (f j k - h j k)) = (∑ j, ∑ k, (f j k - g j k)) + ∑ j, ∑ k, (g j k - h j k) := by
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by rw [← Finset.sum_add_distrib]; simp [sub_eq_add_neg]

/-- Single-pool greedy allocation step at charger pool `p = (j', k')`. -/
noncomputable def allocateAtPool (rem : ℝ) (vac : Fin nJ → Fin nK → ℝ) (p : Fin nJ × Fin nK) :
    ℝ × (Fin nJ → Fin nK → ℝ) :=
  let δ := min (max 0 rem) (max 0 (vac p.1 p.2))
  (max 0 rem - δ, fun j' k' ↦ if j' = p.1 ∧ k' = p.2 then vac j' k' - δ else vac j' k')

theorem allocateAtPool_def (rem : ℝ) (vac : Fin nJ → Fin nK → ℝ) (p : Fin nJ × Fin nK) :
    allocateAtPool rem vac p = let δ := min (max 0 rem) (max 0 (vac p.1 p.2))
      (max 0 rem - δ, fun j' k' ↦ if j' = p.1 ∧ k' = p.2 then vac j' k' - δ else vac j' k') := by
  rfl

/-- Sequential greedy allocation across a prioritized list `ps` of charger pools. -/
noncomputable def allocatePools (rem : ℝ) (vac : Fin nJ → Fin nK → ℝ)
    (ps : List (Fin nJ × Fin nK)) : ℝ × (Fin nJ → Fin nK → ℝ) :=
  ps.foldl (fun st p ↦ allocateAtPool st.1 st.2 p) (rem, vac)

theorem allocatePools_def (rem : ℝ) (vac : Fin nJ → Fin nK → ℝ) (ps : List (Fin nJ × Fin nK)) :
    allocatePools rem vac ps = ps.foldl (fun st p ↦ allocateAtPool st.1 st.2 p) (rem, vac) := by
  rfl

private lemma allocateAtPool_props {rem : ℝ} (hrem : 0 ≤ rem)
    {vac : Fin nJ → Fin nK → ℝ} (hvac : ∀ j' k', 0 ≤ vac j' k') (p : Fin nJ × Fin nK) :
    let st := allocateAtPool rem vac p
    (0 ≤ st.1 ∧ st.1 ≤ rem) ∧ (∀ j' k', 0 ≤ st.2 j' k' ∧ st.2 j' k' ≤ vac j' k') ∧
      rem - st.1 = (∑ j', ∑ k', (vac j' k' - st.2 j' k')) ∧
      (0 < st.1 → st.2 p.1 p.2 = 0) ∧ (rem = 0 → st.1 = 0 ∧ st.2 = vac) := by
  dsimp only [allocateAtPool]; rw [max_eq_right hrem, max_eq_right (hvac p.1 p.2)]
  set δ := min rem (vac p.1 p.2); have hδ0 : 0 ≤ δ := le_min hrem (hvac p.1 p.2)
  refine ⟨⟨sub_nonneg.mpr (min_le_left _ _), sub_le_self _ hδ0⟩, fun j' k' ↦ ?_, ?_, ?_, ?_⟩
  · split_ifs with hjk
    · rcases hjk with ⟨rfl, rfl⟩; exact ⟨sub_nonneg.mpr (min_le_right _ _), sub_le_self _ hδ0⟩
    · exact ⟨hvac j' k', le_rfl⟩
  · simp [show ∀ j' k', (vac j' k' - if j' = p.1 ∧ k' = p.2 then vac j' k' - δ else vac j' k') =
      if j' = p.1 then (if k' = p.2 then δ else 0) else 0 from fun j' k' ↦ by
        by_cases hj : j' = p.1 <;> by_cases hk : k' = p.2 <;> simp [hj, hk]]
  · intro _; simp only [and_self, ↓reduceIte]
    rcases min_cases rem (vac p.1 p.2) with ⟨_, _⟩ | ⟨_, _⟩ <;> linarith
  · intro h0; have hδ : δ = 0 := le_antisymm ((min_le_left _ _).trans h0.le) hδ0
    exact ⟨by linarith, by ext j' k'; simp [hδ]⟩

private lemma allocatePools_props (ps : List (Fin nJ × Fin nK)) {rem : ℝ} (hrem : 0 ≤ rem)
    {vac : Fin nJ → Fin nK → ℝ} (hvac : ∀ j' k', 0 ≤ vac j' k') :
    let st := allocatePools rem vac ps
    (0 ≤ st.1 ∧ st.1 ≤ rem) ∧ (∀ j' k', 0 ≤ st.2 j' k' ∧ st.2 j' k' ≤ vac j' k') ∧
      rem - st.1 = (∑ j', ∑ k', (vac j' k' - st.2 j' k')) ∧
      (∀ p ∈ ps, 0 < st.1 → st.2 p.1 p.2 = 0) ∧ (rem = 0 → st.1 = 0 ∧ st.2 = vac) := by
  induction ps generalizing rem vac with
  | nil => simp [allocatePools, hrem, hvac]
  | cons q qs ih =>
      simp only [allocatePools, List.foldl_cons]; have hq := allocateAtPool_props hrem hvac q
      set st1 := allocateAtPool rem vac q
      have hqs := ih hq.1.1 (fun j' k' ↦ (hq.2.1 j' k').1); simp only [allocatePools] at hqs
      set st2 := qs.foldl (fun st p ↦ allocateAtPool st.1 st.2 p) st1
      refine ⟨⟨hqs.1.1, hqs.1.2.trans hq.1.2⟩,
        fun j' k' ↦ ⟨(hqs.2.1 j' k').1, (hqs.2.1 j' k').2.trans (hq.2.1 j' k').2⟩,
        by linarith [hq.2.2.1, hqs.2.2.1, sum_sub_split vac st1.2 st2.2],
        fun p hp hpos ↦ ?_, fun h0 ↦ ?_⟩
      · rcases List.mem_cons.mp hp with rfl | htail
        · exact le_antisymm ((hqs.2.1 p.1 p.2).2.trans
            (hq.2.2.2.1 (lt_of_lt_of_le hpos hqs.1.2)).le) (hqs.2.1 p.1 p.2).1
        · exact hqs.2.2.2.1 p htail hpos
      · rcases hq.2.2.2.2 h0 with ⟨hs1, hv1⟩; rcases hqs.2.2.2.2 hs1 with ⟨hs2, hv2⟩
        exact ⟨hs2, hv2.trans hv1⟩

/-- Same-station alternative charger types `k' ≠ k` sorted in descending order of `vacJ k'`. -/
noncomputable def stage2Types (vacJ : Fin nK → ℝ) (k : Fin nK) : List (Fin nK) :=
  ((List.finRange nK).filter (· ≠ k)).mergeSort
    (fun k₁ k₂ ↦ @decide (vacJ k₂ ≤ vacJ k₁) (Classical.propDecidable _))

theorem stage2Types_def (vacJ : Fin nK → ℝ) (k : Fin nK) : stage2Types vacJ k =
    ((List.finRange nK).filter (· ≠ k)).mergeSort
      (fun k₁ k₂ ↦ @decide (vacJ k₂ ≤ vacJ k₁) (Classical.propDecidable _)) := by rfl

@[simp, grind =] theorem mem_stage2Types_iff (vacJ : Fin nK → ℝ) (k k' : Fin nK) :
    k' ∈ stage2Types vacJ k ↔ k' ≠ k := by
  simp [stage2Types, List.mem_mergeSort, List.mem_finRange]

/-- Alternative stations `j' ≠ j` sorted in ascending order of `stationDist j j'`. -/
noncomputable def stage3Stations (stationDist : Fin nJ → Fin nJ → ℝ) (j : Fin nJ) :
    List (Fin nJ) :=
  ((List.finRange nJ).filter (· ≠ j)).mergeSort
    (fun j₁ j₂ ↦ @decide (stationDist j j₁ ≤ stationDist j j₂) (Classical.propDecidable _))

theorem stage3Stations_def (stationDist : Fin nJ → Fin nJ → ℝ) (j : Fin nJ) :
    stage3Stations stationDist j = ((List.finRange nJ).filter (· ≠ j)).mergeSort
      (fun j₁ j₂ ↦
        @decide (stationDist j j₁ ≤ stationDist j j₂) (Classical.propDecidable _)) := by
  rfl

@[simp, grind =] theorem mem_stage3Stations_iff (stationDist : Fin nJ → Fin nJ → ℝ)
    (j j' : Fin nJ) : j' ∈ stage3Stations stationDist j ↔ j' ≠ j := by
  simp [stage3Stations, List.mem_mergeSort, List.mem_finRange]

/-- Charger types at a station sorted in descending order of vacant charger count `vacJ k'`. -/
noncomputable def sortedTypesByVacancy (vacJ : Fin nK → ℝ) : List (Fin nK) :=
  (List.finRange nK).mergeSort
    (fun k₁ k₂ ↦ @decide (vacJ k₂ ≤ vacJ k₁) (Classical.propDecidable _))

theorem sortedTypesByVacancy_def (vacJ : Fin nK → ℝ) : sortedTypesByVacancy vacJ =
    (List.finRange nK).mergeSort
      (fun k₁ k₂ ↦ @decide (vacJ k₂ ≤ vacJ k₁) (Classical.propDecidable _)) := by rfl

@[simp] theorem mem_sortedTypesByVacancy (vacJ : Fin nK → ℝ) (k' : Fin nK) :
    k' ∈ sortedTypesByVacancy vacJ := by
  simp [sortedTypesByVacancy, List.mem_mergeSort, List.mem_finRange]

/-- `stage2Types vacJ k` is ordered in non-increasing order of vacant chargers `vacJ`. -/
theorem pairwise_stage2Types (vacJ : Fin nK → ℝ) (k : Fin nK) :
    List.Pairwise (fun k₁ k₂ ↦ vacJ k₂ ≤ vacJ k₁) (stage2Types vacJ k) := by
  let le := fun k₁ k₂ : Fin nK ↦ @decide (vacJ k₂ ≤ vacJ k₁) (Classical.propDecidable _)
  have htrans : ∀ a b c, le a b = true → le b c = true → le a c = true := fun a b c hab hbc ↦ by
    simp only [le, decide_eq_true_iff] at hab hbc ⊢; exact hbc.trans hab
  have htotal : ∀ a b, (le a b || le b a) = true := fun a b ↦ by
    simp only [le, Bool.or_eq_true, decide_eq_true_iff]; exact le_total (vacJ b) (vacJ a)
  exact (List.pairwise_mergeSort htrans htotal _).imp fun h ↦ by
    simpa [le, decide_eq_true_iff] using h

/-- `stage3Stations stationDist j` is ordered in non-decreasing order of distance
`stationDist j ·` from station `j`. -/
theorem pairwise_stage3Stations (stationDist : Fin nJ → Fin nJ → ℝ) (j : Fin nJ) :
    List.Pairwise (fun j₁ j₂ ↦ stationDist j j₁ ≤ stationDist j j₂)
      (stage3Stations stationDist j) := by
  let le := fun j₁ j₂ : Fin nJ ↦
    @decide (stationDist j j₁ ≤ stationDist j j₂) (Classical.propDecidable _)
  have htrans : ∀ a b c, le a b = true → le b c = true → le a c = true := fun a b c hab hbc ↦ by
    simp only [le, decide_eq_true_iff] at hab hbc ⊢; exact hab.trans hbc
  have htotal : ∀ a b, (le a b || le b a) = true := fun a b ↦ by
    simp only [le, Bool.or_eq_true, decide_eq_true_iff]
    exact le_total (stationDist j a) (stationDist j b)
  exact (List.pairwise_mergeSort htrans htotal _).imp fun h ↦ by
    simpa [le, decide_eq_true_iff] using h

/-- `sortedTypesByVacancy vacJ` is ordered in non-increasing order of vacant chargers `vacJ`. -/
theorem pairwise_sortedTypesByVacancy (vacJ : Fin nK → ℝ) :
    List.Pairwise (fun k₁ k₂ ↦ vacJ k₂ ≤ vacJ k₁) (sortedTypesByVacancy vacJ) := by
  let le := fun k₁ k₂ : Fin nK ↦ @decide (vacJ k₂ ≤ vacJ k₁) (Classical.propDecidable _)
  have htrans : ∀ a b c, le a b = true → le b c = true → le a c = true := fun a b c hab hbc ↦ by
    simp only [le, decide_eq_true_iff] at hab hbc ⊢; exact hbc.trans hab
  have htotal : ∀ a b, (le a b || le b a) = true := fun a b ↦ by
    simp only [le, Bool.or_eq_true, decide_eq_true_iff]; exact le_total (vacJ b) (vacJ a)
  exact (List.pairwise_mergeSort htrans htotal _).imp fun h ↦ by
    simpa [le, decide_eq_true_iff] using h

/-- Prioritized Stage-2 and Stage-3 reallocation candidate pools for `(j, k)`. -/
noncomputable def reallocationCandidatePools (stationDist : Fin nJ → Fin nJ → ℝ)
    (vac : Fin nJ → Fin nK → ℝ) (j : Fin nJ) (k : Fin nK) : List (Fin nJ × Fin nK) :=
  ((stage2Types (vac j) k).map fun k' ↦ (j, k')) ++ ((stage3Stations stationDist j).flatMap
    fun j' ↦ (sortedTypesByVacancy (vac j')).map fun k' ↦ (j', k'))

theorem reallocationCandidatePools_def (stationDist : Fin nJ → Fin nJ → ℝ)
    (vac : Fin nJ → Fin nK → ℝ) (j : Fin nJ) (k : Fin nK) :
    reallocationCandidatePools stationDist vac j k =
      ((stage2Types (vac j) k).map fun k' ↦ (j, k')) ++ ((stage3Stations stationDist j).flatMap
        fun j' ↦ (sortedTypesByVacancy (vac j')).map fun k' ↦ (j', k')) := by rfl

private lemma mem_cons_reallocationCandidatePools (stationDist : Fin nJ → Fin nJ → ℝ)
    (vac : Fin nJ → Fin nK → ℝ) (j j' : Fin nJ) (k k' : Fin nK) :
    (j', k') ∈ (j, k) :: reallocationCandidatePools stationDist vac j k := by
  rw [List.mem_cons, reallocationCandidatePools_def, List.mem_append]
  by_cases hj : j' = j
  · subst hj; by_cases hk : k' = k
    · exact Or.inl (by simp [hk])
    · exact Or.inr (Or.inl (List.mem_map.mpr ⟨k', (mem_stage2Types_iff _ k k').mpr hk, rfl⟩))
  · exact Or.inr (Or.inr (List.mem_flatMap.mpr ⟨j', (mem_stage3Stations_iff _ j j').mpr hj,
      List.mem_map.mpr ⟨k', mem_sortedTypesByVacancy _ k', rfl⟩⟩))

/-- Three-stage greedy processing of a single assigned demand chunk `q` at `(j, k)`. -/
noncomputable def reallocateChunk (stationDist : Fin nJ → Fin nJ → ℝ) (q : ℝ)
    (vac : Fin nJ → Fin nK → ℝ) (j : Fin nJ) (k : Fin nK) :
    ℝ × ℝ × ℝ × (Fin nJ → Fin nK → ℝ) :=
  let st1 := allocateAtPool q vac (j, k)
  let st3 := allocatePools st1.1 st1.2 (reallocationCandidatePools stationDist st1.2 j k)
  (max 0 q - st1.1, st1.1 - st3.1, st3.1, st3.2)

theorem reallocateChunk_def (stationDist : Fin nJ → Fin nJ → ℝ) (q : ℝ)
    (vac : Fin nJ → Fin nK → ℝ) (j : Fin nJ) (k : Fin nK) :
    reallocateChunk stationDist q vac j k = let st1 := allocateAtPool q vac (j, k)
      let st3 := allocatePools st1.1 st1.2 (reallocationCandidatePools stationDist st1.2 j k)
      (max 0 q - st1.1, st1.1 - st3.1, st3.1, st3.2) := by rfl

/-- Invariance, conservation, exhaustion, and zero-demand properties of `reallocateChunk`. -/
theorem reallocateChunk_props (stationDist : Fin nJ → Fin nJ → ℝ) {q : ℝ} (hq : 0 ≤ q)
    {vac : Fin nJ → Fin nK → ℝ} (hvac : ∀ j' k', 0 ≤ vac j' k') (j : Fin nJ) (k : Fin nK) :
    let res := reallocateChunk stationDist q vac j k
    0 ≤ res.1 ∧ 0 ≤ res.2.1 ∧ 0 ≤ res.2.2.1 ∧ res.1 + res.2.1 + res.2.2.1 = q ∧
      (∀ j' k', 0 ≤ res.2.2.2 j' k' ∧ res.2.2.2 j' k' ≤ vac j' k') ∧
      (∑ j', ∑ k', (vac j' k' - res.2.2.2 j' k')) = res.1 + res.2.1 ∧
      (0 < res.2.2.1 → ∀ j' k', res.2.2.2 j' k' = 0) ∧
      (q = 0 → res.1 = 0 ∧ res.2.1 = 0 ∧ res.2.2.1 = 0 ∧ res.2.2.2 = vac) := by
  dsimp only [reallocateChunk]; rw [max_eq_right hq]
  have h1 := allocateAtPool_props hq hvac (j, k); dsimp only at h1
  let ps := reallocationCandidatePools stationDist (allocateAtPool q vac (j, k)).2 j k
  have hcons : allocatePools q vac ((j, k) :: ps) =
      allocatePools (allocateAtPool q vac (j, k)).1 (allocateAtPool q vac (j, k)).2 ps := rfl
  have hall := allocatePools_props ((j, k) :: ps) hq hvac; dsimp only at hall; rw [hcons] at hall
  have h23 := allocatePools_props ps h1.1.1 (fun j' k' ↦ (h1.2.1 j' k').1); dsimp only at h23
  refine ⟨sub_nonneg.mpr h1.1.2, sub_nonneg.mpr h23.1.2, hall.1.1, by ring, hall.2.1,
    hall.2.2.1.symm.trans (by ring), fun hpos j' k' ↦ hall.2.2.2.1 (j', k')
      (mem_cons_reallocationCandidatePools stationDist _ j j' k k') hpos, fun hq0 ↦ ?_⟩
  rcases h1.2.2.2.2 hq0 with ⟨hs1, _⟩; rcases hall.2.2.2.2 hq0 with ⟨hs3, hv3⟩
  exact ⟨by linarith, by linarith, hs3, hv3⟩

/-- Sequential three-stage processing of all chunks `(j, k)` of a single demand node. -/
noncomputable def reallocateNode (stationDist : Fin nJ → Fin nJ → ℝ) (di : ℝ)
    (xi : Fin nJ → Fin nK → ℝ) (vac : Fin nJ → Fin nK → ℝ) :
    ℝ × ℝ × ℝ × (Fin nJ → Fin nK → ℝ) :=
  ((List.finRange nJ).flatMap fun j ↦ (List.finRange nK).map fun k ↦ (j, k)).foldl
    (fun acc p ↦ let c := reallocateChunk stationDist (di * xi p.1 p.2) acc.2.2.2 p.1 p.2
      (acc.1 + c.1, acc.2.1 + c.2.1, acc.2.2.1 + c.2.2.1, c.2.2.2)) (0, 0, 0, vac)

theorem reallocateNode_def (stationDist : Fin nJ → Fin nJ → ℝ) (di : ℝ)
    (xi : Fin nJ → Fin nK → ℝ) (vac : Fin nJ → Fin nK → ℝ) :
    reallocateNode stationDist di xi vac =
      ((List.finRange nJ).flatMap fun j ↦ (List.finRange nK).map fun k ↦ (j, k)).foldl
        (fun acc p ↦ let c := reallocateChunk stationDist (di * xi p.1 p.2) acc.2.2.2 p.1 p.2
          (acc.1 + c.1, acc.2.1 + c.2.1, acc.2.2.1 + c.2.2.1, c.2.2.2)) (0, 0, 0, vac) := by rfl

private lemma list_chunks_fold_props (stationDist : Fin nJ → Fin nJ → ℝ)
    (ps : List (Fin nJ × Fin nK)) {di : ℝ} (hdi : 0 ≤ di) {xi : Fin nJ → Fin nK → ℝ}
    (hxi : ∀ j k, 0 ≤ xi j k) {dA rA lA : ℝ} (hdA : 0 ≤ dA) (hrA : 0 ≤ rA) (hlA : 0 ≤ lA)
    {vac : Fin nJ → Fin nK → ℝ} (hvac : ∀ j' k', 0 ≤ vac j' k') :
    let res := ps.foldl (fun acc p ↦
      let c := reallocateChunk stationDist (di * xi p.1 p.2) acc.2.2.2 p.1 p.2
      (acc.1 + c.1, acc.2.1 + c.2.1, acc.2.2.1 + c.2.2.1, c.2.2.2)) (dA, rA, lA, vac)
    0 ≤ res.1 ∧ 0 ≤ res.2.1 ∧ 0 ≤ res.2.2.1 ∧
      res.1 + res.2.1 + res.2.2.1 = dA + rA + lA + (ps.map fun p ↦ di * xi p.1 p.2).sum ∧
      (∀ j' k', 0 ≤ res.2.2.2 j' k' ∧ res.2.2.2 j' k' ≤ vac j' k') ∧
      (∑ j', ∑ k', (vac j' k' - res.2.2.2 j' k')) = (res.1 - dA) + (res.2.1 - rA) ∧
      (lA < res.2.2.1 → ∀ j' k', res.2.2.2 j' k' = 0) ∧
      (di = 0 → res.1 = dA ∧ res.2.1 = rA ∧ res.2.2.1 = lA ∧ res.2.2.2 = vac) := by
  induction ps generalizing dA rA lA vac with
  | nil => simp [hdA, hrA, hlA, hvac]
  | cons p qs ih =>
      simp only [List.foldl_cons, List.map_cons, List.sum_cons]
      have hc := reallocateChunk_props stationDist (mul_nonneg hdi (hxi p.1 p.2)) hvac p.1 p.2
      set c := reallocateChunk stationDist (di * xi p.1 p.2) vac p.1 p.2
      have ht := ih (add_nonneg hdA hc.1) (add_nonneg hrA hc.2.1) (add_nonneg hlA hc.2.2.1)
        (fun j' k' ↦ (hc.2.2.2.2.1 j' k').1)
      set res := qs.foldl _ (dA + c.1, rA + c.2.1, lA + c.2.2.1, c.2.2.2)
      refine ⟨ht.1, ht.2.1, ht.2.2.1, by linarith [ht.2.2.2.1, hc.2.2.2.1], fun j' k' ↦
        ⟨(ht.2.2.2.2.1 j' k').1, (ht.2.2.2.2.1 j' k').2.trans (hc.2.2.2.2.1 j' k').2⟩,
        by linarith [sum_sub_split vac c.2.2.2 res.2.2.2, hc.2.2.2.2.2.1, ht.2.2.2.2.2.1],
        fun hlt j' k' ↦ ?_, fun h0 ↦ ?_⟩
      · by_cases ht' : lA + c.2.2.1 < res.2.2.1
        · exact ht.2.2.2.2.2.2.1 ht' j' k'
        · exact le_antisymm ((ht.2.2.2.2.1 j' k').2.trans
            (hc.2.2.2.2.2.2.1 (by linarith) j' k').le) (ht.2.2.2.2.1 j' k').1
      · rcases hc.2.2.2.2.2.2.2 (by simp [h0]) with ⟨hc1, hc2, hc3, hcv⟩
        rcases ht.2.2.2.2.2.2.2 h0 with ⟨hr1, hr2, hr3, hrv⟩
        exact ⟨by linarith, by linarith, by linarith, hrv.trans hcv⟩

/-- Nonnegativity, demand balance, vacancy monotonicity, pool exhaustion, and zero-demand
invariance for `reallocateNode`. -/
theorem reallocateNode_props (stationDist : Fin nJ → Fin nJ → ℝ) {di : ℝ} (hdi : 0 ≤ di)
    {xi : Fin nJ → Fin nK → ℝ} (hxi : ∀ j k, 0 ≤ xi j k)
    {vac : Fin nJ → Fin nK → ℝ} (hvac : ∀ j' k', 0 ≤ vac j' k') :
    let res := reallocateNode stationDist di xi vac
    0 ≤ res.1 ∧ 0 ≤ res.2.1 ∧ 0 ≤ res.2.2.1 ∧
      res.1 + res.2.1 + res.2.2.1 = (∑ j, ∑ k, di * xi j k) ∧
      (∀ j' k', 0 ≤ res.2.2.2 j' k' ∧ res.2.2.2 j' k' ≤ vac j' k') ∧
      (∑ j', ∑ k', (vac j' k' - res.2.2.2 j' k')) = res.1 + res.2.1 ∧
      (0 < res.2.2.1 → ∀ j' k', res.2.2.2 j' k' = 0) ∧
      (di = 0 → res.1 = 0 ∧ res.2.1 = 0 ∧ res.2.2.1 = 0 ∧ res.2.2.2 = vac) := by
  have hfm : ∀ (xs : List (Fin nJ)) (g : Fin nJ → List (Fin nJ × Fin nK))
      (f : Fin nJ × Fin nK → ℝ),
      ((xs.flatMap g).map f).sum = (xs.map fun a ↦ ((g a).map f).sum).sum := fun xs g f ↦ by
    induction xs with | nil => rfl | cons _ _ ih => simp [List.flatMap_cons, ih]
  have hfin : ∀ {n : ℕ} (f : Fin n → ℝ), ((List.finRange n).map f).sum = ∑ x : Fin n, f x :=
    fun f ↦ by rw [← List.toFinset_finRange _, List.sum_toFinset f (List.nodup_finRange _)]
  have hall : (((List.finRange nJ).flatMap fun j ↦ (List.finRange nK).map fun k ↦ (j, k)).map
      fun p ↦ di * xi p.1 p.2).sum = ∑ j, ∑ k, di * xi j k := by
    rw [hfm]; simp [List.map_map, hfin]
  have hp := list_chunks_fold_props stationDist
    ((List.finRange nJ).flatMap fun j ↦ (List.finRange nK).map fun k ↦ (j, k))
    hdi hxi le_rfl le_rfl le_rfl hvac
  rw [hall] at hp; simpa [reallocateNode] using hp

/-- Charger pool vacancies before examining node `m` within a single time period. -/
noncomputable def periodVacBefore (stationDist : Fin nJ → Fin nJ → ℝ) (dPeriod : Fin nI → ℝ)
    (x : Fin nI → Fin nJ → Fin nK → ℝ) (vacInit : Fin nJ → Fin nK → ℝ) :
    ℕ → Fin nJ → Fin nK → ℝ
  | 0 => vacInit
  | m + 1 => if h : m < nI then (reallocateNode stationDist (dPeriod ⟨m, h⟩) (x ⟨m, h⟩)
      (periodVacBefore stationDist dPeriod x vacInit m)).2.2.2
    else periodVacBefore stationDist dPeriod x vacInit m

@[simp, grind =] theorem periodVacBefore_zero (stationDist : Fin nJ → Fin nJ → ℝ)
    (dPeriod : Fin nI → ℝ) (x : Fin nI → Fin nJ → Fin nK → ℝ) (vacInit : Fin nJ → Fin nK → ℝ) :
    periodVacBefore stationDist dPeriod x vacInit 0 = vacInit := by rfl

theorem periodVacBefore_succ_of_lt (stationDist : Fin nJ → Fin nJ → ℝ) (dPeriod : Fin nI → ℝ)
    (x : Fin nI → Fin nJ → Fin nK → ℝ) (vacInit : Fin nJ → Fin nK → ℝ) {m : ℕ} (h : m < nI) :
    periodVacBefore stationDist dPeriod x vacInit (m + 1) = (reallocateNode stationDist
      (dPeriod ⟨m, h⟩) (x ⟨m, h⟩) (periodVacBefore stationDist dPeriod x vacInit m)).2.2.2 := by
  simp [periodVacBefore, h]

/-- Nonnegativity and step-by-step non-increasing monotonicity of `periodVacBefore`. -/
theorem periodVacBefore_props (stationDist : Fin nJ → Fin nJ → ℝ) {dPeriod : Fin nI → ℝ}
    (hd : ∀ i, 0 ≤ dPeriod i) {x : Fin nI → Fin nJ → Fin nK → ℝ} (hx : ∀ i j k, 0 ≤ x i j k)
    {vacInit : Fin nJ → Fin nK → ℝ} (hvac : ∀ j' k', 0 ≤ vacInit j' k') :
    (∀ m j' k', 0 ≤ periodVacBefore stationDist dPeriod x vacInit m j' k') ∧
      (∀ m j' k', periodVacBefore stationDist dPeriod x vacInit (m + 1) j' k' ≤
        periodVacBefore stationDist dPeriod x vacInit m j' k') := by
  have hnn : ∀ m j' k', 0 ≤ periodVacBefore stationDist dPeriod x vacInit m j' k' := fun m ↦ by
    induction m with
    | zero => exact hvac
    | succ m ih =>
        by_cases hm : m < nI
        · rw [periodVacBefore_succ_of_lt _ _ _ _ hm]
          exact fun j' k' ↦
            ((reallocateNode_props stationDist (hd ⟨m, hm⟩) (hx ⟨m, hm⟩) ih).2.2.2.2.1 j' k').1
        · simpa [periodVacBefore, hm] using ih
  refine ⟨hnn, fun m j' k' ↦ ?_⟩; by_cases hm : m < nI
  · rw [periodVacBefore_succ_of_lt _ _ _ _ hm]
    exact ((reallocateNode_props stationDist (hd ⟨m, hm⟩) (hx ⟨m, hm⟩) (hnn m)).2.2.2.2.1 j' k').2
  · simp [periodVacBefore, hm]

/-- Monotonicity of `periodVacBefore` in the node index `m₁ ≤ m₂`. -/
theorem periodVacBefore_le_of_le (stationDist : Fin nJ → Fin nJ → ℝ) {dPeriod : Fin nI → ℝ}
    (hd : ∀ i, 0 ≤ dPeriod i) {x : Fin nI → Fin nJ → Fin nK → ℝ} (hx : ∀ i j k, 0 ≤ x i j k)
    {vacInit : Fin nJ → Fin nK → ℝ} (hvac : ∀ j' k', 0 ≤ vacInit j' k')
    {m₁ m₂ : ℕ} (hle : m₁ ≤ m₂) (j' : Fin nJ) (k' : Fin nK) :
    periodVacBefore stationDist dPeriod x vacInit m₂ j' k' ≤
      periodVacBefore stationDist dPeriod x vacInit m₁ j' k' := by
  induction hle with
  | refl => exact le_rfl
  | @step m _ ih => exact ((periodVacBefore_props stationDist hd hx hvac).2 m j' k').trans ih

/-- Telescoping sum of single-node vacancy reductions across all demand nodes equals initial minus
final period pool vacancy. -/
theorem sum_period_node_flow_eq_sub (stationDist : Fin nJ → Fin nJ → ℝ)
    (dPeriod : Fin nI → ℝ) (x : Fin nI → Fin nJ → Fin nK → ℝ) (vacInit : Fin nJ → Fin nK → ℝ)
    (j' : Fin nJ) (k' : Fin nK) :
    (∑ i : Fin nI, (periodVacBefore stationDist dPeriod x vacInit i.val j' k' -
        periodVacBefore stationDist dPeriod x vacInit (i.val + 1) j' k')) =
      vacInit j' k' - periodVacBefore stationDist dPeriod x vacInit nI j' k' :=
  (Finset.sum_bij (fun i _ ↦ i.val) (fun i _ ↦ Finset.mem_range.mpr i.isLt)
    (fun _ _ _ _ h ↦ Fin.ext h) (fun m hm ↦ ⟨⟨m, Finset.mem_range.mp hm⟩, Finset.mem_univ _, rfl⟩)
    (fun _ _ ↦ rfl)).trans
    (Finset.sum_range_sub' (fun m ↦ periodVacBefore stationDist dPeriod x vacInit m j' k') nI)

end Operators

/-! ### Multi-Period Sequential Execution, Node-Period Outputs, and Statistics -/

section Definitions

variable {T nI nJ nK : ℕ} (R : Fin nK → ℕ) (stationDist : Fin nJ → Fin nJ → ℝ)
  (d : Fin T → Fin nI → ℝ) (y : Fin nJ → Fin nK → ℕ) (x : Fin nI → Fin nJ → Fin nK → ℝ)

/-- Total demand allocated to pool `(j', k')` during period `t : Fin T`. -/
noncomputable def periodPoolAlloc (t : Fin T) : Fin nJ → Fin nK → ℝ :=
  let vacInit : Fin nJ → Fin nK → ℝ := fun j' k' ↦ max 0 ((y j' k' : ℝ) -
    ∑ s ∈ ((activeWindow (R k') t).erase t).attach, periodPoolAlloc s.1 j' k')
  fun j' k' ↦ vacInit j' k' - periodVacBefore stationDist (d t) x vacInit nI j' k'
termination_by t.val
decreasing_by
  have hs := Finset.mem_erase.mp s.2
  exact lt_of_le_of_ne ((mem_activeWindow_iff _ _ _).mp hs.2).1 (fun hv ↦ hs.1 (Fin.ext hv))

/-- Vacant charger count in pool `(j', k')` at the start of period `t : Fin T`. -/
noncomputable def periodVacInit (t : Fin T) (j' : Fin nJ) (k' : Fin nK) : ℝ :=
  max 0 ((y j' k' : ℝ) -
    ∑ s ∈ (activeWindow (R k') t).erase t, periodPoolAlloc R stationDist d y x s j' k')

theorem periodVacInit_def (t : Fin T) (j' : Fin nJ) (k' : Fin nK) :
    periodVacInit R stationDist d y x t j' k' = max 0 ((y j' k' : ℝ) -
      ∑ s ∈ (activeWindow (R k') t).erase t,
        periodPoolAlloc R stationDist d y x s j' k') := by rfl

theorem periodPoolAlloc_def (t : Fin T) (j' : Fin nJ) (k' : Fin nK) :
    periodPoolAlloc R stationDist d y x t j' k' = periodVacInit R stationDist d y x t j' k' -
      periodVacBefore stationDist (d t) x (periodVacInit R stationDist d y x t) nI j' k' := by
  conv_lhs => rw [periodPoolAlloc]
  have hv : (fun j₁ k₁ ↦ max 0 ((y j₁ k₁ : ℝ) - ∑ s ∈ ((activeWindow (R k₁) t).erase t).attach,
      periodPoolAlloc R stationDist d y x s.1 j₁ k₁)) = periodVacInit R stationDist d y x t := by
    ext j₁ k₁; rw [periodVacInit, Finset.sum_attach ((activeWindow (R k₁) t).erase t)
      (fun s ↦ periodPoolAlloc R stationDist d y x s j₁ k₁)]
  dsimp only; rw [congr_fun (congr_fun hv j') k', hv]

/-- Demand of node `i` served directly in Stage 1 at its originally assigned pools in
period `t`. -/
noncomputable def reallocationDirectServed (t : Fin T) (i : Fin nI) : ℝ :=
  (reallocateNode stationDist (d t i) (x i)
    (periodVacBefore stationDist (d t) x (periodVacInit R stationDist d y x t) i.val)).1

theorem reallocationDirectServed_def (t : Fin T) (i : Fin nI) :
    reallocationDirectServed R stationDist d y x t i = (reallocateNode stationDist (d t i) (x i)
      (periodVacBefore stationDist (d t) x (periodVacInit R stationDist d y x t) i.val)).1 := by
  rfl

/-- Demand of node `i` in period `t` reallocated in Stages 2 and 3 across alternative pools. -/
noncomputable def reallocatedDemand (t : Fin T) (i : Fin nI) : ℝ :=
  (reallocateNode stationDist (d t i) (x i)
    (periodVacBefore stationDist (d t) x (periodVacInit R stationDist d y x t) i.val)).2.1

theorem reallocatedDemand_def (t : Fin T) (i : Fin nI) :
    reallocatedDemand R stationDist d y x t i = (reallocateNode stationDist (d t i) (x i)
      (periodVacBefore stationDist (d t) x (periodVacInit R stationDist d y x t) i.val)).2.1 := by
  rfl

/-- Demand of node `i` in period `t` remaining unserved (lost) after all three stages. -/
noncomputable def lostDemand (t : Fin T) (i : Fin nI) : ℝ :=
  (reallocateNode stationDist (d t i) (x i)
    (periodVacBefore stationDist (d t) x (periodVacInit R stationDist d y x t) i.val)).2.2.1

theorem lostDemand_def (t : Fin T) (i : Fin nI) :
    lostDemand R stationDist d y x t i = (reallocateNode stationDist (d t i) (x i)
      (periodVacBefore stationDist (d t) x
        (periodVacInit R stationDist d y x t) i.val)).2.2.1 := by
  rfl

/-- Multi-period fractional partial allocation induced by the three-stage reallocation
procedure. -/
noncomputable def reallocationPartialAlloc : Fin T → Fin nI → Fin nJ → Fin nK → ℝ :=
  fun t i j' k' ↦ if d t i = 0 then 0 else (periodVacBefore stationDist (d t) x
    (periodVacInit R stationDist d y x t) i.val j' k' - periodVacBefore stationDist (d t) x
      (periodVacInit R stationDist d y x t) (i.val + 1) j' k') / d t i

theorem reallocationPartialAlloc_def : reallocationPartialAlloc R stationDist d y x =
    fun t i j' k' ↦ if d t i = 0 then 0 else (periodVacBefore stationDist (d t) x
      (periodVacInit R stationDist d y x t) i.val j' k' - periodVacBefore stationDist (d t) x
        (periodVacInit R stationDist d y x t) (i.val + 1) j' k') / d t i := by rfl

@[simp, grind =] theorem reallocationPartialAlloc_apply (t : Fin T) (i : Fin nI)
    (j' : Fin nJ) (k' : Fin nK) : reallocationPartialAlloc R stationDist d y x t i j' k' =
      if d t i = 0 then 0 else (periodVacBefore stationDist (d t) x
        (periodVacInit R stationDist d y x t) i.val j' k' - periodVacBefore stationDist (d t) x
          (periodVacInit R stationDist d y x t) (i.val + 1) j' k') / d t i := by rfl

/-- Percentage of total horizon demand reallocated in Stages 2 and 3 (`Reall%`). -/
noncomputable def reallPct : ℝ :=
  100 * ((∑ t, ∑ i, reallocatedDemand R stationDist d y x t i) / totalMPDemand d)

theorem reallPct_def : reallPct R stationDist d y x =
    100 * ((∑ t, ∑ i, reallocatedDemand R stationDist d y x t i) / totalMPDemand d) := by rfl

/-- Percentage of total horizon demand left unserved after three-stage reallocation (`Lost%`). -/
noncomputable def lostPct : ℝ :=
  100 * ((∑ t, ∑ i, lostDemand R stationDist d y x t i) / totalMPDemand d)

theorem lostPct_def : lostPct R stationDist d y x =
    100 * ((∑ t, ∑ i, lostDemand R stationDist d y x t i) / totalMPDemand d) := by rfl

/-- Maximum percentage of period demand left unserved across all time periods (`Max Lost%`). -/
noncomputable def maxLostPct : ℝ := if h : 0 < T then
    100 * (Finset.univ : Finset (Fin T)).sup' ⟨⟨0, h⟩, Finset.mem_univ _⟩
      (fun t : Fin T ↦ (∑ i, lostDemand R stationDist d y x t i) / (∑ i, d t i)) else 0

theorem maxLostPct_def : maxLostPct R stationDist d y x = if h : 0 < T then
    100 * (Finset.univ : Finset (Fin T)).sup' ⟨⟨0, h⟩, Finset.mem_univ _⟩
      (fun t : Fin T ↦ (∑ i, lostDemand R stationDist d y x t i) / (∑ i, d t i)) else 0 := by rfl

end Definitions

end Papers.arxiv_2301_05077
