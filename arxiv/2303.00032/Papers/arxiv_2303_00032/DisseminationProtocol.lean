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

public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Papers.arxiv_2303_00032.Dissemination

/-!
# Distributed Dissemination Protocol, Consensus Bounds, and Five-UAV Example

Formalization of distributed receiver-collision resolution (Algorithm 1), complete-graph `K`-round
consensus (Remark 1), dissemination gap bounds (Remark 2), and the five-UAV protocol and latency
identity (Figure 3) from `arXiv:2303.00032v1` under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2303_00032.claimingTransmitters`,
  `Papers.arxiv_2303_00032.contestedReceivers`,
  `Papers.arxiv_2303_00032.resolveReceiver`,
  `Papers.arxiv_2303_00032.not_mem_contestedReceivers_resolveReceiver`,
  `Papers.arxiv_2303_00032.card_contestedReceivers_resolveReceiver_lt`,
  `Papers.arxiv_2303_00032.argMax_conflictResolutionScore_iff`,
  `Papers.arxiv_2303_00032.updateAvail`,
  `Papers.arxiv_2303_00032.resolveReceiver_subset_updateAvail`,
  `Papers.arxiv_2303_00032.sum_card_updateAvail_lt`,
  `Papers.arxiv_2303_00032.resolveAllConflicts`,
  `Papers.arxiv_2303_00032.pairwiseDisjoint_resolveAllConflicts`,
  `Papers.arxiv_2303_00032.resolveAllConflicts_nonSubset_witness`,
  `Papers.arxiv_2303_00032.indepSet_biUnion_of_pairwiseDisjoint`.
* `Papers.arxiv_2303_00032.seqBroadcastState`,
  `Papers.arxiv_2303_00032.hasAllModels_seqBroadcastState_top`,
  `Papers.arxiv_2303_00032.dissemGap`, `Papers.arxiv_2303_00032.maxDissemGap`.
* `Papers.arxiv_2303_00032.fig3Rate`, `Papers.arxiv_2303_00032.fig3Graph`,
  `Papers.arxiv_2303_00032.fig3State`, `Papers.arxiv_2303_00032.fig3_round_transitions`,
  `Papers.arxiv_2303_00032.fig3TotalDissemDuration_eq`.

## Source correspondence

From `UAV_V5_archived.tex` (`arXiv:2303.00032v1`):
* Section III-B (, lines 412–445): `claimingTransmitters`,
  `contestedReceivers`, `contestedReceivers_eq_empty_iff_pairwiseDisjoint`, `resolveReceiver`,
  `not_mem_contestedReceivers_resolveReceiver`, `card_contestedReceivers_resolveReceiver_lt`,
  `conflictResolutionScore`, `conflictResolutionScore_eq_sum_add_diff`,
  `argMax_conflictResolutionScore_iff`, `updateAvail`, `resolveReceiver_subset_updateAvail`,
  `sum_card_updateAvail_lt`, `resolveAllConflicts`, `pairwiseDisjoint_resolveAllConflicts`,
  `resolveAllConflicts_nonSubset_witness`, `indepSet_biUnion_of_pairwiseDisjoint`.
* Section III-C (, , Remark 1, lines 450–484) and Section III-D
  (Remark 2, lines 563–565): `seqBroadcastState`, `hasAllModels_seqBroadcastState_top`,
  `dissemGap`, `maxDissemGap`, `fig3Rate`, `fig3Graph`, `fig3State`, `fig3_round4_xor_sound`,
  `fig3_round_transitions`, `fig3_uav2_hasAllModels`, `fig3TotalDissemDuration_eq`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2303_00032

open scoped BigOperators

/-! ### Distributed Receiver-Collision Resolution -/

/-- Set `{k | j ∈ SLoc k}` of transmitters locally claiming receiver `j`. -/
def claimingTransmitters {K : Type*} [Fintype K] [DecidableEq K] (SLoc : K → Finset K) (j : K) :
    Finset K :=
  Finset.univ.filter fun k ↦ j ∈ SLoc k

theorem claimingTransmitters_def {K : Type*} [Fintype K] [DecidableEq K] (SLoc : K → Finset K)
    (j : K) : claimingTransmitters SLoc j = Finset.univ.filter fun k ↦ j ∈ SLoc k := by rfl

@[simp] theorem mem_claimingTransmitters_iff {K : Type*} [Fintype K] [DecidableEq K]
    {SLoc : K → Finset K} {j k : K} : k ∈ claimingTransmitters SLoc j ↔ j ∈ SLoc k := by
  simp [claimingTransmitters_def]

/-- Contested receiver set consisting of all UAVs claimed by at least two distinct transmitters. -/
def contestedReceivers {K : Type*} [Fintype K] [DecidableEq K] (SLoc : K → Finset K) :
    Finset K :=
  Finset.univ.filter fun j ↦ 1 < (claimingTransmitters SLoc j).card

theorem contestedReceivers_def {K : Type*} [Fintype K] [DecidableEq K] (SLoc : K → Finset K) :
    contestedReceivers SLoc =
      Finset.univ.filter fun j ↦ 1 < (claimingTransmitters SLoc j).card := by rfl

@[simp] theorem mem_contestedReceivers_iff {K : Type*} [Fintype K] [DecidableEq K]
    {SLoc : K → Finset K} {j : K} :
    j ∈ contestedReceivers SLoc ↔ ∃ k k', k ≠ k' ∧ j ∈ SLoc k ∧ j ∈ SLoc k' := by
  simp only [contestedReceivers_def, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.one_lt_card, mem_claimingTransmitters_iff]
  exact ⟨fun ⟨k, hk, k', hk', hne⟩ ↦ ⟨k, k', hne, hk, hk'⟩,
    fun ⟨k, k', hne, hk, hk'⟩ ↦ ⟨k, hk, k', hk', hne⟩⟩

/-- `contestedReceivers SLoc = ∅` if and only if the local receiver sets `SLoc k` are pairwise
disjoint across distinct transmitters `k ≠ k'`. -/
theorem contestedReceivers_eq_empty_iff_pairwiseDisjoint {K : Type*} [Fintype K] [DecidableEq K]
    {SLoc : K → Finset K} :
    contestedReceivers SLoc = ∅ ↔ (Set.univ : Set K).PairwiseDisjoint SLoc := by
  rw [Finset.eq_empty_iff_forall_notMem]
  simp only [mem_contestedReceivers_iff, not_exists, not_and, Set.PairwiseDisjoint, Set.Pairwise,
    Set.mem_univ, forall_true_left, Finset.disjoint_left]
  exact ⟨fun h k k' hne j hjk hjk' ↦ h j k k' hne hjk hjk',
    fun h j k k' hne hjk hjk' ↦ h hne hjk hjk'⟩

/-- Updated local receiver schedules after resolving contested receiver `j` in favor of winner
`kStar` by replacing every losing claimant's schedule with `SAlt k`. -/
def resolveReceiver {K : Type*} [Fintype K] [DecidableEq K] (SLoc SAlt : K → Finset K)
    (j kStar : K) : K → Finset K :=
  fun k ↦ if k ∈ (claimingTransmitters SLoc j).erase kStar then SAlt k else SLoc k

theorem resolveReceiver_def {K : Type*} [Fintype K] [DecidableEq K] (SLoc SAlt : K → Finset K)
    (j kStar : K) : resolveReceiver SLoc SAlt j kStar =
      fun k ↦ if k ∈ (claimingTransmitters SLoc j).erase kStar then SAlt k else SLoc k := by rfl

@[simp] theorem resolveReceiver_apply {K : Type*} [Fintype K] [DecidableEq K]
    (SLoc SAlt : K → Finset K) (j kStar k : K) : resolveReceiver SLoc SAlt j kStar k =
      if k ∈ (claimingTransmitters SLoc j).erase kStar then SAlt k else SLoc k := by rfl

/-- Resolving a contested receiver `j` in favor of a single winner `kStar` removes `j` from
`contestedReceivers` whenever every losing claimant's fallback schedule omits `j`. -/
theorem not_mem_contestedReceivers_resolveReceiver {K : Type*} [Fintype K] [DecidableEq K]
    {SLoc SAlt : K → Finset K} {j kStar : K}
    (hAlt : ∀ k ∈ (claimingTransmitters SLoc j).erase kStar, j ∉ SAlt k) :
    j ∉ contestedReceivers (resolveReceiver SLoc SAlt j kStar) := by
  rw [mem_contestedReceivers_iff]
  rintro ⟨k, k', hne, hk, hk'⟩
  have h_eq : ∀ x, j ∈ resolveReceiver SLoc SAlt j kStar x → x = kStar := by
    intro x hx
    rw [resolveReceiver_apply] at hx
    split_ifs at hx with hmem
    · exact False.elim (hAlt x hmem hx)
    · simp only [Finset.mem_erase, mem_claimingTransmitters_iff, not_and_or, not_not] at hmem
      exact hmem.resolve_right fun hnot ↦ hnot hx
  exact hne ((h_eq k hk).trans (h_eq k' hk').symm)

/-- When fallback schedules `SAlt k ⊆ SLoc k \ {j}` drop receiver `j` without introducing new
receiver claims, resolving contested receiver `j ∈ contestedReceivers SLoc` strictly decreases the
number of contested receivers (guaranteeing termination of the conflict solution loop). -/
theorem card_contestedReceivers_resolveReceiver_lt {K : Type*} [Fintype K] [DecidableEq K]
    {SLoc SAlt : K → Finset K} {j kStar : K} (hj : j ∈ contestedReceivers SLoc)
    (hAltSub : ∀ k ∈ (claimingTransmitters SLoc j).erase kStar, SAlt k ⊆ SLoc k)
    (hAltNot : ∀ k ∈ (claimingTransmitters SLoc j).erase kStar, j ∉ SAlt k) :
    (contestedReceivers (resolveReceiver SLoc SAlt j kStar)).card <
      (contestedReceivers SLoc).card := by
  have hjNot : j ∉ contestedReceivers (resolveReceiver SLoc SAlt j kStar) :=
    not_mem_contestedReceivers_resolveReceiver hAltNot
  have hSub : contestedReceivers (resolveReceiver SLoc SAlt j kStar) ⊆
      (contestedReceivers SLoc).erase j := by
    intro i hi
    have hij : i ≠ j := fun heq ↦ hjNot (heq ▸ hi)
    refine Finset.mem_erase.2 ⟨hij, ?_⟩
    rw [mem_contestedReceivers_iff] at hi ⊢
    obtain ⟨k, k', hne, hk, hk'⟩ := hi
    have hResSub : ∀ x, resolveReceiver SLoc SAlt j kStar x ⊆ SLoc x := fun x ↦ by
      rw [resolveReceiver_apply]
      split_ifs with hx
      · exact hAltSub x hx
      · exact Finset.Subset.refl _
    exact ⟨k, k', hne, hResSub k hk, hResSub k' hk'⟩
  exact (Finset.card_le_card hSub).trans_lt (Finset.card_erase_lt_of_mem hj)

/-- Total social-utility objective `M k + ∑ k' ∈ claiming.erase k, Mtilde k'` evaluated when
assigning a contested receiver to claimant `k`. -/
def conflictResolutionScore {K : Type*} [DecidableEq K] (claiming : Finset K) (M Mtilde : K → ℝ)
    (k : K) : ℝ :=
  M k + ∑ k' ∈ claiming.erase k, Mtilde k'

theorem conflictResolutionScore_def {K : Type*} [DecidableEq K] (claiming : Finset K)
    (M Mtilde : K → ℝ) (k : K) :
    conflictResolutionScore claiming M Mtilde k = M k + ∑ k' ∈ claiming.erase k, Mtilde k' := by
  rfl

/-- Social-utility decomposition showing that assigning a contested receiver to `k` adds marginal
utility `M k - Mtilde k` to the baseline fallback sum `∑ k' ∈ claiming, Mtilde k'`. -/
theorem conflictResolutionScore_eq_sum_add_diff {K : Type*} [DecidableEq K] {claiming : Finset K}
    (M Mtilde : K → ℝ) {k : K} (hk : k ∈ claiming) :
    conflictResolutionScore claiming M Mtilde k =
      (∑ k' ∈ claiming, Mtilde k') + (M k - Mtilde k) := by
  rw [conflictResolutionScore_def, ← Finset.add_sum_erase claiming Mtilde hk]; ring

/-- Choosing `kStar ∈ claiming` to maximize `conflictResolutionScore claiming M Mtilde` is
equivalent to maximizing the marginal gain `M k - Mtilde k`. -/
theorem argMax_conflictResolutionScore_iff {K : Type*} [DecidableEq K] {claiming : Finset K}
    (M Mtilde : K → ℝ) {kStar : K} (hkStar : kStar ∈ claiming) :
    (∀ k ∈ claiming, conflictResolutionScore claiming M Mtilde k ≤
        conflictResolutionScore claiming M Mtilde kStar) ↔
      (∀ k ∈ claiming, M k - Mtilde k ≤ M kStar - Mtilde kStar) := by
  refine forall₂_congr fun k hk ↦ ?_
  rw [conflictResolutionScore_eq_sum_add_diff M Mtilde hk,
    conflictResolutionScore_eq_sum_add_diff M Mtilde hkStar, add_le_add_iff_left]

/-- Updated available-neighbor sets after resolving contested receiver `j` in favor of winner
`kStar`: every losing claimant `k ∈ (claimingTransmitters SLoc j).erase kStar` removes `j` from
`Kavail k`, while all other transmitters keep `Kavail k` unchanged. -/
def updateAvail {K : Type*} [Fintype K] [DecidableEq K] (Kavail SLoc : K → Finset K)
    (j kStar : K) : K → Finset K :=
  fun k ↦ if k ∈ (claimingTransmitters SLoc j).erase kStar then (Kavail k).erase j else Kavail k

theorem updateAvail_def {K : Type*} [Fintype K] [DecidableEq K] (Kavail SLoc : K → Finset K)
    (j kStar : K) : updateAvail Kavail SLoc j kStar =
      fun k ↦
        if k ∈ (claimingTransmitters SLoc j).erase kStar then (Kavail k).erase j
        else Kavail k := by rfl

@[simp] theorem updateAvail_apply {K : Type*} [Fintype K] [DecidableEq K]
    (Kavail SLoc : K → Finset K) (j kStar k : K) : updateAvail Kavail SLoc j kStar k =
      if k ∈ (claimingTransmitters SLoc j).erase kStar then (Kavail k).erase j else Kavail k := by
  rfl

private theorem updateAvail_subset {K : Type*} [Fintype K] [DecidableEq K]
    (Kavail SLoc : K → Finset K) (j kStar k : K) :
    updateAvail Kavail SLoc j kStar k ⊆ Kavail k := by
  rw [updateAvail_apply]
  split_ifs
  · exact Finset.erase_subset j (Kavail k)
  · exact Finset.Subset.refl _

/-- Invariant preservation for Algorithm 1: if each initial local schedule satisfies
`SLoc k ⊆ Kavail k` and each losing claimant's re-solved schedule satisfies
`SAlt k ⊆ (Kavail k).erase j`, then every updated schedule stays inside `updateAvail`. -/
theorem resolveReceiver_subset_updateAvail {K : Type*} [Fintype K] [DecidableEq K]
    {Kavail SLoc SAlt : K → Finset K} {j kStar : K} (hInv : ∀ k, SLoc k ⊆ Kavail k)
    (hAltSub : ∀ k ∈ (claimingTransmitters SLoc j).erase kStar, SAlt k ⊆ (Kavail k).erase j) :
    ∀ k, resolveReceiver SLoc SAlt j kStar k ⊆ updateAvail Kavail SLoc j kStar k := by
  intro k
  rw [resolveReceiver_apply, updateAvail_apply]
  split_ifs with hk
  · exact hAltSub k hk
  · exact hInv k

/-- Strict termination measure decrease for Algorithm 1: resolving any contested receiver
`j ∈ contestedReceivers SLoc` strictly decreases `∑ k : K, (Kavail k).card` because at least one
losing claimant removes `j ∈ SLoc k ⊆ Kavail k` from its available-neighbor set. -/
theorem sum_card_updateAvail_lt {K : Type*} [Fintype K] [DecidableEq K]
    {Kavail SLoc : K → Finset K} {j kStar : K} (hj : j ∈ contestedReceivers SLoc)
    (hInv : ∀ k, SLoc k ⊆ Kavail k) :
    ∑ k : K, (updateAvail Kavail SLoc j kStar k).card < ∑ k : K, (Kavail k).card := by
  obtain ⟨k₁, k₂, hne, hk₁, hk₂⟩ := mem_contestedReceivers_iff.1 hj
  have hEx : ∃ k₀, k₀ ∈ (claimingTransmitters SLoc j).erase kStar ∧ j ∈ SLoc k₀ := by
    by_cases h1 : k₁ = kStar
    · exact ⟨k₂, Finset.mem_erase.2 ⟨fun h2 ↦ hne (h1.trans h2.symm),
        mem_claimingTransmitters_iff.2 hk₂⟩, hk₂⟩
    · exact ⟨k₁, Finset.mem_erase.2 ⟨h1, mem_claimingTransmitters_iff.2 hk₁⟩, hk₁⟩
  obtain ⟨k₀, hk₀_mem, hk₀_sub⟩ := hEx
  refine Finset.sum_lt_sum
    (fun k _ ↦ Finset.card_le_card (updateAvail_subset Kavail SLoc j kStar k))
    ⟨k₀, Finset.mem_univ k₀, ?_⟩
  rw [updateAvail_apply]
  simp only [hk₀_mem, ↓reduceIte]
  exact Finset.card_erase_lt_of_mem (hInv k₀ hk₀_sub)

/-- Iterated distributed receiver-collision resolution (Algorithm 1): repeatedly selects a
contested receiver `j ∈ contestedReceivers SLoc`, applies `step Kavail SLoc j hj` to choose a
winning transmitter and re-solved schedules on `(Kavail k).erase j`, updates available-neighbor
sets via `updateAvail` and schedules via `resolveReceiver`, and terminates when no receiver remains
contested. -/
noncomputable def resolveAllConflicts {K : Type*} [Fintype K] [DecidableEq K]
    (step : ∀ (_Kavail S : K → Finset K) (j : K),
      j ∈ contestedReceivers S → K × (K → Finset K))
    (hAltSub : ∀ Kavail S j hj k, (∀ k', S k' ⊆ Kavail k') →
      k ∈ (claimingTransmitters S j).erase (step Kavail S j hj).1 →
      (step Kavail S j hj).2 k ⊆ (Kavail k).erase j)
    (Kavail SLoc : K → Finset K) (hInv : ∀ k, SLoc k ⊆ Kavail k) : K → Finset K :=
  if hNe : (contestedReceivers SLoc).Nonempty then
    let j := hNe.choose
    let hj := hNe.choose_spec
    let res := step Kavail SLoc j hj
    resolveAllConflicts step hAltSub (updateAvail Kavail SLoc j res.1)
      (resolveReceiver SLoc res.2 j res.1)
      (resolveReceiver_subset_updateAvail hInv fun k hk ↦ hAltSub Kavail SLoc j hj k hInv hk)
  else SLoc
termination_by ∑ k : K, (Kavail k).card
decreasing_by
  exact sum_card_updateAvail_lt hj hInv

/-- Termination correctness of `resolveAllConflicts`: the output schedules have no contested
receivers (`contestedReceivers ... = ∅`), are pairwise disjoint across transmitters `k : K`, and
remain within the initial available-neighbor sets `Kavail k`. -/
theorem pairwiseDisjoint_resolveAllConflicts {K : Type*} [Fintype K] [DecidableEq K]
    (step : ∀ (_Kavail S : K → Finset K) (j : K),
      j ∈ contestedReceivers S → K × (K → Finset K))
    (hAltSub : ∀ Kavail S j hj k, (∀ k', S k' ⊆ Kavail k') →
      k ∈ (claimingTransmitters S j).erase (step Kavail S j hj).1 →
      (step Kavail S j hj).2 k ⊆ (Kavail k).erase j)
    (Kavail SLoc : K → Finset K) (hInv : ∀ k, SLoc k ⊆ Kavail k) :
    contestedReceivers (resolveAllConflicts step hAltSub Kavail SLoc hInv) = ∅ ∧
      (Set.univ : Set K).PairwiseDisjoint (resolveAllConflicts step hAltSub Kavail SLoc hInv) ∧
      ∀ k, resolveAllConflicts step hAltSub Kavail SLoc hInv k ⊆ Kavail k := by
  have hMain :
      contestedReceivers (resolveAllConflicts step hAltSub Kavail SLoc hInv) = ∅ ∧
        ∀ k, resolveAllConflicts step hAltSub Kavail SLoc hInv k ⊆ Kavail k := by
    induction hcard : ∑ k : K, (Kavail k).card using Nat.strong_induction_on
        generalizing Kavail SLoc hInv with
    | ind n ih =>
      rw [resolveAllConflicts]
      split_ifs with hNe
      · let j := hNe.choose
        let hj := hNe.choose_spec
        let res := step Kavail SLoc j hj
        have hlt : ∑ k : K, (updateAvail Kavail SLoc j res.1 k).card < n :=
          hcard ▸ sum_card_updateAvail_lt hj hInv
        obtain ⟨hEmpty, hSub'⟩ :=
          ih _ hlt (updateAvail Kavail SLoc j res.1) (resolveReceiver SLoc res.2 j res.1)
            (resolveReceiver_subset_updateAvail hInv fun k hk ↦ hAltSub Kavail SLoc j hj k hInv hk)
            rfl
        exact ⟨hEmpty, fun k ↦ (hSub' k).trans (updateAvail_subset Kavail SLoc j res.1 k)⟩
      · exact ⟨Finset.not_nonempty_iff_eq_empty.1 hNe, hInv⟩
  exact ⟨hMain.1, contestedReceivers_eq_empty_iff_pairwiseDisjoint.1 hMain.1, hMain.2⟩

/-- Concrete four-UAV non-vacuity witness for Algorithm 1 without the subset restriction: with
loopless available-neighbor sets (`∀ k, k ∉ Kavail k`), transmitters `0` and `1` both initially
claim receiver `2`, transmitter `1` strictly maximizes `conflictResolutionScore` on `{0, 1}`,
transmitter `0` erases `2` from `Kavail 0 = {2, 3}` and re-solves a fresh non-subset schedule
`{3} ⊈ {2}`, and `resolveAllConflicts` terminates with pairwise disjoint schedules `0 ↦ {3}`,
`1 ↦ {2}`, `2 ↦ ∅`, `3 ↦ ∅`. -/
theorem resolveAllConflicts_nonSubset_witness :
    ∃ (Kavail SLoc : Fin 4 → Finset (Fin 4))
      (hInv : ∀ k, SLoc k ⊆ Kavail k)
      (M Mtilde : Fin 4 → ℝ)
      (step : ∀ (_Kavail S : Fin 4 → Finset (Fin 4)) (j : Fin 4),
        j ∈ contestedReceivers S → Fin 4 × (Fin 4 → Finset (Fin 4)))
      (hAltSub : ∀ Kavail S j hj k, (∀ k', S k' ⊆ Kavail k') →
        k ∈ (claimingTransmitters S j).erase (step Kavail S j hj).1 →
        (step Kavail S j hj).2 k ⊆ (Kavail k).erase j)
      (hj : (2 : Fin 4) ∈ contestedReceivers SLoc),
      (∀ k, k ∉ Kavail k) ∧
      Kavail 0 = {2, 3} ∧
      claimingTransmitters SLoc 2 = {0, 1} ∧
      (∀ k ∈ (claimingTransmitters SLoc 2).erase 1,
        conflictResolutionScore (claimingTransmitters SLoc 2) M Mtilde k <
          conflictResolutionScore (claimingTransmitters SLoc 2) M Mtilde 1) ∧
      (step Kavail SLoc 2 hj).1 = 1 ∧
      (step Kavail SLoc 2 hj).2 0 = {3} ∧
      ¬ ((step Kavail SLoc 2 hj).2 0 ⊆ SLoc 0) ∧
      (Set.univ : Set (Fin 4)).PairwiseDisjoint
        (resolveAllConflicts step hAltSub Kavail SLoc hInv) ∧
      resolveAllConflicts step hAltSub Kavail SLoc hInv 0 = {3} ∧
      resolveAllConflicts step hAltSub Kavail SLoc hInv 1 = {2} ∧
      resolveAllConflicts step hAltSub Kavail SLoc hInv 2 = ∅ ∧
      resolveAllConflicts step hAltSub Kavail SLoc hInv 3 = ∅ := by
  let Kavail : Fin 4 → Finset (Fin 4) := ![{2, 3}, {2}, ∅, ∅]
  let SLoc : Fin 4 → Finset (Fin 4) := ![{2}, {2}, ∅, ∅]
  have hInv : ∀ k, SLoc k ⊆ Kavail k := by decide
  let M : Fin 4 → ℝ := ![5, 8, 0, 0]
  let Mtilde : Fin 4 → ℝ := ![4, 0, 0, 0]
  let step : ∀ (_Kavail S : Fin 4 → Finset (Fin 4)) (j : Fin 4),
      j ∈ contestedReceivers S → Fin 4 × (Fin 4 → Finset (Fin 4)) :=
    fun Kavail _ j _ ↦ (1, fun k ↦ (Kavail k).erase j)
  have hAltSub : ∀ Kavail S j hj k, (∀ k', S k' ⊆ Kavail k') →
      k ∈ (claimingTransmitters S j).erase (step Kavail S j hj).1 →
      (step Kavail S j hj).2 k ⊆ (Kavail k).erase j := fun _ _ _ _ _ _ _ ↦ Finset.Subset.refl _
  have hCont : contestedReceivers SLoc = {2} := by
    rw [contestedReceivers_def]; decide
  have hj : (2 : Fin 4) ∈ contestedReceivers SLoc := by
    rw [hCont]; exact Finset.mem_singleton_self 2
  have hClaim : claimingTransmitters SLoc 2 = {0, 1} := by
    rw [claimingTransmitters_def]; decide
  have hScore : ∀ k ∈ (claimingTransmitters SLoc 2).erase 1,
      conflictResolutionScore (claimingTransmitters SLoc 2) M Mtilde k <
        conflictResolutionScore (claimingTransmitters SLoc 2) M Mtilde 1 := by
    rw [hClaim]
    intro k hk
    have hk0 : k = 0 := by
      have hErase : ({0, 1} : Finset (Fin 4)).erase 1 = {0} := by decide
      rw [hErase, Finset.mem_singleton] at hk
      exact hk
    subst hk0
    have hE0 : ({0, 1} : Finset (Fin 4)).erase 0 = {1} := by decide
    have hE1 : ({0, 1} : Finset (Fin 4)).erase 1 = {0} := by decide
    rw [conflictResolutionScore_def, conflictResolutionScore_def, hE0, hE1]
    simp only [Finset.sum_singleton, M, Mtilde, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
  have hNe : (contestedReceivers SLoc).Nonempty := ⟨2, hj⟩
  have hChoose : hNe.choose = 2 :=
    Finset.mem_singleton.1 (hCont ▸ hNe.choose_spec)
  have hNextEq :
      resolveReceiver SLoc (step Kavail SLoc hNe.choose hNe.choose_spec).2
        hNe.choose (step Kavail SLoc hNe.choose hNe.choose_spec).1 =
      resolveReceiver SLoc (fun k ↦ (Kavail k).erase 2) 2 1 := by
    simp only [hChoose, step]
  have hNextEmpty :
      contestedReceivers
          (resolveReceiver SLoc (step Kavail SLoc hNe.choose hNe.choose_spec).2
            hNe.choose (step Kavail SLoc hNe.choose hNe.choose_spec).1) = ∅ := by
    rw [hNextEq, contestedReceivers_def]
    decide
  have hOut : resolveAllConflicts step hAltSub Kavail SLoc hInv =
      resolveReceiver SLoc (fun k ↦ (Kavail k).erase 2) 2 1 := by
    rw [resolveAllConflicts]
    simp only [hNe, ↓reduceDIte]
    rw [resolveAllConflicts]
    have hNotNe :
        ¬ (contestedReceivers
            (resolveReceiver SLoc (step Kavail SLoc hNe.choose hNe.choose_spec).2
              hNe.choose (step Kavail SLoc hNe.choose hNe.choose_spec).1)).Nonempty :=
      Finset.not_nonempty_iff_eq_empty.2 hNextEmpty
    simp only [hNotNe, ↓reduceDIte]
    exact hNextEq
  refine ⟨Kavail, SLoc, hInv, M, Mtilde, step, hAltSub, hj,
    by decide, rfl, hClaim, hScore, rfl, by decide, by decide,
    (pairwiseDisjoint_resolveAllConflicts step hAltSub Kavail SLoc hInv).2.1,
    ?_, ?_, ?_, ?_⟩
  · rw [hOut]; decide
  · rw [hOut]; decide
  · rw [hOut]; decide
  · rw [hOut]; decide

/-- Global conflict-graph independence from per-transmitter independent sets: if each transmitter
`k`'s local schedule `S k` is an independent set in `dissemConflictGraph H` with `v.tx = k`, the
receiver sets `(S k).image DissemAssoc.rx` are pairwise disjoint across `k`, all vertices share a
common transmission rate, and no transmitter is scheduled as another transmitter's receiver, then
`Finset.univ.biUnion S` is an independent set in `dissemConflictGraph H`. -/
theorem indepSet_biUnion_of_pairwiseDisjoint {K R : Type*} [Fintype K] [DecidableEq K]
    [DecidableEq R] {H : K → Finset K} (S : K → Finset (DissemAssoc K R))
    (hInd : ∀ k, (dissemConflictGraph H).IsIndepSet (S k : Set (DissemAssoc K R)))
    (hTx : ∀ k, ∀ v ∈ S k, v.tx = k)
    (hDisj : (Set.univ : Set K).PairwiseDisjoint fun k ↦ (S k).image DissemAssoc.rx)
    (hRate : ∀ k k', ∀ v ∈ S k, ∀ v' ∈ S k', v.rate = v'.rate)
    (hHD : ∀ k k', ∀ v ∈ S k, ∀ v' ∈ S k', v.tx ≠ v'.rx) :
    (dissemConflictGraph H).IsIndepSet
      ((Finset.univ.biUnion S : Finset (DissemAssoc K R)) : Set (DissemAssoc K R)) := by
  intro v hv v' hv' hne hadj
  rw [Finset.mem_coe, Finset.mem_biUnion] at hv hv'
  obtain ⟨k, _, hv⟩ := hv
  obtain ⟨k', _, hv'⟩ := hv'
  rcases eq_or_ne k k' with rfl | hkk'
  · exact hInd k hv hv' hne hadj
  · rcases (dissemConflictGraph_adj_iff.1 hadj).2 with hCC1 | hCC2 | hCC3 | hCC4
    · rw [dissemCC1_def] at hCC1
      exact hkk' ((hTx k v hv).symm.trans (hCC1.1.trans (hTx k' v' hv')))
    · rw [dissemCC2_def] at hCC2
      exact hCC2 (hRate k k' v hv v' hv')
    · rw [dissemCC3_def] at hCC3
      have hdisj := Finset.disjoint_left.1
        (hDisj (Set.mem_univ k) (Set.mem_univ k') hkk')
      exact hdisj (Finset.mem_image_of_mem DissemAssoc.rx hv)
        (hCC3.2 ▸ Finset.mem_image_of_mem DissemAssoc.rx hv')
    · rw [dissemCC4_def] at hCC4
      rcases hCC4 with h1 | h2
      · exact hHD k k' v hv v' hv' h1
      · exact hHD k' k v' hv' v hv h2

/-! ### Complete-Graph `K`-Round Consensus and Dissemination Gap Bounds -/

/-- Single-round side-information update when transmitter `tx` broadcasts model `tx` to all
adjacent UAVs in `G`. -/
def broadcastRoundUpdate {K : Type*} [DecidableEq K] (G : SimpleGraph K) [DecidableRel G.Adj]
    (H : K → Finset K) (tx : K) : K → Finset K :=
  fun i ↦ if G.Adj tx i then insert tx (H i) else H i

theorem broadcastRoundUpdate_def {K : Type*} [DecidableEq K] (G : SimpleGraph K)
    [DecidableRel G.Adj] (H : K → Finset K) (tx : K) :
    broadcastRoundUpdate G H tx = fun i ↦ if G.Adj tx i then insert tx (H i) else H i := by rfl

@[simp] theorem broadcastRoundUpdate_apply {K : Type*} [DecidableEq K] (G : SimpleGraph K)
    [DecidableRel G.Adj] (H : K → Finset K) (tx i : K) :
    broadcastRoundUpdate G H tx i = if G.Adj tx i then insert tx (H i) else H i := by rfl

/-- Sequential side-information state after broadcasting along the transmitter sequence `order`. -/
def seqBroadcastState {K : Type*} [DecidableEq K] (G : SimpleGraph K) [DecidableRel G.Adj]
    (H₀ : K → Finset K) (order : List K) : K → Finset K :=
  order.foldl (broadcastRoundUpdate G) H₀

theorem seqBroadcastState_def {K : Type*} [DecidableEq K] (G : SimpleGraph K)
    [DecidableRel G.Adj] (H₀ : K → Finset K) (order : List K) :
    seqBroadcastState G H₀ order = order.foldl (broadcastRoundUpdate G) H₀ := by rfl

private theorem subset_broadcastRoundUpdate {K : Type*} [DecidableEq K] (G : SimpleGraph K)
    [DecidableRel G.Adj] (H : K → Finset K) (tx i : K) :
    H i ⊆ broadcastRoundUpdate G H tx i := by
  rw [broadcastRoundUpdate_apply]
  split_ifs
  · exact Finset.subset_insert tx (H i)
  · exact Finset.Subset.refl _

private theorem subset_seqBroadcastState {K : Type*} [DecidableEq K] (G : SimpleGraph K)
    [DecidableRel G.Adj] (H₀ : K → Finset K) (order : List K) (i : K) :
    H₀ i ⊆ seqBroadcastState G H₀ order i := by
  induction order generalizing H₀ with
  | nil => exact Finset.Subset.refl _
  | cons tx rest ih =>
    exact (subset_broadcastRoundUpdate G H₀ tx i).trans (ih (broadcastRoundUpdate G H₀ tx))

private theorem mem_seqBroadcastState_top {K : Type*} [DecidableEq K] (H₀ : K → Finset K)
    (hself : ∀ k, k ∈ H₀ k) (order : List K) {m : K} (hm : m ∈ order) (i : K) :
    m ∈ seqBroadcastState (⊤ : SimpleGraph K) H₀ order i := by
  induction order generalizing H₀ with
  | nil => cases hm
  | cons tx rest ih =>
    have hself' : ∀ k, k ∈ broadcastRoundUpdate (⊤ : SimpleGraph K) H₀ tx k := fun k ↦
      subset_broadcastRoundUpdate (⊤ : SimpleGraph K) H₀ tx k (hself k)
    rcases List.mem_cons.1 hm with rfl | hrest
    · apply subset_seqBroadcastState (⊤ : SimpleGraph K) _ rest i
      rw [broadcastRoundUpdate_apply]
      rcases eq_or_ne m i with rfl | hne
      · simp [hself m]
      · simp [hne]
    · exact ih (broadcastRoundUpdate (⊤ : SimpleGraph K) H₀ tx) hself' hrest

/-- On the complete air-to-air graph `(⊤ : SimpleGraph K)`, after `Fintype.card K` sequential
broadcast rounds along any enumeration `e : Fin (Fintype.card K) ≃ K`, every UAV `k : K` holds
`HasAllModels` (`H k = Finset.univ` and `unknownModels (H k) = ∅`). -/
theorem hasAllModels_seqBroadcastState_top {K : Type*} [Fintype K] [DecidableEq K]
    (e : Fin (Fintype.card K) ≃ K) (k : K) :
    (List.ofFn e).length = Fintype.card K ∧
      HasAllModels (seqBroadcastState (⊤ : SimpleGraph K) initKnownModels (List.ofFn e) k) ∧
      unknownModels (seqBroadcastState (⊤ : SimpleGraph K) initKnownModels (List.ofFn e) k) =
        ∅ := by
  have hall :
      HasAllModels (seqBroadcastState (⊤ : SimpleGraph K) initKnownModels (List.ofFn e) k) := by
    rw [hasAllModels_iff]
    refine Finset.eq_univ_of_forall fun m ↦ ?_
    apply mem_seqBroadcastState_top initKnownModels (fun j ↦ by simp) (List.ofFn e) _ k
    rw [List.mem_ofFn]; exact ⟨e.symm m, e.apply_symm_apply m⟩
  exact ⟨List.length_ofFn, hall, hasAllModels_iff_unknownModels_eq_empty.1 hall⟩

/-- Minimum dissemination round index `sInf {l : ℕ | j ∈ H l k}` at which UAV `k` acquires the
local aggregated model of UAV `j` along a round trajectory `H : ℕ → K → Finset K`. -/
noncomputable def dissemGap {K : Type*} (H : ℕ → K → Finset K) (j k : K) : ℕ :=
  sInf {l : ℕ | j ∈ H l k}

theorem dissemGap_def {K : Type*} (H : ℕ → K → Finset K) (j k : K) :
    dissemGap H j k = sInf {l : ℕ | j ∈ H l k} := by rfl

theorem dissemGap_le_of_hasAllModels {K : Type*} [Fintype K] {H : ℕ → K → Finset K} {α : ℕ}
    {k : K} (hα : HasAllModels (H α k)) (j : K) : dissemGap H j k ≤ α := by
  rw [dissemGap_def]; apply Nat.sInf_le
  change j ∈ H α k; rw [hasAllModels_iff.1 hα]; exact Finset.mem_univ j

/-- Maximum dissemination gap `sup'_{j ∈ univ} (δ t j k)` at UAV `k` and global iteration `t`. -/
def maxDissemGap {ι K : Type*} [Fintype K] [Nonempty K] (δ : ι → K → K → ℕ) (t : ι) (k : K) :
    ℕ :=
  Finset.univ.sup' Finset.univ_nonempty (fun j ↦ δ t j k)

theorem maxDissemGap_def {ι K : Type*} [Fintype K] [Nonempty K] (δ : ι → K → K → ℕ) (t : ι)
    (k : K) : maxDissemGap δ t k = Finset.univ.sup' Finset.univ_nonempty (fun j ↦ δ t j k) := by
  rfl

/-- Uniform dissemination gap bound: if every pairwise dissemination step count satisfies
`δ t j k ≤ α`, then `maxDissemGap δ t k ≤ α` uniformly over all `t` and `k`. -/
theorem maxDissemGap_le_of_bound {ι K : Type*} [Fintype K] [Nonempty K] {δ : ι → K → K → ℕ}
    {α : ℕ} (hδ : ∀ t j k, δ t j k ≤ α) (t : ι) (k : K) : maxDissemGap δ t k ≤ α := by
  rw [maxDissemGap_def, Finset.sup'_le_iff]; intro j _; exact hδ t j k

/-- Uniform `α`-round dissemination gap corollary when every UAV achieves `HasAllModels` at `α`. -/
theorem maxDissemGap_dissemGap_le {ι K : Type*} [Fintype K] [Nonempty K]
    {H : ι → ℕ → K → Finset K} {α : ℕ} (hα : ∀ t k, HasAllModels (H t α k)) (t : ι) (k : K) :
    maxDissemGap (fun t ↦ dissemGap (H t)) t k ≤ α :=
  maxDissemGap_le_of_bound (fun t j k ↦ dissemGap_le_of_hasAllModels (hα t k) j) t k

/-! ### Worked Five-UAV Dissemination Protocol and Latency Identity -/

/-- Directed air-to-air transmission rate matrix (in Mbps) for the five-UAV topology on `Fin 5`:
row 3 (`UAV 4`) has rate `15` Mbps to `UAV 1` (`0`) and `13` Mbps to `UAV 2` (`1`). -/
def fig3Rate : Fin 5 → Fin 5 → ℝ :=
  ![![0, 10, 0, 14, 0], ![12, 0, 9, 11, 0], ![0, 11, 0, 0, 15],
    ![15, 13, 0, 0, 0], ![0, 0, 16, 0, 0]]

private def fig3Adj : Fin 5 → Fin 5 → Bool
  | 0, 1 | 1, 0 | 0, 3 | 3, 0 | 1, 3 | 3, 1 | 1, 2 | 2, 1 | 2, 4 | 4, 2 => true
  | _, _ => false

/-- Undirected five-UAV air-to-air connectivity graph on `Fin 5`. -/
def fig3Graph : SimpleGraph (Fin 5) where
  Adj u v := fig3Adj u v = true
  symm := ⟨by decide⟩
  loopless := ⟨by decide⟩

theorem fig3Graph_adj_iff_rate_pos (u v : Fin 5) :
    fig3Graph.Adj u v ↔ 0 < fig3Rate u v := by
  fin_cases u <;> fin_cases v <;> simp [fig3Graph, fig3Adj, fig3Rate]

/-- The shortest-path hop distance between UAV 5 (`4 : Fin 5`) and UAV 1 (`0 : Fin 5`) in
`fig3Graph` is `3` (attained by `4 - 2 - 1 - 0`). -/
theorem fig3Graph_dist_uav5_uav1 : fig3Graph.dist 4 0 = 3 := by
  let w : fig3Graph.Walk 4 0 :=
    SimpleGraph.Walk.cons (v := 2) rfl
      (SimpleGraph.Walk.cons (v := 1) rfl (SimpleGraph.Walk.cons (v := 0) rfl .nil))
  apply le_antisymm
  · exact SimpleGraph.dist_le w
  · obtain ⟨p, hp⟩ := w.reachable.exists_walk_length_eq_dist
    rw [← hp]
    match p with
    | .cons _ (.cons _ (.cons _ _)) => simp
    | .cons ha1 .nil => cases ha1
    | .cons (v := mid) ha1 (.cons ha2 .nil) =>
      exact False.elim
        ((by decide : ∀ m : Fin 5, fig3Adj 4 m = true → fig3Adj m 0 = true → False) mid ha1 ha2)

/-- Bottleneck transmission rate adopted in each of the five dissemination rounds (`0..4`) on
`fig3Rate`. -/
noncomputable def fig3RoundRate : Fin 5 → ℝ
  | 0 => downlinkMulticastRate ({0, 3, 2} : Finset (Fin 5)) (by simp) (fig3Rate 1)
  | 1 => min (downlinkMulticastRate ({0, 1} : Finset (Fin 5)) (by simp) (fig3Rate 3))
      (fig3Rate 4 2)
  | 2 => downlinkMulticastRate ({1, 3} : Finset (Fin 5)) (by simp) (fig3Rate 0)
  | 3 => downlinkMulticastRate ({1, 4} : Finset (Fin 5)) (by simp) (fig3Rate 2)
  | 4 => downlinkMulticastRate ({1, 4} : Finset (Fin 5)) (by simp) (fig3Rate 2)

/-- Bottleneck multicast rates for the two global-model broadcast hops (`0, 1 : Fin 2`). -/
noncomputable def fig3BroadcastRate : Fin 2 → ℝ
  | 0 => downlinkMulticastRate ({0, 3, 2} : Finset (Fin 5)) (by simp) (fig3Rate 1)
  | 1 => fig3Rate 2 4

/-- Exact bottleneck rates `(9, 13, 10, 11, 11)` across the five dissemination rounds and `(9, 15)`
across the two global-model broadcast hops. -/
theorem fig3_round_rates_eq :
    fig3RoundRate 0 = 9 ∧ fig3RoundRate 1 = 13 ∧ fig3RoundRate 2 = 10 ∧
      fig3RoundRate 3 = 11 ∧ fig3RoundRate 4 = 11 ∧
      fig3BroadcastRate 0 = 9 ∧ fig3BroadcastRate 1 = 15 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [fig3RoundRate, fig3BroadcastRate, downlinkMulticastRate_def, fig3Rate] <;> norm_num

/-- Side-information trajectory `fig3State l k` across states `l = 0, …, 5` of the five-UAV
protocol. -/
def fig3State : Fin 6 → Fin 5 → Finset (Fin 5)
  | 0 => initKnownModels
  | 1 => ![{0, 1}, {1}, {2, 1}, {3, 1}, {4}]
  | 2 => ![{0, 1, 3}, {1, 3}, {2, 1, 4}, {3, 1}, {4}]
  | 3 => ![{0, 1, 3}, {1, 3, 0}, {2, 1, 4}, {3, 1, 0}, {4}]
  | 4 => ![{0, 1, 3}, {1, 3, 0, 4}, {2, 1, 4}, {3, 1, 0}, {4, 1}]
  | 5 => ![{0, 1, 3}, {0, 1, 2, 3, 4}, {2, 1, 4}, {3, 1, 0}, {4, 1, 2}]

/-- Neighbor sets in the five-UAV graph `fig3Graph`. -/
def fig3Neighbors (k : Fin 5) : Finset (Fin 5) :=
  Finset.univ.filter fun i ↦ fig3Adj k i = true

/-- Achievable discrete link rates (in Mbps) supported on directed edge `(k, i)` in `fig3Graph`. -/
noncomputable def fig3AchievableRates (k i : Fin 5) : Finset ℝ :=
  if fig3Adj k i = true then
    ({9, 10, 11, 12, 13, 14, 15, 16} : Finset ℝ).filter fun r ↦ r ≤ fig3Rate k i
  else ∅

/-- Scheduled dissemination associations for round `l : Fin 5` of the five-UAV protocol. -/
noncomputable def fig3RoundSchedule : Fin 5 → Finset (DissemAssoc (Fin 5) ℝ)
  | 0 => {⟨1, 0, 1, 9⟩, ⟨1, 3, 1, 9⟩, ⟨1, 2, 1, 9⟩}
  | 1 => {⟨3, 0, 3, 13⟩, ⟨3, 1, 3, 13⟩, ⟨4, 2, 4, 13⟩}
  | 2 => {⟨0, 1, 0, 10⟩, ⟨0, 3, 0, 10⟩}
  | 3 => {⟨2, 1, 4, 11⟩, ⟨2, 4, 1, 11⟩}
  | 4 => {⟨2, 1, 2, 11⟩, ⟨2, 4, 2, 11⟩}

private lemma fig3_indepSet_round_0 :
    (dissemConflictGraph (fig3State 0)).IsIndepSet
      (fig3RoundSchedule 0 : Set (DissemAssoc (Fin 5) ℝ)) := by
  intro v hv v' hv' hne hadj
  simp only [Finset.mem_coe, fig3RoundSchedule, Finset.mem_insert, Finset.mem_singleton] at hv hv'
  simp only [dissemConflictGraph_adj_iff, dissemCC1_def, dissemCC2_def, dissemCC3_def,
    dissemCC4_def, fig3State] at hadj
  rcases hv with rfl | rfl | rfl <;> rcases hv' with rfl | rfl | rfl <;>
    simp at hne hadj

private lemma fig3_indepSet_round_1 :
    (dissemConflictGraph (fig3State 1)).IsIndepSet
      (fig3RoundSchedule 1 : Set (DissemAssoc (Fin 5) ℝ)) := by
  intro v hv v' hv' hne hadj
  simp only [Finset.mem_coe, fig3RoundSchedule, Finset.mem_insert, Finset.mem_singleton] at hv hv'
  simp only [dissemConflictGraph_adj_iff, dissemCC1_def, dissemCC2_def, dissemCC3_def,
    dissemCC4_def, fig3State] at hadj
  rcases hv with rfl | rfl | rfl <;> rcases hv' with rfl | rfl | rfl <;>
    simp at hne hadj

private lemma isIndepSet_pair_of_not_adj {H : Fin 5 → Finset (Fin 5)}
    {a b : DissemAssoc (Fin 5) ℝ} (h : ¬ (dissemConflictGraph H).Adj a b) :
    (dissemConflictGraph H).IsIndepSet ({a, b} : Set (DissemAssoc (Fin 5) ℝ)) := by
  intro v hv v' hv' hne hadj
  rcases hv with rfl | rfl <;> rcases hv' with rfl | rfl
  · exact hne rfl
  · exact h hadj
  · exact h ((dissemConflictGraph H).adj_symm hadj)
  · exact hne rfl

private lemma fig3_indepSet_round_2 :
    (dissemConflictGraph (fig3State 2)).IsIndepSet
      (fig3RoundSchedule 2 : Set (DissemAssoc (Fin 5) ℝ)) := by
  simpa only [fig3RoundSchedule, Finset.coe_insert, Finset.coe_singleton] using
    isIndepSet_pair_of_not_adj (H := fig3State 2) (by
      simp [dissemConflictGraph_adj_iff, dissemCC1_def, dissemCC2_def, dissemCC3_def,
        dissemCC4_def, fig3State])

private lemma fig3_indepSet_round_3 :
    (dissemConflictGraph (fig3State 3)).IsIndepSet
      (fig3RoundSchedule 3 : Set (DissemAssoc (Fin 5) ℝ)) := by
  simpa only [fig3RoundSchedule, Finset.coe_insert, Finset.coe_singleton] using
    isIndepSet_pair_of_not_adj (H := fig3State 3) (by
      simp [dissemConflictGraph_adj_iff, dissemCC1_def, dissemCC2_def, dissemCC3_def,
        dissemCC4_def, fig3State])

private lemma fig3_indepSet_round_4 :
    (dissemConflictGraph (fig3State 4)).IsIndepSet
      (fig3RoundSchedule 4 : Set (DissemAssoc (Fin 5) ℝ)) := by
  simpa only [fig3RoundSchedule, Finset.coe_insert, Finset.coe_singleton] using
    isIndepSet_pair_of_not_adj (H := fig3State 4) (by
      simp [dissemConflictGraph_adj_iff, dissemCC1_def, dissemCC2_def, dissemCC3_def,
        dissemCC4_def, fig3State])

private lemma isValid_fig3_assoc {H : Fin 5 → Finset (Fin 5)} {tx rx model : Fin 5} {rate : ℝ}
    (hWant : (Finset.univ \ H rx).Nonempty) (hAdj : fig3Adj tx rx = true)
    (hTx : model ∈ H tx) (hRx : model ∉ H rx)
    (hSet : rate ∈ ({9, 10, 11, 12, 13, 14, 15, 16} : Finset ℝ))
    (hLe : rate ≤ fig3Rate tx rx) :
    IsValidDissemAssoc H fig3Neighbors fig3AchievableRates ⟨tx, rx, model, rate⟩ := by
  rw [isValidDissemAssoc_iff, Finset.mem_inter, Finset.mem_inter, mem_wantingUAVs_iff,
    mem_unknownModels_iff, unknownModels_def]
  refine ⟨⟨hWant, ?_⟩, ⟨hTx, hRx⟩, ?_⟩
  · simp [fig3Neighbors, hAdj]
  · simp [fig3AchievableRates, hAdj, hSet, hLe]

/-- Every round `l : Fin 5` of the five-UAV protocol schedules valid vertices forming an
independent set in `dissemConflictGraph (fig3State l)` at rate `fig3RoundRate l`, and delivering
the scheduled models advances `fig3State l` to `fig3State l.succ`. -/
theorem fig3_round_transitions (l : Fin 5) :
    (∀ v ∈ fig3RoundSchedule l,
        IsValidDissemAssoc (fig3State l.castSucc) fig3Neighbors fig3AchievableRates v ∧
          v.rate = fig3RoundRate l) ∧
      (dissemConflictGraph (fig3State l.castSucc)).IsIndepSet
        (fig3RoundSchedule l : Set (DissemAssoc (Fin 5) ℝ)) ∧
      (∀ i : Fin 5, fig3State l.succ i =
        fig3State l.castSucc i ∪
          ((fig3RoundSchedule l).filter fun v ↦ v.rx = i).image DissemAssoc.model) := by
  have hRates := fig3_round_rates_eq
  fin_cases l
  · refine ⟨fun v hv ↦ ?_, fig3_indepSet_round_0, fun i ↦ ?_⟩
    · simp only [fig3RoundSchedule, Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl | rfl <;>
        exact ⟨isValid_fig3_assoc
          (by simp only [Fin.zero_eta, Fin.isValue, Fin.castSucc_zero, fig3State,
            initKnownModels_def]; decide) rfl
          (by simp [fig3State, initKnownModels_def]) (by simp [fig3State, initKnownModels_def])
          (by norm_num) (by norm_num [fig3Rate]), hRates.1.symm⟩
    · simp only [fig3RoundSchedule, Finset.filter_insert, Finset.filter_singleton]
      fin_cases i <;>
        (simp only [Fin.zero_eta, Fin.isValue, Fin.succ_zero_eq_one, Fin.castSucc_zero,
          fig3State, initKnownModels_def]; decide)
  · refine ⟨fun v hv ↦ ?_, fig3_indepSet_round_1, fun i ↦ ?_⟩
    · simp only [fig3RoundSchedule, Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl | rfl <;>
        exact ⟨isValid_fig3_assoc
          (by simp only [Fin.mk_one, Fin.isValue, Fin.castSucc_one, fig3State]; decide) rfl
          (by simp [fig3State]) (by simp [fig3State]) (by norm_num)
          (by norm_num [fig3Rate]), hRates.2.1.symm⟩
    · simp only [fig3RoundSchedule, Finset.filter_insert, Finset.filter_singleton]
      fin_cases i <;>
        (simp only [Fin.mk_one, Fin.isValue, Fin.succ_one_eq_two, Fin.castSucc_one,
          fig3State]; decide)
  · refine ⟨fun v hv ↦ ?_, fig3_indepSet_round_2, fun i ↦ ?_⟩
    · simp only [fig3RoundSchedule, Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl <;>
        exact ⟨isValid_fig3_assoc
          (by simp only [Fin.reduceFinMk, Fin.reduceCastSucc, Fin.isValue, fig3State]; decide) rfl
          (by simp [fig3State]) (by simp [fig3State]) (by norm_num)
          (by norm_num [fig3Rate]), hRates.2.2.1.symm⟩
    · simp only [fig3RoundSchedule, Finset.filter_insert, Finset.filter_singleton]
      fin_cases i <;>
        (simp only [Fin.reduceFinMk, Fin.reduceSucc, Fin.reduceCastSucc, Fin.isValue,
          fig3State]; decide)
  · refine ⟨fun v hv ↦ ?_, fig3_indepSet_round_3, fun i ↦ ?_⟩
    · simp only [fig3RoundSchedule, Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl <;>
        exact ⟨isValid_fig3_assoc
          (by simp only [Fin.reduceFinMk, Fin.reduceCastSucc, Fin.isValue, fig3State]; decide) rfl
          (by simp [fig3State]) (by simp [fig3State]) (by norm_num)
          (by norm_num [fig3Rate]), hRates.2.2.2.1.symm⟩
    · simp only [fig3RoundSchedule, Finset.filter_insert, Finset.filter_singleton]
      fin_cases i <;>
        (simp only [Fin.reduceFinMk, Fin.reduceSucc, Fin.reduceCastSucc, Fin.isValue,
          fig3State]; decide)
  · refine ⟨fun v hv ↦ ?_, fig3_indepSet_round_4, fun i ↦ ?_⟩
    · simp only [fig3RoundSchedule, Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl <;>
        exact ⟨isValid_fig3_assoc
          (by simp only [Fin.reduceFinMk, Fin.reduceCastSucc, Fin.isValue, fig3State]; decide) rfl
          (by simp [fig3State]) (by simp [fig3State]) (by norm_num)
          (by norm_num [fig3Rate]), hRates.2.2.2.2.1.symm⟩
    · simp only [fig3RoundSchedule, Finset.filter_insert, Finset.filter_singleton]
      fin_cases i <;>
        (simp only [Fin.reduceFinMk, Fin.reduceSucc, Fin.reduceCastSucc, Fin.isValue,
          fig3State]; decide)

/-- For the coded two-model transmission by UAV 3 (`2 : Fin 5`) at state `3`, the scheduled pair
forms an independent set in `dissemConflictGraph (fig3State 3)` and `{4, 1}` is `IsDecodableTarget`
at both UAV 2 (`1`) and UAV 5 (`4`). -/
theorem fig3_round4_xor_sound :
    (dissemConflictGraph (fig3State 3)).IsIndepSet
        ({⟨2, 1, 4, (11 : ℝ)⟩, ⟨2, 4, 1, (11 : ℝ)⟩} : Set (DissemAssoc (Fin 5) ℝ)) ∧
      IsDecodableTarget (fig3State 3 1) {4, 1} 4 ∧
      IsDecodableTarget (fig3State 3 4) {4, 1} 1 := by
  refine ⟨?_, by rw [isDecodableTarget_iff]; decide, by rw [isDecodableTarget_iff]; decide⟩
  simpa [fig3RoundSchedule] using fig3_indepSet_round_3

/-- After the five dissemination rounds, UAV 2 (`1 : Fin 5`) holds `HasAllModels`
(`fig3State 5 1 = Finset.univ` and `unknownModels (fig3State 5 1) = ∅`). -/
theorem fig3_uav2_hasAllModels :
    HasAllModels (fig3State 5 1) ∧ unknownModels (fig3State 5 1) = ∅ := by
  have h : HasAllModels (fig3State 5 1) := by rw [hasAllModels_iff]; decide
  exact ⟨h, hasAllModels_iff_unknownModels_eq_empty.1 h⟩

/-- Total five-UAV dissemination and global-model broadcast duration across the five rounds and
two broadcast hops for payload size `s`. -/
noncomputable def fig3TotalDissemDuration (s : ℝ) : ℝ :=
  txDuration s (fig3RoundRate 0) + txDuration s (fig3RoundRate 1) +
    txDuration s (fig3RoundRate 2) + txDuration s (fig3RoundRate 3) +
    txDuration s (fig3RoundRate 4) + txDuration s (fig3BroadcastRate 0) +
    txDuration s (fig3BroadcastRate 1)

theorem fig3TotalDissemDuration_def (s : ℝ) :
    fig3TotalDissemDuration s =
      txDuration s (fig3RoundRate 0) + txDuration s (fig3RoundRate 1) +
        txDuration s (fig3RoundRate 2) + txDuration s (fig3RoundRate 3) +
        txDuration s (fig3RoundRate 4) + txDuration s (fig3BroadcastRate 0) +
        txDuration s (fig3BroadcastRate 1) := by rfl

/-- Exact seven-term dissemination latency identity for the five-UAV protocol. -/
theorem fig3TotalDissemDuration_eq (s : ℝ) :
    fig3TotalDissemDuration s =
      txDuration s 9 + txDuration s 13 + txDuration s 10 + txDuration s 11 +
        txDuration s 11 + txDuration s 9 + txDuration s 15 := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := fig3_round_rates_eq
  rw [fig3TotalDissemDuration_def, h1, h2, h3, h4, h5, h6, h7]

end Papers.arxiv_2303_00032
