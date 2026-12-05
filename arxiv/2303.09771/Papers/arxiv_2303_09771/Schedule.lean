module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sayar Karmakar, Moumanti Podder, Souvik
   Roy, Soumyarup Sadhukhan, "The spread of an epidemic: a game-theoretic approach",
   arXiv:2303.09771 (v1), https://arxiv.org/abs/2303.09771v1. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Card
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.MeasurableSpace.Instances
public import Mathlib.Order.Interval.Finset.Nat

import Mathlib.Data.Set.Countable
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Order.ConditionallyCompleteLattice.Basic

/-!
# Agent Move Schedules, First-Move Times, and Prior-Mover Sets

Foundational schedule combinatorics and cylinder measurability on the infinite agent-sequence
space `ℕ → Fin n` for the epidemic game model. For a population of `n` agents `Fin n` (with
initial infected agent `0 : Fin n`, corresponding to agent `1` in 1-indexed notation), this
module defines:

- `Papers.arxiv_2303_09771.infiniteSchedules`: the set $N_\infty$ of schedules in which
  every agent moves infinitely many times.
- `Papers.arxiv_2303_09771.firstMoveTime`: the first epoch $t_i(\undertilde{v})$ at which
  agent $i$ is selected to update their action.
- `Papers.arxiv_2303_09771.priorAgents`: the finite set $N_1(\undertilde{v})$ of agents
  whose first move strictly precedes the first move of agent `0`.

## Main declarations

- `Papers.arxiv_2303_09771.infiniteSchedules`
- `Papers.arxiv_2303_09771.measurableSet_infiniteSchedules`
- `Papers.arxiv_2303_09771.firstMoveTime`
- `Papers.arxiv_2303_09771.firstMoveTime_spec`
- `Papers.arxiv_2303_09771.firstMoveTime_eq_iff`
- `Papers.arxiv_2303_09771.measurable_firstMoveTime`
- `Papers.arxiv_2303_09771.priorAgents`
- `Papers.arxiv_2303_09771.priorAgents_eq_image_Iio`
- `Papers.arxiv_2303_09771.card_priorAgents_lt`

## Source correspondence

Source file: `diseasepaper.tex` (`arXiv:2303.09771v1`, §2):
- `\label{rem_3}` (`diseasepaper.tex:296-298`): definition and measurability of $N_\infty$
  (`infiniteSchedules`, `measurableSet_infiniteSchedules`).
- `diseasepaper.tex:303`: definitions and properties of $t_i(\undertilde{v})$ and
  $N_1(\undertilde{v})$ (`firstMoveTime`, `firstMoveTime_eq_iff`, `priorAgents`,
  `priorAgents_eq_image_Iio`).

## Formalization Notes

None.
-/

@[expose] public section

open scoped Finset

namespace Papers.arxiv_2303_09771

section InfiniteSchedules

/-- The set $N_\infty \subseteq (\mathbb{N} \to \mathrm{Fin}\,n)$ of infinite agent schedules in
which every agent is selected at infinitely many epochs. -/
def infiniteSchedules (n : ℕ) : Set (ℕ → Fin n) :=
  {v | ∀ i : Fin n, {t : ℕ | v t = i}.Infinite}

theorem infiniteSchedules_def (n : ℕ) :
    infiniteSchedules n = {v | ∀ i : Fin n, {t : ℕ | v t = i}.Infinite} :=
  rfl

@[simp, grind =]
theorem mem_infiniteSchedules_iff {n : ℕ} {v : ℕ → Fin n} :
    v ∈ infiniteSchedules n ↔ ∀ i : Fin n, {t : ℕ | v t = i}.Infinite :=
  Iff.rfl

/-- Along any schedule in `infiniteSchedules n`, every agent moves at some epoch `t ≥ t₀`. -/
theorem exists_ge_of_mem_infiniteSchedules {n : ℕ} {v : ℕ → Fin n}
    (hv : v ∈ infiniteSchedules n) (i : Fin n) (t₀ : ℕ) :
    ∃ t ≥ t₀, v t = i := by
  obtain ⟨t, ht_mem, ht_lt⟩ := (hv i).exists_gt t₀
  exact ⟨t, ht_lt.le, ht_mem⟩

/-- Along any schedule in `infiniteSchedules n`, every agent moves strictly after any epoch `t₀`. -/
theorem exists_gt_of_mem_infiniteSchedules {n : ℕ} {v : ℕ → Fin n}
    (hv : v ∈ infiniteSchedules n) (i : Fin n) (t₀ : ℕ) :
    ∃ t > t₀, v t = i := by
  obtain ⟨t, ht_mem, ht_gt⟩ := (hv i).exists_gt t₀
  exact ⟨t, ht_gt, ht_mem⟩

/-- Characterization of `infiniteSchedules n` by unbounded future occurrences of every agent. -/
theorem mem_infiniteSchedules_iff_forall_ge {n : ℕ} {v : ℕ → Fin n} :
    v ∈ infiniteSchedules n ↔ ∀ (i : Fin n) (t₀ : ℕ), ∃ t ≥ t₀, v t = i := by
  refine ⟨fun hv i t₀ ↦ exists_ge_of_mem_infiniteSchedules hv i t₀, fun h i ↦ ?_⟩
  rw [Set.infinite_iff_exists_gt]
  intro t₀
  obtain ⟨t, ht, hvt⟩ := h i (t₀ + 1)
  exact ⟨t, hvt, Nat.lt_of_succ_le ht⟩

/-- The set `infiniteSchedules n` is measurable in the product cylinder $\sigma$-algebra on
`ℕ → Fin n`. -/
theorem measurableSet_infiniteSchedules (n : ℕ) :
    MeasurableSet (infiniteSchedules n) := by
  have h_eq :
      infiniteSchedules n =
        ⋂ i : Fin n, ⋂ t₀ : ℕ, ⋃ t ∈ Set.Ici t₀, {v : ℕ → Fin n | v t = i} := by
    ext v
    simp only [mem_infiniteSchedules_iff_forall_ge, Set.mem_iInter, Set.mem_iUnion,
      Set.mem_Ici, Set.mem_ofPred_eq, exists_prop]
  rw [h_eq]
  refine MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun t₀ ↦
    MeasurableSet.biUnion (Set.to_countable _) fun t _ ↦
      measurableSet_eq_fun (measurable_pi_apply t) measurable_const

end InfiniteSchedules

section FirstMoveAndPriorAgents

/-- The first epoch $t_i(\undertilde{v}) = \inf\{t \in \mathbb{N} \mid \undertilde{v}_t = i\}$ at
which agent `i` is selected in schedule `v` (returning `0` via `sInf ∅ = 0` if `i` never appears
in `v`). -/
noncomputable def firstMoveTime {n : ℕ} (v : ℕ → Fin n) (i : Fin n) : ℕ :=
  sInf {t : ℕ | v t = i}

theorem firstMoveTime_def {n : ℕ} (v : ℕ → Fin n) (i : Fin n) :
    firstMoveTime v i = sInf {t : ℕ | v t = i} :=
  rfl

/-- If agent `i` moves at epoch `t`, then `firstMoveTime v i ≤ t`. -/
theorem firstMoveTime_le {n : ℕ} {v : ℕ → Fin n} {i : Fin n} {t : ℕ} (ht : v t = i) :
    firstMoveTime v i ≤ t :=
  Nat.sInf_le ht

/-- No epoch strictly before `firstMoveTime v i` selects agent `i`. -/
theorem ne_of_lt_firstMoveTime {n : ℕ} {v : ℕ → Fin n} {i : Fin n} {t : ℕ}
    (ht : t < firstMoveTime v i) : v t ≠ i :=
  fun hvt ↦ (firstMoveTime_le hvt).not_gt ht

/-- For `v ∈ infiniteSchedules n`, the schedule selects `i` at epoch `firstMoveTime v i`. -/
theorem firstMoveTime_spec {n : ℕ} {v : ℕ → Fin n} (hv : v ∈ infiniteSchedules n) (i : Fin n) :
    v (firstMoveTime v i) = i :=
  Nat.sInf_mem (hv i).nonempty

/-- Exact characterization of `firstMoveTime v i = l` for `v ∈ infiniteSchedules n`: epoch `l`
selects `i` and no earlier epoch `k < l` selects `i`. -/
theorem firstMoveTime_eq_iff {n : ℕ} {v : ℕ → Fin n} (hv : v ∈ infiniteSchedules n)
    {i : Fin n} {l : ℕ} :
    firstMoveTime v i = l ↔ v l = i ∧ ∀ k < l, v k ≠ i := by
  refine ⟨fun h ↦ ⟨h ▸ firstMoveTime_spec hv i, fun k hk ↦ ne_of_lt_firstMoveTime (h ▸ hk)⟩, ?_⟩
  rintro ⟨hvl, hlt⟩
  refine le_antisymm (firstMoveTime_le hvl) (le_of_not_gt fun hgt ↦ ?_)
  exact hlt (firstMoveTime v i) hgt (firstMoveTime_spec hv i)

/-- Distinct agents have distinct first-move epochs along any `v ∈ infiniteSchedules n`. -/
theorem firstMoveTime_injective {n : ℕ} {v : ℕ → Fin n} (hv : v ∈ infiniteSchedules n) :
    Function.Injective (firstMoveTime v) := by
  intro i j hij
  have hi := firstMoveTime_spec hv i
  have hj := firstMoveTime_spec hv j
  rw [hij] at hi
  exact hi.symm.trans hj

/-- The first-move time `v ↦ firstMoveTime v i` is measurable on `ℕ → Fin n`. -/
theorem measurable_firstMoveTime {n : ℕ} (i : Fin n) :
    Measurable (fun v : ℕ → Fin n ↦ firstMoveTime v i) := by
  refine measurable_to_countable' fun k ↦ ?_
  rcases k with _ | k
  · have h0 :
        (fun v : ℕ → Fin n ↦ firstMoveTime v i) ⁻¹' {0} =
          {v | v 0 = i} ∪ ⋂ t : ℕ, {v | v t ≠ i} := by
      ext v
      simp only [Set.mem_preimage, Set.mem_singleton_iff, firstMoveTime_def, Nat.sInf_eq_zero,
        Set.mem_ofPred_eq, Set.eq_empty_iff_forall_notMem, Set.mem_union, Set.mem_iInter]
    rw [h0]
    exact (measurableSet_eq_fun (measurable_pi_apply 0) measurable_const).union
      (MeasurableSet.iInter fun t ↦
        (measurableSet_eq_fun (measurable_pi_apply t) measurable_const).compl)
  · have hk :
        (fun v : ℕ → Fin n ↦ firstMoveTime v i) ⁻¹' {k + 1} =
          {v | v (k + 1) = i} ∩ ⋂ m ∈ Set.Iio (k + 1), {v | v m ≠ i} := by
      ext v
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_inter_iff, Set.mem_ofPred_eq,
        Set.mem_iInter, Set.mem_Iio]
      refine ⟨fun h ↦ ?_, ?_⟩
      · have hne : ({t : ℕ | v t = i}).Nonempty := by
          by_contra hemp
          rw [Set.not_nonempty_iff_eq_empty] at hemp
          simp [firstMoveTime_def, hemp] at h
        have hmem : v (firstMoveTime v i) = i := Nat.sInf_mem hne
        exact ⟨h ▸ hmem, fun m hm ↦ ne_of_lt_firstMoveTime (h.symm ▸ hm)⟩
      · rintro ⟨hvk, hlt⟩
        have hmem : v (firstMoveTime v i) = i :=
          Nat.sInf_mem (s := {t : ℕ | v t = i}) ⟨k + 1, hvk⟩
        exact le_antisymm (firstMoveTime_le hvk)
          (le_of_not_gt fun hgt ↦ hlt (firstMoveTime v i) hgt hmem)
    rw [hk]
    refine (measurableSet_eq_fun (measurable_pi_apply (k + 1)) measurable_const).inter ?_
    exact MeasurableSet.biInter (Set.to_countable _) fun m _ ↦
      (measurableSet_eq_fun (measurable_pi_apply m) measurable_const).compl

/-- The finite set $N_1(\undertilde{v}) = \{i \in \mathrm{Fin}\,n \mid t_i(\undertilde{v}) <
t_0(\undertilde{v})\}$ of agents who move strictly before the initial infected agent `0` (`1` in
1-indexed notation) moves for the first time. -/
noncomputable def priorAgents {n : ℕ} [NeZero n] (v : ℕ → Fin n) : Finset (Fin n) :=
  Finset.univ.filter fun i ↦ firstMoveTime v i < firstMoveTime v 0

theorem priorAgents_def {n : ℕ} [NeZero n] (v : ℕ → Fin n) :
    priorAgents v = Finset.univ.filter fun i ↦ firstMoveTime v i < firstMoveTime v 0 :=
  rfl

@[simp, grind =]
theorem mem_priorAgents_iff {n : ℕ} [NeZero n] {v : ℕ → Fin n} {i : Fin n} :
    i ∈ priorAgents v ↔ firstMoveTime v i < firstMoveTime v 0 := by
  simp [priorAgents]

/-- Initial infected agent `0` never belongs to `priorAgents v`. -/
theorem zero_notMem_priorAgents {n : ℕ} [NeZero n] (v : ℕ → Fin n) :
    (0 : Fin n) ∉ priorAgents v := by
  simp

/-- The cardinality of `priorAgents v` is strictly less than `n`. -/
theorem card_priorAgents_lt {n : ℕ} [NeZero n] (v : ℕ → Fin n) :
    #(priorAgents v) < n := by
  have hsub : priorAgents v ⊆ Finset.univ.erase 0 := fun i hi ↦
    Finset.mem_erase.2 ⟨fun h0 ↦ zero_notMem_priorAgents v (h0 ▸ hi), Finset.mem_univ i⟩
  have hpos : 0 < n := NeZero.pos n
  calc
    #(priorAgents v) ≤ #(Finset.univ.erase (0 : Fin n)) := Finset.card_le_card hsub
    _ = n - 1 := by simp [Finset.card_erase_of_mem]
    _ < n := Nat.sub_lt hpos Nat.one_pos

/-- Along any `v ∈ infiniteSchedules n`, `priorAgents v` equals the image of the prefix epochs
`Finset.Iio (firstMoveTime v 0)` under `v`. -/
theorem priorAgents_eq_image_Iio {n : ℕ} [NeZero n] {v : ℕ → Fin n}
    (hv : v ∈ infiniteSchedules n) :
    priorAgents v = (Finset.Iio (firstMoveTime v 0)).image v := by
  ext i
  simp only [mem_priorAgents_iff, Finset.mem_image, Finset.mem_Iio]
  exact ⟨fun hi ↦ ⟨firstMoveTime v i, hi, firstMoveTime_spec hv i⟩,
    fun ⟨t, ht, hvt⟩ ↦ hvt ▸ (firstMoveTime_le (rfl : v t = v t)).trans_lt ht⟩

/-- Along any `v ∈ infiniteSchedules n`, the event `firstMoveTime v 0 = t ∧ priorAgents v = W`
holds if and only if `0 ∉ W`, `v t = 0`, every epoch `s < t` lands in `W`, and every agent in `W`
appears at some epoch `s < t`. -/
theorem firstMoveTime_zero_and_priorAgents_eq_iff {n : ℕ} [NeZero n] {v : ℕ → Fin n}
    (hv : v ∈ infiniteSchedules n) {t : ℕ} {W : Finset (Fin n)} :
    (firstMoveTime v 0 = t ∧ priorAgents v = W) ↔
      (0 : Fin n) ∉ W ∧ v t = 0 ∧ (∀ s < t, v s ∈ W) ∧ (∀ i ∈ W, ∃ s < t, v s = i) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨ht0, hW⟩
    refine ⟨hW ▸ zero_notMem_priorAgents v, ht0 ▸ firstMoveTime_spec hv 0, ?_, ?_⟩
    · intro s hs
      rw [← hW, priorAgents_eq_image_Iio hv, ht0]
      exact Finset.mem_image.2 ⟨s, Finset.mem_Iio.2 hs, rfl⟩
    · intro i hi
      rw [← hW, priorAgents_eq_image_Iio hv, ht0] at hi
      obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 hi
      exact ⟨s, Finset.mem_Iio.1 hs, rfl⟩
  · rintro ⟨h0W, hvt0, hall, hsurj⟩
    have ht0 : firstMoveTime v 0 = t := by
      rw [firstMoveTime_eq_iff hv]
      exact ⟨hvt0, fun s hs hvs0 ↦ h0W (hvs0 ▸ hall s hs)⟩
    refine ⟨ht0, ?_⟩
    rw [priorAgents_eq_image_Iio hv, ht0]
    ext i
    simp only [Finset.mem_image, Finset.mem_Iio]
    exact ⟨fun ⟨s, hs, hvs⟩ ↦ hvs ▸ hall s hs, fun hi ↦ hsurj i hi⟩

/-- For any target finite set `W`, `{v | priorAgents v = W}` is measurable on `ℕ → Fin n`. -/
theorem measurableSet_priorAgents_eq {n : ℕ} [NeZero n] (W : Finset (Fin n)) :
    MeasurableSet {v : ℕ → Fin n | priorAgents v = W} := by
  have h_eq :
      {v : ℕ → Fin n | priorAgents v = W} =
        (⋂ i ∈ W, {v | firstMoveTime v i < firstMoveTime v 0}) ∩
          (⋂ i ∈ Wᶜ, {v | ¬ firstMoveTime v i < firstMoveTime v 0}) := by
    ext v
    simp only [Finset.ext_iff, mem_priorAgents_iff, Set.mem_ofPred_eq, Set.mem_inter_iff,
      Set.mem_iInter, Finset.mem_compl]
    exact ⟨fun h ↦ ⟨fun i hi ↦ (h i).2 hi, fun i hi ↦ mt (h i).1 hi⟩,
      fun ⟨h1, h2⟩ i ↦ ⟨fun hi ↦ by_contra fun hn ↦ h2 i hn hi, fun hi ↦ h1 i hi⟩⟩
  rw [h_eq]
  have hlt : ∀ i : Fin n, MeasurableSet {v : ℕ → Fin n | firstMoveTime v i < firstMoveTime v 0} :=
    fun i ↦ measurableSet_lt (measurable_firstMoveTime i) (measurable_firstMoveTime 0)
  exact (MeasurableSet.biInter W.countable_toSet fun i _ ↦ hlt i).inter
    (MeasurableSet.biInter Wᶜ.countable_toSet fun i _ ↦ (hlt i).compl)

end FirstMoveAndPriorAgents

end Papers.arxiv_2303_09771
