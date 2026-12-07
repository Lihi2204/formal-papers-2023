module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Przemysław Berk, Frank Trujillo, "On the
   ergodicity of infinite antisymmetric extensions of symmetric IETs", arXiv:2304.01868,
   https://arxiv.org/abs/2304.01868v4, DOI: https://doi.org/10.4171/jems/1635. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_01868.CaseBEvenClaims

import PaperLib.Dynamics.Ergodic.PartialRigidity
import PaperLib.Dynamics.Ergodic.SkewErgodicity
import Mathlib.Topology.MetricSpace.Sequences
import Papers.arxiv_2304_01868.SymmetricIET
import TauCeti.MeasureTheory.Measure.Subtype

/-!
# Case B (Even Alphabet Size `d ≥ 4`): Birkhoff Cancellation, Partial Rigidity, and Ergodicity

Completes Section 7, Case B (`d = Fintype.card 𝒜` even, `4 ≤ d`) of Przemysław Berk and Frank
Trujillo, *"On the ergodicity of infinite antisymmetric extensions of symmetric IETs"*
(`arXiv:2304.01868v4`, *J. Eur. Math. Soc.*, 2025), under standard Lean axioms, building on the
Claims B1–B3 estimates and Notes N3–N5 repairs in `CaseBEvenClaims.lean`:

- **Claim B4**: `evenTargetInterval`, `claimB4_birkhoffSum_sub_half_even`, and
  `birkhoffSum_antisymCocycle_evenRigidityTime_half_eq_zero`.
- **Partial Rigidity & Ergodicity**: `ergodic_skewProduct_antisym_of_even_renorm`.

## Source correspondence

- `one-half_v6_essential_one.tex` (`arXiv:2304.01868v4`),
  Section 7, Case B (Claim B4 and partial rigidity conclusion), with the N3–N5 repairs documented
  under `## Formalization Notes` in `Papers/arxiv_2304_01868/README.md`.
-/

public section

namespace Papers.arxiv_2304_01868

open Dynamics Filter Function MeasureTheory Set
open scoped ENNReal Matrix Pointwise symmDiff Topology

/-! ### 4. Unified Tower-List Birkhoff-Sum Cancellation and Vanishing at `1/2` (Claim B4) -/

section BirkhoffCancellation

variable {𝒜 : Type*} [Fintype 𝒜]

private lemma iterate_ietMap_iterate_ietMap_swap (π : PermPair 𝒜) {v : 𝒜 → ℝ}
    (hv : ∀ γ, 0 ≤ v γ) (k : ℕ) (x : ℝ) :
    (ietMap π v)^[k] ((ietMap π.swap v)^[k] x) = x := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply, ih, ietMap_ietMap_swap π hv]

private def FollowsOpenItinerary [Nonempty 𝒜] (π : PermPair 𝒜) (ℓ : 𝒜 → ℝ) (n : ℕ)
    (L : List 𝒜) (y : ℝ) : Prop :=
  ∀ (t : ℕ) (ht : t < L.length),
    (ietMap π (rauzyVeechLenIter n π ℓ))^[t] y ∈
      Ioo (ietTopLeft π (rauzyVeechLenIter n π ℓ) L[t])
        (ietTopRight π (rauzyVeechLenIter n π ℓ) L[t])

private noncomputable def sumTowerHeights [Nonempty 𝒜] (π : PermPair 𝒜) (ℓ : 𝒜 → ℝ) (n : ℕ)
    (L : List 𝒜) : ℕ :=
  (L.map (rauzyTowerHeightIter π ℓ n)).sum

private lemma followsOpenItinerary_tail [Nonempty 𝒜] {π : PermPair 𝒜} {ℓ : 𝒜 → ℝ} {n : ℕ}
    {β : 𝒜} {L : List 𝒜} {y : ℝ} (h : FollowsOpenItinerary π ℓ n (β :: L) y) :
    FollowsOpenItinerary π ℓ n L (ietMap π (rauzyVeechLenIter n π ℓ) y) := fun t ht ↦ by
  simpa only [Function.iterate_succ_apply, List.getElem_cons_succ] using
    h (t + 1) (Nat.succ_lt_succ ht)

private lemma iterate_sumTowerHeights_eq [Nonempty 𝒜] {π : PermPair 𝒜}
    (hπ : IsIrreduciblePermPair π) (hd : 2 ≤ Fintype.card 𝒜) {ℓ : 𝒜 → ℝ}
    (hind : IsInfinitelyRauzyInducible π ℓ) {n : ℕ} (hperm : rauzyVeechPermIter n π ℓ = π)
    (L : List 𝒜) {y : ℝ} (hy : FollowsOpenItinerary π ℓ n L y) :
    (ietMap π ℓ)^[sumTowerHeights π ℓ n L] y =
      (ietMap π (rauzyVeechLenIter n π ℓ))^[L.length] y := by
  induction L generalizing y with
  | nil => simp [sumTowerHeights]
  | cons β L' ih =>
    have h0 : y ∈ ietTopSubinterval (rauzyVeechPermIter n π ℓ) (rauzyVeechLenIter n π ℓ) β := by
      rw [hperm]; exact Ioo_subset_Ico_self (hy 0 (Nat.zero_lt_succ _))
    have hstep := iterate_rauzyTowerHeightIter_eq_ietMap_of_forall_lt hπ hd hind.1
      (fun k _ ↦ hind.2 k) h0
    rw [hperm] at hstep
    have hsum : sumTowerHeights π ℓ n (β :: L') =
        rauzyTowerHeightIter π ℓ n β + sumTowerHeights π ℓ n L' := rfl
    rw [hsum, List.length_cons, add_comm, Function.iterate_add_apply, hstep,
      ih (followsOpenItinerary_tail hy), ← Function.iterate_succ_apply]

private lemma antisymCocycle_eq_on_Ioo_avoiding_half {a b x y : ℝ}
    (ha : 0 ≤ a) (hb : b ≤ 1) (hhalf : (1 / 2 : ℝ) ∉ Ioo a b) (hx : x ∈ Ioo a b)
    (hy : y ∈ Ioo a b) : antisymCocycle x = antisymCocycle y := by
  by_cases hle : b ≤ 1 / 2
  · rw [antisymCocycle_of_mem_left ⟨lt_of_le_of_lt ha hx.1, lt_of_lt_of_le hx.2 hle⟩,
      antisymCocycle_of_mem_left ⟨lt_of_le_of_lt ha hy.1, lt_of_lt_of_le hy.2 hle⟩]
  · have ha_ge : 1 / 2 ≤ a := by_contra fun hlt ↦ hhalf ⟨lt_of_not_ge hlt, lt_of_not_ge hle⟩
    rw [antisymCocycle_of_mem_right ⟨lt_of_le_of_lt ha_ge hx.1, lt_of_lt_of_le hx.2 hb⟩,
      antisymCocycle_of_mem_right ⟨lt_of_le_of_lt ha_ge hy.1, lt_of_lt_of_le hy.2 hb⟩]

private lemma floor_open_image_eq [Nonempty 𝒜] {π : PermPair 𝒜} (hπ : IsIrreduciblePermPair π)
    (hd : 2 ≤ Fintype.card 𝒜) {ℓ : 𝒜 → ℝ} (hℓ_sum : ietTotalLength ℓ = 1)
    (hind : IsInfinitelyRauzyInducible π ℓ) {n : ℕ} (hperm : rauzyVeechPermIter n π ℓ = π)
    {β : 𝒜} {m : ℕ} (hm : m < rauzyTowerHeightIter π ℓ n β) :
    ∃ δ : ℝ, (∀ w ∈ ietTopSubinterval π (rauzyVeechLenIter n π ℓ) β, (ietMap π ℓ)^[m] w = w + δ) ∧
      0 ≤ ietTopLeft π (rauzyVeechLenIter n π ℓ) β + δ ∧
      ietTopRight π (rauzyVeechLenIter n π ℓ) β + δ ≤ 1 := by
  have hℓn := hind.isPosLengthVec hπ hd n
  obtain ⟨δ, hδ⟩ := exists_translation_iterate_ietTopSubinterval_of_forall_lt hπ hd hind.1
    (fun k _ ↦ hind.2 k) β hm
  rw [hperm] at hδ
  have hmaps : ∀ w ∈ ietTopSubinterval π (rauzyVeechLenIter n π ℓ) β, w + δ ∈ Ico (0 : ℝ) 1 := by
    intro w hw
    have hw' : w ∈ ietTopSubinterval (rauzyVeechPermIter n π ℓ) (rauzyVeechLenIter n π ℓ) β := by
      rw [hperm]; exact hw
    have hw_int : w ∈ ietInterval ℓ := by
      have hsub := iUnion_rokhlinTowerLevelIter_of_forall_lt hπ hd hind.1 (n := n)
        (fun k _ ↦ hind.2 k)
      rw [← hsub, mem_iUnion]
      exact ⟨β, mem_iUnion.mpr ⟨⟨0, rauzyTowerHeightIter_pos hπ hd hind n β⟩, ⟨w, hw', rfl⟩⟩⟩
    have himg := ((bijOn_ietMap π hind.1.nonneg).iterate m).mapsTo hw_int
    rwa [ietInterval_def, hℓ_sum, hδ w hw] at himg
  have hleft_mem : ietTopLeft π (rauzyVeechLenIter n π ℓ) β ∈
      ietTopSubinterval π (rauzyVeechLenIter n π ℓ) β := by
    rw [mem_ietTopSubinterval_iff, ietTopRight_eq_add]; exact ⟨le_rfl, by linarith [hℓn.pos β]⟩
  refine ⟨δ, hδ, (hmaps _ hleft_mem).1, by_contra fun hgt ↦ ?_⟩
  push Not at hgt
  set ε := min (rauzyVeechLenIter n π ℓ β / 2)
    ((ietTopRight π (rauzyVeechLenIter n π ℓ) β + δ - 1) / 2)
  have hε_pos : 0 < ε := lt_min (by linarith [hℓn.pos β]) (by linarith)
  have hε_le1 : ε ≤ rauzyVeechLenIter n π ℓ β / 2 := min_le_left _ _
  have hε_le2 : ε ≤ (ietTopRight π (rauzyVeechLenIter n π ℓ) β + δ - 1) / 2 := min_le_right _ _
  have hw_mem : ietTopRight π (rauzyVeechLenIter n π ℓ) β - ε ∈
      ietTopSubinterval π (rauzyVeechLenIter n π ℓ) β := by
    rw [mem_ietTopSubinterval_iff, ietTopRight_eq_add]
    exact ⟨by linarith, by linarith⟩
  linarith [(hmaps _ hw_mem).2]

private lemma antisymCocycle_iterate_eq_on_floor_of_ne [Nonempty 𝒜] {π : PermPair 𝒜}
    (hπ : IsIrreduciblePermPair π) (hd : 2 ≤ Fintype.card 𝒜) {ℓ : 𝒜 → ℝ}
    (hℓ_sum : ietTotalLength ℓ = 1) (hind : IsInfinitelyRauzyInducible π ℓ) {n : ℕ}
    (hperm : rauzyVeechPermIter n π ℓ = π) {α β : 𝒜} {j m : ℕ}
    (hj : j < rauzyTowerHeightIter π ℓ n α) (hm : m < rauzyTowerHeightIter π ℓ n β)
    (hhalf : (1 / 2 : ℝ) ∈ (ietMap π ℓ)^[j] '' ietTopSubinterval π (rauzyVeechLenIter n π ℓ) α)
    (hne : β ≠ α ∨ m ≠ j) {w₁ w₂ : ℝ}
    (hw₁ : w₁ ∈ Ioo (ietTopLeft π (rauzyVeechLenIter n π ℓ) β)
      (ietTopRight π (rauzyVeechLenIter n π ℓ) β))
    (hw₂ : w₂ ∈ Ioo (ietTopLeft π (rauzyVeechLenIter n π ℓ) β)
      (ietTopRight π (rauzyVeechLenIter n π ℓ) β)) :
    antisymCocycle ((ietMap π ℓ)^[m] w₁) = antisymCocycle ((ietMap π ℓ)^[m] w₂) := by
  obtain ⟨δ, hδ, ha0, hb1⟩ := floor_open_image_eq hπ hd hℓ_sum hind hperm hm
  have hpair_ne : (⟨β, ⟨m, hm⟩⟩ : Σ γ : 𝒜, Fin (rauzyTowerHeightIter π ℓ n γ)) ≠ ⟨α, ⟨j, hj⟩⟩ := by
    intro heq; cases heq; exact hne.elim (fun h ↦ h rfl) (fun h ↦ h rfl)
  have hdisj := pairwise_disjoint_rokhlinTowerLevelIter_of_forall_lt hπ hd hind.1
    (fun k _ ↦ hind.2 k) hpair_ne
  rw [Function.onFun, hperm] at hdisj
  have hnot_half : (1 / 2 : ℝ) ∉ Ioo (ietTopLeft π (rauzyVeechLenIter n π ℓ) β + δ)
      (ietTopRight π (rauzyVeechLenIter n π ℓ) β + δ) := fun hmem ↦ by
    have hx : (1 / 2 : ℝ) - δ ∈ ietTopSubinterval π (rauzyVeechLenIter n π ℓ) β := by
      rw [mem_ietTopSubinterval_iff]; exact ⟨by linarith [hmem.1], by linarith [hmem.2]⟩
    exact Set.disjoint_left.mp hdisj ⟨(1 / 2 : ℝ) - δ, hx, by rw [hδ _ hx]; ring⟩ hhalf
  rw [hδ w₁ (Ioo_subset_Ico_self hw₁), hδ w₂ (Ioo_subset_Ico_self hw₂)]
  exact antisymCocycle_eq_on_Ioo_avoiding_half ha0 hb1 hnot_half
    ⟨by linarith [hw₁.1], by linarith [hw₁.2]⟩ ⟨by linarith [hw₂.1], by linarith [hw₂.2]⟩

private lemma birkhoffSum_tower_eq_of_ne [Nonempty 𝒜] {π : PermPair 𝒜}
    (hπ : IsIrreduciblePermPair π) (hd : 2 ≤ Fintype.card 𝒜) {ℓ : 𝒜 → ℝ}
    (hℓ_sum : ietTotalLength ℓ = 1) (hind : IsInfinitelyRauzyInducible π ℓ) {n : ℕ}
    (hperm : rauzyVeechPermIter n π ℓ = π) {α β : 𝒜} {j : ℕ}
    (hj : j < rauzyTowerHeightIter π ℓ n α)
    (hhalf : (1 / 2 : ℝ) ∈ (ietMap π ℓ)^[j] '' ietTopSubinterval π (rauzyVeechLenIter n π ℓ) α)
    (hne : β ≠ α) {w : ℝ}
    (hw : w ∈ Ioo (ietTopLeft π (rauzyVeechLenIter n π ℓ) β)
      (ietTopRight π (rauzyVeechLenIter n π ℓ) β)) :
    birkhoffSum (ietMap π ℓ) antisymCocycle (rauzyTowerHeightIter π ℓ n β) w =
      birkhoffSum (ietMap π ℓ) antisymCocycle (rauzyTowerHeightIter π ℓ n β)
        (rvCenter n π ℓ β) := by
  have hℓn := hind.isPosLengthVec hπ hd n
  have hc : rvCenter n π ℓ β ∈ Ioo (ietTopLeft π (rauzyVeechLenIter n π ℓ) β)
      (ietTopRight π (rauzyVeechLenIter n π ℓ) β) := by
    rw [rvCenter_def, hperm, mem_Ioo, ietCenter_eq_left_add_half, ietTopRight_eq_add]
    exact ⟨by linarith [hℓn.pos β], by linarith [hℓn.pos β]⟩
  exact Finset.sum_congr rfl fun m hm ↦
    antisymCocycle_iterate_eq_on_floor_of_ne hπ hd hℓ_sum hind hperm hj
      (Finset.mem_range.mp hm) hhalf (Or.inl hne) hw hc

private lemma birkhoffSum_tower_eq_of_eq [Nonempty 𝒜] {π : PermPair 𝒜}
    (hπ : IsIrreduciblePermPair π) (hd : 2 ≤ Fintype.card 𝒜) {ℓ : 𝒜 → ℝ}
    (hℓ_sum : ietTotalLength ℓ = 1) (hind : IsInfinitelyRauzyInducible π ℓ) {n : ℕ}
    (hperm : rauzyVeechPermIter n π ℓ = π) {α : 𝒜} {j : ℕ}
    (hj : j < rauzyTowerHeightIter π ℓ n α) {p : ℝ}
    (hp : p ∈ Ioo (ietTopLeft π (rauzyVeechLenIter n π ℓ) α)
      (ietTopRight π (rauzyVeechLenIter n π ℓ) α))
    (hp_it : (ietMap π ℓ)^[j] p = 1 / 2) {w : ℝ}
    (hw : w ∈ Ioo (ietTopLeft π (rauzyVeechLenIter n π ℓ) α)
      (ietTopRight π (rauzyVeechLenIter n π ℓ) α)) :
    birkhoffSum (ietMap π ℓ) antisymCocycle (rauzyTowerHeightIter π ℓ n α) w =
      birkhoffSum (ietMap π ℓ) antisymCocycle (rauzyTowerHeightIter π ℓ n α) p +
        antisymCocycle ((ietMap π ℓ)^[j] w) := by
  have hhalf : (1 / 2 : ℝ) ∈ (ietMap π ℓ)^[j] '' ietTopSubinterval π (rauzyVeechLenIter n π ℓ) α :=
    ⟨p, Ioo_subset_Ico_self hp, hp_it⟩
  have hj_mem : j ∈ Finset.range (rauzyTowerHeightIter π ℓ n α) := Finset.mem_range.mpr hj
  dsimp only [birkhoffSum]
  rw [← Finset.add_sum_erase _ _ hj_mem, ← Finset.add_sum_erase _ _ hj_mem,
    hp_it, antisymCocycle_half, zero_add, add_comm]
  congr 1
  exact Finset.sum_congr rfl fun m hm ↦
    antisymCocycle_iterate_eq_on_floor_of_ne hπ hd hℓ_sum hind hperm hj
      (Finset.mem_range.mp (Finset.mem_of_mem_erase hm)) hhalf
      (Or.inr (Finset.ne_of_mem_erase hm)) hw hp

private lemma birkhoffSum_sumTowerHeights_of_notMem [Nonempty 𝒜] {π : PermPair 𝒜}
    (hπ : IsIrreduciblePermPair π) (hd : 2 ≤ Fintype.card 𝒜) {ℓ : 𝒜 → ℝ}
    (hℓ_sum : ietTotalLength ℓ = 1) (hind : IsInfinitelyRauzyInducible π ℓ) {n : ℕ}
    (hperm : rauzyVeechPermIter n π ℓ = π) {α : 𝒜} {j : ℕ}
    (hj : j < rauzyTowerHeightIter π ℓ n α)
    (hhalf : (1 / 2 : ℝ) ∈ (ietMap π ℓ)^[j] '' ietTopSubinterval π (rauzyVeechLenIter n π ℓ) α)
    (L' : List 𝒜) (hnot : α ∉ L') {y : ℝ} (hy : FollowsOpenItinerary π ℓ n L' y) :
    birkhoffSum (ietMap π ℓ) antisymCocycle (sumTowerHeights π ℓ n L') y =
      (L'.map fun β ↦ birkhoffSum (ietMap π ℓ) antisymCocycle (rauzyTowerHeightIter π ℓ n β)
        (rvCenter n π ℓ β)).sum := by
  induction L' generalizing y with
  | nil => simp [sumTowerHeights]
  | cons β L'' ih =>
    have hy0 : y ∈ Ioo (ietTopLeft π (rauzyVeechLenIter n π ℓ) β)
        (ietTopRight π (rauzyVeechLenIter n π ℓ) β) := hy 0 (Nat.zero_lt_succ _)
    have hstep := iterate_rauzyTowerHeightIter_eq_ietMap_of_forall_lt hπ hd hind.1
      (fun k _ ↦ hind.2 k) (by rw [hperm]; exact Ioo_subset_Ico_self hy0)
    rw [hperm] at hstep
    have hsum : sumTowerHeights π ℓ n (β :: L'') =
        rauzyTowerHeightIter π ℓ n β + sumTowerHeights π ℓ n L'' := rfl
    have hne : β ≠ α := fun h ↦ hnot (h ▸ List.mem_cons_self)
    have hnot' : α ∉ L'' := fun h ↦ hnot (List.mem_cons_of_mem β h)
    rw [hsum, List.map_cons, List.sum_cons, birkhoffSum_add_right_apply,
      birkhoffSum_tower_eq_of_ne hπ hd hℓ_sum hind hperm hj hhalf hne hy0,
      hstep, ih hnot' (followsOpenItinerary_tail hy)]

private lemma birkhoffSum_sumTowerHeights_cons [Nonempty 𝒜] {π : PermPair 𝒜}
    (hπ : IsIrreduciblePermPair π) (hd : 2 ≤ Fintype.card 𝒜) {ℓ : 𝒜 → ℝ}
    (hℓ_sum : ietTotalLength ℓ = 1) (hind : IsInfinitelyRauzyInducible π ℓ) {n : ℕ}
    (hperm : rauzyVeechPermIter n π ℓ = π) {α : 𝒜} {j : ℕ}
    (hj : j < rauzyTowerHeightIter π ℓ n α) {p : ℝ}
    (hp : p ∈ Ioo (ietTopLeft π (rauzyVeechLenIter n π ℓ) α)
      (ietTopRight π (rauzyVeechLenIter n π ℓ) α))
    (hp_it : (ietMap π ℓ)^[j] p = 1 / 2) (L' : List 𝒜) (hnot : α ∉ L') {y : ℝ}
    (hy : FollowsOpenItinerary π ℓ n (α :: L') y) :
    birkhoffSum (ietMap π ℓ) antisymCocycle (sumTowerHeights π ℓ n (α :: L')) y =
      birkhoffSum (ietMap π ℓ) antisymCocycle (rauzyTowerHeightIter π ℓ n α) p +
        (L'.map fun β ↦ birkhoffSum (ietMap π ℓ) antisymCocycle (rauzyTowerHeightIter π ℓ n β)
          (rvCenter n π ℓ β)).sum +
        antisymCocycle ((ietMap π ℓ)^[j] y) := by
  have hy0 : y ∈ Ioo (ietTopLeft π (rauzyVeechLenIter n π ℓ) α)
      (ietTopRight π (rauzyVeechLenIter n π ℓ) α) := hy 0 (Nat.zero_lt_succ _)
  have hstep := iterate_rauzyTowerHeightIter_eq_ietMap_of_forall_lt hπ hd hind.1
    (fun k _ ↦ hind.2 k) (by rw [hperm]; exact Ioo_subset_Ico_self hy0)
  rw [hperm] at hstep
  have hsum : sumTowerHeights π ℓ n (α :: L') =
      rauzyTowerHeightIter π ℓ n α + sumTowerHeights π ℓ n L' := rfl
  rw [hsum, birkhoffSum_add_right_apply,
    birkhoffSum_tower_eq_of_eq hπ hd hℓ_sum hind hperm hj hp hp_it hy0,
    hstep, birkhoffSum_sumTowerHeights_of_notMem hπ hd hℓ_sum hind hperm hj
      ⟨p, Ioo_subset_Ico_self hp, hp_it⟩ L' hnot (followsOpenItinerary_tail hy)]
  omega

private lemma birkhoffSum_shift_pos_le_j [Nonempty 𝒜] {π : PermPair 𝒜}
    (hπ : IsIrreduciblePermPair π) (hd : 2 ≤ Fintype.card 𝒜) {ℓ : 𝒜 → ℝ}
    (hℓ_sum : ietTotalLength ℓ = 1) (hind : IsInfinitelyRauzyInducible π ℓ) {n : ℕ}
    (hperm : rauzyVeechPermIter n π ℓ = π) {α : 𝒜} {j s H : ℕ}
    (hj : j < rauzyTowerHeightIter π ℓ n α) (hsj : s ≤ j)
    (hhalf : (1 / 2 : ℝ) ∈ (ietMap π ℓ)^[j] '' ietTopSubinterval π (rauzyVeechLenIter n π ℓ) α)
    {y : ℝ} (hy : y ∈ Ioo (ietTopLeft π (rauzyVeechLenIter n π ℓ) α)
      (ietTopRight π (rauzyVeechLenIter n π ℓ) α))
    (hyH : (ietMap π ℓ)^[H] y ∈ Ioo (ietTopLeft π (rauzyVeechLenIter n π ℓ) α)
      (ietTopRight π (rauzyVeechLenIter n π ℓ) α)) :
    birkhoffSum (ietMap π ℓ) antisymCocycle H ((ietMap π ℓ)^[s] y) =
      birkhoffSum (ietMap π ℓ) antisymCocycle H y := by
  have h1 := birkhoffSum_add_right_apply (ietMap π ℓ) antisymCocycle s H y
  have h2 := birkhoffSum_add_right_apply (ietMap π ℓ) antisymCocycle H s y
  rw [add_comm H s] at h2
  have hpref : birkhoffSum (ietMap π ℓ) antisymCocycle s y =
      birkhoffSum (ietMap π ℓ) antisymCocycle s ((ietMap π ℓ)^[H] y) :=
    Finset.sum_congr rfl fun m hm ↦ by
      have hm_lt : m < s := Finset.mem_range.mp hm
      exact antisymCocycle_iterate_eq_on_floor_of_ne hπ hd hℓ_sum hind hperm hj (by omega) hhalf
        (Or.inr (by omega)) hy hyH
  omega

private lemma birkhoffSum_master_tower_list [Nonempty 𝒜] {π : PermPair 𝒜}
    (hπ : IsIrreduciblePermPair π) (hd : 2 ≤ Fintype.card 𝒜) {ℓ : 𝒜 → ℝ}
    (hℓ_sum : ietTotalLength ℓ = 1) (hind : IsInfinitelyRauzyInducible π ℓ)
    {n : ℕ} (hperm : rauzyVeechPermIter n π ℓ = π)
    {α β : 𝒜} {j : ℕ} (hj : j < rauzyTowerHeightIter π ℓ n α) {p : ℝ}
    (hp : p ∈ Ioo (ietTopLeft π (rauzyVeechLenIter n π ℓ) α)
      (ietTopRight π (rauzyVeechLenIter n π ℓ) α))
    (hp_it : (ietMap π ℓ)^[j] p = 1 / 2) (L' : List 𝒜) (hnot : α ∉ L')
    (hp_itin : FollowsOpenItinerary π ℓ n (α :: L') p)
    (hp_ret : (ietMap π (rauzyVeechLenIter n π ℓ))^[(α :: L').length] p ∈
      Ioo (ietTopLeft π (rauzyVeechLenIter n π ℓ) α)
        (ietTopRight π (rauzyVeechLenIter n π ℓ) α))
    {z : ℝ} (hz_itin : FollowsOpenItinerary π ℓ n (α :: L') z)
    (hz_ret : (ietMap π (rauzyVeechLenIter n π ℓ))^[(α :: L').length] z ∈
      Ioo (ietTopLeft π (rauzyVeechLenIter n π ℓ) α)
        (ietTopRight π (rauzyVeechLenIter n π ℓ) α))
    (hz_prev : ietMap π.swap (rauzyVeechLenIter n π ℓ) z ∈
      Ioo (ietTopLeft π (rauzyVeechLenIter n π ℓ) β)
        (ietTopRight π (rauzyVeechLenIter n π ℓ) β))
    (hz_ret_prev : ietMap π.swap (rauzyVeechLenIter n π ℓ)
        ((ietMap π (rauzyVeechLenIter n π ℓ))^[(α :: L').length] z) ∈
      Ioo (ietTopLeft π (rauzyVeechLenIter n π ℓ) β)
        (ietTopRight π (rauzyVeechLenIter n π ℓ) β))
    {i : ℕ} (hi : i < minTowerHeight n π ℓ) :
    let H := sumTowerHeights π ℓ n (α :: L')
    let x := (ietRealPerm π hind.1.nonneg ^ (-(i : ℤ))) ((ietMap π ℓ)^[j] z)
    birkhoffSum (ietMap π ℓ) antisymCocycle H x -
        birkhoffSum (ietMap π ℓ) antisymCocycle H (1 / 2) =
      antisymCocycle ((ietMap π ℓ)^[i] x) ∧
    |x - (ietMap π ℓ)^[H] x| < ietTotalLength (rauzyVeechLenIter n π ℓ) := by
  intro H x
  have hℓ0 := hind.1.nonneg
  have hℓn := hind.isPosLengthVec hπ hd n
  have hhalf : (1 / 2 : ℝ) ∈ (ietMap π ℓ)^[j] '' ietTopSubinterval π (rauzyVeechLenIter n π ℓ) α :=
    ⟨p, Ioo_subset_Ico_self hp, hp_it⟩
  have hTpH := iterate_sumTowerHeights_eq hπ hd hind hperm (α :: L') hp_itin
  have hTzH := iterate_sumTowerHeights_eq hπ hd hind hperm (α :: L') hz_itin
  have hShalf : birkhoffSum (ietMap π ℓ) antisymCocycle H (1 / 2) =
      birkhoffSum (ietMap π ℓ) antisymCocycle (rauzyTowerHeightIter π ℓ n α) p +
        (L'.map fun γ ↦ birkhoffSum (ietMap π ℓ) antisymCocycle (rauzyTowerHeightIter π ℓ n γ)
          (rvCenter n π ℓ γ)).sum := by
    rw [← hp_it,
      birkhoffSum_shift_pos_le_j hπ hd hℓ_sum hind hperm hj le_rfl hhalf hp (hTpH ▸ hp_ret),
      birkhoffSum_sumTowerHeights_cons hπ hd hℓ_sum hind hperm hj hp hp_it L' hnot hp_itin,
      hp_it, antisymCocycle_half, add_zero]
  have hSz : birkhoffSum (ietMap π ℓ) antisymCocycle H z =
      birkhoffSum (ietMap π ℓ) antisymCocycle H (1 / 2) + antisymCocycle ((ietMap π ℓ)^[j] z) := by
    rw [birkhoffSum_sumTowerHeights_cons hπ hd hℓ_sum hind hperm hj hp hp_it L' hnot hz_itin,
      hShalf]
  have hTix : (ietMap π ℓ)^[i] x = (ietMap π ℓ)^[j] z := by
    dsimp [x]
    rw [← ietRealPerm_zpow_natCast π hℓ0 i, ← Equiv.Perm.mul_apply, ← zpow_add, add_neg_cancel,
      zpow_zero, Equiv.Perm.coe_one, id_eq]
  have hlen_le : ∀ γ : 𝒜, rauzyVeechLenIter n π ℓ γ ≤ ietTotalLength (rauzyVeechLenIter n π ℓ) :=
    fun γ ↦ by
      rw [ietTotalLength_apply]
      exact Finset.single_le_sum (f := rauzyVeechLenIter n π ℓ)
        (fun _ _ ↦ hℓn.nonneg _) (Finset.mem_univ γ)
  have hz0 : z ∈ Ioo (ietTopLeft π (rauzyVeechLenIter n π ℓ) α)
      (ietTopRight π (rauzyVeechLenIter n π ℓ) α) := hz_itin 0 (Nat.zero_lt_succ _)
  by_cases hij : i ≤ j
  · have hx_eq : x = (ietMap π ℓ)^[j - i] z := by
      dsimp [x]
      rw [← ietRealPerm_zpow_natCast π hℓ0 j, ← Equiv.Perm.mul_apply, ← zpow_add,
        show (-(i : ℤ)) + (j : ℤ) = ((j - i : ℕ) : ℤ) by omega, ietRealPerm_zpow_natCast]
    have hSx := hx_eq ▸ birkhoffSum_shift_pos_le_j hπ hd hℓ_sum hind hperm hj (by omega : j - i ≤ j)
      hhalf hz0 (hTzH ▸ hz_ret)
    obtain ⟨δ, hδ, _, _⟩ := floor_open_image_eq hπ hd hℓ_sum hind hperm (β := α)
      (m := j - i) (by omega)
    refine ⟨by rw [hSx, hSz, hTix]; omega, ?_⟩
    have hTHx : (ietMap π ℓ)^[H] x = (ietMap π ℓ)^[j - i] ((ietMap π ℓ)^[H] z) := by
      rw [hx_eq, ← Function.iterate_add_apply, add_comm H (j - i), Function.iterate_add_apply]
    have hzH := hTzH ▸ hz_ret
    rw [hTHx, hx_eq, hδ z (Ioo_subset_Ico_self hz0), hδ _ (Ioo_subset_Ico_self hzH)]
    rw [ietTopRight_eq_add] at hz0 hzH
    have hlt : |(z + δ) - ((ietMap π ℓ)^[H] z + δ)| < rauzyVeechLenIter n π ℓ α :=
      abs_lt.mpr ⟨by linarith [hz0.1, hzH.2], by linarith [hz0.2, hzH.1]⟩
    exact hlt.trans_le (hlen_le α)
  · push Not at hij
    set r := i - j
    have hr_lt : r < rauzyTowerHeightIter π ℓ n β :=
      lt_of_lt_of_le (by omega : r < minTowerHeight n π ℓ) (minTowerHeight_le n π ℓ β)
    have hTrx : (ietMap π ℓ)^[r] x = z := by
      dsimp [x]
      rw [← ietRealPerm_zpow_natCast π hℓ0 r, ← ietRealPerm_zpow_natCast π hℓ0 j,
        ← Equiv.Perm.mul_apply, ← Equiv.Perm.mul_apply, ← zpow_add, ← zpow_add,
        show (r : ℤ) + -(i : ℤ) + (j : ℤ) = 0 by omega, zpow_zero, Equiv.Perm.coe_one, id_eq]
    set z' := ietMap π.swap (rauzyVeechLenIter n π ℓ) z
    set z'' := ietMap π.swap (rauzyVeechLenIter n π ℓ) ((ietMap π ℓ)^[H] z)
    have hz''_Ioo : z'' ∈ Ioo (ietTopLeft π (rauzyVeechLenIter n π ℓ) β)
        (ietTopRight π (rauzyVeechLenIter n π ℓ) β) := by dsimp [z'']; rw [hTzH]; exact hz_ret_prev
    have hret : ∀ w ∈ Ioo (ietTopLeft π (rauzyVeechLenIter n π ℓ) β)
        (ietTopRight π (rauzyVeechLenIter n π ℓ) β),
        (ietMap π ℓ)^[rauzyTowerHeightIter π ℓ n β] w = ietMap π (rauzyVeechLenIter n π ℓ) w :=
      fun w hw ↦ by
        have h := iterate_rauzyTowerHeightIter_eq_ietMap_of_forall_lt hπ hd hind.1
          (fun k _ ↦ hind.2 k) (by rw [hperm]; exact Ioo_subset_Ico_self hw)
        rwa [hperm] at h
    have hz'_ret : (ietMap π ℓ)^[rauzyTowerHeightIter π ℓ n β] z' = z := by
      rw [hret z' hz_prev, ietMap_ietMap_swap π hℓn.nonneg]
    have hz''_ret : (ietMap π ℓ)^[rauzyTowerHeightIter π ℓ n β] z'' = (ietMap π ℓ)^[H] z := by
      rw [hret z'' hz''_Ioo, ietMap_ietMap_swap π hℓn.nonneg]
    have hsum_r : r + (rauzyTowerHeightIter π ℓ n β - r) = rauzyTowerHeightIter π ℓ n β := by omega
    have hx_eq : x = (ietMap π ℓ)^[rauzyTowerHeightIter π ℓ n β - r] z' :=
      (ietRealPerm π hℓ0 ^ (r : ℤ)).injective (by
        rw [ietRealPerm_zpow_natCast, ietRealPerm_zpow_natCast, hTrx, ← Function.iterate_add_apply,
          hsum_r, hz'_ret])
    have hTHx_eq : (ietMap π ℓ)^[H] x = (ietMap π ℓ)^[rauzyTowerHeightIter π ℓ n β - r] z'' :=
      (ietRealPerm π hℓ0 ^ (r : ℤ)).injective (by
        rw [ietRealPerm_zpow_natCast, ietRealPerm_zpow_natCast, ← Function.iterate_add_apply,
          add_comm r H, Function.iterate_add_apply, hTrx, ← Function.iterate_add_apply,
          hsum_r, hz''_ret])
    have h1 := birkhoffSum_add_right_apply (ietMap π ℓ) antisymCocycle r H x
    have h2 := birkhoffSum_add_right_apply (ietMap π ℓ) antisymCocycle H r x
    rw [add_comm H r] at h2; rw [hTrx] at h1
    have hpref : birkhoffSum (ietMap π ℓ) antisymCocycle r x =
        birkhoffSum (ietMap π ℓ) antisymCocycle r ((ietMap π ℓ)^[H] x) :=
      Finset.sum_congr rfl fun m hm ↦ by
        have hm_lt : m < r := Finset.mem_range.mp hm
        rw [hTHx_eq, hx_eq, ← Function.iterate_add_apply, ← Function.iterate_add_apply]
        have hne_fl : β ≠ α ∨ m + (rauzyTowerHeightIter π ℓ n β - r) ≠ j := by
          by_cases hβα : β = α
          · right; subst hβα; have := lt_of_lt_of_le hi (minTowerHeight_le n π ℓ β); omega
          · exact Or.inl hβα
        exact antisymCocycle_iterate_eq_on_floor_of_ne hπ hd hℓ_sum hind hperm hj (by omega) hhalf
          hne_fl hz_prev hz''_Ioo
    obtain ⟨δ, hδ, _, _⟩ := floor_open_image_eq hπ hd hℓ_sum hind hperm (β := β)
      (m := rauzyTowerHeightIter π ℓ n β - r) (by omega)
    refine ⟨by rw [hTix]; omega, ?_⟩
    rw [hTHx_eq, hx_eq, hδ z' (Ioo_subset_Ico_self hz_prev), hδ z'' (Ioo_subset_Ico_self hz''_Ioo)]
    rw [ietTopRight_eq_add] at hz_prev hz''_Ioo
    have hlt : |(z' + δ) - (z'' + δ)| < rauzyVeechLenIter n π ℓ β :=
      abs_lt.mpr ⟨by linarith [hz_prev.1, hz''_Ioo.2], by linarith [hz_prev.2, hz''_Ioo.1]⟩
    exact hlt.trans_le (hlen_le β)

private lemma birkhoffSum_half_eq_zero_of_tower_list [Nonempty 𝒜] {π : PermPair 𝒜}
    (hπ : IsSymmetricPermPair π) (hd : 2 ≤ Fintype.card 𝒜) {ℓ : 𝒜 → ℝ}
    (hℓ_sum : ietTotalLength ℓ = 1) (hind : IsInfinitelyRauzyInducible π ℓ)
    (havoid : ∀ m : ℤ, (ietRealPerm π hind.1.nonneg ^ m) (1 / 2) ∉ Set.range (ietTopLeft π ℓ))
    {n : ℕ} (hperm : rauzyVeechPermIter n π ℓ = π) {α : 𝒜} {j : ℕ}
    (hj : j < rauzyTowerHeightIter π ℓ n α) {p : ℝ}
    (hp : p ∈ Ioo (ietTopLeft π (rauzyVeechLenIter n π ℓ) α)
      (ietTopRight π (rauzyVeechLenIter n π ℓ) α))
    (hp_it : (ietMap π ℓ)^[j] p = 1 / 2) (L' : List 𝒜) (hnot : α ∉ L')
    (hp_itin : FollowsOpenItinerary π ℓ n (α :: L') p)
    (hp_ret : (ietMap π (rauzyVeechLenIter n π ℓ))^[(α :: L').length] p ∈
      Ioo (ietTopLeft π (rauzyVeechLenIter n π ℓ) α)
        (ietTopRight π (rauzyVeechLenIter n π ℓ) α))
    (hback_itin : FollowsOpenItinerary π ℓ n (α :: L')
      ((ietMap π.swap (rauzyVeechLenIter n π ℓ))^[(α :: L').length] p)) :
    birkhoffSum (ietMap π ℓ) antisymCocycle (sumTowerHeights π ℓ n (α :: L')) (1 / 2) = 0 := by
  have hℓ0 := hind.1.nonneg
  have hπ_irred := hπ.isIrreduciblePermPair hd
  have hℓn := hind.isPosLengthVec hπ_irred hd n
  set H := sumTowerHeights π ℓ n (α :: L')
  set y₀ := (ietMap π.swap (rauzyVeechLenIter n π ℓ))^[(α :: L').length] p
  have hhalf : (1 / 2 : ℝ) ∈ (ietMap π ℓ)^[j] '' ietTopSubinterval π (rauzyVeechLenIter n π ℓ) α :=
    ⟨p, Ioo_subset_Ico_self hp, hp_it⟩
  have hTpH := iterate_sumTowerHeights_eq hπ_irred hd hind hperm (α :: L') hp_itin
  have hTy₀H : (ietMap π ℓ)^[H] y₀ = p := by
    rw [iterate_sumTowerHeights_eq hπ_irred hd hind hperm (α :: L') hback_itin]
    exact iterate_ietMap_iterate_ietMap_swap π hℓn.nonneg (α :: L').length p
  have hTjy₀ : (ietMap π ℓ)^[j] y₀ = (ietRealPerm π hℓ0 ^ (-(H : ℤ))) (1 / 2) :=
    (ietRealPerm π hℓ0 ^ (H : ℤ)).injective (by
      rw [ietRealPerm_zpow_natCast, ← Function.iterate_add_apply, add_comm H j,
        Function.iterate_add_apply, hTy₀H, hp_it, ← Equiv.Perm.mul_apply, ← zpow_add,
        add_neg_cancel, zpow_zero, Equiv.Perm.coe_one, id_eq])
  have hShalf : birkhoffSum (ietMap π ℓ) antisymCocycle H (1 / 2) =
      birkhoffSum (ietMap π ℓ) antisymCocycle (rauzyTowerHeightIter π ℓ n α) p +
        (L'.map fun γ ↦ birkhoffSum (ietMap π ℓ) antisymCocycle (rauzyTowerHeightIter π ℓ n γ)
          (rvCenter n π ℓ γ)).sum := by
    rw [← hp_it, birkhoffSum_shift_pos_le_j hπ_irred hd hℓ_sum hind hperm hj le_rfl hhalf hp
        (hTpH ▸ hp_ret),
      birkhoffSum_sumTowerHeights_cons hπ_irred hd hℓ_sum hind hperm hj hp hp_it L' hnot hp_itin,
      hp_it, antisymCocycle_half, add_zero]
  have hy₀_Ioo : y₀ ∈ Ioo (ietTopLeft π (rauzyVeechLenIter n π ℓ) α)
      (ietTopRight π (rauzyVeechLenIter n π ℓ) α) := hback_itin 0 (Nat.zero_lt_succ _)
  have hSneg :
      birkhoffSum (ietMap π ℓ) antisymCocycle H ((ietRealPerm π hℓ0 ^ (-(H : ℤ))) (1 / 2)) =
      birkhoffSum (ietMap π ℓ) antisymCocycle H (1 / 2) +
        antisymCocycle ((ietRealPerm π hℓ0 ^ (-(H : ℤ))) (1 / 2)) := by
    rw [← hTjy₀, birkhoffSum_shift_pos_le_j hπ_irred hd hℓ_sum hind hperm hj le_rfl hhalf
        hy₀_Ioo (hTy₀H ▸ hp),
      birkhoffSum_sumTowerHeights_cons hπ_irred hd hℓ_sum hind hperm hj hp hp_it L' hnot hback_itin,
      hShalf]
  have havoid_nat : ∀ k < H, (ietMap π ℓ)^[k] (1 / 2) ∉ Set.range (ietTopLeft π ℓ) := fun k _ ↦ by
    simpa only [ietRealPerm_zpow_natCast] using havoid (k : ℤ)
  have h2H := hπ.birkhoffSum_antisymCocycle_two_mul_zpow_neg_half hℓ0 hℓ_sum havoid_nat
  have h2H_split : birkhoffSum (ietMap π ℓ) antisymCocycle (2 * H)
        ((ietRealPerm π hℓ0 ^ (-(H : ℤ))) (1 / 2)) =
      birkhoffSum (ietMap π ℓ) antisymCocycle H ((ietRealPerm π hℓ0 ^ (-(H : ℤ))) (1 / 2)) +
        birkhoffSum (ietMap π ℓ) antisymCocycle H (1 / 2) := by
    rw [two_mul, birkhoffSum_add_right_apply, ← ietRealPerm_zpow_natCast π hℓ0 H,
      ← Equiv.Perm.mul_apply, ← zpow_add, add_neg_cancel, zpow_zero, Equiv.Perm.coe_one, id_eq]
  have hTH_mem : (ietMap π ℓ)^[H] (1 / 2) ∈ Ioo (0 : ℝ) 1 := by
    obtain ⟨δ, hδ, ha0, hb1⟩ := floor_open_image_eq hπ_irred hd hℓ_sum hind hperm hj
    have hstep : (ietMap π ℓ)^[H] (1 / 2) = (ietMap π ℓ)^[j] ((ietMap π ℓ)^[H] p) := by
      rw [← hp_it, ← Function.iterate_add_apply, add_comm H j, Function.iterate_add_apply]
    have hpH := hTpH ▸ hp_ret
    rw [hstep, hδ _ (Ioo_subset_Ico_self hpH)]; exact ⟨by linarith [hpH.1], by linarith [hpH.2]⟩
  have hconj : (ietRealPerm π hℓ0 ^ (-(H : ℤ))) (1 / 2) = 1 - (ietMap π ℓ)^[H] (1 / 2) := by
    have horb : ∀ k < H, (ietRealPerm π hℓ0 ^ (k : ℤ)) (1 / 2) ∈
        ⋃ γ : 𝒜, Ioo (ietTopLeft π ℓ γ) (ietTopRight π ℓ γ) := fun k hk ↦ by
      rw [ietRealPerm_zpow_natCast, mem_iUnion_Ioo_ietTop_iff π hℓ0]
      refine ⟨?_, havoid_nat k hk⟩
      have hmem := coe_unitIETMap_iterate π hℓ0 hℓ_sum k ⟨1 / 2, by norm_num⟩
      rw [ietInterval_def, hℓ_sum, ← hmem]
      exact ((unitIETMap π hℓ0 hℓ_sum)^[k] ⟨1 / 2, by norm_num⟩).2
    simpa only [hℓ_sum, intervalInvolution_apply, ietRealPerm_zpow_natCast,
      show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] using
      hπ.ietRealPerm_zpow_neg_intervalInvolution hℓ0 horb
  have hodd : antisymCocycle ((ietRealPerm π hℓ0 ^ (-(H : ℤ))) (1 / 2)) =
      -antisymCocycle ((ietMap π ℓ)^[H] (1 / 2)) := by
    rw [hconj]; have h := isOddCocycle_iff.mp isOddCocycle_antisymCocycle _ hTH_mem; omega
  omega

/-- Auxiliary open interval `evenTargetInterval π v α`: radius `2 v α / 5` for non-special `α` and
`v α / 50` for special `α ∈ {α₀, α₁, topRightLabel π}`. -/
noncomputable def evenTargetInterval (π : PermPair 𝒜) (v : 𝒜 → ℝ) (α : 𝒜) : Set ℝ :=
  if 2 ≤ (π.top α : ℕ) ∧ (π.top α : ℕ) < Fintype.card 𝒜 - 1 then
    Ioo (ietCenter π v α - 2 * v α / 5) (ietCenter π v α + 2 * v α / 5)
  else
    Ioo (ietCenter π v α - v α / 50) (ietCenter π v α + v α / 50)

lemma evenTargetInterval_def (π : PermPair 𝒜) (v : 𝒜 → ℝ) (α : 𝒜) :
    evenTargetInterval π v α =
      if 2 ≤ (π.top α : ℕ) ∧ (π.top α : ℕ) < Fintype.card 𝒜 - 1 then
        Ioo (ietCenter π v α - 2 * v α / 5) (ietCenter π v α + 2 * v α / 5)
      else
        Ioo (ietCenter π v α - v α / 50) (ietCenter π v α + v α / 50) := by rfl


private lemma even_itinerary_data [Nonempty 𝒜] {π : PermPair 𝒜} (hπ : IsSymmetricPermPair π)
    (hd_even : Even (Fintype.card 𝒜)) (hd4 : 4 ≤ Fintype.card 𝒜) {ℓ : 𝒜 → ℝ}
    (hind : IsInfinitelyRauzyInducible π ℓ) {n : ℕ} (hperm : rauzyVeechPermIter n π ℓ = π)
    (hsimp : rvProj (rauzyVeechLenIter n π ℓ) ∈ simplexSetEven π) {α : 𝒜}
    (hmem_sub : rauzyProj π ℓ n (1 / 2) ∈ ietTopSubinterval π (rauzyVeechLenIter n π ℓ) α)
    (hmem_set : rauzyProj π ℓ n (1 / 2) ∈
      Set.range (rvCenter n π ℓ) ∪ {ietTotalLength (rauzyVeechLenIter n π ℓ) / 2}) :
    let v := rauzyVeechLenIter n π ℓ
    let p := rauzyProj π ℓ n (1 / 2)
    ∃ (L' : List 𝒜) (β : 𝒜), α ∉ L' ∧
      sumTowerHeights π ℓ n (α :: L') = evenRigidityTime π ℓ n α ∧
      p ∈ Ioo (ietTopLeft π v α) (ietTopRight π v α) ∧
      FollowsOpenItinerary π ℓ n (α :: L') p ∧
      (ietMap π v)^[(α :: L').length] p ∈ Ioo (ietTopLeft π v α) (ietTopRight π v α) ∧
      FollowsOpenItinerary π ℓ n (α :: L') ((ietMap π.swap v)^[(α :: L').length] p) ∧
      (∀ z ∈ evenTargetInterval π v α,
        FollowsOpenItinerary π ℓ n (α :: L') z ∧
        (ietMap π v)^[(α :: L').length] z ∈ Ioo (ietTopLeft π v α) (ietTopRight π v α) ∧
        ietMap π.swap v z ∈ Ioo (ietTopLeft π v β) (ietTopRight π v β) ∧
        ietMap π.swap v ((ietMap π v)^[(α :: L').length] z) ∈
          Ioo (ietTopLeft π v β) (ietTopRight π v β)) := by
  intro v p
  have hv : IsPosLengthVec v :=
    hind.isPosLengthVec (hπ.isIrreduciblePermPair (by omega)) (by omega) n
  have hback_step : ∀ (k t : ℕ) (x : ℝ), t ≤ k →
      (ietMap π v)^[t] ((ietMap π.swap v)^[k] x) = (ietMap π.swap v)^[k - t] x := fun k t x htk ↦ by
    have hsp : (ietMap π.swap v)^[k] x = (ietMap π.swap v)^[t] ((ietMap π.swap v)^[k - t] x) := by
      rw [← Function.iterate_add_apply, Nat.add_sub_of_le htk]
    rw [hsp, iterate_ietMap_iterate_ietMap_swap π hv.nonneg t]
  set α₀ : 𝒜 := π.top.symm ⟨0, by omega⟩
  set α₁ : 𝒜 := π.top.symm ⟨1, by omega⟩
  set α_d : 𝒜 := topRightLabel π
  have hne_top : ∀ {a b : 𝒜}, (π.top a : ℕ) ≠ (π.top b : ℕ) → a ≠ b :=
    fun h heq ↦ h (congrArg (fun x ↦ (π.top x : ℕ)) heq)
  by_cases h0 : (π.top α : ℕ) = 0
  · have hα_eq : α = α₀ := π.top.injective (Fin.ext (by simp [α₀, h0]))
    have hp_eq : p = ietCenter π v α₀ := by
      have h := claimB2_eq_center_of_special hπ hd_even hd4 hind hperm hsimp (Or.inl h0)
        hmem_sub hmem_set
      rwa [rvCenter_def, hperm, hα_eq] at h
    have hit := claimB3_special_zero_itinerary hπ hd4 hv hsimp
    have hp_in : p ∈ Ioo (ietCenter π v α₀ - v α₀ / 50) (ietCenter π v α₀ + v α₀ / 50) := by
      rw [hp_eq]; exact ⟨by linarith [hv.pos α₀], by linarith [hv.pos α₀]⟩
    have hJ : evenTargetInterval π v α₀ =
        Ioo (ietCenter π v α₀ - v α₀ / 50) (ietCenter π v α₀ + v α₀ / 50) := by
      rw [evenTargetInterval_def]; exact ite_eq_right_iff.mpr fun hc ↦ by simp [α₀] at hc
    rw [hα_eq]
    refine ⟨[α_d, α₁, α_d], α_d,
      by simp [hne_top (a := α₀) (b := α_d) (by simp [α₀, α_d]; omega),
        hne_top (a := α₀) (b := α₁) (by simp [α₀, α₁])],
      ?_, (hit p hp_in).1, ?_, (hit p hp_in).2.2.2.2.1, ?_, fun z hz ↦ ?_⟩
    · rw [evenRigidityTime_of_top_eq_zero_or_one π ℓ n (by omega) (Or.inl (by simp [α₀]))]
      simp [sumTowerHeights, α₀, α₁, α_d]; omega
    · intro t ht; simp only [List.length_cons, List.length_nil] at ht
      obtain ⟨i0, i1, i2, i3, _⟩ := hit p hp_in
      interval_cases t
      · exact i0
      · exact i1
      · exact i2
      · exact i3
    · intro t ht; simp only [List.length_cons, List.length_nil] at ht ⊢
      obtain ⟨_, _, _, _, _, s1, s2, s3, s4⟩ := hit p hp_in
      interval_cases t <;> rw [hback_step 4 _ p (by omega)]
      · exact s4
      · exact s3
      · exact s2
      · exact s1
    · rw [hJ] at hz; obtain ⟨i0, i1, i2, i3, i4, s1, _⟩ := hit z hz
      refine ⟨fun t ht ↦ ?_, i4, s1, ?_⟩
      · simp only [List.length_cons, List.length_nil] at ht
        interval_cases t
        · exact i0
        · exact i1
        · exact i2
        · exact i3
      · simpa only [List.length_cons, List.length_nil, Function.iterate_succ_apply',
          ietMap_swap_ietMap π hv.nonneg] using i3
  · by_cases h1 : (π.top α : ℕ) = 1
    · have hα_eq : α = α₁ := π.top.injective (Fin.ext (by simp [α₁, h1]))
      have hp_eq : p = ietCenter π v α₁ := by
        have h := claimB2_eq_center_of_special hπ hd_even hd4 hind hperm hsimp
          (Or.inr (Or.inl h1)) hmem_sub hmem_set
        rwa [rvCenter_def, hperm, hα_eq] at h
      have hit := claimB3_special_one_itinerary hπ hd4 hv hsimp
      have hp_in : p ∈ Ioo (ietCenter π v α₁ - v α₁ / 50) (ietCenter π v α₁ + v α₁ / 50) := by
        rw [hp_eq]; exact ⟨by linarith [hv.pos α₁], by linarith [hv.pos α₁]⟩
      have hJ : evenTargetInterval π v α₁ =
          Ioo (ietCenter π v α₁ - v α₁ / 50) (ietCenter π v α₁ + v α₁ / 50) := by
        rw [evenTargetInterval_def]; exact ite_eq_right_iff.mpr fun hc ↦ by simp [α₁] at hc
      rw [hα_eq]
      refine ⟨[α_d, α₀, α_d], α_d,
        by simp [hne_top (a := α₁) (b := α_d) (by simp [α₁, α_d]; omega),
          hne_top (a := α₁) (b := α₀) (by simp [α₀, α₁])],
        ?_, (hit p hp_in).1, ?_, (hit p hp_in).2.2.2.2.1, ?_, fun z hz ↦ ?_⟩
      · rw [evenRigidityTime_of_top_eq_zero_or_one π ℓ n (by omega) (Or.inr (by simp [α₁]))]
        simp [sumTowerHeights, α₀, α₁, α_d]; omega
      · intro t ht; simp only [List.length_cons, List.length_nil] at ht
        obtain ⟨i0, i1, i2, i3, _⟩ := hit p hp_in
        interval_cases t
        · exact i0
        · exact i1
        · exact i2
        · exact i3
      · intro t ht; simp only [List.length_cons, List.length_nil] at ht ⊢
        obtain ⟨_, _, _, _, _, s1, s2, s3, s4⟩ := hit p hp_in
        interval_cases t <;> rw [hback_step 4 _ p (by omega)]
        · exact s4
        · exact s3
        · exact s2
        · exact s1
      · rw [hJ] at hz; obtain ⟨i0, i1, i2, i3, i4, s1, _⟩ := hit z hz
        refine ⟨fun t ht ↦ ?_, i4, s1, ?_⟩
        · simp only [List.length_cons, List.length_nil] at ht
          interval_cases t
          · exact i0
          · exact i1
          · exact i2
          · exact i3
        · simpa only [List.length_cons, List.length_nil, Function.iterate_succ_apply',
            ietMap_swap_ietMap π hv.nonneg] using i3
    · by_cases hlast : (π.top α : ℕ) = Fintype.card 𝒜 - 1
      · have hα_eq : α = α_d := top_eq_topRightLabel_iff.mpr hlast
        have hp_eq : p = ietCenter π v α_d := by
          have h := claimB2_eq_center_of_special hπ hd_even hd4 hind hperm hsimp
            (Or.inr (Or.inr hlast)) hmem_sub hmem_set
          rwa [rvCenter_def, hperm, hα_eq] at h
        have hit := claimB3_special_last_itinerary hπ hd4 hv hsimp
        have hp_in : p ∈
            Ioo (ietCenter π v α_d - v α_d / 50) (ietCenter π v α_d + v α_d / 50) := by
          rw [hp_eq]; exact ⟨by linarith [hv.pos α_d], by linarith [hv.pos α_d]⟩
        have hJ : evenTargetInterval π v α_d =
            Ioo (ietCenter π v α_d - v α_d / 50) (ietCenter π v α_d + v α_d / 50) := by
          rw [evenTargetInterval_def]; exact ite_eq_right_iff.mpr fun hc ↦ by simp [α_d] at hc
        rw [hα_eq]
        refine ⟨[α₁], α₁, by simp [hne_top (a := α_d) (b := α₁) (by simp [α₁, α_d]; omega)], ?_,
          (hit p hp_in).1, ?_, (hit p hp_in).2.2.1, ?_, fun z hz ↦ ?_⟩
        · rw [evenRigidityTime_of_top_eq_last π ℓ n hd4 (by simp [α_d])]
          simp [sumTowerHeights, α₁, α_d]; omega
        · intro t ht; simp only [List.length_cons, List.length_nil] at ht
          obtain ⟨i0, i1, _⟩ := hit p hp_in
          interval_cases t
          · exact i0
          · exact i1
        · intro t ht; simp only [List.length_cons, List.length_nil] at ht ⊢
          obtain ⟨_, _, _, s1, s2⟩ := hit p hp_in
          interval_cases t <;> rw [hback_step 2 _ p (by omega)]
          · exact s2
          · exact s1
        · rw [hJ] at hz; obtain ⟨i0, i1, i2, s1, _⟩ := hit z hz
          refine ⟨fun t ht ↦ ?_, i2, s1, ?_⟩
          · simp only [List.length_cons, List.length_nil] at ht
            interval_cases t
            · exact i0
            · exact i1
          · simpa only [List.length_cons, List.length_nil, Function.iterate_succ_apply',
              Function.iterate_zero_apply, ietMap_swap_ietMap π hv.nonneg] using i1
      · have h2 : 2 ≤ (π.top α : ℕ) := by omega
        have hlt_last : (π.top α : ℕ) < Fintype.card 𝒜 - 1 := by
          have := (π.top α).isLt; omega
        obtain ⟨hit1, hit2⟩ := claimB3_nonSpecial_itinerary hπ hd4 hv hsimp h2 hlt_last
        have hp_close : |p - ietCenter π v α| < v α / 10 := by
          have h := claimB2_half_close_to_center hπ hd_even hd4 hind hperm hsimp hmem_sub hmem_set
          rwa [rvCenter_def, hperm] at h
        have hp_in10 : p ∈ Ioo (ietCenter π v α - v α / 10) (ietCenter π v α + v α / 10) := by
          have h := abs_lt.mp hp_close; exact ⟨by linarith, by linarith⟩
        have hp_inJ : p ∈ Ioo (ietCenter π v α - 2 * v α / 5) (ietCenter π v α + 2 * v α / 5) :=
          ⟨by linarith [hp_in10.1, hv.pos α], by linarith [hp_in10.2, hv.pos α]⟩
        have hJ : evenTargetInterval π v α =
            Ioo (ietCenter π v α - 2 * v α / 5) (ietCenter π v α + 2 * v α / 5) := by
          rw [evenTargetInterval_def]; exact ite_eq_left_iff.mpr fun hc ↦ absurd ⟨h2, hlt_last⟩ hc
        by_cases heq_p : evenPartner π α = α
        · refine ⟨[], α, by simp, ?_, (hit1 p hp_inJ).1, ?_, ?_, ?_, fun z hz ↦ ?_⟩
          · rw [evenRigidityTime_of_nonSpecial_eq π ℓ n h2 hlt_last heq_p]; simp [sumTowerHeights]
          · intro t ht; simp only [List.length_cons, List.length_nil] at ht; interval_cases t
            exact (hit1 p hp_inJ).1
          · simpa [heq_p] using (hit1 p hp_inJ).2.1
          · intro t ht; simp only [List.length_cons, List.length_nil] at ht ⊢; interval_cases t
            simpa [heq_p] using (hit1 p hp_inJ).2.2.1
          · rw [hJ] at hz; obtain ⟨i0, i1, s1, _⟩ := hit1 z hz; rw [heq_p] at i1 s1
            refine ⟨fun t ht ↦ ?_, by simpa using i1, s1, ?_⟩
            · simp only [List.length_cons, List.length_nil] at ht; interval_cases t; exact i0
            · simpa only [List.length_singleton, Function.iterate_one,
                ietMap_swap_ietMap π hv.nonneg] using i0
        · refine ⟨[evenPartner π α], evenPartner π α, by simp [Ne.symm heq_p], ?_,
            (hit1 p hp_inJ).1, ?_, (hit1 p hp_inJ).2.2.2, ?_, fun z hz ↦ ?_⟩
          · rw [evenRigidityTime_of_nonSpecial_ne π ℓ n h2 hlt_last heq_p]; simp [sumTowerHeights]
          · intro t ht; simp only [List.length_cons, List.length_nil] at ht
            obtain ⟨i0, i1, _⟩ := hit1 p hp_inJ
            interval_cases t
            · exact i0
            · exact i1
          · intro t ht; simp only [List.length_cons, List.length_nil] at ht ⊢
            interval_cases t
            · exact hit2 p hp_in10
            · rw [hback_step 2 1 p (by omega)]; exact (hit1 p hp_inJ).2.2.1
          · rw [hJ] at hz; obtain ⟨i0, i1, s1, i2⟩ := hit1 z hz
            refine ⟨fun t ht ↦ ?_, i2, s1, ?_⟩
            · simp only [List.length_cons, List.length_nil] at ht
              interval_cases t
              · exact i0
              · exact i1
            · simpa only [List.length_cons, List.length_nil, Function.iterate_succ_apply',
                Function.iterate_zero_apply, ietMap_swap_ietMap π hv.nonneg] using i1

/-- Claim B4 (unified for all labels `α : 𝒜`, incorporating Notes N3 and N5 repairs):
for every `0 ≤ i < minTowerHeight n π ℓ` and every `z ∈ evenTargetInterval π ℓ_n α`, setting
`x = T^{-i}(T^j z)` and `h = evenRigidityTime π ℓ n α`, we have
`S_h f(x) - S_h f(1/2) = f(T^i x)` and `|x - T^h x| < ietTotalLength ℓ_n`. -/
theorem claimB4_birkhoffSum_sub_half_even [Nonempty 𝒜] {π : PermPair 𝒜}
    (hπ : IsSymmetricPermPair π) (hd_even : Even (Fintype.card 𝒜)) (hd4 : 4 ≤ Fintype.card 𝒜)
    {ℓ : 𝒜 → ℝ} (hℓ_sum : ietTotalLength ℓ = 1) (hind : IsInfinitelyRauzyInducible π ℓ)
    {n : ℕ} (hperm : rauzyVeechPermIter n π ℓ = π)
    (hsimp : rvProj (rauzyVeechLenIter n π ℓ) ∈ simplexSetEven π) {α : 𝒜} {j : ℕ}
    (hj : j < rauzyTowerHeightIter π ℓ n α)
    (hmem_sub : rauzyProj π ℓ n (1 / 2) ∈ ietTopSubinterval π (rauzyVeechLenIter n π ℓ) α)
    (hp_it : (ietMap π ℓ)^[j] (rauzyProj π ℓ n (1 / 2)) = 1 / 2)
    (hmem_set : rauzyProj π ℓ n (1 / 2) ∈
      Set.range (rvCenter n π ℓ) ∪ {ietTotalLength (rauzyVeechLenIter n π ℓ) / 2})
    {i : ℕ} (hi : i < minTowerHeight n π ℓ)
    {z : ℝ} (hz : z ∈ evenTargetInterval π (rauzyVeechLenIter n π ℓ) α) :
    let h := evenRigidityTime π ℓ n α
    let x := (ietRealPerm π hind.1.nonneg ^ (-(i : ℤ))) ((ietMap π ℓ)^[j] z)
    birkhoffSum (ietMap π ℓ) antisymCocycle h x -
        birkhoffSum (ietMap π ℓ) antisymCocycle h (1 / 2) =
      antisymCocycle ((ietMap π ℓ)^[i] x) ∧
    |x - (ietMap π ℓ)^[h] x| < ietTotalLength (rauzyVeechLenIter n π ℓ) := by
  obtain ⟨L', β, hnot, hsum_eq, hp_Ioo, hp_itin, hp_ret, _, hz_all⟩ :=
    even_itinerary_data hπ hd_even hd4 hind hperm hsimp hmem_sub hmem_set
  obtain ⟨hz_itin, hz_ret, hz_prev, hz_ret_prev⟩ := hz_all z hz
  have hres := birkhoffSum_master_tower_list (hπ.isIrreduciblePermPair (by omega)) (by omega)
    hℓ_sum hind hperm hj hp_Ioo hp_it L' hnot hp_itin hp_ret hz_itin hz_ret hz_prev hz_ret_prev hi
  rwa [hsum_eq] at hres

/-- Vanishing of the Birkhoff sum of `antisymCocycle` at `1 / 2` along `evenRigidityTime π ℓ n α`
for every label `α : 𝒜` (using Notes N3 and N5 repairs). -/
theorem birkhoffSum_antisymCocycle_evenRigidityTime_half_eq_zero [Nonempty 𝒜] {π : PermPair 𝒜}
    (hπ : IsSymmetricPermPair π) (hd_even : Even (Fintype.card 𝒜)) (hd4 : 4 ≤ Fintype.card 𝒜)
    {ℓ : 𝒜 → ℝ} (hℓ_sum : ietTotalLength ℓ = 1) (hind : IsInfinitelyRauzyInducible π ℓ)
    (havoid : ∀ m : ℤ, (ietRealPerm π hind.1.nonneg ^ m) (1 / 2) ∉ Set.range (ietTopLeft π ℓ))
    {n : ℕ} (hperm : rauzyVeechPermIter n π ℓ = π)
    (hsimp : rvProj (rauzyVeechLenIter n π ℓ) ∈ simplexSetEven π) {α : 𝒜} {j : ℕ}
    (hj : j < rauzyTowerHeightIter π ℓ n α)
    (hmem_sub : rauzyProj π ℓ n (1 / 2) ∈ ietTopSubinterval π (rauzyVeechLenIter n π ℓ) α)
    (hp_it : (ietMap π ℓ)^[j] (rauzyProj π ℓ n (1 / 2)) = 1 / 2)
    (hmem_set : rauzyProj π ℓ n (1 / 2) ∈
      Set.range (rvCenter n π ℓ) ∪ {ietTotalLength (rauzyVeechLenIter n π ℓ) / 2}) :
    birkhoffSum (ietMap π ℓ) antisymCocycle (evenRigidityTime π ℓ n α) (1 / 2) = 0 := by
  obtain ⟨L', _, hnot, hsum_eq, hp_Ioo, hp_itin, hp_ret, hback_itin, _⟩ :=
    even_itinerary_data hπ hd_even hd4 hind hperm hsimp hmem_sub hmem_set
  rw [← hsum_eq]
  exact birkhoffSum_half_eq_zero_of_tower_list hπ (by omega) hℓ_sum hind havoid hperm hj
    hp_Ioo hp_it L' hnot hp_itin hp_ret hback_itin

end BirkhoffCancellation

/-! ### 5. Partial Rigidity Sequence and Ergodicity (`Case B`, Even `d ≥ 4`) -/

section ErgodicityCaseBEven

variable {𝒜 : Type*} [Fintype 𝒜]

private lemma rvZeroPerm_injective [Nonempty 𝒜] : Function.Injective (rvZeroPerm (𝒜 := 𝒜)) := by
  intro π₁ π₂ h
  have htop : π₁.top = π₂.top := by
    have := congrArg PermPair.top h; rwa [rvZeroPerm_top, rvZeroPerm_top] at this
  have hα : topRightLabel π₁ = topRightLabel π₂ := by
    rw [topRightLabel_def, topRightLabel_def, htop]
  have hk : π₁.bot (topRightLabel π₁) = π₂.bot (topRightLabel π₂) := by
    have hb := congrArg (fun p : PermPair 𝒜 ↦ p.bot (topRightLabel π₁)) h
    rw [rvZeroPerm_bot_apply, rvZeroPerm_bot_apply] at hb
    conv_rhs at hb => rw [hα]
    exact Fin.ext <| (coe_rvCycle_of_le (k := π₁.bot (topRightLabel π₁))
      (i := π₁.bot (topRightLabel π₁)) le_rfl).symm.trans <|
      (congrArg Fin.val hb).trans (coe_rvCycle_of_le (k := π₂.bot (topRightLabel π₂))
        (i := π₂.bot (topRightLabel π₂)) le_rfl)
  have hbot : π₁.bot = π₂.bot := Equiv.ext fun α ↦ by
    have hb := congrArg (fun p : PermPair 𝒜 ↦ p.bot α) h
    rw [rvZeroPerm_bot_apply, rvZeroPerm_bot_apply, hk] at hb
    exact (rvCycle (π₂.bot (topRightLabel π₂))).injective hb
  exact PermPair.ext htop hbot

private lemma fvPathPerm_injective [Nonempty 𝒜] (γ : List Bool) :
    Function.Injective (fvPathPerm (𝒜 := 𝒜) γ) := by
  induction γ with
  | nil => intro π₁ π₂ h; simpa using h
  | cons t ts ih =>
    intro π₁ π₂ h; rw [fvPathPerm_cons, fvPathPerm_cons] at h
    have hstep : Function.Injective (fvStepPerm (𝒜 := 𝒜) t) := by
      cases t with
      | false =>
        intro p₁ p₂ hp; rw [fvStepPerm_false, fvStepPerm_false] at hp
        exact rvZeroPerm_injective hp
      | true =>
        intro p₁ p₂ hp; rw [fvStepPerm_true, fvStepPerm_true] at hp
        have h1 := congrArg PermPair.swap hp; rw [PermPair.swap_swap, PermPair.swap_swap] at h1
        have h2 := congrArg PermPair.swap (rvZeroPerm_injective h1)
        rwa [PermPair.swap_swap, PermPair.swap_swap] at h2
    exact hstep (ih h)

private lemma exists_strictMono_comp_of_tendsto_atTop {f : ℕ → ℕ}
    (hf : Tendsto f atTop atTop) : ∃ φ : ℕ → ℕ, StrictMono φ ∧ StrictMono (f ∘ φ) := by
  classical
  have hnext : ∀ a : ℕ, ∃ b > a, f a < f b := fun a ↦ by
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hf.eventually_gt_atTop (f a))
    exact ⟨max N (a + 1), by omega, hN _ (le_max_left _ _)⟩
  let φ : ℕ → ℕ := Nat.rec 0 fun _ prev ↦ Classical.choose (hnext prev)
  have hstep : ∀ k, φ k < φ (k + 1) ∧ f (φ k) < f (φ (k + 1)) :=
    fun k ↦ Classical.choose_spec (hnext (φ k))
  exact ⟨φ, strictMono_nat_of_lt_succ fun k ↦ (hstep k).1,
    strictMono_nat_of_lt_succ fun k ↦ (hstep k).2⟩

private lemma symmDiff_rokhlinTower_subset {X : Type*} (T : X → X) (B : Set X) (q : ℕ) :
    symmDiff (⋃ i ∈ Finset.range q, T^[i] ⁻¹' B) (T ⁻¹' ⋃ i ∈ Finset.range q, T^[i] ⁻¹' B) ⊆
      B ∪ T^[q] ⁻¹' B := by
  intro x hx
  rcases hx with ⟨hxΞ, hxnot⟩ | ⟨hxpre, hxnot⟩
  · simp only [mem_iUnion, Finset.mem_range] at hxΞ
    obtain ⟨i, hi, hxi⟩ := hxΞ
    cases i with
    | zero => exact Or.inl (by simpa using hxi)
    | succ i' =>
      exfalso; apply hxnot
      simp only [mem_preimage, mem_iUnion, Finset.mem_range]
      exact ⟨i', by omega, by simpa only [mem_preimage, ← iterate_succ_apply] using hxi⟩
  · simp only [mem_preimage, mem_iUnion, Finset.mem_range] at hxpre
    obtain ⟨i, hi, hxi⟩ := hxpre
    by_cases hlast : i + 1 < q
    · exfalso; apply hxnot
      simp only [mem_iUnion, Finset.mem_range]
      exact ⟨i + 1, hlast, by simpa only [mem_preimage, iterate_succ_apply] using hxi⟩
    · have heq : i + 1 = q := by omega
      exact Or.inr (by simpa only [mem_preimage, ← heq, iterate_succ_apply] using hxi)

/-- **Main Theorem of Case B (Even `d ≥ 4`)**:
If `π` is a symmetric permutation pair on an even-cardinality alphabet of size `4 ≤ d`, `ℓ` is a
normalized (`ietTotalLength ℓ = 1`) infinitely Rauzy–Veech inducible length vector whose IET is
ergodic, whose two-sided midpoint orbit avoids all left endpoints, whose induced total lengths
converge to `0`, and which visits `simplexSetEven π` along a positive symmetric Rauzy loop `γ`
preserving the projected set of centers and `1/2`, then the antisymmetric skew product `T_f` is
ergodic with respect to `unitIntervalMeasure.prod Measure.count`. -/
theorem ergodic_skewProduct_antisym_of_even_renorm [Nonempty 𝒜]
    {π : PermPair 𝒜} (hπ : IsSymmetricPermPair π)
    (hd_even : Even (Fintype.card 𝒜)) (hd4 : 4 ≤ Fintype.card 𝒜)
    {ℓ : 𝒜 → ℝ} (hℓ_sum : ietTotalLength ℓ = 1) (hind : IsInfinitelyRauzyInducible π ℓ)
    (herg : Ergodic (unitIETMap π hind.1.nonneg hℓ_sum) unitIntervalMeasure)
    (havoid : ∀ m : ℤ, (ietRealPerm π hind.1.nonneg ^ m) (1 / 2) ∉ Set.range (ietTopLeft π ℓ))
    (htend : Tendsto (fun m ↦ ietTotalLength (rauzyVeechLenIter m π ℓ)) atTop (𝓝 0))
    {γ : List Bool} (hγ_loop : fvPathPerm γ π = π) (hγ : IsPositiveRauzyPath π γ)
    {n : ℕ → ℕ} (hn_mono : StrictMono n) (hn_ge : ∀ k, γ.length ≤ n k)
    (hn_perm : ∀ k, rauzyVeechPermIter (n k) π ℓ = π)
    (hn_simplex : ∀ k, rvProj (rauzyVeechLenIter (n k) π ℓ) ∈ simplexSetEven π)
    (hn_word : ∀ k,
      rvOrbitWord (rauzyVeechPermIter (n k - γ.length) π ℓ)
        (rauzyVeechLenIter (n k - γ.length) π ℓ) γ.length = γ)
    (hn_centers : ∀ k,
      rauzyProj π ℓ (n k) '' (Set.range (ietCenter π ℓ) ∪ {1 / 2}) =
        Set.range (rvCenter (n k) π ℓ) ∪
          {ietTotalLength (rauzyVeechLenIter (n k) π ℓ) / 2}) :
    Ergodic (skewProduct (unitIETMap π hind.1.nonneg hℓ_sum) antisymCocycleUnit)
      (unitIntervalMeasure.prod (Measure.count : Measure ℤ)) := by
  classical
  have hℓ0 := hind.1.nonneg
  have hπ_irred := hπ.isIrreduciblePermPair (by omega)
  have hhalf_int : (1 / 2 : ℝ) ∈ ietInterval ℓ := by rw [ietInterval_def, hℓ_sum]; norm_num
  set TU := unitIETMap π hℓ0 hℓ_sum
  set eU := unitIETMeasurableEquiv π hℓ0 hℓ_sum
  have heU_eq : (eU : Ico (0 : ℝ) 1 → Ico (0 : ℝ) 1) = TU :=
    unitIETMeasurableEquiv_def π hℓ0 hℓ_sum
  have hmp_U : MeasurePreserving TU unitIntervalMeasure unitIntervalMeasure :=
    measurePreserving_unitIETMap π hℓ0 hℓ_sum
  -- Uniform height ratio bound ρ > 0 along γ
  obtain ⟨ρ, hρ_pos, hρ_bound⟩ :=
    exists_height_ratio_bound_of_isPositiveRauzyPath (by omega) π γ hγ
  have hprev_perm : ∀ k, rauzyVeechPermIter (n k - γ.length) π ℓ = π := fun k ↦ by
    have hfv := (fvPathPerm_and_mat_rvOrbitWord (π := rauzyVeechPermIter (n k - γ.length) π ℓ)
      (ℓ := rauzyVeechLenIter (n k - γ.length) π ℓ) (n := γ.length) fun r _ ↦ by
        have hsh := rauzyVeechIter_add (n k - γ.length) r π ℓ
        have hp : rauzyVeechPermIter r (rauzyVeechPermIter (n k - γ.length) π ℓ)
            (rauzyVeechLenIter (n k - γ.length) π ℓ) =
            rauzyVeechPermIter (n k - γ.length + r) π ℓ := (congrArg Prod.fst hsh).symm
        have hl : rauzyVeechLenIter r (rauzyVeechPermIter (n k - γ.length) π ℓ)
            (rauzyVeechLenIter (n k - γ.length) π ℓ) =
            rauzyVeechLenIter (n k - γ.length + r) π ℓ := (congrArg Prod.snd hsh).symm
        rw [hp, hl]; exact hind.2 _).1
    rw [hn_word k] at hfv
    have hend : rauzyVeechPermIter γ.length (rauzyVeechPermIter (n k - γ.length) π ℓ)
        (rauzyVeechLenIter (n k - γ.length) π ℓ) = π := by
      have hp : rauzyVeechPermIter γ.length (rauzyVeechPermIter (n k - γ.length) π ℓ)
          (rauzyVeechLenIter (n k - γ.length) π ℓ) =
          rauzyVeechPermIter (n k - γ.length + γ.length) π ℓ :=
        (congrArg Prod.fst (rauzyVeechIter_add (n k - γ.length) γ.length π ℓ)).symm
      rw [hp, Nat.sub_add_cancel (hn_ge k), hn_perm k]
    exact fvPathPerm_injective γ (hfv.trans (hend.trans hγ_loop.symm))
  have hheight_ratio : ∀ k (β₁ β₂ : 𝒜),
      (rauzyTowerHeightIter π ℓ (n k) β₁ : ℝ) < ρ * (rauzyTowerHeightIter π ℓ (n k) β₂ : ℝ) := by
    intro k β₁ β₂
    have hpos := Nat.cast_pos (α := ℝ).mpr
      (rauzyTowerHeightIter_pos hπ_irred (by omega) hind (n k) β₂)
    exact (div_lt_iff₀ hpos).mp
      (hρ_bound π hπ_irred ℓ (n k) (hn_ge k) (fun r _ ↦ hind.2 r) (hprev_perm k)
        (by simpa [hprev_perm k] using hn_word k) β₁ β₂)
  -- Pigeonhole on tower label α containing 1/2
  have hex_half : ∀ k, ∃ (β : 𝒜) (j : ℕ) (δ : ℝ),
      j < rauzyTowerHeightIter π ℓ (n k) β ∧
      rauzyProj π ℓ (n k) (1 / 2) ∈ ietTopSubinterval π (rauzyVeechLenIter (n k) π ℓ) β ∧
      (ietMap π ℓ)^[j] (rauzyProj π ℓ (n k) (1 / 2)) = 1 / 2 ∧
      (∀ y ∈ ietTopSubinterval π (rauzyVeechLenIter (n k) π ℓ) β,
        (ietMap π ℓ)^[j] y = y + δ) := fun k ↦ by
    obtain ⟨β, j, δ, hj, hmem, hit, hδ⟩ :=
      exists_lt_rauzyTowerHeightIter_iterate_rauzyProj_eq hπ_irred (by omega) hind (n k) hhalf_int
    rw [hn_perm k] at hmem hδ; exact ⟨β, j, δ, hj, hmem, hit, hδ⟩
  let αOf : ℕ → 𝒜 := fun k ↦ (hex_half k).choose
  obtain ⟨α, hα_inf⟩ := Finite.exists_infinite_fiber αOf
  have hstep_α : ∀ M : ℕ, ∃ k : ℕ, M < k ∧ αOf k = α := fun M ↦ by
    obtain ⟨k, hk_mem, hk_gt⟩ := (Set.infinite_coe_iff.mp hα_inf).exists_gt M
    exact ⟨k, hk_gt, hk_mem⟩
  let φ₁ : ℕ → ℕ := Nat.rec ((hstep_α 0).choose) (fun _ prev ↦ (hstep_α prev).choose)
  have hφ₁_mono : StrictMono φ₁ :=
    strictMono_nat_of_lt_succ fun m ↦ (hstep_α (φ₁ m)).choose_spec.1
  have hφ₁_eq : ∀ m : ℕ, αOf (φ₁ m) = α := fun m ↦ by
    cases m with
    | zero => exact (hstep_α 0).choose_spec.2
    | succ m => exact (hstep_α (φ₁ m)).choose_spec.2
  let n₁ : ℕ → ℕ := fun k ↦ n (φ₁ k)
  have hn₁_mono : StrictMono n₁ := hn_mono.comp hφ₁_mono
  have hhalf_α : ∀ k, ∃ (j : ℕ) (δ : ℝ),
      j < rauzyTowerHeightIter π ℓ (n₁ k) α ∧
      rauzyProj π ℓ (n₁ k) (1 / 2) ∈ ietTopSubinterval π (rauzyVeechLenIter (n₁ k) π ℓ) α ∧
      (ietMap π ℓ)^[j] (rauzyProj π ℓ (n₁ k) (1 / 2)) = 1 / 2 ∧
      (∀ y ∈ ietTopSubinterval π (rauzyVeechLenIter (n₁ k) π ℓ) α,
        (ietMap π ℓ)^[j] y = y + δ) := fun k ↦ by
    have hα_eq : (hex_half (φ₁ k)).choose = α := hφ₁_eq k
    have hsp := (hex_half (φ₁ k)).choose_spec
    rwa [hα_eq] at hsp
  have hmem_set₁ : ∀ k, rauzyProj π ℓ (n₁ k) (1 / 2) ∈
      Set.range (rvCenter (n₁ k) π ℓ) ∪ {ietTotalLength (rauzyVeechLenIter (n₁ k) π ℓ) / 2} :=
    fun k ↦ by dsimp only [n₁]; rw [← hn_centers (φ₁ k)]; exact ⟨1 / 2, Or.inr rfl, rfl⟩
  -- Define base subintervals B₀, B_R, B_U and Rohlin towers Ξ_U on Ico 0 1
  let isNS : Prop := 2 ≤ (π.top α : ℕ) ∧ (π.top α : ℕ) < Fintype.card 𝒜 - 1
  let loFrac : ℝ := if isNS then 1 / 5 else 1 / 100
  let hiFrac : ℝ := if isNS then 2 / 5 else 1 / 50
  let j₁ : ℕ → ℕ := fun k ↦ (hhalf_α k).choose
  let B₀ : ℕ → Set ℝ := fun k ↦
    let v := rauzyVeechLenIter (n₁ k) π ℓ
    Ioo (ietCenter π v α + loFrac * v α) (ietCenter π v α + hiFrac * v α)
  let B_R : ℕ → Set ℝ := fun k ↦ (ietMap π ℓ)^[j₁ k] '' B₀ k
  let B_U : ℕ → Set (Ico (0 : ℝ) 1) := fun k ↦ Subtype.val ⁻¹' B_R k
  let q₁ : ℕ → ℕ := fun k ↦ minTowerHeight (n₁ k) π ℓ
  let Ξ_U : ℕ → Set (Ico (0 : ℝ) 1) := fun k ↦ ⋃ i ∈ Finset.range (q₁ k), TU^[i] ⁻¹' B_U k
  let h₁ : ℕ → ℕ := fun k ↦ evenRigidityTime π ℓ (n₁ k) α
  have hB₀_sub : ∀ k, B₀ k ⊆ evenTargetInterval π (rauzyVeechLenIter (n₁ k) π ℓ) α := by
    intro k z hz
    have hv := hind.isPosLengthVec hπ_irred (by omega) (n₁ k)
    rw [evenTargetInterval_def]; dsimp only [B₀, loFrac, hiFrac, isNS] at hz ⊢
    split_ifs at hz ⊢ <;> exact ⟨by linarith [hz.1, hv.pos α], by linarith [hz.2, hv.pos α]⟩
  have hB₀_sub_top : ∀ k, B₀ k ⊆ ietTopSubinterval π (rauzyVeechLenIter (n₁ k) π ℓ) α := by
    intro k z hz
    have hv := hind.isPosLengthVec hπ_irred (by omega) (n₁ k)
    rw [mem_ietTopSubinterval_iff, ietTopRight_eq_add,
      show ietTopLeft π (rauzyVeechLenIter (n₁ k) π ℓ) α =
        ietCenter π (rauzyVeechLenIter (n₁ k) π ℓ) α - rauzyVeechLenIter (n₁ k) π ℓ α / 2 by
        rw [ietCenter_eq_left_add_half]; ring]
    dsimp only [B₀, loFrac, hiFrac] at hz
    split_ifs at hz <;> exact ⟨by linarith [hz.1, hv.pos α], by linarith [hz.2, hv.pos α]⟩
  have hB_geom : ∀ k, ∃ a : ℝ,
      B_R k = Ioo a (a + (hiFrac - loFrac) * rauzyVeechLenIter (n₁ k) π ℓ α) ∧
      B_R k ⊆ Ico (0 : ℝ) 1 := fun k ↦ by
    obtain ⟨δ, hj, _, _, hδ⟩ := (hhalf_α k).choose_spec
    refine ⟨ietCenter π (rauzyVeechLenIter (n₁ k) π ℓ) α +
        loFrac * rauzyVeechLenIter (n₁ k) π ℓ α + δ, ?_, ?_⟩
    · ext y; constructor
      · rintro ⟨z, hz, rfl⟩
        rw [hδ z (hB₀_sub_top k hz)]; exact ⟨by linarith [hz.1], by linarith [hz.2]⟩
      · intro hy; have hz : y - δ ∈ B₀ k := ⟨by linarith [hy.1], by linarith [hy.2]⟩
        exact ⟨y - δ, hz, by rw [hδ _ (hB₀_sub_top k hz)]; ring⟩
    · rintro _ ⟨z, hz, rfl⟩
      have hv := hind.isPosLengthVec hπ_irred (by omega) (n₁ k)
      have himg := ((bijOn_ietMap π hℓ0).iterate (j₁ k)).mapsTo
        (ietInterval_rauzyVeechLenIter_subset hπ_irred (by omega) hind (n₁ k)
          (ietTopSubinterval_subset_ietInterval π hv.nonneg α (hB₀_sub_top k hz)))
      rwa [ietInterval_def, hℓ_sum] at himg
  have hB_meas : ∀ k, MeasurableSet (B_U k) := fun k ↦ by
    obtain ⟨a, hBeq, _⟩ := hB_geom k; exact measurable_subtype_coe (hBeq ▸ measurableSet_Ioo)
  have hB_vol : ∀ k, unitIntervalMeasure (B_U k) =
      ENNReal.ofReal ((hiFrac - loFrac) * rauzyVeechLenIter (n₁ k) π ℓ α) := fun k ↦ by
    obtain ⟨a, hBeq, hBsub⟩ := hB_geom k
    rw [unitIntervalMeasure_apply, Subtype.image_preimage_coe, inter_eq_right.mpr hBsub,
      hBeq, Real.volume_Ioo, add_sub_cancel_left]
  have hΞ_disj : ∀ k,
      (Finset.range (q₁ k) : Set ℕ).PairwiseDisjoint (fun i ↦ TU^[i] ⁻¹' B_U k) := by
    intro k i₁ hi₁ i₂ hi₂ hne
    dsimp only [Function.onFun]; rw [Set.disjoint_left]; intro x hx₁ hx₂
    have hi₁' := Finset.mem_range.mp hi₁; have hi₂' := Finset.mem_range.mp hi₂
    have hq_le := minTowerHeight_le (n₁ k) π ℓ α
    have hℓn := hind.isPosLengthVec hπ_irred (by omega) (n₁ k)
    rcases hx₁ with ⟨z₁, hz₁, heq₁⟩; rcases hx₂ with ⟨z₂, hz₂, heq₂⟩
    rw [coe_unitIETMap_iterate] at heq₁ heq₂
    have hcontra : ∀ (a b : ℕ) (za zb : ℝ), a < b → b < q₁ k → za ∈ B₀ k → zb ∈ B₀ k →
        (ietMap π ℓ)^[j₁ k] za = (ietMap π ℓ)^[a] x.1 →
        (ietMap π ℓ)^[j₁ k] zb = (ietMap π ℓ)^[b] x.1 → False := by
      intro a b za zb hlt hb hza hzb ha_eq hb_eq
      have hstep : (ietMap π ℓ)^[b - a] za = zb := by
        have h1 : (ietRealPerm π hℓ0 ^ ((j₁ k : ℤ) - (a : ℤ))) za = x.1 := by
          rw [← ietRealPerm_zpow_natCast π hℓ0 (j₁ k), ← ietRealPerm_zpow_natCast π hℓ0 a] at ha_eq
          have h := congrArg (ietRealPerm π hℓ0 ^ (-(a : ℤ))) ha_eq
          rw [← Equiv.Perm.mul_apply, ← Equiv.Perm.mul_apply, ← zpow_add, ← zpow_add,
            neg_add_cancel, zpow_zero, Equiv.Perm.coe_one, id_eq,
            show -(a : ℤ) + (j₁ k : ℤ) = (j₁ k : ℤ) - a by omega] at h
          exact h
        have h2 : (ietRealPerm π hℓ0 ^ ((j₁ k : ℤ) - (b : ℤ))) zb = x.1 := by
          rw [← ietRealPerm_zpow_natCast π hℓ0 (j₁ k), ← ietRealPerm_zpow_natCast π hℓ0 b] at hb_eq
          have h := congrArg (ietRealPerm π hℓ0 ^ (-(b : ℤ))) hb_eq
          rw [← Equiv.Perm.mul_apply, ← Equiv.Perm.mul_apply, ← zpow_add, ← zpow_add,
            neg_add_cancel, zpow_zero, Equiv.Perm.coe_one, id_eq,
            show -(b : ℤ) + (j₁ k : ℤ) = (j₁ k : ℤ) - b by omega] at h
          exact h
        have happ := congrArg (ietRealPerm π hℓ0 ^ ((b : ℤ) - (j₁ k : ℤ))) (h1.trans h2.symm)
        rw [← Equiv.Perm.mul_apply, ← Equiv.Perm.mul_apply, ← zpow_add, ← zpow_add,
          show ((b : ℤ) - j₁ k) + (j₁ k - a) = ((b - a : ℕ) : ℤ) by omega,
          show ((b : ℤ) - j₁ k) + (j₁ k - b) = 0 by omega,
          ietRealPerm_zpow_natCast, zpow_zero, Equiv.Perm.coe_one, id_eq] at happ
        exact happ
      exact iterate_notMem_ietInterval_of_lt_rauzyTowerHeightIter_of_forall_lt hπ_irred (by omega)
        hind.1 (fun r _ ↦ hind.2 r) (β := α) (by omega : 1 ≤ b - a)
        (lt_of_lt_of_le (by omega : b - a < q₁ k) hq_le)
        (by dsimp only [n₁]; rw [hn_perm (φ₁ k)]; exact hB₀_sub_top k hza)
        (hstep ▸ ietTopSubinterval_subset_ietInterval _ hℓn.nonneg α (hB₀_sub_top k hzb))
    exact (lt_or_gt_of_ne hne).elim
      (fun h ↦ hcontra i₁ i₂ z₁ z₂ h hi₂' hz₁ hz₂ heq₁ heq₂)
      (fun h ↦ hcontra i₂ i₁ z₂ z₁ h hi₁' hz₂ hz₁ heq₂ heq₁)
  have hΞ_meas : ∀ k, MeasurableSet (Ξ_U k) := fun k ↦
    Finset.measurableSet_biUnion _ fun i _ ↦ (hmp_U.measurable.iterate i) (hB_meas k)
  have hΞ_vol : ∀ k, unitIntervalMeasure.real (Ξ_U k) =
      (q₁ k : ℝ) * (hiFrac - loFrac) * rauzyVeechLenIter (n₁ k) π ℓ α := fun k ↦ by
    have hv := hind.isPosLengthVec hπ_irred (by omega) (n₁ k)
    have hdiff_nn : 0 ≤ (hiFrac - loFrac) * rauzyVeechLenIter (n₁ k) π ℓ α := by
      dsimp only [hiFrac, loFrac]; split_ifs <;> linarith [hv.pos α]
    rw [Measure.real,
      measure_biUnion_finset (hΞ_disj k) fun i _ ↦ (hmp_U.measurable.iterate i) (hB_meas k),
      Finset.sum_congr rfl fun i _ ↦ by
        rw [(hmp_U.iterate i).measure_preimage (hB_meas k).nullMeasurableSet, hB_vol k],
      Finset.sum_const, Finset.card_range, nsmul_eq_mul, ENNReal.toReal_mul,
      ENNReal.toReal_natCast, ENNReal.toReal_ofReal hdiff_nn]; ring
  have hL₁_tend : Tendsto (fun k ↦ ietTotalLength (rauzyVeechLenIter (n₁ k) π ℓ)) atTop (𝓝 0) :=
    htend.comp hn₁_mono.tendsto_atTop
  have hμΞ_bounds : ∀ k,
      unitIntervalMeasure.real (Ξ_U k) ∈ Icc (1 / (300 * (Fintype.card 𝒜 : ℝ) * ρ)) 1 := by
    intro k
    refine ⟨?_, ?_⟩
    · have hv := hind.isPosLengthVec hπ_irred (by omega) (n₁ k)
      have h3 := length_lt_three_mul_of_mem_simplexSetEven hd4 hv (hn_simplex (φ₁ k))
      obtain ⟨β₀, _, hβ₀_eq⟩ :=
        Finset.exists_mem_eq_inf' Finset.univ_nonempty (rauzyTowerHeightIter π ℓ (n₁ k))
      have hq_eq : q₁ k = rauzyTowerHeightIter π ℓ (n₁ k) β₀ := by
        dsimp [q₁]; rw [minTowerHeight_def, hβ₀_eq]
      have hrat : ∀ β : 𝒜, (rauzyTowerHeightIter π ℓ (n₁ k) β : ℝ) ≤ ρ * (q₁ k : ℝ) := fun β ↦ by
        have h := hheight_ratio (φ₁ k) β β₀
        dsimp only [n₁]; rw [hq_eq]; exact h.le
      have h1le : (1 : ℝ) ≤
          3 * (Fintype.card 𝒜 : ℝ) * ρ * (q₁ k : ℝ) * rauzyVeechLenIter (n₁ k) π ℓ α :=
        calc (1 : ℝ)
            = ∑ β : 𝒜, (rauzyTowerHeightIter π ℓ (n₁ k) β : ℝ) *
                rauzyVeechLenIter (n₁ k) π ℓ β := by
              rw [sum_rauzyTowerHeightIter_mul_lenIter hπ_irred (by omega) hind (n₁ k), hℓ_sum]
          _ ≤ ∑ _β : 𝒜, (ρ * (q₁ k : ℝ)) * (3 * rauzyVeechLenIter (n₁ k) π ℓ α) :=
              Finset.sum_le_sum fun β _ ↦ mul_le_mul (hrat β)
                (h3 α β).le (hv.nonneg β) (by positivity)
          _ = 3 * (Fintype.card 𝒜 : ℝ) * ρ * (q₁ k : ℝ) * rauzyVeechLenIter (n₁ k) π ℓ α := by
              rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
      have hfrac : (1 / 100 : ℝ) ≤ hiFrac - loFrac := by
        dsimp [hiFrac, loFrac]; split_ifs <;> norm_num
      have hd_pos : (0 : ℝ) < (Fintype.card 𝒜 : ℝ) := by
        exact_mod_cast (show 0 < Fintype.card 𝒜 by omega)
      rw [hΞ_vol k, div_le_iff₀ (by positivity)]
      have hqα_nn : 0 ≤ (q₁ k : ℝ) * rauzyVeechLenIter (n₁ k) π ℓ α :=
        mul_nonneg (Nat.cast_nonneg _) (hv.nonneg α)
      nlinarith
    · have hle : unitIntervalMeasure (Ξ_U k) ≤ 1 := by
        simpa [measure_univ] using measure_mono (μ := unitIntervalMeasure) (subset_univ (Ξ_U k))
      exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hle)
  have hh₁_tend : Tendsto h₁ atTop atTop := by
    rw [tendsto_atTop_atTop]; intro M
    have hd_pos : (0 : ℝ) < (Fintype.card 𝒜 : ℝ) := by
      exact_mod_cast (show 0 < Fintype.card 𝒜 by omega)
    set c := 1 / (300 * (Fintype.card 𝒜 : ℝ) * ρ)
    obtain ⟨N, hN⟩ :=
      eventually_atTop.mp ((tendsto_order.mp hL₁_tend).2 (c / ((M : ℝ) + 1)) (by positivity))
    refine ⟨N, fun k hk ↦ ?_⟩
    have hv := hind.isPosLengthVec hπ_irred (by omega) (n₁ k)
    have hlow := (hμΞ_bounds k).1; rw [hΞ_vol k] at hlow
    have hfrac_le : hiFrac - loFrac ≤ 1 := by dsimp [hiFrac, loFrac]; split_ifs <;> norm_num
    have hα_le : rauzyVeechLenIter (n₁ k) π ℓ α ≤
        ietTotalLength (rauzyVeechLenIter (n₁ k) π ℓ) := by
      rw [ietTotalLength_apply]
      exact Finset.single_le_sum (f := rauzyVeechLenIter (n₁ k) π ℓ)
        (fun _ _ ↦ hv.nonneg _) (Finset.mem_univ α)
    have hq_le_h : (q₁ k : ℝ) ≤ (h₁ k : ℝ) := by
      exact_mod_cast minTowerHeight_le_evenRigidityTime π ℓ (n₁ k) α
    have hq_frac : (q₁ k : ℝ) * (hiFrac - loFrac) ≤ (h₁ k : ℝ) := by
      have := mul_le_mul_of_nonneg_left hfrac_le (Nat.cast_nonneg (α := ℝ) (q₁ k))
      linarith
    have hprod : c ≤ (h₁ k : ℝ) * ietTotalLength (rauzyVeechLenIter (n₁ k) π ℓ) :=
      hlow.trans (mul_le_mul hq_frac hα_le (hv.nonneg α) (Nat.cast_nonneg _))
    have hgt : (M : ℝ) < (h₁ k : ℝ) := by_contra fun hle ↦ by
      push Not at hle
      have h1 := mul_lt_mul'' (by linarith : (h₁ k : ℝ) < (M : ℝ) + 1) (hN k hk)
        (Nat.cast_nonneg _) hv.ietTotalLength_pos.le
      rw [mul_div_cancel₀ _ (by positivity)] at h1; linarith
    exact_mod_cast hgt.le
  -- Extract subsequence making h strictly increasing and μ(Ξ) convergent to δ > 0
  obtain ⟨ψ, hψ_mono, hh_mono⟩ := exists_strictMono_comp_of_tendsto_atTop hh₁_tend
  obtain ⟨δ, hδ_mem, η, hη_mono, hδ_tend⟩ := isCompact_Icc.tendsto_subseq
    (x := fun k ↦ unitIntervalMeasure.real (Ξ_U (ψ k))) fun k ↦ hμΞ_bounds (ψ k)
  set φ : ℕ → ℕ := ψ ∘ η
  have hφ_mono : StrictMono φ := hψ_mono.comp hη_mono
  have hδ_pos : 0 < δ := lt_of_lt_of_le (by
    have : (0 : ℝ) < (Fintype.card 𝒜 : ℝ) := by exact_mod_cast (show 0 < Fintype.card 𝒜 by omega)
    positivity) hδ_mem.1
  have hL_sub : Tendsto (fun k ↦ ietTotalLength (rauzyVeechLenIter (n₁ (φ k)) π ℓ)) atTop (𝓝 0) :=
    hL₁_tend.comp hφ_mono.tendsto_atTop
  have hrig : IsPartialRigiditySeq (eU : Ico (0 : ℝ) 1 → Ico (0 : ℝ) 1) unitIntervalMeasure
      δ (h₁ ∘ φ) (Ξ_U ∘ φ) := by
    rw [heU_eq, isPartialRigiditySeq_iff]
    refine ⟨hδ_pos, hh_mono.comp hη_mono, fun k ↦ hΞ_meas (φ k), hδ_tend, ?_, ?_⟩
    · refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun k ↦ ?_)
        (by simpa using hL_sub.const_mul 2)
      set m := φ k
      have hv := hind.isPosLengthVec hπ_irred (by omega) (n₁ m)
      have hdiff_nn : 0 ≤ (hiFrac - loFrac) * rauzyVeechLenIter (n₁ m) π ℓ α := by
        dsimp [hiFrac, loFrac]; split_ifs <;> linarith [hv.pos α]
      have hB_r : unitIntervalMeasure.real (B_U m) =
          (hiFrac - loFrac) * rauzyVeechLenIter (n₁ m) π ℓ α := by
        rw [Measure.real, hB_vol m, ENNReal.toReal_ofReal hdiff_nn]
      have hpre_r : unitIntervalMeasure.real (TU^[q₁ m] ⁻¹' B_U m) =
          unitIntervalMeasure.real (B_U m) := by
        rw [Measure.real, Measure.real,
          (hmp_U.iterate (q₁ m)).measure_preimage (hB_meas m).nullMeasurableSet]
      have hfrac_le : hiFrac - loFrac ≤ 1 := by dsimp [hiFrac, loFrac]; split_ifs <;> norm_num
      have hα_le : rauzyVeechLenIter (n₁ m) π ℓ α ≤
          ietTotalLength (rauzyVeechLenIter (n₁ m) π ℓ) := by
        rw [ietTotalLength_apply]
        exact Finset.single_le_sum (f := rauzyVeechLenIter (n₁ m) π ℓ)
          (fun _ _ ↦ hv.nonneg _) (Finset.mem_univ α)
      calc unitIntervalMeasure.real (symmDiff (Ξ_U m) (TU ⁻¹' Ξ_U m))
          ≤ unitIntervalMeasure.real (B_U m ∪ TU^[q₁ m] ⁻¹' B_U m) :=
            measureReal_mono (symmDiff_rokhlinTower_subset TU (B_U m) (q₁ m))
        _ ≤ unitIntervalMeasure.real (B_U m) + unitIntervalMeasure.real (TU^[q₁ m] ⁻¹' B_U m) :=
            measureReal_union_le _ _
        _ ≤ 2 * ietTotalLength (rauzyVeechLenIter (n₁ m) π ℓ) := by
            rw [hpre_r, hB_r]; nlinarith [hv.pos α]
    · intro ε hε
      filter_upwards [(tendsto_order.mp hL_sub).2 ε hε] with k hk x hx
      simp only [comp_apply, Ξ_U, mem_iUnion, Finset.mem_range] at hx
      obtain ⟨i, hi, z, hz, hxz⟩ := hx
      rw [coe_unitIETMap_iterate] at hxz
      have hx_eq : x.1 = (ietRealPerm π hℓ0 ^ (-(i : ℤ))) ((ietMap π ℓ)^[j₁ (φ k)] z) := by
        rw [hxz, ← ietRealPerm_zpow_natCast π hℓ0 i, ← Equiv.Perm.mul_apply, ← zpow_add,
          neg_add_cancel, zpow_zero, Equiv.Perm.coe_one, id_eq]
      obtain ⟨_, hj, hmem_sub, hp_it, _⟩ := (hhalf_α (φ k)).choose_spec
      have hdist := (claimB4_birkhoffSum_sub_half_even hπ hd_even hd4 hℓ_sum hind
        (hn_perm (φ₁ (φ k))) (hn_simplex (φ₁ (φ k))) hj hmem_sub hp_it (hmem_set₁ (φ k))
        hi (hB₀_sub (φ k) hz)).2
      rw [Subtype.dist_eq, Real.dist_eq, coe_unitIETMap_iterate, hx_eq]
      exact hdist.trans hk
  have hbirk : ∀ᶠ k in atTop, ∀ x ∈ (Ξ_U ∘ φ) k,
      birkhoffSum (eU : Ico (0 : ℝ) 1 → Ico (0 : ℝ) 1) antisymCocycleUnit
        ((h₁ ∘ φ) k) x = (-1 : ℤ) := by
    refine Filter.Eventually.of_forall fun k x hx ↦ ?_
    simp only [comp_apply, Ξ_U, mem_iUnion, Finset.mem_range] at hx
    obtain ⟨i, hi, z, hz, hxz⟩ := hx
    rw [coe_unitIETMap_iterate] at hxz
    have hx_eq : x.1 = (ietRealPerm π hℓ0 ^ (-(i : ℤ))) ((ietMap π ℓ)^[j₁ (φ k)] z) := by
      rw [hxz, ← ietRealPerm_zpow_natCast π hℓ0 i, ← Equiv.Perm.mul_apply, ← zpow_add,
        neg_add_cancel, zpow_zero, Equiv.Perm.coe_one, id_eq]
    obtain ⟨_, hj, hmem_sub, hp_it, _⟩ := (hhalf_α (φ k)).choose_spec
    have hsub := (claimB4_birkhoffSum_sub_half_even hπ hd_even hd4 hℓ_sum hind
      (hn_perm (φ₁ (φ k))) (hn_simplex (φ₁ (φ k))) hj hmem_sub hp_it (hmem_set₁ (φ k))
      hi (hB₀_sub (φ k) hz)).1
    have hzero := birkhoffSum_antisymCocycle_evenRigidityTime_half_eq_zero hπ hd_even hd4 hℓ_sum
      hind havoid (hn_perm (φ₁ (φ k))) (hn_simplex (φ₁ (φ k))) hj hmem_sub hp_it (hmem_set₁ (φ k))
    have hTjz_mem : (ietMap π ℓ)^[j₁ (φ k)] z ∈ Ioo (1 / 2 : ℝ) 1 := by
      have hv := hind.isPosLengthVec hπ_irred (by omega) (n₁ (φ k))
      have hp_lt_z : rauzyProj π ℓ (n₁ (φ k)) (1 / 2) < z := by
        by_cases hns : isNS
        · have hcl := claimB2_half_close_to_center hπ hd_even hd4 hind (hn_perm (φ₁ (φ k)))
            (hn_simplex (φ₁ (φ k))) hmem_sub (hmem_set₁ (φ k))
          rw [rvCenter_def, hn_perm (φ₁ (φ k)), abs_lt] at hcl
          dsimp only [B₀, loFrac, n₁] at hz ⊢
          rw [ite_eq_left_iff.mpr fun h ↦ absurd hns h] at hz
          linarith [hcl.2, hz.1, hv.pos α]
        · have hspec : (π.top α : ℕ) = 0 ∨ (π.top α : ℕ) = 1 ∨
              (π.top α : ℕ) = Fintype.card 𝒜 - 1 := by
            have := (π.top α).isLt; dsimp only [isNS] at hns; omega
          have heq := claimB2_eq_center_of_special hπ hd_even hd4 hind (hn_perm (φ₁ (φ k)))
            (hn_simplex (φ₁ (φ k))) hspec hmem_sub (hmem_set₁ (φ k))
          rw [rvCenter_def, hn_perm (φ₁ (φ k))] at heq
          dsimp only [B₀, loFrac, n₁] at hz ⊢
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h hns] at hz
          linarith [hz.1, hv.pos α]
      obtain ⟨δ', hδ', _, hb1⟩ := floor_open_image_eq hπ_irred (by omega) hℓ_sum hind
        (hn_perm (φ₁ (φ k))) hj
      have hz_Ioo : z ∈ Ioo (ietTopLeft π (rauzyVeechLenIter (n₁ (φ k)) π ℓ) α)
          (ietTopRight π (rauzyVeechLenIter (n₁ (φ k)) π ℓ) α) := by
        rw [mem_Ioo, ietTopRight_eq_add,
          show ietTopLeft π (rauzyVeechLenIter (n₁ (φ k)) π ℓ) α =
            ietCenter π (rauzyVeechLenIter (n₁ (φ k)) π ℓ) α -
              rauzyVeechLenIter (n₁ (φ k)) π ℓ α / 2 by
            rw [ietCenter_eq_left_add_half]; ring]
        dsimp only [B₀, loFrac, hiFrac] at hz
        split_ifs at hz <;> exact ⟨by linarith [hz.1, hv.pos α], by linarith [hz.2, hv.pos α]⟩
      dsimp only [n₁] at hz_Ioo hp_lt_z
      rw [hδ' z (Ioo_subset_Ico_self hz_Ioo)]
      have hhalf_eq : rauzyProj π ℓ (n (φ₁ (φ k))) (1 / 2) + δ' = 1 / 2 := by
        rw [← hδ' _ hmem_sub, hp_it]
      exact ⟨by linarith, by linarith [hz_Ioo.2]⟩
    have hf_val : antisymCocycle ((ietMap π ℓ)^[i] x.1) = -1 := by
      rw [← hxz]; exact antisymCocycle_of_mem_right hTjz_mem
    rw [heU_eq, funext antisymCocycleUnit_apply, birkhoffSum_unitIETMap]
    dsimp only [comp_apply, h₁, n₁] at hsub hzero ⊢; rw [← hx_eq] at hsub; omega
  have _ : Measure.InnerRegularCompactLTTop unitIntervalMeasure := by
    rw [unitIntervalMeasure_def]
    exact Measure.InnerRegularCompactLTTop.comap_subtype_coe measurableSet_Ico
  have herg_eU : Ergodic (eU : Ico (0 : ℝ) 1 → Ico (0 : ℝ) 1) unitIntervalMeasure := by
    rwa [heU_eq]
  have hess := (mem_essentialValues_int_of_isPartialRigiditySeq (e := eU) herg_eU hrig hbirk).2
  have hskew := ergodic_skewProduct_int_of_mem_essentialValues (e := eU) herg_eU
    measurable_antisymCocycleUnit (Or.inr hess)
  rwa [heU_eq] at hskew

end ErgodicityCaseBEven

end Papers.arxiv_2304_01868
