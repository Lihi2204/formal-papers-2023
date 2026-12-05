module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jingzhou Sun, Lehan Wang, Zhaojun Nan,
   Yuxuan Sun, Sheng Zhou, Zhisheng Niu, "Optimizing Task-Specific Timeliness With Edge-Assisted
   Scheduling for Status Update", arXiv:2310.18895 (v1), https://arxiv.org/abs/2310.18895.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_18895.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.Order.LiminfLimsup
import Mathlib.Data.List.Sort

/-! # Max-Weight Scheduling Policy, Optimality, and Energy Stability

Formalization of Section III (`3-Policy.tex`) and Appendix D (`Appendix.tex`) of
Sun et al., `arXiv:2310.18895v1`:
1. Algorithm 1 (`Alg-0`): `maxWeightSchedule` and its feasibility properties
   (`maxWeightSchedule_binary`, `maxWeightSchedule_channel_bound`).
2. `Theorem \ref{thm-MW}` (`theorem_thm_MW`): linear weight maximization over all valid
   non-preemptive slot decisions respecting the channel capacity `m`.
3. Monotonicity of KKT priority functions (`priorityLocal_mono`, `priorityEdge_mono`).
4. `Theorem \ref{thm_4}` (`virtualQueue_bounded_under_maxWeight`, `theorem_thm_4_samplePath`,
   `theorem_thm_4_expectation`): uniform boundedness of the energy virtual queue under bounded
   latencies and asymptotic time-averaged energy feasibility.

## Main declarations

* `Papers.«arxiv-2310.18895».maxWeightSchedule`: Max-Weight scheduling rule (`Alg-0`).
* `Papers.«arxiv-2310.18895».linearWeightSum`: slot linear drift-plus-penalty weight sum.
* `Papers.«arxiv-2310.18895».theorem_thm_MW`: optimality of `maxWeightSchedule`.
* `Papers.«arxiv-2310.18895».priorityLocal_mono`, `priorityEdge_mono`: monotonicity of priority
  functions.
* `Papers.«arxiv-2310.18895».virtualQueue_bounded_under_maxWeight`: deterministic virtual-queue
  upper bound.
* `Papers.«arxiv-2310.18895».theorem_thm_4_samplePath`, `theorem_thm_4_expectation`: sample-path
  and expected time-averaged energy constraint (`Theorem \ref{thm_4}`).

## Source correspondence

* `3-Policy.tex` (`\label{Alg-0}`, `\label{thm-MW}`, `\label{eq-weight}`, `\label{thm_4}`).
* `Appendix.tex` (`\label{app-2}`): proof of `Theorem \ref{thm-MW}`.
-/

namespace Papers.arxiv_2310_18895

open scoped BigOperators

public section
noncomputable section

/-! ### Algorithm 1 (`Alg-0`): Max-Weight Scheduling -/

/-- Recursive scan over the sorted eligible offloading list `L` with remaining channel budget
`rem`, assigning offloading (`u_t = 1`) while `0 < rem` and `0 ≤ I n`, and otherwise falling
back to local computing (`u_l = 1`) for devices in `C_l`. -/
private def maxWeightEdgeScan {ι : Type*} [DecidableEq ι] (I : ι → ℝ) (C_l : Finset ι) :
    List ι → ℕ → (ι → ℕ) × (ι → ℕ)
  | [], _ => (fun _ ↦ 0, fun _ ↦ 0)
  | n :: rest, rem =>
    if 0 < rem ∧ 0 ≤ I n then
      let res := maxWeightEdgeScan I C_l rest (rem - 1)
      (res.1, Function.update res.2 n 1)
    else if n ∈ C_l then
      let res := maxWeightEdgeScan I C_l rest rem
      (Function.update res.1 n 1, res.2)
    else
      maxWeightEdgeScan I C_l rest rem

private theorem maxWeightEdgeScan_not_mem {ι : Type*} [DecidableEq ι] (I : ι → ℝ)
    (C_l : Finset ι) :
    ∀ (L : List ι) (rem : ℕ) {x : ι}, x ∉ L →
      (maxWeightEdgeScan I C_l L rem).1 x = 0 ∧
        (maxWeightEdgeScan I C_l L rem).2 x = 0
  | [], _, _, _ => ⟨rfl, rfl⟩
  | n :: rest, rem, x, hx => by
    simp only [List.mem_cons, not_or] at hx
    rcases hx with ⟨hxne, hrest⟩
    have ih1 := maxWeightEdgeScan_not_mem I C_l rest (rem - 1) hrest
    have ih2 := maxWeightEdgeScan_not_mem I C_l rest rem hrest
    dsimp only [maxWeightEdgeScan]
    split_ifs with h1 h2
    · exact ⟨ih1.1, by simp [Function.update, hxne, ih1.2]⟩
    · exact ⟨by simp [Function.update, hxne, ih2.1], ih2.2⟩
    · exact ih2

private theorem maxWeightEdgeScan_spec {ι : Type*} [DecidableEq ι] (I : ι → ℝ) (C_l : Finset ι) :
    ∀ (L : List ι) (rem : ℕ), L.Nodup →
      ∀ x ∈ L,
        (maxWeightEdgeScan I C_l L rem).1 x ≤ 1 ∧
        (maxWeightEdgeScan I C_l L rem).2 x ≤ 1 ∧
        (maxWeightEdgeScan I C_l L rem).1 x + (maxWeightEdgeScan I C_l L rem).2 x ≤ 1 ∧
        ((maxWeightEdgeScan I C_l L rem).2 x = 1 → 0 ≤ I x) ∧
        ((maxWeightEdgeScan I C_l L rem).1 x = 1 →
          x ∈ C_l ∧ (maxWeightEdgeScan I C_l L rem).2 x = 0) ∧
        (x ∈ C_l →
          (maxWeightEdgeScan I C_l L rem).1 x + (maxWeightEdgeScan I C_l L rem).2 x = 1)
  | [], _, _, _, hx => by simp at hx
  | n :: rest, rem, hnodup, x, hx => by
    rw [List.nodup_cons] at hnodup
    rcases hnodup with ⟨hn_not_mem, hrest_nodup⟩
    rw [List.mem_cons] at hx
    rcases hx with rfl | hx_rest
    · have hnot1 := maxWeightEdgeScan_not_mem I C_l rest (rem - 1) hn_not_mem
      have hnot2 := maxWeightEdgeScan_not_mem I C_l rest rem hn_not_mem
      dsimp only [maxWeightEdgeScan]
      split_ifs with h1 h2
      · refine ⟨by simp [hnot1.1], by simp, by simp [hnot1.1],
          fun _ ↦ h1.2, fun h ↦ by simp [hnot1.1] at h, fun _ ↦ by simp [hnot1.1]⟩
      · refine ⟨by simp, by simp [hnot2.2], by simp [hnot2.2],
          fun h ↦ by simp [hnot2.2] at h, fun _ ↦ ⟨h2, by simp [hnot2.2]⟩,
          fun _ ↦ by simp [hnot2.2]⟩
      · refine ⟨by simp [hnot2.1], by simp [hnot2.2], by simp [hnot2.1, hnot2.2],
          fun h ↦ by simp [hnot2.2] at h, fun h ↦ by simp [hnot2.1] at h,
          fun hxcl ↦ absurd hxcl h2⟩
    · have hxne : x ≠ n := fun h ↦ hn_not_mem (h ▸ hx_rest)
      have ih1 := maxWeightEdgeScan_spec I C_l rest (rem - 1) hrest_nodup x hx_rest
      have ih2 := maxWeightEdgeScan_spec I C_l rest rem hrest_nodup x hx_rest
      dsimp only [maxWeightEdgeScan]
      split_ifs with h1 h2
      · simpa [Function.update, hxne] using ih1
      · simpa [Function.update, hxne] using ih2
      · exact ih2

private theorem maxWeightEdgeScan_sum_le {ι : Type*} [DecidableEq ι]
    (I : ι → ℝ) (C_l : Finset ι) :
    ∀ (L : List ι) (rem : ℕ), L.Nodup →
      ∑ x ∈ L.toFinset, (maxWeightEdgeScan I C_l L rem).2 x ≤ rem
  | [], _, _ => by simp
  | n :: rest, rem, hnodup => by
    rw [List.nodup_cons] at hnodup
    rcases hnodup with ⟨hn_not_mem, hrest_nodup⟩
    have hn_fs : n ∉ rest.toFinset := by simpa [List.mem_toFinset] using hn_not_mem
    have hto : (n :: rest).toFinset = insert n rest.toFinset := by
      ext x
      simp
    rw [hto, Finset.sum_insert hn_fs]
    have ih1 := maxWeightEdgeScan_sum_le I C_l rest (rem - 1) hrest_nodup
    have ih2 := maxWeightEdgeScan_sum_le I C_l rest rem hrest_nodup
    dsimp only [maxWeightEdgeScan]
    split_ifs with h1 h2
    · have hcongr :
          ∑ x ∈ rest.toFinset, Function.update (maxWeightEdgeScan I C_l rest (rem - 1)).2 n 1 x =
            ∑ x ∈ rest.toFinset, (maxWeightEdgeScan I C_l rest (rem - 1)).2 x := by
        refine Finset.sum_congr rfl fun x hx ↦ ?_
        have hxne : x ≠ n := fun h ↦ hn_fs (h ▸ hx)
        simp [Function.update, hxne]
      dsimp only
      rw [Function.update_self, hcongr]
      omega
    · have hnot := (maxWeightEdgeScan_not_mem I C_l rest rem hn_not_mem).2
      rw [hnot, zero_add]
      exact ih2
    · have hnot := (maxWeightEdgeScan_not_mem I C_l rest rem hn_not_mem).2
      rw [hnot, zero_add]
      exact ih2

private theorem maxWeightEdgeScan_dichotomy {ι : Type*} [DecidableEq ι]
    (I : ι → ℝ) (C_l : Finset ι) :
    ∀ (L : List ι) (rem : ℕ), L.Nodup →
      ∑ x ∈ L.toFinset, (maxWeightEdgeScan I C_l L rem).2 x = rem ∨
        ∀ x ∈ L, 0 ≤ I x → (maxWeightEdgeScan I C_l L rem).2 x = 1
  | [], rem, _ => by
    rcases Nat.eq_zero_or_pos rem with rfl | _
    · left; simp
    · right; intro x hx; simp at hx
  | n :: rest, rem, hnodup => by
    rw [List.nodup_cons] at hnodup
    rcases hnodup with ⟨hn_not_mem, hrest_nodup⟩
    have hn_fs : n ∉ rest.toFinset := by simpa [List.mem_toFinset] using hn_not_mem
    have hto : (n :: rest).toFinset = insert n rest.toFinset := by
      ext x
      simp
    by_cases h1 : 0 < rem ∧ 0 ≤ I n
    · have hcongr :
          ∑ x ∈ rest.toFinset, Function.update (maxWeightEdgeScan I C_l rest (rem - 1)).2 n 1 x =
            ∑ x ∈ rest.toFinset, (maxWeightEdgeScan I C_l rest (rem - 1)).2 x := by
        refine Finset.sum_congr rfl fun x hx ↦ ?_
        have hxne : x ≠ n := fun h ↦ hn_fs (h ▸ hx)
        simp [Function.update, hxne]
      have hsnd : (maxWeightEdgeScan I C_l (n :: rest) rem).2 =
          Function.update (maxWeightEdgeScan I C_l rest (rem - 1)).2 n 1 := by
        dsimp only [maxWeightEdgeScan]
        rw [ite_eq_left_iff.mpr fun h ↦ absurd h1 h]
      rcases maxWeightEdgeScan_dichotomy I C_l rest (rem - 1) hrest_nodup with hsum | hall
      · left
        rw [hsnd, hto, Finset.sum_insert hn_fs, Function.update_self, hcongr, hsum]
        omega
      · right
        intro x hx hxI
        rw [hsnd]
        rw [List.mem_cons] at hx
        rcases hx with rfl | hx_rest
        · simp
        · have hxne : x ≠ n := fun h ↦ hn_not_mem (h ▸ hx_rest)
          simp [Function.update, hxne, hall x hx_rest hxI]
    · have hsnd : (maxWeightEdgeScan I C_l (n :: rest) rem).2 =
          (maxWeightEdgeScan I C_l rest rem).2 := by
        dsimp only [maxWeightEdgeScan]
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h h1]
        split_ifs <;> rfl
      rcases Nat.eq_zero_or_pos rem with rfl | hrem
      · left
        have hle := maxWeightEdgeScan_sum_le I C_l (n :: rest) 0
          (List.nodup_cons.2 ⟨hn_not_mem, hrest_nodup⟩)
        exact Nat.eq_zero_of_le_zero hle
      · have hI : I n < 0 := lt_of_not_ge fun hIn ↦ h1 ⟨hrem, hIn⟩
        rcases maxWeightEdgeScan_dichotomy I C_l rest rem hrest_nodup with hsum | hall
        · left
          have hnot := (maxWeightEdgeScan_not_mem I C_l rest rem hn_not_mem).2
          rw [hsnd, hto, Finset.sum_insert hn_fs, hnot, zero_add, ← hsnd]
          rw [hsnd]
          exact hsum
        · right
          intro x hx hxI
          rw [hsnd]
          rw [List.mem_cons] at hx
          rcases hx with rfl | hx_rest
          · exact absurd hxI (not_le.2 hI)
          · exact hall x hx_rest hxI

private theorem maxWeightEdgeScan_sorted_mono {ι : Type*} [DecidableEq ι]
    (I : ι → ℝ) (C_l : Finset ι) :
    ∀ (L : List ι) (rem : ℕ), L.Nodup → L.Pairwise (fun a b ↦ I b ≤ I a) →
      ∀ x ∈ L, ∀ y ∈ L,
        (maxWeightEdgeScan I C_l L rem).2 x = 1 →
        (maxWeightEdgeScan I C_l L rem).2 y = 0 →
        0 ≤ I y →
        I y ≤ I x
  | [], _, _, _, _, hx, _, _, _, _, _ => by simp at hx
  | n :: rest, rem, hnodup, hpw, x, hx, y, hy, hux, huy, hyI => by
    rw [List.nodup_cons] at hnodup
    rcases hnodup with ⟨hn_not_mem, hrest_nodup⟩
    rw [List.pairwise_cons] at hpw
    rcases hpw with ⟨hn_pw, hrest_pw⟩
    dsimp only [maxWeightEdgeScan] at hux huy ⊢
    split_ifs at hux huy with h1 h2
    · rw [List.mem_cons] at hx hy
      rcases hx with rfl | hx_rest <;> rcases hy with rfl | hy_rest
      · simp at huy
      · exact hn_pw y hy_rest
      · simp at huy
      · have hxne : x ≠ n := fun h ↦ hn_not_mem (h ▸ hx_rest)
        have hyne : y ≠ n := fun h ↦ hn_not_mem (h ▸ hy_rest)
        simp only [Function.update, hxne] at hux
        simp only [Function.update, hyne] at huy
        exact maxWeightEdgeScan_sorted_mono I C_l rest (rem - 1) hrest_nodup hrest_pw
          x hx_rest y hy_rest hux huy hyI
    · dsimp only at hux huy
      rcases Nat.eq_zero_or_pos rem with rfl | hrem
      · have hle := maxWeightEdgeScan_sum_le I C_l rest 0 hrest_nodup
        have hzero : ∀ z ∈ rest.toFinset, (maxWeightEdgeScan I C_l rest 0).2 z = 0 := by
          intro z hz
          exact Nat.eq_zero_of_le_zero
            ((Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hz).trans hle)
        rw [List.mem_cons] at hx
        rcases hx with rfl | hx_rest
        · have hnot := (maxWeightEdgeScan_not_mem I C_l rest 0 hn_not_mem).2
          omega
        · have hz := hzero x (by simpa [List.mem_toFinset] using hx_rest)
          omega
      · have hIn : I n < 0 := lt_of_not_ge fun hle ↦ h1 ⟨hrem, hle⟩
        rw [List.mem_cons] at hx hy
        rcases hx with rfl | hx_rest
        · have hnot := (maxWeightEdgeScan_not_mem I C_l rest rem hn_not_mem).2
          omega
        · rcases hy with rfl | hy_rest
          · exact absurd hyI (not_le.2 hIn)
          · exact maxWeightEdgeScan_sorted_mono I C_l rest rem hrest_nodup hrest_pw
              x hx_rest y hy_rest hux huy hyI
    · rcases Nat.eq_zero_or_pos rem with rfl | hrem
      · have hle := maxWeightEdgeScan_sum_le I C_l rest 0 hrest_nodup
        have hzero : ∀ z ∈ rest.toFinset, (maxWeightEdgeScan I C_l rest 0).2 z = 0 := by
          intro z hz
          exact Nat.eq_zero_of_le_zero
            ((Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hz).trans hle)
        rw [List.mem_cons] at hx
        rcases hx with rfl | hx_rest
        · have hnot := (maxWeightEdgeScan_not_mem I C_l rest 0 hn_not_mem).2
          omega
        · have hz := hzero x (by simpa [List.mem_toFinset] using hx_rest)
          omega
      · have hIn : I n < 0 := lt_of_not_ge fun hle ↦ h1 ⟨hrem, hle⟩
        rw [List.mem_cons] at hx hy
        rcases hx with rfl | hx_rest
        · have hnot := (maxWeightEdgeScan_not_mem I C_l rest rem hn_not_mem).2
          omega
        · rcases hy with rfl | hy_rest
          · exact absurd hyI (not_le.2 hIn)
          · exact maxWeightEdgeScan_sorted_mono I C_l rest rem hrest_nodup hrest_pw
              x hx_rest y hy_rest hux huy hyI

/-- Max-Weight scheduling decision `(u_l, u_t)` for idle devices `idle`, local weights `w_l`,
edge offloading weights `w_t`, and available channel budget `m`. -/
def maxWeightSchedule {ι : Type*} [DecidableEq ι] (idle : Finset ι) (w_l w_t : ι → ℝ)
    (m : ℕ) : (ι → ℕ) × (ι → ℕ) :=
  let C_l := eligibleLocal idle w_l
  let C_t := eligibleEdge idle w_t
  let I : ι → ℝ := fun n ↦ maxWeightIndex (w_l n) (w_t n)
  let sorted := C_t.toList.mergeSort (fun a b ↦ decide (I b ≤ I a))
  let res := maxWeightEdgeScan I C_l sorted m
  (fun n ↦ if n ∈ C_l \ C_t then 1 else res.1 n, res.2)

private theorem sortedEdge_nodup {ι : Type*} (idle : Finset ι) (w_l w_t : ι → ℝ) :
    ((eligibleEdge idle w_t).toList.mergeSort
      (fun a b ↦ decide (maxWeightIndex (w_l b) (w_t b) ≤ maxWeightIndex (w_l a) (w_t a)))).Nodup :=
  (List.mergeSort_perm _ _).nodup_iff.2 (Finset.nodup_toList _)

private theorem sortedEdge_mem_iff {ι : Type*} {idle : Finset ι} {w_l w_t : ι → ℝ} {n : ι} :
    n ∈ (eligibleEdge idle w_t).toList.mergeSort
      (fun a b ↦ decide (maxWeightIndex (w_l b) (w_t b) ≤ maxWeightIndex (w_l a) (w_t a))) ↔
      n ∈ eligibleEdge idle w_t := by
  rw [(List.mergeSort_perm _ _).mem_iff, Finset.mem_toList]

private theorem sortedEdge_pairwise {ι : Type*} (idle : Finset ι) (w_l w_t : ι → ℝ) :
    ((eligibleEdge idle w_t).toList.mergeSort
      (fun a b ↦ decide (maxWeightIndex (w_l b) (w_t b) ≤ maxWeightIndex (w_l a) (w_t a)))).Pairwise
      (fun a b ↦ maxWeightIndex (w_l b) (w_t b) ≤ maxWeightIndex (w_l a) (w_t a)) := by
  let I : ι → ℝ := fun n ↦ maxWeightIndex (w_l n) (w_t n)
  have hpw := List.pairwise_mergeSort
    (le := fun a b ↦ decide (I b ≤ I a))
    (fun a b c hab hbc ↦ by
      simp only [decide_eq_true_eq] at hab hbc ⊢
      exact hbc.trans hab)
    (fun a b ↦ by
      simp only [Bool.or_eq_true, decide_eq_true_eq]
      exact le_total (I b) (I a))
    (eligibleEdge idle w_t).toList
  exact hpw.imp fun h ↦ by simpa only [decide_eq_true_eq] using h

/-- Non-idle devices receive zero scheduling indicators under `maxWeightSchedule`. -/
theorem maxWeightSchedule_not_mem {ι : Type*} [DecidableEq ι] (idle : Finset ι)
    (w_l w_t : ι → ℝ) (m : ℕ) {n : ι} (hn : n ∉ idle) :
    (maxWeightSchedule idle w_l w_t m).1 n = 0 ∧
      (maxWeightSchedule idle w_l w_t m).2 n = 0 := by
  dsimp only [maxWeightSchedule]
  have hn_l : n ∉ eligibleLocal idle w_l := fun h ↦ hn (mem_eligibleLocal_iff.1 h).1
  have hn_t : n ∉ eligibleEdge idle w_t := fun h ↦ hn (mem_eligibleEdge_iff.1 h).1
  have hn_sorted : n ∉ (eligibleEdge idle w_t).toList.mergeSort
      (fun a b ↦ decide (maxWeightIndex (w_l b) (w_t b) ≤ maxWeightIndex (w_l a) (w_t a))) := by
    rw [sortedEdge_mem_iff]
    exact hn_t
  have hnot := maxWeightEdgeScan_not_mem
    (fun k ↦ maxWeightIndex (w_l k) (w_t k)) (eligibleLocal idle w_l) _ m hn_sorted
  have hn_sdiff : n ∉ eligibleLocal idle w_l \ eligibleEdge idle w_t :=
    fun h ↦ hn_l (Finset.mem_sdiff.1 h).1
  simp [hn_sdiff, hnot.1, hnot.2]

/-- Binary and mutual-exclusivity feasibility of `maxWeightSchedule`. -/
theorem maxWeightSchedule_binary {ι : Type*} [DecidableEq ι] (idle : Finset ι)
    (w_l w_t : ι → ℝ) (m : ℕ) (n : ι) :
    (maxWeightSchedule idle w_l w_t m).1 n ≤ 1 ∧
      (maxWeightSchedule idle w_l w_t m).2 n ≤ 1 ∧
      (maxWeightSchedule idle w_l w_t m).1 n +
        (maxWeightSchedule idle w_l w_t m).2 n ≤ 1 := by
  dsimp only [maxWeightSchedule]
  by_cases hmem : n ∈ eligibleEdge idle w_t
  · have h_sorted : n ∈ (eligibleEdge idle w_t).toList.mergeSort
        (fun a b ↦ decide (maxWeightIndex (w_l b) (w_t b) ≤ maxWeightIndex (w_l a) (w_t a))) :=
      sortedEdge_mem_iff.2 hmem
    have hspec := maxWeightEdgeScan_spec (fun k ↦ maxWeightIndex (w_l k) (w_t k))
      (eligibleLocal idle w_l) _ m (sortedEdge_nodup idle w_l w_t) n h_sorted
    have hn_sdiff : n ∉ eligibleLocal idle w_l \ eligibleEdge idle w_t :=
      fun h ↦ (Finset.mem_sdiff.1 h).2 hmem
    simp [hn_sdiff, hspec.1, hspec.2.1, hspec.2.2.1]
  · have hn_sorted : n ∉ (eligibleEdge idle w_t).toList.mergeSort
        (fun a b ↦ decide (maxWeightIndex (w_l b) (w_t b) ≤ maxWeightIndex (w_l a) (w_t a))) := by
      rw [sortedEdge_mem_iff]
      exact hmem
    have hnot := maxWeightEdgeScan_not_mem
      (fun k ↦ maxWeightIndex (w_l k) (w_t k)) (eligibleLocal idle w_l) _ m hn_sorted
    by_cases hl : n ∈ eligibleLocal idle w_l
    · have hsdiff : n ∈ eligibleLocal idle w_l \ eligibleEdge idle w_t :=
        Finset.mem_sdiff.2 ⟨hl, hmem⟩
      simp [hsdiff, hnot.2]
    · have hsdiff : n ∉ eligibleLocal idle w_l \ eligibleEdge idle w_t :=
        fun h ↦ hl (Finset.mem_sdiff.1 h).1
      simp [hsdiff, hnot.1, hnot.2]

/-- Channel budget feasibility of `maxWeightSchedule` over `idle`. -/
theorem maxWeightSchedule_channel_bound {ι : Type*} [DecidableEq ι] (idle : Finset ι)
    (w_l w_t : ι → ℝ) (m : ℕ) :
    ∑ n ∈ idle, (maxWeightSchedule idle w_l w_t m).2 n ≤ m := by
  dsimp only [maxWeightSchedule]
  let I : ι → ℝ := fun n ↦ maxWeightIndex (w_l n) (w_t n)
  let sorted := (eligibleEdge idle w_t).toList.mergeSort (fun a b ↦ decide (I b ≤ I a))
  have hsub : sorted.toFinset ⊆ idle := by
    intro n hn
    rw [List.mem_toFinset, sortedEdge_mem_iff, mem_eligibleEdge_iff] at hn
    exact hn.1
  have hzero : ∀ n ∈ idle, n ∉ sorted.toFinset →
      (maxWeightEdgeScan I (eligibleLocal idle w_l) sorted m).2 n = 0 := by
    intro n _ hn
    rw [List.mem_toFinset] at hn
    exact (maxWeightEdgeScan_not_mem I (eligibleLocal idle w_l) sorted m hn).2
  rw [← Finset.sum_subset hsub hzero]
  exact maxWeightEdgeScan_sum_le I (eligibleLocal idle w_l) sorted m
    (sortedEdge_nodup idle w_l w_t)

/-- Channel budget feasibility of `maxWeightSchedule` over all devices in `[Fintype ι]`. -/
theorem maxWeightSchedule_univ_channel_bound {ι : Type*} [Fintype ι] [DecidableEq ι]
    (idle : Finset ι) (w_l w_t : ι → ℝ) (m : ℕ) :
    ∑ n : ι, (maxWeightSchedule idle w_l w_t m).2 n ≤ m := by
  have hsub : idle ⊆ Finset.univ := Finset.subset_univ idle
  have hzero : ∀ n ∈ Finset.univ, n ∉ idle → (maxWeightSchedule idle w_l w_t m).2 n = 0 :=
    fun n _ hn ↦ (maxWeightSchedule_not_mem idle w_l w_t m hn).2
  rw [← Finset.sum_subset hsub hzero]
  exact maxWeightSchedule_channel_bound idle w_l w_t m

/-- Devices scheduled for local computing by `maxWeightSchedule` belong to `eligibleLocal`. -/
theorem maxWeightSchedule_local_eligible {ι : Type*} [DecidableEq ι] (idle : Finset ι)
    (w_l w_t : ι → ℝ) (m : ℕ) {n : ι}
    (hu : (maxWeightSchedule idle w_l w_t m).1 n = 1) :
    n ∈ eligibleLocal idle w_l := by
  dsimp only [maxWeightSchedule] at hu
  split_ifs at hu with hsdiff
  · exact (Finset.mem_sdiff.1 hsdiff).1
  · by_cases ht : n ∈ eligibleEdge idle w_t
    · have hspec := maxWeightEdgeScan_spec (fun k ↦ maxWeightIndex (w_l k) (w_t k))
        (eligibleLocal idle w_l) _ m (sortedEdge_nodup idle w_l w_t) n (sortedEdge_mem_iff.2 ht)
      exact (hspec.2.2.2.2.1 hu).1
    · have hn_sorted : n ∉ (eligibleEdge idle w_t).toList.mergeSort
          (fun a b ↦ decide (maxWeightIndex (w_l b) (w_t b) ≤ maxWeightIndex (w_l a) (w_t a))) :=
        fun h ↦ ht (sortedEdge_mem_iff.1 h)
      have hnot := (maxWeightEdgeScan_not_mem (fun k ↦ maxWeightIndex (w_l k) (w_t k))
        (eligibleLocal idle w_l) _ m hn_sorted).1
      omega

/-- Devices scheduled for offloading by `maxWeightSchedule` belong to `eligibleEdge`. -/
theorem maxWeightSchedule_edge_eligible {ι : Type*} [DecidableEq ι] (idle : Finset ι)
    (w_l w_t : ι → ℝ) (m : ℕ) {n : ι}
    (hu : (maxWeightSchedule idle w_l w_t m).2 n = 1) :
    n ∈ eligibleEdge idle w_t := by
  dsimp only [maxWeightSchedule] at hu
  by_contra ht
  have hn_sorted : n ∉ (eligibleEdge idle w_t).toList.mergeSort
      (fun a b ↦ decide (maxWeightIndex (w_l b) (w_t b) ≤ maxWeightIndex (w_l a) (w_t a))) :=
    fun h ↦ ht (sortedEdge_mem_iff.1 h)
  have hnot := (maxWeightEdgeScan_not_mem (fun k ↦ maxWeightIndex (w_l k) (w_t k))
    (eligibleLocal idle w_l) _ m hn_sorted).2
  omega

/-! ### Slot Linear Weight Objective and Max-Weight Optimality (`Theorem \ref{thm-MW}`) -/

/-- Slot linear weight objective maximized by the Max-Weight scheduling policy. -/
def linearWeightSum {ι : Type*} (idle : Finset ι) (w_l w_t : ι → ℝ)
    (u_l u_t : ι → ℕ) : ℝ :=
  ∑ n ∈ idle, (w_l n * (u_l n : ℝ) + w_t n * (u_t n : ℝ))

/-- Definition of `linearWeightSum`. -/
theorem linearWeightSum_def {ι : Type*} (idle : Finset ι) (w_l w_t : ι → ℝ)
    (u_l u_t : ι → ℕ) :
    linearWeightSum idle w_l w_t u_l u_t =
      ∑ n ∈ idle, (w_l n * (u_l n : ℝ) + w_t n * (u_t n : ℝ)) := by rfl

/-- Split form of `linearWeightSum` into local and offloading sums. -/
theorem linearWeightSum_eq_add {ι : Type*} (idle : Finset ι) (w_l w_t : ι → ℝ)
    (u_l u_t : ι → ℕ) :
    linearWeightSum idle w_l w_t u_l u_t =
      (∑ n ∈ idle, w_l n * (u_l n : ℝ)) + ∑ n ∈ idle, w_t n * (u_t n : ℝ) := by
  rw [linearWeightSum_def, Finset.sum_add_distrib]

private theorem greedy_top_k_optimal {ι : Type*} (C_t : Finset ι)
    (I : ι → ℝ) (m : ℕ) (u_t u_t' : ι → ℕ)
    (hu : ∀ n ∈ C_t, u_t n ≤ 1)
    (hu' : ∀ n ∈ C_t, u_t' n ≤ 1)
    (hpos : ∀ n ∈ C_t, u_t n = 1 → 0 ≤ I n)
    (hsum' : ∑ n ∈ C_t, u_t' n ≤ m)
    (hdich : ∑ n ∈ C_t, u_t n = m ∨ ∀ n ∈ C_t, 0 ≤ I n → u_t n = 1)
    (hmono : ∀ x ∈ C_t, ∀ y ∈ C_t, u_t x = 1 → u_t y = 0 → 0 ≤ I y → I y ≤ I x) :
    ∑ n ∈ C_t, I n * (u_t' n : ℝ) ≤ ∑ n ∈ C_t, I n * (u_t n : ℝ) := by
  classical
  let S := C_t.filter fun n ↦ u_t n = 1
  let S' := C_t.filter fun n ↦ u_t' n = 1 ∧ 0 ≤ I n
  have hS_sum : ∑ n ∈ C_t, I n * (u_t n : ℝ) = ∑ n ∈ S, I n := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    have hle := hu n hn
    have h01 : u_t n = 0 ∨ u_t n = 1 := by omega
    rcases h01 with h0 | h1
    · simp [h0]
    · simp [h1]
  have hS'_le : ∑ n ∈ C_t, I n * (u_t' n : ℝ) ≤ ∑ n ∈ S', I n := by
    rw [Finset.sum_filter]
    refine Finset.sum_le_sum fun n hn ↦ ?_
    have hle := hu' n hn
    have h01 : u_t' n = 0 ∨ u_t' n = 1 := by omega
    rcases h01 with h0 | h1
    · simp [h0]
    · by_cases hIn : 0 ≤ I n
      · simp [h1, hIn]
      · simp only [h1, Nat.cast_one, mul_one]
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h.2 hIn)]
        exact le_of_lt (lt_of_not_ge hIn)
  rw [hS_sum]
  refine hS'_le.trans ?_
  have hS'_split : ∑ n ∈ S', I n = ∑ n ∈ S' ∩ S, I n + ∑ n ∈ S' \ S, I n := by
    have hs := Finset.sum_sdiff (Finset.inter_subset_left (s₁ := S') (s₂ := S)) (f := I)
    have hsdiff : S' \ (S' ∩ S) = S' \ S := by
      ext x
      simp only [Finset.mem_sdiff, Finset.mem_inter]
      tauto
    rw [hsdiff, add_comm] at hs
    exact hs.symm
  have hS_split : ∑ n ∈ S, I n = ∑ n ∈ S' ∩ S, I n + ∑ n ∈ S \ S', I n := by
    have hs := Finset.sum_sdiff (Finset.inter_subset_right (s₁ := S') (s₂ := S)) (f := I)
    have hsdiff : S \ (S' ∩ S) = S \ S' := by
      ext x
      simp only [Finset.mem_sdiff, Finset.mem_inter]
      tauto
    rw [hsdiff, add_comm] at hs
    exact hs.symm
  rw [hS'_split, hS_split, add_le_add_iff_left]
  by_cases h_empty : (S' \ S).Nonempty
  · rcases hdich with hcard_eq | hall_pos
    · obtain ⟨y₀, hy₀_mem, hy₀_max⟩ := Finset.exists_max_image (S' \ S) I h_empty
      have hy₀_S' : y₀ ∈ S' := (Finset.mem_sdiff.1 hy₀_mem).1
      have hy₀_not_S : y₀ ∉ S := (Finset.mem_sdiff.1 hy₀_mem).2
      have hy₀_Ct : y₀ ∈ C_t := (Finset.mem_filter.1 hy₀_S').1
      have hy₀_I : 0 ≤ I y₀ := (Finset.mem_filter.1 hy₀_S').2.2
      have hy₀_u : u_t y₀ = 0 := by
        have hle := hu y₀ hy₀_Ct
        have hne : u_t y₀ ≠ 1 := fun h ↦ hy₀_not_S (Finset.mem_filter.2 ⟨hy₀_Ct, h⟩)
        omega
      have hS_card : S.card = m := by
        have h1 : ∑ n ∈ C_t, u_t n = ∑ n ∈ S, u_t n := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun n hn ↦ ?_
          have hle := hu n hn
          have h01 : u_t n = 0 ∨ u_t n = 1 := by omega
          rcases h01 with h0 | h1
          · simp [h0]
          · simp [h1]
        have h2 : ∑ n ∈ S, u_t n = S.card := by
          calc ∑ n ∈ S, u_t n = ∑ _ ∈ S, 1 :=
                Finset.sum_congr rfl fun n hn ↦ (Finset.mem_filter.1 hn).2
            _ = S.card := by simp
        omega
      have hS'_card : S'.card ≤ m := by
        have hS'_sub : S' ⊆ C_t := Finset.filter_subset _ C_t
        have h1 : S'.card = ∑ n ∈ S', u_t' n := by
          calc S'.card = ∑ _ ∈ S', 1 := by simp
            _ = ∑ n ∈ S', u_t' n :=
              Finset.sum_congr rfl fun n hn ↦ (Finset.mem_filter.1 hn).2.1.symm
        have h2 : ∑ n ∈ S', u_t' n ≤ ∑ n ∈ C_t, u_t' n :=
          Finset.sum_le_sum_of_subset hS'_sub
        omega
      have hcard_sdiff : (S' \ S).card ≤ (S \ S').card := by
        have hs1 := Finset.card_sdiff_add_card_inter S' S
        have hs2 := Finset.card_sdiff_add_card_inter S S'
        rw [Finset.inter_comm S S'] at hs2
        omega
      calc ∑ y ∈ S' \ S, I y
          ≤ ∑ _ ∈ S' \ S, I y₀ := Finset.sum_le_sum fun y hy ↦ hy₀_max y hy
        _ = ((S' \ S).card : ℝ) * I y₀ := by simp
        _ ≤ ((S \ S').card : ℝ) * I y₀ :=
            mul_le_mul_of_nonneg_right (Nat.cast_le.2 hcard_sdiff) hy₀_I
        _ = ∑ _ ∈ S \ S', I y₀ := by simp
        _ ≤ ∑ x ∈ S \ S', I x := by
            refine Finset.sum_le_sum fun x hx ↦ ?_
            have hx_S : x ∈ S := (Finset.mem_sdiff.1 hx).1
            exact hmono x (Finset.mem_filter.1 hx_S).1 y₀ hy₀_Ct
              (Finset.mem_filter.1 hx_S).2 hy₀_u hy₀_I
    · obtain ⟨y₀, hy₀_mem⟩ := h_empty
      have hy₀_S' : y₀ ∈ S' := (Finset.mem_sdiff.1 hy₀_mem).1
      have hy₀_not_S : y₀ ∉ S := (Finset.mem_sdiff.1 hy₀_mem).2
      have hy₀_Ct : y₀ ∈ C_t := (Finset.mem_filter.1 hy₀_S').1
      have hy₀_I : 0 ≤ I y₀ := (Finset.mem_filter.1 hy₀_S').2.2
      exact absurd (Finset.mem_filter.2 ⟨hy₀_Ct, hall_pos y₀ hy₀_Ct hy₀_I⟩) hy₀_not_S
  · rw [Finset.not_nonempty_iff_eq_empty] at h_empty
    rw [h_empty, Finset.sum_empty]
    refine Finset.sum_nonneg fun x hx ↦ ?_
    have hx_S : x ∈ S := (Finset.mem_sdiff.1 hx).1
    exact hpos x (Finset.mem_filter.1 hx_S).1 (Finset.mem_filter.1 hx_S).2

/-- Optimality of `maxWeightSchedule` for the slot linear weight objective. -/
theorem theorem_thm_MW {ι : Type*} [DecidableEq ι]
    (idle : Finset ι) (w_l w_t : ι → ℝ) (m : ℕ) (u_l' u_t' : ι → ℕ)
    (h_bin : ∀ n, u_l' n + u_t' n ≤ 1)
    (h_chan : ∑ n ∈ idle, u_t' n ≤ m) :
    linearWeightSum idle w_l w_t u_l' u_t' ≤
      linearWeightSum idle w_l w_t
        (maxWeightSchedule idle w_l w_t m).1
        (maxWeightSchedule idle w_l w_t m).2 := by
  let C_l := eligibleLocal idle w_l
  let C_t := eligibleEdge idle w_t
  let I : ι → ℝ := fun n ↦ maxWeightIndex (w_l n) (w_t n)
  let sorted := C_t.toList.mergeSort (fun a b ↦ decide (I b ≤ I a))
  let u := maxWeightSchedule idle w_l w_t m
  let base : ι → ℝ := fun n ↦ if n ∈ C_l then w_l n else 0
  have hCt_sub : C_t ⊆ idle := fun n hn ↦ (mem_eligibleEdge_iff.1 hn).1
  have hsorted_nodup : sorted.Nodup := sortedEdge_nodup idle w_l w_t
  have hsorted_to : sorted.toFinset = C_t := by
    ext n
    rw [List.mem_toFinset]
    exact sortedEdge_mem_iff
  have hu'_le : ∀ n ∈ idle,
      w_l n * (u_l' n : ℝ) + w_t n * (u_t' n : ℝ) ≤
        base n + (if n ∈ C_t then I n * (u_t' n : ℝ) else 0) := by
    intro n hn
    have hbn := h_bin n
    have hul' : (u_l' n : ℝ) ≤ 1 := by exact_mod_cast (by omega : u_l' n ≤ 1)
    have hut' : (u_t' n : ℝ) ≤ 1 := by exact_mod_cast (by omega : u_t' n ≤ 1)
    have hsum_cast : (u_l' n : ℝ) + (u_t' n : ℝ) ≤ 1 := by exact_mod_cast hbn
    have hul0 : (0 : ℝ) ≤ u_l' n := Nat.cast_nonneg _
    have hut0 : (0 : ℝ) ≤ u_t' n := Nat.cast_nonneg _
    by_cases hl : 0 ≤ w_l n <;> by_cases ht : 0 ≤ w_t n
    · have hcl : n ∈ C_l := mem_eligibleLocal_iff.2 ⟨hn, hl⟩
      have hct : n ∈ C_t := mem_eligibleEdge_iff.2 ⟨hn, ht⟩
      have hI : I n = w_t n - w_l n := maxWeightIndex_both hl ht
      simp only [base, hcl, ↓reduceIte, hct, hI]
      have : w_l n * (u_l' n : ℝ) ≤ w_l n * (1 - (u_t' n : ℝ)) :=
        mul_le_mul_of_nonneg_left (by linarith) hl
      linarith
    · have hcl : n ∈ C_l := mem_eligibleLocal_iff.2 ⟨hn, hl⟩
      have hct : n ∉ C_t := fun h ↦ ht (mem_eligibleEdge_iff.1 h).2
      have hwt : w_t n * (u_t' n : ℝ) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge ht) hut0
      have hwl : w_l n * (u_l' n : ℝ) ≤ w_l n := by nlinarith
      simp only [base, hcl, ↓reduceIte, hct]
      linarith
    · have hcl : n ∉ C_l := fun h ↦ hl (mem_eligibleLocal_iff.1 h).2
      have hct : n ∈ C_t := mem_eligibleEdge_iff.2 ⟨hn, ht⟩
      have hI : I n = w_t n := maxWeightIndex_edge_only (lt_of_not_ge hl) ht
      have hwl : w_l n * (u_l' n : ℝ) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hl) hul0
      simp only [base, hcl, ↓reduceIte, hct, hI]
      linarith
    · have hcl : n ∉ C_l := fun h ↦ hl (mem_eligibleLocal_iff.1 h).2
      have hct : n ∉ C_t := fun h ↦ ht (mem_eligibleEdge_iff.1 h).2
      have hwl : w_l n * (u_l' n : ℝ) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hl) hul0
      have hwt : w_t n * (u_t' n : ℝ) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge ht) hut0
      simp only [base, hcl, ↓reduceIte, hct]
      linarith
  have hu_eq : ∀ n ∈ idle,
      w_l n * (u.1 n : ℝ) + w_t n * (u.2 n : ℝ) =
        base n + (if n ∈ C_t then I n * (u.2 n : ℝ) else 0) := by
    intro n hn
    by_cases hl : 0 ≤ w_l n <;> by_cases ht : 0 ≤ w_t n
    · have hcl : n ∈ C_l := mem_eligibleLocal_iff.2 ⟨hn, hl⟩
      have hct : n ∈ C_t := mem_eligibleEdge_iff.2 ⟨hn, ht⟩
      have hI : I n = w_t n - w_l n := maxWeightIndex_both hl ht
      have hsdiff : n ∉ C_l \ C_t := fun h ↦ (Finset.mem_sdiff.1 h).2 hct
      have hspec := maxWeightEdgeScan_spec I C_l sorted m hsorted_nodup n (sortedEdge_mem_iff.2 hct)
      have hsum1 : (maxWeightEdgeScan I C_l sorted m).1 n +
          (maxWeightEdgeScan I C_l sorted m).2 n = 1 := hspec.2.2.2.2.2 hcl
      have hu1_eq : (u.1 n : ℝ) = 1 - (u.2 n : ℝ) := by
        dsimp only [u, maxWeightSchedule]
        split_ifs with h_if
        · exact absurd h_if hsdiff
        · have hcast : ((maxWeightEdgeScan I C_l sorted m).1 n : ℝ) +
              ((maxWeightEdgeScan I C_l sorted m).2 n : ℝ) = 1 := by exact_mod_cast hsum1
          linarith
      simp only [base, hcl, ↓reduceIte, hct, hI]
      rw [hu1_eq]
      ring
    · have hcl : n ∈ C_l := mem_eligibleLocal_iff.2 ⟨hn, hl⟩
      have hct : n ∉ C_t := fun h ↦ ht (mem_eligibleEdge_iff.1 h).2
      have hsdiff : n ∈ C_l \ C_t := Finset.mem_sdiff.2 ⟨hcl, hct⟩
      have hn_sorted : n ∉ sorted := fun h ↦ hct (sortedEdge_mem_iff.1 h)
      have hnot := (maxWeightEdgeScan_not_mem I C_l sorted m hn_sorted).2
      have hu1 : u.1 n = 1 := by
        dsimp only [u, maxWeightSchedule]
        split_ifs with h_if
        · rfl
        · exact absurd hsdiff h_if
      have hu2 : u.2 n = 0 := hnot
      simp only [base, hcl, ↓reduceIte, hct, hu1, hu2]
      ring
    · have hcl : n ∉ C_l := fun h ↦ hl (mem_eligibleLocal_iff.1 h).2
      have hct : n ∈ C_t := mem_eligibleEdge_iff.2 ⟨hn, ht⟩
      have hI : I n = w_t n := maxWeightIndex_edge_only (lt_of_not_ge hl) ht
      have hsdiff : n ∉ C_l \ C_t := fun h ↦ hcl (Finset.mem_sdiff.1 h).1
      have hspec := maxWeightEdgeScan_spec I C_l sorted m hsorted_nodup n (sortedEdge_mem_iff.2 hct)
      have hu1_zero : (maxWeightEdgeScan I C_l sorted m).1 n = 0 := by
        by_contra hne
        have h1 : (maxWeightEdgeScan I C_l sorted m).1 n = 1 := by omega
        exact hcl (hspec.2.2.2.2.1 h1).1
      have hu1 : u.1 n = 0 := by
        dsimp only [u, maxWeightSchedule]
        split_ifs with h_if
        · exact absurd h_if hsdiff
        · exact hu1_zero
      simp only [base, hcl, ↓reduceIte, hct, hI, hu1]
      ring
    · have hcl : n ∉ C_l := fun h ↦ hl (mem_eligibleLocal_iff.1 h).2
      have hct : n ∉ C_t := fun h ↦ ht (mem_eligibleEdge_iff.1 h).2
      have hsdiff : n ∉ C_l \ C_t := fun h ↦ hcl (Finset.mem_sdiff.1 h).1
      have hn_sorted : n ∉ sorted := fun h ↦ hct (sortedEdge_mem_iff.1 h)
      have hnot := maxWeightEdgeScan_not_mem I C_l sorted m hn_sorted
      have hu1 : u.1 n = 0 := by
        dsimp only [u, maxWeightSchedule]
        split_ifs with h_if
        · exact absurd h_if hsdiff
        · exact hnot.1
      have hu2 : u.2 n = 0 := hnot.2
      simp only [base, hcl, ↓reduceIte, hct, hu1, hu2]
      ring
  have hgreedy : ∑ n ∈ C_t, I n * (u_t' n : ℝ) ≤ ∑ n ∈ C_t, I n * (u.2 n : ℝ) := by
    refine greedy_top_k_optimal C_t I m u.2 u_t' ?_ ?_ ?_ ?_ ?_ ?_
    · intro n _
      exact (maxWeightSchedule_binary idle w_l w_t m n).2.1
    · intro n _
      have := h_bin n
      omega
    · intro n hn hu2
      have hspec := maxWeightEdgeScan_spec I C_l sorted m hsorted_nodup n (sortedEdge_mem_iff.2 hn)
      exact hspec.2.2.2.1 hu2
    · exact (Finset.sum_le_sum_of_subset hCt_sub).trans h_chan
    · have hdich := maxWeightEdgeScan_dichotomy I C_l sorted m hsorted_nodup
      rw [hsorted_to] at hdich
      rcases hdich with hsum | hall
      · exact Or.inl hsum
      · exact Or.inr fun n hn hnI ↦ hall n (sortedEdge_mem_iff.2 hn) hnI
    · intro x hx y hy hux huy hyI
      exact maxWeightEdgeScan_sorted_mono I C_l sorted m hsorted_nodup
        (sortedEdge_pairwise idle w_l w_t) x (sortedEdge_mem_iff.2 hx) y
        (sortedEdge_mem_iff.2 hy) hux huy hyI
  have hite' : ∑ n ∈ idle, (if n ∈ C_t then I n * (u_t' n : ℝ) else 0) =
      ∑ n ∈ C_t, I n * (u_t' n : ℝ) := by
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext n
    simp only [Finset.mem_filter, and_iff_right_iff_imp]
    exact fun hn ↦ hCt_sub hn
  have hite : ∑ n ∈ idle, (if n ∈ C_t then I n * (u.2 n : ℝ) else 0) =
      ∑ n ∈ C_t, I n * (u.2 n : ℝ) := by
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext n
    simp only [Finset.mem_filter, and_iff_right_iff_imp]
    exact fun hn ↦ hCt_sub hn
  calc linearWeightSum idle w_l w_t u_l' u_t'
      ≤ ∑ n ∈ idle, (base n + if n ∈ C_t then I n * (u_t' n : ℝ) else 0) := by
        rw [linearWeightSum_def]
        exact Finset.sum_le_sum hu'_le
    _ = (∑ n ∈ idle, base n) + ∑ n ∈ C_t, I n * (u_t' n : ℝ) := by
        rw [Finset.sum_add_distrib, hite']
    _ ≤ (∑ n ∈ idle, base n) + ∑ n ∈ C_t, I n * (u.2 n : ℝ) :=
        add_le_add le_rfl hgreedy
    _ = ∑ n ∈ idle, (base n + if n ∈ C_t then I n * (u.2 n : ℝ) else 0) := by
        rw [Finset.sum_add_distrib, hite]
    _ = linearWeightSum idle w_l w_t u.1 u.2 := by
        rw [linearWeightSum_def]
        exact Finset.sum_congr rfl fun n hn ↦ (hu_eq n hn).symm

/-- Optimality of `maxWeightSchedule` over all devices in `[Fintype ι]`. -/
theorem theorem_thm_MW_univ {ι : Type*} [Fintype ι] [DecidableEq ι]
    (idle : Finset ι) (w_l w_t : ι → ℝ) (m : ℕ) (u_l' u_t' : ι → ℕ)
    (h_bin : ∀ n, u_l' n + u_t' n ≤ 1)
    (h_idle : ∀ n, n ∉ idle → u_l' n = 0 ∧ u_t' n = 0)
    (h_chan : ∑ n : ι, u_t' n ≤ m) :
    ∑ n : ι, (w_l n * (u_l' n : ℝ) + w_t n * (u_t' n : ℝ)) ≤
      ∑ n : ι, (w_l n * ((maxWeightSchedule idle w_l w_t m).1 n : ℝ) +
        w_t n * ((maxWeightSchedule idle w_l w_t m).2 n : ℝ)) := by
  have hsub : idle ⊆ Finset.univ := Finset.subset_univ idle
  have hzero' : ∀ n ∈ Finset.univ, n ∉ idle →
      w_l n * (u_l' n : ℝ) + w_t n * (u_t' n : ℝ) = 0 := by
    intro n _ hn
    obtain ⟨hl, ht⟩ := h_idle n hn
    simp [hl, ht]
  have hzero : ∀ n ∈ Finset.univ, n ∉ idle →
      w_l n * ((maxWeightSchedule idle w_l w_t m).1 n : ℝ) +
        w_t n * ((maxWeightSchedule idle w_l w_t m).2 n : ℝ) = 0 := by
    intro n _ hn
    obtain ⟨hl, ht⟩ := maxWeightSchedule_not_mem idle w_l w_t m hn
    simp [hl, ht]
  have hchan_idle : ∑ n ∈ idle, u_t' n ≤ m :=
    (Finset.sum_le_sum_of_subset hsub).trans h_chan
  rw [← Finset.sum_subset hsub hzero', ← Finset.sum_subset hsub hzero]
  exact theorem_thm_MW idle w_l w_t m u_l' u_t' h_bin hchan_idle

/-! ### Monotonicity of KKT Priority Functions -/

/-- Monotonicity of the local computing priority function `priorityLocal` on `[0, ∞)` when
the extended penalty `f_tilde` is monotone nondecreasing. -/
theorem priorityLocal_mono {f_tilde : ℝ → ℝ} (hf : Monotone f_tilde)
    (D_bar_l v : ℝ) {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    priorityLocal f_tilde D_bar_l v x ≤ priorityLocal f_tilde D_bar_l v y := by
  let a := x + D_bar_l - 1
  let b := y + D_bar_l - 1
  have hab : a ≤ b := by linarith
  have hi0a : IntervalIntegrable f_tilde MeasureTheory.volume 0 a := hf.intervalIntegrable
  have hi0b : IntervalIntegrable f_tilde MeasureTheory.volume 0 b := hf.intervalIntegrable
  have hiab : IntervalIntegrable f_tilde MeasureTheory.volume a b := hf.intervalIntegrable
  have hdiff :
      priorityLocal f_tilde D_bar_l v y - priorityLocal f_tilde D_bar_l v x =
        y * f_tilde b - x * f_tilde a - ∫ t in a..b, f_tilde t := by
    rw [priorityLocal_def, priorityLocal_def, extCumPenalty_def, extCumPenalty_def]
    have hsub := intervalIntegral.integral_interval_sub_left hi0b hi0a
    dsimp only [a, b] at hsub ⊢
    linarith [hsub]
  have hint : ∫ t in a..b, f_tilde t ≤ (y - x) * f_tilde b := by
    have hconst : ∫ _ in a..b, f_tilde b = (y - x) * f_tilde b := by
      rw [intervalIntegral.integral_const, smul_eq_mul]
      have hba : b - a = y - x := by dsimp [a, b]; ring
      rw [hba]
    rw [← hconst]
    refine intervalIntegral.integral_mono_on hab hiab intervalIntegrable_const fun t ht ↦ ?_
    exact hf ht.2
  have hfa : f_tilde a ≤ f_tilde b := hf hab
  have hnonneg : 0 ≤ x * (f_tilde b - f_tilde a) := mul_nonneg hx (sub_nonneg.2 hfa)
  linarith

/-- Monotonicity of the edge offloading priority function `priorityEdge` on `[0, ∞)` when
the extended penalty `f_tilde` is monotone nondecreasing. -/
theorem priorityEdge_mono {f_tilde : ℝ → ℝ} (hf : Monotone f_tilde)
    (D_bar_t D_bar_e w : ℝ) {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    priorityEdge f_tilde D_bar_t D_bar_e w x ≤ priorityEdge f_tilde D_bar_t D_bar_e w y := by
  have heq : ∀ z, priorityEdge f_tilde D_bar_t D_bar_e w z =
      priorityLocal f_tilde (D_bar_t + D_bar_e) w z := by
    intro z
    rw [priorityEdge_def, priorityLocal_def]
    ring_nf
  rw [heq x, heq y]
  exact priorityLocal_mono hf (D_bar_t + D_bar_e) w hx hxy

/-! ### Bounded Virtual Queue and Energy Constraints (`Theorem \ref{thm_4}`) -/

private theorem virtualQueue_idle_drop {E_bar : ℝ} (hEbar : 0 ≤ E_bar) {Q : ℕ → ℝ} {k : ℕ} :
    ∀ j : ℕ, (∀ r < j, Q (k + r + 1) = virtualQueueNext (Q (k + r)) E_bar 0) →
      Q (k + j) ≤ max (Q k - (j : ℝ) * E_bar) 0 := by
  intro j
  induction j with
  | zero =>
    intro _
    simp only [add_zero, Nat.cast_zero, zero_mul, sub_zero, le_max_left]
  | succ j ih =>
    intro hstep
    have hj := ih fun r hr ↦ hstep r (Nat.lt_succ_of_lt hr)
    have hs := hstep j (Nat.lt_succ_self j)
    rw [← add_assoc, hs, virtualQueueNext_def, add_zero]
    refine max_le ?_ (le_max_right _ _)
    have hcast : ((j + 1 : ℕ) : ℝ) * E_bar = (j : ℝ) * E_bar + E_bar := by
      push_cast
      ring
    rw [hcast]
    rcases le_max_iff.1 hj with h1 | h2
    · exact le_trans (by linarith) (le_max_left _ _)
    · exact le_trans (by linarith) (le_max_right _ _)

private theorem virtualQueue_active_gain {E_l E_t E_bar : ℝ} (hEl : 0 ≤ E_l) (hEt : 0 ≤ E_t)
    (hEbar : 0 ≤ E_bar) {u_l u_t : ℕ → ℕ} {Q : ℕ → ℝ} {k : ℕ} :
    ∀ j : ℕ,
      (∀ r < j, Q (k + r + 1) =
        virtualQueueNext (Q (k + r)) E_bar (slotEnergy E_l E_t (u_l (k + r)) (u_t (k + r)))) →
      Q (k + j) ≤ max (Q k) 0 +
        ∑ r ∈ Finset.range j, slotEnergy E_l E_t (u_l (k + r)) (u_t (k + r)) := by
  intro j
  induction j with
  | zero =>
    intro _
    simp only [add_zero, Finset.range_zero, Finset.sum_empty, le_max_left]
  | succ j ih =>
    intro hstep
    have hj := ih fun r hr ↦ hstep r (Nat.lt_succ_of_lt hr)
    have hs := hstep j (Nat.lt_succ_self j)
    rw [← add_assoc, hs, virtualQueueNext_def, Finset.sum_range_succ]
    have he : 0 ≤ slotEnergy E_l E_t (u_l (k + j)) (u_t (k + j)) :=
      slotEnergy_nonneg hEl hEt _ _
    have hsum : 0 ≤ ∑ r ∈ Finset.range j, slotEnergy E_l E_t (u_l (k + r)) (u_t (k + r)) :=
      Finset.sum_nonneg fun _ _ ↦ slotEnergy_nonneg hEl hEt _ _
    refine max_le ?_ ?_
    · linarith
    · linarith [le_max_right (Q k) 0]

private theorem round_slotEnergy_sum_le {E_l E_t : ℝ} (hEl : 0 ≤ E_l) (hEt : 0 ≤ E_t)
    {u_l u_t u_e : ℕ → ℕ} (h_bin : ∀ m, u_l m + u_t m + u_e m ≤ 1)
    {k_start d D_star : ℕ}
    (h_act : ∑ j ∈ Finset.range d, (u_l (k_start + j) + u_t (k_start + j)) ≤ D_star)
    {r : ℕ} (hr : r ≤ d) :
    ∑ j ∈ Finset.range r, slotEnergy E_l E_t (u_l (k_start + j)) (u_t (k_start + j)) ≤
      max E_l E_t * (D_star : ℝ) := by
  have hsub : Finset.range r ⊆ Finset.range d := Finset.range_mono hr
  have hle1 :
      ∑ j ∈ Finset.range r, slotEnergy E_l E_t (u_l (k_start + j)) (u_t (k_start + j)) ≤
        ∑ j ∈ Finset.range d, slotEnergy E_l E_t (u_l (k_start + j)) (u_t (k_start + j)) :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ slotEnergy_nonneg hEl hEt _ _
  have hle2 :
      ∑ j ∈ Finset.range d, slotEnergy E_l E_t (u_l (k_start + j)) (u_t (k_start + j)) ≤
        ∑ j ∈ Finset.range d, max E_l E_t * ((u_l (k_start + j) + u_t (k_start + j) : ℕ) : ℝ) := by
    refine Finset.sum_le_sum fun j _ ↦ ?_
    have hb : u_l (k_start + j) + u_t (k_start + j) ≤ 1 := by
      have := h_bin (k_start + j)
      omega
    have h01 : u_l (k_start + j) + u_t (k_start + j) = 0 ∨
        u_l (k_start + j) + u_t (k_start + j) = 1 := by omega
    rcases h01 with h0 | h1
    · have hl0 : u_l (k_start + j) = 0 := by omega
      have ht0 : u_t (k_start + j) = 0 := by omega
      simp [slotEnergy_def, hl0, ht0]
    · rw [h1, Nat.cast_one, mul_one]
      exact slotEnergy_le_max E_l E_t hEl hb
  have hsum_eq :
      ∑ j ∈ Finset.range d, max E_l E_t * ((u_l (k_start + j) + u_t (k_start + j) : ℕ) : ℝ) =
        max E_l E_t *
          ((∑ j ∈ Finset.range d, (u_l (k_start + j) + u_t (k_start + j)) : ℕ) : ℝ) := by
    rw [← Finset.mul_sum, Nat.cast_sum]
  have hle3 :
      max E_l E_t *
          ((∑ j ∈ Finset.range d, (u_l (k_start + j) + u_t (k_start + j)) : ℕ) : ℝ) ≤
        max E_l E_t * (D_star : ℝ) :=
    mul_le_mul_of_nonneg_left (Nat.cast_le.2 h_act) (le_trans hEl (le_max_left _ _))
  exact hle1.trans (hle2.trans (by rw [hsum_eq]; exact hle3))

private theorem idle_stretch_invariants {E_l E_t : ℝ} {u_l u_t u_e : ℕ → ℕ}
    {idle : ℕ → Bool} {h_n : ℕ → ℕ}
    (h_bin : ∀ m, u_l m + u_t m + u_e m ≤ 1)
    (h_idle_step : ∀ m, idle m = true → u_l m = 0 → u_t m = 0 →
      u_e m = 0 ∧ idle (m + 1) = true ∧ h_n (m + 1) = h_n m + 1)
    {k_base s : ℕ} (hk_idle : idle k_base = true)
    (h_no_act : ∀ j < s, u_l (k_base + j) ≠ 1 ∧ u_t (k_base + j) ≠ 1) :
    ∀ j ≤ s,
      idle (k_base + j) = true ∧
      h_n (k_base + j) = h_n k_base + j ∧
      (∀ r < j, slotEnergy E_l E_t (u_l (k_base + r)) (u_t (k_base + r)) = 0) := by
  intro j
  induction j with
  | zero =>
    intro _
    exact ⟨hk_idle, rfl, fun r hr ↦ absurd hr (Nat.not_lt_zero r)⟩
  | succ j ih =>
    intro hj
    obtain ⟨hidle_j, hh_j, hzero_j⟩ := ih (Nat.le_of_succ_le hj)
    have hna := h_no_act j (Nat.lt_of_succ_le hj)
    have hbj := h_bin (k_base + j)
    have hul0 : u_l (k_base + j) = 0 := by omega
    have hut0 : u_t (k_base + j) = 0 := by omega
    have hstep := h_idle_step (k_base + j) hidle_j hul0 hut0
    refine ⟨?_, ?_, ?_⟩
    · simpa only [← add_assoc] using hstep.2.1
    · rw [← add_assoc, hstep.2.2, hh_j]
      omega
    · intro r hr
      rcases Nat.lt_succ_iff_lt_or_eq.1 hr with hrlt | rfl
      · exact hzero_j r hrlt
      · simp [slotEnergy_def, hul0, hut0]

/-- Deterministic uniform upper bound on the energy virtual queue `Q` along any trajectory
satisfying the Max-Weight eligibility rule and bounded latency rounds. -/
theorem virtualQueue_bounded_under_maxWeight
    {V E_l E_t E_bar D_bar_l D_bar_t : ℝ} {D_star : ℕ}
    (hV : 0 < V) (hEl : 0 < E_l) (hEt : 0 < E_t) (hEbar : 0 < E_bar)
    (hDl : 1 ≤ D_bar_l) (hDt : 1 ≤ D_bar_t)
    {W_l W_t : ℕ → ℝ} (hWl : Monotone W_l) (hWt : Monotone W_t)
    {h_n : ℕ → ℕ} {idle : ℕ → Bool} {u_l u_t u_e : ℕ → ℕ} {Q : ℕ → ℝ}
    (h_init_idle : idle 0 = true)
    (h_init_h : h_n 0 ≤ 2 * D_star)
    (h_q_step : ∀ k,
      Q (k + 1) = virtualQueueNext (Q k) E_bar (slotEnergy E_l E_t (u_l k) (u_t k)))
    (h_bin : ∀ k, u_l k + u_t k + u_e k ≤ 1)
    (h_idle_step : ∀ k, idle k = true → u_l k = 0 → u_t k = 0 →
      u_e k = 0 ∧ idle (k + 1) = true ∧ h_n (k + 1) = h_n k + 1)
    (h_elig_l : ∀ k, idle k = true → u_l k = 1 →
      0 ≤ localWeight (W_l (h_n k)) D_bar_l V E_l (Q k))
    (h_elig_t : ∀ k, idle k = true → u_t k = 1 →
      0 ≤ edgeWeight (W_t (h_n k)) D_bar_t V E_t (Q k))
    (h_round : ∀ k_start, idle k_start = true → (u_l k_start = 1 ∨ u_t k_start = 1) →
      ∃ d, 1 ≤ d ∧ d ≤ 2 * D_star ∧
        ∑ j ∈ Finset.range d, (u_l (k_start + j) + u_t (k_start + j)) ≤ D_star ∧
        idle (k_start + d) = true ∧ h_n (k_start + d) ≤ 2 * D_star) :
    let t_idle := Nat.ceil (max E_l E_t * (D_star : ℝ) / E_bar)
    let Q_thresh := (t_idle : ℝ) * E_bar +
      max (W_l (2 * D_star + t_idle) / (V * E_l * D_bar_l))
          (W_t (2 * D_star + t_idle) / (V * E_t * D_bar_t))
    ∀ k, Q k ≤ max (Q 0) (max Q_thresh 0 + max E_l E_t * (D_star : ℝ)) := by
  classical
  intro t_idle Q_thresh
  let deltaE : ℝ := max E_l E_t * (D_star : ℝ)
  let W_bound : ℝ :=
    max (W_l (2 * D_star + t_idle) / (V * E_l * D_bar_l))
        (W_t (2 * D_star + t_idle) / (V * E_t * D_bar_t))
  let B : ℝ := max (Q 0) (max W_bound 0 + deltaE)
  have hdeltaE_nonneg : 0 ≤ deltaE :=
    mul_nonneg (le_trans hEl.le (le_max_left _ _)) (Nat.cast_nonneg _)
  have hB_nonneg : 0 ≤ B :=
    le_trans (add_nonneg (le_max_right _ _) hdeltaE_nonneg) (le_max_right _ _)
  have ht_idle_mul : deltaE ≤ (t_idle : ℝ) * E_bar := by
    have hceil : deltaE / E_bar ≤ (t_idle : ℝ) := Nat.le_ceil _
    exact (div_le_iff₀ hEbar).1 hceil
  have hB_tight : ∀ dist k_base k_target : ℕ,
      k_base ≤ k_target → k_target - k_base ≤ dist →
      idle k_base = true → h_n k_base ≤ 2 * D_star → Q k_base ≤ B →
      Q k_target ≤ B := by
    intro dist
    induction dist with
    | zero =>
      intro k_base k_target hle hdist _ _ hQ
      have heq : k_target = k_base := by omega
      rwa [heq]
    | succ m ih =>
      intro k_base k_target hle hdist hk_idle hk_h hk_Q
      rcases Nat.eq_or_lt_of_le hle with rfl | hlt
      · exact hk_Q
      · by_cases hex : ∃ r < k_target - k_base,
            u_l (k_base + r) = 1 ∨ u_t (k_base + r) = 1
        · let s := Nat.find hex
          have hs_spec := Nat.find_spec hex
          have hs_lt : s < k_target - k_base := hs_spec.1
          have hs_act : u_l (k_base + s) = 1 ∨ u_t (k_base + s) = 1 := hs_spec.2
          have hs_min : ∀ j < s, u_l (k_base + j) ≠ 1 ∧ u_t (k_base + j) ≠ 1 := by
            intro j hj
            have hnot := Nat.find_min hex hj
            push Not at hnot
            exact hnot (hj.trans hs_lt)
          have hinv := idle_stretch_invariants (E_l := E_l) (E_t := E_t)
            h_bin h_idle_step hk_idle hs_min s le_rfl
          let k_start := k_base + s
          have hk_start_idle : idle k_start = true := hinv.1
          have hk_start_h : h_n k_start = h_n k_base + s := hinv.2.1
          have hk_start_Q : Q k_start ≤ max (Q k_base - (s : ℝ) * E_bar) 0 := by
            refine virtualQueue_idle_drop hEbar.le s fun r hr ↦ ?_
            rw [h_q_step, hinv.2.2 r hr]
          obtain ⟨d, hd1, _hd2, hd_act, hk_next_idle, hk_next_h⟩ :=
            h_round k_start hk_start_idle hs_act
          have hround_Q : ∀ j ≤ d, Q (k_start + j) ≤ max (Q k_start) 0 + deltaE := by
            intro j hj
            have hgain := virtualQueue_active_gain hEl.le hEt.le hEbar.le (k := k_start) j
              fun r _ ↦ h_q_step (k_start + r)
            have hsum := round_slotEnergy_sum_le hEl.le hEt.le h_bin hd_act hj
            exact hgain.trans (add_le_add le_rfl hsum)
          have hround_B : ∀ j ≤ d, Q (k_start + j) ≤ B := by
            intro j hj
            refine (hround_Q j hj).trans ?_
            rcases lt_or_ge s t_idle with hs_small | hs_large
            · have hh_le : h_n k_start ≤ 2 * D_star + t_idle := by omega
              have hQ_elig : Q k_start ≤ W_bound := by
                rcases hs_act with hl1 | ht1
                · have hel := h_elig_l k_start hk_start_idle hl1
                  rw [localWeight_def] at hel
                  have hden : 0 < V * E_l * D_bar_l := by positivity
                  have hdiv1 : Q k_start ≤ W_l (h_n k_start) / (V * E_l * D_bar_l) := by
                    rw [le_div_iff₀ hden]
                    have hmul : V * E_l * Q k_start * D_bar_l ≤
                        (W_l (h_n k_start) / D_bar_l) * D_bar_l :=
                      mul_le_mul_of_nonneg_right (by linarith) (by linarith)
                    have hd0 : D_bar_l ≠ 0 := by linarith
                    rw [div_mul_cancel₀ _ hd0] at hmul
                    linarith
                  have hmono : W_l (h_n k_start) / (V * E_l * D_bar_l) ≤
                      W_l (2 * D_star + t_idle) / (V * E_l * D_bar_l) :=
                    div_le_div_of_nonneg_right (hWl hh_le) hden.le
                  exact hdiv1.trans (hmono.trans (le_max_left _ _))
                · have hel := h_elig_t k_start hk_start_idle ht1
                  rw [edgeWeight_def] at hel
                  have hden : 0 < V * E_t * D_bar_t := by positivity
                  have hdiv1 : Q k_start ≤ W_t (h_n k_start) / (V * E_t * D_bar_t) := by
                    rw [le_div_iff₀ hden]
                    have hmul : V * E_t * Q k_start * D_bar_t ≤
                        (W_t (h_n k_start) / D_bar_t) * D_bar_t :=
                      mul_le_mul_of_nonneg_right (by linarith) (by linarith)
                    have hd0 : D_bar_t ≠ 0 := by linarith
                    rw [div_mul_cancel₀ _ hd0] at hmul
                    linarith
                  have hmono : W_t (h_n k_start) / (V * E_t * D_bar_t) ≤
                      W_t (2 * D_star + t_idle) / (V * E_t * D_bar_t) :=
                    div_le_div_of_nonneg_right (hWt hh_le) hden.le
                  exact hdiv1.trans (hmono.trans (le_max_right _ _))
              have hmaxQ : max (Q k_start) 0 ≤ max W_bound 0 := max_le_max_right 0 hQ_elig
              exact (add_le_add hmaxQ le_rfl).trans (le_max_right _ _)
            · have hs_cast : (t_idle : ℝ) * E_bar ≤ (s : ℝ) * E_bar :=
                mul_le_mul_of_nonneg_right (Nat.cast_le.2 hs_large) hEbar.le
              have hQ_drop : Q k_start ≤ max (Q k_base - (t_idle : ℝ) * E_bar) 0 :=
                hk_start_Q.trans (max_le_max_right 0 (by linarith))
              have hmaxQ : max (Q k_start) 0 ≤ max (Q k_base - (t_idle : ℝ) * E_bar) 0 :=
                max_le hQ_drop (le_max_right _ _)
              have hsum_le : max (Q k_base - (t_idle : ℝ) * E_bar) 0 + deltaE ≤ B := by
                rcases le_max_iff.1 (le_refl (max (Q k_base - (t_idle : ℝ) * E_bar) 0)) with _
                have hmax_add : max (Q k_base - (t_idle : ℝ) * E_bar) 0 + deltaE =
                    max (Q k_base - (t_idle : ℝ) * E_bar + deltaE) deltaE := by
                  rcases le_total (Q k_base - (t_idle : ℝ) * E_bar) 0 with hle0 | hge0
                  · simp [hle0]
                  · simp [hge0]
                rw [hmax_add]
                refine max_le ?_ (le_trans (by linarith [le_max_right W_bound 0])
                  (le_max_right _ _))
                linarith
              exact (add_le_add hmaxQ le_rfl).trans hsum_le
          rcases le_or_gt k_target (k_start + d) with hle_end | hgt_end
          · have hsplit : k_target = k_start + (k_target - k_start) := by omega
            rw [hsplit]
            exact hround_B (k_target - k_start) (by omega)
          · have hnext_Q : Q (k_start + d) ≤ B := hround_B d le_rfl
            have hle_next : k_start + d ≤ k_target := hgt_end.le
            have hdist_next : k_target - (k_start + d) ≤ m := by omega
            exact ih (k_start + d) k_target hle_next hdist_next hk_next_idle hk_next_h hnext_Q
        · push Not at hex
          have hinv := idle_stretch_invariants (E_l := E_l) (E_t := E_t)
            h_bin h_idle_step hk_idle hex (k_target - k_base) le_rfl
          have hdrop := virtualQueue_idle_drop hEbar.le (Q := Q) (k := k_base) (k_target - k_base)
            fun r hr ↦ by rw [h_q_step, hinv.2.2 r hr]
          have hadd : k_base + (k_target - k_base) = k_target := by omega
          rw [hadd] at hdrop
          refine hdrop.trans (max_le ?_ hB_nonneg)
          have hnonneg_t : 0 ≤ ((k_target - k_base : ℕ) : ℝ) * E_bar :=
            mul_nonneg (Nat.cast_nonneg _) hEbar.le
          linarith
  intro k
  have hB_le : B ≤ max (Q 0) (max Q_thresh 0 + deltaE) := by
    refine max_le (le_max_left _ _) ?_
    refine le_trans ?_ (le_max_right _ _)
    have hW_le : W_bound ≤ Q_thresh := by
      dsimp only [Q_thresh]
      linarith [mul_nonneg (Nat.cast_nonneg t_idle) hEbar.le]
    exact add_le_add (max_le_max_right 0 hW_le) le_rfl
  exact (hB_tight k 0 k (Nat.zero_le k) le_rfl h_init_idle h_init_h (le_max_left _ _)).trans hB_le

/-- Specialization of `virtualQueue_bounded_under_maxWeight` when the priority functions
`W_l` and `W_t` are instantiated to `priorityLocal` and `priorityEdge` with monotone `f_tilde`. -/
theorem virtualQueue_bounded_under_maxWeight_priority
    {V E_l E_t E_bar D_bar_l D_bar_t D_bar_e v w : ℝ} {D_star : ℕ}
    (hV : 0 < V) (hEl : 0 < E_l) (hEt : 0 < E_t) (hEbar : 0 < E_bar)
    (hDl : 1 ≤ D_bar_l) (hDt : 1 ≤ D_bar_t)
    {f_tilde : ℝ → ℝ} (hf : Monotone f_tilde)
    {h_n : ℕ → ℕ} {idle : ℕ → Bool} {u_l u_t u_e : ℕ → ℕ} {Q : ℕ → ℝ}
    (h_init_idle : idle 0 = true)
    (h_init_h : h_n 0 ≤ 2 * D_star)
    (h_q_step : ∀ k,
      Q (k + 1) = virtualQueueNext (Q k) E_bar (slotEnergy E_l E_t (u_l k) (u_t k)))
    (h_bin : ∀ k, u_l k + u_t k + u_e k ≤ 1)
    (h_idle_step : ∀ k, idle k = true → u_l k = 0 → u_t k = 0 →
      u_e k = 0 ∧ idle (k + 1) = true ∧ h_n (k + 1) = h_n k + 1)
    (h_elig_l : ∀ k, idle k = true → u_l k = 1 →
      0 ≤ localWeight (priorityLocal f_tilde D_bar_l v (h_n k : ℝ))
        D_bar_l V E_l (Q k))
    (h_elig_t : ∀ k, idle k = true → u_t k = 1 →
      0 ≤ edgeWeight (priorityEdge f_tilde D_bar_t D_bar_e w (h_n k : ℝ))
        D_bar_t V E_t (Q k))
    (h_round : ∀ k_start, idle k_start = true → (u_l k_start = 1 ∨ u_t k_start = 1) →
      ∃ d, 1 ≤ d ∧ d ≤ 2 * D_star ∧
        ∑ j ∈ Finset.range d, (u_l (k_start + j) + u_t (k_start + j)) ≤ D_star ∧
        idle (k_start + d) = true ∧ h_n (k_start + d) ≤ 2 * D_star) :
    let t_idle := Nat.ceil (max E_l E_t * (D_star : ℝ) / E_bar)
    let Q_thresh := (t_idle : ℝ) * E_bar +
      max (priorityLocal f_tilde D_bar_l v ((2 * D_star + t_idle : ℕ) : ℝ) / (V * E_l * D_bar_l))
          (priorityEdge f_tilde D_bar_t D_bar_e w ((2 * D_star + t_idle : ℕ) : ℝ) /
            (V * E_t * D_bar_t))
    ∀ k, Q k ≤ max (Q 0) (max Q_thresh 0 + max E_l E_t * (D_star : ℝ)) := by
  have hWl : Monotone (fun x : ℕ ↦ priorityLocal f_tilde D_bar_l v (x : ℝ)) :=
    fun _ _ hxy ↦ priorityLocal_mono hf D_bar_l v (Nat.cast_nonneg _) (Nat.cast_le.2 hxy)
  have hWt : Monotone (fun x : ℕ ↦ priorityEdge f_tilde D_bar_t D_bar_e w (x : ℝ)) :=
    fun _ _ hxy ↦ priorityEdge_mono hf D_bar_t D_bar_e w (Nat.cast_nonneg _) (Nat.cast_le.2 hxy)
  exact virtualQueue_bounded_under_maxWeight hV hEl hEt hEbar hDl hDt hWl hWt
    h_init_idle h_init_h h_q_step h_bin h_idle_step h_elig_l h_elig_t h_round

/-- Telescoping bound for time-averaged energy consumption via `virtualQueueNext`. -/
theorem energy_avg_le_virtualQueue_div {E_bar : ℝ} {E_curr Q : ℕ → ℝ}
    (h_q_step : ∀ k, Q (k + 1) = virtualQueueNext (Q k) E_bar (E_curr k))
    {K : ℕ} (hK : 1 ≤ K) :
    (1 / (K : ℝ)) * ∑ k ∈ Finset.Icc 1 K, E_curr k ≤ (Q (K + 1) - Q 1) / (K : ℝ) + E_bar := by
  have hsum_le : ∑ k ∈ Finset.Icc 1 K, (E_curr k - E_bar) ≤ Q (K + 1) - Q 1 := by
    calc ∑ k ∈ Finset.Icc 1 K, (E_curr k - E_bar)
        ≤ ∑ k ∈ Finset.Icc 1 K, (Q (k + 1) - Q k) := by
          refine Finset.sum_le_sum fun k _ ↦ ?_
          rw [h_q_step k]
          exact sub_le_virtualQueueNext_sub (Q k) E_bar (E_curr k)
      _ = ∑ k ∈ Finset.Ico 1 (K + 1), (Q (k + 1) - Q k) := by
          refine Finset.sum_congr ?_ fun _ _ ↦ rfl
          ext k
          simp only [Finset.mem_Icc, Finset.mem_Ico]
          omega
      _ = Q (K + 1) - Q 1 := Finset.sum_Ico_sub Q (Nat.le_succ_of_le hK)
  have hIcc_card : (Finset.Icc 1 K).card = K := by simp
  have hsub : ∑ k ∈ Finset.Icc 1 K, E_curr k - (K : ℝ) * E_bar ≤ Q (K + 1) - Q 1 := by
    rwa [Finset.sum_sub_distrib, Finset.sum_const, hIcc_card, nsmul_eq_mul] at hsum_le
  have hKpos : (0 : ℝ) < K := Nat.cast_pos.2 hK
  have hK0 : (K : ℝ) ≠ 0 := hKpos.ne'
  rw [one_div, inv_mul_eq_div, div_le_iff₀ hKpos]
  calc ∑ k ∈ Finset.Icc 1 K, E_curr k
      ≤ Q (K + 1) - Q 1 + (K : ℝ) * E_bar := by linarith
    _ = ((Q (K + 1) - Q 1) / (K : ℝ) + E_bar) * (K : ℝ) := by
        field_simp [hK0]

/-- Asymptotic time-averaged energy constraint derived from a uniform virtual queue bound. -/
theorem energy_avg_limsup_le_of_virtualQueue_bound {E_bar L : ℝ} {E_curr Q : ℕ → ℝ}
    (h_nonneg : ∀ k, 0 ≤ E_curr k)
    (h_q_step : ∀ k, Q (k + 1) = virtualQueueNext (Q k) E_bar (E_curr k))
    (h_bound : ∀ k, Q k ≤ L) :
    Filter.limsup (fun K : ℕ ↦ (1 / (K : ℝ)) * ∑ k ∈ Finset.Icc 1 K, E_curr k)
      Filter.atTop ≤ E_bar := by
  have hQ1 : 0 ≤ Q 1 := by
    rw [h_q_step 0]
    exact virtualQueueNext_nonneg _ _ _
  have h_ev : ∀ᶠ K : ℕ in Filter.atTop,
      (1 / (K : ℝ)) * ∑ k ∈ Finset.Icc 1 K, E_curr k ≤ L / (K : ℝ) + E_bar := by
    refine Filter.eventually_atTop.2 ⟨1, fun K hK ↦ ?_⟩
    have hKpos : (0 : ℝ) < K := Nat.cast_pos.2 hK
    have h1 := energy_avg_le_virtualQueue_div h_q_step hK
    have h2 : (Q (K + 1) - Q 1) / (K : ℝ) ≤ L / (K : ℝ) :=
      div_le_div_of_nonneg_right (by linarith [h_bound (K + 1)]) hKpos.le
    linarith
  have h_tend : Filter.Tendsto (fun K : ℕ ↦ L / (K : ℝ) + E_bar) Filter.atTop (nhds E_bar) := by
    have hdiv : Filter.Tendsto (fun K : ℕ ↦ L / (K : ℝ)) Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    simpa only [zero_add] using hdiv.add tendsto_const_nhds
  have h_cob : Filter.IsCoboundedUnder (fun x1 x2 : ℝ ↦ x1 ≤ x2) Filter.atTop
      (fun K : ℕ ↦ (1 / (K : ℝ)) * ∑ k ∈ Finset.Icc 1 K, E_curr k) := by
    refine Filter.isCoboundedUnder_le_of_eventually_le Filter.atTop (x := 0) ?_
    refine Filter.Eventually.of_forall fun K ↦ ?_
    exact mul_nonneg (by positivity) (Finset.sum_nonneg fun k _ ↦ h_nonneg k)
  calc Filter.limsup (fun K : ℕ ↦ (1 / (K : ℝ)) * ∑ k ∈ Finset.Icc 1 K, E_curr k)
        Filter.atTop
      ≤ Filter.limsup (fun K : ℕ ↦ L / (K : ℝ) + E_bar) Filter.atTop :=
        Filter.limsup_le_limsup h_ev h_cob h_tend.isBoundedUnder_le
    _ = E_bar := h_tend.limsup_eq

/-- Sample-path time-averaged energy constraint under Max-Weight scheduling. -/
theorem theorem_thm_4_samplePath
    {V E_l E_t E_bar D_bar_l D_bar_t : ℝ} {D_star : ℕ}
    (hV : 0 < V) (hEl : 0 < E_l) (hEt : 0 < E_t) (hEbar : 0 < E_bar)
    (hDl : 1 ≤ D_bar_l) (hDt : 1 ≤ D_bar_t)
    {W_l W_t : ℕ → ℝ} (hWl : Monotone W_l) (hWt : Monotone W_t)
    {h_n : ℕ → ℕ} {idle : ℕ → Bool} {u_l u_t u_e : ℕ → ℕ} {Q : ℕ → ℝ}
    (h_init_idle : idle 0 = true)
    (h_init_h : h_n 0 ≤ 2 * D_star)
    (h_q_step : ∀ k,
      Q (k + 1) = virtualQueueNext (Q k) E_bar (slotEnergy E_l E_t (u_l k) (u_t k)))
    (h_bin : ∀ k, u_l k + u_t k + u_e k ≤ 1)
    (h_idle_step : ∀ k, idle k = true → u_l k = 0 → u_t k = 0 →
      u_e k = 0 ∧ idle (k + 1) = true ∧ h_n (k + 1) = h_n k + 1)
    (h_elig_l : ∀ k, idle k = true → u_l k = 1 →
      0 ≤ localWeight (W_l (h_n k)) D_bar_l V E_l (Q k))
    (h_elig_t : ∀ k, idle k = true → u_t k = 1 →
      0 ≤ edgeWeight (W_t (h_n k)) D_bar_t V E_t (Q k))
    (h_round : ∀ k_start, idle k_start = true → (u_l k_start = 1 ∨ u_t k_start = 1) →
      ∃ d, 1 ≤ d ∧ d ≤ 2 * D_star ∧
        ∑ j ∈ Finset.range d, (u_l (k_start + j) + u_t (k_start + j)) ≤ D_star ∧
        idle (k_start + d) = true ∧ h_n (k_start + d) ≤ 2 * D_star) :
    Filter.limsup
      (fun K : ℕ ↦ (1 / (K : ℝ)) * ∑ k ∈ Finset.Icc 1 K, slotEnergy E_l E_t (u_l k) (u_t k))
      Filter.atTop ≤ E_bar :=
  energy_avg_limsup_le_of_virtualQueue_bound
    (fun k ↦ slotEnergy_nonneg hEl.le hEt.le (u_l k) (u_t k))
    h_q_step
    (virtualQueue_bounded_under_maxWeight hV hEl hEt hEbar hDl hDt hWl hWt
      h_init_idle h_init_h h_q_step h_bin h_idle_step h_elig_l h_elig_t h_round)

private theorem integrable_finset_sum_of {Ω : Type*} [MeasurableSpace Ω]
    {P : MeasureTheory.Measure Ω} {s : Finset ℕ} {f : ℕ → Ω → ℝ}
    (hf : ∀ k ∈ s, MeasureTheory.Integrable (f k) P) :
    MeasureTheory.Integrable (fun ω ↦ ∑ k ∈ s, f k ω) P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hf' : ∀ k ∈ s, MeasureTheory.Integrable (f k) P :=
      fun k hk ↦ hf k (Finset.mem_insert_of_mem hk)
    have hsum : (fun ω ↦ ∑ k ∈ insert a s, f k ω) = f a + fun ω ↦ ∑ k ∈ s, f k ω := by
      ext ω
      exact Finset.sum_insert ha
    rw [hsum]
    exact (hf a (Finset.mem_insert_self a s)).add (ih hf')

/-- Expected time-averaged energy constraint under Max-Weight scheduling. -/
theorem theorem_thm_4_expectation {Ω : Type*} [MeasurableSpace Ω] (P : MeasureTheory.Measure Ω)
    [MeasureTheory.IsProbabilityMeasure P]
    {V E_l E_t E_bar D_bar_l D_bar_t : ℝ} {D_star : ℕ}
    (hV : 0 < V) (hEl : 0 < E_l) (hEt : 0 < E_t) (hEbar : 0 < E_bar)
    (hDl : 1 ≤ D_bar_l) (hDt : 1 ≤ D_bar_t)
    {W_l W_t : ℕ → ℝ} (hWl : Monotone W_l) (hWt : Monotone W_t)
    {h_n : ℕ → Ω → ℕ} {idle : ℕ → Ω → Bool} {u_l u_t u_e : ℕ → Ω → ℕ} {Q : ℕ → Ω → ℝ}
    (h_Q0_int : MeasureTheory.Integrable (Q 0) P)
    (h_E_int : ∀ k, MeasureTheory.Integrable (fun ω ↦ slotEnergy E_l E_t (u_l k ω) (u_t k ω)) P)
    (h_init_idle : ∀ ω, idle 0 ω = true)
    (h_init_h : ∀ ω, h_n 0 ω ≤ 2 * D_star)
    (h_q_step : ∀ ω k,
      Q (k + 1) ω = virtualQueueNext (Q k ω) E_bar (slotEnergy E_l E_t (u_l k ω) (u_t k ω)))
    (h_bin : ∀ ω k, u_l k ω + u_t k ω + u_e k ω ≤ 1)
    (h_idle_step : ∀ ω k, idle k ω = true → u_l k ω = 0 → u_t k ω = 0 →
      u_e k ω = 0 ∧ idle (k + 1) ω = true ∧ h_n (k + 1) ω = h_n k ω + 1)
    (h_elig_l : ∀ ω k, idle k ω = true → u_l k ω = 1 →
      0 ≤ localWeight (W_l (h_n k ω)) D_bar_l V E_l (Q k ω))
    (h_elig_t : ∀ ω k, idle k ω = true → u_t k ω = 1 →
      0 ≤ edgeWeight (W_t (h_n k ω)) D_bar_t V E_t (Q k ω))
    (h_round : ∀ ω k_start, idle k_start ω = true → (u_l k_start ω = 1 ∨ u_t k_start ω = 1) →
      ∃ d, 1 ≤ d ∧ d ≤ 2 * D_star ∧
        ∑ j ∈ Finset.range d, (u_l (k_start + j) ω + u_t (k_start + j) ω) ≤ D_star ∧
        idle (k_start + d) ω = true ∧ h_n (k_start + d) ω ≤ 2 * D_star) :
    Filter.limsup
      (fun K : ℕ ↦ (1 / (K : ℝ)) *
        ∫ ω, (∑ k ∈ Finset.Icc 1 K, slotEnergy E_l E_t (u_l k ω) (u_t k ω)) ∂P)
      Filter.atTop ≤ E_bar := by
  let t_idle := Nat.ceil (max E_l E_t * (D_star : ℝ) / E_bar)
  let Q_thresh := (t_idle : ℝ) * E_bar +
    max (W_l (2 * D_star + t_idle) / (V * E_l * D_bar_l))
        (W_t (2 * D_star + t_idle) / (V * E_t * D_bar_t))
  let C : ℝ := max Q_thresh 0 + max E_l E_t * (D_star : ℝ)
  let L_fn : Ω → ℝ := fun ω ↦ max (Q 0 ω) C
  have hQ_bound : ∀ ω k, Q k ω ≤ L_fn ω := by
    intro ω k
    exact virtualQueue_bounded_under_maxWeight hV hEl hEt hEbar hDl hDt hWl hWt
      (h_init_idle ω) (h_init_h ω) (h_q_step ω) (h_bin ω) (h_idle_step ω)
      (h_elig_l ω) (h_elig_t ω) (h_round ω) k
  have hL_int : MeasureTheory.Integrable L_fn P :=
    h_Q0_int.sup (MeasureTheory.integrable_const C)
  let I_L : ℝ := ∫ ω, L_fn ω ∂P
  have h_ev : ∀ᶠ K : ℕ in Filter.atTop,
      (1 / (K : ℝ)) *
          ∫ ω, (∑ k ∈ Finset.Icc 1 K, slotEnergy E_l E_t (u_l k ω) (u_t k ω)) ∂P ≤
        I_L / (K : ℝ) + E_bar := by
    refine Filter.eventually_atTop.2 ⟨1, fun K hK ↦ ?_⟩
    have hKpos : (0 : ℝ) < K := Nat.cast_pos.2 hK
    have hK0 : (K : ℝ) ≠ 0 := hKpos.ne'
    have hsum_int : MeasureTheory.Integrable
        (fun ω ↦ ∑ k ∈ Finset.Icc 1 K, slotEnergy E_l E_t (u_l k ω) (u_t k ω)) P :=
      integrable_finset_sum_of fun k _ ↦ h_E_int k
    have h_pt : (fun ω ↦ ∑ k ∈ Finset.Icc 1 K, slotEnergy E_l E_t (u_l k ω) (u_t k ω)) ≤
        fun ω ↦ L_fn ω + (K : ℝ) * E_bar := by
      intro ω
      have h1 := energy_avg_le_virtualQueue_div (Q := fun k ↦ Q k ω) (h_q_step ω) hK
      have hQ1 : 0 ≤ Q 1 ω := by
        rw [h_q_step ω 0]
        exact virtualQueueNext_nonneg _ _ _
      have h2 : ∑ k ∈ Finset.Icc 1 K, slotEnergy E_l E_t (u_l k ω) (u_t k ω) ≤
          Q (K + 1) ω - Q 1 ω + (K : ℝ) * E_bar := by
        rw [one_div, inv_mul_eq_div, div_le_iff₀ hKpos] at h1
        have hmul : ((Q (K + 1) ω - Q 1 ω) / (K : ℝ) + E_bar) * (K : ℝ) =
            Q (K + 1) ω - Q 1 ω + (K : ℝ) * E_bar := by
          field_simp [hK0]
        linarith
      linarith [hQ_bound ω (K + 1)]
    have hrhs_int : MeasureTheory.Integrable (fun ω ↦ L_fn ω + (K : ℝ) * E_bar) P :=
      hL_int.add (MeasureTheory.integrable_const _)
    have hint_mono := MeasureTheory.integral_mono hsum_int hrhs_int h_pt
    have hint_add : ∫ ω, (L_fn ω + (K : ℝ) * E_bar) ∂P = I_L + (K : ℝ) * E_bar := by
      rw [MeasureTheory.integral_add hL_int (MeasureTheory.integrable_const _),
        MeasureTheory.integral_const, MeasureTheory.measureReal_def,
        MeasureTheory.IsProbabilityMeasure.measure_univ, ENNReal.toReal_one, one_smul]
    rw [hint_add] at hint_mono
    rw [one_div, inv_mul_eq_div, div_le_iff₀ hKpos]
    calc ∫ ω, (∑ k ∈ Finset.Icc 1 K, slotEnergy E_l E_t (u_l k ω) (u_t k ω)) ∂P
        ≤ I_L + (K : ℝ) * E_bar := hint_mono
      _ = (I_L / (K : ℝ) + E_bar) * (K : ℝ) := by field_simp [hK0]
  have h_tend : Filter.Tendsto (fun K : ℕ ↦ I_L / (K : ℝ) + E_bar) Filter.atTop (nhds E_bar) := by
    have hdiv : Filter.Tendsto (fun K : ℕ ↦ I_L / (K : ℝ)) Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    simpa only [zero_add] using hdiv.add tendsto_const_nhds
  have h_cob : Filter.IsCoboundedUnder (fun x1 x2 : ℝ ↦ x1 ≤ x2) Filter.atTop
      (fun K : ℕ ↦ (1 / (K : ℝ)) *
        ∫ ω, (∑ k ∈ Finset.Icc 1 K, slotEnergy E_l E_t (u_l k ω) (u_t k ω)) ∂P) := by
    refine Filter.isCoboundedUnder_le_of_eventually_le Filter.atTop (x := 0) ?_
    refine Filter.Eventually.of_forall fun K ↦ ?_
    refine mul_nonneg (by positivity) ?_
    refine MeasureTheory.integral_nonneg fun ω ↦ ?_
    exact Finset.sum_nonneg fun k _ ↦ slotEnergy_nonneg hEl.le hEt.le _ _
  calc Filter.limsup (fun K : ℕ ↦ (1 / (K : ℝ)) *
          ∫ ω, (∑ k ∈ Finset.Icc 1 K, slotEnergy E_l E_t (u_l k ω) (u_t k ω)) ∂P)
        Filter.atTop
      ≤ Filter.limsup (fun K : ℕ ↦ I_L / (K : ℝ) + E_bar) Filter.atTop :=
        Filter.limsup_le_limsup h_ev h_cob h_tend.isBoundedUnder_le
    _ = E_bar := h_tend.limsup_eq

/-- Non-vacuity witness showing all hypotheses of `virtualQueue_bounded_under_maxWeight` and
`theorem_thm_4_expectation` are jointly satisfiable on a periodic local-computing trajectory. -/
theorem exists_nondegenerate_maxWeight_trajectory :
    ∃ (h_n : ℕ → ℕ) (idle : ℕ → Bool) (u_l u_t u_e : ℕ → ℕ) (Q : ℕ → ℝ),
      idle 0 = true ∧
      h_n 0 ≤ 2 * 1 ∧
      (∀ k, Q (k + 1) = virtualQueueNext (Q k) (1 / 2 : ℝ) (slotEnergy 1 2 (u_l k) (u_t k))) ∧
      (∀ k, u_l k + u_t k + u_e k ≤ 1) ∧
      (∀ k, idle k = true → u_l k = 0 → u_t k = 0 →
        u_e k = 0 ∧ idle (k + 1) = true ∧ h_n (k + 1) = h_n k + 1) ∧
      (∀ k, idle k = true → u_l k = 1 →
        0 ≤ localWeight (h_n k : ℝ) 1 1 1 (Q k)) ∧
      (∀ k, idle k = true → u_t k = 1 →
        0 ≤ edgeWeight (h_n k : ℝ) 1 1 2 (Q k)) ∧
      (∀ k_start, idle k_start = true → (u_l k_start = 1 ∨ u_t k_start = 1) →
        ∃ d, 1 ≤ d ∧ d ≤ 2 * 1 ∧
          ∑ j ∈ Finset.range d, (u_l (k_start + j) + u_t (k_start + j)) ≤ 1 ∧
          idle (k_start + d) = true ∧ h_n (k_start + d) ≤ 2 * 1) ∧
      (∀ k, Q k ≤ (1 / 2 : ℝ)) := by
  let h_n : ℕ → ℕ := fun k ↦ if k = 0 ∨ k % 2 = 1 then 1 else 2
  let idle : ℕ → Bool := fun _ ↦ true
  let u_l : ℕ → ℕ := fun k ↦ if k % 2 = 0 then 1 else 0
  let u_t : ℕ → ℕ := fun _ ↦ 0
  let u_e : ℕ → ℕ := fun _ ↦ 0
  let Q : ℕ → ℝ := fun k ↦ if k % 2 = 0 then 0 else (1 / 2 : ℝ)
  refine ⟨h_n, idle, u_l, u_t, u_e, Q, rfl, by decide, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k
    dsimp only [Q, u_l, u_t]
    rcases Nat.mod_two_eq_zero_or_one k with hk | hk
    · have hk1 : (k + 1) % 2 = 1 := by omega
      simp [hk, hk1, virtualQueueNext_def, slotEnergy_def]
      norm_num
    · have hk1 : (k + 1) % 2 = 0 := by omega
      simp [hk, hk1, virtualQueueNext_def, slotEnergy_def]
  · intro k
    dsimp only [u_l, u_t, u_e]
    split_ifs <;> omega
  · intro k _ hul0 _
    dsimp only [u_l, u_t, u_e, idle, h_n] at hul0 ⊢
    have hmod : k % 2 = 1 := by
      by_cases h : k % 2 = 0
      · simp [h] at hul0
      · omega
    have hmod1 : (k + 1) % 2 = 0 := by omega
    refine ⟨rfl, rfl, ?_⟩
    simp [hmod, hmod1]
  · intro k _ hul1
    dsimp only [u_l, h_n, Q] at hul1 ⊢
    have hmod : k % 2 = 0 := by
      by_cases h : k % 2 = 0
      · exact h
      · simp [h] at hul1
    rw [localWeight_def]
    simp only [hmod, ↓reduceIte, mul_zero, sub_zero, div_one]
    split_ifs <;> norm_num
  · intro k _ hut1
    dsimp only [u_t] at hut1
    exact absurd hut1 (by decide)
  · intro k_start _ hact
    refine ⟨1, le_rfl, by decide, ?_, rfl, ?_⟩
    · dsimp only [u_l, u_t]
      simp only [Finset.range_one, Finset.sum_singleton, add_zero]
      split_ifs <;> omega
    · dsimp only [h_n]
      split_ifs <;> omega
  · intro k
    dsimp only [Q]
    split_ifs <;> norm_num

/-- Non-vacuity witness showing `maxWeightSchedule` assigns one device to offload and one to
local computing when two eligible devices compete for a single channel. -/
theorem exists_nondegenerate_maxWeightSchedule_split :
    let w_l : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 else 2
    let w_t : Fin 2 → ℝ := fun i ↦ if i = 0 then 3 else 2
    let u := maxWeightSchedule (Finset.univ : Finset (Fin 2)) w_l w_t 1
    u.1 0 = 0 ∧ u.2 0 = 1 ∧ u.1 1 = 1 ∧ u.2 1 = 0 := by
  intro w_l w_t u
  let u_l' : Fin 2 → ℕ := fun i ↦ if i = 0 then 0 else 1
  let u_t' : Fin 2 → ℕ := fun i ↦ if i = 0 then 1 else 0
  have hmw : linearWeightSum Finset.univ w_l w_t u_l' u_t' ≤
      linearWeightSum Finset.univ w_l w_t u.1 u.2 := by
    refine theorem_thm_MW Finset.univ w_l w_t 1 u_l' u_t' ?_ ?_
    · intro n
      fin_cases n <;> simp [u_l', u_t']
    · simp [u_t']
  have h0 : u.1 0 ≤ 1 ∧ u.2 0 ≤ 1 ∧ u.1 0 + u.2 0 ≤ 1 :=
    maxWeightSchedule_binary Finset.univ w_l w_t 1 0
  have h1 : u.1 1 ≤ 1 ∧ u.2 1 ≤ 1 ∧ u.1 1 + u.2 1 ≤ 1 :=
    maxWeightSchedule_binary Finset.univ w_l w_t 1 1
  have hchan : ∑ n ∈ Finset.univ, u.2 n ≤ 1 :=
    maxWeightSchedule_channel_bound Finset.univ w_l w_t 1
  rw [Fin.sum_univ_two] at hchan
  rw [linearWeightSum_def, linearWeightSum_def, Fin.sum_univ_two, Fin.sum_univ_two] at hmw
  dsimp only [w_l, w_t, u_l', u_t'] at hmw
  norm_num at hmw
  have hu20 : u.2 0 = 1 := by
    have : (u.1 0 : ℝ) + (u.2 0 : ℝ) ≤ 1 := by exact_mod_cast h0.2.2
    have : (u.1 1 : ℝ) + (u.2 1 : ℝ) ≤ 1 := by exact_mod_cast h1.2.2
    by_contra hne
    have hlt : u.2 0 = 0 := by omega
    simp only [hlt, Nat.cast_zero, mul_zero] at hmw
    linarith
  have hu10 : u.1 0 = 0 := by omega
  have hu21 : u.2 1 = 0 := by omega
  have hu11 : u.1 1 = 1 := by
    simp only [hu10, hu20, hu21, Nat.cast_zero, Nat.cast_one] at hmw
    have hgt : u.1 1 ≠ 0 := by
      intro hz
      simp only [hz, Nat.cast_zero] at hmw
      linarith
    omega
  exact ⟨hu10, hu20, hu11, hu21⟩

end

end

end Papers.arxiv_2310_18895
