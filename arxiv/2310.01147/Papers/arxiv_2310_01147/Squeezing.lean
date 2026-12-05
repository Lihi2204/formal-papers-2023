module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bernd Gärtner, Vishwas Kalani, Meghana M.
   Reddy, Wouter Meulemans, Bettina Speckmann, Miloš Stojaković, "Optimizing Symbol Visibility
   through Displacement", arXiv:2310.01147, https://arxiv.org/abs/2310.01147, DOI:
   https://doi.org/10.1016/j.amc.2025.129529. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Cslib.Algorithms.Lean.TimeM
public import Papers.arxiv_2310_01147.Preliminaries
public import Papers.arxiv_2310_01147.StaircaseLP

import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Section 4: The `O(n log n)` Squeezing Approximation Algorithm

This module formalizes Theorem 1 (`thm:main_approx`, `main.tex:342-373`) of `arXiv:2310.01147`:
for any strip of width `1 < w ≤ 2` and arbitrary height `h > 1` with `n ≥ 2` squares and
`k = (n - 1) / (h - 1)`, the squeezing algorithm constructs in `O(n log n)` time (tracked via
`Cslib.Algorithms.Lean.TimeM`) a layout achieving gap at least
`γ⋆ * (1/2 - 3w / ((w - 1) * k))`, which for `w = 2` specializes to `γ⋆ * (1/2 - 6 / k)`.

## Main definitions

- `bucketOf`: rounds each `y_i` to bucket index `⌊y_i + 1/2⌋₊` (`main.tex:347`).
- `bucketInstance`: height-`2` sub-instance obtained by vertically shifting bucket `b`.
- `squeezingAlgorithm`: `TimeM ℕ`-tracked `O(n log n)` squeezing algorithm solving each
  nonempty bucket via `solveLPWaterFill` and alternating left/right squeezed staircases.

## Main results

- `squeezingAlgorithm_time`: runtime is at most `n * ⌈log₂ n⌉ + 6 * n` (independent of `h`).
- `squeezingAlgorithm_gap_ge` (Theorem 1 `thm:main_approx`, `main.tex:342-344`):
  achieves gap at least `γ⋆ * (1 / 2 - 3 * w / ((w - 1) * k))`.
- `main_approx_w2`: specialization to width `w = 2` with explicit absolute constant `6`,
  yielding gap at least `γ⋆ * (1 / 2 - 6 / k)`.
-/

public section

namespace Papers.arxiv_2310_01147

open Cslib.Algorithms.Lean

section Bucketing

variable {n : ℕ} (inst : StripInstance n)

/-- Bucket index `⌊y_i + 1/2⌋₊` of square `i` (rounding up on half-integer ties, `main.tex:347`). -/
noncomputable def bucketOf (i : Fin n) : ℕ :=
  Nat.floor (inst.y i + 1 / 2)

/-- Every bucket index is at least `1`. -/
theorem one_le_bucketOf (i : Fin n) : 1 ≤ bucketOf inst i :=
  Nat.le_floor (by norm_num; linarith [inst.hy_lo i])

/-- Every bucket index is at most `⌊h⌋₊`. -/
theorem bucketOf_le_floor_h (i : Fin n) : bucketOf inst i ≤ Nat.floor inst.h :=
  Nat.floor_mono (by linarith [inst.hy_hi i])

/-- `bucketOf` is monotone in square index `i`. -/
theorem bucketOf_mono : Monotone (bucketOf inst) := fun _ _ hab ↦
  Nat.floor_mono (by linarith [inst.hy_strictMono.monotone hab])

/-- Lower bound on `y_i` within its bucket: `b - 1/2 ≤ y_i`. -/
theorem bucketOf_sub_half_le (i : Fin n) : (bucketOf inst i : ℝ) - 1 / 2 ≤ inst.y i := by
  have h := Nat.floor_le (by linarith [inst.hy_lo i] : 0 ≤ inst.y i + 1 / 2)
  unfold bucketOf
  linarith

/-- Upper bound on `y_i` within its bucket: `y_i < b + 1/2`. -/
theorem y_lt_bucketOf_add_half (i : Fin n) : inst.y i < (bucketOf inst i : ℝ) + 1 / 2 := by
  have h := Nat.lt_floor_add_one (inst.y i + 1 / 2)
  unfold bucketOf
  linarith

/-- Squares in buckets at distance `≥ 2` do not overlap vertically. -/
theorem y_add_one_lt_of_bucket_sep {i j : Fin n} (hsep : bucketOf inst i + 2 ≤ bucketOf inst j) :
    inst.y i + 1 < inst.y j := by
  have h1 := y_lt_bucketOf_add_half inst i
  have h2 := bucketOf_sub_half_le inst j
  have hcast : (bucketOf inst i : ℝ) + 2 ≤ (bucketOf inst j : ℝ) := by exact_mod_cast hsep
  linarith

/-- The set of indices belonging to bucket `b`. -/
noncomputable def bucketIndices (b : ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun i ↦ bucketOf inst i = b

/-- The set of nonempty bucket indices. -/
noncomputable def activeBuckets : Finset ℕ :=
  Finset.univ.image (bucketOf inst)

/-- `activeBuckets` is nonempty whenever `0 < n`. -/
theorem activeBuckets_nonempty (hn : 0 < n) : (activeBuckets inst).Nonempty :=
  ⟨bucketOf inst ⟨0, hn⟩, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩

/-- Order-preserving enumeration `Fin m_b → Fin n` of the squares in bucket `b`. -/
noncomputable def bucketEnum (b : ℕ) : Fin (bucketIndices inst b).card → Fin n :=
  fun a ↦ ((bucketIndices inst b).orderIsoOfFin rfl a).1

/-- `bucketEnum` is strictly increasing. -/
theorem bucketEnum_strictMono (b : ℕ) : StrictMono (bucketEnum inst b) :=
  fun _ _ hab ↦ ((bucketIndices inst b).orderIsoOfFin rfl).strictMono hab

/-- Every element enumerated by `bucketEnum inst b` belongs to bucket `b`. -/
theorem bucketOf_bucketEnum (b : ℕ) (a : Fin (bucketIndices inst b).card) :
    bucketOf inst (bucketEnum inst b a) = b :=
  (Finset.mem_filter.mp ((bucketIndices inst b).orderIsoOfFin rfl a).2).2

/-- Height-`2` sub-instance obtained by vertically shifting bucket `b` by `-(b - 1)`. -/
noncomputable def bucketInstance (b : ℕ) : StripInstance (bucketIndices inst b).card where
  w := inst.w
  h := 2
  y a := inst.y (bucketEnum inst b a) - ((b : ℝ) - 1)
  hw_gt := inst.hw_gt
  hw_le := inst.hw_le
  hh_gt := by norm_num
  hy_strictMono := fun _ _ hab ↦ by
    linarith [inst.hy_strictMono (bucketEnum_strictMono inst b hab)]
  hy_lo a := by
    have hb := bucketOf_bucketEnum inst b a
    have hlo := bucketOf_sub_half_le inst (bucketEnum inst b a)
    rw [hb] at hlo
    linarith
  hy_hi a := by
    have hb := bucketOf_bucketEnum inst b a
    have hhi := y_lt_bucketOf_add_half inst (bucketEnum inst b a)
    rw [hb] at hhi
    linarith

/-- Inverse map locating a square `i` within bucket `b` given `bucketOf inst i = b`. -/
noncomputable def bucketPosAt (i : Fin n) (b : ℕ) (hb : bucketOf inst i = b) :
    Fin (bucketIndices inst b).card :=
  ((bucketIndices inst b).orderIsoOfFin rfl).symm
    ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hb⟩⟩

/-- Inverse map locating a square `i` within its own bucket's enumeration. -/
noncomputable def bucketPos (i : Fin n) : Fin (bucketIndices inst (bucketOf inst i)).card :=
  bucketPosAt inst i (bucketOf inst i) rfl

/-- `bucketEnum` followed by `bucketPosAt` recovers `i`. -/
theorem bucketEnum_bucketPosAt (i : Fin n) (b : ℕ) (hb : bucketOf inst i = b) :
    bucketEnum inst b (bucketPosAt inst i b hb) = i := by
  unfold bucketEnum bucketPosAt
  simp

/-- `bucketEnum` followed by `bucketPos` recovers `i`. -/
theorem bucketEnum_bucketPos (i : Fin n) :
    bucketEnum inst (bucketOf inst i) (bucketPos inst i) = i :=
  bucketEnum_bucketPosAt inst i (bucketOf inst i) rfl

/-- `bucketPosAt` has the same `.val` as `bucketPos`. -/
theorem bucketPosAt_val_eq (i : Fin n) (b : ℕ) (hb : bucketOf inst i = b) :
    (bucketPosAt inst i b hb).1 = (bucketPos inst i).1 := by
  subst hb; rfl

/-- `bucketPosAt` is strictly monotone within the same bucket. -/
theorem bucketPosAt_lt_of_lt {i j : Fin n} {b : ℕ}
    (hbi : bucketOf inst i = b) (hbj : bucketOf inst j = b) (hij : i < j) :
    bucketPosAt inst i b hbi < bucketPosAt inst j b hbj := by
  by_contra hge
  push Not at hge
  have hle := (bucketEnum_strictMono inst b).monotone hge
  rw [bucketEnum_bucketPosAt inst i b hbi, bucketEnum_bucketPosAt inst j b hbj] at hle
  exact not_lt_of_ge hle hij

/-- `bucketPos` is strictly monotone within the same bucket. -/
theorem bucketPos_lt_of_lt {i j : Fin n} (hb : bucketOf inst i = bucketOf inst j) (hij : i < j) :
    (bucketPos inst i).1 < (bucketPos inst j).1 := by
  have h1 := bucketPosAt_lt_of_lt inst rfl hb.symm hij
  rw [← bucketPosAt_val_eq inst j (bucketOf inst i) hb.symm]
  exact Fin.lt_def.mp h1

/-- Exact LP optimum of bucket `b` (or `2` if the bucket has fewer than `2` squares). -/
noncomputable def bucketOptGap (b : ℕ) : ℝ :=
  if h2 : 2 ≤ (bucketIndices inst b).card then
    (solveLPWaterFill (bucketInstance inst b) h2).ret.1
  else 2

/-- Every bucket's optimal gap is an upper bound on `inst.supGap`. -/
theorem supGap_le_bucketOptGap (hn : 0 < n) (b : ℕ) :
    inst.supGap hn ≤ bucketOptGap inst b := by
  unfold bucketOptGap
  split_ifs with h2
  · rw [solveLPWaterFill_eq_supGap (by simp [bucketInstance]) h2]
    apply inst.supGap_le hn
    intro L
    have hres := L.gap_le_restrict (inst' := bucketInstance inst b) hn (by omega)
      (bucketEnum inst b) (bucketEnum_strictMono inst b).injective rfl ((b : ℝ) - 1) (fun _ ↦ rfl)
    exact le_trans hres ((L.restrict _ _ _).gap_le_supGap (by omega))
  · exact inst.supGap_le hn fun L ↦ L.gap_le_two hn

/-- Smallest bucket optimal gap `δ = min_{b ∈ activeBuckets} δ_b` (`main.tex:349`). -/
noncomputable def minBucketGap (hn : 0 < n) : ℝ :=
  (activeBuckets inst).inf' (activeBuckets_nonempty inst hn) (bucketOptGap inst)

/-- `inst.supGap hn ≤ minBucketGap inst hn`. -/
theorem supGap_le_minBucketGap (hn : 0 < n) : inst.supGap hn ≤ minBucketGap inst hn := by
  unfold minBucketGap
  rw [Finset.le_inf'_iff]
  intro b _
  exact supGap_le_bucketOptGap inst hn b

/-- `minBucketGap` is strictly positive. -/
theorem minBucketGap_pos (hn : 0 < n) : 0 < minBucketGap inst hn :=
  lt_of_lt_of_le (inst.supGap_pos hn) (supGap_le_minBucketGap inst hn)

/-- Pigeonhole bound (`main.tex:349`): when `h ≥ 2` and `k = (n - 1) / (h - 1) > 6`,
`minBucketGap inst < 3 * w / k`. -/
theorem minBucketGap_lt_of_large_k (hn : 2 ≤ n) (hh : 2 ≤ inst.h)
    (hk : 6 < ((n - 1 : ℕ) : ℝ) / (inst.h - 1)) :
    minBucketGap inst (by omega) < 3 * inst.w / (((n - 1 : ℕ) : ℝ) / (inst.h - 1)) := by
  set k : ℝ := ((n - 1 : ℕ) : ℝ) / (inst.h - 1)
  have hh1 : 0 < inst.h - 1 := by linarith
  have hk_pos : 0 < k := by linarith
  have hsum_card : ∑ b ∈ activeBuckets inst, (bucketIndices inst b).card = n := by
    have hfib := Finset.card_eq_sum_card_fiberwise (f := bucketOf inst)
      (s := (Finset.univ : Finset (Fin n))) (t := activeBuckets inst)
      (fun i _ ↦ Finset.mem_image_of_mem _ (Finset.mem_univ i))
    simpa [bucketIndices] using hfib.symm
  have hcard_active : (activeBuckets inst).card ≤ Nat.floor inst.h := by
    have hsub : activeBuckets inst ⊆ Finset.Icc 1 (Nat.floor inst.h) := by
      intro b hb
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hb
      exact Finset.mem_Icc.mpr ⟨one_le_bucketOf inst i, bucketOf_le_floor_h inst i⟩
    have hle := Finset.card_le_card hsub
    simpa using hle
  -- Pigeonhole: some active bucket b★ has card * |activeBuckets| ≥ n.
  have hex : ∃ b ∈ activeBuckets inst,
      n ≤ (activeBuckets inst).card * (bucketIndices inst b).card := by
    by_contra hall
    push Not at hall
    have hlt : ∑ b ∈ activeBuckets inst, (bucketIndices inst b).card * (activeBuckets inst).card <
        ∑ _b ∈ activeBuckets inst, n := by
      apply Finset.sum_lt_sum_of_nonempty (activeBuckets_nonempty inst (by omega))
      intro b hb
      have := hall b hb
      linarith [mul_comm (activeBuckets inst).card (bucketIndices inst b).card]
    rw [← Finset.sum_mul, hsum_card, Finset.sum_const, smul_eq_mul, mul_comm] at hlt
    exact lt_irrefl _ hlt
  obtain ⟨b, hb_mem, hb_card⟩ := hex
  have hfloor_le : (Nat.floor inst.h : ℝ) ≤ 2 * (inst.h - 1) := by
    have := Nat.floor_le (by linarith : 0 ≤ inst.h)
    linarith
  have hcard_pos : 0 < (activeBuckets inst).card :=
    Finset.card_pos.mpr (activeBuckets_nonempty inst (by omega))
  have hmb_real : k / 2 < ((bucketIndices inst b).card : ℝ) := by
    have h1 : (n : ℝ) ≤ ((activeBuckets inst).card : ℝ) * ((bucketIndices inst b).card : ℝ) := by
      exact_mod_cast hb_card
    have h2 : ((activeBuckets inst).card : ℝ) ≤ 2 * (inst.h - 1) :=
      le_trans (Nat.cast_le.mpr hcard_active) hfloor_le
    have h3 : (n : ℝ) ≤ 2 * (inst.h - 1) * ((bucketIndices inst b).card : ℝ) := by
      nlinarith [(Nat.cast_nonneg (bucketIndices inst b).card :
        (0 : ℝ) ≤ ((bucketIndices inst b).card : ℝ))]
    have hn_gt : ((n - 1 : ℕ) : ℝ) < (n : ℝ) := by
      rw [Nat.cast_sub (by omega), Nat.cast_one]; linarith
    have hk_eq : k * (inst.h - 1) = ((n - 1 : ℕ) : ℝ) := div_mul_cancel₀ _ (ne_of_gt hh1)
    nlinarith
  have hmb_ge : 2 ≤ (bucketIndices inst b).card := by
    by_contra hlt
    push Not at hlt
    have : ((bucketIndices inst b).card : ℝ) ≤ 1 := by
      exact_mod_cast (by omega : (bucketIndices inst b).card ≤ 1)
    linarith
  have hmb_sub : k / 3 < (((bucketIndices inst b).card - 1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
    linarith
  have hbd_b : bucketOptGap inst b ≤ inst.w / (((bucketIndices inst b).card - 1 : ℕ) : ℝ) := by
    unfold bucketOptGap
    simp only [hmb_ge, ↓reduceDIte]
    rw [solveLPWaterFill_eq_supGap (by simp [bucketInstance]) hmb_ge]
    apply (bucketInstance inst b).supGap_le (by omega)
    intro L
    have h := gap_le_of_pointStabbed (by simp [bucketInstance]) hmb_ge L
    simpa [bucketInstance] using h
  have hmin_le : minBucketGap inst (by omega) ≤ bucketOptGap inst b :=
    Finset.inf'_le (bucketOptGap inst) hb_mem
  have hdiv_lt : inst.w / (((bucketIndices inst b).card - 1 : ℕ) : ℝ) < 3 * inst.w / k := by
    have hw_pos : 0 < inst.w := by linarith [inst.hw_gt]
    have hden_pos : (0 : ℝ) < (((bucketIndices inst b).card - 1 : ℕ) : ℝ) :=
      Nat.cast_pos.mpr (by omega)
    rw [div_lt_div_iff₀ hden_pos hk_pos]
    nlinarith
  linarith

end Bucketing

section SqueezingConstruction

variable {n : ℕ} (inst : StripInstance n)

/-- Solve all active buckets in `TimeM ℕ` and return the minimum bucket optimal gap. -/
noncomputable def solveAllBucketsTime (bs : List ℕ) : TimeM ℕ PUnit :=
  match bs with
  | [] => pure ()
  | b :: rest => do
    if h2 : 2 ≤ (bucketIndices inst b).card then
      let _ ← solveLPWaterFill (bucketInstance inst b) h2
      solveAllBucketsTime rest
    else
      TimeM.tick 1
      solveAllBucketsTime rest

/-- Runtime of `solveAllBucketsTime` over a list of buckets `bs`:
at most `∑ b ∈ bs, (m_b * ⌈log₂ n⌉ + 3 * m_b + 1)`. -/
private theorem solveAllBucketsTime_le (bs : List ℕ) :
    (solveAllBucketsTime inst bs).time ≤
      (bs.map fun b ↦ (bucketIndices inst b).card * Nat.clog 2 n +
        3 * (bucketIndices inst b).card + 1).sum := by
  induction bs with
  | nil => simp [solveAllBucketsTime]
  | cons b rest ih =>
    simp only [solveAllBucketsTime, List.map_cons, List.sum_cons]
    split_ifs with h2
    · simp only [TimeM.time_bind]
      have ht := solveLPWaterFill_time (bucketInstance inst b) h2
      have hcard_le : (bucketIndices inst b).card ≤ n := by
        simpa using Finset.card_le_univ (bucketIndices inst b)
      have hclog_le : Nat.clog 2 ((bucketIndices inst b).card - 1) ≤ Nat.clog 2 n :=
        Nat.clog_monotone 2 (by omega)
      have hmul_le : ((bucketIndices inst b).card - 1) * Nat.clog 2
          ((bucketIndices inst b).card - 1) ≤ (bucketIndices inst b).card * Nat.clog 2 n :=
        Nat.mul_le_mul (by omega) hclog_le
      omega
    · simp only [TimeM.time_bind, TimeM.time_tick]
      omega

/-- Squeezed layout for the main regime `δ < (w - 1) / 2` (`main.tex:351-372`):
even buckets are scaled by `α = (W - δ) / (2W)` and aligned left (up-right);
odd buckets are scaled by `α` and aligned right (up-left). -/
noncomputable def squeezedLayout (hn : 2 ≤ n)
    (hsmall : minBucketGap inst (by omega) < (inst.w - 1) / 2) : Layout inst :=
  let δ : ℝ := minBucketGap inst (by omega)
  let W : ℝ := inst.w - 1
  let α : ℝ := (W - δ) / (2 * W)
  let η : ℝ := δ ^ 2 / (2 * W)
  have hW : 0 < W := by linarith [inst.hw_gt]
  have hδ : 0 < δ := minBucketGap_pos inst (by omega)
  have hη : 0 < η := div_pos (sq_pos_of_pos hδ) (by linarith)
  have hα0 : 0 < α := div_pos (by linarith) (by linarith)
  have hα_half : α < 1 / 2 := by
    rw [show α = (W - δ) / (2 * W) from rfl, div_lt_div_iff₀ (by linarith) two_pos]
    linarith
  { x := fun i ↦
      let b := bucketOf inst i
      if h2 : 2 ≤ (bucketIndices inst b).card then
        let sol := (solveLPWaterFill (bucketInstance inst b) h2).ret
        let Lb := staircaseOfLP (bucketInstance inst b) h2 sol.2 sol.1
          (solveLPWaterFill_feasible (bucketInstance inst b) h2) η hη
        let off := α * (Lb.x (bucketPos inst i) - 1 / 2)
        if b % 2 = 0 then 1 / 2 + off else (inst.w - 1 / 2) - off
      else
        if b % 2 = 0 then 1 / 2 else inst.w - 1 / 2
    rank := Equiv.refl (Fin n)
    hx_lo := fun i ↦ by
      dsimp only
      split_ifs with h2 heven heven2
      · let sol := (solveLPWaterFill (bucketInstance inst (bucketOf inst i)) h2).ret
        let Lb := staircaseOfLP (bucketInstance inst (bucketOf inst i)) h2 sol.2 sol.1
          (solveLPWaterFill_feasible _ h2) η hη
        have hLb_lo := Lb.hx_lo (bucketPos inst i)
        have hnonneg : 0 ≤ α * (Lb.x (bucketPos inst i) - 1 / 2) :=
          mul_nonneg (le_of_lt hα0) (by linarith)
        linarith
      · let sol := (solveLPWaterFill (bucketInstance inst (bucketOf inst i)) h2).ret
        let Lb := staircaseOfLP (bucketInstance inst (bucketOf inst i)) h2 sol.2 sol.1
          (solveLPWaterFill_feasible _ h2) η hη
        have hLb_hi := Lb.hx_hi (bucketPos inst i)
        have hw_bi : (bucketInstance inst (bucketOf inst i)).w = inst.w := rfl
        rw [hw_bi] at hLb_hi
        have hoff : α * (Lb.x (bucketPos inst i) - 1 / 2) ≤ α * W :=
          mul_le_mul_of_nonneg_left (by linarith) (le_of_lt hα0)
        have hαW : α * W ≤ W := by nlinarith
        linarith
      · exact le_rfl
      · linarith [inst.hw_gt]
    hx_hi := fun i ↦ by
      dsimp only
      split_ifs with h2 heven heven2
      · let sol := (solveLPWaterFill (bucketInstance inst (bucketOf inst i)) h2).ret
        let Lb := staircaseOfLP (bucketInstance inst (bucketOf inst i)) h2 sol.2 sol.1
          (solveLPWaterFill_feasible _ h2) η hη
        have hLb_hi := Lb.hx_hi (bucketPos inst i)
        have hw_bi : (bucketInstance inst (bucketOf inst i)).w = inst.w := rfl
        rw [hw_bi] at hLb_hi
        have hoff : α * (Lb.x (bucketPos inst i) - 1 / 2) ≤ α * W :=
          mul_le_mul_of_nonneg_left (by linarith) (le_of_lt hα0)
        have hαW : α * W ≤ W := by nlinarith
        linarith
      · let sol := (solveLPWaterFill (bucketInstance inst (bucketOf inst i)) h2).ret
        let Lb := staircaseOfLP (bucketInstance inst (bucketOf inst i)) h2 sol.2 sol.1
          (solveLPWaterFill_feasible _ h2) η hη
        have hLb_lo := Lb.hx_lo (bucketPos inst i)
        have hnonneg : 0 ≤ α * (Lb.x (bucketPos inst i) - 1 / 2) :=
          mul_nonneg (le_of_lt hα0) (by linarith)
        linarith
      · linarith [inst.hw_gt]
      · exact le_rfl }

/-- Helper: explicit `x`-coordinate formula in `squeezedLayout` for any square `i` in a bucket `b`
with at least `2` squares. -/
private theorem squeezedLayout_x_eq (hn : 2 ≤ n)
    (hsmall : minBucketGap inst (by omega) < (inst.w - 1) / 2) {i : Fin n} {b : ℕ}
    (hb : bucketOf inst i = b) (h2 : 2 ≤ (bucketIndices inst b).card) :
    let δ : ℝ := minBucketGap inst (by omega)
    let W : ℝ := inst.w - 1
    let α : ℝ := (W - δ) / (2 * W)
    let η : ℝ := δ ^ 2 / (2 * W)
    let hη : 0 < η := div_pos (sq_pos_of_pos (minBucketGap_pos inst (by omega)))
      (by linarith [inst.hw_gt])
    let sol := (solveLPWaterFill (bucketInstance inst b) h2).ret
    let Lb := staircaseOfLP (bucketInstance inst b) h2 sol.2 sol.1
      (solveLPWaterFill_feasible (bucketInstance inst b) h2) η hη
    (squeezedLayout inst hn hsmall).x i =
      if b % 2 = 0 then 1 / 2 + α * (Lb.x (bucketPosAt inst i b hb) - 1 / 2)
      else (inst.w - 1 / 2) - α * (Lb.x (bucketPosAt inst i b hb) - 1 / 2) := by
  subst hb
  unfold squeezedLayout
  dsimp only
  simp only [h2, ↓reduceDIte]
  rfl

/-- Helper: every even-bucket square in `squeezedLayout` lies in `[1/2, 1/2 + α W]`,
and every odd-bucket square lies in `[1/2 + (1 - α) W, 1/2 + W]`. -/
private theorem squeezedLayout_x_bounds (hn : 2 ≤ n)
    (hsmall : minBucketGap inst (by omega) < (inst.w - 1) / 2) (i : Fin n) :
    let δ : ℝ := minBucketGap inst (by omega)
    let W : ℝ := inst.w - 1
    let α : ℝ := (W - δ) / (2 * W)
    ((bucketOf inst i) % 2 = 0 → (squeezedLayout inst hn hsmall).x i ≤ 1 / 2 + α * W) ∧
    ((bucketOf inst i) % 2 ≠ 0 → 1 / 2 + (1 - α) * W ≤ (squeezedLayout inst hn hsmall).x i) := by
  set δ : ℝ := minBucketGap inst (by omega)
  set W : ℝ := inst.w - 1
  set α : ℝ := (W - δ) / (2 * W)
  have hW : 0 < W := by linarith [inst.hw_gt]
  have hδ : 0 < δ := minBucketGap_pos inst (by omega)
  have hα0 : 0 < α := div_pos (by linarith) (by linarith)
  have hα_le : α ≤ 1 / 2 := by
    rw [show α = (W - δ) / (2 * W) from rfl, div_le_div_iff₀ (by linarith) two_pos]
    linarith
  set η : ℝ := δ ^ 2 / (2 * W)
  have hη : 0 < η := div_pos (sq_pos_of_pos hδ) (by linarith)
  constructor
  · intro hev
    unfold squeezedLayout
    dsimp only
    split_ifs with h2
    · let sol := (solveLPWaterFill (bucketInstance inst (bucketOf inst i)) h2).ret
      let Lb := staircaseOfLP (bucketInstance inst (bucketOf inst i)) h2 sol.2 sol.1
        (solveLPWaterFill_feasible _ h2) η hη
      have hhi := Lb.hx_hi (bucketPos inst i)
      have hw_bi : (bucketInstance inst (bucketOf inst i)).w = inst.w := rfl
      rw [hw_bi] at hhi
      have : α * (Lb.x (bucketPos inst i) - 1 / 2) ≤ α * W :=
        mul_le_mul_of_nonneg_left (by linarith) (le_of_lt hα0)
      linarith
    · nlinarith
  · intro hodd
    unfold squeezedLayout
    dsimp only
    split_ifs with h2
    · let sol := (solveLPWaterFill (bucketInstance inst (bucketOf inst i)) h2).ret
      let Lb := staircaseOfLP (bucketInstance inst (bucketOf inst i)) h2 sol.2 sol.1
        (solveLPWaterFill_feasible _ h2) η hη
      have hhi := Lb.hx_hi (bucketPos inst i)
      have hw_bi : (bucketInstance inst (bucketOf inst i)).w = inst.w := rfl
      rw [hw_bi] at hhi
      have : α * (Lb.x (bucketPos inst i) - 1 / 2) ≤ α * W :=
        mul_le_mul_of_nonneg_left (by linarith) (le_of_lt hα0)
      linarith
    · nlinarith

/-- Gap lower bound for `squeezedLayout` (`main.tex:370-372`):
every square achieves gap at least `δ * (1/2 - 3δ / (4W))`. -/
theorem squeezedLayout_gap_ge (hn : 2 ≤ n)
    (hsmall : minBucketGap inst (by omega) < (inst.w - 1) / 2) :
    let δ := minBucketGap inst (by omega)
    let W := inst.w - 1
    δ * (1 / 2 - 3 * δ / (4 * W)) ≤ (squeezedLayout inst hn hsmall).gap (by omega) := by
  set δ := minBucketGap inst (by omega)
  set W := inst.w - 1
  set α := (W - δ) / (2 * W)
  set η := δ ^ 2 / (2 * W)
  let L := squeezedLayout inst hn hsmall
  have hW : 0 < W := by linarith [inst.hw_gt]
  have hδ : 0 < δ := minBucketGap_pos inst (by omega)
  have hη : 0 < η := div_pos (sq_pos_of_pos hδ) (by linarith)
  have hα0 : 0 < α := div_pos (by linarith) (by linarith)
  have hα_half : α < 1 / 2 := by
    rw [show α = (W - δ) / (2 * W) from rfl, div_lt_div_iff₀ (by linarith) two_pos]
    linarith
  have hsep_eq : (1 - 2 * α) * W = δ := by
    simp only [α]; field_simp; ring
  have htarget_le_δ : δ * (1 / 2 - 3 * δ / (4 * W)) ≤ δ := by
    have hnonneg : 0 ≤ 3 * δ / (4 * W) := div_nonneg (by linarith) (by linarith)
    nlinarith
  have htarget_le_α : δ * (1 / 2 - 3 * δ / (4 * W)) ≤ α * (δ - η) := by
    have h1 : α * (δ - η) = δ * ((W - δ) / (2 * W)) - α * (δ ^ 2 / (2 * W)) := by
      simp only [α, η]; ring
    have h2 : α * (δ ^ 2 / (2 * W)) ≤ (1 / 2) * (δ ^ 2 / (2 * W)) :=
      mul_le_mul_of_nonneg_right (le_of_lt hα_half) (div_nonneg (sq_nonneg δ) (by linarith))
    have h3 : δ * ((W - δ) / (2 * W)) - (1 / 2) * (δ ^ 2 / (2 * W)) =
        δ * (1 / 2 - 3 * δ / (4 * W)) := by field_simp; ring
    linarith
  rw [L.le_gap_iff (by omega)]
  intro i
  set b := bucketOf inst i
  have hBot : L.visibleBottomLen i = 1 :=
    L.visibleBottomLen_eq_one_of_forall fun j hbj hyj ↦ by
      rw [L.behind_iff] at hbj
      have hij : i < j := by simpa [L, squeezedLayout] using hbj
      exfalso; linarith [inst.hy_strictMono hij]
  -- Helper: horizontal separation ≥ δ between bucket b and bucket b + 1.
  have hcross_even : b % 2 = 0 → ∀ j : Fin n, bucketOf inst j = b + 1 →
      L.x i + δ ≤ L.x j := by
    intro hev j hbj
    have hi_le := (squeezedLayout_x_bounds inst hn hsmall i).1 hev
    have hj_ge := (squeezedLayout_x_bounds inst hn hsmall j).2 (by omega)
    linarith
  have hcross_odd : b % 2 ≠ 0 → ∀ j : Fin n, bucketOf inst j = b + 1 →
      L.x j + δ ≤ L.x i := by
    intro hodd j hbj
    have hi_ge := (squeezedLayout_x_bounds inst hn hsmall i).2 hodd
    have hj_le := (squeezedLayout_x_bounds inst hn hsmall j).1 (by omega)
    linarith
  -- Check whether i is the top square of its bucket or has a next square in the same bucket.
  let pos := bucketPos inst i
  by_cases hnext_in_bucket : pos.1 + 1 < (bucketIndices inst b).card
  · -- Non-top square in bucket b (so card ≥ 2).
    have h2 : 2 ≤ (bucketIndices inst b).card := by omega
    let jnext : Fin n := bucketEnum inst b ⟨pos.1 + 1, hnext_in_bucket⟩
    have hjnext_b : bucketOf inst jnext = b := bucketOf_bucketEnum inst b _
    have hij_next : i < jnext := by
      have h1 : bucketEnum inst b pos = i := bucketEnum_bucketPos inst i
      rw [← h1]
      exact bucketEnum_strictMono inst b (Fin.lt_def.mpr (by dsimp; omega))
    have hdy_lt_one : inst.y jnext - inst.y i < 1 := by
      have h1 := bucketOf_sub_half_le inst i
      have h2' := y_lt_bucketOf_add_half inst jnext
      rw [hjnext_b] at h2'
      linarith
    have hdy_pos : 0 < inst.y jnext - inst.y i := sub_pos.mpr (inst.hy_strictMono hij_next)
    let sol := (solveLPWaterFill (bucketInstance inst b) h2).ret
    let Lb := staircaseOfLP (bucketInstance inst b) h2 sol.2 sol.1
      (solveLPWaterFill_feasible (bucketInstance inst b) h2) η hη
    have hLb_prop := staircaseOfLP_isProperStaircaseUpRight (bucketInstance inst b) h2 sol.2 sol.1
      (solveLPWaterFill_feasible (bucketInstance inst b) h2) η hη
    have hLb_gap : δ - η ≤ Lb.squareGap pos := by
      have h1 := staircaseOfLP_gap_ge (by simp [bucketInstance]) h2
        (solveLPWaterFill_feasible (bucketInstance inst b) h2) hη
      have h2' : δ ≤ sol.1 := by
        have hmem : b ∈ activeBuckets inst := Finset.mem_image_of_mem _ (Finset.mem_univ i)
        have hle := Finset.inf'_le (bucketOptGap inst) hmem
        unfold bucketOptGap at hle
        simp only [h2, ↓reduceDIte] at hle
        exact hle
      exact le_trans (by linarith) (le_trans h1 (Lb.gap_le (by omega) pos))
    have hLb_sq : Lb.squareGap pos =
        (Lb.x ⟨pos.1 + 1, hnext_in_bucket⟩ - Lb.x pos) + (inst.y jnext - inst.y i) := by
      have hy_bi : ∀ a, (bucketInstance inst b).y a =
          inst.y (bucketEnum inst b a) - ((b : ℝ) - 1) := fun _ ↦ rfl
      have hsub := Lb.squareGap_properStaircaseUpRight hLb_prop hnext_in_bucket (by
        rw [hy_bi, hy_bi, bucketEnum_bucketPos inst i]
        change inst.y jnext - ((b : ℝ) - 1) ≤ inst.y i - ((b : ℝ) - 1) + 1
        linarith)
      rw [hy_bi, hy_bi, bucketEnum_bucketPos inst i] at hsub
      change Lb.squareGap pos = _
      have hy_eq : (inst.y (bucketEnum inst b ⟨pos.1 + 1, hnext_in_bucket⟩) - ((b : ℝ) - 1)) -
          (inst.y i - ((b : ℝ) - 1)) = inst.y jnext - inst.y i := by ring
      linarith
    set gx := Lb.x ⟨pos.1 + 1, hnext_in_bucket⟩ - Lb.x pos
    set gy := inst.y jnext - inst.y i
    have hgx_pos : 0 < gx := sub_pos.mpr ((Lb.isProperStaircaseUpRight_iff.mp hLb_prop).1
      (Fin.lt_def.mpr (by dsimp; omega)))
    have hgx_le_W : gx ≤ W := by
      have h1 := Lb.x_sub_le_w_sub_one ⟨pos.1 + 1, hnext_in_bucket⟩ pos
      have hw_bi : (bucketInstance inst b).w = inst.w := rfl
      rw [hw_bi] at h1
      exact h1
    have hgx_gy : δ - η ≤ gx + gy := by linarith
    -- Every j > i has y j ≥ y jnext!
    have hy_ge_next : ∀ j : Fin n, L.behind i j → inst.y jnext ≤ inst.y j := by
      intro j hbj
      rw [L.behind_iff] at hbj
      have hij : i < j := by simpa [L, squeezedLayout] using hbj
      have hbj_ge : b ≤ bucketOf inst j := bucketOf_mono inst (le_of_lt hij)
      rcases eq_or_lt_of_le hbj_ge with hsame | hgt
      · have hpos_lt := bucketPosAt_lt_of_lt inst rfl hsame.symm hij
        have hle_pos : (⟨pos.1 + 1, hnext_in_bucket⟩ : Fin (bucketIndices inst b).card) ≤
            bucketPosAt inst j b hsame.symm :=
          Fin.le_def.mpr (by
            dsimp [pos, bucketPos]
            exact Nat.succ_le_of_lt (Fin.lt_def.mp hpos_lt))
        have hmono := (bucketEnum_strictMono inst b).monotone hle_pos
        rw [bucketEnum_bucketPosAt inst j b hsame.symm] at hmono
        exact inst.hy_strictMono.monotone hmono
      · have h1 := y_lt_bucketOf_add_half inst jnext
        have h2' := bucketOf_sub_half_le inst j
        have hcast : (b : ℝ) + 1 ≤ (bucketOf inst j : ℝ) := by exact_mod_cast hgt
        rw [hjnext_b] at h1
        linarith
    by_cases hev : b % 2 = 0
    · -- Even bucket (facing up-right): every overlapping j > i has x j ≥ x i + α * gx!
      have hx_ge_step : ∀ j : Fin n, L.behind i j → inst.y j ≤ inst.y i + 1 →
          L.x i + α * gx ≤ L.x j := by
        intro j hbj hdy
        rw [L.behind_iff] at hbj
        have hij : i < j := by simpa [L, squeezedLayout] using hbj
        have hbj_ge : b ≤ bucketOf inst j := bucketOf_mono inst (le_of_lt hij)
        have hbj_lt : bucketOf inst j < b + 2 := by
          by_contra hge; push Not at hge
          linarith [y_add_one_lt_of_bucket_sep inst hge]
        rcases eq_or_lt_of_le hbj_ge with hsame | hgt
        · -- Same bucket b: Lb.x (posAt j) ≥ Lb.x (pos + 1).
          have hpos_lt := bucketPosAt_lt_of_lt inst rfl hsame.symm hij
          have hle_pos : (⟨pos.1 + 1, hnext_in_bucket⟩ : Fin (bucketIndices inst b).card) ≤
              bucketPosAt inst j b hsame.symm :=
            Fin.le_def.mpr (by
              dsimp [pos, bucketPos]; exact Nat.succ_le_of_lt (Fin.lt_def.mp hpos_lt))
          have hLbx_le : Lb.x ⟨pos.1 + 1, hnext_in_bucket⟩ ≤
              Lb.x (bucketPosAt inst j b hsame.symm) :=
            (Lb.isProperStaircaseUpRight_iff.mp hLb_prop).1.monotone hle_pos
          have hxi := squeezedLayout_x_eq inst hn hsmall (i := i) (b := b) rfl h2
          simp only [hev, ↓reduceIte] at hxi
          have hxj := squeezedLayout_x_eq inst hn hsmall (i := j) (b := b) hsame.symm h2
          simp only [hev, ↓reduceIte] at hxj
          change L.x i = 1 / 2 + α * (Lb.x pos - 1 / 2) at hxi
          change L.x j = 1 / 2 + α * (Lb.x (bucketPosAt inst j b hsame.symm) - 1 / 2) at hxj
          have hmul := mul_le_mul_of_nonneg_left hLbx_le (le_of_lt hα0)
          rw [hxi, hxj]
          linarith
        · -- Next bucket `b + 1`: `x_j ≥ 1/2 + (1 - α) W > 1/2 + α W ≥ x_i + α * gx`.
          have hbj_eq : bucketOf inst j = b + 1 := by omega
          have hj_ge := (squeezedLayout_x_bounds inst hn hsmall j).2 (by omega)
          have hxi := squeezedLayout_x_eq inst hn hsmall (i := i) (b := b) rfl h2
          simp only [hev, ↓reduceIte] at hxi
          change L.x i = 1 / 2 + α * (Lb.x pos - 1 / 2) at hxi
          have hhi_next := Lb.hx_hi ⟨pos.1 + 1, hnext_in_bucket⟩
          have hw_bi : (bucketInstance inst b).w = inst.w := rfl
          rw [hw_bi] at hhi_next
          have hmul : α * (Lb.x ⟨pos.1 + 1, hnext_in_bucket⟩ - 1 / 2) ≤ α * W :=
            mul_le_mul_of_nonneg_left (by linarith) (le_of_lt hα0)
          have hle_next : L.x i + α * gx ≤ 1 / 2 + α * W := by
            rw [hxi]; linarith
          linarith
      have hαgx_pos : 0 < α * gx := mul_pos hα0 hgx_pos
      have hαgx_le_W : α * gx ≤ W :=
        le_trans (mul_le_mul_of_nonneg_left hgx_le_W (le_of_lt hα0))
          (le_trans (mul_le_mul_of_nonneg_right (le_of_lt hα_half) (le_of_lt hW)) (by linarith))
      have hLeft : L.visibleLeftLen i = 1 :=
        L.visibleLeftLen_eq_one_of_forall fun j hbj hxj ↦ by
          by_contra hlt; push Not at hlt
          rw [L.behind_iff] at hbj
          have hij : i < j := by simpa [L, squeezedLayout] using hbj
          rw [abs_of_pos (sub_pos.mpr (inst.hy_strictMono hij))] at hlt
          have hstep := hx_ge_step j (L.behind_iff.mpr hbj) (by linarith)
          linarith
      have hRight : gy ≤ L.visibleRightLen i := by
        have h := L.le_visibleRightLen_of_Ioo (i := i)
          (a := inst.y i - 1 / 2) (b := inst.y jnext - 1 / 2) le_rfl (by linarith)
          (fun j hbj _ ↦ by
            have hyj := hy_ge_next j hbj
            exact ⟨fun h ↦ by exfalso; linarith, fun _ ↦ by linarith⟩)
        linarith
      have hTop : α * gx ≤ L.visibleTopLen i := by
        have h := L.le_visibleTopLen_of_Ioo (i := i)
          (a := L.x i - 1 / 2) (b := L.x i - 1 / 2 + α * gx) le_rfl
          (by linarith [inst.hw_le])
          (fun j hbj _ hdy ↦ by
            have hstep := hx_ge_step j hbj hdy
            exact ⟨fun h ↦ by exfalso; linarith, fun _ ↦ by linarith⟩)
        linarith
      rw [L.squareGap_eq_sub, L.visiblePerimeter_eq_sum]
      have hgy_ge : α * gy ≤ gy :=
        le_trans (mul_le_mul_of_nonneg_right (le_of_lt hα_half) (le_of_lt hdy_pos)) (by linarith)
      have hα_sum : α * (δ - η) ≤ α * (gx + gy) :=
        mul_le_mul_of_nonneg_left hgx_gy (le_of_lt hα0)
      linarith
    · -- Odd bucket (facing up-left): symmetric!
      have hx_le_step : ∀ j : Fin n, L.behind i j → inst.y j ≤ inst.y i + 1 →
          L.x j + α * gx ≤ L.x i := by
        intro j hbj hdy
        rw [L.behind_iff] at hbj
        have hij : i < j := by simpa [L, squeezedLayout] using hbj
        have hbj_ge : b ≤ bucketOf inst j := bucketOf_mono inst (le_of_lt hij)
        have hbj_lt : bucketOf inst j < b + 2 := by
          by_contra hge; push Not at hge
          linarith [y_add_one_lt_of_bucket_sep inst hge]
        rcases eq_or_lt_of_le hbj_ge with hsame | hgt
        · have hpos_lt := bucketPosAt_lt_of_lt inst rfl hsame.symm hij
          have hle_pos : (⟨pos.1 + 1, hnext_in_bucket⟩ : Fin (bucketIndices inst b).card) ≤
              bucketPosAt inst j b hsame.symm :=
            Fin.le_def.mpr (by
              dsimp [pos, bucketPos]; exact Nat.succ_le_of_lt (Fin.lt_def.mp hpos_lt))
          have hLbx_le : Lb.x ⟨pos.1 + 1, hnext_in_bucket⟩ ≤
              Lb.x (bucketPosAt inst j b hsame.symm) :=
            (Lb.isProperStaircaseUpRight_iff.mp hLb_prop).1.monotone hle_pos
          have hxi := squeezedLayout_x_eq inst hn hsmall (i := i) (b := b) rfl h2
          simp only [hev, ↓reduceIte] at hxi
          have hxj := squeezedLayout_x_eq inst hn hsmall (i := j) (b := b) hsame.symm h2
          simp only [hev, ↓reduceIte] at hxj
          change L.x i = (inst.w - 1 / 2) - α * (Lb.x pos - 1 / 2) at hxi
          change L.x j =
            (inst.w - 1 / 2) - α * (Lb.x (bucketPosAt inst j b hsame.symm) - 1 / 2) at hxj
          have hmul := mul_le_mul_of_nonneg_left hLbx_le (le_of_lt hα0)
          rw [hxi, hxj]
          linarith
        · have hbj_eq : bucketOf inst j = b + 1 := by omega
          have hj_le := (squeezedLayout_x_bounds inst hn hsmall j).1 (by omega)
          have hxi := squeezedLayout_x_eq inst hn hsmall (i := i) (b := b) rfl h2
          simp only [hev, ↓reduceIte] at hxi
          change L.x i = (inst.w - 1 / 2) - α * (Lb.x pos - 1 / 2) at hxi
          have hhi_next := Lb.hx_hi ⟨pos.1 + 1, hnext_in_bucket⟩
          have hw_bi : (bucketInstance inst b).w = inst.w := rfl
          rw [hw_bi] at hhi_next
          have hmul : α * (Lb.x ⟨pos.1 + 1, hnext_in_bucket⟩ - 1 / 2) ≤ α * W :=
            mul_le_mul_of_nonneg_left (by linarith) (le_of_lt hα0)
          have hge_next : 1 / 2 + (1 - α) * W ≤ L.x i - α * gx := by
            rw [hxi]; linarith
          linarith
      have hαgx_pos : 0 < α * gx := mul_pos hα0 hgx_pos
      have hαgx_le_W : α * gx ≤ W :=
        le_trans (mul_le_mul_of_nonneg_left hgx_le_W (le_of_lt hα0))
          (le_trans (mul_le_mul_of_nonneg_right (le_of_lt hα_half) (le_of_lt hW)) (by linarith))
      have hRight : L.visibleRightLen i = 1 :=
        L.visibleRightLen_eq_one_of_forall fun j hbj hxj ↦ by
          by_contra hlt; push Not at hlt
          rw [L.behind_iff] at hbj
          have hij : i < j := by simpa [L, squeezedLayout] using hbj
          rw [abs_of_pos (sub_pos.mpr (inst.hy_strictMono hij))] at hlt
          have hstep := hx_le_step j (L.behind_iff.mpr hbj) (by linarith)
          linarith
      have hLeft : gy ≤ L.visibleLeftLen i := by
        have h := L.le_visibleLeftLen_of_Ioo (i := i)
          (a := inst.y i - 1 / 2) (b := inst.y jnext - 1 / 2) le_rfl (by linarith)
          (fun j hbj _ ↦ by
            have hyj := hy_ge_next j hbj
            exact ⟨fun h ↦ by exfalso; linarith, fun _ ↦ by linarith⟩)
        linarith
      have hTop : α * gx ≤ L.visibleTopLen i := by
        have h := L.le_visibleTopLen_of_Ioo (i := i)
          (a := L.x i + 1 / 2 - α * gx) (b := L.x i + 1 / 2)
          (by linarith [inst.hw_le]) le_rfl
          (fun j hbj _ hdy ↦ by
            have hstep := hx_le_step j hbj hdy
            exact ⟨fun _ ↦ by linarith, fun h ↦ by exfalso; linarith⟩)
        linarith
      rw [L.squareGap_eq_sub, L.visiblePerimeter_eq_sum]
      have hgy_ge : α * gy ≤ gy :=
        le_trans (mul_le_mul_of_nonneg_right (le_of_lt hα_half) (le_of_lt hdy_pos)) (by linarith)
      have hα_sum : α * (δ - η) ≤ α * (gx + gy) :=
        mul_le_mul_of_nonneg_left hgx_gy (le_of_lt hα0)
      linarith
  · -- Top square of bucket b: every overlapping square j > i lies in bucket b + 1!
    have hnext_bucket : ∀ j : Fin n, L.behind i j → inst.y j ≤ inst.y i + 1 →
        bucketOf inst j = b + 1 := by
      intro j hbj hdy
      rw [L.behind_iff] at hbj
      have hij : i < j := by simpa [L, squeezedLayout] using hbj
      have hbj_ge : b ≤ bucketOf inst j := bucketOf_mono inst (le_of_lt hij)
      have hbj_lt : bucketOf inst j < b + 2 := by
        by_contra hge; push Not at hge
        linarith [y_add_one_lt_of_bucket_sep inst hge]
      have hne : bucketOf inst j ≠ b := by
        intro hsame
        have hpos_lt := bucketPosAt_lt_of_lt inst rfl hsame hij
        have hlt_card := (bucketPosAt inst j b hsame).2
        have hlt_val : pos.1 < (bucketPosAt inst j b hsame).1 := Fin.lt_def.mp hpos_lt
        omega
      omega
    by_cases hev : b % 2 = 0
    · have hLeft : L.visibleLeftLen i = 1 :=
        L.visibleLeftLen_eq_one_of_forall fun j hbj hxj ↦ by
          by_contra hlt; push Not at hlt
          rw [L.behind_iff] at hbj
          have hij : i < j := by simpa [L, squeezedLayout] using hbj
          rw [abs_of_pos (sub_pos.mpr (inst.hy_strictMono hij))] at hlt
          have hbj_eq := hnext_bucket j (L.behind_iff.mpr hbj) (by linarith)
          linarith [hcross_even hev j hbj_eq]
      have hTop : δ ≤ L.visibleTopLen i := by
        have h := L.le_visibleTopLen_of_Ioo (i := i)
          (a := L.x i - 1 / 2) (b := L.x i - 1 / 2 + δ) le_rfl
          (by linarith [inst.hw_le])
          (fun j hbj _ hdy ↦ by
            have hbj_eq := hnext_bucket j hbj hdy
            have hstep := hcross_even hev j hbj_eq
            exact ⟨fun h ↦ by exfalso; linarith, fun _ ↦ by linarith⟩)
        linarith
      rw [L.squareGap_eq_sub, L.visiblePerimeter_eq_sum]
      linarith [L.visibleRightLen_nonneg i]
    · have hRight : L.visibleRightLen i = 1 :=
        L.visibleRightLen_eq_one_of_forall fun j hbj hxj ↦ by
          by_contra hlt; push Not at hlt
          rw [L.behind_iff] at hbj
          have hij : i < j := by simpa [L, squeezedLayout] using hbj
          rw [abs_of_pos (sub_pos.mpr (inst.hy_strictMono hij))] at hlt
          have hbj_eq := hnext_bucket j (L.behind_iff.mpr hbj) (by linarith)
          linarith [hcross_odd hev j hbj_eq]
      have hTop : δ ≤ L.visibleTopLen i := by
        have h := L.le_visibleTopLen_of_Ioo (i := i)
          (a := L.x i + 1 / 2 - δ) (b := L.x i + 1 / 2)
          (by linarith [inst.hw_le]) le_rfl
          (fun j hbj _ hdy ↦ by
            have hbj_eq := hnext_bucket j hbj hdy
            have hstep := hcross_odd hev j hbj_eq
            exact ⟨fun _ ↦ by linarith, fun h ↦ by exfalso; linarith⟩)
        linarith
      rw [L.squareGap_eq_sub, L.visiblePerimeter_eq_sum]
      linarith [L.visibleLeftLen_nonneg i]

/-- The `O(n log n)` `TimeM ℕ`-tracked squeezing algorithm (`main.tex:342-373`). -/
noncomputable def squeezingAlgorithm (hn : 2 ≤ n) : TimeM ℕ (Layout inst) :=
  if hh : inst.h ≤ 2 then do
    let _ ← solveLPWaterFill inst hn
    TimeM.tick n
    let sol0 := (solveLPWaterFill inst hn).ret
    let η : ℝ := sol0.1 / 4
    have hη : 0 < η := by
      dsimp only [η, sol0]
      rw [solveLPWaterFill_eq_supGap hh hn]
      linarith [inst.supGap_pos (by omega)]
    pure (staircaseOfLP inst hn sol0.2 sol0.1 (solveLPWaterFill_feasible inst hn) η hη)
  else do
    TimeM.tick n
    let _ ← solveAllBucketsTime inst ((activeBuckets inst).sort (· ≤ ·))
    TimeM.tick n
    if hsmall : minBucketGap inst (by omega) < (inst.w - 1) / 2 then
      pure (squeezedLayout inst hn hsmall)
    else
      pure (uniformXStaircase inst)

/-- Runtime bound for `squeezingAlgorithm` (Theorem 1 `thm:main_approx`, `main.tex:342-344`):
runs in `≤ n * ⌈log₂ n⌉ + 6 * n` steps, i.e., `O(n log n)` independent of strip height `h`. -/
theorem squeezingAlgorithm_time (hn : 2 ≤ n) :
    (squeezingAlgorithm inst hn).time ≤ n * Nat.clog 2 n + 6 * n := by
  have hbuckets :
      (solveAllBucketsTime inst ((activeBuckets inst).sort (· ≤ ·))).time ≤
        n * Nat.clog 2 n + 4 * n := by
    have h1 := solveAllBucketsTime_le inst ((activeBuckets inst).sort (· ≤ ·))
    have hsum_eq : (((activeBuckets inst).sort (· ≤ ·)).map fun b ↦
        (bucketIndices inst b).card * Nat.clog 2 n +
          3 * (bucketIndices inst b).card + 1).sum =
        ∑ b ∈ activeBuckets inst, ((bucketIndices inst b).card * Nat.clog 2 n +
          3 * (bucketIndices inst b).card + 1) := by
      rw [Finset.sum_eq_multiset_sum]
      have hperm : (((activeBuckets inst).sort (· ≤ ·)) : Multiset ℕ) = (activeBuckets inst).val :=
        Finset.sort_eq (activeBuckets inst) (r := (· ≤ ·))
      rw [← Multiset.sum_coe, ← Multiset.map_coe, hperm]
    rw [hsum_eq] at h1
    have hcard_sum : ∑ b ∈ activeBuckets inst, (bucketIndices inst b).card = n := by
      have hfib := Finset.card_eq_sum_card_fiberwise (f := bucketOf inst)
        (s := (Finset.univ : Finset (Fin n))) (t := activeBuckets inst)
        (fun i _ ↦ Finset.mem_image_of_mem _ (Finset.mem_univ i))
      simpa [bucketIndices] using hfib.symm
    have hactive_le : (activeBuckets inst).card ≤ n := by
      calc (activeBuckets inst).card
          ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_image_le
        _ = n := Finset.card_fin n
    have hsum_eval : ∑ b ∈ activeBuckets inst, ((bucketIndices inst b).card * Nat.clog 2 n +
        3 * (bucketIndices inst b).card + 1) =
        n * Nat.clog 2 n + 3 * n + (activeBuckets inst).card := by
      simp only [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, hcard_sum,
        Finset.sum_const, smul_eq_mul, mul_one]
    omega
  unfold squeezingAlgorithm
  split_ifs with hh hsmall
  · simp only [TimeM.time_bind, TimeM.time_tick, TimeM.time_pure, add_zero]
    have hlp := solveLPWaterFill_time inst hn
    have hclog : Nat.clog 2 (n - 1) ≤ Nat.clog 2 n := Nat.clog_mono_right 2 (by omega)
    have hmul : (n - 1) * Nat.clog 2 (n - 1) ≤ n * Nat.clog 2 n :=
      Nat.mul_le_mul (by omega) hclog
    omega
  · simp only [TimeM.time_bind, TimeM.time_tick, TimeM.time_pure, add_zero]
    omega
  · simp only [TimeM.time_bind, TimeM.time_tick, TimeM.time_pure, add_zero]
    omega

/-- Theorem 1 (`thm:main_approx`, `main.tex:342-344`):
Let `γ⋆ = inst.supGap` and `k = (n - 1) / (h - 1)`. The `O(n log n)` squeezing algorithm
constructs a layout with gap at least `γ⋆ * (1 / 2 - 3 * w / ((w - 1) * k))`. -/
theorem squeezingAlgorithm_gap_ge (hn : 2 ≤ n) :
    let k : ℝ := ((n - 1 : ℕ) : ℝ) / (inst.h - 1)
    inst.supGap (by omega) * (1 / 2 - 3 * inst.w / ((inst.w - 1) * k)) ≤
      (squeezingAlgorithm inst hn).ret.gap (by omega) := by
  set k : ℝ := ((n - 1 : ℕ) : ℝ) / (inst.h - 1)
  have hk_pos : 0 < k := div_pos (Nat.cast_pos.mpr (by omega)) (by linarith [inst.hh_gt])
  have hw_pos : 0 < inst.w - 1 := by linarith [inst.hw_gt]
  have hγ_pos : 0 < inst.supGap (by omega) := inst.supGap_pos (by omega)
  unfold squeezingAlgorithm
  split_ifs with hh hsmall
  · -- Case 1: h ≤ 2 (single height-2 strip) -> gap ≥ 3/4 * γ⋆ ≥ γ⋆ * (1/2 - ...).
    simp only [TimeM.ret_bind, TimeM.ret_pure]
    have hsol_eq := solveLPWaterFill_eq_supGap hh hn
    have hη : 0 < (solveLPWaterFill inst hn).ret.1 / 4 := by linarith
    have hge := staircaseOfLP_gap_ge hh hn (solveLPWaterFill_feasible inst hn) hη
    have hnonneg : 0 ≤ 3 * inst.w / ((inst.w - 1) * k) :=
      div_nonneg (by linarith [inst.hw_gt]) (mul_nonneg (le_of_lt hw_pos) (le_of_lt hk_pos))
    nlinarith
  · -- Case 2: h > 2 and δ < (w - 1) / 2 -> squeezedLayout.
    simp only [TimeM.ret_bind, TimeM.ret_pure]
    push Not at hh
    have hsq := squeezedLayout_gap_ge inst hn hsmall
    by_cases hk_big : 6 * inst.w / (inst.w - 1) < k
    · have hk6 : 6 < k := by
        have h1 : 1 ≤ inst.w / (inst.w - 1) := by
          rw [one_le_div hw_pos]; linarith
        have : 6 * (inst.w / (inst.w - 1)) = 6 * inst.w / (inst.w - 1) := by ring
        linarith
      have hδ_lt : minBucketGap inst (by omega) < 3 * inst.w / k :=
        minBucketGap_lt_of_large_k inst hn (le_of_lt hh) hk6
      have hγ_le := supGap_le_minBucketGap inst (by omega)
      have hδ_pos := minBucketGap_pos inst (by omega)
      have hfrac_lt : 3 * minBucketGap inst (by omega) / (4 * (inst.w - 1)) ≤
          3 * inst.w / ((inst.w - 1) * k) := by
        have hmul : 3 * minBucketGap inst (by omega) < 3 * (3 * inst.w / k) := by linarith
        have h1 : 3 * minBucketGap inst (by omega) / (4 * (inst.w - 1)) ≤
            3 * (3 * inst.w / k) / (4 * (inst.w - 1)) :=
          div_le_div_of_nonneg_right (le_of_lt hmul) (by linarith)
        have h2 : 3 * (3 * inst.w / k) / (4 * (inst.w - 1)) =
            (9 / 4) * (inst.w / ((inst.w - 1) * k)) := by field_simp; ring
        have h3 : 3 * inst.w / ((inst.w - 1) * k) = 3 * (inst.w / ((inst.w - 1) * k)) := by ring
        have hpos_t : 0 ≤ inst.w / ((inst.w - 1) * k) :=
          div_nonneg (by linarith [inst.hw_gt]) (mul_nonneg (le_of_lt hw_pos) (le_of_lt hk_pos))
        linarith
      have hpos_factor : 0 ≤ 1 / 2 - 3 * inst.w / ((inst.w - 1) * k) := by
        have : 3 * inst.w / ((inst.w - 1) * k) ≤ 1 / 2 := by
          rw [div_le_iff₀ (mul_pos hw_pos hk_pos)]
          have h1 := (div_lt_iff₀ hw_pos).mp hk_big
          linarith
        linarith
      nlinarith
    · push Not at hk_big
      have hfactor_le : 1 / 2 - 3 * inst.w / ((inst.w - 1) * k) ≤ 0 := by
        have h1 : 1 / 2 ≤ 3 * inst.w / ((inst.w - 1) * k) := by
          rw [le_div_iff₀ (mul_pos hw_pos hk_pos)]
          have h2 := (le_div_iff₀ hw_pos).mp hk_big
          linarith
        linarith
      have hgap_nonneg : 0 ≤ (squeezedLayout inst hn hsmall).gap (by omega) := by
        have hδ_pos := minBucketGap_pos inst (by omega)
        have hpos_f : 0 ≤ 1 / 2 - 3 * minBucketGap inst (by omega) / (4 * (inst.w - 1)) := by
          rw [sub_nonneg, div_le_iff₀ (by linarith)]
          linarith
        nlinarith
      nlinarith
  · -- Case 3: h > 2 and δ ≥ (w - 1) / 2 -> k ≤ 6w/(w-1), so RHS ≤ 0 < uniformXStaircase.gap!
    simp only [TimeM.ret_bind, TimeM.ret_pure]
    push Not at hh hsmall
    have hk_le : k ≤ 6 * inst.w / (inst.w - 1) := by
      by_contra hgt
      push Not at hgt
      have hk6 : 6 < k := by
        have h1 : 1 ≤ inst.w / (inst.w - 1) := by rw [one_le_div hw_pos]; linarith
        have : 6 * (inst.w / (inst.w - 1)) = 6 * inst.w / (inst.w - 1) := by ring
        linarith
      have hδ_lt : minBucketGap inst (by omega) < 3 * inst.w / k :=
        minBucketGap_lt_of_large_k inst hn (le_of_lt hh) hk6
      have h2 : 3 * inst.w / k < (inst.w - 1) / 2 := by
        rw [div_lt_iff₀ hk_pos]
        have h1 := (div_lt_iff₀ hw_pos).mp hgt
        linarith
      linarith
    have hfactor_le : 1 / 2 - 3 * inst.w / ((inst.w - 1) * k) ≤ 0 := by
      have h1 : 1 / 2 ≤ 3 * inst.w / ((inst.w - 1) * k) := by
        rw [le_div_iff₀ (mul_pos hw_pos hk_pos)]
        have h2 := (le_div_iff₀ hw_pos).mp hk_le
        linarith
      linarith
    have hpos_gap : 0 < (uniformXStaircase inst).gap (by omega) :=
      ((uniformXStaircase inst).isReasonable_iff (by omega)).mp
        (uniformXStaircase_reasonable inst (by omega))
    nlinarith

/-- Specialization of Theorem 1 (`thm:main_approx`) to strip width `w = 2`:
in time `≤ n * ⌈log₂ n⌉ + 6 * n`, `squeezingAlgorithm` produces a layout with gap at least
`γ⋆ * (1 / 2 - 6 / k)` where `k = (n - 1) / (h - 1)`. -/
theorem main_approx_w2 (hw : inst.w = 2) (hn : 2 ≤ n) :
    let k : ℝ := ((n - 1 : ℕ) : ℝ) / (inst.h - 1)
    inst.supGap (by omega) * (1 / 2 - 6 / k) ≤
      (squeezingAlgorithm inst hn).ret.gap (by omega) ∧
    (squeezingAlgorithm inst hn).time ≤ n * Nat.clog 2 n + 6 * n := by
  refine ⟨?_, squeezingAlgorithm_time inst hn⟩
  have h := squeezingAlgorithm_gap_ge inst hn
  rw [hw] at h
  norm_num at h
  exact h

end SqueezingConstruction

end Papers.arxiv_2310_01147
