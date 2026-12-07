module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Masoud Zargar, "The union-closed sets
   conjecture for non-uniform distributions", arXiv:2305.19338,
   https://arxiv.org/abs/2305.19338v2. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Fin

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Order.Compact

/-!
# Quadratic Kernel Non-Positivity for `F_{k,m}` Concavity

This module proves the discrete two-fold Abel summation / mixed-derivative Mercer-series
quadratic form bounds (`termB_kernel_nonpos` and `termC_kernel_nonpos`) used in Proposition
`\ref{concavity}` (`arXiv:2305.19338v2`, Section 3).

## Main declarations

* `Papers.arxiv_2305_19338.termB_kernel_nonpos`: quadratic-form non-positivity for the
  `(x/k + y/k + (k(k-1)/2 - 1) xy / k^2)` entropy kernel when `k ≥ 3`.
* `Papers.arxiv_2305_19338.termC_kernel_nonpos`: quadratic-form non-positivity for the
  `(x/k + y/k - (2k - j + 1) xy / k^2)` entropy kernels (`1 ≤ j < k`) when `k ≥ 3`.

## Source correspondence

* Section 3 (`arXiv:2305.19338v2`, lines 465–548): Stieltjes integration by parts and Mercer
  series negativity for `g_{k,m}`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2305_19338

open MeasureTheory Filter Function
open scoped Topology

section ConcavityKernel

private noncomputable def abelCum {L : ℕ} (r : Fin (L + 1) → ℝ) (m : Fin (L + 1)) : ℝ :=
  ∑ i : Fin (L + 1), if i.1 ≤ m.1 then r i else 0

private lemma abelCum_last {L : ℕ} (r : Fin (L + 1) → ℝ) (hr0 : ∑ i, r i = 0) :
    abelCum r (Fin.last L) = 0 := by
  have heq : ∀ i : Fin (L + 1), (if i.1 ≤ (Fin.last L).1 then r i else 0) = r i := fun i ↦
    ite_eq_left_iff.mpr fun h ↦ absurd (Nat.le_of_lt_succ i.2) h
  rw [abelCum, Finset.sum_congr rfl fun i _ ↦ heq i]
  exact hr0

private lemma abelCum_zero {L : ℕ} (r : Fin (L + 1) → ℝ) : abelCum r 0 = r 0 := by
  rw [abelCum]
  refine (Finset.sum_eq_single 0 ?_ (fun h ↦ absurd (Finset.mem_univ 0) h)).trans (by simp)
  intro i _ hi
  exact ite_eq_right_iff.mpr fun h ↦
    absurd h (Nat.not_le.mpr (Nat.pos_of_ne_zero (Fin.val_ne_of_ne hi)))

private lemma abelCum_succ_sub {L : ℕ} (r : Fin (L + 1) → ℝ) (m : Fin L) :
    abelCum r m.succ - abelCum r m.castSucc = r m.succ := by
  simp only [abelCum, Fin.val_succ, Fin.val_castSucc, ← Finset.sum_sub_distrib]
  have hterm : ∀ i : Fin (L + 1),
      ((if i.1 ≤ m.1 + 1 then r i else 0) - (if i.1 ≤ m.1 then r i else 0)) =
        if i = m.succ then r i else 0 := by
    intro i
    by_cases hi : i = m.succ
    · subst hi; simp
    · have hne : i.1 ≠ m.1 + 1 := fun h ↦ hi (Fin.ext h)
      by_cases hle : i.1 ≤ m.1
      · simp [hi, hle, Nat.le_succ_of_le hle]
      · have hle1 : ¬ i.1 ≤ m.1 + 1 := by omega
        simp [hi, hle, hle1]
  simp [hterm]

private lemma abel_sum_eq {L : ℕ} (r : Fin (L + 1) → ℝ) (hr0 : ∑ i, r i = 0)
    (φ : Fin (L + 1) → ℝ) :
    ∑ i : Fin (L + 1), r i * φ i =
      - ∑ m : Fin L, abelCum r m.castSucc * (φ m.succ - φ m.castSucc) := by
  have hsplit : ∑ i : Fin (L + 1), r i * φ i =
      abelCum r 0 * φ 0 + ∑ m : Fin L, (abelCum r m.succ - abelCum r m.castSucc) * φ m.succ := by
    rw [Fin.sum_univ_succ, abelCum_zero]
    exact congrArg _ (Finset.sum_congr rfl fun m _ ↦ by rw [abelCum_succ_sub])
  have hshift1 : abelCum r 0 * φ 0 + ∑ m : Fin L, abelCum r m.succ * φ m.succ =
      ∑ i : Fin (L + 1), abelCum r i * φ i :=
    (Fin.sum_univ_succ fun i ↦ abelCum r i * φ i).symm
  have hshift2 : (∑ m : Fin L, abelCum r m.castSucc * φ m.castSucc) =
      ∑ i : Fin (L + 1), abelCum r i * φ i := by
    rw [Fin.sum_univ_castSucc (fun i ↦ abelCum r i * φ i), abelCum_last r hr0, zero_mul, add_zero]
  have hsub : (∑ m : Fin L, (abelCum r m.succ - abelCum r m.castSucc) * φ m.succ) =
      (∑ m : Fin L, abelCum r m.succ * φ m.succ) -
        ∑ m : Fin L, abelCum r m.castSucc * φ m.succ := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hsplit, hsub, ← add_sub_assoc, hshift1, ← hshift2, ← Finset.sum_sub_distrib,
    ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

private noncomputable def stepG {L : ℕ} (xs r : Fin (L + 1) → ℝ) (t : ℝ) : ℝ :=
  ∑ i : Fin (L + 1), if xs i ≤ t then r i else 0

private lemma stepG_norm_le {L : ℕ} (xs r : Fin (L + 1) → ℝ) (t : ℝ) :
    ‖stepG xs r t‖ ≤ ∑ i : Fin (L + 1), |r i| := by
  rw [stepG, Real.norm_eq_abs]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  split_ifs <;> simp

private lemma intervalIntegrable_stepG {L : ℕ} (xs r : Fin (L + 1) → ℝ) (a b : ℝ) :
    IntervalIntegrable (stepG xs r) volume a b := by
  have hsum : stepG xs r = ∑ i : Fin (L + 1), (Set.Ici (xs i)).indicator (fun _ ↦ r i) := by
    ext t; simp [stepG, Set.indicator_apply]
  rw [hsum]
  refine IntervalIntegrable.sum Finset.univ fun i _ ↦ ?_
  have hc : IntervalIntegrable (fun _ : ℝ ↦ r i) volume a b := intervalIntegrable_const
  exact ⟨hc.1.indicator measurableSet_Ici, hc.2.indicator measurableSet_Ici⟩

private noncomputable def truncGrid {L : ℕ} (xs : Fin (L + 1) → ℝ) (ε : ℝ) : Fin (L + 1) → ℝ :=
  fun i ↦ if i.1 = 0 then ε else if i.1 = L then 1 - ε else xs i

private lemma truncGrid_zero {L : ℕ} (xs : Fin (L + 1) → ℝ) (ε : ℝ) :
    truncGrid xs ε 0 = ε := by simp [truncGrid]

private lemma truncGrid_last {L : ℕ} (hL : 1 ≤ L) (xs : Fin (L + 1) → ℝ) (ε : ℝ) :
    truncGrid xs ε ⟨L, Nat.lt_succ_self L⟩ = 1 - ε := by
  have hne : L ≠ 0 := by omega
  simp [truncGrid, hne]

private lemma truncGrid_le_mono {L : ℕ} (hL : 1 ≤ L) {xs : Fin (L + 1) → ℝ}
    (hmono : StrictMono xs) (hxs0 : xs 0 = 0) (hxsL : xs ⟨L, Nat.lt_succ_self L⟩ = 1)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 4)
    (hεL : L = 1 ∨ (ε < xs ⟨1, by omega⟩ ∧ xs ⟨L - 1, by omega⟩ < 1 - ε))
    (m : Fin L) :
    xs m.castSucc ≤ truncGrid xs ε m.castSucc ∧
      truncGrid xs ε m.castSucc ≤ truncGrid xs ε m.succ ∧
      truncGrid xs ε m.succ ≤ xs m.succ ∧
      ε ≤ truncGrid xs ε m.castSucc ∧
      truncGrid xs ε m.succ ≤ 1 - ε := by
  by_cases hL1 : L = 1
  · have hm0 : m = ⟨0, by omega⟩ := Fin.ext (by omega)
    have hcast : m.castSucc = 0 := Fin.ext (by simp [hm0])
    have hsuc : m.succ = ⟨L, Nat.lt_succ_self L⟩ := Fin.ext (by simp [hm0]; omega)
    rw [hcast, truncGrid_zero, hsuc, truncGrid_last hL, hxs0, hxsL]
    exact ⟨hε0.le, by linarith, by linarith, le_rfl, le_rfl⟩
  · have hL2 : 2 ≤ L := by omega
    rcases hεL with rfl | ⟨hεx1, hxLε⟩
    · exact absurd rfl hL1
    · by_cases hm0 : m.1 = 0
      · have hcast : m.castSucc = 0 := Fin.ext hm0
        have hsuc : m.succ = ⟨1, by omega⟩ := Fin.ext (by simp [hm0])
        have htg1 : truncGrid xs ε ⟨1, by omega⟩ = xs ⟨1, by omega⟩ := by
          have h10 : (1 : ℕ) ≠ 0 := one_ne_zero
          have h1L : (1 : ℕ) ≠ L := by omega
          simp [truncGrid, h10, h1L]
        rw [hcast, truncGrid_zero, hxs0, hsuc, htg1]
        exact ⟨hε0.le, hεx1.le, le_rfl, le_rfl,
          (hmono.monotone (by change 1 ≤ L - 1; omega)).trans hxLε.le⟩
      · by_cases hmL : m.1 = L - 1
        · have hcast : m.castSucc = ⟨L - 1, by omega⟩ := Fin.ext hmL
          have hsuc : m.succ = ⟨L, Nat.lt_succ_self L⟩ := Fin.ext (by simp [hmL]; omega)
          have htg_cast : truncGrid xs ε ⟨L - 1, by omega⟩ = xs ⟨L - 1, by omega⟩ := by
            have hm0' : L - 1 ≠ 0 := by omega
            have hmL' : L - 1 ≠ L := by omega
            simp [truncGrid, hm0', hmL']
          rw [hcast, htg_cast, hsuc, truncGrid_last hL, hxsL]
          exact ⟨le_rfl, hxLε.le, by linarith,
            hεx1.le.trans (hmono.monotone (by change 1 ≤ L - 1; omega)), le_rfl⟩
        · have hc0 : (m.castSucc : ℕ) ≠ 0 := hm0
          have hcL : (m.castSucc : ℕ) ≠ L := by simp; omega
          have hs0 : (m.succ : ℕ) ≠ 0 := by simp
          have hsL : (m.succ : ℕ) ≠ L := by simp; omega
          simp only [truncGrid, hc0, hcL, hs0, hsL, ↓reduceIte]
          exact ⟨le_rfl, hmono.monotone (Fin.le_def.mpr (by simp)), le_rfl,
            hεx1.le.trans (hmono.monotone (Fin.le_def.mpr (by change 1 ≤ m.1; omega))),
            (hmono.monotone (Fin.le_def.mpr (by change m.1 + 1 ≤ L - 1; omega))).trans hxLε.le⟩

private lemma stepG_eqOn_Ioo {L : ℕ} {xs r : Fin (L + 1) → ℝ} (hmono : StrictMono xs)
    {a b : ℝ} {m : Fin L} (ha : xs m.castSucc ≤ a) (hb : b ≤ xs m.succ) :
    Set.EqOn (stepG xs r) (fun _ ↦ abelCum r m.castSucc) (Set.Ioo a b) := by
  intro t ht
  simp only [stepG, abelCum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hi : i.1 ≤ m.castSucc.1
  · have hle : xs i ≤ t := by
      have := hmono.monotone (Fin.le_def.mpr hi); linarith [ht.1]
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd hle h),
      ite_eq_left_iff.mpr (fun h ↦ absurd hi h)]
  · have hgt : m.succ ≤ i := by
      rw [Fin.le_def, Fin.val_succ]; simp only [Fin.val_castSucc] at hi; omega
    have hlt : t < xs i := by have := hmono.monotone hgt; linarith [ht.2]
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hlt.not_ge),
      ite_eq_right_iff.mpr (fun h ↦ absurd h hi)]

private lemma abel_ftc {L : ℕ} (hL : 1 ≤ L) {xs r : Fin (L + 1) → ℝ} (hmono : StrictMono xs)
    (hxs0 : xs 0 = 0) (hxsL : xs ⟨L, Nat.lt_succ_self L⟩ = 1) (hr0 : ∑ i, r i = 0)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 4)
    (hεL : L = 1 ∨ (ε < xs ⟨1, by omega⟩ ∧ xs ⟨L - 1, by omega⟩ < 1 - ε))
    {φ φ' : ℝ → ℝ} (hderiv : ∀ t ∈ Set.Icc ε (1 - ε), HasDerivAt φ (φ' t) t)
    (hcont : ContinuousOn φ' (Set.Icc ε (1 - ε))) :
    ∑ i : Fin (L + 1), r i * φ (truncGrid xs ε i) =
      - ∫ t in ε..(1 - ε), stepG xs r t * φ' t := by
  rw [abel_sum_eq r hr0 (fun i ↦ φ (truncGrid xs ε i))]
  have hsub_int : ∀ m : Fin L,
      abelCum r m.castSucc * (φ (truncGrid xs ε m.succ) - φ (truncGrid xs ε m.castSucc)) =
        ∫ t in (truncGrid xs ε m.castSucc)..(truncGrid xs ε m.succ), stepG xs r t * φ' t := by
    intro m
    obtain ⟨hxa, hab, hbx, hεa, hbε⟩ := truncGrid_le_mono hL hmono hxs0 hxsL hε0 hε1 hεL m
    have hIcc :
        Set.uIcc (truncGrid xs ε m.castSucc) (truncGrid xs ε m.succ) ⊆ Set.Icc ε (1 - ε) := by
      rw [Set.uIcc_of_le hab]; exact Set.Icc_subset_Icc hεa hbε
    rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t ht ↦ hderiv t (hIcc ht)) (hcont.mono hIcc).intervalIntegrable,
      ← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr_Ioo_of_le hab fun t ht ↦
      by rw [stepG_eqOn_Ioo hmono hxa hbx ht]
  simp_rw [hsub_int]
  let a : ℕ → ℝ := fun k ↦
    if hk : k ≤ L then truncGrid xs ε ⟨k, Nat.lt_succ_of_le hk⟩ else 1 - ε
  have ha_eq : ∀ m : Fin L,
      (∫ t in (truncGrid xs ε m.castSucc)..(truncGrid xs ε m.succ), stepG xs r t * φ' t) =
        ∫ t in a m.1..a (m.1 + 1), stepG xs r t * φ' t := fun m ↦ by
    dsimp only [a]
    rw [dite_eq_left (Nat.le_of_lt m.2), dite_eq_left (Nat.succ_le_of_lt m.2)]
    rfl
  simp_rw [ha_eq, Fin.sum_univ_eq_sum_range (fun k ↦ ∫ t in a k..a (k + 1), stepG xs r t * φ' t) L]
  have hint_adj : ∀ k < L, IntervalIntegrable (fun t ↦ stepG xs r t * φ' t) volume
      (a k) (a (k + 1)) := by
    intro k hk
    obtain ⟨_, hab, _, hεa, hbε⟩ := truncGrid_le_mono hL hmono hxs0 hxsL hε0 hε1 hεL ⟨k, hk⟩
    dsimp only [a]
    rw [dite_eq_left (Nat.le_of_lt hk), dite_eq_left (Nat.succ_le_of_lt hk)]
    have hIcc : Set.uIcc (truncGrid xs ε ⟨k, Nat.lt_succ_of_le (Nat.le_of_lt hk)⟩)
        (truncGrid xs ε ⟨k + 1, Nat.lt_succ_of_le (Nat.succ_le_of_lt hk)⟩) ⊆
          Set.Icc ε (1 - ε) := by
      have hab' : truncGrid xs ε ⟨k, Nat.lt_succ_of_le (Nat.le_of_lt hk)⟩ ≤
          truncGrid xs ε ⟨k + 1, Nat.lt_succ_of_le (Nat.succ_le_of_lt hk)⟩ := hab
      rw [Set.uIcc_of_le hab']; exact Set.Icc_subset_Icc hεa hbε
    exact (intervalIntegrable_stepG xs r _ _).mul_continuousOn (hcont.mono hIcc)
  rw [intervalIntegral.sum_integral_adjacent_intervals hint_adj]
  simp [a, truncGrid_zero, truncGrid_last hL]

private lemma integral_stepG_eq_zero {L : ℕ} {xs r : Fin (L + 1) → ℝ}
    (hmono : StrictMono xs) (hxs0 : xs 0 = 0) (hxsL : xs ⟨L, Nat.lt_succ_self L⟩ = 1)
    (hr0 : ∑ i, r i = 0) (hr1 : ∑ i, r i * xs i = 0) :
    ∫ t in (0 : ℝ)..1, stepG xs r t = 0 := by
  have hsub : ∀ m : Fin L,
      abelCum r m.castSucc * (xs m.succ - xs m.castSucc) =
        ∫ t in (xs m.castSucc)..(xs m.succ), stepG xs r t := by
    intro m
    rw [mul_comm, ← smul_eq_mul, ← intervalIntegral.integral_const]
    exact intervalIntegral.integral_congr_Ioo_of_le (hmono.monotone (Fin.le_def.mpr (by simp)))
      fun t ht ↦ (stepG_eqOn_Ioo hmono le_rfl le_rfl ht).symm
  have habel := abel_sum_eq r hr0 xs
  rw [hr1] at habel
  have hsum0 : ∑ m : Fin L, abelCum r m.castSucc * (xs m.succ - xs m.castSucc) = 0 := by linarith
  simp_rw [hsub] at hsum0
  let a : ℕ → ℝ := fun k ↦ if hk : k ≤ L then xs ⟨k, Nat.lt_succ_of_le hk⟩ else 1
  have ha_eq : ∀ m : Fin L,
      (∫ t in (xs m.castSucc)..(xs m.succ), stepG xs r t) =
        ∫ t in a m.1..a (m.1 + 1), stepG xs r t := fun m ↦ by
    dsimp only [a]
    rw [dite_eq_left (Nat.le_of_lt m.2), dite_eq_left (Nat.succ_le_of_lt m.2)]
    rfl
  simp_rw [ha_eq] at hsum0
  rw [Fin.sum_univ_eq_sum_range (fun k ↦ ∫ t in a k..a (k + 1), stepG xs r t) L,
    intervalIntegral.sum_integral_adjacent_intervals
      (fun k _ ↦ intervalIntegrable_stepG xs r _ _)] at hsum0
  simpa [a, hxs0, hxsL] using hsum0

private lemma tendsto_integral_stepG {L : ℕ} {xs r : Fin (L + 1) → ℝ}
    (hmono : StrictMono xs) (hxs0 : xs 0 = 0) (hxsL : xs ⟨L, Nat.lt_succ_self L⟩ = 1)
    (hr0 : ∑ i, r i = 0) (hr1 : ∑ i, r i * xs i = 0) :
    Tendsto (fun ε ↦ ∫ t in ε..(1 - ε), stepG xs r t) (𝓝[>] 0) (𝓝 0) := by
  set C := ∑ i : Fin (L + 1), |r i|
  have hbound : ∀ᶠ ε in (𝓝[>] (0 : ℝ)), ‖∫ t in ε..(1 - ε), stepG xs r t‖ ≤ 2 * C * ε := by
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 4)] with ε hε
    have h1 := intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_stepG xs r 0 ε) (intervalIntegrable_stepG xs r ε (1 - ε))
    have h2 := intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_stepG xs r 0 (1 - ε)) (intervalIntegrable_stepG xs r (1 - ε) 1)
    have h0 := integral_stepG_eq_zero hmono hxs0 hxsL hr0 hr1
    have hb1 : ‖∫ t in (0 : ℝ)..ε, stepG xs r t‖ ≤ C * ε := by
      simpa [Real.norm_eq_abs, abs_of_pos hε.1] using
        intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := ε)
          (C := C) (f := stepG xs r) (fun t _ ↦ stepG_norm_le xs r t)
    have hb2 : ‖∫ t in (1 - ε)..1, stepG xs r t‖ ≤ C * ε := by
      have habs : |1 - (1 - ε)| = ε := by rw [sub_sub_cancel, abs_of_pos hε.1]
      have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := 1 - ε) (b := 1)
        (C := C) (f := stepG xs r) (fun t _ ↦ stepG_norm_le xs r t)
      rwa [habs] at hle
    rw [show (∫ t in ε..(1 - ε), stepG xs r t) =
        -(∫ t in (0 : ℝ)..ε, stepG xs r t) - (∫ t in (1 - ε)..1, stepG xs r t) by linarith]
    exact (norm_sub_le _ _).trans (by rw [norm_neg]; linarith)
  refine squeeze_zero_norm' hbound ?_
  have ht : Tendsto (fun ε : ℝ ↦ (2 * C) * ε) (𝓝[>] 0) (𝓝 ((2 * C) * 0)) :=
    tendsto_const_nhds.mul continuousWithinAt_id
  simpa [mul_zero] using ht

private lemma tendsto_sum_nhdsWithin {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ} {g : ι → ℝ}
    {a : ℝ} (h : ∀ i ∈ s, Tendsto (f i) (𝓝[>] a) (𝓝 (g i))) :
    Tendsto (fun x ↦ ∑ i ∈ s, f i x) (𝓝[>] a) (𝓝 (∑ i ∈ s, g i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert b u hb ih =>
    simp_rw [Finset.sum_insert hb]
    exact (h b (Finset.mem_insert_self b u)).add (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))

private lemma double_sum_kernel_nonpos {L : ℕ} (hL : 1 ≤ L) {xs r : Fin (L + 1) → ℝ}
    (hmono : StrictMono xs) (hxs0 : xs 0 = 0) (hxsL : xs ⟨L, Nat.lt_succ_self L⟩ = 1)
    (hr0 : ∑ i, r i = 0) (hr1 : ∑ i, r i * xs i = 0)
    {K K_x K_xy : ℝ → ℝ → ℝ} {f c₁ c₂ : ℝ → ℝ} {c₀ ε₀ C_w : ℝ} {w : ℕ → ℝ}
    (hε₀ : 0 < ε₀)
    (hK_cont : ContinuousOn (fun p : ℝ × ℝ ↦ K p.1 p.2) (Set.Icc 0 1 ×ˢ Set.Icc 0 1))
    (hc₁_cont : ContinuousOn c₁ (Set.Icc 0 1)) (hc₂_cont : ContinuousOn c₂ (Set.Icc 0 1))
    (hf_cont : ContinuousOn f (Set.Icc 0 1))
    (hw0 : ∀ n, 0 ≤ w n) (hw_le : ∀ n, w n ≤ C_w)
    (hKx_cont : ∀ ε ∈ Set.Ioo 0 ε₀, ∀ y ∈ Set.Icc ε (1 - ε),
      ContinuousOn (fun x ↦ K_x x y) (Set.Icc ε (1 - ε)))
    (hKx_deriv : ∀ ε ∈ Set.Ioo 0 ε₀, ∀ y ∈ Set.Icc ε (1 - ε), ∀ x ∈ Set.Icc ε (1 - ε),
      HasDerivAt (fun t ↦ K t y) (K_x x y) x)
    (hKxy_cont : ∀ ε ∈ Set.Ioo 0 ε₀,
      ContinuousOn (fun p : ℝ × ℝ ↦ K_xy p.1 p.2) (Set.Icc ε (1 - ε) ×ˢ Set.Icc ε (1 - ε)))
    (hKxy_deriv : ∀ ε ∈ Set.Ioo 0 ε₀, ∀ x ∈ Set.Icc ε (1 - ε), ∀ y ∈ Set.Icc ε (1 - ε),
      HasDerivAt (fun t ↦ K_x x t) (K_xy x y) y)
    (hf_lt : ∀ ε ∈ Set.Ioo 0 ε₀, ∃ M < 1, 0 ≤ M ∧ ∀ t ∈ Set.Icc ε (1 - ε), |f t| ≤ M)
    (hKxy_eq : ∀ ε ∈ Set.Ioo 0 ε₀, ∀ x ∈ Set.Icc ε (1 - ε), ∀ y ∈ Set.Icc ε (1 - ε),
      K_xy x y = c₀ + c₁ x + c₂ y - ∑' n : ℕ, w n * (f x) ^ (n + 1) * (f y) ^ (n + 1)) :
    ∑ i : Fin (L + 1), ∑ j : Fin (L + 1), r i * r j * K (xs i) (xs j) ≤ 0 := by
  set C_G := ∑ i : Fin (L + 1), |r i|
  have hCG0 : 0 ≤ C_G := Finset.sum_nonneg fun i _ ↦ abs_nonneg _
  have hCw0 : 0 ≤ C_w := (hw0 0).trans (hw_le 0)
  obtain ⟨B₁, hB₁⟩ := (isCompact_Icc.image_of_continuousOn hc₁_cont.norm).bddAbove
  obtain ⟨B₂, hB₂⟩ := (isCompact_Icc.image_of_continuousOn hc₂_cont.norm).bddAbove
  set C₁ := max B₁ 0
  set C₂ := max B₂ 0
  have hC₁ : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖c₁ t‖ ≤ C₁ := fun t ht ↦
    (hB₁ (Set.mem_image_of_mem _ ht)).trans (le_max_left _ _)
  have hC₂ : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖c₂ t‖ ≤ C₂ := fun t ht ↦
    (hB₂ (Set.mem_image_of_mem _ ht)).trans (le_max_left _ _)
  set δ₀ := if h : L = 1 then min ε₀ (1 / 4)
    else min ε₀ (min (1 / 4) (min (xs ⟨1, by omega⟩) (1 - xs ⟨L - 1, by omega⟩)))
  have hδ₀_pos : 0 < δ₀ := by
    by_cases h1 : L = 1
    · simp [δ₀, h1, hε₀]
    · have hL2 : 2 ≤ L := by omega
      have hx1 : 0 < xs ⟨1, by omega⟩ := hxs0 ▸ hmono (Fin.lt_def.mpr (by simp))
      have hxL : xs ⟨L - 1, by omega⟩ < 1 := hxsL ▸ hmono (Fin.lt_def.mpr (by simp; omega))
      simp only [δ₀, h1, ↓reduceDIte, lt_min_iff, sub_pos]; exact ⟨hε₀, by norm_num, hx1, hxL⟩
  let IG : ℝ → ℝ := fun ε ↦ ∫ t in ε..(1 - ε), stepG xs r t
  let Ic₁ : ℝ → ℝ := fun ε ↦ ∫ t in ε..(1 - ε), stepG xs r t * c₁ t
  let Ic₂ : ℝ → ℝ := fun ε ↦ ∫ t in ε..(1 - ε), stepG xs r t * c₂ t
  let rem : ℝ → ℝ := fun ε ↦ (c₀ * IG ε + Ic₂ ε) * IG ε + Ic₁ ε * IG ε
  let lhs : ℝ → ℝ := fun ε ↦
    ∑ i : Fin (L + 1), ∑ j : Fin (L + 1), r i * r j * K (truncGrid xs ε i) (truncGrid xs ε j)
  have h_le_rem : ∀ᶠ ε in (𝓝[>] (0 : ℝ)), lhs ε ≤ rem ε := by
    filter_upwards [Ioo_mem_nhdsGT hδ₀_pos] with ε hε
    have hε_lt0 : ε < ε₀ := by
      by_cases h1 : L = 1 <;> exact hε.2.trans_le (by simp [δ₀, h1])
    have hε_14 : ε < 1 / 4 := by
      by_cases h1 : L = 1 <;> exact hε.2.trans_le (by simp [δ₀, h1])
    have hεL : L = 1 ∨ (ε < xs ⟨1, by omega⟩ ∧ xs ⟨L - 1, by omega⟩ < 1 - ε) := by
      by_cases h1 : L = 1
      · exact Or.inl h1
      · have hm : ε < min (xs ⟨1, by omega⟩) (1 - xs ⟨L - 1, by omega⟩) :=
          hε.2.trans_le (by simp [δ₀, h1])
        exact Or.inr ⟨(lt_min_iff.mp hm).1, by linarith [(lt_min_iff.mp hm).2]⟩
    have hε_mem : ε ∈ Set.Ioo 0 ε₀ := ⟨hε.1, hε_lt0⟩
    have hε_le : ε ≤ 1 - ε := by linarith
    have hIcc_sub : Set.Icc ε (1 - ε) ⊆ Set.Icc (0 : ℝ) 1 :=
      Set.Icc_subset_Icc hε.1.le (by linarith [hε.1])
    have hy_in : ∀ j : Fin (L + 1), truncGrid xs ε j ∈ Set.Icc ε (1 - ε) := by
      intro j
      by_cases hj0 : j.1 = 0
      · rw [show j = 0 from Fin.ext hj0, truncGrid_zero]; exact ⟨le_rfl, hε_le⟩
      · by_cases hjL : j.1 = L
        · rw [show j = ⟨L, Nat.lt_succ_self L⟩ from Fin.ext hjL, truncGrid_last hL]
          exact ⟨hε_le, le_rfl⟩
        · have hL2 : 2 ≤ L := by omega
          rcases hεL with rfl | ⟨hx1, hxL⟩
          · omega
          · simp only [truncGrid, hj0, hjL, ↓reduceIte]
            exact ⟨hx1.le.trans (hmono.monotone (Fin.le_def.mpr (by simp; omega))),
              (hmono.monotone (Fin.le_def.mpr (by simp; omega))).trans hxL.le⟩
    have h1D_x : ∀ j : Fin (L + 1),
        (∑ i : Fin (L + 1), r i * K (truncGrid xs ε i) (truncGrid xs ε j)) =
          - ∫ x in ε..(1 - ε), stepG xs r x * K_x x (truncGrid xs ε j) := fun j ↦
      abel_ftc hL hmono hxs0 hxsL hr0 hε.1 hε_14 hεL
        (hKx_deriv ε hε_mem _ (hy_in j)) (hKx_cont ε hε_mem _ (hy_in j))
    have h_lhs_step1 : lhs ε =
        - ∫ x in ε..(1 - ε), stepG xs r x *
          (∑ j : Fin (L + 1), r j * K_x x (truncGrid xs ε j)) := by
      have hswap : lhs ε = ∑ j : Fin (L + 1), r j *
          (∑ i : Fin (L + 1), r i * K (truncGrid xs ε i) (truncGrid xs ε j)) := by
        simp only [lhs]; rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun j _ ↦ by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
      rw [hswap]
      simp_rw [h1D_x, mul_neg, Finset.sum_neg_distrib]
      congr 1
      have hsum_j := intervalIntegral.integral_finsetSum (s := Finset.univ)
        (f := fun j x ↦ r j * (stepG xs r x * K_x x (truncGrid xs ε j)))
        fun j _ ↦ ((intervalIntegrable_stepG xs r ε (1 - ε)).mul_continuousOn
          ((Set.uIcc_of_le hε_le).symm ▸ hKx_cont ε hε_mem _ (hy_in j))).const_mul (r j)
      simp_rw [intervalIntegral.integral_const_mul] at hsum_j
      rw [← hsum_j]
      refine intervalIntegral.integral_congr fun x _ ↦ ?_
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
    have h1D_y : ∀ x ∈ Set.Icc ε (1 - ε),
        (∑ j : Fin (L + 1), r j * K_x x (truncGrid xs ε j)) =
          - ∫ y in ε..(1 - ε), stepG xs r y * K_xy x y := fun x hx ↦
      abel_ftc hL hmono hxs0 hxsL hr0 hε.1 hε_14 hεL
        (fun y hy ↦ hKxy_deriv ε hε_mem x hx y hy)
        ((hKxy_cont ε hε_mem).comp (continuous_const.prodMk continuous_id).continuousOn
          fun _ hy ↦ ⟨hx, hy⟩)
    obtain ⟨M, hM1, hM0, hfM⟩ := hf_lt ε hε_mem
    have h_summ_geom : Summable (fun n : ℕ ↦ (M ^ 2) ^ n) :=
      summable_geometric_of_lt_one (sq_nonneg M) (by nlinarith)
    let If : ℕ → ℝ := fun n ↦ ∫ y in ε..(1 - ε), stepG xs r y * (f y) ^ (n + 1)
    have hIf_bound : ∀ n : ℕ, ‖If n‖ ≤ C_G * M ^ (n + 1) := fun n ↦ by
      have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := ε) (b := 1 - ε)
          (C := C_G * M ^ (n + 1)) (f := fun y ↦ stepG xs r y * (f y) ^ (n + 1)) fun y hy ↦ by
        rw [Set.uIoc_of_le hε_le] at hy
        rw [norm_mul, norm_pow, Real.norm_eq_abs]
        exact mul_le_mul (stepG_norm_le xs r y)
          (pow_le_pow_left₀ (abs_nonneg _) (hfM y ⟨hy.1.le, hy.2⟩) _) (by positivity) hCG0
      exact hle.trans (mul_le_of_le_one_right (by positivity)
        (by rw [abs_of_nonneg (by linarith)]; linarith [hε.1]))
    have h_inner_eq : ∀ x ∈ Set.Icc ε (1 - ε),
        (∫ y in ε..(1 - ε), stepG xs r y * K_xy x y) =
          (c₀ + c₁ x) * IG ε + Ic₂ ε - ∑' n : ℕ, w n * (f x) ^ (n + 1) * If n := by
      intro x hx
      have h_int_1 : IntervalIntegrable (fun y ↦ stepG xs r y * (c₀ + c₁ x)) volume ε (1 - ε) :=
        (intervalIntegrable_stepG xs r ε (1 - ε)).mul_continuousOn continuousOn_const
      have h_int_2 : IntervalIntegrable (fun y ↦ stepG xs r y * c₂ y) volume ε (1 - ε) :=
        (intervalIntegrable_stepG xs r ε (1 - ε)).mul_continuousOn
          ((Set.uIcc_of_le hε_le).symm ▸ (hc₂_cont.mono hIcc_sub))
      have h_int_3 : IntervalIntegrable
          (fun y ↦ stepG xs r y * ∑' n : ℕ, w n * (f x) ^ (n + 1) * (f y) ^ (n + 1))
          volume ε (1 - ε) := by
        have hcont_y : ContinuousOn (fun y ↦ K_xy x y) (Set.Icc ε (1 - ε)) :=
          (hKxy_cont ε hε_mem).comp (continuous_const.prodMk continuous_id).continuousOn
            fun _ hy ↦ ⟨hx, hy⟩
        have h_int_K : IntervalIntegrable (fun y ↦ stepG xs r y * K_xy x y) volume ε (1 - ε) :=
          (intervalIntegrable_stepG xs r ε (1 - ε)).mul_continuousOn
            ((Set.uIcc_of_le hε_le).symm ▸ hcont_y)
        refine IntervalIntegrable.congr (fun y hy ↦ ?_) ((h_int_1.add h_int_2).sub h_int_K)
        rw [Set.uIoc_of_le hε_le] at hy
        rw [hKxy_eq ε hε_mem x hx y ⟨hy.1.le, hy.2⟩]; ring
      have hy_bnd : ∀ n : ℕ, ∀ y ∈ Set.Icc ε (1 - ε),
          ‖w n * (f x) ^ (n + 1) * (f y) ^ (n + 1)‖ ≤ C_w * (M ^ 2) ^ (n + 1) := by
        intro n y hy
        rw [norm_mul, norm_mul, norm_pow, norm_pow, Real.norm_eq_abs, Real.norm_eq_abs,
          Real.norm_eq_abs, abs_of_nonneg (hw0 n)]
        have hpow : |f x| ^ (n + 1) * |f y| ^ (n + 1) ≤ (M ^ 2) ^ (n + 1) := by
          rw [← mul_pow]
          exact pow_le_pow_left₀ (by positivity)
            ((mul_le_mul (hfM x hx) (hfM y hy) (abs_nonneg _) hM0).trans_eq (sq M).symm) _
        calc w n * |f x| ^ (n + 1) * |f y| ^ (n + 1)
            = w n * (|f x| ^ (n + 1) * |f y| ^ (n + 1)) := by ring
          _ ≤ C_w * (M ^ 2) ^ (n + 1) := mul_le_mul (hw_le n) hpow (by positivity) hCw0
      have h_summ_bnd : Summable (fun n : ℕ ↦ C_G * C_w * (M ^ 2) ^ (n + 1)) := by
        rw [show (fun n : ℕ ↦ C_G * C_w * (M ^ 2) ^ (n + 1)) =
            fun n ↦ (C_G * C_w * M ^ 2) * (M ^ 2) ^ n by ext n; rw [pow_succ']; ring]
        exact h_summ_geom.mul_left _
      have h_hs : HasSum (fun n ↦ ∫ y in ε..(1 - ε),
            stepG xs r y * (w n * (f x) ^ (n + 1) * (f y) ^ (n + 1)))
          (∫ y in ε..(1 - ε),
            stepG xs r y * ∑' n : ℕ, w n * (f x) ^ (n + 1) * (f y) ^ (n + 1)) := by
        refine intervalIntegral.hasSum_integral_of_dominated_convergence
          (fun n _ ↦ C_G * C_w * (M ^ 2) ^ (n + 1)) ?_ ?_ ?_ ?_ ?_
        · intro n
          have h_ii : IntervalIntegrable
              (fun y ↦ stepG xs r y * (w n * (f x) ^ (n + 1) * (f y) ^ (n + 1)))
              volume ε (1 - ε) :=
            (intervalIntegrable_stepG xs r ε (1 - ε)).mul_continuousOn
              ((Set.uIcc_of_le hε_le).symm ▸
                (continuousOn_const.mul ((hf_cont.mono hIcc_sub).pow (n + 1))))
          exact Set.uIoc_of_le hε_le ▸ h_ii.1.aestronglyMeasurable
        · intro n; refine ae_of_all _ fun y hy ↦ ?_; rw [Set.uIoc_of_le hε_le] at hy
          rw [norm_mul]
          exact (mul_le_mul (stepG_norm_le xs r y) (hy_bnd n y ⟨hy.1.le, hy.2⟩)
            (by positivity) hCG0).trans_eq (by ring)
        · exact ae_of_all _ fun _ _ ↦ h_summ_bnd
        · exact intervalIntegrable_const
        · refine ae_of_all _ fun y hy ↦ ?_; rw [Set.uIoc_of_le hε_le] at hy
          have hsy : Summable (fun n : ℕ ↦ w n * (f x) ^ (n + 1) * (f y) ^ (n + 1)) := by
            refine Summable.of_norm_bounded (h_summ_geom.mul_left (C_w * M ^ 2)) fun n ↦ ?_
            exact (hy_bnd n y ⟨hy.1.le, hy.2⟩).trans_eq (by rw [pow_succ']; ring)
          exact hsy.hasSum.mul_left (stepG xs r y)
      have hcongr : (∫ y in ε..(1 - ε), stepG xs r y * K_xy x y) =
          ∫ y in ε..(1 - ε), (stepG xs r y * (c₀ + c₁ x) + stepG xs r y * c₂ y -
            stepG xs r y * ∑' n : ℕ, w n * (f x) ^ (n + 1) * (f y) ^ (n + 1)) :=
        intervalIntegral.integral_congr fun y hy ↦ by
          rw [Set.uIcc_of_le hε_le] at hy; rw [hKxy_eq ε hε_mem x hx y hy]; ring
      rw [hcongr, intervalIntegral.integral_sub (h_int_1.add h_int_2) h_int_3,
        intervalIntegral.integral_add h_int_1 h_int_2, intervalIntegral.integral_mul_const,
        ← h_hs.tsum_eq]
      simp_rw [show ∀ n, (∫ y in ε..(1 - ε),
            stepG xs r y * (w n * (f x) ^ (n + 1) * (f y) ^ (n + 1))) =
          w n * (f x) ^ (n + 1) * If n from fun n ↦ by
        rw [show (fun y ↦ stepG xs r y * (w n * (f x) ^ (n + 1) * (f y) ^ (n + 1))) =
            fun y ↦ (w n * (f x) ^ (n + 1)) * (stepG xs r y * (f y) ^ (n + 1)) by ext y; ring,
          intervalIntegral.integral_const_mul]]
      simp only [IG, Ic₂]; ring
    have hx_bnd : ∀ n : ℕ, ∀ x ∈ Set.Icc ε (1 - ε),
        ‖w n * (f x) ^ (n + 1) * If n‖ ≤ C_w * C_G * (M ^ 2) ^ (n + 1) := by
      intro n x hx
      rw [norm_mul, norm_mul, norm_pow, Real.norm_eq_abs, abs_of_nonneg (hw0 n)]
      have h1 : |f x| ^ (n + 1) * ‖If n‖ ≤ C_G * (M ^ 2) ^ (n + 1) :=
        (mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) (hfM x hx) (n + 1))
          (hIf_bound n) (norm_nonneg _) (by positivity)).trans_eq
          (by rw [mul_left_comm, ← mul_pow, ← sq])
      calc w n * |f x| ^ (n + 1) * ‖If n‖
          = w n * (|f x| ^ (n + 1) * ‖If n‖) := by ring
        _ ≤ C_w * (C_G * (M ^ 2) ^ (n + 1)) := mul_le_mul (hw_le n) h1 (by positivity) hCw0
        _ = C_w * C_G * (M ^ 2) ^ (n + 1) := by ring
    have h_summ_x : Summable (fun n : ℕ ↦ C_w * C_G * (M ^ 2) ^ (n + 1)) := by
      rw [show (fun n : ℕ ↦ C_w * C_G * (M ^ 2) ^ (n + 1)) =
          fun n ↦ (C_w * C_G * M ^ 2) * (M ^ 2) ^ n by ext n; rw [pow_succ']; ring]
      exact h_summ_geom.mul_left _
    have h_hs_x : HasSum (fun n ↦ ∫ x in ε..(1 - ε), stepG xs r x * (w n * (f x) ^ (n + 1) * If n))
        (∫ x in ε..(1 - ε), stepG xs r x * ∑' n : ℕ, w n * (f x) ^ (n + 1) * If n) := by
      refine intervalIntegral.hasSum_integral_of_dominated_convergence
        (fun n _ ↦ C_G ^ 2 * C_w * (M ^ 2) ^ (n + 1)) ?_ ?_ ?_ ?_ ?_
      · intro n
        have h_ii : IntervalIntegrable
            (fun x ↦ stepG xs r x * (w n * (f x) ^ (n + 1) * If n)) volume ε (1 - ε) :=
          (intervalIntegrable_stepG xs r ε (1 - ε)).mul_continuousOn
            ((Set.uIcc_of_le hε_le).symm ▸
              ((continuousOn_const.mul ((hf_cont.mono hIcc_sub).pow (n + 1))).mul
                continuousOn_const))
        exact Set.uIoc_of_le hε_le ▸ h_ii.1.aestronglyMeasurable
      · intro n; refine ae_of_all _ fun x hx ↦ ?_; rw [Set.uIoc_of_le hε_le] at hx
        rw [norm_mul]
        calc ‖stepG xs r x‖ * ‖w n * (f x) ^ (n + 1) * If n‖
            ≤ C_G * (C_w * C_G * (M ^ 2) ^ (n + 1)) :=
              mul_le_mul (stepG_norm_le xs r x) (hx_bnd n x ⟨hx.1.le, hx.2⟩) (by positivity) hCG0
          _ = C_G ^ 2 * C_w * (M ^ 2) ^ (n + 1) := by ring
      · refine ae_of_all _ fun _ _ ↦ ?_
        rw [show (fun n : ℕ ↦ C_G ^ 2 * C_w * (M ^ 2) ^ (n + 1)) =
            fun n ↦ C_G * (C_w * C_G * (M ^ 2) ^ (n + 1)) by ext n; ring]
        exact h_summ_x.mul_left C_G
      · exact intervalIntegrable_const
      · refine ae_of_all _ fun x hx ↦ ?_; rw [Set.uIoc_of_le hε_le] at hx
        exact (Summable.of_norm_bounded h_summ_x
          (fun n ↦ hx_bnd n x ⟨hx.1.le, hx.2⟩)).hasSum.mul_left (stepG xs r x)
    have h_outer_congr : (∫ x in ε..(1 - ε), stepG xs r x *
          (∑ j : Fin (L + 1), r j * K_x x (truncGrid xs ε j))) =
        - ∫ x in ε..(1 - ε), (stepG xs r x * ((c₀ + c₁ x) * IG ε + Ic₂ ε) -
            stepG xs r x * ∑' n : ℕ, w n * (f x) ^ (n + 1) * If n) := by
      rw [← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_congr fun x hx ↦ ?_
      rw [Set.uIcc_of_le hε_le] at hx; rw [h1D_y x hx, h_inner_eq x hx]; ring
    have h_int_x1 : IntervalIntegrable
        (fun x ↦ stepG xs r x * ((c₀ + c₁ x) * IG ε + Ic₂ ε)) volume ε (1 - ε) :=
      (intervalIntegrable_stepG xs r ε (1 - ε)).mul_continuousOn
        ((Set.uIcc_of_le hε_le).symm ▸
          (((continuousOn_const.add (hc₁_cont.mono hIcc_sub)).mul continuousOn_const).add
            continuousOn_const))
    have h_int_x2 : IntervalIntegrable
        (fun x ↦ stepG xs r x * ∑' n : ℕ, w n * (f x) ^ (n + 1) * If n) volume ε (1 - ε) :=
      (intervalIntegrable_stepG xs r ε (1 - ε)).mul_continuousOn
        ((Set.uIcc_of_le hε_le).symm ▸
          continuousOn_tsum (fun n ↦
            (continuousOn_const.mul ((hf_cont.mono hIcc_sub).pow (n + 1))).mul continuousOn_const)
            h_summ_x hx_bnd)
    have h_tsum_nonneg : 0 ≤ ∑' n : ℕ, ∫ x in ε..(1 - ε),
        stepG xs r x * (w n * (f x) ^ (n + 1) * If n) := by
      refine tsum_nonneg fun n ↦ ?_
      have heq_n : (∫ x in ε..(1 - ε), stepG xs r x * (w n * (f x) ^ (n + 1) * If n)) =
          w n * (If n) ^ 2 := by
        rw [show (fun x ↦ stepG xs r x * (w n * (f x) ^ (n + 1) * If n)) =
            fun x ↦ (w n * If n) * (stepG xs r x * (f x) ^ (n + 1)) by ext x; ring,
          intervalIntegral.integral_const_mul]
        change (w n * If n) * If n = w n * (If n) ^ 2; ring
      rw [heq_n]; exact mul_nonneg (hw0 n) (sq_nonneg _)
    have h_x1_eq : (∫ x in ε..(1 - ε), stepG xs r x * ((c₀ + c₁ x) * IG ε + Ic₂ ε)) = rem ε := by
      have ha : IntervalIntegrable (fun x ↦ stepG xs r x * (c₀ * IG ε + Ic₂ ε)) volume ε (1 - ε) :=
        (intervalIntegrable_stepG xs r ε (1 - ε)).mul_continuousOn continuousOn_const
      have hb : IntervalIntegrable (fun x ↦ (stepG xs r x * c₁ x) * IG ε) volume ε (1 - ε) :=
        ((intervalIntegrable_stepG xs r ε (1 - ε)).mul_continuousOn
          ((Set.uIcc_of_le hε_le).symm ▸ (hc₁_cont.mono hIcc_sub))).mul_continuousOn
          continuousOn_const
      rw [show (fun x ↦ stepG xs r x * ((c₀ + c₁ x) * IG ε + Ic₂ ε)) =
          fun x ↦ (stepG xs r x * (c₀ * IG ε + Ic₂ ε)) +
            (stepG xs r x * c₁ x) * IG ε by ext x; ring,
        intervalIntegral.integral_add ha hb, intervalIntegral.integral_mul_const,
        intervalIntegral.integral_mul_const]
      simp only [rem, IG, Ic₁, Ic₂]; ring
    rw [h_lhs_step1, h_outer_congr, neg_neg, intervalIntegral.integral_sub h_int_x1 h_int_x2,
      h_x1_eq, ← h_hs_x.tsum_eq]
    linarith
  have h_tend_lhs : Tendsto lhs (𝓝[>] 0)
      (𝓝 (∑ i : Fin (L + 1), ∑ j : Fin (L + 1), r i * r j * K (xs i) (xs j))) := by
    have htg_lim : ∀ u : Fin (L + 1), Tendsto (fun ε ↦ truncGrid xs ε u) (𝓝[>] 0) (𝓝 (xs u)) := by
      intro u
      by_cases hu0 : u.1 = 0
      · have hu_eq : u = 0 := Fin.ext hu0
        subst hu_eq
        simp_rw [truncGrid_zero]
        rw [hxs0]
        exact continuousWithinAt_id
      · by_cases huL : u.1 = L
        · have hu_eq : u = ⟨L, Nat.lt_succ_self L⟩ := Fin.ext huL
          subst hu_eq
          simp_rw [truncGrid_last hL]
          rw [hxsL]
          simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
            (continuousWithinAt_id (s := Set.Ioi 0) (x := 0))
        · simp only [truncGrid, hu0, ↓reduceIte, huL]; exact tendsto_const_nhds
    refine tendsto_sum_nhdsWithin Finset.univ fun i _ ↦
      tendsto_sum_nhdsWithin Finset.univ fun j _ ↦ ?_
    refine tendsto_const_nhds.mul ?_
    have hmem : ∀ᶠ ε in (𝓝[>] (0 : ℝ)),
        (truncGrid xs ε i, truncGrid xs ε j) ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1 := by
      filter_upwards [Ioo_mem_nhdsGT hδ₀_pos] with ε hε
      have hε_14 : ε < 1 / 4 := by
        by_cases h1 : L = 1 <;> exact hε.2.trans_le (by simp [δ₀, h1])
      have hpt : ∀ u : Fin (L + 1), truncGrid xs ε u ∈ Set.Icc (0 : ℝ) 1 := fun u ↦ by
        by_cases hu0 : u.1 = 0
        · rw [show u = 0 from Fin.ext hu0, truncGrid_zero]; exact ⟨hε.1.le, by linarith⟩
        · by_cases huL : u.1 = L
          · rw [show u = ⟨L, Nat.lt_succ_self L⟩ from Fin.ext huL, truncGrid_last hL]
            exact ⟨by linarith, by linarith [hε.1]⟩
          · simp only [truncGrid, hu0, ↓reduceIte, huL]
            exact ⟨hxs0 ▸ hmono.monotone (Fin.zero_le u),
              hxsL ▸ hmono.monotone (Fin.le_def.mpr (Nat.le_of_lt_succ u.2))⟩
      exact ⟨hpt i, hpt j⟩
    exact (hK_cont (xs i, xs j)
      ⟨⟨hxs0 ▸ hmono.monotone (Fin.zero_le i),
        hxsL ▸ hmono.monotone (Fin.le_def.mpr (Nat.le_of_lt_succ i.2))⟩,
        ⟨hxs0 ▸ hmono.monotone (Fin.zero_le j),
          hxsL ▸ hmono.monotone (Fin.le_def.mpr (Nat.le_of_lt_succ j.2))⟩⟩).tendsto.comp
      (tendsto_nhdsWithin_iff.mpr ⟨(htg_lim i).prodMk_nhds (htg_lim j), hmem⟩)
  have h_tend_IG : Tendsto IG (𝓝[>] 0) (𝓝 0) :=
    tendsto_integral_stepG hmono hxs0 hxsL hr0 hr1
  have h_tend_rem : Tendsto rem (𝓝[>] 0) (𝓝 0) := by
    have hbound_rem : ∀ᶠ ε in (𝓝[>] (0 : ℝ)),
        ‖rem ε‖ ≤ (|c₀| * ‖IG ε‖ + C_G * C₂ + C_G * C₁) * ‖IG ε‖ := by
      filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 4)] with ε hε
      have hε_le : ε ≤ 1 - ε := by linarith [hε.2]
      have hlen : |(1 - ε) - ε| ≤ 1 := by rw [abs_of_nonneg (by linarith)]; linarith [hε.1]
      have hb1 : ‖Ic₁ ε‖ ≤ C_G * C₁ :=
        (intervalIntegral.norm_integral_le_of_norm_le_const (a := ε) (b := 1 - ε)
          (C := C_G * C₁) (f := fun t ↦ stepG xs r t * c₁ t) fun t ht ↦ by
            rw [Set.uIoc_of_le hε_le] at ht; rw [norm_mul]
            exact mul_le_mul (stepG_norm_le xs r t)
              (hC₁ t ⟨by linarith [hε.1, ht.1], by linarith [hε.1, ht.2]⟩)
              (norm_nonneg _) hCG0).trans (mul_le_of_le_one_right (by positivity) hlen)
      have hb2 : ‖Ic₂ ε‖ ≤ C_G * C₂ :=
        (intervalIntegral.norm_integral_le_of_norm_le_const (a := ε) (b := 1 - ε)
          (C := C_G * C₂) (f := fun t ↦ stepG xs r t * c₂ t) fun t ht ↦ by
            rw [Set.uIoc_of_le hε_le] at ht; rw [norm_mul]
            exact mul_le_mul (stepG_norm_le xs r t)
              (hC₂ t ⟨by linarith [hε.1, ht.1], by linarith [hε.1, ht.2]⟩)
              (norm_nonneg _) hCG0).trans (mul_le_of_le_one_right (by positivity) hlen)
      calc ‖(c₀ * IG ε + Ic₂ ε) * IG ε + Ic₁ ε * IG ε‖
          ≤ ‖(c₀ * IG ε + Ic₂ ε) * IG ε‖ + ‖Ic₁ ε * IG ε‖ := norm_add_le _ _
        _ = (‖c₀ * IG ε + Ic₂ ε‖ + ‖Ic₁ ε‖) * ‖IG ε‖ := by rw [norm_mul, norm_mul, add_mul]
        _ ≤ (|c₀| * ‖IG ε‖ + C_G * C₂ + C_G * C₁) * ‖IG ε‖ := by
            gcongr
            exact (norm_add_le _ _).trans (add_le_add (by rw [norm_mul, Real.norm_eq_abs]) hb2)
    refine squeeze_zero_norm' hbound_rem ?_
    have h_norm_IG : Tendsto (fun ε ↦ ‖IG ε‖) (𝓝[>] 0) (𝓝 0) := by simpa using h_tend_IG.norm
    simpa using (((tendsto_const_nhds.mul h_norm_IG).add tendsto_const_nhds).add
      tendsto_const_nhds).mul h_norm_IG
  exact le_of_tendsto_of_tendsto h_tend_lhs h_tend_rem h_le_rem

/-- Quadratic-form non-positivity for the `(x/k + y/k + (k(k-1)/2 - 1) xy / k^2)` kernel. -/
theorem termB_kernel_nonpos {k L : ℕ} (hk : 3 ≤ k) (hL : 1 ≤ L) {xs r : Fin (L + 1) → ℝ}
    (hmono : StrictMono xs) (hxs0 : xs 0 = 0) (hxsL : xs ⟨L, Nat.lt_succ_self L⟩ = 1)
    (hr0 : ∑ i, r i = 0) (hr1 : ∑ i, r i * xs i = 0) :
    ∑ i : Fin (L + 1), ∑ j : Fin (L + 1),
      r i * r j * Real.negMulLog (xs i / k + xs j / k +
        ((k : ℝ) * ((k : ℝ) - 1) / 2 - 1) * xs i * xs j / (k : ℝ) ^ 2) ≤ 0 := by
  have hk_pos : (0 : ℝ) < k := by positivity
  have hk_ne : (k : ℝ) ≠ 0 := hk_pos.ne'
  set c : ℝ := (k : ℝ) * ((k : ℝ) - 1) / 2 - 1
  have hc_pos : 0 < c := by
    have hk3 : (3 : ℝ) ≤ k := by exact_mod_cast hk
    dsimp only [c]; nlinarith
  let u : ℝ → ℝ → ℝ := fun x y ↦ x / k + y / k + c * x * y / (k : ℝ) ^ 2
  let β : ℝ → ℝ := fun t ↦ 1 / (1 + c * t / k)
  let K_x : ℝ → ℝ → ℝ := fun x y ↦ (1 / k + c * y / (k : ℝ) ^ 2) * (-Real.log (u x y) - 1)
  let K_xy : ℝ → ℝ → ℝ := fun x y ↦
    (c / (k : ℝ) ^ 2) * (-Real.log (u x y) - 1) -
      (1 / k + c * y / (k : ℝ) ^ 2) * (1 / k + c * x / (k : ℝ) ^ 2) / u x y
  have hβ_pos : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 < β t := fun t ht ↦
    div_pos one_pos (by have := mul_nonneg hc_pos.le ht.1; positivity)
  have hu_pos : ∀ ε ∈ Set.Ioo (0 : ℝ) (1 / 4), ∀ x ∈ Set.Icc ε (1 - ε), ∀ y ∈ Set.Icc ε (1 - ε),
      0 < u x y := fun ε hε x hx y hy ↦ by
    have hxy0 : 0 ≤ c * x * y / (k : ℝ) ^ 2 := by
      have hx0 : 0 ≤ x := hε.1.le.trans hx.1
      have hy0 : 0 ≤ y := hε.1.le.trans hy.1
      positivity
    dsimp only [u]; linarith [div_pos (hε.1.trans_le hx.1) hk_pos,
      div_nonneg (hε.1.le.trans hy.1) hk_pos.le]
  refine double_sum_kernel_nonpos hL hmono hxs0 hxsL hr0 hr1
      (K := fun x y ↦ Real.negMulLog (u x y)) (K_x := K_x) (K_xy := K_xy)
      (f := β) (c₁ := fun x ↦ (c / (k : ℝ) ^ 2) * Real.log (β x))
      (c₂ := fun y ↦ (c / (k : ℝ) ^ 2) * Real.log (β y))
      (c₀ := -(c / (k : ℝ) ^ 2) * (2 - Real.log c)) (ε₀ := 1 / 4) (C_w := c / (k : ℝ) ^ 2)
      (w := fun n ↦ (c / (k : ℝ) ^ 2) * (1 - 1 / ((n : ℝ) + 1)))
      (by norm_num) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · exact (Real.continuous_negMulLog.comp (by fun_prop)).continuousOn
  · refine continuousOn_const.mul (ContinuousOn.log ?_ fun t ht ↦ (hβ_pos t ht).ne')
    exact continuousOn_const.div
      (continuousOn_const.add ((continuousOn_const.mul continuousOn_id).div_const _))
      fun t ht ↦ by have := mul_nonneg hc_pos.le ht.1; positivity
  · refine continuousOn_const.mul (ContinuousOn.log ?_ fun t ht ↦ (hβ_pos t ht).ne')
    exact continuousOn_const.div
      (continuousOn_const.add ((continuousOn_const.mul continuousOn_id).div_const _))
      fun t ht ↦ by have := mul_nonneg hc_pos.le ht.1; positivity
  · exact continuousOn_const.div
      (continuousOn_const.add ((continuousOn_const.mul continuousOn_id).div_const _))
      fun t ht ↦ by have := mul_nonneg hc_pos.le ht.1; positivity
  · intro n; exact mul_nonneg (by positivity) (sub_nonneg.mpr (div_le_self zero_le_one
      (by linarith [show (0 : ℝ) ≤ n from Nat.cast_nonneg n])))
  · intro n; exact mul_le_of_le_one_right (by positivity) (sub_le_self 1 (by positivity))
  · intro ε hε y hy
    exact (continuousOn_const.add continuousOn_const).mul
      ((ContinuousOn.log (by fun_prop) fun x hx ↦ (hu_pos ε hε x hx y hy).ne').neg.sub
        continuousOn_const)
  · intro ε hε y hy x hx
    have hu_deriv : HasDerivAt (fun t : ℝ ↦ u t y) (1 / (k : ℝ) + c * y / (k : ℝ) ^ 2) x := by
      rw [show (fun t : ℝ ↦ u t y) = fun t : ℝ ↦ (1 / (k : ℝ) + c * y / (k : ℝ) ^ 2) * t + y / k by
        ext t; dsimp only [u]; ring]
      exact (((hasDerivAt_id x).const_mul _).add_const (y / k)).congr_deriv (by ring)
    have hcomp := (Real.hasDerivAt_negMulLog (hu_pos ε hε x hx y hy).ne').comp x hu_deriv
    change HasDerivAt (fun t ↦ Real.negMulLog (u t y))
      ((-Real.log (u x y) - 1) * (1 / (k : ℝ) + c * y / (k : ℝ) ^ 2)) x at hcomp
    exact hcomp.congr_deriv (by dsimp only [K_x]; ring)
  · intro ε hε
    refine ContinuousOn.sub
      (continuousOn_const.mul
        ((ContinuousOn.log (s := Set.Icc ε (1 - ε) ×ˢ Set.Icc ε (1 - ε)) (by fun_prop)
          fun p hp ↦ (hu_pos ε hε p.1 hp.1 p.2 hp.2).ne').neg.sub continuousOn_const))
      (ContinuousOn.div
        ((continuousOn_const.add ((continuousOn_const.mul continuousOn_snd).div_const _)).mul
          (continuousOn_const.add ((continuousOn_const.mul continuousOn_fst).div_const _)))
        (by fun_prop) fun p hp ↦ (hu_pos ε hε p.1 hp.1 p.2 hp.2).ne')
  · intro ε hε x hx y hy
    have hu_deriv : HasDerivAt (fun t : ℝ ↦ u x t) (1 / (k : ℝ) + c * x / (k : ℝ) ^ 2) y := by
      rw [show (fun t : ℝ ↦ u x t) = fun t : ℝ ↦ (1 / (k : ℝ) + c * x / (k : ℝ) ^ 2) * t + x / k by
        ext t; dsimp only [u]; ring]
      exact (((hasDerivAt_id y).const_mul _).add_const (x / k)).congr_deriv (by ring)
    have hd1 : HasDerivAt (fun t : ℝ ↦ 1 / (k : ℝ) + c * t / (k : ℝ) ^ 2) (c / (k : ℝ) ^ 2) y := by
      rw [show (fun t : ℝ ↦ 1 / (k : ℝ) + c * t / (k : ℝ) ^ 2) =
          fun t : ℝ ↦ (c / (k : ℝ) ^ 2) * t + 1 / (k : ℝ) by ext t; ring]
      exact (((hasDerivAt_id y).const_mul (c / (k : ℝ) ^ 2)).add_const (1 / (k : ℝ))).congr_deriv
        (by ring)
    have hd2 : HasDerivAt (fun t : ℝ ↦ -Real.log (u x t) - 1)
        (-((1 / (k : ℝ) + c * x / (k : ℝ) ^ 2) / u x y)) y :=
      ((hu_deriv.log (hu_pos ε hε x hx y hy).ne').neg).sub_const 1
    exact (hd1.mul hd2).congr_deriv (by dsimp only [K_xy]; ring)
  · intro ε hε
    refine ⟨β ε, ?_, (hβ_pos ε ⟨hε.1.le, by linarith [hε.2]⟩).le, fun t ht ↦ ?_⟩
    · dsimp only [β]
      rw [div_lt_one (by have := mul_pos hc_pos hε.1; positivity)]
      have hterm : 0 < c * ε / k := div_pos (mul_pos hc_pos hε.1) hk_pos
      linarith
    · have ht_pos : 0 < 1 + c * t / k := by
        have := mul_nonneg hc_pos.le (hε.1.le.trans ht.1); positivity
      have hε_pos : 0 < 1 + c * ε / k := by have := mul_pos hc_pos hε.1; positivity
      rw [abs_of_pos (div_pos one_pos ht_pos)]; dsimp only [β]
      exact div_le_div_of_nonneg_left zero_le_one hε_pos (by gcongr; exact ht.1)
  · intro ε hε x hx y hy
    have hbx_pos : 0 < β x := hβ_pos x ⟨hε.1.le.trans hx.1, hx.2.trans (by linarith [hε.1])⟩
    have hby_pos : 0 < β y := hβ_pos y ⟨hε.1.le.trans hy.1, hy.2.trans (by linarith [hε.1])⟩
    have hbx_lt : β x < 1 := by
      dsimp only [β]
      have hx_pos : 0 < x := hε.1.trans_le hx.1
      rw [div_lt_one (by have := mul_pos hc_pos hx_pos; positivity)]
      have hterm : 0 < c * x / k := div_pos (mul_pos hc_pos hx_pos) hk_pos
      linarith
    have hby_lt : β y < 1 := by
      dsimp only [β]
      have hy_pos : 0 < y := hε.1.trans_le hy.1
      rw [div_lt_one (by have := mul_pos hc_pos hy_pos; positivity)]
      have hterm : 0 < c * y / k := div_pos (mul_pos hc_pos hy_pos) hk_pos
      linarith
    set s := β x * β y
    have hs_pos : 0 < s := mul_pos hbx_pos hby_pos
    have hs_lt : s < 1 :=
      (mul_lt_mul' hbx_lt.le hby_lt hby_pos.le zero_lt_one).trans_eq (one_mul 1)
    have hs_abs : |s| < 1 := by rw [abs_of_pos hs_pos]; exact hs_lt
    have h1s_pos : 0 < 1 - s := sub_pos.mpr hs_lt
    have hx_pos : 0 < x := hε.1.trans_le hx.1
    have hy_pos : 0 < y := hε.1.trans_le hy.1
    have hcx_pos : 0 < 1 + c * x / k := by positivity
    have hcy_pos : 0 < 1 + c * y / k := by positivity
    have hu_s : u x y = (1 - s) / (c * s) := by
      have h1 : c * u x y = (1 + c * x / k) * (1 + c * y / k) - 1 := by
        dsimp only [u]; field_simp; ring
      have h2 : s * ((1 + c * x / k) * (1 + c * y / k)) = 1 := by
        dsimp only [s, β]
        have hkcx : (k : ℝ) + c * x ≠ 0 := by positivity
        have hkcy : (k : ℝ) + c * y ≠ 0 := by positivity
        field_simp [hcx_pos.ne', hcy_pos.ne', hkcx, hkcy]
      rw [eq_div_iff (mul_ne_zero hc_pos.ne' hs_pos.ne')]
      have hcancel : c * u x y * (c * s) = c * ((1 - s) * s⁻¹ * s) := by
        calc c * u x y * (c * s)
            = c * ((1 + c * x / k) * (1 + c * y / k) - 1) * s := by rw [h1]; ring
          _ = c * (s * ((1 + c * x / k) * (1 + c * y / k)) - s) := by ring
          _ = c * (1 - s) := by rw [h2]
          _ = c * ((1 - s) * s⁻¹ * s) := by rw [inv_mul_cancel_right₀ hs_pos.ne']
      calc u x y * (c * s)
          = (c * u x y * (c * s)) / c := by field_simp [hc_pos.ne']
        _ = (c * (1 - s)) / c := by
            rw [hcancel, inv_mul_cancel_right₀ hs_pos.ne']
        _ = 1 - s := by field_simp [hc_pos.ne']
    have hlog_u :
        Real.log (u x y) = Real.log (1 - s) - Real.log c - Real.log (β x) - Real.log (β y) := by
      rw [hu_s, Real.log_div h1s_pos.ne' (mul_pos hc_pos hs_pos).ne',
        Real.log_mul hc_pos.ne' hs_pos.ne', Real.log_mul hbx_pos.ne' hby_pos.ne']; ring
    have hquot : (1 / k + c * y / (k : ℝ) ^ 2) * (1 / k + c * x / (k : ℝ) ^ 2) / u x y =
        (c / (k : ℝ) ^ 2) * (1 / (1 - s)) := by
      have hprod : (1 / k + c * y / (k : ℝ) ^ 2) * (1 / k + c * x / (k : ℝ) ^ 2) =
          1 / ((k : ℝ) ^ 2 * s) := by
        dsimp only [s, β]; field_simp [hcx_pos.ne', hcy_pos.ne', hk_ne]
      rw [hprod, hu_s]; field_simp [hc_pos.ne', hs_pos.ne', hk_ne, h1s_pos.ne']
    have h_geom : HasSum (fun n : ℕ ↦ s ^ (n + 1)) (1 / (1 - s) - 1) := by
      have h0 := hasSum_geometric_of_abs_lt_one hs_abs
      rw [← hasSum_nat_add_iff' 1] at h0
      simpa only [Finset.range_one, Finset.sum_singleton, pow_zero, one_div] using h0
    have h_tsum_eq : ∑' n : ℕ, (1 - 1 / ((n : ℝ) + 1)) * s ^ (n + 1) =
        1 / (1 - s) - 1 + Real.log (1 - s) := by
      rw [show (fun n : ℕ ↦ (1 - 1 / ((n : ℝ) + 1)) * s ^ (n + 1)) =
          fun n : ℕ ↦ s ^ (n + 1) - s ^ (n + 1) / ((n : ℝ) + 1) by ext n; ring,
        (h_geom.sub (Real.hasSum_pow_div_log_of_abs_lt_one hs_abs)).tsum_eq]; ring
    have h_tsum_scaled : (∑' n : ℕ, (c / (k : ℝ) ^ 2) * (1 - 1 / ((n : ℝ) + 1)) *
        (β x) ^ (n + 1) * (β y) ^ (n + 1)) =
        (c / (k : ℝ) ^ 2) * (1 / (1 - s) - 1 + Real.log (1 - s)) := by
      rw [show (fun n : ℕ ↦ (c / (k : ℝ) ^ 2) * (1 - 1 / ((n : ℝ) + 1)) *
            (β x) ^ (n + 1) * (β y) ^ (n + 1)) =
          fun n : ℕ ↦ (c / (k : ℝ) ^ 2) * ((1 - 1 / ((n : ℝ) + 1)) * s ^ (n + 1)) by
            ext n; dsimp only [s]; rw [mul_pow]; ring,
        tsum_mul_left, h_tsum_eq]
    rw [h_tsum_scaled]; dsimp only [K_xy]; rw [hlog_u, hquot]; ring

/-- Quadratic-form non-positivity for `(x/k + y/k - (2k - j + 1) xy / k^2)` (`1 ≤ j < k`). -/
theorem termC_kernel_nonpos {k L j_idx : ℕ} (hk : 3 ≤ k) (hj1 : 1 ≤ j_idx) (hjk : j_idx < k)
    (hL : 1 ≤ L) {xs r : Fin (L + 1) → ℝ} (hmono : StrictMono xs) (hxs0 : xs 0 = 0)
    (hxsL : xs ⟨L, Nat.lt_succ_self L⟩ = 1) (hr0 : ∑ i, r i = 0) (hr1 : ∑ i, r i * xs i = 0) :
    ∑ i : Fin (L + 1), ∑ j : Fin (L + 1),
      r i * r j * Real.negMulLog (xs i / k + xs j / k -
        (2 * (k : ℝ) - (j_idx : ℝ) + 1) * xs i * xs j / (k : ℝ) ^ 2) ≤ 0 := by
  have hk_pos : (0 : ℝ) < k := by positivity
  have hk_ne : (k : ℝ) ≠ 0 := hk_pos.ne'
  set d : ℝ := 2 * (k : ℝ) - (j_idx : ℝ) + 1
  have hj1_r : (1 : ℝ) ≤ j_idx := by exact_mod_cast hj1
  have hjk_r : (j_idx : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hjk
  have hd_pos : 0 < d := by
    have hk3 : (3 : ℝ) ≤ k := by exact_mod_cast hk
    dsimp only [d]; linarith
  let u : ℝ → ℝ → ℝ := fun x y ↦ x / k + y / k - d * x * y / (k : ℝ) ^ 2
  let α : ℝ → ℝ := fun t ↦ 1 - d * t / k
  let K_x : ℝ → ℝ → ℝ := fun x y ↦ (1 / k - d * y / (k : ℝ) ^ 2) * (-Real.log (u x y) - 1)
  let K_xy : ℝ → ℝ → ℝ := fun x y ↦
    -(d / (k : ℝ) ^ 2) * (-Real.log (u x y) - 1) -
      (1 / k - d * y / (k : ℝ) ^ 2) * (1 / k - d * x / (k : ℝ) ^ 2) / u x y
  have hα_abs : ∀ ε ∈ Set.Ioo (0 : ℝ) (1 / 4), ∀ t ∈ Set.Icc ε (1 - ε), |α t| ≤ 1 - ε := by
    intro ε hε t ht
    have hdk1 : 1 ≤ d / k := (one_le_div hk_pos).mpr (by dsimp only [d]; linarith)
    have hdk2 : d / k ≤ 2 := (div_le_iff₀ hk_pos).mpr (by dsimp only [d]; linarith)
    have h1 : ε ≤ d * t / k := by
      calc ε = 1 * ε := (one_mul ε).symm
        _ ≤ (d / k) * t := mul_le_mul hdk1 ht.1 hε.1.le (by positivity)
        _ = d * t / k := by ring
    have h2 : d * t / k ≤ 2 * (1 - ε) := by
      calc d * t / k = (d / k) * t := by ring
        _ ≤ 2 * (1 - ε) := mul_le_mul hdk2 ht.2 (hε.1.le.trans ht.1) (by positivity)
    exact abs_le.mpr ⟨by dsimp only [α]; linarith [hε.1], by dsimp only [α]; linarith⟩
  have hu_factor : ∀ x y : ℝ, d * u x y = 1 - α x * α y := fun x y ↦ by
    dsimp only [u, α]; field_simp [hd_pos.ne', hk_ne]; ring
  have hu_pos : ∀ ε ∈ Set.Ioo (0 : ℝ) (1 / 4), ∀ x ∈ Set.Icc ε (1 - ε), ∀ y ∈ Set.Icc ε (1 - ε),
      0 < u x y := fun ε hε x hx y hy ↦ by
    have h1 : |α x * α y| ≤ (1 - ε) ^ 2 := by
      rw [abs_mul, sq]
      exact mul_le_mul (hα_abs ε hε x hx) (hα_abs ε hε y hy) (abs_nonneg _) (by linarith [hε.2])
    have h1ε : (1 - ε) ^ 2 < 1 := by nlinarith [hε.1, hε.2]
    exact pos_of_mul_pos_right (by rw [hu_factor]; linarith [(abs_le.mp h1).2]) hd_pos.le
  refine double_sum_kernel_nonpos hL hmono hxs0 hxsL hr0 hr1
      (K := fun x y ↦ Real.negMulLog (u x y)) (K_x := K_x) (K_xy := K_xy)
      (f := α) (c₁ := 0) (c₂ := 0)
      (c₀ := (d / (k : ℝ) ^ 2) * (1 - Real.log d)) (ε₀ := 1 / 4) (C_w := 2 * d / (k : ℝ) ^ 2)
      (w := fun n ↦ (d / (k : ℝ) ^ 2) * (1 + 1 / ((n : ℝ) + 1)))
      (by norm_num) ?_ continuousOn_const continuousOn_const (by fun_prop)
      (fun _ ↦ by positivity) ?_ ?_ ?_ ?_ ?_
      (fun ε hε ↦ ⟨1 - ε, by linarith [hε.1], by linarith [hε.2], hα_abs ε hε⟩) ?_
  · exact (Real.continuous_negMulLog.comp (by fun_prop)).continuousOn
  · intro n
    have hle1 : 1 / ((n : ℝ) + 1) ≤ 1 :=
      div_le_self zero_le_one (by linarith [show (0 : ℝ) ≤ n from Nat.cast_nonneg n])
    calc (d / (k : ℝ) ^ 2) * (1 + 1 / ((n : ℝ) + 1))
        ≤ (d / (k : ℝ) ^ 2) * 2 := by gcongr; linarith
      _ = 2 * d / (k : ℝ) ^ 2 := by ring
  · intro ε hε y hy
    exact (continuousOn_const.sub continuousOn_const).mul
      ((ContinuousOn.log (by fun_prop) fun x hx ↦ (hu_pos ε hε x hx y hy).ne').neg.sub
        continuousOn_const)
  · intro ε hε y hy x hx
    have hu_deriv : HasDerivAt (fun t : ℝ ↦ u t y) (1 / (k : ℝ) - d * y / (k : ℝ) ^ 2) x := by
      rw [show (fun t : ℝ ↦ u t y) = fun t : ℝ ↦ (1 / (k : ℝ) - d * y / (k : ℝ) ^ 2) * t + y / k by
        ext t; dsimp only [u]; ring]
      exact (((hasDerivAt_id x).const_mul _).add_const (y / k)).congr_deriv (by ring)
    have hcomp := (Real.hasDerivAt_negMulLog (hu_pos ε hε x hx y hy).ne').comp x hu_deriv
    change HasDerivAt (fun t ↦ Real.negMulLog (u t y))
      ((-Real.log (u x y) - 1) * (1 / (k : ℝ) - d * y / (k : ℝ) ^ 2)) x at hcomp
    exact hcomp.congr_deriv (by dsimp only [K_x]; ring)
  · intro ε hε
    refine ContinuousOn.sub
      (continuousOn_const.mul
        ((ContinuousOn.log (s := Set.Icc ε (1 - ε) ×ˢ Set.Icc ε (1 - ε)) (by fun_prop)
          fun p hp ↦ (hu_pos ε hε p.1 hp.1 p.2 hp.2).ne').neg.sub continuousOn_const))
      (ContinuousOn.div
        ((continuousOn_const.sub ((continuousOn_const.mul continuousOn_snd).div_const _)).mul
          (continuousOn_const.sub ((continuousOn_const.mul continuousOn_fst).div_const _)))
        (by fun_prop) fun p hp ↦ (hu_pos ε hε p.1 hp.1 p.2 hp.2).ne')
  · intro ε hε x hx y hy
    have hu_deriv : HasDerivAt (fun t : ℝ ↦ u x t) (1 / (k : ℝ) - d * x / (k : ℝ) ^ 2) y := by
      rw [show (fun t : ℝ ↦ u x t) = fun t : ℝ ↦ (1 / (k : ℝ) - d * x / (k : ℝ) ^ 2) * t + x / k by
        ext t; dsimp only [u]; ring]
      exact (((hasDerivAt_id y).const_mul _).add_const (x / k)).congr_deriv (by ring)
    have hd1 : HasDerivAt (fun t : ℝ ↦ 1 / (k : ℝ) - d * t / (k : ℝ) ^ 2)
        (-(d / (k : ℝ) ^ 2)) y := by
      rw [show (fun t : ℝ ↦ 1 / (k : ℝ) - d * t / (k : ℝ) ^ 2) =
          fun t : ℝ ↦ -(d / (k : ℝ) ^ 2) * t + 1 / (k : ℝ) by ext t; ring]
      exact (((hasDerivAt_id y).const_mul (-(d / (k : ℝ) ^ 2))).add_const (1 / (k : ℝ))).congr_deriv
        (by ring)
    have hd2 : HasDerivAt (fun t : ℝ ↦ -Real.log (u x t) - 1)
        (-((1 / (k : ℝ) - d * x / (k : ℝ) ^ 2) / u x y)) y :=
      ((hu_deriv.log (hu_pos ε hε x hx y hy).ne').neg).sub_const 1
    exact (hd1.mul hd2).congr_deriv (by dsimp only [K_xy]; ring)
  · intro ε hε x hx y hy
    set r_xy := α x * α y
    have hr_abs : |r_xy| < 1 := by
      rw [show r_xy = α x * α y from rfl, abs_mul]
      have h1ε_lt : 1 - ε < 1 := by linarith [hε.1]
      have h1ε_0 : 0 ≤ 1 - ε := by linarith [hε.2]
      calc |α x| * |α y| ≤ (1 - ε) * (1 - ε) :=
            mul_le_mul (hα_abs ε hε x hx) (hα_abs ε hε y hy) (abs_nonneg _) h1ε_0
        _ < 1 * 1 := mul_lt_mul' h1ε_lt.le h1ε_lt h1ε_0 zero_lt_one
        _ = 1 := one_mul 1
    have h1r_pos : 0 < 1 - r_xy := sub_pos.mpr (abs_lt.mp hr_abs).2
    have hu_r : u x y = (1 - r_xy) / d := (eq_div_iff hd_pos.ne').mpr (by linarith [hu_factor x y])
    have hlog_u : Real.log (u x y) = Real.log (1 - r_xy) - Real.log d := by
      rw [hu_r, Real.log_div h1r_pos.ne' hd_pos.ne']
    have hquot : (1 / k - d * y / (k : ℝ) ^ 2) * (1 / k - d * x / (k : ℝ) ^ 2) / u x y =
        (d / (k : ℝ) ^ 2) * (1 / (1 - r_xy) - 1) := by
      rw [div_eq_iff (hu_pos ε hε x hx y hy).ne', hu_r]
      have hlhs : (1 / k - d * y / (k : ℝ) ^ 2) * (1 / k - d * x / (k : ℝ) ^ 2) =
          r_xy / (k : ℝ) ^ 2 := by
        dsimp only [r_xy, α]; field_simp [hk_ne]
      rw [hlhs]; field_simp [hk_ne, hd_pos.ne', h1r_pos.ne']; ring
    have h_geom : HasSum (fun n : ℕ ↦ r_xy ^ (n + 1)) (1 / (1 - r_xy) - 1) := by
      have h0 := hasSum_geometric_of_abs_lt_one hr_abs
      rw [← hasSum_nat_add_iff' 1] at h0
      simpa only [Finset.range_one, Finset.sum_singleton, pow_zero, one_div] using h0
    have h_tsum_eq : ∑' n : ℕ, (1 + 1 / ((n : ℝ) + 1)) * r_xy ^ (n + 1) =
        1 / (1 - r_xy) - 1 - Real.log (1 - r_xy) := by
      rw [show (fun n : ℕ ↦ (1 + 1 / ((n : ℝ) + 1)) * r_xy ^ (n + 1)) =
          fun n : ℕ ↦ r_xy ^ (n + 1) + r_xy ^ (n + 1) / ((n : ℝ) + 1) by ext n; ring,
        (h_geom.add (Real.hasSum_pow_div_log_of_abs_lt_one hr_abs)).tsum_eq]; ring
    have h_tsum_scaled : (∑' n : ℕ, (d / (k : ℝ) ^ 2) * (1 + 1 / ((n : ℝ) + 1)) *
        (α x) ^ (n + 1) * (α y) ^ (n + 1)) =
        (d / (k : ℝ) ^ 2) * (1 / (1 - r_xy) - 1 - Real.log (1 - r_xy)) := by
      rw [show (fun n : ℕ ↦ (d / (k : ℝ) ^ 2) * (1 + 1 / ((n : ℝ) + 1)) *
            (α x) ^ (n + 1) * (α y) ^ (n + 1)) =
          fun n : ℕ ↦ (d / (k : ℝ) ^ 2) * ((1 + 1 / ((n : ℝ) + 1)) * r_xy ^ (n + 1)) by
            ext n; dsimp only [r_xy]; rw [mul_pow]; ring,
        tsum_mul_left, h_tsum_eq]
    rw [h_tsum_scaled]; dsimp only [K_xy]; rw [hlog_u, hquot]; simp only [Pi.zero_apply]; ring

end ConcavityKernel

end Papers.arxiv_2305_19338
