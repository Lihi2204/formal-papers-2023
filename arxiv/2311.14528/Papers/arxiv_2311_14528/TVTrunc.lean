module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maria Colombo, Gianluca Crippa, Elio
   Marconi, Laura V. Spinolo, "An overview on the local limit of non-local conservation laws,
   and a new proof of a compactness estimate", arXiv:2311.14528,
   https://arxiv.org/abs/2311.14528. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_14528.Defs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic

/-!
# Truncated Total Variation Combinatorics and Alternating `σᵢ` Estimates

Formalizes the finite-grid combinatorics, alternating extremal formula `\eqref{e:moddeven}`,
Abel-summation `σᵢ` telescope (`\eqref{e:sigma1}`, `\eqref{e:sigma}`, `\eqref{e:j1}`,
`\eqref{e:j2}`, `\eqref{e:sigmai}`, `\eqref{e:tesi}`), and Section 3.2 heuristic (`x₁ < x₂ < x₃`)
from `JEDP20.tex` (`arXiv:2311.14528v1`, Sections 3.2 and 4.1 Steps 3–5).
-/

public section

noncomputable section

namespace Papers.arxiv_2311_14528

open Filter Function MeasureTheory Set

/-! ### Grid Padding, Minimal-Length Pruning, and `\eqref{e:moddeven}` -/

section GridCombinatorics

/-- `gridVariation` is always nonnegative. -/
theorem gridVariation_nonneg (uMinus : ℝ) (w : ℝ → ℝ) {N : ℕ} (x : Fin N → ℝ) :
    0 ≤ gridVariation uMinus w x := by
  by_cases h : 0 < N
  · rw [gridVariation_of_pos uMinus w h]
    exact add_nonneg (abs_nonneg _) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
  · simp [gridVariation_def, h]

private def natSeq (uMinus : ℝ) (w : ℝ → ℝ) {m : ℕ} (x : Fin m → ℝ) (k : ℕ) : ℝ :=
  if _ : k = 0 then uMinus else if hk : k ≤ m then w (x ⟨k - 1, by omega⟩) else 0

private theorem natSeq_succ (uMinus : ℝ) (w : ℝ → ℝ) {m : ℕ} (x : Fin m → ℝ)
    {k : ℕ} (hk : k < m) : natSeq uMinus w x (k + 1) = w (x ⟨k, hk⟩) := by simp [natSeq, hk]

private theorem gridVariation_eq_range_natSeq (uMinus : ℝ) (w : ℝ → ℝ) {m : ℕ} (hm : 0 < m)
    (x : Fin m → ℝ) : gridVariation uMinus w x =
      ∑ k ∈ Finset.range m, |natSeq uMinus w x (k + 1) - natSeq uMinus w x k| := by
  rw [gridVariation_of_pos uMinus w hm]
  conv_rhs => rw [show Finset.range m = Finset.range ((m - 1) + 1) by congr 1; omega,
    Finset.sum_range_succ', add_comm]
  congr 1; · simp [natSeq, Nat.succ_le_of_lt hm]
  · rw [← Fin.sum_univ_eq_sum_range]; exact Finset.sum_congr rfl fun i _ ↦ by
      simp [natSeq_succ _ _ _ (by omega : i.1 < m), natSeq_succ _ _ _ (by omega : i.1 + 1 < m)]

/-- Padding an `m`-point grid (`0 < m ≤ N`) by repeating `x 0` at the front preserves
`IsTruncGrid a b` and `gridVariation`. -/
theorem exists_padded_grid_of_le (uMinus : ℝ) (w : ℝ → ℝ) {a b : ℝ} {m N : ℕ}
    (hm : 0 < m) (hmN : m ≤ N) {x : Fin m → ℝ} (hx : IsTruncGrid a b x) :
    ∃ y : Fin N → ℝ, IsTruncGrid a b y ∧ gridVariation uMinus w y = gridVariation uMinus w x := by
  rcases isTruncGrid_iff.mp hx with ⟨_, hx_mono, hx0, hxb⟩
  have hN : 0 < N := hm.trans_le hmN
  let y : Fin N → ℝ := fun k ↦ x ⟨k.1 - (N - m), by omega⟩
  refine ⟨y, isTruncGrid_iff.mpr ⟨hN, fun i j hij ↦ hx_mono (Fin.mk_le_mk.mpr
    (Nat.sub_le_sub_right (Fin.mk_le_mk.mp hij) _)), by simpa [y] using hx0,
    by simpa [y, show N - 1 - (N - m) = m - 1 by omega] using hxb⟩, ?_⟩
  rw [gridVariation_eq_range_natSeq uMinus w hN, gridVariation_eq_range_natSeq uMinus w hm,
    show Finset.range N = Finset.range ((N - m + (m - 1)) + 1) by congr 1; omega,
    Finset.sum_range_succ', Finset.sum_range_add,
    show Finset.range m = Finset.range ((m - 1) + 1) by congr 1; omega, Finset.sum_range_succ',
    Finset.sum_eq_zero (fun i hi ↦ by
      have := Finset.mem_range.mp hi
      simp [natSeq_succ _ _ _ (by omega : i + 1 < N), natSeq_succ _ _ _ (by omega : i < N), y,
        Nat.sub_eq_zero_of_le (by omega : i + 1 ≤ N - m),
        Nat.sub_eq_zero_of_le (by omega : i ≤ N - m)]), zero_add]
  congr 1
  · exact Finset.sum_congr rfl fun j hj ↦ by
      have := Finset.mem_range.mp hj
      simp [natSeq_succ _ _ _ (by omega : N - m + j + 1 < N),
        natSeq_succ _ _ _ (by omega : N - m + j < N),
        natSeq_succ _ _ _ (by omega : j + 1 < m), natSeq_succ _ _ _ (by omega : j < m), y,
        show N - m + j + 1 - (N - m) = j + 1 by omega,
        show N - m + j - (N - m) = j by omega]
  · simp [natSeq_succ _ _ _ hN, natSeq_succ _ _ _ hm, show natSeq uMinus w y 0 = uMinus from rfl,
      show natSeq uMinus w x 0 = uMinus from rfl, y]

private theorem abs_sub_lt_abs_sub_add_abs_sub_imp {a b c : ℝ}
    (h : |c - a| < |b - a| + |c - b|) : (b - a) * (c - b) < 0 := by
  by_contra hge; push Not at hge
  rcases mul_nonneg_iff.mp hge with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [abs_of_nonneg h1, abs_of_nonneg h2, abs_of_nonneg (by linarith : 0 ≤ c - a)] at h; linarith
  · rw [abs_of_nonpos h1, abs_of_nonpos h2, abs_of_nonpos (by linarith : c - a ≤ 0)] at h; linarith

private theorem le_of_abs_perturbation {a b c y : ℝ} (ha : a ≤ b) (hc : c ≤ b)
    (h : |y - a| + |c - y| ≤ |b - a| + |c - b|) : y ≤ b := by
  rw [abs_of_nonneg (sub_nonneg.mpr ha), abs_sub_comm c b, abs_of_nonneg (sub_nonneg.mpr hc)] at h
  linarith [le_abs_self (y - a), neg_le_abs (c - y)]

private theorem mul_neg_of_unit_sq {c a b : ℝ} (hc : c * c = 1) (ha : 0 < c * a)
    (hab : a * b < 0) : c * b < 0 := neg_of_mul_neg_right
  (by rw [show c * a * (c * b) = c * c * (a * b) by ring, hc, one_mul]; exact hab) ha.le

private def deleteGrid {m : ℕ} (x : Fin m → ℝ) (k : Fin (m - 1)) : Fin (m - 1) → ℝ :=
  fun j ↦ if j.1 < k.1 then x ⟨j.1, by omega⟩ else x ⟨j.1 + 1, by omega⟩

private theorem deleteGrid_isTruncGrid {a b : ℝ} {m : ℕ} (hm2 : 1 < m) {x : Fin m → ℝ}
    (hx : IsTruncGrid a b x) (k : Fin (m - 1)) : IsTruncGrid a b (deleteGrid x k) := by
  rcases isTruncGrid_iff.mp hx with ⟨_, hx_mono, hx0, hxb⟩
  refine isTruncGrid_iff.mpr ⟨by omega, fun i j hij ↦ ?_, ?_, ?_⟩
  · have := Fin.mk_le_mk.mp hij; dsimp [deleteGrid]
    split_ifs <;> exact hx_mono (Fin.mk_le_mk.mpr (by omega))
  · dsimp [deleteGrid]; split_ifs
    exacts [hx0, hx0.trans (hx_mono (Fin.mk_le_mk.mpr (by omega)))]
  · simpa [deleteGrid, show ¬ (m - 1 - 1 < k.1) by omega,
      show m - 1 - 1 + 1 = m - 1 by omega] using hxb

private theorem gridVariation_sub_deleteGrid (uMinus : ℝ) (w : ℝ → ℝ) {m : ℕ} (hm2 : 1 < m)
    (x : Fin m → ℝ) (k : Fin (m - 1)) :
    gridVariation uMinus w x - gridVariation uMinus w (deleteGrid x k) =
      |natSeq uMinus w x (k.1 + 1) - natSeq uMinus w x k.1| +
        |natSeq uMinus w x (k.1 + 2) - natSeq uMinus w x (k.1 + 1)| -
        |natSeq uMinus w x (k.1 + 2) - natSeq uMinus w x k.1| := by
  let a := natSeq uMinus w x; let b := natSeq uMinus w (deleteGrid x k)
  let f : ℕ → ℝ := fun j ↦ |a (j + 1) - a j|; let g : ℕ → ℝ := fun j ↦ |b (j + 1) - b j|
  have hpre : ∀ j ≤ k.1, b j = a j := fun j hj ↦ by
    cases j with | zero => rfl | succ j =>
      simp [a, b, natSeq_succ _ _ _ (by omega : j < m - 1),
        natSeq_succ _ _ _ (by omega : j < m), deleteGrid, show j < k.1 by omega]
  have hsuf : ∀ j, k.1 < j → j ≤ m - 1 → b j = a (j + 1) := fun j hkj hjm ↦ by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
    simp [a, b, natSeq_succ _ _ _ (by omega : j < m - 1),
      natSeq_succ _ _ _ (by omega : j + 1 < m), deleteGrid, show ¬ (j < k.1) by omega]
  have h1 : ∑ j ∈ Finset.range k.1, g j = ∑ j ∈ Finset.range k.1, f j := Finset.sum_congr rfl
    fun j hj ↦ by
      have := Finset.mem_range.mp hj
      dsimp only [f, g]
      rw [hpre j (by omega), hpre (j + 1) (by omega)]
  have h2 : ∑ j ∈ Finset.range (m - 2 - k.1), g (k.1 + 1 + j) =
      ∑ j ∈ Finset.range (m - 2 - k.1), f (k.1 + 2 + j) := Finset.sum_congr rfl fun j hj ↦ by
    have := Finset.mem_range.mp hj
    simp only [f, g, hsuf (k.1 + 1 + j + 1) (by omega) (by omega),
      hsuf (k.1 + 1 + j) (by omega) (by omega)]; ring_nf
  rw [gridVariation_eq_range_natSeq uMinus w (by omega : 0 < m),
    gridVariation_eq_range_natSeq uMinus w (by omega : 0 < m - 1)]
  change (∑ j ∈ Finset.range m, f j) - ∑ j ∈ Finset.range (m - 1), g j = _
  rw [show Finset.range m = Finset.range (k.1 + 2 + (m - 2 - k.1)) by congr 1; omega,
    Finset.sum_range_add, Finset.sum_range_succ, Finset.sum_range_succ,
    show Finset.range (m - 1) = Finset.range (k.1 + 1 + (m - 2 - k.1)) by congr 1; omega,
    Finset.sum_range_add, Finset.sum_range_succ, h1, h2, show g k.1 = |a (k.1 + 2) - a k.1| by
      simp only [g, hpre k.1 le_rfl, hsuf (k.1 + 1) (by omega) (by omega)]]
  dsimp only [f]; ring

private theorem update_isTruncGrid {a b : ℝ} {m : ℕ} (hm2 : 1 < m) {x : Fin m → ℝ}
    (hx : IsTruncGrid a b x) (i : Fin (m - 1)) {y : ℝ}
    (hy : y ∈ Set.Icc (x ⟨i.1, by omega⟩) (x ⟨i.1 + 1, by omega⟩)) :
    IsTruncGrid a b (Function.update x ⟨i.1, by omega⟩ y) := by
  rcases isTruncGrid_iff.mp hx with ⟨_, hx_mono, hx0, hxb⟩
  let i' : Fin m := ⟨i.1, by omega⟩
  refine isTruncGrid_iff.mpr ⟨by omega, fun j k hjk ↦ ?_, ?_, ?_⟩
  · rcases eq_or_ne j i' with rfl | hj <;> rcases eq_or_ne k i' with rfl | hk
    · exact le_rfl
    · rw [Function.update_self, Function.update_of_ne hk]
      have := lt_of_le_of_ne (Fin.mk_le_mk.mp hjk) fun h ↦ hk (Fin.ext h.symm)
      exact hy.2.trans (hx_mono (Fin.mk_le_mk.mpr (by omega)))
    · rw [Function.update_of_ne hj, Function.update_self]
      have := lt_of_le_of_ne (Fin.mk_le_mk.mp hjk) fun h ↦ hj (Fin.ext h)
      exact (hx_mono (Fin.mk_le_mk.mpr (by omega))).trans hy.1
    · rw [Function.update_of_ne hj, Function.update_of_ne hk]; exact hx_mono hjk
  · by_cases h0 : (⟨0, by omega⟩ : Fin m) = i'
    · rw [h0, Function.update_self]; exact hx0.trans (by simpa [Fin.ext_iff] using h0 ▸ hy.1)
    · rw [Function.update_of_ne h0]; exact hx0
  · rw [Function.update_of_ne fun h ↦ by have : m - 1 = i.1 := congrArg Fin.val h; omega]
    exact hxb

private theorem gridVariation_update_sub (uMinus : ℝ) (w : ℝ → ℝ) {m : ℕ} (hm2 : 1 < m)
    (x : Fin m → ℝ) (i : Fin (m - 1)) (y : ℝ) :
    gridVariation uMinus w (Function.update x ⟨i.1, by omega⟩ y) - gridVariation uMinus w x =
      (|w y - natSeq uMinus w x i.1| + |natSeq uMinus w x (i.1 + 2) - w y|) -
        (|natSeq uMinus w x (i.1 + 1) - natSeq uMinus w x i.1| +
          |natSeq uMinus w x (i.1 + 2) - natSeq uMinus w x (i.1 + 1)|) := by
  have hi : i.1 < m - 1 := i.2
  let a := natSeq uMinus w x; let b := natSeq uMinus w (Function.update x ⟨i.1, by omega⟩ y)
  have hbi : b (i.1 + 1) = w y := by simp [b, natSeq_succ _ _ _ (by omega : i.1 < m)]
  have hne : ∀ j, j ≠ i.1 + 1 → b j = a j := fun j hj ↦ by
    cases j with | zero => rfl | succ j =>
      by_cases hjm : j < m
      · simp [a, b, natSeq_succ _ _ _ hjm, Function.update_of_ne
          (show (⟨j, hjm⟩ : Fin m) ≠ ⟨i.1, by omega⟩ by simp [Fin.ext_iff]; omega)]
      · simp [a, b, natSeq, show ¬ (j + 1 ≤ m) by omega]
  let d : ℕ → ℝ := fun j ↦ |b (j + 1) - b j| - |a (j + 1) - a j|
  rw [gridVariation_eq_range_natSeq uMinus w (by omega : 0 < m),
    gridVariation_eq_range_natSeq uMinus w (by omega : 0 < m), ← Finset.sum_sub_distrib]
  change (∑ j ∈ Finset.range m, d j) = _
  rw [← Finset.add_sum_erase _ d (Finset.mem_range.mpr (by omega : i.1 < m)),
    ← Finset.add_sum_erase _ d (Finset.mem_erase.mpr ⟨by omega,
      Finset.mem_range.mpr (by omega : i.1 + 1 < m)⟩), Finset.sum_eq_zero fun j hj ↦ by
      rcases Finset.mem_erase.mp hj with ⟨h1, hj'⟩
      rcases Finset.mem_erase.mp hj' with ⟨h2, _⟩; simp [d, hne j h1, hne (j + 1) (by omega)]]
  simp only [d, hne i.1 (by omega), hne (i.1 + 2) (by omega), hbi]; ring

/-- Prune a maximizing `N`-point grid to a minimal-length strictly increasing grid
`x : Fin m → ℝ` (`0 < m ≤ N`) satisfying `\eqref{e:inmezzo}` / `\eqref{e:inmezzo2}`
(`s = 1` or `s = -1`). -/
theorem exists_pruned_alt_grid (uMinus : ℝ) (w : ℝ → ℝ) {a b : ℝ} {N : ℕ}
    (hN : 0 < N) (_hab : a ≤ b) {x₀ : Fin N → ℝ} (hx₀ : IsTruncGrid a b x₀)
    (hmax : ∀ y : Fin N → ℝ, IsTruncGrid a b y →
      gridVariation uMinus w y ≤ gridVariation uMinus w x₀) :
    ∃ (m : ℕ) (hm : 0 < m) (_ : m ≤ N) (x : Fin m → ℝ) (s : ℝ),
      (s = 1 ∨ s = -1) ∧ StrictMono x ∧ a ≤ x ⟨0, hm⟩ ∧
      x ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩ = b ∧
      gridVariation uMinus w x = gridVariation uMinus w x₀ ∧
      0 ≤ s * (w (x ⟨0, hm⟩) - uMinus) ∧
      (∀ i : Fin (m - 1), Even i.1 →
        ∀ y ∈ Set.Icc (x ⟨i.1, by omega⟩) (x ⟨i.1 + 1, by omega⟩),
          s * (w y - w (x ⟨i.1, by omega⟩)) ≤ 0) ∧
      (∀ i : Fin (m - 1), Odd i.1 →
        ∀ y ∈ Set.Icc (x ⟨i.1, by omega⟩) (x ⟨i.1 + 1, by omega⟩),
          0 ≤ s * (w y - w (x ⟨i.1, by omega⟩))) := by
  classical
  have hex : ∃ m, 0 < m ∧ m ≤ N ∧ ∃ x : Fin m → ℝ,
      IsTruncGrid a b x ∧ gridVariation uMinus w x = gridVariation uMinus w x₀ :=
    ⟨N, hN, le_rfl, x₀, hx₀, rfl⟩
  let m := Nat.find hex
  obtain ⟨hm, hmN, x, hx, hvar⟩ := Nat.find_spec hex
  rcases isTruncGrid_iff.mp hx with ⟨_, hx_mono, hx0, hxb⟩
  have hmax_sub {m' : ℕ} (hm' : 0 < m') (hm'N : m' ≤ N) (y : Fin m' → ℝ)
      (hy : IsTruncGrid a b y) : gridVariation uMinus w y ≤ gridVariation uMinus w x₀ :=
    (exists_padded_grid_of_le uMinus w hm' hm'N hy).elim fun _ h ↦ h.2 ▸ hmax _ h.1
  let s : ℝ := if uMinus ≤ w (x ⟨0, hm⟩) then 1 else -1
  have hs : s = 1 ∨ s = -1 := by dsimp [s]; split_ifs <;> simp
  by_cases hm1 : m = 1
  · refine ⟨m, hm, hmN, x, s, hs, fun i j hij ↦ absurd hij (by omega), hx0, hxb, hvar, ?_,
      fun i ↦ absurd i.2 (by omega), fun i ↦ absurd i.2 (by omega)⟩
    dsimp [s]; split_ifs with h
    · simp [h]
    · linarith
  · have hm2 : 1 < m := by omega
    let seq := natSeq uMinus w x
    have hstep (k : Fin (m - 1)) :
        (seq (k.1 + 1) - seq k.1) * (seq (k.1 + 2) - seq (k.1 + 1)) < 0 :=
      abs_sub_lt_abs_sub_add_abs_sub_imp (by
        have hlt := lt_of_le_of_ne
          (hmax_sub (by omega) (by omega) _ (deleteGrid_isTruncGrid hm2 hx k))
          fun heq ↦ Nat.find_min hex (by omega : m - 1 < m) ⟨by omega, by omega, _,
            deleteGrid_isTruncGrid hm2 hx k, heq⟩
        linarith [hvar, gridVariation_sub_deleteGrid uMinus w hm2 x k])
    have hx_strict : StrictMono x := by
      let x' : Fin ((m - 1) + 1) → ℝ := fun k ↦ x ⟨k.1, by omega⟩
      have hx'_strict : StrictMono x' := Fin.strictMono_iff_lt_succ.mpr fun k ↦ by
        simp only [x', Fin.val_castSucc, Fin.val_succ]
        refine lt_of_le_of_ne (hx_mono (Fin.mk_le_mk.mpr (Nat.le_succ k.1))) fun heq ↦ ?_
        have hk := hstep k
        dsimp only [seq] at hk
        rw [natSeq_succ _ _ _ (by omega : k.1 < m),
          natSeq_succ _ _ _ (by omega : k.1 + 1 < m)] at hk
        have heq' : x ⟨k.1, by omega⟩ = x ⟨k.1 + 1, by omega⟩ := heq
        rw [heq', sub_self, mul_zero] at hk
        exact lt_irrefl 0 hk
      intro i j hij
      exact hx'_strict (show (⟨i.1, by omega⟩ : Fin ((m - 1) + 1)) < ⟨j.1, by omega⟩ from hij)
    have hsq (n : ℕ) : ((-1 : ℝ) ^ n * s) * ((-1 : ℝ) ^ n * s) = 1 := by
      rcases neg_one_pow_eq_or ℝ n with h | h <;> rcases hs with h2 | h2 <;> simp [h, h2]
    have hs0_strict : 0 < s * (seq 1 - seq 0) := by
      simp only [seq, show natSeq uMinus w x 0 = uMinus from rfl, natSeq_succ _ _ _ hm, s]
      split_ifs with h; swap; · push Not at h; linarith
      have h0 := hstep ⟨0, by omega⟩
      simp only [seq, show natSeq uMinus w x 0 = uMinus from rfl, natSeq_succ _ _ _ hm] at h0
      rw [one_mul]; exact lt_of_le_of_ne (sub_nonneg.mpr h)
        fun hz ↦ lt_irrefl (0 : ℝ) (by rwa [← hz, zero_mul] at h0)
    have halt_all : ∀ k < m, 0 < (-1 : ℝ) ^ k * s * (seq (k + 1) - seq k) := fun k ↦ by
      induction k with | zero => intro _; simpa using hs0_strict | succ j ih =>
        intro _; have := mul_neg_of_unit_sq (hsq j) (ih (by omega)) (hstep ⟨j, by omega⟩)
        rw [pow_succ]; linarith
    have hbound (i : Fin (m - 1)) (y : ℝ)
        (hy : y ∈ Set.Icc (x ⟨i.1, by omega⟩) (x ⟨i.1 + 1, by omega⟩)) :
        (-1 : ℝ) ^ i.1 * s * (w y - w (x ⟨i.1, by omega⟩)) ≤ 0 := by
      let σ : ℝ := (-1 : ℝ) ^ i.1 * s
      have habs_mul (u v : ℝ) : |σ * u - σ * v| = |u - v| := by
        rw [← mul_sub, abs_mul, show |σ| = 1 by
          rcases neg_one_pow_eq_or ℝ i.1 with h | h <;> rcases hs with h2 | h2 <;> simp [σ, h, h2],
          one_mul]
      have hupd : |w y - seq i.1| + |seq (i.1 + 2) - w y| ≤
          |seq (i.1 + 1) - seq i.1| + |seq (i.1 + 2) - seq (i.1 + 1)| := by
        linarith [hmax_sub hm hmN _ (update_isTruncGrid hm2 hx i hy),
          gridVariation_update_sub uMinus w hm2 x i y]
      have ha_le : σ * seq i.1 ≤ σ * seq (i.1 + 1) := by
        have := halt_all i.1 (by omega)
        dsimp [σ]
        linarith
      have hc_le : σ * seq (i.1 + 2) ≤ σ * seq (i.1 + 1) := by
        have := halt_all (i.1 + 1) (by omega)
        rw [pow_succ] at this
        dsimp [σ]
        linarith
      have hupd_σ : |σ * w y - σ * seq i.1| + |σ * seq (i.1 + 2) - σ * w y| ≤
          |σ * seq (i.1 + 1) - σ * seq i.1| + |σ * seq (i.1 + 2) - σ * seq (i.1 + 1)| := by
        simpa only [habs_mul] using hupd
      have hle : σ * w y ≤ σ * seq (i.1 + 1) :=
        le_of_abs_perturbation ha_le hc_le hupd_σ
      have hseq1 : seq (i.1 + 1) = w (x ⟨i.1, by omega⟩) :=
        natSeq_succ uMinus w x (by omega : i.1 < m)
      change σ * (w y - w (x ⟨i.1, by omega⟩)) ≤ 0
      rw [← hseq1]
      linarith
    refine ⟨m, hm, hmN, x, s, hs, hx_strict, hx0, hxb, hvar, ?_,
      fun i hi y hy ↦ by have h1 := hbound i y hy; rwa [Even.neg_one_pow hi, one_mul] at h1,
      fun i hi y hy ↦ by have h1 := hbound i y hy; rw [Odd.neg_one_pow hi] at h1; linarith⟩
    simpa [seq, show natSeq uMinus w x 0 = uMinus from rfl,
      natSeq_succ _ _ _ hm] using hs0_strict.le

/-- Signed alternating-step inequality deduced from the alternating bounds on `[xᵢ, xᵢ₊₁]`. -/
theorem neg_one_pow_mul_s_mul_step_nonpos {m : ℕ} (x : Fin m → ℝ) (w : ℝ → ℝ) (s : ℝ)
    (hx : Monotone x)
    (hEven : ∀ i : Fin (m - 1), Even i.1 →
      ∀ y ∈ Set.Icc (x ⟨i.1, by omega⟩) (x ⟨i.1 + 1, by omega⟩),
        s * (w y - w (x ⟨i.1, by omega⟩)) ≤ 0)
    (hOdd : ∀ i : Fin (m - 1), Odd i.1 →
      ∀ y ∈ Set.Icc (x ⟨i.1, by omega⟩) (x ⟨i.1 + 1, by omega⟩),
        0 ≤ s * (w y - w (x ⟨i.1, by omega⟩))) :
    ∀ i : Fin (m - 1),
      (-1 : ℝ) ^ i.1 * s * (w (x ⟨i.1 + 1, by omega⟩) - w (x ⟨i.1, by omega⟩)) ≤ 0 := fun i ↦ by
  have hmem : x ⟨i.1 + 1, by omega⟩ ∈ Set.Icc (x ⟨i.1, by omega⟩) (x ⟨i.1 + 1, by omega⟩) :=
    ⟨hx (Fin.mk_le_mk.mpr (by omega)), le_rfl⟩
  rcases Nat.even_or_odd i.1 with hi | hi
  · rw [Even.neg_one_pow hi, one_mul]; exact hEven i hi _ hmem
  · rw [Odd.neg_one_pow hi]; linarith [hOdd i hi _ hmem]

private theorem alternating_telescope_sum (uMinus s : ℝ) (f : ℕ → ℝ) (n : ℕ) :
    s * (f 0 - uMinus) + ∑ i ∈ Finset.range n, (-1 : ℝ) ^ (i + 1) * s * (f (i + 1) - f i) =
      s * (-uMinus + (-1 : ℝ) ^ n * f n) +
        2 * s * ∑ i ∈ Finset.range n, (-1 : ℝ) ^ i * f i := by
  induction n with
  | zero => simp only [Finset.range_zero, Finset.sum_empty, pow_zero]; ring
  | succ n ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ,
      show (-1 : ℝ) ^ (n + 1) = -((-1 : ℝ) ^ n) by rw [pow_succ]; ring]; linarith

/-- Closed-form alternating representation `\eqref{e:moddeven}` of `gridVariation`. -/
theorem gridVariation_eq_alternating_sum (uMinus : ℝ) (w : ℝ → ℝ) {m : ℕ} (hm : 0 < m)
    (x : Fin m → ℝ) (s : ℝ) (hx : Monotone x) (hs : s = 1 ∨ s = -1)
    (h0 : 0 ≤ s * (w (x ⟨0, hm⟩) - uMinus))
    (hEven : ∀ i : Fin (m - 1), Even i.1 →
      ∀ y ∈ Set.Icc (x ⟨i.1, by omega⟩) (x ⟨i.1 + 1, by omega⟩),
        s * (w y - w (x ⟨i.1, by omega⟩)) ≤ 0)
    (hOdd : ∀ i : Fin (m - 1), Odd i.1 →
      ∀ y ∈ Set.Icc (x ⟨i.1, by omega⟩) (x ⟨i.1 + 1, by omega⟩),
        0 ≤ s * (w y - w (x ⟨i.1, by omega⟩))) :
    gridVariation uMinus w x =
      s * (-uMinus + (-1 : ℝ) ^ (m - 1) * w (x ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩)) +
        2 * s * ∑ i : Fin (m - 1), (-1 : ℝ) ^ i.1 * w (x ⟨i.1, by omega⟩) := by
  have hstep := neg_one_pow_mul_s_mul_step_nonpos x w s hx hEven hOdd
  have habs_s : |s| = 1 := by rcases hs with rfl | rfl <;> norm_num
  have hfirst : |w (x ⟨0, hm⟩) - uMinus| = s * (w (x ⟨0, hm⟩) - uMinus) := by
    rw [← one_mul |w (x ⟨0, hm⟩) - uMinus|, ← habs_s, ← abs_mul, abs_of_nonneg h0]
  let f : ℕ → ℝ := fun k ↦ if hk : k < m then w (x ⟨k, hk⟩) else 0
  rw [gridVariation_of_pos uMinus w hm, hfirst, show (∑ i : Fin (m - 1),
      |w (x ⟨i.1 + 1, by omega⟩) - w (x ⟨i.1, by omega⟩)|) =
      ∑ i ∈ Finset.range (m - 1), (-1 : ℝ) ^ (i + 1) * s * (f (i + 1) - f i) by
      rw [← Fin.sum_univ_eq_sum_range]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hs1 : |(-1 : ℝ) ^ i.1 * s| = 1 := by simp [abs_mul, habs_s]
      calc |w (x ⟨i.1 + 1, by omega⟩) - w (x ⟨i.1, by omega⟩)|
          = |(-1 : ℝ) ^ i.1 * s| * |w (x ⟨i.1 + 1, by omega⟩) - w (x ⟨i.1, by omega⟩)| := by
            rw [hs1, one_mul]
        _ = |(-1 : ℝ) ^ i.1 * s * (w (x ⟨i.1 + 1, by omega⟩) - w (x ⟨i.1, by omega⟩))| := by
            rw [← abs_mul]
        _ = -((-1 : ℝ) ^ i.1 * s * (w (x ⟨i.1 + 1, by omega⟩) - w (x ⟨i.1, by omega⟩))) :=
            abs_of_nonpos (hstep i)
        _ = (-1 : ℝ) ^ (i.1 + 1) * s * (f (i.1 + 1) - f i.1) := by
            simp only [f, show i.1 < m by omega, show i.1 + 1 < m by omega, ↓reduceDIte,
              pow_succ]
            ring,
    show (∑ i : Fin (m - 1), (-1 : ℝ) ^ i.1 * w (x ⟨i.1, by omega⟩)) =
      ∑ i ∈ Finset.range (m - 1), (-1 : ℝ) ^ i * f i by
      rw [← Fin.sum_univ_eq_sum_range]; exact Finset.sum_congr rfl fun i _ ↦ by
        simp [f, show i.1 < m by omega],
    show w (x ⟨0, hm⟩) = f 0 by simp [f, hm],
    show w (x ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩) = f (m - 1) by simp [f, Nat.sub_lt hm one_pos]]
  exact alternating_telescope_sum uMinus s f (m - 1)

end GridCombinatorics

/-! ### Alternating `σᵢ` Telescope, Sign Bounds, and Integral Identity (`§4.1 Steps 4–5`) -/

section SigmaTelescope

/-- Alternating partial sum of kernel derivatives up to index `j` (`j + 1` in TeX). -/
def altPartialSum (η' : ℝ → ℝ) (ε : ℝ) {m : ℕ} (x : Fin m → ℝ) (j : ℕ) (y : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (j + 1), if hk : k < m then (-1 : ℝ) ^ k * η' ((x ⟨k, hk⟩ - y) / ε) else 0

/-- Definitional unfolding of `altPartialSum`. -/
theorem altPartialSum_def (η' : ℝ → ℝ) (ε : ℝ) {m : ℕ} (x : Fin m → ℝ) :
    altPartialSum η' ε x = fun j y ↦ ∑ k ∈ Finset.range (j + 1),
      if hk : k < m then (-1 : ℝ) ^ k * η' ((x ⟨k, hk⟩ - y) / ε) else 0 := by rfl

/-- Evaluation formula for `altPartialSum`. -/
@[simp]
theorem altPartialSum_apply (η' : ℝ → ℝ) (ε : ℝ) {m : ℕ} (x : Fin m → ℝ) (j : ℕ) (y : ℝ) :
    altPartialSum η' ε x j y = ∑ k ∈ Finset.range (j + 1),
      if hk : k < m then (-1 : ℝ) ^ k * η' ((x ⟨k, hk⟩ - y) / ε) else 0 := by rfl

/-- When `j < m`, `altPartialSum η' ε x j y` equals the `Fin (j + 1)` sum. -/
theorem altPartialSum_eq_fin_sum (η' : ℝ → ℝ) (ε : ℝ) {m : ℕ} (x : Fin m → ℝ)
    {j : ℕ} (hj : j < m) (y : ℝ) :
    altPartialSum η' ε x j y =
      ∑ k : Fin (j + 1), (-1 : ℝ) ^ k.1 * η' ((x ⟨k.1, by omega⟩ - y) / ε) := by
  rw [altPartialSum_apply, ← Fin.sum_univ_eq_sum_range]
  exact Finset.sum_congr rfl fun k _ ↦ by simp [show k.1 < m by omega]

/-- Recursive step for `altPartialSum`. -/
theorem altPartialSum_succ (η' : ℝ → ℝ) (ε : ℝ) {m : ℕ} (x : Fin m → ℝ) {j : ℕ}
    (hj : j + 1 < m) (y : ℝ) :
    altPartialSum η' ε x (j + 1) y =
      altPartialSum η' ε x j y + (-1 : ℝ) ^ (j + 1) * η' ((x ⟨j + 1, hj⟩ - y) / ε) := by
  rw [altPartialSum_apply, altPartialSum_apply, Finset.sum_range_succ, dite_eq_left hj]

private theorem range_abel_sum_succ (a b : ℕ → ℝ) (y : ℝ) (r : ℕ) :
    ∑ k ∈ Finset.range (r + 1), a k * (b k - y) =
      (∑ j ∈ Finset.range r, (∑ k ∈ Finset.range (j + 1), a k) * (b j - b (j + 1))) +
      (∑ k ∈ Finset.range (r + 1), a k) * (b r - y) := by
  induction r with
  | zero => simp
  | succ r ih =>
    calc ∑ k ∈ Finset.range (r + 2), a k * (b k - y)
        = (∑ k ∈ Finset.range (r + 1), a k * (b k - y)) + a (r + 1) * (b (r + 1) - y) :=
          Finset.sum_range_succ (fun k ↦ a k * (b k - y)) (r + 1)
      _ = (∑ j ∈ Finset.range r, (∑ k ∈ Finset.range (j + 1), a k) * (b j - b (j + 1))) +
            (∑ k ∈ Finset.range (r + 1), a k) * (b r - y) + a (r + 1) * (b (r + 1) - y) := by
          rw [ih]
      _ = (∑ j ∈ Finset.range r, (∑ k ∈ Finset.range (j + 1), a k) * (b j - b (j + 1))) +
            (∑ k ∈ Finset.range (r + 1), a k) * (b r - b (r + 1)) +
            ((∑ k ∈ Finset.range (r + 1), a k) + a (r + 1)) * (b (r + 1) - y) := by
          ring
      _ = (∑ j ∈ Finset.range (r + 1),
              (∑ k ∈ Finset.range (j + 1), a k) * (b j - b (j + 1))) +
            (∑ k ∈ Finset.range (r + 2), a k) * (b (r + 1) - y) := by
          rw [← Finset.sum_range_succ (fun j ↦ (∑ k ∈ Finset.range (j + 1), a k) *
              (b j - b (j + 1))) r,
            ← Finset.sum_range_succ a (r + 1)]

private theorem fin_sum_eq_range {n : ℕ} (f : Fin n → ℝ) (g : ℕ → ℝ)
    (h : ∀ k : Fin n, f k = g k.1) : ∑ k : Fin n, f k = ∑ k ∈ Finset.range n, g k := by
  rw [show (∑ k : Fin n, f k) = ∑ k : Fin n, g k.1 from Finset.sum_congr rfl fun k _ ↦ h k,
    Fin.sum_univ_eq_sum_range]

/-- Abel-summation identity rewriting `∑_{k < r} (-1)^k η'((x_k - y)/ε) [V(w(x_k)) - V(w(y))]`
in terms of alternating partial sums and increments `V(w(x_j)) - V(w(x_{j+1}))`. -/
theorem sum_alternating_mul_sub_eq {m r : ℕ} (hr : 0 < r) (hrm : r ≤ m)
    (η' V : ℝ → ℝ) (ε : ℝ) (x : Fin m → ℝ) (w : ℝ → ℝ) (y : ℝ) :
    ∑ k : Fin r, (-1 : ℝ) ^ k.1 * η' ((x ⟨k.1, by omega⟩ - y) / ε) *
        (V (w (x ⟨k.1, by omega⟩)) - V (w y)) =
      (∑ j : Fin (r - 1),
        (∑ k : Fin (j.1 + 1), (-1 : ℝ) ^ k.1 * η' ((x ⟨k.1, by omega⟩ - y) / ε)) *
          (V (w (x ⟨j.1, by omega⟩)) - V (w (x ⟨j.1 + 1, by omega⟩)))) +
      (∑ k : Fin r, (-1 : ℝ) ^ k.1 * η' ((x ⟨k.1, by omega⟩ - y) / ε)) *
        (V (w (x ⟨r - 1, by omega⟩)) - V (w y)) := by
  obtain ⟨r', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr.ne'
  let a : ℕ → ℝ := fun k ↦ if hk : k < m then (-1 : ℝ) ^ k * η' ((x ⟨k, hk⟩ - y) / ε) else 0
  let b : ℕ → ℝ := fun k ↦ if hk : k < m then V (w (x ⟨k, hk⟩)) else 0
  have h1 := fin_sum_eq_range
    (fun k : Fin (r' + 1) ↦ (-1 : ℝ) ^ k.1 * η' ((x ⟨k.1, by omega⟩ - y) / ε) *
      (V (w (x ⟨k.1, by omega⟩)) - V (w y)))
    (fun k ↦ a k * (b k - V (w y)))
    fun k ↦ by simp [a, b, show k.1 < m by omega]
  have h2 := fin_sum_eq_range
    (fun j : Fin ((r' + 1) - 1) ↦
      (∑ k : Fin (j.1 + 1), (-1 : ℝ) ^ k.1 * η' ((x ⟨k.1, by omega⟩ - y) / ε)) *
        (V (w (x ⟨j.1, by omega⟩)) - V (w (x ⟨j.1 + 1, by omega⟩))))
    (fun j ↦ (∑ k ∈ Finset.range (j + 1), a k) * (b j - b (j + 1)))
    fun j ↦ by
      have hin := fin_sum_eq_range
        (fun k : Fin (j.1 + 1) ↦ (-1 : ℝ) ^ k.1 * η' ((x ⟨k.1, by omega⟩ - y) / ε)) a
        fun k ↦ by simp [a, show k.1 < m by omega]
      rw [hin]
      simp [b, show j.1 < m by omega, show j.1 + 1 < m by omega]
  have h3a := fin_sum_eq_range
    (fun k : Fin (r' + 1) ↦ (-1 : ℝ) ^ k.1 * η' ((x ⟨k.1, by omega⟩ - y) / ε)) a
    fun k ↦ by simp [a, show k.1 < m by omega]
  simp only [Nat.succ_sub_one] at h2 ⊢
  rw [h1, h2, h3a, show V (w (x ⟨r', by omega⟩)) = b r' by simp [b, show r' < m by omega]]
  exact range_abel_sum_succ a b (V (w y)) r'

private theorem even_range_alt_sum_nonneg (f : ℕ → ℝ) (n : ℕ)
    (h0 : ∀ k ≤ 2 * n, 0 ≤ f k) (hmono : ∀ k < 2 * n, f k ≤ f (k + 1)) :
    0 ≤ ∑ k ∈ Finset.range (2 * n + 1), (-1 : ℝ) ^ k * f k := by
  induction n with | zero => simpa using h0 0 le_rfl | succ n ih =>
    rw [show 2 * (n + 1) + 1 = (2 * n + 1) + 1 + 1 by omega, Finset.sum_range_succ,
      Finset.sum_range_succ, show (-1 : ℝ) ^ (2 * n + 1) = -1 by simp [pow_add, pow_mul],
      show (-1 : ℝ) ^ (2 * n + 1 + 1) = 1 by simp [pow_add, pow_mul]]
    linarith [ih (fun k hk ↦ h0 k (by omega)) (fun k hk ↦ hmono k (by omega)),
      hmono (2 * n + 1) (by omega)]

private theorem odd_range_alt_sum_nonpos (f : ℕ → ℝ) (n : ℕ)
    (hmono : ∀ k < 2 * n + 1, f k ≤ f (k + 1)) :
    ∑ k ∈ Finset.range (2 * n + 2), (-1 : ℝ) ^ k * f k ≤ 0 := by
  induction n with
  | zero => simp [Finset.sum_range_succ]; linarith [hmono 0 (by omega)]
  | succ n ih =>
    rw [show 2 * (n + 1) + 2 = (2 * n + 2) + 1 + 1 by omega, Finset.sum_range_succ,
      Finset.sum_range_succ, show (-1 : ℝ) ^ (2 * n + 2) = 1 by simp [pow_add, pow_mul],
      show (-1 : ℝ) ^ (2 * n + 2 + 1) = -1 by simp [pow_add, pow_mul]]
    linarith [ih fun k hk ↦ hmono k (by omega), hmono (2 * n + 2) (by omega)]

private theorem altPartialSum_eq_range_mul (η' : ℝ → ℝ) (ε : ℝ) {m : ℕ} (x : Fin m → ℝ)
    (j : ℕ) (y : ℝ) : altPartialSum η' ε x j y = ∑ k ∈ Finset.range (j + 1),
      (-1 : ℝ) ^ k * (if hk : k < m then η' ((x ⟨k, hk⟩ - y) / ε) else 0) :=
  Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> ring

private theorem alt_kernel_mono_step {η' : ℝ → ℝ} {ε : ℝ} (hε : 0 < ε) {m : ℕ}
    {x : Fin m → ℝ} (hx : Monotone x) (hη'_mono : MonotoneOn η' (Set.Iio 0))
    {j : ℕ} (hj : j < m) {y : ℝ} (hy : x ⟨j, hj⟩ < y) {k : ℕ} (hk : k < j) :
    η' ((x ⟨k, by omega⟩ - y) / ε) ≤ η' ((x ⟨k + 1, by omega⟩ - y) / ε) :=
  hη'_mono (div_neg_of_neg_of_pos (sub_neg.mpr ((hx (Fin.mk_le_mk.mpr (by omega))).trans_lt hy))
      hε) (div_neg_of_neg_of_pos (sub_neg.mpr ((hx (Fin.mk_le_mk.mpr (by omega))).trans_lt hy))
      hε) (div_le_div_of_nonneg_right (sub_le_sub_right (hx (Fin.mk_le_mk.mpr (by omega))) y) hε.le)

/-- Inequality `\eqref{e:j1}`: for even `j` (`j + 1` odd) and `xⱼ < y`,
`0 ≤ altPartialSum η' ε x j y`. -/
theorem altPartialSum_nonneg_of_even {η' : ℝ → ℝ} {ε : ℝ} (hε : 0 < ε) {m : ℕ}
    {x : Fin m → ℝ} (hx : Monotone x) (hη'_nonneg : ∀ z < 0, 0 ≤ η' z)
    (hη'_mono : MonotoneOn η' (Set.Iio 0)) {j : ℕ} (hj : j < m) (hje : Even j)
    {y : ℝ} (hy : x ⟨j, hj⟩ < y) : 0 ≤ altPartialSum η' ε x j y := by
  obtain ⟨n, rfl⟩ := even_iff_exists_two_mul.mp hje; rw [altPartialSum_eq_range_mul]
  refine even_range_alt_sum_nonneg _ n (fun k hk ↦ ?_) (fun k hk ↦ ?_)
  · simp only [show k < m by omega, ↓reduceDIte]
    exact hη'_nonneg _ (div_neg_of_neg_of_pos (sub_neg.mpr ((hx (Fin.mk_le_mk.mpr hk)).trans_lt
      hy)) hε)
  · simp only [show k < m by omega, show k + 1 < m by omega, ↓reduceDIte]
    exact alt_kernel_mono_step hε hx hη'_mono hj hy hk

/-- Inequality `\eqref{e:j2}`: for odd `j` (`j + 1` even) and `xⱼ < y`,
`altPartialSum η' ε x j y ≤ 0`. -/
theorem altPartialSum_nonpos_of_odd {η' : ℝ → ℝ} {ε : ℝ} (hε : 0 < ε) {m : ℕ}
    {x : Fin m → ℝ} (hx : Monotone x) (hη'_mono : MonotoneOn η' (Set.Iio 0))
    {j : ℕ} (hj : j < m) (hjo : Odd j) {y : ℝ} (hy : x ⟨j, hj⟩ < y) :
    altPartialSum η' ε x j y ≤ 0 := by
  rcases hjo with ⟨n, rfl⟩; rw [altPartialSum_eq_range_mul]
  refine odd_range_alt_sum_nonpos _ n fun k hk ↦ ?_
  simp only [show k < m by omega, show k + 1 < m by omega, ↓reduceDIte]
  exact alt_kernel_mono_step hε hx hη'_mono hj hy hk

/-- `Fin`-indexed form of `\eqref{e:j1}`. -/
theorem fin_altSum_nonneg_of_even {η' : ℝ → ℝ} {ε : ℝ} (hε : 0 < ε) {m : ℕ}
    {x : Fin m → ℝ} (hx : Monotone x) (hη'_nonneg : ∀ z < 0, 0 ≤ η' z)
    (hη'_mono : MonotoneOn η' (Set.Iio 0)) {j : ℕ} (hj : j < m) (hje : Even j)
    {y : ℝ} (hy : x ⟨j, hj⟩ < y) :
    0 ≤ ∑ k : Fin (j + 1), (-1 : ℝ) ^ k.1 * η' ((x ⟨k.1, by omega⟩ - y) / ε) :=
  (altPartialSum_eq_fin_sum η' ε x hj y) ▸
    altPartialSum_nonneg_of_even hε hx hη'_nonneg hη'_mono hj hje hy

/-- `Fin`-indexed form of `\eqref{e:j2}`. -/
theorem fin_altSum_nonpos_of_odd {η' : ℝ → ℝ} {ε : ℝ} (hε : 0 < ε) {m : ℕ}
    {x : Fin m → ℝ} (hx : Monotone x) (hη'_mono : MonotoneOn η' (Set.Iio 0))
    {j : ℕ} (hj : j < m) (hjo : Odd j) {y : ℝ} (hy : x ⟨j, hj⟩ < y) :
    ∑ k : Fin (j + 1), (-1 : ℝ) ^ k.1 * η' ((x ⟨k.1, by omega⟩ - y) / ε) ≤ 0 :=
  (altPartialSum_eq_fin_sum η' ε x hj y) ▸ altPartialSum_nonpos_of_odd hε hx hη'_mono hj hjo hy

/-- Unified sign bound: `0 ≤ (-1)^j * altPartialSum η' ε x j y`. -/
theorem neg_one_pow_mul_altPartialSum_nonneg {η' : ℝ → ℝ} {ε : ℝ} (hε : 0 < ε) {m : ℕ}
    {x : Fin m → ℝ} (hx : Monotone x) (hη'_nonneg : ∀ z < 0, 0 ≤ η' z)
    (hη'_mono : MonotoneOn η' (Set.Iio 0)) {j : ℕ} (hj : j < m)
    {y : ℝ} (hy : x ⟨j, hj⟩ < y) : 0 ≤ (-1 : ℝ) ^ j * altPartialSum η' ε x j y := by
  rcases Nat.even_or_odd j with hje | hjo
  · rw [Even.neg_one_pow hje, one_mul]
    exact altPartialSum_nonneg_of_even hε hx hη'_nonneg hη'_mono hj hje hy
  · rw [Odd.neg_one_pow hjo]; linarith [altPartialSum_nonpos_of_odd hε hx hη'_mono hj hjo hy]

/-- Telescoping kernel `\sigma_{i+1}(y)` from `\eqref{e:sigma1}` and `\eqref{e:sigma}`. -/
def sigmaTerm (η' V : ℝ → ℝ) (ε : ℝ) {m : ℕ} (x : Fin m → ℝ) (w : ℝ → ℝ)
    (i : ℕ) (y : ℝ) : ℝ :=
  if hi : i < m then
    (∑ j : Fin i, altPartialSum η' ε x j.1 y *
        (V (w (x ⟨j.1, by omega⟩)) - V (w (x ⟨j.1 + 1, by omega⟩)))) +
      altPartialSum η' ε x i y * (V (w (x ⟨i, hi⟩)) - V (w y))
  else 0

/-- Definitional unfolding of `sigmaTerm`. -/
theorem sigmaTerm_def (η' V : ℝ → ℝ) (ε : ℝ) {m : ℕ} (x : Fin m → ℝ) (w : ℝ → ℝ) :
    sigmaTerm η' V ε x w = fun i y ↦ if hi : i < m then
      (∑ j : Fin i, altPartialSum η' ε x j.1 y *
          (V (w (x ⟨j.1, by omega⟩)) - V (w (x ⟨j.1 + 1, by omega⟩)))) +
        altPartialSum η' ε x i y * (V (w (x ⟨i, hi⟩)) - V (w y))
    else 0 := by rfl

/-- Evaluation formula for `sigmaTerm` when `i < m`. -/
theorem sigmaTerm_of_lt (η' V : ℝ → ℝ) (ε : ℝ) {m : ℕ} (x : Fin m → ℝ) (w : ℝ → ℝ)
    {i : ℕ} (hi : i < m) (y : ℝ) :
    sigmaTerm η' V ε x w i y =
      (∑ j : Fin i, altPartialSum η' ε x j.1 y *
          (V (w (x ⟨j.1, by omega⟩)) - V (w (x ⟨j.1 + 1, by omega⟩)))) +
        altPartialSum η' ε x i y * (V (w (x ⟨i, hi⟩)) - V (w y)) := by
  rw [sigmaTerm_def]; dsimp only; exact dite_eq_left hi

/-- Base formula `\eqref{e:sigma1}` (`i = 0`). -/
theorem sigmaTerm_zero (η' V : ℝ → ℝ) (ε : ℝ) {m : ℕ} (x : Fin m → ℝ) (w : ℝ → ℝ)
    (hm : 0 < m) (y : ℝ) :
    sigmaTerm η' V ε x w 0 y = η' ((x ⟨0, hm⟩ - y) / ε) * (V (w (x ⟨0, hm⟩)) - V (w y)) := by
  rw [sigmaTerm_of_lt _ _ _ _ _ hm]; simp [altPartialSum_apply, hm]

/-- Inductive formula for `sigmaTerm` at `i + 1` matching lines 620–645 of `JEDP20.tex`. -/
theorem sigmaTerm_succ (η' V : ℝ → ℝ) (ε : ℝ) {m : ℕ} (x : Fin m → ℝ) (w : ℝ → ℝ)
    {i : ℕ} (hi : i + 1 < m) (y : ℝ) :
    sigmaTerm η' V ε x w (i + 1) y = sigmaTerm η' V ε x w i y +
      (-1 : ℝ) ^ (i + 1) * η' ((x ⟨i + 1, hi⟩ - y) / ε) * (V (w (x ⟨i + 1, hi⟩)) - V (w y)) := by
  rw [sigmaTerm_of_lt _ _ _ _ _ hi, sigmaTerm_of_lt _ _ _ _ _ (by omega : i < m),
    Fin.sum_univ_castSucc, altPartialSum_succ _ _ _ hi]
  simp only [Fin.val_castSucc, Fin.val_last]; ring

/-- Equality of `sigmaTerm η' V ε x w i y` with the alternating partial sum. -/
theorem sigmaTerm_eq_sum (η' V : ℝ → ℝ) (ε : ℝ) {m : ℕ} (x : Fin m → ℝ) (w : ℝ → ℝ)
    {i : ℕ} (hi : i < m) (y : ℝ) :
    sigmaTerm η' V ε x w i y = ∑ k : Fin (i + 1),
      (-1 : ℝ) ^ k.1 * η' ((x ⟨k.1, by omega⟩ - y) / ε) *
        (V (w (x ⟨k.1, by omega⟩)) - V (w y)) := by
  induction i with
  | zero => rw [sigmaTerm_zero _ _ _ _ _ hi]; simp
  | succ i ih =>
    rw [sigmaTerm_succ _ _ _ _ _ hi, ih (by omega)]
    conv_rhs => rw [Fin.sum_univ_castSucc]; simp only [Fin.val_castSucc, Fin.val_last]

private theorem s_mul_altSum_mul_V_nonpos {η' V : ℝ → ℝ} {ε : ℝ} (hε : 0 < ε)
    {m : ℕ} {x : Fin m → ℝ} (s : ℝ) (hx : Monotone x) (hV : Antitone V)
    (hη'_nonneg : ∀ z < 0, 0 ≤ η' z) (hη'_mono : MonotoneOn η' (Set.Iio 0))
    (hs : s = 1 ∨ s = -1) {k : ℕ} (hk : k < m) {y a b : ℝ} (hy : x ⟨k, hk⟩ < y)
    (hstep : (-1 : ℝ) ^ k * s * (b - a) ≤ 0) :
    s * (altPartialSum η' ε x k y * (V a - V b)) ≤ 0 := by
  have hVstep : (-1 : ℝ) ^ k * s * (V a - V b) ≤ 0 := by
    rcases (by rcases neg_one_pow_eq_or ℝ k with h | h <;> rcases hs with rfl | rfl <;>
        simp [h] : (-1 : ℝ) ^ k * s = 1 ∨ (-1 : ℝ) ^ k * s = -1) with h | h <;> rw [h] at hstep ⊢
    exacts [by linarith [hV (by linarith : b ≤ a)], by linarith [hV (by linarith : a ≤ b)]]
  have h2 := mul_nonpos_of_nonneg_of_nonpos
    (neg_one_pow_mul_altPartialSum_nonneg hε hx hη'_nonneg hη'_mono hk hy) hVstep
  rwa [show ((-1 : ℝ) ^ k * altPartialSum η' ε x k y) * ((-1 : ℝ) ^ k * s * (V a - V b)) =
    ((-1 : ℝ) ^ k * (-1 : ℝ) ^ k) * (s * (altPartialSum η' ε x k y * (V a - V b))) by ring,
    show (-1 : ℝ) ^ k * (-1 : ℝ) ^ k = 1 by rw [← mul_pow]; norm_num, one_mul] at h2

/-- First part of `\eqref{e:sigmai}`: for `i : Fin (m - 1)` and `y ∈ (xᵢ, xᵢ₊₁)`,
`s * sigmaTerm η' V ε x w i.1 y ≤ 0`. -/
theorem s_mul_sigmaTerm_nonpos_Ioo {η' V : ℝ → ℝ} {ε : ℝ} (hε : 0 < ε)
    {m : ℕ} {x : Fin m → ℝ} (w : ℝ → ℝ) (s : ℝ) (hx : Monotone x) (hV : Antitone V)
    (hη'_nonneg : ∀ z < 0, 0 ≤ η' z) (hη'_mono : MonotoneOn η' (Set.Iio 0))
    (hs : s = 1 ∨ s = -1)
    (hEven : ∀ j : Fin (m - 1), Even j.1 →
      ∀ z ∈ Set.Icc (x ⟨j.1, by omega⟩) (x ⟨j.1 + 1, by omega⟩),
        s * (w z - w (x ⟨j.1, by omega⟩)) ≤ 0)
    (hOdd : ∀ j : Fin (m - 1), Odd j.1 →
      ∀ z ∈ Set.Icc (x ⟨j.1, by omega⟩) (x ⟨j.1 + 1, by omega⟩),
        0 ≤ s * (w z - w (x ⟨j.1, by omega⟩)))
    (i : Fin (m - 1)) {y : ℝ}
    (hy : y ∈ Set.Ioo (x ⟨i.1, by omega⟩) (x ⟨i.1 + 1, by omega⟩)) :
    s * sigmaTerm η' V ε x w i.1 y ≤ 0 := by
  have hi : i.1 < m - 1 := i.2
  rw [sigmaTerm_of_lt _ _ _ _ _ (by omega : i.1 < m), mul_add, Finset.mul_sum]
  refine add_nonpos (Finset.sum_nonpos fun j _ ↦ s_mul_altSum_mul_V_nonpos hε s hx hV hη'_nonneg
    hη'_mono hs (by have := j.2; omega : j.1 < m) ((hx (Fin.mk_le_mk.mpr j.2.le)).trans_lt hy.1)
    (neg_one_pow_mul_s_mul_step_nonpos x w s hx hEven hOdd ⟨j.1, by have := j.2; omega⟩)) ?_
  refine s_mul_altSum_mul_V_nonpos hε s hx hV hη'_nonneg hη'_mono hs (by omega : i.1 < m) hy.1 ?_
  rcases Nat.even_or_odd i.1 with hie | hio
  · rw [Even.neg_one_pow hie, one_mul]; exact hEven i hie y ⟨hy.1.le, hy.2.le⟩
  · rw [Odd.neg_one_pow hio]; linarith [hOdd i hio y ⟨hy.1.le, hy.2.le⟩]

/-- Second part of `\eqref{e:sigmai}`: on `(xₘ, +∞)`, assuming `w y = w xₘ` (`\eqref{e:asintoto}`),
`s * sigmaTerm η' V ε x w (m - 1) y ≤ 0`. -/
theorem s_mul_sigmaTerm_nonpos_Ioi {η' V : ℝ → ℝ} {ε : ℝ} (hε : 0 < ε)
    {m : ℕ} (hm : 0 < m) {x : Fin m → ℝ} (w : ℝ → ℝ) (s : ℝ)
    (hx : Monotone x) (hV : Antitone V)
    (hη'_nonneg : ∀ z < 0, 0 ≤ η' z) (hη'_mono : MonotoneOn η' (Set.Iio 0))
    (hs : s = 1 ∨ s = -1)
    (hEven : ∀ j : Fin (m - 1), Even j.1 →
      ∀ z ∈ Set.Icc (x ⟨j.1, by omega⟩) (x ⟨j.1 + 1, by omega⟩),
        s * (w z - w (x ⟨j.1, by omega⟩)) ≤ 0)
    (hOdd : ∀ j : Fin (m - 1), Odd j.1 →
      ∀ z ∈ Set.Icc (x ⟨j.1, by omega⟩) (x ⟨j.1 + 1, by omega⟩),
        0 ≤ s * (w z - w (x ⟨j.1, by omega⟩)))
    {y : ℝ} (hy : y ∈ Set.Ioi (x ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩))
    (hw : w y = w (x ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩)) :
    s * sigmaTerm η' V ε x w (m - 1) y ≤ 0 := by
  rw [sigmaTerm_of_lt _ _ _ _ _ (Nat.sub_lt hm zero_lt_one), hw, sub_self, mul_zero, add_zero,
    Finset.mul_sum]
  refine Finset.sum_nonpos fun j _ ↦ s_mul_altSum_mul_V_nonpos hε s hx hV hη'_nonneg hη'_mono hs
    (by have := j.2; omega : j.1 < m) ((hx (Fin.mk_le_mk.mpr (by have := j.2; omega))).trans_lt hy)
    (neg_one_pow_mul_s_mul_step_nonpos x w s hx hEven hOdd ⟨j.1, j.2⟩)

private theorem sum_range_Ico_comm (n : ℕ) (f : ℕ → ℕ → ℝ) :
    (∑ k ∈ Finset.range n, ∑ i ∈ Finset.Ico k n, f k i) =
      ∑ i ∈ Finset.range n, ∑ k ∈ Finset.range (i + 1), f k i := by
  induction n with | zero => simp | succ n ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, ← ih, Finset.sum_congr rfl fun k hk ↦
      Finset.sum_Ico_succ_top (Finset.mem_range.mp hk).le (f k), Finset.sum_add_distrib,
      Finset.sum_range_succ, Finset.sum_Ico_succ_top le_rfl (f n), Finset.Ico_self,
      Finset.sum_empty, zero_add]; ring

private theorem integral_Ioi_eq_Ioo_add_Ioi {a b : ℝ} (hab : a ≤ b) {F : ℝ → ℝ}
    (hF : IntegrableOn F (Set.Ioi a) volume) :
    ∫ y in Set.Ioi a, F y = (∫ y in Set.Ioo a b, F y) + ∫ y in Set.Ioi b, F y := by
  rw [← integral_Ioc_eq_integral_Ioo, ← show Set.Ioc a b ∪ Set.Ioi b = Set.Ioi a by
    rw [Set.Ioc_union_Ioi (le_max_of_le_right le_rfl), min_eq_left hab]]
  exact setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
    (hF.mono_set Set.Ioc_subset_Ioi_self) (hF.mono_set (Set.Ioi_subset_Ioi hab))

private theorem setIntegral_Ioi_split_intervals {n : ℕ} (x' : ℕ → ℝ)
    (hx : ∀ i < n, x' i ≤ x' (i + 1)) {F : ℝ → ℝ} :
    ∀ k ≤ n, IntegrableOn F (Set.Ioi (x' k)) volume →
      ∫ y in Set.Ioi (x' k), F y =
        (∑ i ∈ Finset.Ico k n, ∫ y in Set.Ioo (x' i) (x' (i + 1)), F y) +
        ∫ y in Set.Ioi (x' n), F y := fun k hk hF ↦ by
  induction hdiff : n - k generalizing k with
  | zero => rw [show k = n by omega]; simp
  | succ d ih =>
    have hk_lt : k < n := by omega
    rw [integral_Ioi_eq_Ioo_add_Ioi (hx k hk_lt) hF,
      ih (k + 1) (by omega) (hF.mono_set (Set.Ioi_subset_Ioi (hx k hk_lt))) (by omega),
      Finset.sum_eq_sum_Ico_succ_bot hk_lt]; ring

/-- Interval-partition integral telescoping identity `\eqref{e:tesi}`. -/
theorem integral_alternating_eq_sigmaTerm {η' V : ℝ → ℝ} {ε : ℝ} {m : ℕ} (hm : 0 < m)
    {x : Fin m → ℝ} (w u : ℝ → ℝ) (hx : StrictMono x)
    (hint : ∀ k : Fin (m - 1),
      IntegrableOn
        (fun y ↦ η' ((x ⟨k.1, by omega⟩ - y) / ε) * (V (w (x ⟨k.1, by omega⟩)) - V (w y)) * u y)
        (Set.Ioi (x ⟨k.1, by omega⟩)) volume)
    (hw : ∀ y ∈ Set.Ioi (x ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩),
      w y = w (x ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩)) :
    ∑ k : Fin (m - 1), (-1 : ℝ) ^ k.1 *
        ∫ y in Set.Ioi (x ⟨k.1, by omega⟩),
          η' ((x ⟨k.1, by omega⟩ - y) / ε) * (V (w (x ⟨k.1, by omega⟩)) - V (w y)) * u y =
      (∑ i : Fin (m - 1),
        ∫ y in Set.Ioo (x ⟨i.1, by omega⟩) (x ⟨i.1 + 1, by omega⟩),
          sigmaTerm η' V ε x w i.1 y * u y) +
      ∫ y in Set.Ioi (x ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩),
        sigmaTerm η' V ε x w (m - 1) y * u y := by
  by_cases hm1 : m = 1
  · subst hm1
    have hL : (∑ k : Fin (1 - 1), (-1 : ℝ) ^ k.1 *
        ∫ y in Set.Ioi (x ⟨k.1, by omega⟩),
          η' ((x ⟨k.1, by omega⟩ - y) / ε) * (V (w (x ⟨k.1, by omega⟩)) - V (w y)) * u y) = 0 :=
      Finset.sum_eq_zero fun k _ ↦ absurd k.2 (by omega)
    have hR : (∑ i : Fin (1 - 1),
        ∫ y in Set.Ioo (x ⟨i.1, by omega⟩) (x ⟨i.1 + 1, by omega⟩),
          sigmaTerm η' V ε x w i.1 y * u y) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ absurd i.2 (by omega)
    rw [hL, hR, zero_add]
    symm
    refine setIntegral_eq_zero_of_forall_eq_zero fun y hy ↦ ?_
    rw [show 1 - 1 = 0 by omega, sigmaTerm_zero _ _ _ _ _ hm]
    simp only [Nat.sub_self] at hy
    rw [hw y hy, show (⟨1 - 1, Nat.sub_lt hm zero_lt_one⟩ : Fin 1) = ⟨0, hm⟩ from rfl,
      sub_self, mul_zero, zero_mul]
  · let x' : ℕ → ℝ := fun i ↦ if hi : i < m then x ⟨i, hi⟩ else 0
    have hx' (k : ℕ) (hk : k < m) : x' k = x ⟨k, hk⟩ := dite_eq_left hk
    let F : ℕ → ℝ → ℝ := fun k y ↦
      (-1 : ℝ) ^ k * η' ((x' k - y) / ε) * (V (w (x' k)) - V (w y)) * u y
    have hF_int (k : ℕ) (hk : k < m - 1) : IntegrableOn (F k) (Set.Ioi (x' k)) volume := by
      rw [hx' k (by omega)]
      exact IntegrableOn.congr_fun ((hint ⟨k, hk⟩).const_mul ((-1 : ℝ) ^ k))
        (fun y _ ↦ by dsimp [F]; rw [hx' k (by omega)]; ring) measurableSet_Ioi
    have hrange_int (r : ℕ) (hr : r ≤ m - 1) (S : Set ℝ)
        (hS : ∀ k < r, IntegrableOn (F k) S volume) : (∑ k ∈ Finset.range r, ∫ y in S, F k y) =
          ∫ y in S, (∑ k : Fin r, (-1 : ℝ) ^ k.1 * η' ((x ⟨k.1, by omega⟩ - y) / ε) *
            (V (w (x ⟨k.1, by omega⟩)) - V (w y))) * u y := by
      rw [← integral_finsetSum (Finset.range r) (μ := volume.restrict S) (f := F)
        fun k hk ↦ hS k (Finset.mem_range.mp hk)]
      refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
      dsimp only; rw [Finset.sum_mul, ← Fin.sum_univ_eq_sum_range]
      exact Finset.sum_congr rfl fun k _ ↦ by simp only [F, x', show k.1 < m by omega, ↓reduceDIte]
    simp_rw [show ∀ k : Fin (m - 1), (-1 : ℝ) ^ k.1 * ∫ y in Set.Ioi (x ⟨k.1, by omega⟩),
          η' ((x ⟨k.1, by omega⟩ - y) / ε) * (V (w (x ⟨k.1, by omega⟩)) - V (w y)) * u y =
        ∫ y in Set.Ioi (x' k.1), F k.1 y from fun k ↦ by
      rw [← integral_const_mul, hx' k.1 (by omega)]
      exact setIntegral_congr_fun measurableSet_Ioi fun y _ ↦ by
        simp only [F, hx' k.1 (by omega)]; ring]
    have hsplit : (∑ k ∈ Finset.range (m - 1), ∫ y in Set.Ioi (x' k), F k y) =
        ∑ k ∈ Finset.range (m - 1),
          ((∑ i ∈ Finset.Ico k (m - 1), ∫ y in Set.Ioo (x' i) (x' (i + 1)), F k y) +
            ∫ y in Set.Ioi (x' (m - 1)), F k y) := by
      refine Finset.sum_congr rfl fun k hk ↦ setIntegral_Ioi_split_intervals x'
        (fun i hi ↦ ?_) k (Finset.mem_range.mp hk).le (hF_int k (Finset.mem_range.mp hk))
      rw [hx' i (by omega), hx' (i + 1) (by omega)]
      exact hx.monotone (Fin.mk_le_mk.mpr (by omega))
    rw [Fin.sum_univ_eq_sum_range (n := m - 1) (fun k ↦ ∫ y in Set.Ioi (x' k), F k y),
      hsplit, Finset.sum_add_distrib, sum_range_Ico_comm]
    congr 1
    · rw [← Fin.sum_univ_eq_sum_range]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hi1 : (∑ k ∈ Finset.range (i.1 + 1),
          ∫ y in Set.Ioo (x' i.1) (x' (i.1 + 1)), F k y) =
          ∫ y in Set.Ioo (x ⟨i.1, by omega⟩) (x ⟨i.1 + 1, by omega⟩),
            (∑ k : Fin (i.1 + 1), (-1 : ℝ) ^ k.1 * η' ((x ⟨k.1, by omega⟩ - y) / ε) *
              (V (w (x ⟨k.1, by omega⟩)) - V (w y))) * u y := by
        rw [hx' i.1 (by omega), hx' (i.1 + 1) (by omega)]
        exact hrange_int (i.1 + 1) (by omega) _ fun k hk ↦
          (hF_int k (by omega)).mono_set fun y hy ↦ by
            rw [hx' k (by omega)]
            exact (hx.monotone (Fin.mk_le_mk.mpr (by omega))).trans_lt hy.1
      rw [hi1]
      exact setIntegral_congr_fun measurableSet_Ioo fun y _ ↦ by
        rw [sigmaTerm_eq_sum _ _ _ _ _ (by omega : i.1 < m)]
    · have hlast : (∑ k ∈ Finset.range (m - 1), ∫ y in Set.Ioi (x' (m - 1)), F k y) =
          ∫ y in Set.Ioi (x ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩),
            (∑ k : Fin (m - 1), (-1 : ℝ) ^ k.1 * η' ((x ⟨k.1, by omega⟩ - y) / ε) *
              (V (w (x ⟨k.1, by omega⟩)) - V (w y))) * u y := by
        rw [hx' (m - 1) (by omega)]
        exact hrange_int (m - 1) le_rfl _ fun k hk ↦
          (hF_int k hk).mono_set (by
            rw [hx' k (by omega)]
            exact Set.Ioi_subset_Ioi (hx.monotone (Fin.mk_le_mk.mpr (by omega))))
      rw [hlast]
      refine setIntegral_congr_fun measurableSet_Ioi fun y hy ↦ ?_
      rw [sigmaTerm_eq_sum _ _ _ _ _ (Nat.sub_lt hm zero_lt_one), Fin.sum_univ_castSucc, add_mul]
      simp only [Fin.val_castSucc, Fin.val_last, hw y hy, sub_self, mul_zero, zero_mul, add_zero]

/-- Nonpositivity of `(2 * s / ε²) * ∑ k, (-1)^k ∫_{(xₖ, +∞)} ...` (`\eqref{e:tesi}` +
`\eqref{e:sigmai}`). -/
theorem two_mul_div_sq_mul_integral_alternating_nonpos {η' V : ℝ → ℝ} {ε : ℝ} (hε : 0 < ε)
    {m : ℕ} (hm : 0 < m) {x : Fin m → ℝ} (w u : ℝ → ℝ) (s : ℝ)
    (hx : StrictMono x) (hV : Antitone V)
    (hη'_nonneg : ∀ z < 0, 0 ≤ η' z) (hη'_mono : MonotoneOn η' (Set.Iio 0))
    (hs : s = 1 ∨ s = -1)
    (hEven : ∀ j : Fin (m - 1), Even j.1 →
      ∀ z ∈ Set.Icc (x ⟨j.1, by omega⟩) (x ⟨j.1 + 1, by omega⟩),
        s * (w z - w (x ⟨j.1, by omega⟩)) ≤ 0)
    (hOdd : ∀ j : Fin (m - 1), Odd j.1 →
      ∀ z ∈ Set.Icc (x ⟨j.1, by omega⟩) (x ⟨j.1 + 1, by omega⟩),
        0 ≤ s * (w z - w (x ⟨j.1, by omega⟩)))
    (hu : ∀ᵐ y ∂volume, 0 ≤ u y)
    (hw : ∀ y ∈ Set.Ioi (x ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩),
      w y = w (x ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩))
    (hint : ∀ k : Fin (m - 1),
      IntegrableOn
        (fun y ↦ η' ((x ⟨k.1, by omega⟩ - y) / ε) * (V (w (x ⟨k.1, by omega⟩)) - V (w y)) * u y)
        (Set.Ioi (x ⟨k.1, by omega⟩)) volume) :
    2 * s / ε ^ 2 *
        ∑ k : Fin (m - 1), (-1 : ℝ) ^ k.1 *
          ∫ y in Set.Ioi (x ⟨k.1, by omega⟩),
            η' ((x ⟨k.1, by omega⟩ - y) / ε) * (V (w (x ⟨k.1, by omega⟩)) - V (w y)) * u y ≤
      0 := by
  rw [show ∀ a : ℝ, 2 * s / ε ^ 2 * a = 2 / ε ^ 2 * (s * a) from fun _ ↦ by ring]
  refine mul_nonpos_of_nonneg_of_nonpos (by positivity) ?_
  rw [integral_alternating_eq_sigmaTerm hm w u hx hint hw, mul_add, Finset.mul_sum]
  refine add_nonpos (Finset.sum_nonpos fun i _ ↦ ?_) ?_ <;> rw [← integral_const_mul] <;>
    refine integral_nonpos_of_ae ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioo, ae_restrict_of_ae hu] with y hy huy
    exact (by ring : s * (sigmaTerm η' V ε x w i.1 y * u y) =
        s * sigmaTerm η' V ε x w i.1 y * u y) ▸ mul_nonpos_of_nonpos_of_nonneg
      (s_mul_sigmaTerm_nonpos_Ioo hε w s hx.monotone hV hη'_nonneg hη'_mono hs hEven hOdd i hy) huy
  · filter_upwards [ae_restrict_mem measurableSet_Ioi, ae_restrict_of_ae hu] with y hy huy
    exact (by ring : s * (sigmaTerm η' V ε x w (m - 1) y * u y) =
        s * sigmaTerm η' V ε x w (m - 1) y * u y) ▸ mul_nonpos_of_nonpos_of_nonneg
      (s_mul_sigmaTerm_nonpos_Ioi hε hm w s hx.monotone hV hη'_nonneg hη'_mono hs hEven hOdd
        hy (hw y hy)) huy

end SigmaTelescope

/-! ### Section 3.2 Heuristic Computation (`x₁ < x₂ < x₃`) -/

section HeuristicThreeExtrema

/-- **Section 3.2 heuristic inequality** (lines 402–456 of `JEDP20.tex`): for three extrema
`x₁ < x₂ < x₃`, `(2 / ε²) (I₁ + I₂ + I₃ + I₄ + I₅) ≤ 0`. -/
theorem heuristic_three_extrema_deriv_nonpos {η' V : ℝ → ℝ} {ε x₁ x₂ x₃ : ℝ}
    (w u : ℝ → ℝ) (hε : 0 < ε) (hx₁₂ : x₁ < x₂) (hx₂₃ : x₂ < x₃)
    (hV : Antitone V) (hη'_nonneg : ∀ z < 0, 0 ≤ η' z)
    (hη'_mono : MonotoneOn η' (Set.Iio 0))
    (hw₁ : ∀ y ∈ Set.Icc x₁ x₂, w y ≤ w x₁) (hw₂ : ∀ y ∈ Set.Icc x₂ x₃, w x₂ ≤ w y)
    (hw₃ : ∀ y ∈ Set.Ici x₃, w y ≤ w x₃) (hu : ∀ᵐ y ∂volume, 0 ≤ u y)
    (hint₁ : IntegrableOn (fun y ↦ η' ((x₁ - y) / ε) * (V (w x₁) - V (w y)) * u y)
      (Set.Ioi x₁) volume)
    (hint₂ : IntegrableOn (fun y ↦ η' ((x₂ - y) / ε) * (V (w x₂) - V (w y)) * u y)
      (Set.Ioi x₂) volume)
    (hint₃ : IntegrableOn (fun y ↦ η' ((x₃ - y) / ε) * (V (w x₃) - V (w y)) * u y)
      (Set.Ioi x₃) volume) :
    2 / ε ^ 2 *
        ((∫ y in Set.Ioi x₁, η' ((x₁ - y) / ε) * (V (w x₁) - V (w y)) * u y) -
         (∫ y in Set.Ioi x₂, η' ((x₂ - y) / ε) * (V (w x₂) - V (w y)) * u y) +
         (∫ y in Set.Ioi x₃, η' ((x₃ - y) / ε) * (V (w x₃) - V (w y)) * u y)) ≤ 0 := by
  let g₁ : ℝ → ℝ := fun y ↦ η' ((x₁ - y) / ε) * (V (w x₁) - V (w y)) * u y
  let g₂ : ℝ → ℝ := fun y ↦ η' ((x₂ - y) / ε) * (V (w x₂) - V (w y)) * u y
  let g₃ : ℝ → ℝ := fun y ↦ η' ((x₃ - y) / ε) * (V (w x₃) - V (w y)) * u y
  have hi2 : IntegrableOn g₁ (Set.Ioi x₂) volume := hint₁.mono_set (Set.Ioi_subset_Ioi hx₁₂.le)
  have hg12 : IntegrableOn g₁ (Set.Ioo x₂ x₃) volume := hint₁.mono_set fun _ hy ↦ hx₁₂.trans hy.1
  have hg22 : IntegrableOn g₂ (Set.Ioo x₂ x₃) volume := hint₂.mono_set Set.Ioo_subset_Ioi_self
  have hg13 : IntegrableOn g₁ (Set.Ioi x₃) volume := hi2.mono_set (Set.Ioi_subset_Ioi hx₂₃.le)
  have hg23 : IntegrableOn g₂ (Set.Ioi x₃) volume := hint₂.mono_set (Set.Ioi_subset_Ioi hx₂₃.le)
  have hs2 : (∫ y in Set.Ioo x₂ x₃, g₁ y - g₂ y) =
      (∫ y in Set.Ioo x₂ x₃, g₁ y) - ∫ y in Set.Ioo x₂ x₃, g₂ y :=
    integral_sub hg12 hg22
  have hs3 : (∫ y in Set.Ioi x₃, g₁ y - g₂ y) =
      (∫ y in Set.Ioi x₃, g₁ y) - ∫ y in Set.Ioi x₃, g₂ y :=
    integral_sub hg13 hg23
  have ha3 : (∫ y in Set.Ioi x₃, g₁ y - g₂ y + g₃ y) =
      (∫ y in Set.Ioi x₃, g₁ y - g₂ y) + ∫ y in Set.Ioi x₃, g₃ y :=
    integral_add (hg13.sub hg23) hint₃
  have hid : (∫ y in Set.Ioi x₁, g₁ y) - (∫ y in Set.Ioi x₂, g₂ y) + (∫ y in Set.Ioi x₃, g₃ y) =
      (∫ y in Set.Ioo x₁ x₂, g₁ y) + (∫ y in Set.Ioo x₂ x₃, g₁ y - g₂ y) +
        ∫ y in Set.Ioi x₃, g₁ y - g₂ y + g₃ y := by
    linarith [integral_Ioi_eq_Ioo_add_Ioi hx₁₂.le hint₁,
      integral_Ioi_eq_Ioo_add_Ioi hx₂₃.le hi2, integral_Ioi_eq_Ioo_add_Ioi hx₂₃.le hint₂]
  have hneg {a y : ℝ} (h : a < y) : (a - y) / ε < 0 := div_neg_of_neg_of_pos (sub_neg.mpr h) hε
  have hη {a b y : ℝ} (ha : a < y) (hb : b < y) (hab : a ≤ b) :
      η' ((a - y) / ε) ≤ η' ((b - y) / ε) :=
    hη'_mono (hneg ha) (hneg hb) (div_le_div_of_nonneg_right (sub_le_sub_right hab y) hε.le)
  refine mul_nonpos_of_nonneg_of_nonpos (by positivity) ?_
  change (∫ y in Set.Ioi x₁, g₁ y) - (∫ y in Set.Ioi x₂, g₂ y) + (∫ y in Set.Ioi x₃, g₃ y) ≤ 0
  rw [hid]
  refine add_nonpos (add_nonpos (integral_nonpos_of_ae ?_) (integral_nonpos_of_ae ?_))
    (integral_nonpos_of_ae ?_)
  · filter_upwards [ae_restrict_mem measurableSet_Ioo, ae_restrict_of_ae hu] with y hy huy
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos
      (hη'_nonneg _ (hneg hy.1)) (sub_nonpos.mpr (hV (hw₁ y ⟨hy.1.le, hy.2.le⟩)))) huy
  · filter_upwards [ae_restrict_mem measurableSet_Ioo, ae_restrict_of_ae hu] with y hy huy
    have heq : g₁ y - g₂ y = (η' ((x₁ - y) / ε) * (V (w x₁) - V (w x₂)) +
        (η' ((x₁ - y) / ε) - η' ((x₂ - y) / ε)) * (V (w x₂) - V (w y))) * u y := by
      dsimp [g₁, g₂]; ring
    rw [heq]
    exact mul_nonpos_of_nonpos_of_nonneg (add_nonpos
      (mul_nonpos_of_nonneg_of_nonpos (hη'_nonneg _ (hneg (hx₁₂.trans hy.1)))
        (sub_nonpos.mpr (hV (hw₁ x₂ ⟨hx₁₂.le, le_rfl⟩))))
      (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hη (hx₁₂.trans hy.1) hy.1 hx₁₂.le))
        (sub_nonneg.mpr (hV (hw₂ y ⟨hy.1.le, hy.2.le⟩))))) huy
  · filter_upwards [ae_restrict_mem measurableSet_Ioi, ae_restrict_of_ae hu] with y hy huy
    have hn1 := hneg ((hx₁₂.trans hx₂₃).trans hy)
    have heq : g₁ y - g₂ y + g₃ y = (η' ((x₁ - y) / ε) * (V (w x₁) - V (w x₂)) +
        (η' ((x₁ - y) / ε) - η' ((x₂ - y) / ε)) * (V (w x₂) - V (w x₃)) +
        (η' ((x₁ - y) / ε) - η' ((x₂ - y) / ε) + η' ((x₃ - y) / ε)) *
          (V (w x₃) - V (w y))) * u y := by
      dsimp [g₁, g₂, g₃]; ring
    have hη_sum : 0 ≤ η' ((x₁ - y) / ε) - η' ((x₂ - y) / ε) + η' ((x₃ - y) / ε) := by
      linarith [hη'_nonneg _ hn1, hη (hx₂₃.trans hy) hy hx₂₃.le]
    rw [heq]
    exact mul_nonpos_of_nonpos_of_nonneg (add_nonpos (add_nonpos
      (mul_nonpos_of_nonneg_of_nonpos (hη'_nonneg _ hn1)
        (sub_nonpos.mpr (hV (hw₁ x₂ ⟨hx₁₂.le, le_rfl⟩))))
      (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hη ((hx₁₂.trans hx₂₃).trans hy)
        (hx₂₃.trans hy) hx₁₂.le)) (sub_nonneg.mpr (hV (hw₂ x₃ ⟨hx₂₃.le, le_rfl⟩)))))
      (mul_nonpos_of_nonneg_of_nonpos hη_sum (sub_nonpos.mpr (hV (hw₃ y hy.le))))) huy

end HeuristicThreeExtrema

end Papers.arxiv_2311_14528
