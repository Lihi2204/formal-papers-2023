/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abdul Basit, Alexander Clifton, Paul Horn,
   "Covering triangular grids with multiplicity", arXiv:2307.13257v1,
   https://arxiv.org/abs/2307.13257v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Set.Card
public import Papers.arxiv_2307_13257.Integer2D1

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Cast.Order.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# 2D Integer Covering Asymptotics and LP Comparison (`arXiv:2307.13257v1`)

Formalization of Proposition `upper` and Theorem `partialpr` in Section 2.2 ("Integer covering")
of `arXiv:2307.13257v1` (re-exporting Theorem `2int` from `Integer2D1.lean`):

- Proposition `upper` (line 481): block-lifted standard $k$-cover showing
  $f(n, 2, k) \le f_{\mathrm{std}}(n, 2, k) \le f^*(k, 2) n + O_k(1)$ for all $k \ge 1$.
- Theorem `partialpr` (line 537): LP-comparison lower bound $|C| \ge f^*(k, 2) n$ for every
  monotone standard $k$-cover $C$ of $T_2(n)$ ($k \ge 1$).

## Main declarations

- `prop_upper`, `prop_upper_cover`: Proposition `upper`.
- `IsMonotoneStdCover`, `isMonotoneStdCover_def`, `isMonotoneStdCover_iff`,
  `ncard_inter_coordHyperplane_two`, `ncard_inter_diagHyperplane_two`, `thm_partialpr`:
  Theorem `partialpr`.

## Source correspondence

- `arXiv:2307.13257v1` Section 2.2 (`sec:intcovering`, lines 481–589): Proposition `upper`
  (line 481) and Theorem `partialpr` (line 537).

## Formalization Notes

None in the results of this module.
-/

namespace Papers.arxiv_2307_13257

open HyperplaneArrangement
open scoped BigOperators

public section

/-! ### 1. Proposition `upper`: Asymptotic Upper Bound via Block Lifting -/

private lemma sum_block_sub (N B : ℕ) :
    2 * ∑ i ∈ Finset.range (N * B), (N - i / B) = B * N * (N + 1) := by
  rcases Nat.eq_zero_or_pos B with rfl | hB
  · simp
  · induction N with
    | zero => simp
    | succ N ih =>
      have hsplit : Finset.range ((N + 1) * B) =
          Finset.range (N * B) ∪ Finset.Ico (N * B) ((N + 1) * B) := by
        ext i; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]
        have : N * B ≤ (N + 1) * B := Nat.mul_le_mul_right B (Nat.le_succ N)
        omega
      have hdisj : Disjoint (Finset.range (N * B)) (Finset.Ico (N * B) ((N + 1) * B)) :=
        Finset.disjoint_left.mpr fun i h1 h2 ↦ by
          simp only [Finset.mem_range, Finset.mem_Ico] at h1 h2; omega
      rw [hsplit, Finset.sum_union hdisj]
      have hfirst : ∑ i ∈ Finset.range (N * B), (N + 1 - i / B) =
          (∑ i ∈ Finset.range (N * B), (N - i / B)) + N * B := by
        have hcongr : ∀ i ∈ Finset.range (N * B), N + 1 - i / B = (N - i / B) + 1 := fun i hi ↦ by
          have hlt : i / B < N := (Nat.div_lt_iff_lt_mul hB).mpr (Finset.mem_range.mp hi)
          omega
        rw [Finset.sum_congr rfl hcongr, Finset.sum_add_distrib, Finset.sum_const,
          Finset.card_range, smul_eq_mul, mul_one]
      have hsecond : ∑ i ∈ Finset.Ico (N * B) ((N + 1) * B), (N + 1 - i / B) = B := by
        have hcongr : ∀ i ∈ Finset.Ico (N * B) ((N + 1) * B), N + 1 - i / B = 1 := fun i hi ↦ by
          rcases Finset.mem_Ico.mp hi with ⟨hlo, hhi⟩
          have h1 : N ≤ i / B := (Nat.le_div_iff_mul_le hB).mpr hlo
          have h2 : i / B < N + 1 := (Nat.div_lt_iff_lt_mul hB).mpr hhi
          omega
        rw [Finset.sum_congr rfl hcongr, Finset.sum_const, Nat.card_Ico, smul_eq_mul, mul_one]
        have : (N + 1) * B = N * B + B := by ring
        omega
      rw [hfirst, hsecond]
      linarith [show B * (N + 1) * (N + 1 + 1) = B * N * (N + 1) + 2 * (N * B + B) by ring]

/-- Proposition `upper` (`arXiv:2307.13257v1` line 481, standard-cover form):
for every $k \ge 1$, there exists a constant $C$ depending only on $k$ such that
$f_{\mathrm{std}}(n, 2, k) \le f^*(k, 2) n + C$ for all $n \ge 0$. -/
theorem prop_upper {k : ℕ} (hk : 1 ≤ k) :
    ∃ C : ℝ, ∀ n : ℕ, (stdCoverNum n 2 k : ℝ) ≤ fractionalCoverNum k 2 * (n : ℝ) + C := by
  by_cases hk1 : k = 1
  · subst hk1
    refine ⟨0, fun n ↦ ?_⟩
    have hf : fractionalCoverNum 1 2 = 1 := by simpa using thm_1mod3 0
    have hle : stdCoverNum n 2 1 ≤ n :=
      (stdCoverNum_le_card (isStdKCover_trivialStdKCover n Nat.zero_lt_two 1)).trans
        (by simp [card_trivialStdKCover])
    rw [hf, one_mul, add_zero]; exact_mod_cast hle
  · have hk2 : 2 ≤ k := by omega
    set j := (k - 1) / 3
    set N := k - j - 1
    set M := 2 * k - 3 * j - 2
    have hNpos : 1 ≤ N := by omega
    have hMpos : 1 ≤ M := by omega
    have hfrac : fractionalCoverNum k 2 =
        3 * (N : ℝ) * ((k - j : ℕ) : ℝ) / (2 * (M : ℝ)) := by
      have hcases : k = 3 * j + 1 ∨ k = 3 * j + 2 ∨ k = 3 * j + 3 := by omega
      rcases hcases with heq | heq | heq
      · have hj1 : 1 ≤ j := by omega
        have hN : N = 2 * j := by omega
        have hkj : k - j = 2 * j + 1 := by omega
        have hM : M = 3 * j := by omega
        rw [hN, hkj, hM, heq, thm_1mod3 j]
        have hjne : (j : ℝ) ≠ 0 := by positivity
        push_cast; field_simp
      · have hN : N = 2 * j + 1 := by omega
        have hkj : k - j = 2 * j + 2 := by omega
        have hM : M = 3 * j + 2 := by omega
        rw [hN, hkj, hM, heq, thm_20mod3_a j]
        have hne : 3 * (j : ℝ) + 2 ≠ 0 := by positivity
        push_cast; field_simp; ring
      · have hN : N = 2 * j + 2 := by omega
        have hkj : k - j = 2 * j + 3 := by omega
        have hM : M = 3 * j + 4 := by omega
        rw [hN, hkj, hM, heq, thm_20mod3_b j]
        have hne : 3 * (j : ℝ) + 4 ≠ 0 := by positivity
        push_cast; field_simp; ring
    refine ⟨3 * (N : ℝ) * ((k - j : ℕ) : ℝ) / 2, fun n ↦ ?_⟩
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [stdCoverNum_zero_left]; simp only [CharP.cast_eq_zero, mul_zero, zero_add]; positivity
    · set B := (n + M - 1) / M
      have hdm : M * B + (n + M - 1) % M = n + M - 1 := Nat.div_add_mod (n + M - 1) M
      have hml : (n + M - 1) % M < M := Nat.mod_lt (n + M - 1) hMpos
      have hBpos : 1 ≤ B := (Nat.le_div_iff_mul_le hMpos).mpr (by omega)
      have hnle : n ≤ M * B := by omega
      have hBle : M * B ≤ n + M := by omega
      let m : ℕ → ℕ := fun i ↦ N - i / B
      have hcov : IsStdKCover n 2 k (mkStdCover2 n m m m) :=
        isStdKCover_mkStdCover2 fun a b hab ↦ by
        set c := n - 1 - (a + b)
        have hdiv_sum : a / B + b / B + c / B ≤ M - 1 := by
          have h1 := Nat.div_mul_le_self a B
          have h2 := Nat.div_mul_le_self b B
          have h3 := Nat.div_mul_le_self c B
          have hmul : (a / B + b / B + c / B) * B < M * B := by
            have : (a / B + b / B + c / B) * B ≤ a + b + c := by linarith
            omega
          have hlt : a / B + b / B + c / B < M := Nat.lt_of_mul_lt_mul_right hmul
          omega
        dsimp only [m]
        have hsub : ∀ x : ℕ, (N : ℤ) - (x : ℤ) ≤ ((N - x : ℕ) : ℤ) := fun x ↦ by omega
        have hdivZ :
            ((a / B : ℕ) : ℤ) + ((b / B : ℕ) : ℤ) + ((c / B : ℕ) : ℤ) + 1 ≤ (M : ℤ) := by
          exact_mod_cast (by omega : a / B + b / B + c / B + 1 ≤ M)
        have hkZ : (k : ℤ) = 3 * (N : ℤ) - ((M : ℤ) - 1) := by omega
        have hZ : (k : ℤ) ≤
            ((N - a / B : ℕ) : ℤ) + ((N - b / B : ℕ) : ℤ) + ((N - c / B : ℕ) : ℤ) := by
          linarith [hsub (a / B), hsub (b / B), hsub (c / B), hdivZ, hkZ]
        exact_mod_cast hZ
      have hsum_le : ∑ i ∈ Finset.range n, m i ≤ ∑ i ∈ Finset.range (N * B), m i := by
        by_cases hle : n ≤ N * B
        · exact Finset.sum_le_sum_of_subset (Finset.range_mono hle)
        · have hsplit : Finset.range n = Finset.range (N * B) ∪ Finset.Ico (N * B) n := by
            ext i; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
          have hdisj : Disjoint (Finset.range (N * B)) (Finset.Ico (N * B) n) :=
            Finset.disjoint_left.mpr fun i h1 h2 ↦ by
              simp only [Finset.mem_range, Finset.mem_Ico] at h1 h2; omega
          have hzero : ∑ i ∈ Finset.Ico (N * B) n, m i = 0 :=
            Finset.sum_eq_zero fun i hi ↦ by
              have hge : N * B ≤ i := (Finset.mem_Ico.mp hi).1
              have : N ≤ i / B := (Nat.le_div_iff_mul_le hBpos).mpr hge
              dsimp only [m]; omega
          rw [hsplit, Finset.sum_union hdisj, hzero, add_zero]
      have hcard : 2 * stdCoverNum n 2 k ≤ 3 * B * N * (k - j) := by
        have h1 := stdCoverNum_le_card hcov
        rw [card_mkStdCover2] at h1
        have h2 := sum_block_sub N B
        have hN1 : N + 1 = k - j := by omega
        rw [hN1] at h2
        dsimp only [m] at hsum_le
        linarith
      have hcardR : (stdCoverNum n 2 k : ℝ) ≤
          3 * (B : ℝ) * (N : ℝ) * ((k - j : ℕ) : ℝ) / 2 := by
        have hR : 2 * (stdCoverNum n 2 k : ℝ) ≤ 3 * (B : ℝ) * (N : ℝ) * ((k - j : ℕ) : ℝ) := by
          exact_mod_cast hcard
        linarith
      have hBR : (B : ℝ) ≤ (n : ℝ) / (M : ℝ) + 1 := by
        have hMposR : (0 : ℝ) < (M : ℝ) := by positivity
        have hleR : (M : ℝ) * (B : ℝ) ≤ (n : ℝ) + (M : ℝ) := by exact_mod_cast hBle
        have hdiv : (B : ℝ) ≤ ((n : ℝ) + (M : ℝ)) / (M : ℝ) :=
          (le_div_iff₀' hMposR).mpr hleR
        rw [add_div, div_self hMposR.ne'] at hdiv; exact hdiv
      have hMne : (M : ℝ) ≠ 0 := by positivity
      calc (stdCoverNum n 2 k : ℝ)
          ≤ 3 * (B : ℝ) * (N : ℝ) * ((k - j : ℕ) : ℝ) / 2 := hcardR
        _ ≤ 3 * ((n : ℝ) / (M : ℝ) + 1) * (N : ℝ) * ((k - j : ℕ) : ℝ) / 2 := by
            have hnn : 0 ≤ 3 * (N : ℝ) * ((k - j : ℕ) : ℝ) / 2 := by positivity
            nlinarith
        _ = fractionalCoverNum k 2 * (n : ℝ) + 3 * (N : ℝ) * ((k - j : ℕ) : ℝ) / 2 := by
            rw [hfrac]; field_simp

/-- Proposition `upper` (`arXiv:2307.13257v1` line 481, general-cover form):
$f(n, 2, k) \le f^*(k, 2) n + O_k(1)$ for all $k \ge 1$. -/
theorem prop_upper_cover {k : ℕ} (hk : 1 ≤ k) :
    ∃ C : ℝ, ∀ n : ℕ, (coverNum n 2 k : ℝ) ≤ fractionalCoverNum k 2 * (n : ℝ) + C := by
  obtain ⟨C, hC⟩ := prop_upper hk
  refine ⟨C, fun n ↦ ?_⟩
  exact (by exact_mod_cast coverNum_le_stdCoverNum n Nat.zero_lt_two k :
    (coverNum n 2 k : ℝ) ≤ (stdCoverNum n 2 k : ℝ)).trans (hC n)

/-! ### 2. Theorem `partialpr`: Monotone Standard Covers and LP Comparison -/

/-- A standard $k$-cover `C` of $T_2(n)$ is monotone if for any two parallel standard lines
$H_1, H_2$ of $T_2(n)$ with $|T_2(n) \cap H_1| \le |T_2(n) \cap H_2|$, the multiplicity of $H_1$
in `C` is at most that of $H_2$. -/
def IsMonotoneStdCover (n k : ℕ) (C : Multiset (AffineHyperplane ℝ (Fin 2 → ℝ))) : Prop :=
  IsStdKCover n 2 k C ∧
    ∀ H₁ H₂, IsStandardHyperplane 2 n H₁ → IsStandardHyperplane 2 n H₂ → H₁.Parallel H₂ →
      ((triangularGrid 2 n : Set (Fin 2 → ℝ)) ∩ (H₁ : Set (Fin 2 → ℝ))).ncard ≤
        ((triangularGrid 2 n : Set (Fin 2 → ℝ)) ∩ (H₂ : Set (Fin 2 → ℝ))).ncard →
      ((by classical exact C.count H₁ : ℕ)) ≤ (by classical exact C.count H₂)

lemma isMonotoneStdCover_def (n k : ℕ) (C : Multiset (AffineHyperplane ℝ (Fin 2 → ℝ))) :
    IsMonotoneStdCover n k C ↔
      IsStdKCover n 2 k C ∧
        ∀ H₁ H₂, IsStandardHyperplane 2 n H₁ → IsStandardHyperplane 2 n H₂ → H₁.Parallel H₂ →
          ((triangularGrid 2 n : Set (Fin 2 → ℝ)) ∩ (H₁ : Set (Fin 2 → ℝ))).ncard ≤
            ((triangularGrid 2 n : Set (Fin 2 → ℝ)) ∩ (H₂ : Set (Fin 2 → ℝ))).ncard →
          ((by classical exact C.count H₁ : ℕ)) ≤ (by classical exact C.count H₂) := by
  rfl

@[simp]
lemma isMonotoneStdCover_iff {n k : ℕ} {C : Multiset (AffineHyperplane ℝ (Fin 2 → ℝ))} :
    IsMonotoneStdCover n k C ↔
      IsStdKCover n 2 k C ∧
        ∀ H₁ H₂, IsStandardHyperplane 2 n H₁ → IsStandardHyperplane 2 n H₂ → H₁.Parallel H₂ →
          ((triangularGrid 2 n : Set (Fin 2 → ℝ)) ∩ (H₁ : Set (Fin 2 → ℝ))).ncard ≤
            ((triangularGrid 2 n : Set (Fin 2 → ℝ)) ∩ (H₂ : Set (Fin 2 → ℝ))).ncard →
          ((by classical exact C.count H₁ : ℕ)) ≤ (by classical exact C.count H₂) := by
  rfl

/-- Number of grid points of $T_2(n)$ on the coordinate line $x_i = c$ ($c < n$) is $n - c$. -/
lemma ncard_inter_coordHyperplane_two {n c : ℕ} (i : Fin 2) (hc : c < n) :
    ((triangularGrid 2 n : Set (Fin 2 → ℝ)) ∩
      (coordHyperplane i (c : ℝ) : Set (Fin 2 → ℝ))).ncard = n - c := by
  classical
  have hset : (triangularGrid 2 n : Set (Fin 2 → ℝ)) ∩
      (coordHyperplane i (c : ℝ) : Set (Fin 2 → ℝ)) =
      (((triangularGrid 2 n).filter (fun p ↦ p ∈ coordHyperplane i (c : ℝ)) :
        Finset (Fin 2 → ℝ)) : Set (Fin 2 → ℝ)) := by
    ext p; simp
  rw [hset, Set.ncard_coe_finset, ← Finset.card_range (n - c)]
  fin_cases i
  · refine Finset.card_bij (fun p _ ↦ ⌊p 1⌋₊) (fun p hp ↦ ?_) (fun p₁ hp₁ p₂ hp₂ heq ↦ ?_)
      (fun y hy ↦ ?_)
    · simp only [Finset.mem_filter, mem_triangularGrid_iff, mem_coordHyperplane_iff] at hp
      rcases hp.1 with ⟨x, hx, rfl⟩
      rw [Fin.sum_univ_two] at hx
      have hx0 : x 0 = c := Nat.cast_injective hp.2
      simp only [Finset.mem_range, Nat.floor_natCast]; omega
    · simp only [Finset.mem_filter, mem_triangularGrid_iff, mem_coordHyperplane_iff] at hp₁ hp₂
      rcases hp₁.1 with ⟨x₁, _, rfl⟩; rcases hp₂.1 with ⟨x₂, _, rfl⟩
      have hx0 : x₁ 0 = c := Nat.cast_injective hp₁.2
      have hy0 : x₂ 0 = c := Nat.cast_injective hp₂.2
      have h1 : x₁ 1 = x₂ 1 := by simpa [Nat.floor_natCast] using heq
      ext k; fin_cases k <;> simp [hx0, hy0, h1]
    · have hyn : y < n - c := Finset.mem_range.mp hy
      refine ⟨pt2 c y, ?_, by simp [Nat.floor_natCast]⟩
      simp only [Finset.mem_filter, pt2_mem_triangularGrid_iff, mem_coordHyperplane_iff]
      exact ⟨by omega, pt2_apply_zero c y⟩
  · refine Finset.card_bij (fun p _ ↦ ⌊p 0⌋₊) (fun p hp ↦ ?_) (fun p₁ hp₁ p₂ hp₂ heq ↦ ?_)
      (fun x hx ↦ ?_)
    · simp only [Finset.mem_filter, mem_triangularGrid_iff, mem_coordHyperplane_iff] at hp
      rcases hp.1 with ⟨v, hv, rfl⟩
      rw [Fin.sum_univ_two] at hv
      have hv1 : v 1 = c := Nat.cast_injective hp.2
      simp only [Finset.mem_range, Nat.floor_natCast]; omega
    · simp only [Finset.mem_filter, mem_triangularGrid_iff, mem_coordHyperplane_iff] at hp₁ hp₂
      rcases hp₁.1 with ⟨x₁, _, rfl⟩; rcases hp₂.1 with ⟨x₂, _, rfl⟩
      have hx1 : x₁ 1 = c := Nat.cast_injective hp₁.2
      have hy1 : x₂ 1 = c := Nat.cast_injective hp₂.2
      have h0 : x₁ 0 = x₂ 0 := by simpa [Nat.floor_natCast] using heq
      ext k; fin_cases k <;> simp [hx1, hy1, h0]
    · have hxn : x < n - c := Finset.mem_range.mp hx
      refine ⟨pt2 x c, ?_, by simp [Nat.floor_natCast]⟩
      simp only [Finset.mem_filter, pt2_mem_triangularGrid_iff, mem_coordHyperplane_iff]
      exact ⟨by omega, pt2_apply_one x c⟩

/-- Number of grid points of $T_2(n)$ on the diagonal line $x + y = n - 1 - c$ ($c < n$) is
$n - c$. -/
lemma ncard_inter_diagHyperplane_two {n c : ℕ} (hc : c < n) :
    ((triangularGrid 2 n : Set (Fin 2 → ℝ)) ∩
      (diagHyperplane Nat.zero_lt_two ((n - 1 - c : ℕ) : ℝ) : Set (Fin 2 → ℝ))).ncard =
      n - c := by
  classical
  have hset : (triangularGrid 2 n : Set (Fin 2 → ℝ)) ∩
      (diagHyperplane Nat.zero_lt_two ((n - 1 - c : ℕ) : ℝ) : Set (Fin 2 → ℝ)) =
      (((triangularGrid 2 n).filter
        (fun p ↦ p ∈ diagHyperplane Nat.zero_lt_two ((n - 1 - c : ℕ) : ℝ)) :
        Finset (Fin 2 → ℝ)) : Set (Fin 2 → ℝ)) := by
    ext p; simp
  rw [hset, Set.ncard_coe_finset, ← Finset.card_range (n - c)]
  refine Finset.card_bij (fun p _ ↦ ⌊p 0⌋₊) (fun p hp ↦ ?_) (fun p₁ hp₁ p₂ hp₂ heq ↦ ?_)
    (fun x hx ↦ ?_)
  · simp only [Finset.mem_filter, mem_triangularGrid_iff, mem_diagHyperplane_iff,
      Fin.sum_univ_two] at hp
    rcases hp.1 with ⟨v, _, rfl⟩
    have hsum : v 0 + v 1 = n - 1 - c := Nat.cast_injective (by simpa [Nat.cast_add] using hp.2)
    simp only [Finset.mem_range, Nat.floor_natCast]; omega
  · simp only [Finset.mem_filter, mem_triangularGrid_iff, mem_diagHyperplane_iff,
      Fin.sum_univ_two] at hp₁ hp₂
    rcases hp₁.1 with ⟨v₁, _, rfl⟩; rcases hp₂.1 with ⟨v₂, _, rfl⟩
    have hs1 : v₁ 0 + v₁ 1 = n - 1 - c := Nat.cast_injective (by simpa [Nat.cast_add] using hp₁.2)
    have hs2 : v₂ 0 + v₂ 1 = n - 1 - c := Nat.cast_injective (by simpa [Nat.cast_add] using hp₂.2)
    have h0 : v₁ 0 = v₂ 0 := by simpa [Nat.floor_natCast] using heq
    have h1 : v₁ 1 = v₂ 1 := by omega
    ext k; fin_cases k <;> simp [h0, h1]
  · have hxn : x < n - c := Finset.mem_range.mp hx
    refine ⟨pt2 x (n - 1 - c - x), ?_, by simp [Nat.floor_natCast]⟩
    simp only [Finset.mem_filter, pt2_mem_triangularGrid_iff, mem_diagHyperplane_iff,
      Fin.sum_univ_two, pt2_apply_zero, pt2_apply_one]
    exact ⟨by omega, by exact_mod_cast (by omega : x + (n - 1 - c - x) = n - 1 - c)⟩

private lemma stdKCover_two_repr [DecidableEq (AffineHyperplane ℝ (Fin 2 → ℝ))] {n k : ℕ}
    {C : Multiset (AffineHyperplane ℝ (Fin 2 → ℝ))} (hC : IsStdKCover n 2 k C) :
    C.card = (∑ c ∈ Finset.range n, C.count (coordHyperplane (0 : Fin 2) (c : ℝ))) +
      (∑ c ∈ Finset.range n, C.count (coordHyperplane (1 : Fin 2) (c : ℝ))) +
      (∑ c ∈ Finset.range n, C.count (diagHyperplane Nat.zero_lt_two ((n - 1 - c : ℕ) : ℝ))) ∧
      ∀ a b : ℕ, a + b < n →
        k ≤ C.count (coordHyperplane (0 : Fin 2) (a : ℝ)) +
          C.count (coordHyperplane (1 : Fin 2) (b : ℝ)) +
          C.count (diagHyperplane Nat.zero_lt_two ((n - 1 - (n - 1 - (a + b)) : ℕ) : ℝ)) := by
  have hdecomp : ∀ D : Multiset (AffineHyperplane ℝ (Fin 2 → ℝ)),
      (∀ H ∈ D, IsStandardHyperplane 2 n H) →
      D.card = (∑ c ∈ Finset.range n, D.count (coordHyperplane (0 : Fin 2) (c : ℝ))) +
        (∑ c ∈ Finset.range n, D.count (coordHyperplane (1 : Fin 2) (c : ℝ))) +
        (∑ c ∈ Finset.range n, D.count (diagHyperplane Nat.zero_lt_two ((n - 1 - c : ℕ) : ℝ))) ∧
      ∀ a b : ℕ, a + b < n →
        coverMultiplicity D (pt2 a b) =
          D.count (coordHyperplane (0 : Fin 2) (a : ℝ)) +
          D.count (coordHyperplane (1 : Fin 2) (b : ℝ)) +
          D.count (diagHyperplane Nat.zero_lt_two ((n - 1 - (n - 1 - (a + b)) : ℕ) : ℝ)) := by
    intro D hD
    induction D using Multiset.induction with
    | empty => simp
    | cons H D ih =>
      have ⟨hcardD, hmulD⟩ := ih fun K hK ↦ hD K (Multiset.mem_cons_of_mem hK)
      have hH := hD H (Multiset.mem_cons_self _ _)
      have hne01 : ∀ c d : ℕ,
          coordHyperplane (0 : Fin 2) (c : ℝ) ≠ coordHyperplane (1 : Fin 2) (d : ℝ) :=
        fun c d h ↦ by have := (coordHyperplane_eq_iff.mp h).1; norm_num at this
      have hne02 : ∀ c d : ℕ, coordHyperplane (0 : Fin 2) (c : ℝ) ≠
          diagHyperplane Nat.zero_lt_two ((n - 1 - d : ℕ) : ℝ) := fun c d h ↦
        not_parallel_coordHyperplane_diagHyperplane (d := 2) le_rfl 0 (c : ℝ) _ (by rw [← h])
      have hne12 : ∀ c d : ℕ, coordHyperplane (1 : Fin 2) (c : ℝ) ≠
          diagHyperplane Nat.zero_lt_two ((n - 1 - d : ℕ) : ℝ) := fun c d h ↦
        not_parallel_coordHyperplane_diagHyperplane (d := 2) le_rfl 1 (c : ℝ) _ (by rw [← h])
      have hadd_sum : ∀ (f : ℕ → AffineHyperplane ℝ (Fin 2 → ℝ)) (c : ℕ),
          (∀ x ∈ Finset.range n, f x = f c ↔ x = c) → c < n →
          ∑ x ∈ Finset.range n, Multiset.count (f x) (f c ::ₘ D) =
            (∑ x ∈ Finset.range n, D.count (f x)) + 1 := fun f c hinj hc ↦ by
        have hcongr : ∀ x ∈ Finset.range n, Multiset.count (f x) (f c ::ₘ D) =
            D.count (f x) + if x = c then 1 else 0 := fun x hx ↦ by
          by_cases hxc : x = c
          · subst hxc; simp [Multiset.count_cons_self]
          · rw [Multiset.count_cons_of_ne (fun h ↦ hxc ((hinj x hx).mp h)), ite_eq_right hxc,
              add_zero]
        rw [Finset.sum_congr rfl hcongr, Finset.sum_add_distrib, Finset.sum_ite_eq',
          ite_eq_left (Finset.mem_range.mpr hc)]
      rcases isStandardHyperplane_iff.mp hH with ⟨i, c, hc, rfl⟩ | ⟨_, c, hc, rfl⟩
      · rcases (by fin_cases i <;> [exact Or.inl rfl; exact Or.inr rfl] : i = 0 ∨ i = 1) with
          rfl | rfl
        · refine ⟨?_, fun a b hab ↦ ?_⟩
          · rw [Multiset.card_cons, hcardD,
              hadd_sum (fun x ↦ coordHyperplane (0 : Fin 2) (x : ℝ)) c
                (fun x _ ↦ by simp [coordHyperplane_eq_iff, Nat.cast_inj]) hc,
              Finset.sum_congr rfl (fun x _ ↦ Multiset.count_cons_of_ne (hne01 c x).symm D),
              Finset.sum_congr rfl (fun x _ ↦ Multiset.count_cons_of_ne (hne02 c x).symm D)]; omega
          · rw [coverMultiplicity_cons, hmulD a b hab,
              Multiset.count_cons_of_ne (hne01 c b).symm,
              Multiset.count_cons_of_ne (hne02 c _).symm]
            by_cases hac : a = c
            · subst hac
              rw [Multiset.count_cons_self, ite_eq_left (by simp [mem_coordHyperplane_iff])]; omega
            · rw [Multiset.count_cons_of_ne (by simp [coordHyperplane_eq_iff, Nat.cast_inj, hac]),
                ite_eq_right (by simp [mem_coordHyperplane_iff, Nat.cast_inj, hac])]; omega
        · refine ⟨?_, fun a b hab ↦ ?_⟩
          · rw [Multiset.card_cons, hcardD,
              Finset.sum_congr rfl (fun x _ ↦ Multiset.count_cons_of_ne (hne01 x c) D),
              hadd_sum (fun x ↦ coordHyperplane (1 : Fin 2) (x : ℝ)) c
                (fun x _ ↦ by simp [coordHyperplane_eq_iff, Nat.cast_inj]) hc,
              Finset.sum_congr rfl (fun x _ ↦ Multiset.count_cons_of_ne (hne12 c x).symm D)]; omega
          · rw [coverMultiplicity_cons, hmulD a b hab,
              Multiset.count_cons_of_ne (hne01 a c),
              Multiset.count_cons_of_ne (hne12 c _).symm]
            by_cases hbc : b = c
            · subst hbc
              rw [Multiset.count_cons_self, ite_eq_left (by simp [mem_coordHyperplane_iff])]; omega
            · rw [Multiset.count_cons_of_ne (by simp [coordHyperplane_eq_iff, Nat.cast_inj, hbc]),
                ite_eq_right (by simp [mem_coordHyperplane_iff, Nat.cast_inj, hbc])]; omega
      · refine ⟨?_, fun a b hab ↦ ?_⟩
        · rw [Multiset.card_cons, hcardD,
            Finset.sum_congr rfl (fun x _ ↦ Multiset.count_cons_of_ne (hne02 x c) D),
            Finset.sum_congr rfl (fun x _ ↦ Multiset.count_cons_of_ne (hne12 x c) D),
            hadd_sum (fun x ↦ diagHyperplane Nat.zero_lt_two ((n - 1 - x : ℕ) : ℝ)) c
              (fun x hx ↦ by
                have hxn : x < n := Finset.mem_range.mp hx
                simp only [diagHyperplane_eq_iff, Nat.cast_inj]; omega) hc]; omega
        · rw [coverMultiplicity_cons, hmulD a b hab,
            Multiset.count_cons_of_ne (hne02 a c),
            Multiset.count_cons_of_ne (hne12 b c)]
          have hmem_iff : pt2 a b ∈ diagHyperplane Nat.zero_lt_two ((n - 1 - c : ℕ) : ℝ) ↔
              n - 1 - (a + b) = c := by
            rw [mem_diagHyperplane_iff, Fin.sum_univ_two, pt2_apply_zero, pt2_apply_one,
              show (a : ℝ) + (b : ℝ) = ((a + b : ℕ) : ℝ) by push_cast; rfl, Nat.cast_inj]; omega
          by_cases hcab : n - 1 - (a + b) = c
          · rw [hcab, Multiset.count_cons_self, ite_eq_left (hmem_iff.mpr hcab)]; omega
          · rw [Multiset.count_cons_of_ne (fun h ↦ hcab (by
                have h1 := Nat.cast_injective ((diagHyperplane_eq_iff Nat.zero_lt_two).mp h)
                omega)),
              ite_eq_right (fun h ↦ hcab (hmem_iff.mp h))]; omega
  obtain ⟨hcard, hmul⟩ := hdecomp C (isStdKCover_iff.mp hC).2
  refine ⟨hcard, fun a b hab ↦ ?_⟩
  have hcov := isKCover_iff.mp (isStdKCover_iff.mp hC).1 (pt2 a b)
    (pt2_mem_triangularGrid_iff.mpr hab)
  rwa [hmul a b hab] at hcov

private lemma partialpr_layer_sum {n k : ℕ} {f : ℕ → ℕ} (hf : ∀ c < n, f c < k) :
    ∑ i ∈ Finset.Ico 1 k, ((Finset.range n).filter fun c ↦ k - i ≤ f c).card =
      ∑ c ∈ Finset.range n, f c := by
  have h1 : ∀ i ∈ Finset.Ico 1 k,
      ((Finset.range n).filter fun c ↦ k - i ≤ f c).card =
        ∑ c ∈ Finset.range n, if k - i ≤ f c then 1 else 0 := fun i _ ↦ by
    rw [Finset.sum_boole, Nat.cast_id]
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun c hc ↦ ?_
  have hfc := hf c (Finset.mem_range.mp hc)
  rw [Finset.sum_boole, Nat.cast_id]
  rw [show (Finset.Ico 1 k).filter (fun i ↦ k - i ≤ f c) = Finset.Ico (k - f c) k by
    ext i; simp only [Finset.mem_filter, Finset.mem_Ico]; omega, Nat.card_Ico]
  omega

private lemma partialpr_antitone_threshold {n k : ℕ} {f : ℕ → ℕ}
    (hant : ∀ c c', c ≤ c' → c' < n → f c' ≤ f c) (hbd : ∀ c < n, f c < k)
    {i c : ℕ} (hi : i < k) (hc : c < n)
    (hle : (if i = 0 then 0 else ((Finset.range n).filter fun c' ↦ k - i ≤ f c').card) ≤ c) :
    f c ≤ k - 1 - i := by
  rcases Nat.eq_zero_or_pos i with rfl | hipos
  · have := hbd c hc; omega
  · rw [ite_eq_right hipos.ne'] at hle
    by_contra hgt
    have hsub : Finset.range (c + 1) ⊆ (Finset.range n).filter fun c' ↦ k - i ≤ f c' := by
      intro c' hc'
      have hc'le : c' ≤ c := by simp only [Finset.mem_range] at hc'; omega
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩
      have := hant c' c hc'le hc; omega
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_range] at hcard; omega

private lemma partialpr_lp_bound {n' k : ℕ} (hn' : 0 < n') (hk2 : 2 ≤ k) {m₀ m₁ m₂ : ℕ → ℕ}
    (hant : ∀ c c', c ≤ c' → c' < n' → m₀ c' ≤ m₀ c ∧ m₁ c' ≤ m₁ c ∧ m₂ c' ≤ m₂ c)
    (hbd : ∀ c < n', m₀ c < k ∧ m₁ c < k ∧ m₂ c < k)
    (hcov : ∀ a b, a + b < n' → k ≤ m₀ a + m₁ b + m₂ (n' - 1 - (a + b))) :
    fractionalCoverNum k 2 * (n' : ℝ) ≤
      (((∑ c ∈ Finset.range n', m₀ c) + (∑ c ∈ Finset.range n', m₁ c) +
        (∑ c ∈ Finset.range n', m₂ c) : ℕ) : ℝ) := by
  classical
  have hn'pos : (0 : ℝ) < (n' : ℝ) := Nat.cast_pos.mpr hn'
  let α : ℕ → ℕ := fun i ↦
    if i = 0 then 0 else ((Finset.range n').filter fun c ↦ k - i ≤ m₀ c).card
  let β : ℕ → ℕ := fun i ↦
    if i = 0 then 0 else ((Finset.range n').filter fun c ↦ k - i ≤ m₁ c).card
  let γ : ℕ → ℕ := fun i ↦
    if i = 0 then 0 else ((Finset.range n').filter fun c ↦ k - i ≤ m₂ c).card
  have hip : ∀ r s t : ℕ, r < k → s < k → t < k → r + s + t = 2 * k - 2 →
      n' ≤ α r + β s + γ t := fun r s t hr hs ht hrst ↦ by
    by_contra hlt
    have hxy : α r + β s < n' := by omega
    have h0le := partialpr_antitone_threshold (fun c c' h1 h2 ↦ (hant c c' h1 h2).1)
      (fun c hc ↦ (hbd c hc).1) hr (by omega : α r < n') le_rfl
    have h1le := partialpr_antitone_threshold (fun c c' h1 h2 ↦ (hant c c' h1 h2).2.1)
      (fun c hc ↦ (hbd c hc).2.1) hs (by omega : β s < n') le_rfl
    have h2le := partialpr_antitone_threshold (fun c c' h1 h2 ↦ (hant c c' h1 h2).2.2)
      (fun c hc ↦ (hbd c hc).2.2) ht (by omega : n' - 1 - (α r + β s) < n')
      (by omega : γ t ≤ n' - 1 - (α r + β s))
    have hcovp := hcov (α r) (β s) hxy
    omega
  let w : AffineHyperplane ℝ (Fin 2 → ℝ) →₀ ℝ :=
    ∑ i ∈ Finset.Ico 1 k,
      (Finsupp.single (coordHyperplane (0 : Fin 2) ((k - 1 - i : ℕ) : ℝ))
          ((α i : ℝ) / (n' : ℝ)) +
        Finsupp.single (coordHyperplane (1 : Fin 2) ((k - 1 - i : ℕ) : ℝ))
          ((β i : ℝ) / (n' : ℝ)) +
        Finsupp.single (diagHyperplane Nat.zero_lt_two (i : ℝ)) ((γ i : ℝ) / (n' : ℝ)))
  have hwt_add : ∀ u v : AffineHyperplane ℝ (Fin 2 → ℝ) →₀ ℝ,
      fractionalCoverWeight (u + v) = fractionalCoverWeight u + fractionalCoverWeight v :=
    fun u v ↦ by
      simp only [fractionalCoverWeight_def]
      exact Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)
  have hcov_add : ∀ (p : Fin 2 → ℝ) (u v : AffineHyperplane ℝ (Fin 2 → ℝ) →₀ ℝ),
      ((u + v).sum fun H r ↦ if p ∈ H then r else (0 : ℝ)) =
        (u.sum fun H r ↦ if p ∈ H then r else (0 : ℝ)) +
          (v.sum fun H r ↦ if p ∈ H then r else (0 : ℝ)) := fun p u v ↦
    Finsupp.sum_add_index' (fun _ ↦ by simp) (fun _ _ _ ↦ by split_ifs <;> simp)
  have hwt_sum : ∀ (S : Finset ℕ) (f : ℕ → AffineHyperplane ℝ (Fin 2 → ℝ) →₀ ℝ),
      fractionalCoverWeight (∑ i ∈ S, f i) = ∑ i ∈ S, fractionalCoverWeight (f i) := fun S f ↦ by
    induction S using Finset.induction_on with
    | empty => simp [fractionalCoverWeight_def]
    | insert a S ha ihS => rw [Finset.sum_insert ha, hwt_add, ihS, Finset.sum_insert ha]
  have hcov_sum : ∀ (S : Finset ℕ) (p : Fin 2 → ℝ) (f : ℕ → AffineHyperplane ℝ (Fin 2 → ℝ) →₀ ℝ),
      ((∑ i ∈ S, f i).sum fun H r ↦ if p ∈ H then r else (0 : ℝ)) =
        ∑ i ∈ S, (f i).sum fun H r ↦ if p ∈ H then r else (0 : ℝ) := fun S p f ↦ by
    induction S using Finset.induction_on with
    | empty => simp
    | insert a S ha ihS => rw [Finset.sum_insert ha, hcov_add, ihS, Finset.sum_insert ha]
  have hsum_nonneg : ∀ (S : Finset ℕ) (f : ℕ → AffineHyperplane ℝ (Fin 2 → ℝ) →₀ ℝ)
      (H : AffineHyperplane ℝ (Fin 2 → ℝ)), (∀ i ∈ S, 0 ≤ f i H) → 0 ≤ (∑ i ∈ S, f i) H :=
    fun S f H h ↦ by
      induction S using Finset.induction_on with
      | empty => simp
      | insert a S ha ihS =>
        rw [Finset.sum_insert ha, Finsupp.add_apply]
        exact add_nonneg (h a (Finset.mem_insert_self _ _))
          (ihS fun i hi ↦ h i (Finset.mem_insert_of_mem hi))
  have hw_cov : IsFractionalCover k 2 w := by
    rw [isFractionalCover_iff]
    refine ⟨fun H ↦ hsum_nonneg _ _ H fun i _ ↦ ?_, fun p hp ↦ ?_⟩
    · simp only [Finsupp.add_apply, Finsupp.single_apply]; split_ifs <;> positivity
    · rcases mem_triangularGrid_iff.mp hp with ⟨x, hx, rfl⟩
      rw [Fin.sum_univ_two] at hx
      set a := x 0; set b := x 1
      set r := k - 1 - a; set s := k - 1 - b; set t := a + b
      have hsingle : ∀ (H : AffineHyperplane ℝ (Fin 2 → ℝ)) (val : ℝ),
          ((Finsupp.single H val).sum fun H' r' ↦
            if (fun i : Fin 2 ↦ (x i : ℝ)) ∈ H' then r' else (0 : ℝ)) =
          if (fun i : Fin 2 ↦ (x i : ℝ)) ∈ H then val else 0 :=
        fun H val ↦ Finsupp.sum_single_index (by simp)
      dsimp only [w]
      rw [hcov_sum]
      simp only [hcov_add, hsingle, Finset.sum_add_distrib]
      have hpart : ∀ (g : ℕ → ℕ) (u : ℕ), g 0 = 0 → u < k →
          (∑ i ∈ Finset.Ico 1 k, if u = i then (g i : ℝ) / (n' : ℝ) else 0) =
            (g u : ℝ) / (n' : ℝ) := fun g u hg0 huk ↦ by
        rcases Nat.eq_zero_or_pos u with rfl | hupos
        · rw [hg0, Nat.cast_zero, zero_div]
          exact Finset.sum_eq_zero fun i hi ↦
            ite_eq_right (by have := (Finset.mem_Ico.mp hi).1; omega)
        · rw [Finset.sum_ite_eq, ite_eq_left (Finset.mem_Ico.mpr ⟨hupos, huk⟩)]
      have hp0 : (∑ i ∈ Finset.Ico 1 k,
          if (fun j : Fin 2 ↦ (x j : ℝ)) ∈ coordHyperplane (0 : Fin 2) ((k - 1 - i : ℕ) : ℝ)
          then (α i : ℝ) / (n' : ℝ) else 0) = (α r : ℝ) / (n' : ℝ) := by
        have hc : ∀ i ∈ Finset.Ico 1 k,
            (if (fun j : Fin 2 ↦ (x j : ℝ)) ∈ coordHyperplane (0 : Fin 2) ((k - 1 - i : ℕ) : ℝ)
            then (α i : ℝ) / (n' : ℝ) else 0) =
            if r = i then (α i : ℝ) / (n' : ℝ) else 0 := fun i hi ↦ by
          have hik : i < k := (Finset.mem_Ico.mp hi).2
          have hiff : ((fun j : Fin 2 ↦ (x j : ℝ)) ∈
              coordHyperplane (0 : Fin 2) ((k - 1 - i : ℕ) : ℝ)) ↔ r = i := by
            rw [mem_coordHyperplane_iff]; simp only [Nat.cast_inj]; omega
          simp [hiff]
        rw [Finset.sum_congr rfl hc, hpart α r rfl (by omega)]
      have hp1 : (∑ i ∈ Finset.Ico 1 k,
          if (fun j : Fin 2 ↦ (x j : ℝ)) ∈ coordHyperplane (1 : Fin 2) ((k - 1 - i : ℕ) : ℝ)
          then (β i : ℝ) / (n' : ℝ) else 0) = (β s : ℝ) / (n' : ℝ) := by
        have hc : ∀ i ∈ Finset.Ico 1 k,
            (if (fun j : Fin 2 ↦ (x j : ℝ)) ∈ coordHyperplane (1 : Fin 2) ((k - 1 - i : ℕ) : ℝ)
            then (β i : ℝ) / (n' : ℝ) else 0) =
            if s = i then (β i : ℝ) / (n' : ℝ) else 0 := fun i hi ↦ by
          have hik : i < k := (Finset.mem_Ico.mp hi).2
          have hiff : ((fun j : Fin 2 ↦ (x j : ℝ)) ∈
              coordHyperplane (1 : Fin 2) ((k - 1 - i : ℕ) : ℝ)) ↔ s = i := by
            rw [mem_coordHyperplane_iff]; simp only [Nat.cast_inj]; omega
          simp [hiff]
        rw [Finset.sum_congr rfl hc, hpart β s rfl (by omega)]
      have hp2 : (∑ i ∈ Finset.Ico 1 k,
          if (fun j : Fin 2 ↦ (x j : ℝ)) ∈ diagHyperplane Nat.zero_lt_two (i : ℝ)
          then (γ i : ℝ) / (n' : ℝ) else 0) = (γ t : ℝ) / (n' : ℝ) := by
        have hc : ∀ i ∈ Finset.Ico 1 k,
            (if (fun j : Fin 2 ↦ (x j : ℝ)) ∈ diagHyperplane Nat.zero_lt_two (i : ℝ)
            then (γ i : ℝ) / (n' : ℝ) else 0) =
            if t = i then (γ i : ℝ) / (n' : ℝ) else 0 := fun i _ ↦ by
          have hiff : ((fun j : Fin 2 ↦ (x j : ℝ)) ∈
              diagHyperplane Nat.zero_lt_two (i : ℝ)) ↔ t = i := by
            rw [mem_diagHyperplane_iff, Fin.sum_univ_two]
            change (a : ℝ) + (b : ℝ) = (i : ℝ) ↔ _
            rw [show (a : ℝ) + (b : ℝ) = ((a + b : ℕ) : ℝ) by push_cast; rfl, Nat.cast_inj]
          simp [hiff]
        rw [Finset.sum_congr rfl hc, hpart γ t rfl (by omega)]
      rw [hp0, hp1, hp2, ← add_div, ← add_div, one_le_div hn'pos]
      exact_mod_cast hip r s t (by omega) (by omega) (by omega) (by omega)
  have hw_wt : fractionalCoverWeight w =
      (((∑ c ∈ Finset.range n', m₀ c) + (∑ c ∈ Finset.range n', m₁ c) +
        (∑ c ∈ Finset.range n', m₂ c) : ℕ) : ℝ) / (n' : ℝ) := by
    dsimp only [w]
    rw [hwt_sum]
    have hstep : ∀ i ∈ Finset.Ico 1 k,
        fractionalCoverWeight
          (Finsupp.single (coordHyperplane (0 : Fin 2) ((k - 1 - i : ℕ) : ℝ))
              ((α i : ℝ) / (n' : ℝ)) +
            Finsupp.single (coordHyperplane (1 : Fin 2) ((k - 1 - i : ℕ) : ℝ))
              ((β i : ℝ) / (n' : ℝ)) +
            Finsupp.single (diagHyperplane Nat.zero_lt_two (i : ℝ)) ((γ i : ℝ) / (n' : ℝ))) =
          ((α i : ℝ) + (β i : ℝ) + (γ i : ℝ)) / (n' : ℝ) := fun i _ ↦ by
      rw [hwt_add, hwt_add, fractionalCoverWeight_def, fractionalCoverWeight_def,
        fractionalCoverWeight_def, Finsupp.sum_single_index rfl,
        Finsupp.sum_single_index rfl, Finsupp.sum_single_index rfl]; ring
    rw [Finset.sum_congr rfl hstep, ← Finset.sum_div, Finset.sum_add_distrib,
      Finset.sum_add_distrib]
    have hα : ∑ i ∈ Finset.Ico 1 k, α i = ∑ c ∈ Finset.range n', m₀ c := by
      rw [Finset.sum_congr rfl fun i hi ↦
          ite_eq_right (by have := (Finset.mem_Ico.mp hi).1; omega),
        partialpr_layer_sum fun c hc ↦ (hbd c hc).1]
    have hβ : ∑ i ∈ Finset.Ico 1 k, β i = ∑ c ∈ Finset.range n', m₁ c := by
      rw [Finset.sum_congr rfl fun i hi ↦
          ite_eq_right (by have := (Finset.mem_Ico.mp hi).1; omega),
        partialpr_layer_sum fun c hc ↦ (hbd c hc).2.1]
    have hγ : ∑ i ∈ Finset.Ico 1 k, γ i = ∑ c ∈ Finset.range n', m₂ c := by
      rw [Finset.sum_congr rfl fun i hi ↦
          ite_eq_right (by have := (Finset.mem_Ico.mp hi).1; omega),
        partialpr_layer_sum fun c hc ↦ (hbd c hc).2.2]
    rw [Nat.cast_add, Nat.cast_add, ← hα, ← hβ, ← hγ, Nat.cast_sum, Nat.cast_sum, Nat.cast_sum]
  have hle := fractionalCoverNum_le hw_cov
  rwa [hw_wt, le_div_iff₀ hn'pos] at hle

private lemma partialpr_core {k : ℕ} (hk : 1 ≤ k) :
    ∀ (n : ℕ) (m₀ m₁ m₂ : ℕ → ℕ),
      (∀ c c', c ≤ c' → c' < n → m₀ c' ≤ m₀ c ∧ m₁ c' ≤ m₁ c ∧ m₂ c' ≤ m₂ c) →
      (∀ a b, a + b < n → k ≤ m₀ a + m₁ b + m₂ (n - 1 - (a + b))) →
      fractionalCoverNum k 2 * (n : ℝ) ≤
        (((∑ c ∈ Finset.range n, m₀ c) + (∑ c ∈ Finset.range n, m₁ c) +
          (∑ c ∈ Finset.range n, m₂ c) : ℕ) : ℝ) := by
  intro n
  induction n with
  | zero => intro _ _ _ _ _; simp
  | succ m ih =>
    intro m₀ m₁ m₂ hant hcov
    have hfk : fractionalCoverNum k 2 ≤ (k : ℝ) := fractionalCoverNum_two_le k
    by_cases h0 : k ≤ m₀ 0
    · have hih := ih (fun c ↦ m₀ (c + 1)) m₁ m₂
        (fun c c' hcc' hc' ↦ ⟨(hant (c + 1) (c' + 1) (by omega) (by omega)).1,
          (hant c c' hcc' (by omega)).2.1, (hant c c' hcc' (by omega)).2.2⟩)
        (fun a b hab ↦ by
          have h := hcov (a + 1) b (by omega)
          rwa [show m + 1 - 1 - (a + 1 + b) = m - 1 - (a + b) by omega] at h)
      have hcard : (∑ c ∈ Finset.range m, m₀ (c + 1)) + (∑ c ∈ Finset.range m, m₁ c) +
          (∑ c ∈ Finset.range m, m₂ c) + k ≤
          (∑ c ∈ Finset.range (m + 1), m₀ c) + (∑ c ∈ Finset.range (m + 1), m₁ c) +
          (∑ c ∈ Finset.range (m + 1), m₂ c) := by
        rw [Finset.sum_range_succ' m₀ m, Finset.sum_range_succ m₁ m, Finset.sum_range_succ m₂ m]
        omega
      have hcardR : ((((∑ c ∈ Finset.range m, m₀ (c + 1)) + (∑ c ∈ Finset.range m, m₁ c) +
          (∑ c ∈ Finset.range m, m₂ c) : ℕ) : ℝ) + (k : ℝ)) ≤
          (((∑ c ∈ Finset.range (m + 1), m₀ c) + (∑ c ∈ Finset.range (m + 1), m₁ c) +
          (∑ c ∈ Finset.range (m + 1), m₂ c) : ℕ) : ℝ) := by exact_mod_cast hcard
      rw [Nat.cast_add, Nat.cast_one]; linarith
    · by_cases h1 : k ≤ m₁ 0
      · have hih := ih m₀ (fun c ↦ m₁ (c + 1)) m₂
          (fun c c' hcc' hc' ↦ ⟨(hant c c' hcc' (by omega)).1,
            (hant (c + 1) (c' + 1) (by omega) (by omega)).2.1, (hant c c' hcc' (by omega)).2.2⟩)
          (fun a b hab ↦ by
            have h := hcov a (b + 1) (by omega)
            rwa [show m + 1 - 1 - (a + (b + 1)) = m - 1 - (a + b) by omega] at h)
        have hcard : (∑ c ∈ Finset.range m, m₀ c) + (∑ c ∈ Finset.range m, m₁ (c + 1)) +
            (∑ c ∈ Finset.range m, m₂ c) + k ≤
            (∑ c ∈ Finset.range (m + 1), m₀ c) + (∑ c ∈ Finset.range (m + 1), m₁ c) +
            (∑ c ∈ Finset.range (m + 1), m₂ c) := by
          rw [Finset.sum_range_succ m₀ m, Finset.sum_range_succ' m₁ m, Finset.sum_range_succ m₂ m]
          omega
        have hcardR : ((((∑ c ∈ Finset.range m, m₀ c) + (∑ c ∈ Finset.range m, m₁ (c + 1)) +
            (∑ c ∈ Finset.range m, m₂ c) : ℕ) : ℝ) + (k : ℝ)) ≤
            (((∑ c ∈ Finset.range (m + 1), m₀ c) + (∑ c ∈ Finset.range (m + 1), m₁ c) +
            (∑ c ∈ Finset.range (m + 1), m₂ c) : ℕ) : ℝ) := by exact_mod_cast hcard
        rw [Nat.cast_add, Nat.cast_one]; linarith
      · by_cases h2 : k ≤ m₂ 0
        · have hih := ih m₀ m₁ (fun c ↦ m₂ (c + 1))
            (fun c c' hcc' hc' ↦ ⟨(hant c c' hcc' (by omega)).1, (hant c c' hcc' (by omega)).2.1,
              (hant (c + 1) (c' + 1) (by omega) (by omega)).2.2⟩)
            (fun a b hab ↦ by
              have h := hcov a b (by omega)
              rwa [show m + 1 - 1 - (a + b) = (m - 1 - (a + b)) + 1 by omega] at h)
          have hcard : (∑ c ∈ Finset.range m, m₀ c) + (∑ c ∈ Finset.range m, m₁ c) +
              (∑ c ∈ Finset.range m, m₂ (c + 1)) + k ≤
              (∑ c ∈ Finset.range (m + 1), m₀ c) + (∑ c ∈ Finset.range (m + 1), m₁ c) +
              (∑ c ∈ Finset.range (m + 1), m₂ c) := by
            rw [Finset.sum_range_succ m₀ m, Finset.sum_range_succ m₁ m, Finset.sum_range_succ' m₂ m]
            omega
          have hcardR : ((((∑ c ∈ Finset.range m, m₀ c) + (∑ c ∈ Finset.range m, m₁ c) +
              (∑ c ∈ Finset.range m, m₂ (c + 1)) : ℕ) : ℝ) + (k : ℝ)) ≤
              (((∑ c ∈ Finset.range (m + 1), m₀ c) + (∑ c ∈ Finset.range (m + 1), m₁ c) +
              (∑ c ∈ Finset.range (m + 1), m₂ c) : ℕ) : ℝ) := by exact_mod_cast hcard
          rw [Nat.cast_add, Nat.cast_one]; linarith
        · have hbd : ∀ c < m + 1, m₀ c < k ∧ m₁ c < k ∧ m₂ c < k := fun c hc ↦
            ⟨lt_of_le_of_lt (hant 0 c (Nat.zero_le c) hc).1 (by omega),
             lt_of_le_of_lt (hant 0 c (Nat.zero_le c) hc).2.1 (by omega),
             lt_of_le_of_lt (hant 0 c (Nat.zero_le c) hc).2.2 (by omega)⟩
          by_cases hk1 : k = 1
          · subst hk1
            have hcov0 := hcov 0 0 (by omega)
            simp only [Nat.add_sub_cancel, add_zero, Nat.sub_zero] at hcov0
            have h0lt := (hbd 0 (by omega)).1
            have h1lt := (hbd 0 (by omega)).2.1
            have h2lt := (hbd m (by omega)).2.2
            omega
          · exact partialpr_lp_bound (by omega) (by omega) hant hbd hcov

/-- Theorem `partialpr` (`arXiv:2307.13257v1` line 537): every monotone standard $k$-cover `C` of
$T_2(n)$ ($k \ge 1$) has cardinality at least $f^*(k, 2) n$. -/
theorem thm_partialpr {n k : ℕ} (hk : 1 ≤ k)
    {C : Multiset (AffineHyperplane ℝ (Fin 2 → ℝ))} (hC : IsMonotoneStdCover n k C) :
    fractionalCoverNum k 2 * (n : ℝ) ≤ (C.card : ℝ) := by
  classical
  obtain ⟨hstd, hmono⟩ := isMonotoneStdCover_iff.mp hC
  obtain ⟨hcard, hcov⟩ := stdKCover_two_repr hstd
  rw [hcard]
  refine partialpr_core hk n
    (fun c ↦ C.count (coordHyperplane (0 : Fin 2) (c : ℝ)))
    (fun c ↦ C.count (coordHyperplane (1 : Fin 2) (c : ℝ)))
    (fun c ↦ C.count (diagHyperplane Nat.zero_lt_two ((n - 1 - c : ℕ) : ℝ)))
    (fun c c' hcc' hc' ↦ ⟨?_, ?_, ?_⟩) (fun a b hab ↦ ?_)
  · convert hmono _ _ (isStandardHyperplane_iff.mpr (Or.inl ⟨0, c', hc', rfl⟩))
      (isStandardHyperplane_iff.mpr (Or.inl ⟨0, c, by omega, rfl⟩))
      ((parallel_coordHyperplane_iff).mpr rfl)
      (by rw [ncard_inter_coordHyperplane_two 0 hc', ncard_inter_coordHyperplane_two 0 (by omega)]
          omega)
  · convert hmono _ _ (isStandardHyperplane_iff.mpr (Or.inl ⟨1, c', hc', rfl⟩))
      (isStandardHyperplane_iff.mpr (Or.inl ⟨1, c, by omega, rfl⟩))
      ((parallel_coordHyperplane_iff).mpr rfl)
      (by rw [ncard_inter_coordHyperplane_two 1 hc', ncard_inter_coordHyperplane_two 1 (by omega)]
          omega)
  · convert hmono _ _ (isStandardHyperplane_iff.mpr (Or.inr ⟨Nat.zero_lt_two, c', hc', rfl⟩))
      (isStandardHyperplane_iff.mpr (Or.inr ⟨Nat.zero_lt_two, c, by omega, rfl⟩))
      (parallel_diagHyperplane _ _ _)
      (by rw [ncard_inter_diagHyperplane_two hc', ncard_inter_diagHyperplane_two (by omega)]
          omega)
  · exact hcov a b hab

end

end Papers.arxiv_2307_13257
