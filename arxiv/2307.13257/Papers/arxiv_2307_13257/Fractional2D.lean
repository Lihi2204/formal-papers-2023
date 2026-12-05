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

public import Papers.arxiv_2307_13257.Fractional2D1

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Cast.Order.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# 2D Fractional Covering Theorems of `arXiv:2307.13257v1`

Exact values and asymptotic bounds for the 2D fractional covering number $f^*(n, 2)$ of the
triangular grid $T_2(n)$ from Section 2.1 of `arXiv:2307.13257v1`.

## Main declarations

- `thm_1mod3`: Theorem `1mod3` (`arXiv:2307.13257v1` line 112), $f^*(3j + 1, 2) = 2j + 1$.
- `thm_20mod3_a`: Theorem `20mod3`(a) (`arXiv:2307.13257v1` line 194),
  $f^*(3j + 2, 2) = 2j + 1 + \frac{2j + 1}{3j + 2}$.
- `thm_20mod3_b`: Theorem `20mod3`(b) (`arXiv:2307.13257v1` line 195),
  $f^*(3j + 3, 2) = 2j + 2 + \frac{j + 1}{3j + 4}$.
- `fractionalCoverNum_two_le`: $f^*(k, 2) \le k$ (used in Theorem `partialpr`, line 565).
- `fractionalCoverNum_two_bounds`: $f^*(n, 2) = \frac{2n}{3} + O(1)$ (line 371).

## Source correspondence

- `arXiv:2307.13257v1` Section 2.1 (`fractional`, lines 112–363), Section 2.2 (line 371),
  and Theorem `partialpr` (line 565).

## Formalization Notes

- On line 212 of `main.tex`, the three points of the triangle $Y$
  for $T_2(3j + 2)$ are printed as $(j, j), (j + 1, j), (j + 1, j)$ (repeating $(j + 1, j)$ instead
  of $(j, j + 1)$); the correct third point $(j, j + 1)$ is drawn in Figure 2 and used throughout
  the proof and formalization.
-/

namespace Papers.arxiv_2307_13257

open HyperplaneArrangement
open scoped BigOperators

public section

private lemma min_max_symm_xy (x y z : ℕ) :
    min y (min x z) = min x (min y z) ∧ max y (max x z) = max x (max y z) := by omega

private lemma min_max_symm_xz (x y z : ℕ) :
    min z (min y x) = min x (min y z) ∧ max z (max y x) = max x (max y z) := by omega

private lemma sum_Ico_eq_const (a b : ℕ) (f : ℕ → ℝ) (c : ℝ)
    (h : ∀ y ∈ Finset.Ico a b, f y = c) :
    ∑ y ∈ Finset.Ico a b, f y = ((b - a : ℕ) : ℝ) * c := by
  rw [Finset.sum_congr rfl h, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]

private lemma sum_range_eq_const (n : ℕ) (f : ℕ → ℝ) (c : ℝ)
    (h : ∀ y ∈ Finset.range n, f y = c) : ∑ y ∈ Finset.range n, f y = (n : ℝ) * c := by
  rw [Finset.sum_congr rfl h, Finset.sum_const, Finset.card_range, nsmul_eq_mul]

/-! ### 1. Theorem `1mod3`: $f^*(3j + 1, 2) = 2j + 1$ -/

private def hexRadius (j x y z : ℕ) : ℕ :=
  max (j - min x (min y z)) (max x (max y z) - j)

private noncomputable def mass1mod3 (j x y z : ℕ) : ℝ :=
  if j < hexRadius j x y z then 0 else (hexRadius j x y z : ℝ) / ((j : ℝ) * ((j : ℝ) + 1))

private lemma vert_sum_mass1mod3_num {j k : ℕ} (hk : k ≤ 2 * j) :
    ∑ y ∈ Finset.range (3 * j + 1 - k),
      (if j < hexRadius j k y (3 * j - k - y) then (0 : ℝ)
        else (hexRadius j k y (3 * j - k - y) : ℝ)) = (j : ℝ) * ((j : ℝ) + 1) := by
  by_cases hkj : j ≤ k
  · set s := k - j
    rw [show 3 * j + 1 - k = 2 * j - s + 1 by omega,
      sum_range_split_three (j - s) (j + 1) (2 * j - s + 1) (by omega) (by omega),
      sum_Ico_bij_rev (a := 0) (b := j - s) (C := j) _ (fun i : ℕ ↦ (i : ℝ))
        (by omega) (by omega) fun y hy ↦ by
          simp only [Finset.mem_Ico] at hy
          rw [show hexRadius j k y (3 * j - k - y) = j - y by unfold hexRadius; omega,
            ite_eq_right (by omega)],
      sum_Ico_bij_shift (a := j + 1) (b := 2 * j - s + 1) (p := s) (q := j) _
        (fun i : ℕ ↦ (i : ℝ)) (by omega) (by omega) fun y hy ↦ by
          simp only [Finset.mem_Ico] at hy
          rw [show hexRadius j k y (3 * j - k - y) = y + s - j by unfold hexRadius; omega,
            ite_eq_right (by omega)],
      sum_Ico_eq_const (j - s) (j + 1) _ (s : ℝ) fun y hy ↦ by
        simp only [Finset.mem_Ico] at hy
        rw [show hexRadius j k y (3 * j - k - y) = s by unfold hexRadius; omega,
          ite_eq_right (by omega)],
      show j + 1 - (j - s) = s + 1 by omega, show j + 1 - 0 = j + 1 by omega,
      show j + 1 + s - j = s + 1 by omega, show 2 * j - s + 1 + s - j = j + 1 by omega]
    have hlin := two_mul_sum_Ico_linear (s + 1) (j + 1) (by omega) 1 0
    simp only [one_mul, add_zero, Nat.cast_add, Nat.cast_one] at hlin ⊢; linarith
  · set s := j - k
    have hu : Finset.range (2 * j + s + 1) =
        Finset.Ico 0 s ∪ Finset.Ico s j ∪ Finset.Ico j (j + s + 1) ∪
          Finset.Ico (j + s + 1) (2 * j + 1) ∪ Finset.Ico (2 * j + 1) (2 * j + s + 1) := by
      ext y; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
    rw [show 3 * j + 1 - k = 2 * j + s + 1 by omega, hu]
    repeat' rw [Finset.sum_union (Finset.disjoint_left.mpr fun y h1 h2 ↦ by
      simp only [Finset.mem_union, Finset.mem_Ico] at h1 h2; omega)]
    rw [Finset.sum_eq_zero fun y hy ↦
          ite_eq_left (by simp only [Finset.mem_Ico] at hy; unfold hexRadius; omega),
      Finset.sum_eq_zero (s := Finset.Ico (2 * j + 1) (2 * j + s + 1)) fun y hy ↦
          ite_eq_left (by simp only [Finset.mem_Ico] at hy; unfold hexRadius; omega),
      sum_Ico_bij_rev (a := s) (b := j) (C := j + s) _ (fun i : ℕ ↦ (i : ℝ))
        (by omega) (by omega) fun y hy ↦ by
          simp only [Finset.mem_Ico] at hy
          rw [show hexRadius j k y (3 * j - k - y) = j + s - y by unfold hexRadius; omega,
            ite_eq_right (by omega)],
      sum_Ico_bij_shift (a := j + s + 1) (b := 2 * j + 1) (p := 0) (q := j) _
        (fun i : ℕ ↦ (i : ℝ)) (by omega) (by omega) fun y hy ↦ by
          simp only [Finset.mem_Ico] at hy
          rw [show hexRadius j k y (3 * j - k - y) = y + 0 - j by unfold hexRadius; omega,
            ite_eq_right (by omega)],
      sum_Ico_eq_const j (j + s + 1) _ (s : ℝ) fun y hy ↦ by
        simp only [Finset.mem_Ico] at hy
        rw [show hexRadius j k y (3 * j - k - y) = s by unfold hexRadius; omega,
          ite_eq_right (by omega)],
      show j + s + 1 - j = s + 1 by omega, show j + s + 1 - s = j + 1 by omega,
      show 2 * j + 1 + 0 - j = j + 1 by omega]
    have hlin := two_mul_sum_Ico_linear (s + 1) (j + 1) (by omega) 1 0
    simp only [one_mul, add_zero, Nat.cast_add, Nat.cast_one] at hlin ⊢; linarith

private lemma card_hex_inter_nonStd_le_two {j i : ℕ} {a b c : ℝ}
    (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b) (S : Finset (ℕ × ℕ))
    (hS : ∀ p ∈ S, p.1 + p.2 ≤ 3 * j ∧ a * (p.1 : ℝ) + b * (p.2 : ℝ) = c ∧
      hexRadius j p.1 p.2 (3 * j - p.1 - p.2) = i) : S.card ≤ 2 := by
  by_contra hgt
  obtain ⟨q₁, hq₁, q₂, hq₂, q₃, hq₃, hq13, t, ht0, ht1, hx, hy, hz⟩ :=
    exists_strict_convex_triple (n := 3 * j + 1) ha hb hab S (by omega) fun p hp ↦ (hS p hp).2.1
  have h1 := hS q₁ hq₁; have h2 := hS q₂ hq₂; have h3 := hS q₃ hq₃
  have hcast : ∀ q : ℕ × ℕ, q.1 + q.2 ≤ 3 * j →
      ((3 * j + 1 - 1 : ℕ) : ℝ) - (q.1 : ℝ) - (q.2 : ℝ) = ((3 * j - q.1 - q.2 : ℕ) : ℝ) :=
    fun q hq ↦ by
      simp only [Nat.add_sub_cancel]; rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
  have hnat_ext : ∀ u₁ u₂ u₃ : ℕ, (u₂ : ℝ) = (1 - t) * (u₁ : ℝ) + t * (u₃ : ℝ) →
      (j - u₁ ≤ i ∧ u₁ - j ≤ i) → (j - u₃ ≤ i ∧ u₃ - j ≤ i) →
      (u₂ + i = j ∨ u₂ = j + i) → u₁ = u₃ := fun u₁ u₂ u₃ hconv b1 b3 hatt ↦ by
    have hbd : ∀ u : ℕ, j - u ≤ i → u - j ≤ i →
        (j : ℝ) - (i : ℝ) ≤ (u : ℝ) ∧ (u : ℝ) ≤ (j : ℝ) + (i : ℝ) := fun u _ _ ↦
      ⟨by have : (j : ℝ) ≤ (u : ℝ) + (i : ℝ) := by exact_mod_cast (by omega : j ≤ u + i)
          linarith, by exact_mod_cast (by omega : u ≤ j + i)⟩
    exact Nat.cast_injective <| eq_of_convex_extremal ht0 ht1 hconv
      (hbd u₁ b1.1 b1.2) (hbd u₃ b3.1 b3.2)
      (hatt.imp (fun h ↦ by have : (u₂ : ℝ) + (i : ℝ) = (j : ℝ) := by exact_mod_cast h
                            linarith) (fun h ↦ by exact_mod_cast h))
  have hrb : ∀ x y z : ℕ, hexRadius j x y z = i →
      (j - x ≤ i ∧ x - j ≤ i) ∧ (j - y ≤ i ∧ y - j ≤ i) ∧ (j - z ≤ i ∧ z - j ≤ i) :=
    fun x y z h ↦ by unfold hexRadius at h; omega
  have b1 := hrb _ _ _ h1.2.2; have b3 := hrb _ _ _ h3.2.2
  rw [hcast q₂ h2.1, hcast q₁ h1.1, hcast q₃ h3.1] at hz
  have hcases : (q₂.1 + i = j ∨ q₂.1 = j + i) ∨ (q₂.2 + i = j ∨ q₂.2 = j + i) ∨
      ((3 * j - q₂.1 - q₂.2) + i = j ∨ 3 * j - q₂.1 - q₂.2 = j + i) := by
    have := h2.2.2; unfold hexRadius at this; omega
  have hinj := nonStd_coord_inj ha hb hab h1.2.1 h3.2.1
  rcases hcases with h | h | h
  · exact hq13 (hinj.1 (hnat_ext _ _ _ hx b1.1 b3.1 h))
  · exact hq13 (hinj.2.1 (hnat_ext _ _ _ hy b1.2.1 b3.2.1 h))
  · exact hq13 (hinj.2.2 (by have := hnat_ext _ _ _ hz b1.2.2 b3.2.2 h; omega))

/-- Theorem `1mod3` (`arXiv:2307.13257v1` line 112): $f^*(3j + 1, 2) = 2j + 1$ for all $j \ge 0$. -/
theorem thm_1mod3 (j : ℕ) : fractionalCoverNum (3 * j + 1) 2 = 2 * (j : ℝ) + 1 := by
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · apply le_antisymm
    · have h := fractionalCoverNum_le_symStdCover (n := 1) (M := 1) (D := 3)
        (by omega) (by norm_num) (by norm_num)
      norm_num at h ⊢; exact h
    · have h := le_fractionalCoverNum_of_mass (n := 1) (by omega : 0 < 2) (fun _ ↦ 1)
        (fun _ _ ↦ by norm_num)
        (fun H ↦ by rw [triangularGrid_one, Finset.sum_singleton]; split_ifs <;> norm_num)
      simpa [triangularGrid_one] using h
  · have hDpos : (0 : ℝ) < (j : ℝ) * ((j : ℝ) + 1) := by positivity
    apply le_antisymm
    · refine (fractionalCoverNum_le_symStdCover (n := 3 * j + 1) (M := 2 * j) (D := 3 * (j : ℝ))
        (by omega) (by positivity) (by push_cast; ring)).trans_eq ?_
      have hjne : (j : ℝ) ≠ 0 := by positivity
      push_cast; field_simp
    · have hvert : ∀ k < 3 * j + 1,
          ∑ y ∈ Finset.range (3 * j + 1 - k), mass1mod3 j k y (3 * j + 1 - 1 - k - y) =
            if k ≤ 2 * j then 1 else 0 := fun k hk ↦ by
        simp only [Nat.add_sub_cancel, mass1mod3]
        by_cases hk2 : k ≤ 2 * j
        · rw [ite_eq_left hk2, show (∑ y ∈ Finset.range (3 * j + 1 - k),
              if j < hexRadius j k y (3 * j - k - y) then (0 : ℝ)
              else (hexRadius j k y (3 * j - k - y) : ℝ) / ((j : ℝ) * ((j : ℝ) + 1))) =
              (∑ y ∈ Finset.range (3 * j + 1 - k),
                if j < hexRadius j k y (3 * j - k - y) then (0 : ℝ)
                else (hexRadius j k y (3 * j - k - y) : ℝ)) / ((j : ℝ) * ((j : ℝ) + 1)) by
              rw [Finset.sum_div]; exact Finset.sum_congr rfl fun y _ ↦ by split_ifs <;> simp,
            vert_sum_mass1mod3_num hk2, div_self hDpos.ne']
        · rw [ite_eq_right hk2]
          exact Finset.sum_eq_zero fun y _ ↦ ite_eq_left (by unfold hexRadius; omega)
      have hnonStd : ∀ a b c : ℝ, a ≠ 0 → b ≠ 0 → a ≠ b →
          ∑ x ∈ Finset.range (3 * j + 1), ∑ y ∈ Finset.range (3 * j + 1 - x),
            (if a * (x : ℝ) + b * (y : ℝ) = c then
              mass1mod3 j x y (3 * j + 1 - 1 - x - y) else 0) ≤ 1 := by
        intro a b c ha hb hab
        rw [sum_grid_nonStd_eq_filter (mass1mod3 j)
          (fun p ↦ 1 ≤ hexRadius j p.1 p.2 (3 * j - p.1 - p.2) ∧
            hexRadius j p.1 p.2 (3 * j - p.1 - p.2) ≤ j)
          (fun x y hxy _ hne ↦ by
            simp only [Nat.add_sub_cancel, mass1mod3] at hne
            have hle : hexRadius j x y (3 * j - x - y) ≤ j := by
              by_contra hn; simp [Nat.lt_of_not_le hn] at hne
            have hpos : 1 ≤ hexRadius j x y (3 * j - x - y) := by
              by_contra hn; have h0 : hexRadius j x y (3 * j - x - y) = 0 := by omega
              simp [h0] at hne
            exact ⟨hpos, hle⟩)]
        set P := (Finset.range (3 * j + 1) ×ˢ Finset.range (3 * j + 1)).filter
          fun p ↦ p.1 + p.2 < 3 * j + 1 ∧ a * (p.1 : ℝ) + b * (p.2 : ℝ) = c ∧
            1 ≤ hexRadius j p.1 p.2 (3 * j - p.1 - p.2) ∧
            hexRadius j p.1 p.2 (3 * j - p.1 - p.2) ≤ j
        rw [← Finset.sum_fiberwise_of_maps_to
            (g := fun p : ℕ × ℕ ↦ hexRadius j p.1 p.2 (3 * j - p.1 - p.2))
            (t := Finset.Ico 1 (j + 1)) (fun p hp ↦ by
              simp only [P, Finset.mem_filter] at hp
              exact Finset.mem_Ico.mpr ⟨hp.2.2.2.1, by omega⟩)]
        calc
          ∑ i ∈ Finset.Ico 1 (j + 1),
              ∑ p ∈ P.filter (fun p ↦ hexRadius j p.1 p.2 (3 * j - p.1 - p.2) = i),
                mass1mod3 j p.1 p.2 (3 * j + 1 - 1 - p.1 - p.2)
              ≤ ∑ i ∈ Finset.Ico 1 (j + 1), 2 * ((i : ℝ) / ((j : ℝ) * ((j : ℝ) + 1))) := by
                refine Finset.sum_le_sum fun i hi ↦ ?_
                have hi' := Finset.mem_Ico.mp hi
                have hconst : ∑ p ∈ P.filter (fun p ↦ hexRadius j p.1 p.2 (3 * j - p.1 - p.2) = i),
                    mass1mod3 j p.1 p.2 (3 * j + 1 - 1 - p.1 - p.2) =
                    ((P.filter (fun p ↦ hexRadius j p.1 p.2 (3 * j - p.1 - p.2) = i)).card : ℝ) *
                      ((i : ℝ) / ((j : ℝ) * ((j : ℝ) + 1))) := by
                  rw [Finset.sum_congr rfl fun p hp ↦ by
                        simp only [P, Finset.mem_filter] at hp
                        simp only [Nat.add_sub_cancel, mass1mod3, hp.2]
                        rw [ite_eq_right (by omega)], Finset.sum_const, nsmul_eq_mul]
                rw [hconst]
                have hc : (P.filter (fun p ↦ hexRadius j p.1 p.2 (3 * j - p.1 - p.2) = i)).card ≤
                    2 := card_hex_inter_nonStd_le_two ha hb hab _ fun p hp ↦ by
                      simp only [P, Finset.mem_filter] at hp; exact ⟨by omega, hp.1.2.2.1, hp.2⟩
                exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (by positivity)
          _ = (2 * ∑ i ∈ Finset.Ico 1 (j + 1), (1 * (i : ℝ) + 0)) / ((j : ℝ) * ((j : ℝ) + 1)) := by
                rw [Finset.mul_sum, Finset.sum_div]; exact Finset.sum_congr rfl fun i _ ↦ by ring
          _ = 1 := by
                rw [two_mul_sum_Ico_linear 1 (j + 1) (by omega) 1 0]
                have hne : (j : ℝ) * ((j : ℝ) + 1) ≠ 0 := hDpos.ne'
                push_cast; field_simp; ring
      have hlow := le_fractionalCoverNum_of_symmBaryMass (n := 3 * j + 1) (by omega) (mass1mod3 j)
        (fun x y z _ ↦ by unfold mass1mod3; split_ifs <;> positivity)
        (fun x y z ↦ by simp [mass1mod3, hexRadius, min_max_symm_xy])
        (fun x y z ↦ by simp [mass1mod3, hexRadius, min_max_symm_xz])
        (fun k hk ↦ by rw [hvert k hk]; split_ifs <;> norm_num) hnonStd
      have htot : ∑ k ∈ Finset.range (3 * j + 1),
          ∑ y ∈ Finset.range (3 * j + 1 - k), mass1mod3 j k y (3 * j + 1 - 1 - k - y) =
          2 * (j : ℝ) + 1 := by
        rw [Finset.sum_congr rfl fun k hk ↦ hvert k (Finset.mem_range.mp hk), Finset.sum_ite,
          Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one,
          show (Finset.range (3 * j + 1)).filter (fun k ↦ k ≤ 2 * j) = Finset.range (2 * j + 1) by
            ext k; simp only [Finset.mem_filter, Finset.mem_range]; omega, Finset.card_range]
        push_cast; ring
      rwa [htot] at hlow

/-! ### 2. Theorem `20mod3`(a): $f^*(3j + 2, 2) = 2j + 1 + \frac{2j + 1}{3j + 2}$ -/

private def num2mod3 (j x y z : ℕ) : ℝ :=
  if 2 * j + 1 < max x (max y z) then 0
  else if max x (max y z) = 2 * j + 1 then 2 * (j : ℝ) + 1
  else if max x (max y z) ≤ j + (j - min x (min y z)) then 3 * ((j - min x (min y z) : ℕ) : ℝ) + 1
  else 3 * ((max x (max y z) - (j + 1) : ℕ) : ℝ) + 2

private noncomputable def mass2mod3 (j x y z : ℕ) : ℝ :=
  num2mod3 j x y z / (((j : ℝ) + 1) * (3 * (j : ℝ) + 2))

private lemma vert_sum_num2mod3 {j k : ℕ} (hk : k ≤ 2 * j) :
    ∑ y ∈ Finset.range (3 * j + 2 - k), num2mod3 j k y (3 * j + 1 - k - y) =
      ((j : ℝ) + 1) * (3 * (j : ℝ) + 2) := by
  by_cases hkj : j + 1 ≤ k
  · set s := k - (j + 1)
    rw [show 3 * j + 2 - k = 2 * j - s + 1 by omega,
      sum_range_split_three (j - s) (j + 1) (2 * j - s + 1) (by omega) (by omega),
      sum_Ico_bij_rev (a := 0) (b := j - s) (C := j) _ (fun i : ℕ ↦ 3 * (i : ℝ) + 1)
        (by omega) (by omega) fun y hy ↦ by
          simp only [Finset.mem_Ico] at hy; unfold num2mod3
          have hu : min k (min y (3 * j + 1 - k - y)) = y := by omega
          simp only [hu, show ¬ (2 * j + 1 < max k (max y (3 * j + 1 - k - y))) by omega,
            show max k (max y (3 * j + 1 - k - y)) ≠ 2 * j + 1 by omega,
            show max k (max y (3 * j + 1 - k - y)) ≤ j + (j - y) by omega, ↓reduceIte],
      sum_Ico_bij_shift (a := j + 1) (b := 2 * j - s + 1) (p := s) (q := j) _
        (fun i : ℕ ↦ 3 * (i : ℝ) + 1) (by omega) (by omega) fun y hy ↦ by
          simp only [Finset.mem_Ico] at hy; unfold num2mod3
          have hu : min k (min y (3 * j + 1 - k - y)) = 3 * j + 1 - k - y := by omega
          have ha : j - (3 * j + 1 - k - y) = y + s - j := by omega
          simp only [hu, ha, show ¬ (2 * j + 1 < max k (max y (3 * j + 1 - k - y))) by omega,
            show max k (max y (3 * j + 1 - k - y)) ≠ 2 * j + 1 by omega,
            show max k (max y (3 * j + 1 - k - y)) ≤ j + (y + s - j) by omega, ↓reduceIte],
      sum_Ico_eq_const (j - s) (j + 1) _ (3 * (s : ℝ) + 2) fun y hy ↦ by
        simp only [Finset.mem_Ico] at hy; unfold num2mod3
        have hv : max k (max y (3 * j + 1 - k - y)) = j + 1 + s := by omega
        simp only [hv, show ¬ (2 * j + 1 < j + 1 + s) by omega,
          show j + 1 + s ≠ 2 * j + 1 by omega,
          show ¬ (j + 1 + s ≤ j + (j - min k (min y (3 * j + 1 - k - y)))) by omega,
          show j + 1 + s - (j + 1) = s by omega, ↓reduceIte],
      show j + 1 - (j - s) = s + 1 by omega, show j + 1 - 0 = j + 1 by omega,
      show j + 1 + s - j = s + 1 by omega, show 2 * j - s + 1 + s - j = j + 1 by omega]
    have hsum := two_mul_sum_Ico_linear (s + 1) (j + 1) (by omega) 3 1
    push_cast at hsum ⊢; linarith
  · set s := j - k
    rw [show 3 * j + 2 - k = 2 * j + s + 2 by omega,
      sum_range_split_seven s (j + 1) (j + s + 1) (2 * j + 1) (2 * j + s + 2)
        (by omega) (by omega) (by omega) (by omega),
      Finset.sum_eq_zero (s := Finset.Ico 0 s) fun y hy ↦ by
        simp only [Finset.mem_Ico] at hy; unfold num2mod3; rw [ite_eq_left (by omega)],
      Finset.sum_eq_zero (s := Finset.Ico (2 * j + 2) (2 * j + s + 2)) fun y hy ↦ by
        simp only [Finset.mem_Ico] at hy; unfold num2mod3; rw [ite_eq_left (by omega)],
      show num2mod3 j k s (3 * j + 1 - k - s) = 2 * (j : ℝ) + 1 by
        unfold num2mod3; simp [show max k (max s (3 * j + 1 - k - s)) = 2 * j + 1 by omega],
      show num2mod3 j k (2 * j + 1) (3 * j + 1 - k - (2 * j + 1)) = 2 * (j : ℝ) + 1 by
        unfold num2mod3
        simp [show max k (max (2 * j + 1) (3 * j + 1 - k - (2 * j + 1))) = 2 * j + 1 by omega],
      sum_Ico_bij_rev (a := s + 1) (b := j + 1) (C := j + s) _ (fun i : ℕ ↦ 3 * (i : ℝ) + 2)
        (by omega) (by omega) fun y hy ↦ by
          simp only [Finset.mem_Ico] at hy; unfold num2mod3
          have hv : max k (max y (3 * j + 1 - k - y)) = 3 * j + 1 - k - y := by omega
          simp only [hv, show ¬ (2 * j + 1 < 3 * j + 1 - k - y) by omega,
            show 3 * j + 1 - k - y ≠ 2 * j + 1 by omega,
            show ¬ (3 * j + 1 - k - y ≤ j + (j - min k (min y (3 * j + 1 - k - y)))) by omega,
            show 3 * j + 1 - k - y - (j + 1) = j + s - y by omega, ↓reduceIte],
      sum_Ico_bij_shift (a := j + s + 1) (b := 2 * j + 1) (p := 0) (q := j + 1) _
        (fun i : ℕ ↦ 3 * (i : ℝ) + 2) (by omega) (by omega) fun y hy ↦ by
          simp only [Finset.mem_Ico] at hy; unfold num2mod3
          have hv : max k (max y (3 * j + 1 - k - y)) = y := by omega
          simp only [hv, show ¬ (2 * j + 1 < y) by omega, show y ≠ 2 * j + 1 by omega,
            show ¬ (y ≤ j + (j - min k (min y (3 * j + 1 - k - y)))) by omega, Nat.add_zero,
            ↓reduceIte],
      sum_Ico_eq_const (j + 1) (j + s + 1) _ (3 * (s : ℝ) + 1) fun y hy ↦ by
        simp only [Finset.mem_Ico] at hy; unfold num2mod3
        have hu : min k (min y (3 * j + 1 - k - y)) = k := by omega
        simp only [hu, show j - k = s from rfl,
          show ¬ (2 * j + 1 < max k (max y (3 * j + 1 - k - y))) by omega,
          show max k (max y (3 * j + 1 - k - y)) ≠ 2 * j + 1 by omega,
          show max k (max y (3 * j + 1 - k - y)) ≤ j + s by omega, ↓reduceIte],
      show j + s + 1 - (j + 1) = s by omega, show j + s + 1 - (s + 1) = j by omega,
      show 2 * j + 1 + 0 - (j + 1) = j by omega]
    have hsum := two_mul_sum_Ico_linear s j (by omega) 3 2
    linarith

private lemma num2mod3_bounds {j x y z : ℕ} (hj : 1 ≤ j) :
    num2mod3 j x y z ≤ 3 * (j : ℝ) + 1 ∧
      (2 ≤ j → 0 < x → 0 < y → 0 < z → num2mod3 j x y z ≤ 3 * (j : ℝ) - 1) := by
  have hcast_le : ∀ m : ℕ, m ≤ j - 1 → (m : ℝ) ≤ (j : ℝ) - 1 := fun m hm ↦ by
    have := Nat.cast_le (α := ℝ).mpr hm; rwa [Nat.cast_sub hj, Nat.cast_one] at this
  refine ⟨?_, fun hj2 hx hy hz ↦ ?_⟩
  · unfold num2mod3; split_ifs with h1 h2 h3
    · positivity
    · linarith
    · have : ((j - min x (min y z) : ℕ) : ℝ) ≤ (j : ℝ) := by exact_mod_cast Nat.sub_le j _
      linarith
    · linarith [hcast_le (max x (max y z) - (j + 1)) (by omega)]
  · unfold num2mod3; have hjr : (2 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj2
    split_ifs with h1 h2 h3
    · linarith
    · linarith
    · linarith [hcast_le (j - min x (min y z)) (by omega)]
    · linarith [hcast_le (max x (max y z) - (j + 1)) (by omega)]

/-- Theorem `20mod3`(a) (`arXiv:2307.13257v1` line 194):
$f^*(3j + 2, 2) = 2j + 1 + \frac{2j + 1}{3j + 2}$ for all $j \ge 0$. -/
theorem thm_20mod3_a (j : ℕ) :
    fractionalCoverNum (3 * j + 2) 2 =
      2 * (j : ℝ) + 1 + (2 * (j : ℝ) + 1) / (3 * (j : ℝ) + 2) := by
  have hDpos : (0 : ℝ) < ((j : ℝ) + 1) * (3 * (j : ℝ) + 2) := by positivity
  apply le_antisymm
  · refine (fractionalCoverNum_le_symStdCover (n := 3 * j + 2) (M := 2 * j + 1)
      (D := 3 * (j : ℝ) + 2) (by omega) (by positivity) (by push_cast; ring)).trans_eq ?_
    have hne : 3 * (j : ℝ) + 2 ≠ 0 := by positivity
    push_cast; field_simp; ring
  · have hvert : ∀ k < 3 * j + 2,
        ∑ y ∈ Finset.range (3 * j + 2 - k), mass2mod3 j k y (3 * j + 2 - 1 - k - y) =
          if k ≤ 2 * j then 1
          else if k = 2 * j + 1 then (2 * (j : ℝ) + 1) / (3 * (j : ℝ) + 2)
          else 0 := fun k hk ↦ by
      have hsub : 3 * j + 2 - 1 - k = 3 * j + 1 - k := by omega
      simp only [hsub, mass2mod3, ← Finset.sum_div]
      split_ifs with h1 h2
      · rw [vert_sum_num2mod3 h1, div_self hDpos.ne']
      · subst h2
        rw [show 3 * j + 2 - (2 * j + 1) = j + 1 by omega,
          sum_range_eq_const (j + 1) _ (2 * (j : ℝ) + 1) fun y hy ↦ by
            have hyj : y ≤ j := by simp only [Finset.mem_range] at hy; omega
            unfold num2mod3
            have hv : max (2 * j + 1) (max y (3 * j + 1 - (2 * j + 1) - y)) = 2 * j + 1 := by omega
            rw [hv, ite_eq_right (by omega), ite_eq_left rfl]]
        push_cast
        have hj1 : (j : ℝ) + 1 ≠ 0 := by positivity
        have hj2 : 3 * (j : ℝ) + 2 ≠ 0 := by positivity
        field_simp
      · rw [Finset.sum_eq_zero fun y _ ↦ by unfold num2mod3; rw [ite_eq_left (by omega)], zero_div]
    have hnonStd : ∀ a b c : ℝ, a ≠ 0 → b ≠ 0 → a ≠ b →
        ∑ x ∈ Finset.range (3 * j + 2), ∑ y ∈ Finset.range (3 * j + 2 - x),
          (if a * (x : ℝ) + b * (y : ℝ) = c then
            mass2mod3 j x y (3 * j + 2 - 1 - x - y) else 0) ≤ 1 := by
      rcases Nat.eq_zero_or_pos j with rfl | hj1
      · intro a b c ha _ _
        have hval : ∑ x ∈ Finset.range 2, ∑ y ∈ Finset.range (2 - x),
            (if a * (x : ℝ) + b * (y : ℝ) = c then mass2mod3 0 x y (1 - x - y) else 0) =
            (if (0 : ℝ) = c then (1 / 2 : ℝ) else 0) +
            (if b = c then (1 / 2 : ℝ) else 0) + (if a = c then (1 / 2 : ℝ) else 0) := by
          simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.sub_zero, Nat.sub_self,
            Nat.cast_zero, Nat.cast_one, mul_zero, mul_one, zero_add, add_zero, mass2mod3,
            num2mod3]
          norm_num
        rw [hval]; split_ifs <;> norm_num; exact ha (by linarith)
      · refine nonStd_line_sum_le_one_of_box (n := 3 * j + 2) (B := 2 * j + 1) (mass2mod3 j)
          (fun x y z ↦ by simp [mass2mod3, num2mod3, min_max_symm_xz]) ?_
        intro a b c ha hb hab hgt
        rw [sum_grid_nonStd_eq_filter (mass2mod3 j)
          (fun p ↦ p.1 ≤ 2 * j + 1 ∧ p.2 ≤ 2 * j + 1 ∧ 3 * j + 1 - p.1 - p.2 ≤ 2 * j + 1)
          (fun x y hxy _ hne ↦ by
            have hvle : max x (max y (3 * j + 1 - x - y)) ≤ 2 * j + 1 := by
              by_contra hn; simp [mass2mod3, num2mod3, Nat.lt_of_not_le hn] at hne
            omega)] at hgt
        set S := (Finset.range (3 * j + 2) ×ˢ Finset.range (3 * j + 2)).filter
          fun p ↦ p.1 + p.2 < 3 * j + 2 ∧ a * (p.1 : ℝ) + b * (p.2 : ℝ) = c ∧
            p.1 ≤ 2 * j + 1 ∧ p.2 ≤ 2 * j + 1 ∧ 3 * j + 1 - p.1 - p.2 ≤ 2 * j + 1
        refine ⟨S, fun p hp ↦ by
          simp only [S, Finset.mem_filter] at hp; exact ⟨hp.2.2.2.1, hp.2.2.2.2.1, hp.2.2.1⟩, ?_⟩
        have hnum_gt : ((j : ℝ) + 1) * (3 * (j : ℝ) + 2) <
            ∑ p ∈ S, num2mod3 j p.1 p.2 (3 * j + 1 - p.1 - p.2) := by
          rw [show ∑ p ∈ S, mass2mod3 j p.1 p.2 (3 * j + 2 - 1 - p.1 - p.2) =
              (∑ p ∈ S, num2mod3 j p.1 p.2 (3 * j + 1 - p.1 - p.2)) /
                (((j : ℝ) + 1) * (3 * (j : ℝ) + 2)) by
              rw [Finset.sum_div]; exact Finset.sum_congr rfl fun p _ ↦ by simp [mass2mod3]] at hgt
          exact (one_lt_div hDpos).mp hgt
        have hcard_gt : j + 1 < S.card := by
          by_cases hj2 : 2 ≤ j
          · have hjr : (2 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj2
            exact nonStd_card_gt_of_bd_int (n := 3 * j + 2) (kmax := j + 1) ha hb hab
              (by linarith) (by linarith) S (fun p ↦ num2mod3 j p.1 p.2 (3 * j + 1 - p.1 - p.2))
              (fun p hp ↦ by simp only [S, Finset.mem_filter] at hp; exact ⟨hp.2.1, hp.2.2.1⟩)
              (fun _ _ ↦ (num2mod3_bounds hj1).1)
              (fun _ _ hx hy hz ↦ (num2mod3_bounds hj1).2 hj2 hx hy (by omega))
              hnum_gt (by push_cast; nlinarith)
          · obtain rfl : j = 1 := by omega
            by_contra hle
            have hsum_le : ∑ p ∈ S, num2mod3 1 p.1 p.2 (3 * 1 + 1 - p.1 - p.2) ≤
                (S.card : ℝ) * (3 * (1 : ℝ) + 1) :=
              (Finset.sum_le_sum fun _ _ ↦ (num2mod3_bounds le_rfl).1).trans
                (le_of_eq (by rw [Finset.sum_const, nsmul_eq_mul]; norm_num))
            have hcr : (S.card : ℝ) ≤ 2 := by exact_mod_cast (by omega : S.card ≤ 2)
            norm_num at hnum_gt hsum_le; linarith
        omega
    have hlow := le_fractionalCoverNum_of_symmBaryMass (n := 3 * j + 2) (by omega) (mass2mod3 j)
      (fun x y z _ ↦ div_nonneg (by unfold num2mod3; split_ifs <;> positivity) hDpos.le)
      (fun x y z ↦ by simp [mass2mod3, num2mod3, min_max_symm_xy])
      (fun x y z ↦ by simp [mass2mod3, num2mod3, min_max_symm_xz])
      (fun k hk ↦ by
        rw [hvert k hk]; split_ifs
        · exact le_rfl
        · rw [div_le_one (by positivity)]; linarith
        · norm_num) hnonStd
    rw [Finset.sum_congr rfl fun k hk ↦ hvert k (Finset.mem_range.mp hk),
      sum_range_step_val (M := 2 * j) (by omega)] at hlow
    convert hlow using 1; push_cast; ring

/-! ### 3. Theorem `20mod3`(b): $f^*(3j + 3, 2) = 2j + 2 + \frac{j + 1}{3j + 4}$ -/

private def num3mod3 (j x y z : ℕ) : ℝ :=
  if 2 * j + 2 < max x (max y z) then 0
  else if max x (max y z) = 2 * j + 2 then (j : ℝ) + 1
  else if max x (max y z) ≤ j + (j - min x (min y z)) + 1 then
    3 * ((j - min x (min y z) : ℕ) : ℝ) + 2
  else 3 * ((max x (max y z) - (j + 2) : ℕ) : ℝ) + 4

private noncomputable def mass3mod3 (j x y z : ℕ) : ℝ :=
  num3mod3 j x y z / (((j : ℝ) + 1) * (3 * (j : ℝ) + 4))

private lemma vert_sum_num3mod3 {j k : ℕ} (hk : k ≤ 2 * j + 1) :
    ∑ y ∈ Finset.range (3 * j + 3 - k), num3mod3 j k y (3 * j + 2 - k - y) =
      ((j : ℝ) + 1) * (3 * (j : ℝ) + 4) := by
  by_cases hkj2 : j + 2 ≤ k
  · set s := k - (j + 2)
    rw [show 3 * j + 3 - k = 2 * j - s + 1 by omega,
      sum_range_split_three (j - s) (j + 1) (2 * j - s + 1) (by omega) (by omega),
      sum_Ico_bij_rev (a := 0) (b := j - s) (C := j) _ (fun i : ℕ ↦ 3 * (i : ℝ) + 2)
        (by omega) (by omega) fun y hy ↦ by
          simp only [Finset.mem_Ico] at hy; unfold num3mod3
          have hu : min k (min y (3 * j + 2 - k - y)) = y := by omega
          simp only [hu, show ¬ (2 * j + 2 < max k (max y (3 * j + 2 - k - y))) by omega,
            show max k (max y (3 * j + 2 - k - y)) ≠ 2 * j + 2 by omega,
            show max k (max y (3 * j + 2 - k - y)) ≤ j + (j - y) + 1 by omega, ↓reduceIte],
      sum_Ico_bij_shift (a := j + 1) (b := 2 * j - s + 1) (p := s) (q := j) _
        (fun i : ℕ ↦ 3 * (i : ℝ) + 2) (by omega) (by omega) fun y hy ↦ by
          simp only [Finset.mem_Ico] at hy; unfold num3mod3
          have hu : min k (min y (3 * j + 2 - k - y)) = 3 * j + 2 - k - y := by omega
          have ha : j - (3 * j + 2 - k - y) = y + s - j := by omega
          simp only [hu, ha, show ¬ (2 * j + 2 < max k (max y (3 * j + 2 - k - y))) by omega,
            show max k (max y (3 * j + 2 - k - y)) ≠ 2 * j + 2 by omega,
            show max k (max y (3 * j + 2 - k - y)) ≤ j + (y + s - j) + 1 by omega, ↓reduceIte],
      sum_Ico_eq_const (j - s) (j + 1) _ (3 * (s : ℝ) + 4) fun y hy ↦ by
        simp only [Finset.mem_Ico] at hy; unfold num3mod3
        have hv : max k (max y (3 * j + 2 - k - y)) = j + 2 + s := by omega
        simp only [hv, show ¬ (2 * j + 2 < j + 2 + s) by omega,
          show j + 2 + s ≠ 2 * j + 2 by omega,
          show ¬ (j + 2 + s ≤ j + (j - min k (min y (3 * j + 2 - k - y))) + 1) by omega,
          show j + 2 + s - (j + 2) = s by omega, ↓reduceIte],
      show j + 1 - (j - s) = s + 1 by omega, show j + 1 - 0 = j + 1 by omega,
      show j + 1 + s - j = s + 1 by omega, show 2 * j - s + 1 + s - j = j + 1 by omega]
    have hsum := two_mul_sum_Ico_linear (s + 1) (j + 1) (by omega) 3 2
    push_cast at hsum ⊢; linarith
  · by_cases hkj1 : k = j + 1
    · subst hkj1
      rw [show 3 * j + 3 - (j + 1) = 2 * j + 2 by omega,
        sum_range_split_three (j + 1) (j + 1) (2 * j + 2) le_rfl (by omega),
        show ∑ y ∈ Finset.Ico (j + 1) (j + 1),
          num3mod3 j (j + 1) y (3 * j + 2 - (j + 1) - y) = 0 by simp, add_zero,
        sum_Ico_bij_rev (a := 0) (b := j + 1) (C := j) _ (fun i : ℕ ↦ 3 * (i : ℝ) + 2)
          (by omega) (by omega) fun y hy ↦ by
            simp only [Finset.mem_Ico] at hy; unfold num3mod3
            have hu : min (j + 1) (min y (3 * j + 2 - (j + 1) - y)) = y := by omega
            simp only [hu,
              show ¬ (2 * j + 2 < max (j + 1) (max y (3 * j + 2 - (j + 1) - y))) by omega,
              show max (j + 1) (max y (3 * j + 2 - (j + 1) - y)) ≠ 2 * j + 2 by omega,
              show max (j + 1) (max y (3 * j + 2 - (j + 1) - y)) ≤ j + (j - y) + 1 by omega,
              ↓reduceIte],
        sum_Ico_bij_shift (a := j + 1) (b := 2 * j + 2) (p := 0) (q := j + 1) _
          (fun i : ℕ ↦ 3 * (i : ℝ) + 2) (by omega) (by omega) fun y hy ↦ by
            simp only [Finset.mem_Ico] at hy; unfold num3mod3
            have hu : min (j + 1) (min y (3 * j + 2 - (j + 1) - y)) =
                3 * j + 2 - (j + 1) - y := by omega
            have ha : j - (3 * j + 2 - (j + 1) - y) = y + 0 - (j + 1) := by omega
            simp only [hu, ha,
              show ¬ (2 * j + 2 < max (j + 1) (max y (3 * j + 2 - (j + 1) - y))) by omega,
              show max (j + 1) (max y (3 * j + 2 - (j + 1) - y)) ≠ 2 * j + 2 by omega,
              show max (j + 1) (max y (3 * j + 2 - (j + 1) - y)) ≤
                j + (y + 0 - (j + 1)) + 1 by omega, ↓reduceIte],
        show j + 1 - (j + 1) = 0 by omega, show j + 1 - 0 = j + 1 by omega,
        show 2 * j + 2 + 0 - (j + 1) = j + 1 by omega]
      have hsum := two_mul_sum_Ico_linear 0 (j + 1) (Nat.zero_le _) 3 2
      push_cast at hsum; linarith
    · set s := j - k
      rw [show 3 * j + 3 - k = 2 * j + s + 3 by omega,
        sum_range_split_seven s (j + 1) (j + s + 2) (2 * j + 2) (2 * j + s + 3)
          (by omega) (by omega) (by omega) (by omega),
        Finset.sum_eq_zero (s := Finset.Ico 0 s) fun y hy ↦ by
          simp only [Finset.mem_Ico] at hy; unfold num3mod3; rw [ite_eq_left (by omega)],
        Finset.sum_eq_zero (s := Finset.Ico (2 * j + 3) (2 * j + s + 3)) fun y hy ↦ by
          simp only [Finset.mem_Ico] at hy; unfold num3mod3; rw [ite_eq_left (by omega)],
        show num3mod3 j k s (3 * j + 2 - k - s) = (j : ℝ) + 1 by
          unfold num3mod3; simp [show max k (max s (3 * j + 2 - k - s)) = 2 * j + 2 by omega],
        show num3mod3 j k (2 * j + 2) (3 * j + 2 - k - (2 * j + 2)) = (j : ℝ) + 1 by
          unfold num3mod3
          simp [show max k (max (2 * j + 2) (3 * j + 2 - k - (2 * j + 2))) = 2 * j + 2 by omega],
        sum_Ico_bij_rev (a := s + 1) (b := j + 1) (C := j + s) _ (fun i : ℕ ↦ 3 * (i : ℝ) + 4)
          (by omega) (by omega) fun y hy ↦ by
            simp only [Finset.mem_Ico] at hy; unfold num3mod3
            have hv : max k (max y (3 * j + 2 - k - y)) = 3 * j + 2 - k - y := by omega
            simp only [hv, show ¬ (2 * j + 2 < 3 * j + 2 - k - y) by omega,
              show 3 * j + 2 - k - y ≠ 2 * j + 2 by omega,
              show ¬ (3 * j + 2 - k - y ≤
                j + (j - min k (min y (3 * j + 2 - k - y))) + 1) by omega,
              show 3 * j + 2 - k - y - (j + 2) = j + s - y by omega, ↓reduceIte],
        sum_Ico_bij_shift (a := j + s + 2) (b := 2 * j + 2) (p := 0) (q := j + 2) _
          (fun i : ℕ ↦ 3 * (i : ℝ) + 4) (by omega) (by omega) fun y hy ↦ by
            simp only [Finset.mem_Ico] at hy; unfold num3mod3
            have hv : max k (max y (3 * j + 2 - k - y)) = y := by omega
            simp only [hv, show ¬ (2 * j + 2 < y) by omega, show y ≠ 2 * j + 2 by omega,
              show ¬ (y ≤ j + (j - min k (min y (3 * j + 2 - k - y))) + 1) by omega,
              Nat.add_zero, ↓reduceIte],
        sum_Ico_eq_const (j + 1) (j + s + 2) _ (3 * (s : ℝ) + 2) fun y hy ↦ by
          simp only [Finset.mem_Ico] at hy; unfold num3mod3
          have hu : min k (min y (3 * j + 2 - k - y)) = k := by omega
          simp only [hu, show j - k = s from rfl,
            show ¬ (2 * j + 2 < max k (max y (3 * j + 2 - k - y))) by omega,
            show max k (max y (3 * j + 2 - k - y)) ≠ 2 * j + 2 by omega,
            show max k (max y (3 * j + 2 - k - y)) ≤ j + s + 1 by omega, ↓reduceIte],
        show j + s + 2 - (j + 1) = s + 1 by omega, show j + s + 1 - (j + 1) = s by omega,
        show j + s + 1 - (s + 1) = j by omega, show j + s + 2 + 0 - (j + 2) = s by omega,
        show 2 * j + 2 + 0 - (j + 2) = j by omega]
      have hsum := two_mul_sum_Ico_linear s j (by omega) 3 4
      push_cast; linarith

private lemma num3mod3_bounds {j x y z : ℕ} (hj : 1 ≤ j) :
    num3mod3 j x y z ≤ 3 * (j : ℝ) + 2 ∧
      (0 < x → 0 < y → 0 < z → num3mod3 j x y z ≤ 3 * (j : ℝ) + 1) := by
  have hjr : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
  have hcast_le : ∀ m : ℕ, m ≤ j - 1 → (m : ℝ) ≤ (j : ℝ) - 1 := fun m hm ↦ by
    have := Nat.cast_le (α := ℝ).mpr hm; rwa [Nat.cast_sub hj, Nat.cast_one] at this
  refine ⟨?_, fun hx hy hz ↦ ?_⟩
  · unfold num3mod3; split_ifs with h1 h2 h3
    · positivity
    · linarith
    · have : ((j - min x (min y z) : ℕ) : ℝ) ≤ (j : ℝ) := by exact_mod_cast Nat.sub_le j _
      linarith
    · linarith [hcast_le (max x (max y z) - (j + 2)) (by omega)]
  · unfold num3mod3; split_ifs with h1 h2 h3
    · positivity
    · linarith
    · linarith [hcast_le (j - min x (min y z)) (by omega)]
    · linarith [hcast_le (max x (max y z) - (j + 2)) (by omega)]

/-- Theorem `20mod3`(b) (`arXiv:2307.13257v1` line 195):
$f^*(3j + 3, 2) = 2j + 2 + \frac{j + 1}{3j + 4}$ for all $j \ge 0$. -/
theorem thm_20mod3_b (j : ℕ) :
    fractionalCoverNum (3 * j + 3) 2 =
      2 * (j : ℝ) + 2 + ((j : ℝ) + 1) / (3 * (j : ℝ) + 4) := by
  have hDpos : (0 : ℝ) < ((j : ℝ) + 1) * (3 * (j : ℝ) + 4) := by positivity
  apply le_antisymm
  · refine (fractionalCoverNum_le_symStdCover (n := 3 * j + 3) (M := 2 * j + 2)
      (D := 3 * (j : ℝ) + 4) (by omega) (by positivity) (by push_cast; ring)).trans_eq ?_
    have hne : 3 * (j : ℝ) + 4 ≠ 0 := by positivity
    push_cast; field_simp; ring
  · have hvert : ∀ k < 3 * j + 3,
        ∑ y ∈ Finset.range (3 * j + 3 - k), mass3mod3 j k y (3 * j + 3 - 1 - k - y) =
          if k ≤ 2 * j + 1 then 1
          else if k = 2 * j + 2 then ((j : ℝ) + 1) / (3 * (j : ℝ) + 4)
          else 0 := fun k hk ↦ by
      have hsub : 3 * j + 3 - 1 - k = 3 * j + 2 - k := by omega
      simp only [hsub, mass3mod3, ← Finset.sum_div]
      split_ifs with h1 h2
      · rw [vert_sum_num3mod3 h1, div_self hDpos.ne']
      · subst h2
        rw [show 3 * j + 3 - (2 * j + 2) = j + 1 by omega,
          sum_range_eq_const (j + 1) _ ((j : ℝ) + 1) fun y hy ↦ by
            have hyj : y ≤ j := by simp only [Finset.mem_range] at hy; omega
            unfold num3mod3
            have hv : max (2 * j + 2) (max y (3 * j + 2 - (2 * j + 2) - y)) = 2 * j + 2 := by omega
            rw [hv, ite_eq_right (by omega), ite_eq_left rfl]]
        push_cast
        have hj1 : (j : ℝ) + 1 ≠ 0 := by positivity
        have hj2 : 3 * (j : ℝ) + 4 ≠ 0 := by positivity
        field_simp
      · rw [Finset.sum_eq_zero fun y _ ↦ by unfold num3mod3; rw [ite_eq_left (by omega)], zero_div]
    have hnonStd : ∀ a b c : ℝ, a ≠ 0 → b ≠ 0 → a ≠ b →
        ∑ x ∈ Finset.range (3 * j + 3), ∑ y ∈ Finset.range (3 * j + 3 - x),
          (if a * (x : ℝ) + b * (y : ℝ) = c then
            mass3mod3 j x y (3 * j + 3 - 1 - x - y) else 0) ≤ 1 := by
      rcases Nat.eq_zero_or_pos j with rfl | hj1
      · intro a b c ha _ _
        have hval : ∑ x ∈ Finset.range 3, ∑ y ∈ Finset.range (3 - x),
            (if a * (x : ℝ) + b * (y : ℝ) = c then mass3mod3 0 x y (2 - x - y) else 0) =
            (if (0 : ℝ) = c then (1 / 4 : ℝ) else 0) + (if b = c then (1 / 2 : ℝ) else 0) +
            (if 2 * b = c then (1 / 4 : ℝ) else 0) + (if a = c then (1 / 2 : ℝ) else 0) +
            (if a + b = c then (1 / 2 : ℝ) else 0) + (if 2 * a = c then (1 / 4 : ℝ) else 0) := by
          simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.sub_zero, Nat.sub_self,
            Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, mul_zero, mul_one, zero_add, add_zero,
            mass3mod3, num3mod3]
          norm_num; simp only [mul_comm a 2, mul_comm b 2]; ring
        rw [hval]; split_ifs <;> norm_num; all_goals exact ha (by linarith)
      · refine nonStd_line_sum_le_one_of_box (n := 3 * j + 3) (B := 2 * j + 2) (mass3mod3 j)
          (fun x y z ↦ by simp [mass3mod3, num3mod3, min_max_symm_xz]) ?_
        intro a b c ha hb hab hgt
        rw [sum_grid_nonStd_eq_filter (mass3mod3 j)
          (fun p ↦ p.1 ≤ 2 * j + 2 ∧ p.2 ≤ 2 * j + 2 ∧ 3 * j + 2 - p.1 - p.2 ≤ 2 * j + 2)
          (fun x y hxy _ hne ↦ by
            have hvle : max x (max y (3 * j + 2 - x - y)) ≤ 2 * j + 2 := by
              by_contra hn; simp [mass3mod3, num3mod3, Nat.lt_of_not_le hn] at hne
            omega)] at hgt
        set S := (Finset.range (3 * j + 3) ×ˢ Finset.range (3 * j + 3)).filter
          fun p ↦ p.1 + p.2 < 3 * j + 3 ∧ a * (p.1 : ℝ) + b * (p.2 : ℝ) = c ∧
            p.1 ≤ 2 * j + 2 ∧ p.2 ≤ 2 * j + 2 ∧ 3 * j + 2 - p.1 - p.2 ≤ 2 * j + 2
        refine ⟨S, fun p hp ↦ by
          simp only [S, Finset.mem_filter] at hp; exact ⟨hp.2.2.2.1, hp.2.2.2.2.1, hp.2.2.1⟩, ?_⟩
        have hnum_gt : ((j : ℝ) + 1) * (3 * (j : ℝ) + 4) <
            ∑ p ∈ S, num3mod3 j p.1 p.2 (3 * j + 2 - p.1 - p.2) := by
          rw [show ∑ p ∈ S, mass3mod3 j p.1 p.2 (3 * j + 3 - 1 - p.1 - p.2) =
              (∑ p ∈ S, num3mod3 j p.1 p.2 (3 * j + 2 - p.1 - p.2)) /
                (((j : ℝ) + 1) * (3 * (j : ℝ) + 4)) by
              rw [Finset.sum_div]; exact Finset.sum_congr rfl fun p _ ↦ by simp [mass3mod3]] at hgt
          exact (one_lt_div hDpos).mp hgt
        have hcard_gt : j + 2 < S.card :=
          nonStd_card_gt_of_bd_int (n := 3 * j + 3) (kmax := j + 2) ha hb hab
            (by linarith) (by positivity) S (fun p ↦ num3mod3 j p.1 p.2 (3 * j + 2 - p.1 - p.2))
            (fun p hp ↦ by simp only [S, Finset.mem_filter] at hp; exact ⟨hp.2.1, hp.2.2.1⟩)
            (fun _ _ ↦ (num3mod3_bounds hj1).1)
            (fun _ _ hx hy hz ↦ (num3mod3_bounds hj1).2 hx hy (by omega))
            hnum_gt (by push_cast; linarith)
        omega
    have hlow := le_fractionalCoverNum_of_symmBaryMass (n := 3 * j + 3) (by omega) (mass3mod3 j)
      (fun x y z _ ↦ div_nonneg (by unfold num3mod3; split_ifs <;> positivity) hDpos.le)
      (fun x y z ↦ by simp [mass3mod3, num3mod3, min_max_symm_xy])
      (fun x y z ↦ by simp [mass3mod3, num3mod3, min_max_symm_xz])
      (fun k hk ↦ by
        rw [hvert k hk]; split_ifs
        · exact le_rfl
        · rw [div_le_one (by positivity)]; linarith
        · norm_num) hnonStd
    rw [Finset.sum_congr rfl fun k hk ↦ hvert k (Finset.mem_range.mp hk),
      sum_range_step_val (M := 2 * j + 1) (by omega)] at hlow
    convert hlow using 1; push_cast; ring

/-! ### 4. Global Bounds on $f^*(n, 2)$ -/

private lemma fractionalCoverNum_zero_two : fractionalCoverNum 0 2 = 0 := by
  apply le_antisymm
  · exact (fractionalCoverNum_le (w := 0) (isFractionalCover_iff.mpr
      ⟨fun _ ↦ le_rfl, fun p hp ↦ by simp at hp⟩)).trans (by simp [fractionalCoverWeight_def])
  · exact le_fractionalCoverNum (by omega : 0 < 2) fun w hw ↦
      fractionalCoverWeight_nonneg (isFractionalCover_iff.mp hw).1

/-- Linear asymptotic bounds $2n/3 - 1 \le f^*(n, 2) \le 2n/3 + 1$ for all $n \ge 0$
(`arXiv:2307.13257v1` line 371: $f^*(n, 2) = 2n/3 + O(1)$). -/
theorem fractionalCoverNum_two_bounds (n : ℕ) :
    2 * (n : ℝ) / 3 - 1 ≤ fractionalCoverNum n 2 ∧
      fractionalCoverNum n 2 ≤ 2 * (n : ℝ) / 3 + 1 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [fractionalCoverNum_zero_two]; norm_num
  · obtain ⟨j, rfl | rfl | rfl⟩ : ∃ j, n = 3 * j + 1 ∨ n = 3 * j + 2 ∨ n = 3 * j + 3 :=
      ⟨(n - 1) / 3, by omega⟩
    · rw [thm_1mod3]; push_cast; constructor <;> linarith
    · rw [thm_20mod3_a]
      have h0 : 0 ≤ (2 * (j : ℝ) + 1) / (3 * (j : ℝ) + 2) := by positivity
      have h1 : (2 * (j : ℝ) + 1) / (3 * (j : ℝ) + 2) ≤ 1 :=
        (div_le_one (by positivity)).mpr (by linarith)
      push_cast; constructor <;> linarith
    · rw [thm_20mod3_b]
      have h0 : 0 ≤ ((j : ℝ) + 1) / (3 * (j : ℝ) + 4) := by positivity
      have h1 : ((j : ℝ) + 1) / (3 * (j : ℝ) + 4) ≤ 1 :=
        (div_le_one (by positivity)).mpr (by linarith)
      push_cast; constructor <;> linarith

/-- Upper bound $f^*(k, 2) \le k$ for all $k \ge 0$ (used in Theorem `partialpr`, line 565). -/
theorem fractionalCoverNum_two_le (k : ℕ) : fractionalCoverNum k 2 ≤ (k : ℝ) := by
  match k with
  | 0 => simp [fractionalCoverNum_zero_two]
  | 1 => simpa using (thm_1mod3 0).le
  | 2 => have h := thm_20mod3_a 0; norm_num at h ⊢; linarith
  | k + 3 => have h := (fractionalCoverNum_two_bounds (k + 3)).2; push_cast at h ⊢; linarith

end

end Papers.arxiv_2307_13257
