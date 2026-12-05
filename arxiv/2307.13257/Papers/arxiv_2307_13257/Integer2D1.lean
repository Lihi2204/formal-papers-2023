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

public import Papers.arxiv_2307_13257.Fractional2D
public import Papers.arxiv_2307_13257.Geometry

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Cast.Order.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# 2D Integer Covering Theorem `2int` (`arXiv:2307.13257v1`)

Shared 2D standard-cover infrastructure and Theorem `2int` (Section 2.2 of `arXiv:2307.13257v1`):

- Shared 2D helpers: integer lattice points `pt2`, standard-cover builder `mkStdCover2`, and
  ceiling-division identities.
- Open-edge double counting (`two_dim_boundary_double_count`) for $k \in \{2, 4\}$ and
  directional $(s, t)$-slicing (`k3_vertical_lower`) for $k = 3$.
- Theorem `2int` (line 375): exact values of $f(n, 2, k)$ and $f_{\mathrm{std}}(n, 2, k)$ for
  $k \in \{1, 2, 3, 4\}$ and all $n \ge 2$.

## Main declarations

- `pt2`, `mkStdCover2`, `card_mkStdCover2`, `isStdKCover_mkStdCover2`: shared 2D standard-cover
  infrastructure (used also by `Integer2D.lean`).
- `thm_2int_k1`, `thm_2int_k1_std`, `thm_2int_k2`, `thm_2int_k2_std`, `thm_2int_k3`,
  `thm_2int_k3_std`, `thm_2int_k4`, `thm_2int_k4_std`, `thm_2int`: Theorem `2int`.

## Source correspondence

- `arXiv:2307.13257v1` Section 2.2 (`sec:intcovering`, lines 375–472): Theorem `2int`.

## Formalization Notes

None in the results of this module.
-/

namespace Papers.arxiv_2307_13257

open HyperplaneArrangement
open scoped BigOperators

public section

/-! ### 1. Shared 2D Grid, Ceiling, and Standard-Cover Helpers -/

/-- Embedded lattice point $(x, y) \in \mathbb{R}^2$. -/
def pt2 (x y : ℕ) : Fin 2 → ℝ :=
  fun i ↦ if i = 0 then (x : ℝ) else (y : ℝ)

lemma pt2_def (x y : ℕ) : pt2 x y = fun i ↦ if i = 0 then (x : ℝ) else (y : ℝ) := by rfl

@[simp]
lemma pt2_apply_zero (x y : ℕ) : pt2 x y 0 = (x : ℝ) := by simp [pt2_def]

@[simp]
lemma pt2_apply_one (x y : ℕ) : pt2 x y 1 = (y : ℝ) := by simp [pt2_def]

lemma pt2_mem_triangularGrid_iff {n x y : ℕ} :
    pt2 x y ∈ triangularGrid 2 n ↔ x + y < n := by
  rw [mem_triangularGrid_iff]
  constructor
  · rintro ⟨v, hv, hveq⟩
    rw [Fin.sum_univ_two] at hv
    have hx : v 0 = x := by simpa [pt2_def] using congrFun hveq 0
    have hy : v 1 = y := by simpa [pt2_def] using congrFun hveq 1
    omega
  · intro hxy
    refine ⟨fun i ↦ if i = 0 then x else y, by simpa [Fin.sum_univ_two] using hxy, ?_⟩
    ext i; fin_cases i <;> simp

private lemma nat_ceil_div_eq {a b : ℕ} (hb : 0 < b) :
    ⌈(a : ℝ) / (b : ℝ)⌉₊ = (a + b - 1) / b := by
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · simp [Nat.div_eq_of_lt (by omega : b - 1 < b)]
  · set q := (a + b - 1) / b
    have hdm : b * q + (a + b - 1) % b = a + b - 1 := Nat.div_add_mod (a + b - 1) b
    have hml : (a + b - 1) % b < b := Nat.mod_lt (a + b - 1) hb
    have hqpos : 1 ≤ q := (Nat.le_div_iff_mul_le hb).mpr (by omega)
    have hq_sub : b * (q - 1) + b = b * q := by
      cases hq : q with
      | zero => omega
      | succ q' => simp [Nat.mul_succ]
    have hlt_nat : (q - 1) * b < a := by have := mul_comm b (q - 1); omega
    have hle_nat : a ≤ q * b := by have := mul_comm b q; omega
    rw [Nat.ceil_eq_iff (by omega : q ≠ 0)]
    have hbpos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb
    rw [lt_div_iff₀ hbpos, div_le_iff₀ hbpos]
    exact ⟨by exact_mod_cast hlt_nat, by exact_mod_cast hle_nat⟩

private lemma nat_ceil_three_halves (n : ℕ) : ⌈3 * (n : ℝ) / 2⌉₊ = (3 * n + 1) / 2 := by
  have h := nat_ceil_div_eq (a := 3 * n) (b := 2) (by omega)
  push_cast at h; simpa using h

private lemma nat_ceil_nine_quarters (n : ℕ) : ⌈9 * (n : ℝ) / 4⌉₊ = (9 * n + 3) / 4 := by
  have h := nat_ceil_div_eq (a := 9 * n) (b := 4) (by omega)
  push_cast at h; simpa using h

private lemma card_bind_replicate {α : Type*} (s : Finset ℕ) (m : ℕ → ℕ) (f : ℕ → α) :
    (s.val.bind fun c ↦ Multiset.replicate (m c) (f c)).card = ∑ c ∈ s, m c := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.insert_val_of_notMem ha, Multiset.cons_bind, Multiset.card_add,
      Multiset.card_replicate, ih, Finset.sum_insert ha]

private lemma coverMultiplicity_bind_replicate {d : ℕ} (s : Finset ℕ) (m : ℕ → ℕ)
    (H : ℕ → AffineHyperplane ℝ (Fin d → ℝ)) (p : Fin d → ℝ) :
    coverMultiplicity (s.val.bind fun c ↦ Multiset.replicate (m c) (H c)) p =
      ∑ c ∈ s, by classical exact if p ∈ H c then m c else 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.insert_val_of_notMem ha, Multiset.cons_bind, coverMultiplicity_add,
      coverMultiplicity_replicate, ih, Finset.sum_insert ha]

/-- Build a standard multiset of lines for $T_2(n)$ with directional multiplicities `m₀, m₁, m₂`
on $x = c$, $y = c$, and $x + y = n - 1 - c$ ($c < n$). -/
noncomputable def mkStdCover2 (n : ℕ) (m₀ m₁ m₂ : ℕ → ℕ) :
    Multiset (AffineHyperplane ℝ (Fin 2 → ℝ)) :=
  ((Finset.range n).val.bind fun c ↦
      Multiset.replicate (m₀ c) (coordHyperplane (0 : Fin 2) (c : ℝ))) +
    ((Finset.range n).val.bind fun c ↦
      Multiset.replicate (m₁ c) (coordHyperplane (1 : Fin 2) (c : ℝ))) +
    ((Finset.range n).val.bind fun c ↦
      Multiset.replicate (m₂ c) (diagHyperplane Nat.zero_lt_two ((n - 1 - c : ℕ) : ℝ)))

lemma mkStdCover2_def (n : ℕ) (m₀ m₁ m₂ : ℕ → ℕ) :
    mkStdCover2 n m₀ m₁ m₂ =
      ((Finset.range n).val.bind fun c ↦
          Multiset.replicate (m₀ c) (coordHyperplane (0 : Fin 2) (c : ℝ))) +
        ((Finset.range n).val.bind fun c ↦
          Multiset.replicate (m₁ c) (coordHyperplane (1 : Fin 2) (c : ℝ))) +
        ((Finset.range n).val.bind fun c ↦
          Multiset.replicate (m₂ c) (diagHyperplane Nat.zero_lt_two ((n - 1 - c : ℕ) : ℝ))) := by
  rfl

lemma card_mkStdCover2 (n : ℕ) (m₀ m₁ m₂ : ℕ → ℕ) :
    (mkStdCover2 n m₀ m₁ m₂).card =
      (∑ c ∈ Finset.range n, m₀ c) + (∑ c ∈ Finset.range n, m₁ c) +
        (∑ c ∈ Finset.range n, m₂ c) := by
  rw [mkStdCover2_def, Multiset.card_add, Multiset.card_add,
    card_bind_replicate, card_bind_replicate, card_bind_replicate]

lemma isStdKCover_mkStdCover2 {n k : ℕ} {m₀ m₁ m₂ : ℕ → ℕ}
    (hcov : ∀ a b : ℕ, a + b < n → k ≤ m₀ a + m₁ b + m₂ (n - 1 - (a + b))) :
    IsStdKCover n 2 k (mkStdCover2 n m₀ m₁ m₂) := by
  classical
  rw [isStdKCover_iff]
  refine ⟨isKCover_iff.mpr fun p hp ↦ ?_, fun H hH ↦ ?_⟩
  · rcases mem_triangularGrid_iff.mp hp with ⟨x, hx, rfl⟩
    rw [Fin.sum_univ_two] at hx
    set a := x 0; set b := x 1
    have hmul : coverMultiplicity (mkStdCover2 n m₀ m₁ m₂) (fun i : Fin 2 ↦ (x i : ℝ)) =
        m₀ a + m₁ b + m₂ (n - 1 - (a + b)) := by
      rw [mkStdCover2_def, coverMultiplicity_add, coverMultiplicity_add,
        coverMultiplicity_bind_replicate, coverMultiplicity_bind_replicate,
        coverMultiplicity_bind_replicate]
      have h0 : (∑ c ∈ Finset.range n,
          if (fun i : Fin 2 ↦ (x i : ℝ)) ∈ coordHyperplane (0 : Fin 2) (c : ℝ)
          then m₀ c else 0) = m₀ a := by
        have hc : ∀ c ∈ Finset.range n,
            (if (fun i : Fin 2 ↦ (x i : ℝ)) ∈ coordHyperplane (0 : Fin 2) (c : ℝ)
            then m₀ c else 0) = if a = c then m₀ c else 0 := fun c _ ↦ by
          simp [mem_coordHyperplane_iff, Nat.cast_inj, a]
        rw [Finset.sum_congr rfl hc, Finset.sum_ite_eq,
          ite_eq_left (Finset.mem_range.mpr (by omega))]
      have h1 : (∑ c ∈ Finset.range n,
          if (fun i : Fin 2 ↦ (x i : ℝ)) ∈ coordHyperplane (1 : Fin 2) (c : ℝ)
          then m₁ c else 0) = m₁ b := by
        have hc : ∀ c ∈ Finset.range n,
            (if (fun i : Fin 2 ↦ (x i : ℝ)) ∈ coordHyperplane (1 : Fin 2) (c : ℝ)
            then m₁ c else 0) = if b = c then m₁ c else 0 := fun c _ ↦ by
          simp [mem_coordHyperplane_iff, Nat.cast_inj, b]
        rw [Finset.sum_congr rfl hc, Finset.sum_ite_eq,
          ite_eq_left (Finset.mem_range.mpr (by omega))]
      have h2 : (∑ c ∈ Finset.range n,
          if (fun i : Fin 2 ↦ (x i : ℝ)) ∈
              diagHyperplane Nat.zero_lt_two ((n - 1 - c : ℕ) : ℝ)
          then m₂ c else 0) = m₂ (n - 1 - (a + b)) := by
        have hc : ∀ c ∈ Finset.range n,
            (if (fun i : Fin 2 ↦ (x i : ℝ)) ∈
                diagHyperplane Nat.zero_lt_two ((n - 1 - c : ℕ) : ℝ)
            then m₂ c else 0) = if n - 1 - (a + b) = c then m₂ c else 0 := fun c hcr ↦ by
          have hcn : c < n := Finset.mem_range.mp hcr
          have hiff : ((fun i : Fin 2 ↦ (x i : ℝ)) ∈
              diagHyperplane Nat.zero_lt_two ((n - 1 - c : ℕ) : ℝ)) ↔
              n - 1 - (a + b) = c := by
            rw [mem_diagHyperplane_iff, Fin.sum_univ_two]
            change (a : ℝ) + (b : ℝ) = ((n - 1 - c : ℕ) : ℝ) ↔ _
            rw [show (a : ℝ) + (b : ℝ) = ((a + b : ℕ) : ℝ) by push_cast; rfl, Nat.cast_inj]; omega
          simp [hiff]
        rw [Finset.sum_congr rfl hc, Finset.sum_ite_eq,
          ite_eq_left (Finset.mem_range.mpr (by omega))]
      rw [h0, h1, h2]
    rw [hmul]; exact hcov a b hx
  · rw [mkStdCover2_def] at hH
    simp only [Multiset.mem_add, Multiset.mem_bind, Finset.mem_val, Finset.mem_range,
      Multiset.mem_replicate] at hH
    rw [isStandardHyperplane_iff]
    rcases hH with (⟨c, hc, _, rfl⟩ | ⟨c, hc, _, rfl⟩) | ⟨c, hc, _, rfl⟩
    · exact Or.inl ⟨0, c, hc, rfl⟩
    · exact Or.inl ⟨1, c, hc, rfl⟩
    · exact Or.inr ⟨Nat.zero_lt_two, c, hc, rfl⟩

/-! ### 2. Boundary Double-Counting & Directional Slicing -/

private lemma card_le_two_of_two_cases {α : Type*} (S : Finset α) (P Q : α → Prop)
    (hPQ : ∀ p ∈ S, P p ∨ Q p) (hP : ∀ p ∈ S, ∀ q ∈ S, P p → P q → p = q)
    (hQ : ∀ p ∈ S, ∀ q ∈ S, Q p → Q q → p = q) : S.card ≤ 2 := by
  by_contra hgt
  obtain ⟨p₁, hp₁, p₂, hp₂, p₃, hp₃, h12, h13, h23⟩ := Finset.two_lt_card.mp (by omega : 2 < S.card)
  rcases hPQ p₁ hp₁ with h1 | h1 <;> rcases hPQ p₂ hp₂ with h2 | h2 <;>
    rcases hPQ p₃ hp₃ with h3 | h3
  · exact h12 (hP _ hp₁ _ hp₂ h1 h2)
  · exact h12 (hP _ hp₁ _ hp₂ h1 h2)
  · exact h13 (hP _ hp₁ _ hp₃ h1 h3)
  · exact h23 (hQ _ hp₂ _ hp₃ h2 h3)
  · exact h23 (hP _ hp₂ _ hp₃ h2 h3)
  · exact h13 (hQ _ hp₁ _ hp₃ h1 h3)
  · exact h12 (hQ _ hp₁ _ hp₂ h1 h2)
  · exact h12 (hQ _ hp₁ _ hp₂ h1 h2)

private lemma card_nonBounding_inter_boundary_le_two {n : ℕ} (hn : 2 ≤ n)
    {H : AffineHyperplane ℝ (Fin 2 → ℝ)} (hnb : ¬ IsBoundingHyperplane 2 n H)
    (S : Finset (ℕ × ℕ))
    (hS : ∀ p ∈ S, p.1 + p.2 < n ∧ pt2 p.1 p.2 ∈ H ∧
      (p.1 = 0 ∨ p.2 = 0 ∨ p.1 + p.2 = n - 1)) : S.card ≤ 2 := by
  rcases classify_affineHyperplane_two H with
    ⟨c, rfl⟩ | ⟨c, rfl⟩ | ⟨c, rfl⟩ | ⟨a, b, c, ha, hb, hab, hH⟩
  · have hc0 : c ≠ 0 := fun h ↦
      hnb (isBoundingHyperplane_iff.mpr ⟨by omega, Or.inl ⟨0, by rw [h]⟩⟩)
    have hx : ∀ p ∈ S, ∀ q ∈ S, p.1 = q.1 := fun p hp q hq ↦
      Nat.cast_injective <|
        (by simpa [mem_coordHyperplane_iff] using (hS p hp).2.1 : (p.1 : ℝ) = c).trans
          (by simpa [mem_coordHyperplane_iff] using (hS q hq).2.1 : (q.1 : ℝ) = c).symm
    refine card_le_two_of_two_cases S (fun p ↦ p.2 = 0) (fun p ↦ p.1 + p.2 = n - 1)
      (fun p hp ↦ ?_) (fun p hp q hq h1 h2 ↦ Prod.ext (hx p hp q hq) (by omega))
      (fun p hp q hq h1 h2 ↦ Prod.ext (hx p hp q hq) (by have := hx p hp q hq; omega))
    rcases (hS p hp).2.2 with hx0 | hy0 | hxy
    · exact absurd (by simpa [mem_coordHyperplane_iff, hx0] using (hS p hp).2.1 : (0 : ℝ) = c).symm
        hc0
    · exact Or.inl hy0
    · exact Or.inr hxy
  · have hc0 : c ≠ 0 := fun h ↦
      hnb (isBoundingHyperplane_iff.mpr ⟨by omega, Or.inl ⟨1, by rw [h]⟩⟩)
    have hy : ∀ p ∈ S, ∀ q ∈ S, p.2 = q.2 := fun p hp q hq ↦
      Nat.cast_injective <|
        (by simpa [mem_coordHyperplane_iff] using (hS p hp).2.1 : (p.2 : ℝ) = c).trans
          (by simpa [mem_coordHyperplane_iff] using (hS q hq).2.1 : (q.2 : ℝ) = c).symm
    refine card_le_two_of_two_cases S (fun p ↦ p.1 = 0) (fun p ↦ p.1 + p.2 = n - 1)
      (fun p hp ↦ ?_) (fun p hp q hq h1 h2 ↦ Prod.ext (by omega) (hy p hp q hq))
      (fun p hp q hq h1 h2 ↦ Prod.ext (by have := hy p hp q hq; omega) (hy p hp q hq))
    rcases (hS p hp).2.2 with hx0 | hy0 | hxy
    · exact Or.inl hx0
    · exact absurd (by simpa [mem_coordHyperplane_iff, hy0] using (hS p hp).2.1 : (0 : ℝ) = c).symm
        hc0
    · exact Or.inr hxy
  · have hcn : c ≠ ((n - 1 : ℕ) : ℝ) := fun h ↦
      hnb (isBoundingHyperplane_iff.mpr ⟨by omega, Or.inr ⟨Nat.zero_lt_two, by rw [h]⟩⟩)
    have hsum_eq : ∀ p ∈ S, ((p.1 + p.2 : ℕ) : ℝ) = c := fun p hp ↦ by
      have h := (hS p hp).2.1
      rw [mem_diagHyperplane_iff, Fin.sum_univ_two, pt2_apply_zero, pt2_apply_one] at h
      exact_mod_cast h
    have hs : ∀ p ∈ S, ∀ q ∈ S, p.1 + p.2 = q.1 + q.2 := fun p hp q hq ↦
      Nat.cast_injective ((hsum_eq p hp).trans (hsum_eq q hq).symm)
    refine card_le_two_of_two_cases S (fun p ↦ p.1 = 0) (fun p ↦ p.2 = 0)
      (fun p hp ↦ ?_) (fun p hp q hq h1 h2 ↦ Prod.ext (by omega) (by have := hs p hp q hq; omega))
      (fun p hp q hq h1 h2 ↦ Prod.ext (by have := hs p hp q hq; omega) (by omega))
    rcases (hS p hp).2.2 with hx0 | hy0 | hxy
    · exact Or.inl hx0
    · exact Or.inr hy0
    · exact absurd ((by rw [← hsum_eq p hp, hxy] : c = ((n - 1 : ℕ) : ℝ))) hcn
  · exact card_boundary_inter_nonStd_le_two ha hb hab S fun p hp ↦
      ⟨(hS p hp).1, by simpa using (hH (pt2 p.1 p.2)).mp (hS p hp).2.1, (hS p hp).2.2⟩

private lemma two_dim_boundary_double_count {n k : ℕ} (hn : 2 ≤ n)
    {C : Multiset (AffineHyperplane ℝ (Fin 2 → ℝ))} (hC : IsKCover n 2 k C) :
    let H₀ := coordHyperplane (0 : Fin 2) 0
    let H₁ := coordHyperplane (1 : Fin 2) 0
    let H₂ := diagHyperplane Nat.zero_lt_two ((n - 1 : ℕ) : ℝ)
    let c₀ := by classical exact C.count H₀
    let c₁ := by classical exact C.count H₁
    let c₂ := by classical exact C.count H₂
    2 * (c₀ + c₁ + c₂) + (n - 2) * ((k - c₀) + (k - c₁) + (k - c₂)) ≤ 2 * C.card := by
  classical
  dsimp only
  set H₀ := coordHyperplane (0 : Fin 2) 0
  set H₁ := coordHyperplane (1 : Fin 2) 0
  set H₂ := diagHyperplane Nat.zero_lt_two ((n - 1 : ℕ) : ℝ)
  set c₀ := C.count H₀; set c₁ := C.count H₁; set c₂ := C.count H₂
  set Cnb := C.filter fun H ↦ ¬ IsBoundingHyperplane 2 n H
  have h01 : H₀ ≠ H₁ := fun h ↦ by have := (coordHyperplane_eq_iff.mp h).1; norm_num at this
  have h02 : H₀ ≠ H₂ := fun h ↦
    not_parallel_coordHyperplane_diagHyperplane (d := 2) le_rfl 0 0 ((n - 1 : ℕ) : ℝ)
      (by change H₀.Parallel H₂; rw [h])
  have h12 : H₁ ≠ H₂ := fun h ↦
    not_parallel_coordHyperplane_diagHyperplane (d := 2) le_rfl 1 0 ((n - 1 : ℕ) : ℝ)
      (by change H₁.Parallel H₂; rw [h])
  have hbd_iff : ∀ H, IsBoundingHyperplane 2 n H ↔ H = H₀ ∨ H = H₁ ∨ H = H₂ := fun H ↦ by
    rw [isBoundingHyperplane_iff]
    constructor
    · rintro ⟨_, ⟨i, rfl⟩ | ⟨_, rfl⟩⟩
      · fin_cases i
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
    · rintro (rfl | rfl | rfl)
      · exact ⟨by omega, Or.inl ⟨0, rfl⟩⟩
      · exact ⟨by omega, Or.inl ⟨1, rfl⟩⟩
      · exact ⟨by omega, Or.inr ⟨Nat.zero_lt_two, rfl⟩⟩
  have hbd_decomp : ∀ D : Multiset (AffineHyperplane ℝ (Fin 2 → ℝ)),
      (D.filter (IsBoundingHyperplane 2 n)).card = D.count H₀ + D.count H₁ + D.count H₂ ∧
      ∀ p : ℕ × ℕ, coverMultiplicity (D.filter (IsBoundingHyperplane 2 n)) (pt2 p.1 p.2) =
        (if pt2 p.1 p.2 ∈ H₀ then D.count H₀ else 0) +
        (if pt2 p.1 p.2 ∈ H₁ then D.count H₁ else 0) +
        (if pt2 p.1 p.2 ∈ H₂ then D.count H₂ else 0) := by
    intro D
    induction D using Multiset.induction with
    | empty => simp
    | cons H D ih =>
      by_cases hH : IsBoundingHyperplane 2 n H
      · rw [Multiset.filter_cons_of_pos _ hH, Multiset.card_cons]
        rcases (hbd_iff H).mp hH with rfl | rfl | rfl
        · refine ⟨by rw [ih.1, Multiset.count_cons_self, Multiset.count_cons_of_ne h01.symm,
              Multiset.count_cons_of_ne h02.symm]; omega, fun p ↦ ?_⟩
          rw [coverMultiplicity_cons, ih.2 p, Multiset.count_cons_self,
            Multiset.count_cons_of_ne h01.symm, Multiset.count_cons_of_ne h02.symm]
          split_ifs <;> omega
        · refine ⟨by rw [ih.1, Multiset.count_cons_of_ne h01, Multiset.count_cons_self,
              Multiset.count_cons_of_ne h12.symm]; omega, fun p ↦ ?_⟩
          rw [coverMultiplicity_cons, ih.2 p, Multiset.count_cons_of_ne h01,
            Multiset.count_cons_self, Multiset.count_cons_of_ne h12.symm]
          split_ifs <;> omega
        · refine ⟨by rw [ih.1, Multiset.count_cons_of_ne h02, Multiset.count_cons_of_ne h12,
              Multiset.count_cons_self]; omega, fun p ↦ ?_⟩
          rw [coverMultiplicity_cons, ih.2 p, Multiset.count_cons_of_ne h02,
            Multiset.count_cons_of_ne h12, Multiset.count_cons_self]
          split_ifs <;> omega
      · have hne0 : H₀ ≠ H := fun h ↦ hH ((hbd_iff H).mpr (Or.inl h.symm))
        have hne1 : H₁ ≠ H := fun h ↦ hH ((hbd_iff H).mpr (Or.inr (Or.inl h.symm)))
        have hne2 : H₂ ≠ H := fun h ↦ hH ((hbd_iff H).mpr (Or.inr (Or.inr h.symm)))
        rw [Multiset.filter_cons_of_neg _ hH, Multiset.count_cons_of_ne hne0,
          Multiset.count_cons_of_ne hne1, Multiset.count_cons_of_ne hne2]
        exact ih
  have hcard_split : C.card = c₀ + c₁ + c₂ + Cnb.card := by
    have hsp := congrArg Multiset.card (Multiset.filter_add_not (IsBoundingHyperplane 2 n) C)
    rw [Multiset.card_add, (hbd_decomp C).1] at hsp; dsimp only [Cnb]; omega
  let E₀ : Finset (ℕ × ℕ) := (Finset.Ico 1 (n - 1)).image fun y ↦ (0, y)
  let E₁ : Finset (ℕ × ℕ) := (Finset.Ico 1 (n - 1)).image fun x ↦ (x, 0)
  let E₂ : Finset (ℕ × ℕ) := (Finset.Ico 1 (n - 1)).image fun x ↦ (x, n - 1 - x)
  have hE₀_card : E₀.card = n - 2 := by
    rw [Finset.card_image_of_injective _ fun a b h ↦ by simpa using h, Nat.card_Ico]; omega
  have hE₁_card : E₁.card = n - 2 := by
    rw [Finset.card_image_of_injective _ fun a b h ↦ by simpa using h, Nat.card_Ico]; omega
  have hE₂_card : E₂.card = n - 2 := by
    rw [Finset.card_image_of_injective _ fun a b h ↦ (Prod.mk.inj h).1, Nat.card_Ico]; omega
  have hdisj01 : Disjoint E₀ E₁ := Finset.disjoint_left.mpr fun p h0 h1 ↦ by
    simp only [E₀, E₁, Finset.mem_image, Finset.mem_Ico] at h0 h1
    rcases h0 with ⟨y, hy, rfl⟩; rcases h1 with ⟨x, hx, heq⟩; simp at heq; omega
  have hdisj02 : Disjoint (E₀ ∪ E₁) E₂ := Finset.disjoint_left.mpr fun p h01 h2 ↦ by
    simp only [E₀, E₁, E₂, Finset.mem_union, Finset.mem_image, Finset.mem_Ico] at h01 h2
    rcases h2 with ⟨x, hx, rfl⟩
    rcases h01 with ⟨y, hy, heq⟩ | ⟨z, hz, heq⟩ <;> simp at heq <;> omega
  have hpt_low : ∀ (p : ℕ × ℕ) (m : ℕ), p.1 + p.2 < n →
      coverMultiplicity (C.filter (IsBoundingHyperplane 2 n)) (pt2 p.1 p.2) = m →
      k - m ≤ coverMultiplicity Cnb (pt2 p.1 p.2) := fun p m hp hm ↦ by
    have hcovp := isKCover_iff.mp hC (pt2 p.1 p.2) (pt2_mem_triangularGrid_iff.mpr hp)
    have hsp := coverMultiplicity_filter_add_not C (IsBoundingHyperplane 2 n) (pt2 p.1 p.2)
    change k - m ≤ coverMultiplicity (C.filter fun H ↦ ¬ IsBoundingHyperplane 2 n H) _; omega
  have hE_low : (n - 2) * ((k - c₀) + (k - c₁) + (k - c₂)) ≤
      ∑ p ∈ E₀ ∪ E₁ ∪ E₂, coverMultiplicity Cnb (pt2 p.1 p.2) := by
    rw [Finset.sum_union hdisj02, Finset.sum_union hdisj01]
    have hsum0 : (n - 2) * (k - c₀) ≤ ∑ p ∈ E₀, coverMultiplicity Cnb (pt2 p.1 p.2) := by
      calc (n - 2) * (k - c₀) = ∑ _p ∈ E₀, (k - c₀) := by
              rw [Finset.sum_const, hE₀_card, smul_eq_mul]
        _ ≤ _ := Finset.sum_le_sum fun p hp ↦ by
            simp only [E₀, Finset.mem_image, Finset.mem_Ico] at hp
            rcases hp with ⟨y, hy, rfl⟩
            refine hpt_low (0, y) c₀ (by omega) ?_
            rw [(hbd_decomp C).2 (0, y)]
            have h0m : pt2 0 y ∈ H₀ := by simp [H₀, mem_coordHyperplane_iff]
            have h1m : pt2 0 y ∉ H₁ := by simp [H₁, mem_coordHyperplane_iff]; omega
            have h2m : pt2 0 y ∉ H₂ := by
              rw [mem_diagHyperplane_iff, Fin.sum_univ_two, pt2_apply_zero, pt2_apply_one]
              simp only [Nat.cast_zero, zero_add, Nat.cast_inj]; omega
            simp [h0m, h1m, h2m, c₀]
    have hsum1 : (n - 2) * (k - c₁) ≤ ∑ p ∈ E₁, coverMultiplicity Cnb (pt2 p.1 p.2) := by
      calc (n - 2) * (k - c₁) = ∑ _p ∈ E₁, (k - c₁) := by
              rw [Finset.sum_const, hE₁_card, smul_eq_mul]
        _ ≤ _ := Finset.sum_le_sum fun p hp ↦ by
            simp only [E₁, Finset.mem_image, Finset.mem_Ico] at hp
            rcases hp with ⟨x, hx, rfl⟩
            refine hpt_low (x, 0) c₁ (by omega) ?_
            rw [(hbd_decomp C).2 (x, 0)]
            have h0m : pt2 x 0 ∉ H₀ := by simp [H₀, mem_coordHyperplane_iff]; omega
            have h1m : pt2 x 0 ∈ H₁ := by simp [H₁, mem_coordHyperplane_iff]
            have h2m : pt2 x 0 ∉ H₂ := by
              rw [mem_diagHyperplane_iff, Fin.sum_univ_two, pt2_apply_zero, pt2_apply_one]
              simp only [Nat.cast_zero, add_zero, Nat.cast_inj]; omega
            simp [h0m, h1m, h2m, c₁]
    have hsum2 : (n - 2) * (k - c₂) ≤ ∑ p ∈ E₂, coverMultiplicity Cnb (pt2 p.1 p.2) := by
      calc (n - 2) * (k - c₂) = ∑ _p ∈ E₂, (k - c₂) := by
              rw [Finset.sum_const, hE₂_card, smul_eq_mul]
        _ ≤ _ := Finset.sum_le_sum fun p hp ↦ by
            simp only [E₂, Finset.mem_image, Finset.mem_Ico] at hp
            rcases hp with ⟨x, hx, rfl⟩
            refine hpt_low (x, n - 1 - x) c₂ (by omega) ?_
            rw [(hbd_decomp C).2 (x, n - 1 - x)]
            have h0m : pt2 x (n - 1 - x) ∉ H₀ := by simp [H₀, mem_coordHyperplane_iff]; omega
            have h1m : pt2 x (n - 1 - x) ∉ H₁ := by simp [H₁, mem_coordHyperplane_iff]; omega
            have h2m : pt2 x (n - 1 - x) ∈ H₂ := by
              rw [mem_diagHyperplane_iff, Fin.sum_univ_two, pt2_apply_zero, pt2_apply_one]
              exact_mod_cast (by omega : x + (n - 1 - x) = n - 1)
            simp [h0m, h1m, h2m, c₂]
    linarith
  have hE_high : ∑ p ∈ E₀ ∪ E₁ ∪ E₂, coverMultiplicity Cnb (pt2 p.1 p.2) ≤ 2 * Cnb.card := by
    have hgen : ∀ D : Multiset (AffineHyperplane ℝ (Fin 2 → ℝ)),
        (∀ H ∈ D, ¬ IsBoundingHyperplane 2 n H) →
        ∑ p ∈ E₀ ∪ E₁ ∪ E₂, coverMultiplicity D (pt2 p.1 p.2) ≤ 2 * D.card := by
      intro D hD
      induction D using Multiset.induction with
      | empty => simp
      | cons H D ih =>
        have hih := ih fun K hK ↦ hD K (Multiset.mem_cons_of_mem hK)
        have hH := hD H (Multiset.mem_cons_self _ _)
        simp only [coverMultiplicity_cons, Finset.sum_add_distrib, Multiset.card_cons]
        have hle : (∑ p ∈ E₀ ∪ E₁ ∪ E₂, if pt2 p.1 p.2 ∈ H then 1 else 0) ≤ 2 := by
          rw [Finset.sum_boole, Nat.cast_id]
          refine card_nonBounding_inter_boundary_le_two hn hH _ fun p hp ↦ ?_
          rcases Finset.mem_filter.mp hp with ⟨hmem, hpH⟩
          simp only [E₀, E₁, E₂, Finset.mem_union, Finset.mem_image, Finset.mem_Ico] at hmem
          rcases hmem with (⟨y, hy, rfl⟩ | ⟨x, hx, rfl⟩) | ⟨x, hx, rfl⟩ <;>
            exact ⟨by omega, hpH, by omega⟩
        omega
    exact hgen Cnb fun H hH ↦ (Multiset.mem_filter.mp hH).2
  omega

private lemma k3_vertical_lower {n : ℕ} (hn : 1 ≤ n)
    {C : Multiset (AffineHyperplane ℝ (Fin 2 → ℝ))} (hC : IsKCover n 2 3 C)
    (hlt : 4 * C.card < 9 * n) :
    3 * n < 4 * (by classical exact
      (C.filter fun H ↦ H.Parallel (coordHyperplane (0 : Fin 2) 0)).card) := by
  classical
  set qpar : AffineHyperplane ℝ (Fin 2 → ℝ) → Prop :=
    fun H ↦ H.Parallel (coordHyperplane (0 : Fin 2) 0)
  set V := (C.filter qpar).card
  set Vc := (C.filter fun H ↦ ¬ qpar H).card
  have hex0 : ∃ c : ℕ, C.count (coordHyperplane (0 : Fin 2) (c : ℝ)) = 0 := by
    by_contra h
    push Not at h
    have hinj : Function.Injective (fun c : ℕ ↦ coordHyperplane (0 : Fin 2) (c : ℝ)) :=
      fun a b heq ↦ Nat.cast_injective (coordHyperplane_eq_iff.mp heq).2
    have hsub : ((Finset.range (C.card + 1)).image
        (fun c : ℕ ↦ coordHyperplane (0 : Fin 2) (c : ℝ))) ⊆ C.toFinset := by
      intro H hH
      rcases Finset.mem_image.mp hH with ⟨c, _, rfl⟩
      exact Multiset.mem_toFinset.mpr (Multiset.count_pos.mp (Nat.pos_of_ne_zero (h c)))
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ hinj, Finset.card_range] at hcard
    have hle := Multiset.toFinset_card_le C
    omega
  have hex1 : ∃ c : ℕ, C.count (coordHyperplane (0 : Fin 2) (c : ℝ)) ≤ 1 :=
    let ⟨c, hc⟩ := hex0; ⟨c, by omega⟩
  set s := Nat.find hex1
  set t := Nat.find hex0
  have hs_le : C.count (coordHyperplane (0 : Fin 2) (s : ℝ)) ≤ 1 := Nat.find_spec hex1
  have ht_eq : C.count (coordHyperplane (0 : Fin 2) (t : ℝ)) = 0 := Nat.find_spec hex0
  have hst : s ≤ t := Nat.find_min' hex1 (by omega)
  have hV_ge : s + t ≤ V := by
    have hsum_le : ∑ c ∈ Finset.range t, C.count (coordHyperplane (0 : Fin 2) (c : ℝ)) ≤ V := by
      have hsub_ms : ((Finset.range t).val.bind fun c ↦
          Multiset.replicate (C.count (coordHyperplane (0 : Fin 2) (c : ℝ)))
            (coordHyperplane (0 : Fin 2) (c : ℝ))) ≤ C.filter qpar := by
        rw [Multiset.le_iff_count]
        intro H
        by_cases hH : ∃ c < t, H = coordHyperplane (0 : Fin 2) (c : ℝ)
        · rcases hH with ⟨c, hc, rfl⟩
          rw [Multiset.count_filter_of_pos (p := qpar) ((parallel_coordHyperplane_iff).mpr rfl)]
          have hcnt : ∀ S : Finset ℕ, Multiset.count (coordHyperplane (0 : Fin 2) (c : ℝ))
              (S.val.bind fun d ↦
                Multiset.replicate (C.count (coordHyperplane (0 : Fin 2) (d : ℝ)))
                  (coordHyperplane (0 : Fin 2) (d : ℝ))) =
              ∑ d ∈ S,
                if coordHyperplane (0 : Fin 2) (d : ℝ) = coordHyperplane (0 : Fin 2) (c : ℝ)
                then C.count (coordHyperplane (0 : Fin 2) (d : ℝ)) else 0 := fun S ↦ by
            induction S using Finset.induction_on with
            | empty => simp
            | insert a S ha ih =>
              rw [Finset.insert_val_of_notMem ha, Multiset.cons_bind, Multiset.count_add, ih,
                Multiset.count_replicate, Finset.sum_insert ha]
          have hcongr : ∀ d ∈ Finset.range t,
              (if coordHyperplane (0 : Fin 2) (d : ℝ) = coordHyperplane (0 : Fin 2) (c : ℝ)
                then C.count (coordHyperplane (0 : Fin 2) (d : ℝ)) else 0) =
              if d = c then C.count (coordHyperplane (0 : Fin 2) (d : ℝ)) else 0 := fun d _ ↦ by
            simp [coordHyperplane_eq_iff, Nat.cast_inj]
          rw [hcnt, Finset.sum_congr rfl hcongr, Finset.sum_ite_eq',
            ite_eq_left (Finset.mem_range.mpr hc)]
        · have hcnt0 : Multiset.count H ((Finset.range t).val.bind fun d ↦
              Multiset.replicate (C.count (coordHyperplane (0 : Fin 2) (d : ℝ)))
                (coordHyperplane (0 : Fin 2) (d : ℝ))) = 0 := by
            rw [Multiset.count_eq_zero, Multiset.mem_bind]
            rintro ⟨d, hd, hmem⟩
            exact hH ⟨d, Finset.mem_range.mp hd, (Multiset.mem_replicate.mp hmem).2⟩
          rw [hcnt0]; exact Nat.zero_le _
      have hcard := Multiset.card_le_card hsub_ms
      rwa [card_bind_replicate] at hcard
    have hsplit : Finset.range t = Finset.range s ∪ Finset.Ico s t := by
      ext c; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
    have hdisj : Disjoint (Finset.range s) (Finset.Ico s t) :=
      Finset.disjoint_left.mpr fun c h1 h2 ↦ by
        simp only [Finset.mem_range, Finset.mem_Ico] at h1 h2; omega
    have hlow : s + t ≤ ∑ c ∈ Finset.range t, C.count (coordHyperplane (0 : Fin 2) (c : ℝ)) := by
      rw [hsplit, Finset.sum_union hdisj]
      have h1 : 2 * s ≤ ∑ c ∈ Finset.range s, C.count (coordHyperplane (0 : Fin 2) (c : ℝ)) := by
        calc 2 * s = ∑ _c ∈ Finset.range s, 2 := by simp [mul_comm]
          _ ≤ _ := Finset.sum_le_sum fun c hc ↦ by
              have hnot := Nat.find_min hex1 (Finset.mem_range.mp hc); omega
      have h2 : t - s ≤ ∑ c ∈ Finset.Ico s t, C.count (coordHyperplane (0 : Fin 2) (c : ℝ)) := by
        calc t - s = ∑ _c ∈ Finset.Ico s t, 1 := by simp
          _ ≤ _ := Finset.sum_le_sum fun c hc ↦ by
              have hnot := Nat.find_min hex0 (Finset.mem_Ico.mp hc).2; omega
      omega
    exact hlow.trans hsum_le
  by_cases htn : n ≤ t
  · omega
  · have hsp : V + Vc = C.card := by
      have h := congrArg Multiset.card (Multiset.filter_add_not qpar C)
      rwa [Multiset.card_add] at h
    have hs_sl : 2 * (n - s) ≤ Vc := by
      have h := obs_slice_coord (s := s) (0 : Fin 2) hC
      rw [coverNum_dim_one] at h
      exact (Nat.mul_le_mul_right _
        (by omega : 2 ≤ 3 - C.count (coordHyperplane (0 : Fin 2) (s : ℝ)))).trans h
    have ht_sl : 3 * (n - t) ≤ Vc := by
      have h := obs_slice_coord (s := t) (0 : Fin 2) hC
      rwa [coverNum_dim_one, ht_eq, Nat.sub_zero] at h
    omega

/-! ### 3. Theorem `2int`: Exact Values for $k \in \{1, 2, 3, 4\}$ -/

/-- Theorem `2int` ($k = 1$, `arXiv:2307.13257v1` line 375): $f(n, 2, 1) = n$ for all $n \ge 2$. -/
theorem thm_2int_k1 {n : ℕ} (hn : 2 ≤ n) : coverNum n 2 1 = n := by
  apply le_antisymm (by simpa using coverNum_le_mul n Nat.zero_lt_two 1)
  induction n, hn using Nat.le_induction with
  | base =>
    have h := mul_fractionalCoverNum_le_coverNum 2 Nat.zero_lt_two 1
    have hf := thm_20mod3_a 0; norm_num at hf h
    by_contra hlt
    have hle : (coverNum 2 2 1 : ℝ) ≤ 1 := by exact_mod_cast (by omega : coverNum 2 2 1 ≤ 1)
    linarith
  | succ m hm ih =>
    refine le_coverNum Nat.zero_lt_two fun C hC ↦ ?_
    classical
    by_cases hbd : ∃ H, IsBoundingHyperplane 2 (m + 1) H ∧ 1 ≤ C.count H
    · rcases hbd with ⟨H, hH, hcnt⟩
      have h := obs_boundary (α := 1) (β := 0) (by omega)
        (by simpa using (by exact_mod_cast ih : (m : ℝ) ≤ (coverNum m 2 1 : ℝ)))
        hH hC (by exact_mod_cast hcnt)
      have h' : ((m + 1 : ℕ) : ℝ) ≤ (C.card : ℝ) := by simpa using h
      exact_mod_cast h'
    · push Not at hbd
      have hbd0 : IsBoundingHyperplane 2 (m + 1) (coordHyperplane (0 : Fin 2) 0) :=
        isBoundingHyperplane_iff.mpr ⟨by omega, Or.inl ⟨0, rfl⟩⟩
      have hnot : coordHyperplane (0 : Fin 2) 0 ∉ C := by
        rw [← Multiset.count_eq_zero]; have := hbd _ hbd0; omega
      have h := obs_d_sub_two (d := 1) hbd0 hC hnot
      simpa [coverNum_dim_one] using h

/-- Theorem `2int` ($k = 1$, standard covers): $f_{\mathrm{std}}(n, 2, 1) = n$ for all $n \ge 2$. -/
theorem thm_2int_k1_std {n : ℕ} (hn : 2 ≤ n) : stdCoverNum n 2 1 = n := by
  apply le_antisymm
  · exact (stdCoverNum_le_card (isStdKCover_trivialStdKCover n Nat.zero_lt_two 1)).trans
      (by simp [card_trivialStdKCover])
  · calc n = coverNum n 2 1 := (thm_2int_k1 hn).symm
      _ ≤ stdCoverNum n 2 1 := coverNum_le_stdCoverNum n Nat.zero_lt_two 1

private lemma stdCoverNum_k2_upper (n : ℕ) : stdCoverNum n 2 2 ≤ (3 * n + 1) / 2 := by
  let m₀ : ℕ → ℕ := fun i ↦ if i < (n + 1) / 2 then 1 else 0
  let m₂ : ℕ → ℕ := fun i ↦ if i < n / 2 then 1 else 0
  have hcov : IsStdKCover n 2 2 (mkStdCover2 n m₀ m₀ m₂) := isStdKCover_mkStdCover2 fun a b hab ↦ by
    dsimp only [m₀, m₂]; split_ifs <;> omega
  refine (stdCoverNum_le_card hcov).trans ?_
  rw [card_mkStdCover2]
  have hs0 : ∑ c ∈ Finset.range n, m₀ c = (n + 1) / 2 := by
    dsimp only [m₀]; rw [Finset.sum_boole, Nat.cast_id]
    rw [show (Finset.range n).filter (fun c ↦ c < (n + 1) / 2) = Finset.range ((n + 1) / 2) by
      ext c; simp only [Finset.mem_filter, Finset.mem_range]; omega, Finset.card_range]
  have hs2 : ∑ c ∈ Finset.range n, m₂ c = n / 2 := by
    dsimp only [m₂]; rw [Finset.sum_boole, Nat.cast_id]
    rw [show (Finset.range n).filter (fun c ↦ c < n / 2) = Finset.range (n / 2) by
      ext c; simp only [Finset.mem_filter, Finset.mem_range]; omega, Finset.card_range]
  rw [hs0, hs2]; omega

/-- Theorem `2int` ($k = 2$, `arXiv:2307.13257v1` line 375):
$f(n, 2, 2) = \lceil 3n / 2 \rceil$ for all $n \ge 2$. -/
theorem thm_2int_k2 {n : ℕ} (hn : 2 ≤ n) : coverNum n 2 2 = ⌈3 * (n : ℝ) / 2⌉₊ := by
  rw [nat_ceil_three_halves]
  apply le_antisymm ((coverNum_le_stdCoverNum n Nat.zero_lt_two 2).trans (stdCoverNum_k2_upper n))
  induction n, hn using Nat.le_induction with
  | base =>
    have h := mul_fractionalCoverNum_le_coverNum 2 Nat.zero_lt_two 2
    have hf := thm_20mod3_a 0; norm_num at hf h
    exact_mod_cast (by linarith : (3 : ℝ) ≤ (coverNum 2 2 2 : ℝ))
  | succ m hm ih =>
    by_cases hm2 : m = 2
    · subst hm2
      have h := mul_fractionalCoverNum_le_coverNum 3 Nat.zero_lt_two 2
      have hf := thm_20mod3_b 0; norm_num at hf h
      by_contra hlt; norm_num at hlt
      have hle : (coverNum 3 2 2 : ℝ) ≤ 4 := by exact_mod_cast (by omega : coverNum 3 2 2 ≤ 4)
      linarith
    · refine le_coverNum Nat.zero_lt_two fun C hC ↦ ?_
      classical
      by_cases hbd : ∃ H, IsBoundingHyperplane 2 (m + 1) H ∧ 2 ≤ C.count H
      · rcases hbd with ⟨H, hH, hcnt⟩
        have hind : (3 / 2 : ℝ) * (m : ℝ) + 0 ≤ (coverNum m 2 2 : ℝ) := by
          have h1 : (3 * m : ℝ) ≤ 2 * ((3 * m + 1) / 2 : ℕ) := by
            exact_mod_cast (by omega : 3 * m ≤ 2 * ((3 * m + 1) / 2))
          have h2 : (((3 * m + 1) / 2 : ℕ) : ℝ) ≤ (coverNum m 2 2 : ℝ) := by exact_mod_cast ih
          linarith
        have hcntR : (3 / 2 : ℝ) ≤ ((C.count H : ℕ) : ℝ) := by
          have h2 : (2 : ℝ) ≤ ((C.count H : ℕ) : ℝ) := by exact_mod_cast hcnt
          linarith
        have h := obs_boundary (α := 3 / 2) (β := 0) (by omega) (by simpa using hind) hH hC hcntR
        push_cast at h
        have h' : 3 * (m + 1) ≤ 2 * C.card := by
          have hR : ((3 * (m + 1) : ℕ) : ℝ) ≤ ((2 * C.card : ℕ) : ℝ) := by push_cast; linarith
          exact_mod_cast hR
        omega
      · push Not at hbd
        have hdc := two_dim_boundary_double_count (by omega : 2 ≤ m + 1) hC
        set c₀ := C.count (coordHyperplane (0 : Fin 2) 0)
        set c₁ := C.count (coordHyperplane (1 : Fin 2) 0)
        set c₂ := C.count (diagHyperplane Nat.zero_lt_two ((m + 1 - 1 : ℕ) : ℝ))
        have hc0 : c₀ ≤ 1 := by
          have := hbd _ (isBoundingHyperplane_iff.mpr ⟨by omega, Or.inl ⟨0, rfl⟩⟩); omega
        have hc1 : c₁ ≤ 1 := by
          have := hbd _ (isBoundingHyperplane_iff.mpr ⟨by omega, Or.inl ⟨1, rfl⟩⟩); omega
        have hc2 : c₂ ≤ 1 := by
          have := hbd _ (isBoundingHyperplane_iff.mpr ⟨by omega, Or.inr ⟨Nat.zero_lt_two, rfl⟩⟩)
          omega
        dsimp only at hdc
        have hsub : m + 1 - 2 = m - 1 := by omega
        rw [hsub] at hdc
        have hZ : (2 : ℤ) * ((c₀ : ℤ) + (c₁ : ℤ) + (c₂ : ℤ)) +
            ((m : ℤ) - 1) * ((2 - (c₀ : ℤ)) + (2 - (c₁ : ℤ)) + (2 - (c₂ : ℤ))) ≤
            2 * (C.card : ℤ) := by
          have hnat : ((2 * (c₀ + c₁ + c₂) +
              (m - 1) * ((2 - c₀) + (2 - c₁) + (2 - c₂)) : ℕ) : ℤ) ≤ ((2 * C.card : ℕ) : ℤ) := by
            exact_mod_cast hdc
          push_cast [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_sub (by omega : c₀ ≤ 2),
            Nat.cast_sub (by omega : c₁ ≤ 2), Nat.cast_sub (by omega : c₂ ≤ 2)] at hnat
          exact hnat
        have hm3Z : (3 : ℤ) ≤ (m : ℤ) := by omega
        have hsumZ : (c₀ : ℤ) + (c₁ : ℤ) + (c₂ : ℤ) ≤ 3 := by omega
        have h3 : (3 * (m + 1) : ℤ) ≤ 2 * (C.card : ℤ) := by nlinarith
        omega

/-- Theorem `2int` ($k = 2$, standard covers):
$f_{\mathrm{std}}(n, 2, 2) = \lceil 3n / 2 \rceil$ for all $n \ge 2$. -/
theorem thm_2int_k2_std {n : ℕ} (hn : 2 ≤ n) : stdCoverNum n 2 2 = ⌈3 * (n : ℝ) / 2⌉₊ := by
  apply le_antisymm
  · rw [nat_ceil_three_halves]; exact stdCoverNum_k2_upper n
  · calc ⌈3 * (n : ℝ) / 2⌉₊ = coverNum n 2 2 := (thm_2int_k2 hn).symm
      _ ≤ stdCoverNum n 2 2 := coverNum_le_stdCoverNum n Nat.zero_lt_two 2

private lemma stdCoverNum_k3_upper {n : ℕ} (hn : 2 ≤ n) :
    stdCoverNum n 2 3 ≤ (9 * n + 3) / 4 := by
  let a₂ := (n - 2) / 4 + 1
  let a₁ := (n - 1) / 2 + 1
  let c₂ := n / 4
  let c₁ := if n % 4 = 1 then n / 2 + 1 else n / 2
  let m₀ : ℕ → ℕ := fun i ↦ (if i < a₂ then 1 else 0) + (if i < a₁ then 1 else 0)
  let m₂ : ℕ → ℕ := fun i ↦ (if i < c₂ then 1 else 0) + (if i < c₁ then 1 else 0)
  have hcov : IsStdKCover n 2 3 (mkStdCover2 n m₀ m₀ m₂) := isStdKCover_mkStdCover2 fun a b hab ↦ by
    dsimp only [m₀, m₂, a₂, a₁, c₂, c₁]; split_ifs <;> omega
  refine (stdCoverNum_le_card hcov).trans ?_
  rw [card_mkStdCover2]
  have hsum_ind : ∀ B : ℕ, B ≤ n → ∑ i ∈ Finset.range n, (if i < B then 1 else 0) = B :=
    fun B hB ↦ by
      rw [Finset.sum_boole, Nat.cast_id]
      rw [show (Finset.range n).filter (fun i ↦ i < B) = Finset.range B by
        ext i; simp only [Finset.mem_filter, Finset.mem_range]; omega, Finset.card_range]
  have hs0 : ∑ i ∈ Finset.range n, m₀ i = a₂ + a₁ := by
    dsimp only [m₀]; rw [Finset.sum_add_distrib, hsum_ind a₂ (by omega), hsum_ind a₁ (by omega)]
  have hs2 : ∑ i ∈ Finset.range n, m₂ i = c₂ + c₁ := by
    dsimp only [m₂]; rw [Finset.sum_add_distrib, hsum_ind c₂ (by omega),
      hsum_ind c₁ (by dsimp only [c₁]; split_ifs <;> omega)]
  rw [hs0, hs2]
  simp only [a₂, a₁, c₂, c₁]
  obtain ⟨q, hq | hq | hq | hq⟩ :
      ∃ q, n = 4 * q ∨ n = 4 * q + 1 ∨ n = 4 * q + 2 ∨ n = 4 * q + 3 := ⟨n / 4, by omega⟩
  · subst hq; rw [ite_eq_right (by omega)]; omega
  · subst hq; rw [ite_eq_left (by omega)]; omega
  · subst hq; rw [ite_eq_right (by omega)]; omega
  · subst hq; rw [ite_eq_right (by omega)]; omega

/-- Theorem `2int` ($k = 3$, `arXiv:2307.13257v1` line 375):
$f(n, 2, 3) = \lceil 9n / 4 \rceil$ for all $n \ge 2$. -/
theorem thm_2int_k3 {n : ℕ} (hn : 2 ≤ n) : coverNum n 2 3 = ⌈9 * (n : ℝ) / 4⌉₊ := by
  rw [nat_ceil_nine_quarters]
  apply le_antisymm ((coverNum_le_stdCoverNum n Nat.zero_lt_two 3).trans (stdCoverNum_k3_upper hn))
  refine le_coverNum Nat.zero_lt_two fun C hC ↦ ?_
  classical
  by_contra hlt
  have hlt4 : 4 * C.card < 9 * n := by omega
  have h0 := k3_vertical_lower (by omega) hC hlt4
  have h1 : 3 * n < 4 * (C.filter fun H ↦ H.Parallel (coordHyperplane (1 : Fin 2) 0)).card := by
    let e := swapCoordEquiv (0 : Fin 2) (1 : Fin 2)
    let C₁ := C.map (AffineHyperplane.map e)
    have hC₁ : IsKCover n 2 3 C₁ := by
      rw [isKCover_iff]
      intro p hp
      have hmem : e p ∈ triangularGrid 2 n := (swapCoordEquiv_mem_triangularGrid_iff 0 1 p).mpr hp
      have hmul := coverMultiplicity_map_affineEquiv e C (e p)
      have hinv : e (e p) = p := by
        simpa [e] using (swapCoordEquiv (0 : Fin 2) 1).apply_symm_apply p
      rw [hinv] at hmul; rw [hmul]; exact isKCover_iff.mp hC _ hmem
    have hcard₁ : C₁.card = C.card := Multiset.card_map _ _
    have hv := k3_vertical_lower (by omega) hC₁ (hcard₁ ▸ hlt4)
    have hmap1 : (coordHyperplane (1 : Fin 2) 0).map e = coordHyperplane (0 : Fin 2) 0 := by
      ext x; simp [AffineHyperplane.mem_map_iff, e]
    have hfilt : (C₁.filter fun H ↦ H.Parallel (coordHyperplane (0 : Fin 2) 0)).card =
        (C.filter fun H ↦ H.Parallel (coordHyperplane (1 : Fin 2) 0)).card := by
      simp only [C₁, Multiset.filter_map, Multiset.card_map]
      congr 1
      refine Multiset.filter_congr fun H _ ↦ ?_
      simp only [Function.comp_apply, ← hmap1, AffineHyperplane.parallel_map_iff]
    rwa [hfilt] at hv
  have h2 : 3 * n <
      4 * (C.filter fun H ↦ H.Parallel (diagHyperplane Nat.zero_lt_two 0)).card := by
    let e := baryFlipEquiv n (0 : Fin 2)
    let C₂ := C.map (AffineHyperplane.map e)
    have hC₂ : IsKCover n 2 3 C₂ := baryFlipEquiv_isKCover (by omega) 0 hC
    have hcard₂ : C₂.card = C.card := Multiset.card_map _ _
    have hv := k3_vertical_lower (by omega) hC₂ (hcard₂ ▸ hlt4)
    have hmap2 : (diagHyperplane Nat.zero_lt_two ((n - 1 : ℕ) : ℝ)).map e =
        coordHyperplane (0 : Fin 2) 0 := by
      rw [baryFlipEquiv_map_diagHyperplane _ 0]; simp
    have hfilt : (C₂.filter fun H ↦ H.Parallel (coordHyperplane (0 : Fin 2) 0)).card =
        (C.filter fun H ↦ H.Parallel (diagHyperplane Nat.zero_lt_two 0)).card := by
      simp only [C₂, Multiset.filter_map, Multiset.card_map]
      congr 1
      refine Multiset.filter_congr fun H _ ↦ ?_
      simp only [Function.comp_apply, ← hmap2, AffineHyperplane.parallel_map_iff]
      exact ⟨fun h ↦ h.trans (parallel_diagHyperplane _ _ _),
        fun h ↦ h.trans (parallel_diagHyperplane _ _ _)⟩
    rwa [hfilt] at hv
  have hsum_le : (C.filter fun H ↦ H.Parallel (coordHyperplane (0 : Fin 2) 0)).card +
      (C.filter fun H ↦ H.Parallel (coordHyperplane (1 : Fin 2) 0)).card +
      (C.filter fun H ↦ H.Parallel (diagHyperplane Nat.zero_lt_two 0)).card ≤ C.card := by
    have hgen : ∀ D : Multiset (AffineHyperplane ℝ (Fin 2 → ℝ)),
        (D.filter fun H ↦ H.Parallel (coordHyperplane (0 : Fin 2) 0)).card +
        (D.filter fun H ↦ H.Parallel (coordHyperplane (1 : Fin 2) 0)).card +
        (D.filter fun H ↦ H.Parallel (diagHyperplane Nat.zero_lt_two 0)).card ≤ D.card := by
      intro D
      induction D using Multiset.induction with
      | empty => simp
      | cons H D ih =>
        have hstep : ∀ (P : AffineHyperplane ℝ (Fin 2 → ℝ) → Prop) [DecidablePred P],
            ((H ::ₘ D).filter P).card = (D.filter P).card + if P H then 1 else 0 := fun P _ ↦ by
          by_cases hPH : P H
          · rw [Multiset.filter_cons_of_pos _ hPH, Multiset.card_cons, ite_eq_left hPH]
          · rw [Multiset.filter_cons_of_neg _ hPH, ite_eq_right hPH, add_zero]
        rw [hstep, hstep, hstep, Multiset.card_cons]
        have hmut : (if H.Parallel (coordHyperplane (0 : Fin 2) 0) then 1 else 0) +
            (if H.Parallel (coordHyperplane (1 : Fin 2) 0) then 1 else 0) +
            (if H.Parallel (diagHyperplane Nat.zero_lt_two 0) then 1 else 0) ≤ 1 := by
          by_cases hp0 : H.Parallel (coordHyperplane (0 : Fin 2) 0) <;>
          by_cases hp1 : H.Parallel (coordHyperplane (1 : Fin 2) 0) <;>
          by_cases hp2 : H.Parallel (diagHyperplane Nat.zero_lt_two 0) <;>
          simp only [hp0, hp1, hp2, ↓reduceIte]
          · exact absurd (hp0.symm.trans hp1) (by simp [parallel_coordHyperplane_iff])
          · exact absurd (hp0.symm.trans hp1) (by simp [parallel_coordHyperplane_iff])
          · exact absurd (hp0.symm.trans hp2)
              (not_parallel_coordHyperplane_diagHyperplane le_rfl 0 0 0)
          · omega
          · exact absurd (hp1.symm.trans hp2)
              (not_parallel_coordHyperplane_diagHyperplane le_rfl 1 0 0)
          · omega
          · omega
          · omega
        omega
    exact hgen C
  omega

/-- Theorem `2int` ($k = 3$, standard covers):
$f_{\mathrm{std}}(n, 2, 3) = \lceil 9n / 4 \rceil$ for all $n \ge 2$. -/
theorem thm_2int_k3_std {n : ℕ} (hn : 2 ≤ n) : stdCoverNum n 2 3 = ⌈9 * (n : ℝ) / 4⌉₊ := by
  apply le_antisymm
  · rw [nat_ceil_nine_quarters]; exact stdCoverNum_k3_upper hn
  · calc ⌈9 * (n : ℝ) / 4⌉₊ = coverNum n 2 3 := (thm_2int_k3 hn).symm
      _ ≤ stdCoverNum n 2 3 := coverNum_le_stdCoverNum n Nat.zero_lt_two 3

private lemma stdCoverNum_k4_upper {n : ℕ} (hn : 2 ≤ n) : stdCoverNum n 2 4 ≤ 3 * n := by
  let a₂ := (n - 1) / 3 + 1
  let a₁ := (2 * n) / 3
  let m : ℕ → ℕ := fun i ↦ (if i < a₂ then 1 else 0) + (if i < a₁ then 1 else 0)
  have hcov : IsStdKCover n 2 4 (mkStdCover2 n m m m) := isStdKCover_mkStdCover2 fun a b hab ↦ by
    dsimp only [m, a₂, a₁]; split_ifs <;> omega
  refine (stdCoverNum_le_card hcov).trans ?_
  rw [card_mkStdCover2]
  have hsum_ind : ∀ B : ℕ, B ≤ n → ∑ i ∈ Finset.range n, (if i < B then 1 else 0) = B :=
    fun B hB ↦ by
      rw [Finset.sum_boole, Nat.cast_id]
      rw [show (Finset.range n).filter (fun i ↦ i < B) = Finset.range B by
        ext i; simp only [Finset.mem_filter, Finset.mem_range]; omega, Finset.card_range]
  have hs : ∑ i ∈ Finset.range n, m i = a₂ + a₁ := by
    dsimp only [m]; rw [Finset.sum_add_distrib, hsum_ind a₂ (by omega), hsum_ind a₁ (by omega)]
  rw [hs]; dsimp only [a₂, a₁]; omega

/-- Theorem `2int` ($k = 4$, `arXiv:2307.13257v1` line 375): $f(n, 2, 4) = 3n$ for all $n \ge 2$. -/
theorem thm_2int_k4 {n : ℕ} (hn : 2 ≤ n) : coverNum n 2 4 = 3 * n := by
  apply le_antisymm ((coverNum_le_stdCoverNum n Nat.zero_lt_two 4).trans (stdCoverNum_k4_upper hn))
  induction n, hn using Nat.le_induction with
  | base =>
    have h := mul_fractionalCoverNum_le_coverNum 2 Nat.zero_lt_two 4
    have hf := thm_20mod3_a 0; norm_num at hf h
    exact_mod_cast (by linarith : (6 : ℝ) ≤ (coverNum 2 2 4 : ℝ))
  | succ m hm ih =>
    by_cases hm5 : m < 5
    · have hbase : ∀ r ∈ ({3, 4, 5} : Finset ℕ), 3 * r ≤ coverNum r 2 4 := fun r hr ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hr
        rcases hr with rfl | rfl | rfl
        · have h := mul_fractionalCoverNum_le_coverNum 3 Nat.zero_lt_two 4
          have hf := thm_20mod3_b 0; norm_num at hf h
          exact_mod_cast (by linarith : (9 : ℝ) ≤ (coverNum 3 2 4 : ℝ))
        · have h := mul_fractionalCoverNum_le_coverNum 4 Nat.zero_lt_two 4
          have hf := thm_1mod3 1; norm_num at hf h
          exact_mod_cast (by linarith : (12 : ℝ) ≤ (coverNum 4 2 4 : ℝ))
        · have h := mul_fractionalCoverNum_le_coverNum 5 Nat.zero_lt_two 4
          have hf := thm_20mod3_a 1; norm_num at hf h
          by_contra hlt
          have hle : (coverNum 5 2 4 : ℝ) ≤ 14 := by exact_mod_cast (by omega : coverNum 5 2 4 ≤ 14)
          linarith
      exact hbase (m + 1) (by simp; omega)
    · refine le_coverNum Nat.zero_lt_two fun C hC ↦ ?_
      classical
      by_cases hbd : ∃ H, IsBoundingHyperplane 2 (m + 1) H ∧ 3 ≤ C.count H
      · rcases hbd with ⟨H, hH, hcnt⟩
        have h := obs_boundary (α := 3) (β := 0) (by omega)
          (by simpa using (by exact_mod_cast ih : 3 * (m : ℝ) ≤ (coverNum m 2 4 : ℝ)))
          hH hC (by exact_mod_cast hcnt)
        push_cast at h
        have h' : ((3 * (m + 1) : ℕ) : ℝ) ≤ (C.card : ℝ) := by push_cast; linarith
        exact_mod_cast h'
      · push Not at hbd
        have hdc := two_dim_boundary_double_count (by omega : 2 ≤ m + 1) hC
        set c₀ := C.count (coordHyperplane (0 : Fin 2) 0)
        set c₁ := C.count (coordHyperplane (1 : Fin 2) 0)
        set c₂ := C.count (diagHyperplane Nat.zero_lt_two ((m + 1 - 1 : ℕ) : ℝ))
        have hc0 : c₀ ≤ 2 := by
          have := hbd _ (isBoundingHyperplane_iff.mpr ⟨by omega, Or.inl ⟨0, rfl⟩⟩); omega
        have hc1 : c₁ ≤ 2 := by
          have := hbd _ (isBoundingHyperplane_iff.mpr ⟨by omega, Or.inl ⟨1, rfl⟩⟩); omega
        have hc2 : c₂ ≤ 2 := by
          have := hbd _ (isBoundingHyperplane_iff.mpr ⟨by omega, Or.inr ⟨Nat.zero_lt_two, rfl⟩⟩)
          omega
        dsimp only at hdc
        have hsub : m + 1 - 2 = m - 1 := by omega
        rw [hsub] at hdc
        have hZ : (2 : ℤ) * ((c₀ : ℤ) + (c₁ : ℤ) + (c₂ : ℤ)) +
            ((m : ℤ) - 1) * ((4 - (c₀ : ℤ)) + (4 - (c₁ : ℤ)) + (4 - (c₂ : ℤ))) ≤
            2 * (C.card : ℤ) := by
          have hnat : ((2 * (c₀ + c₁ + c₂) +
              (m - 1) * ((4 - c₀) + (4 - c₁) + (4 - c₂)) : ℕ) : ℤ) ≤ ((2 * C.card : ℕ) : ℤ) := by
            exact_mod_cast hdc
          push_cast [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_sub (by omega : c₀ ≤ 4),
            Nat.cast_sub (by omega : c₁ ≤ 4), Nat.cast_sub (by omega : c₂ ≤ 4)] at hnat
          exact hnat
        have hm5Z : (5 : ℤ) ≤ (m : ℤ) := by omega
        have hsumZ : (c₀ : ℤ) + (c₁ : ℤ) + (c₂ : ℤ) ≤ 6 := by omega
        have h6 : (6 * (m + 1) : ℤ) ≤ 2 * (C.card : ℤ) := by nlinarith
        omega

/-- Theorem `2int` ($k = 4$, standard covers):
$f_{\mathrm{std}}(n, 2, 4) = 3n$ for all $n \ge 2$. -/
theorem thm_2int_k4_std {n : ℕ} (hn : 2 ≤ n) : stdCoverNum n 2 4 = 3 * n := by
  apply le_antisymm (stdCoverNum_k4_upper hn)
  calc 3 * n = coverNum n 2 4 := (thm_2int_k4 hn).symm
    _ ≤ stdCoverNum n 2 4 := coverNum_le_stdCoverNum n Nat.zero_lt_two 4

/-- Combined Theorem `2int` (`arXiv:2307.13257v1` line 375): exact 2D integer covering numbers
$f(n, 2, k)$ for $k \in \{1, 2, 3, 4\}$ and all $n \ge 2$. -/
theorem thm_2int {n : ℕ} (hn : 2 ≤ n) :
    coverNum n 2 1 = n ∧ coverNum n 2 2 = ⌈3 * (n : ℝ) / 2⌉₊ ∧
      coverNum n 2 3 = ⌈9 * (n : ℝ) / 4⌉₊ ∧ coverNum n 2 4 = 3 * n :=
  ⟨thm_2int_k1 hn, thm_2int_k2 hn, thm_2int_k3 hn, thm_2int_k4 hn⟩

end

end Papers.arxiv_2307_13257
