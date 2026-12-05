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

public import Papers.arxiv_2307_13257.Symmetry

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Cast.Order.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Shared Infrastructure for 2D Fractional Covering (`arXiv:2307.13257v1`)

Shared 2D fractional-covering machinery supporting `Fractional2D.lean`:

- Symmetric linear-weight standard fractional covers (`symStdCover`,
  `fractionalCoverNum_le_symStdCover`).
- Classification of affine lines in $\mathbb{R}^2$ (`classify_affineHyperplane_two`) and the
  $S_3$-symmetric barycentric mass lower bound (`le_fractionalCoverNum_of_symmBaryMass`).
- Non-standard line geometry: strict convex barycentric triples (`exists_strict_convex_triple`),
  triangle-boundary intersection (`card_boundary_inter_nonStd_le_two`), boundary/interior card
  lower bound (`nonStd_card_gt_of_bd_int`), and the pigeonhole slope-1 + barycentric-flip
  contradiction (`nonStd_eq_neg_of_box_inter`, `nonStd_line_sum_le_one_of_box`).

## Main declarations

- `fractionalCoverNum_le_symStdCover`: upper bound from the symmetric linear-weight standard
  fractional cover of $T_2(n)$.
- `le_fractionalCoverNum_of_symmBaryMass`: $S_3$-symmetric barycentric mass lower bound reducing
  all standard lines to vertical lines.
- `card_boundary_inter_nonStd_le_two`: any non-standard line meets the boundary of $T_2(n)$ in at
  most $2$ grid points.
- `nonStd_line_sum_le_one_of_box`: slope-1 pigeonhole + barycentric-flip contradiction for
  non-standard lines.

## Source correspondence

- `arXiv:2307.13257v1` Section 2.1 (`fractional`, lines 112–363).
-/

namespace Papers.arxiv_2307_13257

open HyperplaneArrangement
open scoped BigOperators

public section

/-! ### 1. Interval Sum Helpers -/

/-- Closed form for `2 * ∑ i ∈ [a, b), (c * i + d)`. -/
lemma two_mul_sum_Ico_linear (a b : ℕ) (hab : a ≤ b) (c d : ℝ) :
    2 * ∑ i ∈ Finset.Ico a b, (c * (i : ℝ) + d) =
      ((b : ℝ) - (a : ℝ)) * (c * ((a : ℝ) + (b : ℝ) - 1) + 2 * d) := by
  induction b with
  | zero =>
    obtain rfl : a = 0 := by omega
    simp
  | succ k ih =>
    by_cases hak : a ≤ k
    · have hsplit : Finset.Ico a (k + 1) = insert k (Finset.Ico a k) := by
        ext i; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
      rw [hsplit, Finset.sum_insert (by simp only [Finset.mem_Ico]; omega), mul_add, ih hak]
      push_cast; ring
    · obtain rfl : a = k + 1 := by omega
      simp

/-- Split a sum over `Finset.range c` into `[0, a)`, `[a, b)`, and `[b, c)`. -/
lemma sum_range_split_three {α : Type*} [AddCommMonoid α] (a b c : ℕ)
    (hab : a ≤ b) (hbc : b ≤ c) (f : ℕ → α) :
    ∑ y ∈ Finset.range c, f y =
      (∑ y ∈ Finset.Ico 0 a, f y) + (∑ y ∈ Finset.Ico a b, f y) +
        (∑ y ∈ Finset.Ico b c, f y) := by
  have hu : Finset.range c = Finset.Ico 0 a ∪ Finset.Ico a b ∪ Finset.Ico b c := by
    ext y; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
  rw [hu]
  repeat' rw [Finset.sum_union (Finset.disjoint_left.mpr fun y h1 h2 ↦ by
    simp only [Finset.mem_union, Finset.mem_Ico] at h1 h2; omega)]

/-- Split `Finset.range e` into five intervals and two singletons at `a` and `d`. -/
lemma sum_range_split_seven {α : Type*} [AddCommMonoid α] (a b c d e : ℕ)
    (h1 : a + 1 ≤ b) (h2 : b ≤ c) (h3 : c ≤ d) (h4 : d + 1 ≤ e) (f : ℕ → α) :
    ∑ y ∈ Finset.range e, f y =
      (∑ y ∈ Finset.Ico 0 a, f y) + f a + (∑ y ∈ Finset.Ico (a + 1) b, f y) +
      (∑ y ∈ Finset.Ico b c, f y) + (∑ y ∈ Finset.Ico c d, f y) + f d +
      (∑ y ∈ Finset.Ico (d + 1) e, f y) := by
  have hu : Finset.range e =
      Finset.Ico 0 a ∪ {a} ∪ Finset.Ico (a + 1) b ∪ Finset.Ico b c ∪
      Finset.Ico c d ∪ {d} ∪ Finset.Ico (d + 1) e := by
    ext y
    simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico, Finset.mem_singleton]; omega
  rw [hu]
  repeat' rw [Finset.sum_union (Finset.disjoint_left.mpr fun y x1 x2 ↦ by
    simp only [Finset.mem_union, Finset.mem_Ico, Finset.mem_singleton] at x1 x2; omega)]
  simp only [Finset.sum_singleton]

/-- Reindex a sum over `Finset.Ico a b` via the order-reversing bijection `y ↦ C - y`. -/
lemma sum_Ico_bij_rev {a b C : ℕ} (f g : ℕ → ℝ) (hab : a ≤ b) (hC : b ≤ C + 1)
    (h : ∀ y ∈ Finset.Ico a b, f y = g (C - y)) :
    ∑ y ∈ Finset.Ico a b, f y = ∑ i ∈ Finset.Ico (C + 1 - b) (C + 1 - a), g i := by
  refine Finset.sum_bij (fun y _ ↦ C - y)
    (fun y hy ↦ by simp only [Finset.mem_Ico] at hy ⊢; omega)
    (fun y₁ hy₁ y₂ hy₂ heq ↦ by simp only [Finset.mem_Ico] at hy₁ hy₂; omega)
    (fun i hi ↦ by
      simp only [Finset.mem_Ico] at hi; exact ⟨C - i, Finset.mem_Ico.mpr (by omega), by omega⟩) h

/-- Reindex a sum over `Finset.Ico a b` via the shift bijection `y ↦ y + p - q`. -/
lemma sum_Ico_bij_shift {a b p q : ℕ} (f g : ℕ → ℝ) (hab : a ≤ b) (hq : q ≤ a + p)
    (h : ∀ y ∈ Finset.Ico a b, f y = g (y + p - q)) :
    ∑ y ∈ Finset.Ico a b, f y = ∑ i ∈ Finset.Ico (a + p - q) (b + p - q), g i := by
  refine Finset.sum_bij (fun y _ ↦ y + p - q)
    (fun y hy ↦ by simp only [Finset.mem_Ico] at hy ⊢; omega)
    (fun y₁ hy₁ y₂ hy₂ heq ↦ by simp only [Finset.mem_Ico] at hy₁ hy₂; omega)
    (fun i hi ↦ by
      simp only [Finset.mem_Ico] at hi; exact ⟨i + q - p, Finset.mem_Ico.mpr (by omega), by omega⟩)
    h

/-! ### 2. Symmetric Linear-Weight Standard Fractional Cover (Upper Bounds) -/

/-- Symmetric linear-weight standard fractional cover of $T_2(n)$ assigning weight `(M - i) / D`
to each of the lines $x = i$, $y = i$, and $x + y = n - 1 - i$ for $0 \le i < M$. -/
noncomputable def symStdCover (n M : ℕ) (D : ℝ) : AffineHyperplane ℝ (Fin 2 → ℝ) →₀ ℝ :=
  ∑ i ∈ Finset.range M,
    (Finsupp.single (coordHyperplane (0 : Fin 2) (i : ℝ)) (((M : ℝ) - (i : ℝ)) / D) +
      Finsupp.single (coordHyperplane (1 : Fin 2) (i : ℝ)) (((M : ℝ) - (i : ℝ)) / D) +
      Finsupp.single (diagHyperplane (by omega : 0 < 2) (((n - 1 - i : ℕ) : ℝ)))
        (((M : ℝ) - (i : ℝ)) / D))

/-- Upper bound on $f^*(n, 2)$ from `symStdCover`: whenever $M \le n$ and $D = 3M - (n - 1) > 0$,
we have $f^*(n, 2) \le \frac{3 M (M + 1)}{2 D}$. -/
lemma fractionalCoverNum_le_symStdCover {n M : ℕ} {D : ℝ}
    (hMn : M ≤ n) (hD : 0 < D) (hsum : 3 * (M : ℝ) - ((n - 1 : ℕ) : ℝ) = D) :
    fractionalCoverNum n 2 ≤ 3 * (M : ℝ) * ((M : ℝ) + 1) / (2 * D) := by
  classical
  have hwt_add : ∀ w₁ w₂ : AffineHyperplane ℝ (Fin 2 → ℝ) →₀ ℝ,
      fractionalCoverWeight (w₁ + w₂) = fractionalCoverWeight w₁ + fractionalCoverWeight w₂ :=
    fun w₁ w₂ ↦ by
      simp only [fractionalCoverWeight_def]
      exact Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)
  have hwt_sum : ∀ (s : Finset ℕ) (w : ℕ → AffineHyperplane ℝ (Fin 2 → ℝ) →₀ ℝ),
      fractionalCoverWeight (∑ i ∈ s, w i) = ∑ i ∈ s, fractionalCoverWeight (w i) := fun s w ↦ by
    induction s using Finset.induction_on with
    | empty => simp [fractionalCoverWeight_def]
    | insert a s ha ih => rw [Finset.sum_insert ha, hwt_add, ih, Finset.sum_insert ha]
  have hcov_add : ∀ (p : Fin 2 → ℝ) (w₁ w₂ : AffineHyperplane ℝ (Fin 2 → ℝ) →₀ ℝ),
      ((w₁ + w₂).sum fun H r ↦ if p ∈ H then r else (0 : ℝ)) =
        (w₁.sum fun H r ↦ if p ∈ H then r else (0 : ℝ)) +
          (w₂.sum fun H r ↦ if p ∈ H then r else (0 : ℝ)) := fun p w₁ w₂ ↦
    Finsupp.sum_add_index' (fun _ ↦ by simp) (fun _ _ _ ↦ by split_ifs <;> simp)
  have hcov_sum : ∀ (s : Finset ℕ) (p : Fin 2 → ℝ) (w : ℕ → AffineHyperplane ℝ (Fin 2 → ℝ) →₀ ℝ),
      ((∑ i ∈ s, w i).sum fun H r ↦ if p ∈ H then r else (0 : ℝ)) =
        ∑ i ∈ s, (w i).sum fun H r ↦ if p ∈ H then r else (0 : ℝ) := fun s p w ↦ by
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih => rw [Finset.sum_insert ha, hcov_add, ih, Finset.sum_insert ha]
  have hsum_nonneg : ∀ (s : Finset ℕ) (w : ℕ → AffineHyperplane ℝ (Fin 2 → ℝ) →₀ ℝ)
      (H : AffineHyperplane ℝ (Fin 2 → ℝ)), (∀ i ∈ s, 0 ≤ w i H) → 0 ≤ (∑ i ∈ s, w i) H := by
    intro s w H h
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finsupp.add_apply]
      exact add_nonneg (h a (Finset.mem_insert_self a s))
        (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))
  have hcov : IsFractionalCover n 2 (symStdCover n M D) := by
    rw [isFractionalCover_iff]
    refine ⟨fun H ↦ hsum_nonneg _ _ H fun i hi ↦ ?_, fun p hp ↦ ?_⟩
    · have hiM : (i : ℝ) ≤ (M : ℝ) := by exact_mod_cast (Finset.mem_range.mp hi).le
      have hterm : 0 ≤ ((M : ℝ) - (i : ℝ)) / D := div_nonneg (by linarith) hD.le
      simp only [Finsupp.add_apply, Finsupp.single_apply]; split_ifs <;> linarith
    · rcases mem_triangularGrid_iff.mp hp with ⟨x, hx, rfl⟩
      rw [Fin.sum_univ_two] at hx
      set a := x 0; set b := x 1; set c := n - 1 - a - b
      have hval : ((symStdCover n M D).sum fun H r ↦ if (fun i : Fin 2 ↦ (x i : ℝ)) ∈ H then r
          else (0 : ℝ)) =
          (∑ i ∈ Finset.range M, if a = i then ((M : ℝ) - (i : ℝ)) / D else 0) +
          (∑ i ∈ Finset.range M, if b = i then ((M : ℝ) - (i : ℝ)) / D else 0) +
          (∑ i ∈ Finset.range M, if c = i then ((M : ℝ) - (i : ℝ)) / D else 0) := by
        unfold symStdCover; rw [hcov_sum]
        have hsingle : ∀ (H : AffineHyperplane ℝ (Fin 2 → ℝ)) (r : ℝ),
            ((Finsupp.single H r).sum fun H' r' ↦ if (fun i : Fin 2 ↦ (x i : ℝ)) ∈ H' then r'
              else (0 : ℝ)) = if (fun i : Fin 2 ↦ (x i : ℝ)) ∈ H then r else 0 :=
          fun H r ↦ Finsupp.sum_single_index (by simp)
        simp only [hcov_add, hsingle, Finset.sum_add_distrib]
        congr 1
        · congr 1
          · exact Finset.sum_congr rfl fun i _ ↦ by simp [mem_coordHyperplane_iff, a, Nat.cast_inj]
          · exact Finset.sum_congr rfl fun i _ ↦ by simp [mem_coordHyperplane_iff, b, Nat.cast_inj]
        · refine Finset.sum_congr rfl fun i hi ↦ ?_
          have hiM : i < M := Finset.mem_range.mp hi
          have hiff : ((fun k : Fin 2 ↦ (x k : ℝ)) ∈
              diagHyperplane (by omega : 0 < 2) (((n - 1 - i : ℕ) : ℝ))) ↔ c = i := by
            rw [mem_diagHyperplane_iff, Fin.sum_univ_two]
            change ((a : ℝ) + (b : ℝ)) = ((n - 1 - i : ℕ) : ℝ) ↔ c = i
            rw [show ((a : ℝ) + (b : ℝ)) = ((a + b : ℕ) : ℝ) by push_cast; rfl, Nat.cast_inj]
            omega
          simp [hiff]
      have hpiece : ∀ u : ℕ, ((M : ℝ) - (u : ℝ)) / D ≤
          ∑ i ∈ Finset.range M, if u = i then ((M : ℝ) - (i : ℝ)) / D else 0 := fun u ↦ by
        by_cases hu : u < M
        · rw [Finset.sum_ite_eq, ite_eq_left (Finset.mem_range.mpr hu)]
        · rw [Finset.sum_ite_eq, ite_eq_right (by simpa [Finset.mem_range] using hu)]
          have huM : (M : ℝ) ≤ (u : ℝ) := by exact_mod_cast Nat.le_of_not_lt hu
          exact div_nonpos_of_nonpos_of_nonneg (by linarith) hD.le
      have habc_r : (a : ℝ) + (b : ℝ) + (c : ℝ) = ((n - 1 : ℕ) : ℝ) := by
        exact_mod_cast (by omega : a + b + c = n - 1)
      have htot : ((M : ℝ) - (a : ℝ)) / D + ((M : ℝ) - (b : ℝ)) / D +
          ((M : ℝ) - (c : ℝ)) / D = 1 := by have hDne : D ≠ 0 := hD.ne'; field_simp; linarith
      rw [hval]; linarith [hpiece a, hpiece b, hpiece c]
  have hwt : fractionalCoverWeight (symStdCover n M D) =
      3 * (M : ℝ) * ((M : ℝ) + 1) / (2 * D) := by
    unfold symStdCover; rw [hwt_sum]
    have hstep : ∀ i ∈ Finset.range M,
        fractionalCoverWeight
          (Finsupp.single (coordHyperplane (0 : Fin 2) (i : ℝ)) (((M : ℝ) - (i : ℝ)) / D) +
            Finsupp.single (coordHyperplane (1 : Fin 2) (i : ℝ)) (((M : ℝ) - (i : ℝ)) / D) +
            Finsupp.single (diagHyperplane (by omega : 0 < 2) (((n - 1 - i : ℕ) : ℝ)))
              (((M : ℝ) - (i : ℝ)) / D)) = 3 * ((M : ℝ) - (i : ℝ)) / D := fun i _ ↦ by
      rw [hwt_add, hwt_add, fractionalCoverWeight_def, fractionalCoverWeight_def,
        fractionalCoverWeight_def, Finsupp.sum_single_index rfl, Finsupp.sum_single_index rfl,
        Finsupp.sum_single_index rfl]; ring
    rw [Finset.sum_congr rfl hstep, ← Finset.sum_div, ← Finset.mul_sum]
    have hsum_id : ∑ i ∈ Finset.range M, ((M : ℝ) - (i : ℝ)) = (M : ℝ) * ((M : ℝ) + 1) / 2 := by
      have hlin := two_mul_sum_Ico_linear 0 M (Nat.zero_le M) (-1) (M : ℝ)
      have hcongr : ∑ i ∈ Finset.Ico 0 M, ((-1 : ℝ) * (i : ℝ) + (M : ℝ)) =
          ∑ i ∈ Finset.range M, ((M : ℝ) - (i : ℝ)) := by
        rw [show Finset.Ico 0 M = Finset.range M by
          ext i; simp only [Finset.mem_Ico, Finset.mem_range]; omega]
        exact Finset.sum_congr rfl fun i _ ↦ by ring
      rw [hcongr] at hlin; simp only [Nat.cast_zero, sub_zero, zero_add] at hlin
      linarith [show (M : ℝ) * (-1 * ((M : ℝ) - 1) + 2 * (M : ℝ)) = (M : ℝ) * ((M : ℝ) + 1) by ring]
    rw [hsum_id]; have hDne : D ≠ 0 := hD.ne'; field_simp
  exact (fractionalCoverNum_le hcov).trans hwt.le

/-! ### 3. 2D Line Classification and $S_3$-Symmetric Barycentric Mass Lower Bound -/

/-- Every affine hyperplane (line) in $\mathbb{R}^2$ is vertical, horizontal, diagonal
(slope $-1$), or non-standard ($a x + b y = c$ with $a \ne 0$, $b \ne 0$, $a \ne b$). -/
lemma classify_affineHyperplane_two (H : AffineHyperplane ℝ (Fin 2 → ℝ)) :
    (∃ c : ℝ, H = coordHyperplane (0 : Fin 2) c) ∨
    (∃ c : ℝ, H = coordHyperplane (1 : Fin 2) c) ∨
    (∃ c : ℝ, H = diagHyperplane (by omega : 0 < 2) c) ∨
    (∃ a b c : ℝ, a ≠ 0 ∧ b ≠ 0 ∧ a ≠ b ∧
      ∀ p : Fin 2 → ℝ, p ∈ H ↔ a * p 0 + b * p 1 = c) := by
  obtain ⟨f, hf, c, rfl⟩ := exists_dual_eq_of_affineHyperplane H
  set a := f (Pi.single (0 : Fin 2) (1 : ℝ)); set b := f (Pi.single (1 : Fin 2) (1 : ℝ))
  have hf_eval : ∀ p : Fin 2 → ℝ, f p = a * p 0 + b * p 1 := fun p ↦ by
    have hp : p = p 0 • Pi.single (0 : Fin 2) (1 : ℝ) + p 1 • Pi.single (1 : Fin 2) (1 : ℝ) := by
      ext i; fin_cases i <;> simp
    conv_lhs => rw [hp]
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]; ring
  have hab : a ≠ 0 ∨ b ≠ 0 := by
    by_contra h; push Not at h
    exact hf (LinearMap.ext fun p ↦ by simp [hf_eval p, h.1, h.2])
  by_cases hb : b = 0
  · have ha : a ≠ 0 := hab.resolve_right (not_not.mpr hb)
    refine Or.inl ⟨c / a, ?_⟩; ext p
    rw [AffineHyperplane.mem_mkOfDual_iff, mem_coordHyperplane_iff, hf_eval p, hb]
    simp only [zero_mul, add_zero]
    exact ⟨fun h ↦ by rw [← h, mul_div_cancel_left₀ _ ha], fun h ↦ by rw [h, mul_div_cancel₀ _ ha]⟩
  · by_cases ha : a = 0
    · refine Or.inr <| Or.inl ⟨c / b, ?_⟩; ext p
      rw [AffineHyperplane.mem_mkOfDual_iff, mem_coordHyperplane_iff, hf_eval p, ha]
      simp only [zero_mul, zero_add]
      exact ⟨fun h ↦ by rw [← h, mul_div_cancel_left₀ _ hb],
        fun h ↦ by rw [h, mul_div_cancel₀ _ hb]⟩
    · by_cases heq : a = b
      · refine Or.inr <| Or.inr <| Or.inl ⟨c / a, ?_⟩; ext p
        rw [AffineHyperplane.mem_mkOfDual_iff, mem_diagHyperplane_iff, Fin.sum_univ_two,
          hf_eval p, ← heq]
        exact ⟨fun h ↦ by have : a * (p 0 + p 1) = c := by linarith
                          rw [← this, mul_div_cancel_left₀ _ ha],
               fun h ↦ by have : a * (p 0 + p 1) = c := by rw [h, mul_div_cancel₀ _ ha]
                          linarith⟩
      · exact Or.inr <| Or.inr <| Or.inr
          ⟨a, b, c, ha, hb, heq, fun p ↦ by rw [AffineHyperplane.mem_mkOfDual_iff, hf_eval p]⟩

/-- Pairwise coordinate representation of a sum over `triangularGrid 2 n`. -/
lemma sum_triangularGrid_two {α : Type*} [AddCommMonoid α] (n : ℕ) (f : (Fin 2 → ℝ) → α) :
    ∑ p ∈ triangularGrid 2 n, f p =
      ∑ x ∈ Finset.range n, ∑ y ∈ Finset.range (n - x), f ![(x : ℝ), (y : ℝ)] := by
  rw [sum_triangularGrid,
    (Finset.sum_sigma _ _ (fun xy : (_ : ℕ) × ℕ ↦ f ![(xy.1 : ℝ), (xy.2 : ℝ)])).symm]
  refine Finset.sum_bij (fun v _ ↦ ⟨v 0, v 1⟩)
    (fun v hv ↦ by
      rw [mem_triangularGridInt_iff, Fin.sum_univ_two] at hv
      simp only [Finset.mem_sigma, Finset.mem_range]; omega)
    (fun v₁ _ v₂ _ h ↦ by
      have h0 : v₁ 0 = v₂ 0 := congrArg Sigma.fst h
      have h1 : v₁ 1 = v₂ 1 := by simpa using (Sigma.mk.inj_iff.mp h).2
      ext i; fin_cases i <;> assumption)
    (fun xy hxy ↦ by
      simp only [Finset.mem_sigma, Finset.mem_range] at hxy
      refine ⟨![xy.1, xy.2], ?_, rfl⟩
      rw [mem_triangularGridInt_iff, Fin.sum_univ_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]; omega)
    (fun v _ ↦ by congr 1; ext i; fin_cases i <;> simp)

private noncomputable def liftBaryMass (n : ℕ) (f : ℕ → ℕ → ℕ → ℝ) (p : Fin 2 → ℝ) : ℝ := by
  classical
  exact if h : ∃ x : Fin 2 → ℕ, x 0 + x 1 < n ∧ natVecToReal 2 x = p then
    f (h.choose 0) (h.choose 1) (n - 1 - h.choose 0 - h.choose 1)
  else 0

private lemma liftBaryMass_eval (n : ℕ) (f : ℕ → ℕ → ℕ → ℝ) (x y : ℕ) (hxy : x + y < n) :
    liftBaryMass n f ![(x : ℝ), (y : ℝ)] = f x y (n - 1 - x - y) := by
  classical
  have hex : ∃ v : Fin 2 → ℕ, v 0 + v 1 < n ∧ natVecToReal 2 v = ![(x : ℝ), (y : ℝ)] :=
    ⟨![x, y], by simpa using hxy, by ext i; fin_cases i <;> simp⟩
  unfold liftBaryMass; rw [dite_eq_left hex]
  have heq : hex.choose = ![x, y] :=
    (natVecToReal 2).injective (by rw [hex.choose_spec.2]; ext i; fin_cases i <;> simp)
  simp [heq]

/-- $S_3$-symmetric barycentric mass lower bound for $f^*(n, 2)$: to bound $f^*(n, 2)$ from below
by $\sum_{x+y<n} f(x, y, n - 1 - x - y)$ for an $S_3$-symmetric nonnegative mass function `f`, it
suffices to check all vertical lines and all non-standard lines. -/
lemma le_fractionalCoverNum_of_symmBaryMass {n : ℕ} (hn : 0 < n) (f : ℕ → ℕ → ℕ → ℝ)
    (hf_nonneg : ∀ x y z, x + y + z = n - 1 → 0 ≤ f x y z)
    (hf_swap : ∀ x y z, f y x z = f x y z) (hf_flip : ∀ x y z, f z y x = f x y z)
    (hf_vert : ∀ k < n, ∑ y ∈ Finset.range (n - k), f k y (n - 1 - k - y) ≤ 1)
    (hf_nonStd : ∀ a b c : ℝ, a ≠ 0 → b ≠ 0 → a ≠ b →
      ∑ x ∈ Finset.range n, ∑ y ∈ Finset.range (n - x),
        (if a * (x : ℝ) + b * (y : ℝ) = c then f x y (n - 1 - x - y) else 0) ≤ 1) :
    ∑ k ∈ Finset.range n, ∑ y ∈ Finset.range (n - k), f k y (n - 1 - k - y) ≤
      fractionalCoverNum n 2 := by
  classical
  let m := liftBaryMass n f
  have hvec : ∀ v : Fin 2 → ℕ, (fun i : Fin 2 ↦ (v i : ℝ)) = ![(v 0 : ℝ), (v 1 : ℝ)] :=
    fun v ↦ by ext i; fin_cases i <;> simp
  have hinv : ∀ (e : (Fin 2 → ℝ) ≃ᵃ[ℝ] (Fin 2 → ℝ)),
      (∀ p, e p ∈ triangularGrid 2 n ↔ p ∈ triangularGrid 2 n) →
      (∀ p ∈ triangularGrid 2 n, m (e p) = m p) → ∀ H : AffineHyperplane ℝ (Fin 2 → ℝ),
      ∑ p ∈ triangularGrid 2 n, (if p ∈ H.map e then m p else 0) =
        ∑ p ∈ triangularGrid 2 n, (if p ∈ H then m p else 0) := fun e hg hi H ↦ by
    symm
    refine Finset.sum_nbij (fun p ↦ e p) (fun p hp ↦ (hg p).mpr hp) (fun _ _ _ _ h ↦ e.injective h)
      (fun q hq ↦ ⟨e.symm q, (hg (e.symm q)).mp (by simpa using hq), e.apply_symm_apply q⟩)
      (fun p hp ↦ by simp [AffineHyperplane.mem_map_iff, e.symm_apply_apply, hi p hp])
  have hm_nonneg : ∀ p ∈ triangularGrid 2 n, 0 ≤ m p := fun p hp ↦ by
    rcases mem_triangularGrid_iff.mp hp with ⟨v, hv, rfl⟩
    rw [Fin.sum_univ_two] at hv; rw [hvec v]; dsimp only [m]; rw [liftBaryMass_eval n f _ _ hv]
    exact hf_nonneg _ _ _ (by omega)
  have hm_swap : ∀ p ∈ triangularGrid 2 n, m (swapCoordEquiv (0 : Fin 2) 1 p) = m p := fun p hp ↦ by
    rcases mem_triangularGrid_iff.mp hp with ⟨v, hv, rfl⟩
    rw [Fin.sum_univ_two] at hv
    have hs : swapCoordEquiv (0 : Fin 2) 1 (fun i : Fin 2 ↦ (v i : ℝ)) =
        ![(v 1 : ℝ), (v 0 : ℝ)] := by ext i; fin_cases i <;> simp [swapCoordEquiv_apply]
    rw [hs, hvec v]; dsimp only [m]
    rw [liftBaryMass_eval n f _ _ (by omega), liftBaryMass_eval n f _ _ hv,
      show n - 1 - v 1 - v 0 = n - 1 - v 0 - v 1 by omega, hf_swap]
  have hm_flip : ∀ p ∈ triangularGrid 2 n, m (baryFlipEquiv n (0 : Fin 2) p) = m p := fun p hp ↦ by
    rcases mem_triangularGrid_iff.mp hp with ⟨v, hv, rfl⟩
    rw [Fin.sum_univ_two] at hv
    have hf_eq : baryFlipEquiv n (0 : Fin 2) (fun i : Fin 2 ↦ (v i : ℝ)) =
        ![((n - 1 - v 0 - v 1 : ℕ) : ℝ), (v 1 : ℝ)] := by
      ext i; fin_cases i
      · simp only [Fin.zero_eta, baryFlipEquiv_apply, ↓reduceIte, Fin.sum_univ_two,
          Matrix.cons_val_zero]
        have h1 : v 1 ≤ n - 1 - v 0 := by omega
        have h2 : v 0 ≤ n - 1 := by omega
        rw [Nat.cast_sub h1, Nat.cast_sub h2]; ring
      · simp [baryFlipEquiv_apply]
    rw [hf_eq, hvec v]; dsimp only [m]
    rw [liftBaryMass_eval n f _ _ (by omega), liftBaryMass_eval n f _ _ hv,
      show n - 1 - (n - 1 - v 0 - v 1) - v 1 = v 0 by omega, hf_flip]
  have hm_vert : ∀ c : ℝ,
      ∑ p ∈ triangularGrid 2 n, (if p ∈ coordHyperplane (0 : Fin 2) c then m p else 0) ≤ 1 := by
    intro c; rw [sum_triangularGrid_two]
    have hconv : ∑ x ∈ Finset.range n, ∑ y ∈ Finset.range (n - x),
        (if (![(x : ℝ), (y : ℝ)] : Fin 2 → ℝ) ∈ coordHyperplane (0 : Fin 2) c then
          m ![(x : ℝ), (y : ℝ)] else 0) =
        ∑ x ∈ Finset.range n,
          if (x : ℝ) = c then ∑ y ∈ Finset.range (n - x), f x y (n - 1 - x - y) else 0 :=
      Finset.sum_congr rfl fun x hx ↦ by
        have hxn := Finset.mem_range.mp hx
        by_cases hxc : (x : ℝ) = c
        · rw [ite_eq_left hxc]
          exact Finset.sum_congr rfl fun y hy ↦ by
            have hyn := Finset.mem_range.mp hy
            rw [mem_coordHyperplane_iff, Matrix.cons_val_zero, ite_eq_left hxc]
            exact liftBaryMass_eval n f x y (by omega)
        · rw [ite_eq_right hxc]
          exact Finset.sum_eq_zero fun y _ ↦ by simp [mem_coordHyperplane_iff, hxc]
    rw [hconv]
    by_cases hex : ∃ k ∈ Finset.range n, (k : ℝ) = c
    · rcases hex with ⟨k, hk, rfl⟩
      rw [Finset.sum_eq_single k (fun x _ hxk ↦ ite_eq_right (by exact_mod_cast hxk))
        (fun hk' ↦ absurd hk hk'), ite_eq_left rfl]
      exact hf_vert k (Finset.mem_range.mp hk)
    · push Not at hex; rw [Finset.sum_eq_zero fun x hx ↦ ite_eq_right (hex x hx)]; norm_num
  have hm_line : ∀ H : AffineHyperplane ℝ (Fin 2 → ℝ),
      ∑ p ∈ triangularGrid 2 n, (if p ∈ H then m p else 0) ≤ 1 := fun H ↦ by
    rcases classify_affineHyperplane_two H with
      ⟨c, rfl⟩ | ⟨c, rfl⟩ | ⟨c, rfl⟩ | ⟨a, b, c, ha, hb, hab, hH⟩
    · exact hm_vert c
    · have hswap : (coordHyperplane (0 : Fin 2) c).map (swapCoordEquiv (0 : Fin 2) 1) =
          coordHyperplane (1 : Fin 2) c := by
        ext p; simp [AffineHyperplane.mem_map_iff, swapCoordEquiv_apply]
      rw [← hswap, hinv _ (swapCoordEquiv_mem_triangularGrid_iff 0 1) hm_swap]; exact hm_vert c
    · have hmap : diagHyperplane (by omega : 0 < 2) c =
          (coordHyperplane (0 : Fin 2) (((n - 1 : ℕ) : ℝ) - c)).map (baryFlipEquiv n 0) := by
        rw [baryFlipEquiv_map_coordHyperplane_self (by omega : 0 < 2) 0]; congr 1; ring
      rw [hmap, hinv _ (baryFlipEquiv_mem_triangularGrid_iff hn 0) hm_flip]; exact hm_vert _
    · rw [sum_triangularGrid_two]
      have hconv : ∑ x ∈ Finset.range n, ∑ y ∈ Finset.range (n - x),
          (if (![(x : ℝ), (y : ℝ)] : Fin 2 → ℝ) ∈ H then m ![(x : ℝ), (y : ℝ)] else 0) =
          ∑ x ∈ Finset.range n, ∑ y ∈ Finset.range (n - x),
            (if a * (x : ℝ) + b * (y : ℝ) = c then f x y (n - 1 - x - y) else 0) :=
        Finset.sum_congr rfl fun x hx ↦ Finset.sum_congr rfl fun y hy ↦ by
          have hxn := Finset.mem_range.mp hx; have hyn := Finset.mem_range.mp hy
          rw [hH]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
          split_ifs
          · exact liftBaryMass_eval n f x y (by omega)
          · rfl
      rw [hconv]; exact hf_nonStd a b c ha hb hab
  have htot := le_fractionalCoverNum_of_mass (by omega : 0 < 2) m hm_nonneg hm_line
  rw [sum_triangularGrid_two] at htot
  rwa [Finset.sum_congr rfl fun x hx ↦ Finset.sum_congr rfl fun y hy ↦
    liftBaryMass_eval n f x y (by
      have := Finset.mem_range.mp hx; have := Finset.mem_range.mp hy; omega)] at htot

/-! ### 4. Shared Non-Standard Line Geometry (Convexity and Pigeonhole) -/

/-- Rewrite a double sum over $T_2(n)$ restricted to a non-standard line as a sum over a filtered
`Finset (ℕ × ℕ)`. -/
lemma sum_grid_nonStd_eq_filter {n : ℕ} {a b c : ℝ} (f : ℕ → ℕ → ℕ → ℝ) (P : ℕ × ℕ → Prop)
    [DecidablePred P]
    (hP : ∀ x y, x + y < n → a * (x : ℝ) + b * (y : ℝ) = c →
      f x y (n - 1 - x - y) ≠ 0 → P (x, y)) :
    ∑ x ∈ Finset.range n, ∑ y ∈ Finset.range (n - x),
      (if a * (x : ℝ) + b * (y : ℝ) = c then f x y (n - 1 - x - y) else 0) =
    ∑ p ∈ (Finset.range n ×ˢ Finset.range n).filter
      (fun p ↦ p.1 + p.2 < n ∧ a * (p.1 : ℝ) + b * (p.2 : ℝ) = c ∧ P p),
      f p.1 p.2 (n - 1 - p.1 - p.2) := by
  rw [(Finset.sum_sigma _ _ (fun q : (_ : ℕ) × ℕ ↦
      if a * (q.1 : ℝ) + b * (q.2 : ℝ) = c then f q.1 q.2 (n - 1 - q.1 - q.2) else 0)).symm]
  symm
  refine Finset.sum_bij_ne_zero (fun p _ _ ↦ ⟨p.1, p.2⟩)
    (fun p hp _ ↦ by
      simp only [Finset.mem_filter] at hp; simp only [Finset.mem_sigma, Finset.mem_range]; omega)
    (fun _ _ _ _ _ _ h ↦
      Prod.ext (congrArg Sigma.fst h) (by simpa using (Sigma.mk.inj_iff.mp h).2))
    (fun q hq hne ↦ by
      simp only [Finset.mem_sigma, Finset.mem_range] at hq
      have hline : a * (q.1 : ℝ) + b * (q.2 : ℝ) = c := by by_contra hn; simp [hn] at hne
      have hfne : f q.1 q.2 (n - 1 - q.1 - q.2) ≠ 0 := by simpa [hline] using hne
      refine ⟨(q.1, q.2), ?_, hfne, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
      exact ⟨⟨hq.1, by omega⟩, by omega, hline, hP q.1 q.2 (by omega) hline hfne⟩)
    (fun p hp _ ↦ by simp only [Finset.mem_filter] at hp; simp [hp.2.2.1])

/-- If $v = (1 - t) u + t w$ ($0 < t < 1$) with $u, w \in [L, U]$ attains an endpoint $L$ or $U$,
then $u = w$. -/
lemma eq_of_convex_extremal {t u v w L U : ℝ} (ht0 : 0 < t) (ht1 : t < 1)
    (hconv : v = (1 - t) * u + t * w)
    (hu : L ≤ u ∧ u ≤ U) (hw : L ≤ w ∧ w ≤ U) (hv : v = L ∨ v = U) : u = w := by
  have h1 : 0 < 1 - t := by linarith
  rcases hv with rfl | rfl <;> nlinarith

/-- On a non-standard line $a x + b y = c$, the $x$-coordinate, $y$-coordinate, and sum $x + y$ are
each injective. -/
lemma nonStd_coord_inj {a b c : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b)
    {p q : ℕ × ℕ} (hp : a * (p.1 : ℝ) + b * (p.2 : ℝ) = c)
    (hq : a * (q.1 : ℝ) + b * (q.2 : ℝ) = c) :
    (p.1 = q.1 → p = q) ∧ (p.2 = q.2 → p = q) ∧ (p.1 + p.2 = q.1 + q.2 → p = q) := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩
  · have hx : (p.1 : ℝ) = (q.1 : ℝ) := congrArg Nat.cast h
    exact Prod.ext h (Nat.cast_injective (mul_left_cancel₀ hb (by rw [hx] at hp; linarith)))
  · have hy : (p.2 : ℝ) = (q.2 : ℝ) := congrArg Nat.cast h
    exact Prod.ext (Nat.cast_injective (mul_left_cancel₀ ha (by rw [hy] at hp; linarith))) h
  · have hsum : (p.1 : ℝ) + (p.2 : ℝ) = (q.1 : ℝ) + (q.2 : ℝ) := by exact_mod_cast h
    have hx : (a - b) * (p.1 : ℝ) = (a - b) * (q.1 : ℝ) := by
      have : (a - b) * (p.1 : ℝ) - (a - b) * (q.1 : ℝ) =
          (a * (p.1 : ℝ) + b * (p.2 : ℝ)) - (a * (q.1 : ℝ) + b * (q.2 : ℝ)) -
            b * (((p.1 : ℝ) + (p.2 : ℝ)) - ((q.1 : ℝ) + (q.2 : ℝ))) := by ring
      rw [hp, hq, hsum] at this; linarith
    have h1 : p.1 = q.1 := Nat.cast_injective (mul_left_cancel₀ (sub_ne_zero.mpr hab) hx)
    exact Prod.ext h1 (by omega)

/-- Any set of $> 2$ lattice points on a non-standard line contains three points $q_1, q_2, q_3$
with $q_2$ a strict convex combination of $q_1$ and $q_3$ in all three barycentric coordinates. -/
lemma exists_strict_convex_triple {n : ℕ} {a b c : ℝ} (ha : a ≠ 0) (hb : b ≠ 0)
    (hab : a ≠ b) (S : Finset (ℕ × ℕ)) (hgt : 2 < S.card)
    (hS : ∀ p ∈ S, a * (p.1 : ℝ) + b * (p.2 : ℝ) = c) :
    ∃ q₁ ∈ S, ∃ q₂ ∈ S, ∃ q₃ ∈ S, q₁ ≠ q₃ ∧ ∃ t : ℝ, 0 < t ∧ t < 1 ∧
      (q₂.1 : ℝ) = (1 - t) * (q₁.1 : ℝ) + t * (q₃.1 : ℝ) ∧
      (q₂.2 : ℝ) = (1 - t) * (q₁.2 : ℝ) + t * (q₃.2 : ℝ) ∧
      (((n - 1 : ℕ) : ℝ) - (q₂.1 : ℝ) - (q₂.2 : ℝ)) =
        (1 - t) * (((n - 1 : ℕ) : ℝ) - (q₁.1 : ℝ) - (q₁.2 : ℝ)) +
          t * (((n - 1 : ℕ) : ℝ) - (q₃.1 : ℝ) - (q₃.2 : ℝ)) := by
  obtain ⟨p₁, hp₁, p₂, hp₂, p₃, hp₃, h12, h13, h23⟩ := Finset.two_lt_card.mp hgt
  have hx12 : p₁.1 ≠ p₂.1 := fun h ↦ h12 ((nonStd_coord_inj ha hb hab (hS p₁ hp₁) (hS p₂ hp₂)).1 h)
  have hx13 : p₁.1 ≠ p₃.1 := fun h ↦ h13 ((nonStd_coord_inj ha hb hab (hS p₁ hp₁) (hS p₃ hp₃)).1 h)
  have hx23 : p₂.1 ≠ p₃.1 := fun h ↦ h23 ((nonStd_coord_inj ha hb hab (hS p₂ hp₂) (hS p₃ hp₃)).1 h)
  have hord : ∃ q₁ ∈ S, ∃ q₂ ∈ S, ∃ q₃ ∈ S, q₁.1 < q₂.1 ∧ q₂.1 < q₃.1 := by
    rcases lt_or_gt_of_ne hx12 with h | h
    · rcases lt_or_gt_of_ne hx23 with h' | h'
      · exact ⟨p₁, hp₁, p₂, hp₂, p₃, hp₃, h, h'⟩
      · rcases lt_or_gt_of_ne hx13 with h'' | h''
        · exact ⟨p₁, hp₁, p₃, hp₃, p₂, hp₂, h'', h'⟩
        · exact ⟨p₃, hp₃, p₁, hp₁, p₂, hp₂, h'', h⟩
    · rcases lt_or_gt_of_ne hx13 with h' | h'
      · exact ⟨p₂, hp₂, p₁, hp₁, p₃, hp₃, h, h'⟩
      · rcases lt_or_gt_of_ne hx23 with h'' | h''
        · exact ⟨p₂, hp₂, p₃, hp₃, p₁, hp₁, h'', h'⟩
        · exact ⟨p₃, hp₃, p₂, hp₂, p₁, hp₁, h'', h⟩
  obtain ⟨q₁, hq₁, q₂, hq₂, q₃, hq₃, hlt1, hlt2⟩ := hord
  have h12r : (q₁.1 : ℝ) < (q₂.1 : ℝ) := Nat.cast_lt.mpr hlt1
  have h23r : (q₂.1 : ℝ) < (q₃.1 : ℝ) := Nat.cast_lt.mpr hlt2
  have hden : 0 < (q₃.1 : ℝ) - (q₁.1 : ℝ) := by linarith
  let t : ℝ := ((q₂.1 : ℝ) - (q₁.1 : ℝ)) / ((q₃.1 : ℝ) - (q₁.1 : ℝ))
  have hx : (q₂.1 : ℝ) = (1 - t) * (q₁.1 : ℝ) + t * (q₃.1 : ℝ) := by
    dsimp only [t]; have hne : (q₃.1 : ℝ) - (q₁.1 : ℝ) ≠ 0 := hden.ne'; field_simp; ring
  have hy : (q₂.2 : ℝ) = (1 - t) * (q₁.2 : ℝ) + t * (q₃.2 : ℝ) := by
    have hcomb : a * (q₂.1 : ℝ) + b * (q₂.2 : ℝ) =
        (1 - t) * (a * (q₁.1 : ℝ) + b * (q₁.2 : ℝ)) +
          t * (a * (q₃.1 : ℝ) + b * (q₃.2 : ℝ)) := by
      rw [hS q₁ hq₁, hS q₂ hq₂, hS q₃ hq₃]; ring
    have ha_eq : a * (q₂.1 : ℝ) = (1 - t) * (a * (q₁.1 : ℝ)) + t * (a * (q₃.1 : ℝ)) := by
      rw [hx]; ring
    exact mul_left_cancel₀ hb (by linarith)
  exact ⟨q₁, hq₁, q₂, hq₂, q₃, hq₃, fun h ↦ by rw [h] at hlt1; omega, t,
    div_pos (by linarith) hden, (div_lt_one hden).mpr (by linarith), hx, hy, by linarith⟩

/-- Any non-standard line $a x + b y = c$ meets the boundary $\{x = 0 \lor y = 0 \lor x + y = n-1\}$
of $T_2(n)$ in at most $2$ lattice points. -/
lemma card_boundary_inter_nonStd_le_two {n : ℕ} {a b c : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b)
    (S : Finset (ℕ × ℕ))
    (hS : ∀ p ∈ S, p.1 + p.2 < n ∧ a * (p.1 : ℝ) + b * (p.2 : ℝ) = c ∧
      (p.1 = 0 ∨ p.2 = 0 ∨ p.1 + p.2 = n - 1)) :
    S.card ≤ 2 := by
  by_contra hgt
  obtain ⟨q₁, hq₁, q₂, hq₂, q₃, hq₃, hq13, t, ht0, ht1, hx, hy, hz⟩ :=
    exists_strict_convex_triple (n := n) ha hb hab S (by omega) fun p hp ↦ (hS p hp).2.1
  have h1 := hS q₁ hq₁; have h2 := hS q₂ hq₂; have h3 := hS q₃ hq₃
  have hbd : ∀ q : ℕ × ℕ, q.1 + q.2 < n →
      (0 : ℝ) ≤ (q.1 : ℝ) ∧ (q.1 : ℝ) ≤ ((n - 1 : ℕ) : ℝ) ∧
      (0 : ℝ) ≤ (q.2 : ℝ) ∧ (q.2 : ℝ) ≤ ((n - 1 : ℕ) : ℝ) ∧
      (0 : ℝ) ≤ ((n - 1 : ℕ) : ℝ) - (q.1 : ℝ) - (q.2 : ℝ) ∧
      ((n - 1 : ℕ) : ℝ) - (q.1 : ℝ) - (q.2 : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := fun q hq ↦ by
    have hq1 : (q.1 : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : q.1 ≤ n - 1)
    have hq2 : (q.2 : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : q.2 ≤ n - 1)
    have hqs : (q.1 : ℝ) + (q.2 : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : q.1 + q.2 ≤ n - 1)
    exact ⟨Nat.cast_nonneg _, hq1, Nat.cast_nonneg _, hq2, by linarith,
      by linarith [Nat.cast_nonneg (α := ℝ) q.1, Nat.cast_nonneg (α := ℝ) q.2]⟩
  have b1 := hbd q₁ h1.1; have b3 := hbd q₃ h3.1
  rcases h2.2.2 with hx0 | hy0 | hz0
  · exact hq13 ((nonStd_coord_inj ha hb hab h1.2.1 h3.2.1).1 (Nat.cast_injective
      (eq_of_convex_extremal ht0 ht1 hx ⟨b1.1, b1.2.1⟩ ⟨b3.1, b3.2.1⟩
        (Or.inl (by exact_mod_cast hx0)))))
  · exact hq13 ((nonStd_coord_inj ha hb hab h1.2.1 h3.2.1).2.1 (Nat.cast_injective
      (eq_of_convex_extremal ht0 ht1 hy ⟨b1.2.2.1, b1.2.2.2.1⟩ ⟨b3.2.2.1, b3.2.2.2.1⟩
        (Or.inl (by exact_mod_cast hy0)))))
  · have h2z : ((n - 1 : ℕ) : ℝ) - (q₂.1 : ℝ) - (q₂.2 : ℝ) = 0 := by
      have : (q₂.1 : ℝ) + (q₂.2 : ℝ) = ((n - 1 : ℕ) : ℝ) := by exact_mod_cast hz0
      linarith
    have hzeq := eq_of_convex_extremal ht0 ht1 hz b1.2.2.2.2 b3.2.2.2.2 (Or.inl h2z)
    exact hq13 ((nonStd_coord_inj ha hb hab h1.2.1 h3.2.1).2.2
      (by exact_mod_cast (by linarith : (q₁.1 : ℝ) + (q₁.2 : ℝ) = (q₃.1 : ℝ) + (q₃.2 : ℝ))))

/-- Pigeonhole lemma: if a non-standard line $a x + b y = c$ contains a set `S` of lattice points
in $[0, B] \times [0, B]$ with $B + 2 < 2 |S|$, then $a = -b$ (slope $+1$). -/
lemma nonStd_eq_neg_of_box_inter {B : ℕ} {a b c : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b)
    (S : Finset (ℕ × ℕ))
    (hS : ∀ p ∈ S, p.1 ≤ B ∧ p.2 ≤ B ∧ a * (p.1 : ℝ) + b * (p.2 : ℝ) = c)
    (hcard : B + 2 < 2 * S.card) :
    a = -b := by
  have hbox : (Finset.range ((B + 2) / 2)).card < S.card := by rw [Finset.card_range]; omega
  obtain ⟨p₁, hp₁, p₂, hp₂, hp12, hdiv_x⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to hbox (f := fun p : ℕ × ℕ ↦ p.1 / 2)
      (fun p hp ↦ Finset.mem_range.mpr (by dsimp only; have := (hS p hp).1; omega))
  obtain ⟨q₁, hq₁, q₂, hq₂, hq12, hdiv_y⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to hbox (f := fun p : ℕ × ℕ ↦ p.2 / 2)
      (fun p hp ↦ Finset.mem_range.mpr (by dsimp only; have := (hS p hp).2.1; omega))
  have habs_one : ∀ u v : ℕ, u ≠ v → u / 2 = v / 2 → |(u : ℝ) - (v : ℝ)| = 1 := fun u v _ _ ↦ by
    rcases (by omega : u = v + 1 ∨ v = u + 1) with h | h <;> rw [h] <;> push_cast <;> norm_num
  have habs_ge : ∀ u v : ℕ, u ≠ v → (1 : ℝ) ≤ |(u : ℝ) - (v : ℝ)| := fun u v _ ↦ by
    rcases (by omega : u + 1 ≤ v ∨ v + 1 ≤ u) with h | h
    · have hr : (u : ℝ) + 1 ≤ (v : ℝ) := by exact_mod_cast h
      rw [abs_of_neg (by linarith)]; linarith
    · have hr : (v : ℝ) + 1 ≤ (u : ℝ) := by exact_mod_cast h
      rw [abs_of_pos (by linarith)]; linarith
  have h_ab : |b| ≤ |a| := by
    have habs := congrArg abs (show a * ((p₁.1 : ℝ) - (p₂.1 : ℝ)) =
      -(b * ((p₁.2 : ℝ) - (p₂.2 : ℝ))) by linarith [(hS p₁ hp₁).2.2, (hS p₂ hp₂).2.2])
    have hinj := nonStd_coord_inj ha hb hab (hS p₁ hp₁).2.2 (hS p₂ hp₂).2.2
    rw [abs_mul, abs_neg, abs_mul, habs_one _ _ (fun h ↦ hp12 (hinj.1 h)) hdiv_x, mul_one] at habs
    nlinarith [abs_nonneg b, habs_ge _ _ (fun h ↦ hp12 (hinj.2.1 h))]
  have h_ba : |a| ≤ |b| := by
    have habs := congrArg abs (show b * ((q₁.2 : ℝ) - (q₂.2 : ℝ)) =
      -(a * ((q₁.1 : ℝ) - (q₂.1 : ℝ))) by linarith [(hS q₁ hq₁).2.2, (hS q₂ hq₂).2.2])
    have hinj := nonStd_coord_inj ha hb hab (hS q₁ hq₁).2.2 (hS q₂ hq₂).2.2
    rw [abs_mul, abs_neg, abs_mul, habs_one _ _ (fun h ↦ hq12 (hinj.2.1 h)) hdiv_y, mul_one] at habs
    nlinarith [abs_nonneg a, habs_ge _ _ (fun h ↦ hq12 (hinj.1 h))]
  exact (abs_eq_abs.mp (le_antisymm h_ba h_ab)).resolve_left hab

/-- Barycentric-flip contradiction for non-standard lines: if `f` is invariant under `(x, y, z) ↦
(z, y, x)` and any non-standard line of total mass $> 1$ must hit a set `S` of grid points in
$[0, B] \times [0, B]$ with $B + 2 < 2 |S|$, then every non-standard line has total mass $\le 1$. -/
lemma nonStd_line_sum_le_one_of_box {n B : ℕ} (f : ℕ → ℕ → ℕ → ℝ)
    (hf_flip : ∀ x y z, f z y x = f x y z)
    (hcard_of_gt : ∀ a b c : ℝ, a ≠ 0 → b ≠ 0 → a ≠ b →
      1 < ∑ x ∈ Finset.range n, ∑ y ∈ Finset.range (n - x),
            (if a * (x : ℝ) + b * (y : ℝ) = c then f x y (n - 1 - x - y) else 0) →
      ∃ S : Finset (ℕ × ℕ),
        (∀ p ∈ S, p.1 ≤ B ∧ p.2 ≤ B ∧ a * (p.1 : ℝ) + b * (p.2 : ℝ) = c) ∧
        B + 2 < 2 * S.card) :
    ∀ a b c : ℝ, a ≠ 0 → b ≠ 0 → a ≠ b →
      ∑ x ∈ Finset.range n, ∑ y ∈ Finset.range (n - x),
        (if a * (x : ℝ) + b * (y : ℝ) = c then f x y (n - 1 - x - y) else 0) ≤ 1 := by
  intro a b c ha hb hab
  by_contra hgt; push Not at hgt
  obtain ⟨S, hS, hcard⟩ := hcard_of_gt a b c ha hb hab hgt
  have hab_neg : a = -b := nonStd_eq_neg_of_box_inter ha hb hab S hS hcard
  let a' : ℝ := -a; let b' : ℝ := -2 * a; let c' : ℝ := c - a * ((n - 1 : ℕ) : ℝ)
  have ha' : a' ≠ 0 := neg_ne_zero.mpr ha
  have hb' : b' ≠ 0 := mul_ne_zero (by norm_num) ha
  have hab' : a' ≠ b' := fun h ↦ ha (by dsimp only [a', b'] at h; linarith)
  have hsum_eq :
      ∑ x ∈ Finset.range n, ∑ y ∈ Finset.range (n - x),
        (if a' * (x : ℝ) + b' * (y : ℝ) = c' then f x y (n - 1 - x - y) else 0) =
      ∑ x ∈ Finset.range n, ∑ y ∈ Finset.range (n - x),
        (if a * (x : ℝ) + b * (y : ℝ) = c then f x y (n - 1 - x - y) else 0) := by
    have hsig : ∀ u v w : ℝ,
        ∑ x ∈ Finset.range n, ∑ y ∈ Finset.range (n - x),
          (if u * (x : ℝ) + v * (y : ℝ) = w then f x y (n - 1 - x - y) else 0) =
        ∑ q ∈ (Finset.range n).sigma (fun x ↦ Finset.range (n - x)),
          (if u * (q.1 : ℝ) + v * (q.2 : ℝ) = w then f q.1 q.2 (n - 1 - q.1 - q.2) else 0) :=
      fun u v w ↦ (Finset.sum_sigma _ _ (fun q : (_ : ℕ) × ℕ ↦
        if u * (q.1 : ℝ) + v * (q.2 : ℝ) = w then f q.1 q.2 (n - 1 - q.1 - q.2) else 0)).symm
    rw [hsig a' b' c', hsig a b c]
    refine Finset.sum_bij (fun p _ ↦ (⟨n - 1 - p.1 - p.2, p.2⟩ : (_ : ℕ) × ℕ))
      (fun p hp ↦ by simp only [Finset.mem_sigma, Finset.mem_range] at hp ⊢; omega)
      (fun p₁ hp₁ p₂ hp₂ h ↦ by
        simp only [Finset.mem_sigma, Finset.mem_range] at hp₁ hp₂
        have h2 : p₁.2 = p₂.2 := by simpa using (Sigma.mk.inj_iff.mp h).2
        have h1 : n - 1 - p₁.1 - p₁.2 = n - 1 - p₂.1 - p₂.2 := congrArg Sigma.fst h
        cases p₁; cases p₂; dsimp only at hp₁ hp₂ h1 h2; subst h2; congr 1; omega)
      (fun q hq ↦ by
        simp only [Finset.mem_sigma, Finset.mem_range] at hq
        refine ⟨⟨n - 1 - q.1 - q.2, q.2⟩,
          by simp only [Finset.mem_sigma, Finset.mem_range]; omega, ?_⟩
        cases q; dsimp only at hq ⊢; congr 1; omega)
      (fun p hp ↦ by
        simp only [Finset.mem_sigma, Finset.mem_range] at hp
        have hsub_cast : ((n - 1 - p.1 - p.2 : ℕ) : ℝ) =
            ((n - 1 : ℕ) : ℝ) - (p.1 : ℝ) - (p.2 : ℝ) := by
          have h1 : p.2 ≤ n - 1 - p.1 := by omega
          have h2 : p.1 ≤ n - 1 := by omega
          rw [Nat.cast_sub h1, Nat.cast_sub h2]
        have hiff : a' * (p.1 : ℝ) + b' * (p.2 : ℝ) = c' ↔
            a * ((n - 1 - p.1 - p.2 : ℕ) : ℝ) + b * (p.2 : ℝ) = c := by
          rw [hsub_cast, show b = -a by linarith]; dsimp only [a', b', c']
          constructor <;> intro h <;> linarith
        rw [show n - 1 - (n - 1 - p.1 - p.2) - p.2 = p.1 by omega, hf_flip]; simp [hiff])
  obtain ⟨S', hS', hcard'⟩ := hcard_of_gt a' b' c' ha' hb' hab' (hsum_eq.symm ▸ hgt)
  have heq' : a' = -b' := nonStd_eq_neg_of_box_inter ha' hb' hab' S' hS' hcard'
  dsimp only [a', b'] at heq'; exact ha (by linarith)

/-- Sum of the step function taking `1` on `[0, M]`, `r` at `M + 1`, and `0` on `[M + 2, n)`. -/
lemma sum_range_step_val {n M : ℕ} (hM : M + 2 ≤ n) (r : ℝ) :
    ∑ k ∈ Finset.range n, (if k ≤ M then (1 : ℝ) else if k = M + 1 then r else 0) =
      (M : ℝ) + 1 + r := by
  rw [sum_range_split_three (M + 1) (M + 2) n (by omega) hM]
  have h1 : ∑ k ∈ Finset.Ico 0 (M + 1),
      (if k ≤ M then (1 : ℝ) else if k = M + 1 then r else 0) = (M : ℝ) + 1 := by
    rw [Finset.sum_congr rfl fun k hk ↦
        ite_eq_left (by simp only [Finset.mem_Ico] at hk; omega),
      Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one]
    push_cast; ring
  have h2 : ∑ k ∈ Finset.Ico (M + 1) (M + 2),
      (if k ≤ M then (1 : ℝ) else if k = M + 1 then r else 0) = r := by
    rw [show Finset.Ico (M + 1) (M + 2) = {M + 1} by
        ext k; simp only [Finset.mem_Ico, Finset.mem_singleton]; omega,
      Finset.sum_singleton, ite_eq_right (by omega), ite_eq_left rfl]
  have h3 : ∑ k ∈ Finset.Ico (M + 2) n,
      (if k ≤ M then (1 : ℝ) else if k = M + 1 then r else 0) = 0 :=
    Finset.sum_eq_zero fun k hk ↦ by
      simp only [Finset.mem_Ico] at hk
      rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  rw [h1, h2, h3, add_zero]

/-- Boundary/interior cardinality lower bound for a non-standard line: if `S` lies in
$T_2(n) \cap \{a x + b y = c\}$, every point has mass $\le B_{\mathrm{bd}}$, every interior point
has mass $\le B_{\mathrm{int}} \le B_{\mathrm{bd}}$, and $\sum_S w > D \ge k_{\max} B_{\mathrm{int}}
+ 2 (B_{\mathrm{bd}} - B_{\mathrm{int}})$, then $|S| > k_{\max}$. -/
lemma nonStd_card_gt_of_bd_int {n kmax : ℕ} {a b c D Bbd Bint : ℝ}
    (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b) (hB : Bint ≤ Bbd) (hBint : 0 ≤ Bint)
    (S : Finset (ℕ × ℕ)) (w : ℕ × ℕ → ℝ)
    (hS : ∀ p ∈ S, p.1 + p.2 < n ∧ a * (p.1 : ℝ) + b * (p.2 : ℝ) = c)
    (hbd : ∀ p ∈ S, w p ≤ Bbd)
    (hint : ∀ p ∈ S, 0 < p.1 → 0 < p.2 → p.1 + p.2 < n - 1 → w p ≤ Bint)
    (hgt : D < ∑ p ∈ S, w p)
    (hD : (kmax : ℝ) * Bint + 2 * (Bbd - Bint) ≤ D) :
    kmax < S.card := by
  by_contra hle
  let Sbd := S.filter fun p ↦ p.1 = 0 ∨ p.2 = 0 ∨ p.1 + p.2 = n - 1
  let Sint := S.filter fun p ↦ ¬ (p.1 = 0 ∨ p.2 = 0 ∨ p.1 + p.2 = n - 1)
  have hbd_card : Sbd.card ≤ 2 :=
    card_boundary_inter_nonStd_le_two (n := n) ha hb hab Sbd fun p hp ↦ by
      simp only [Sbd, Finset.mem_filter] at hp
      exact ⟨(hS p hp.1).1, (hS p hp.1).2, hp.2⟩
  have hsplit : ∑ p ∈ S, w p = (∑ p ∈ Sbd, w p) + (∑ p ∈ Sint, w p) :=
    (Finset.sum_filter_add_sum_filter_not S _ _).symm
  have hbd_sum : ∑ p ∈ Sbd, w p ≤ (Sbd.card : ℝ) * Bbd :=
    (Finset.sum_le_sum fun p hp ↦ hbd p (Finset.mem_filter.mp hp).1).trans
      (by rw [Finset.sum_const, nsmul_eq_mul])
  have hint_sum : ∑ p ∈ Sint, w p ≤ (Sint.card : ℝ) * Bint :=
    (Finset.sum_le_sum fun p hp ↦ by
      have hp' := Finset.mem_filter.mp hp
      have hlt := (hS p hp'.1).1
      exact hint p hp'.1 (by omega) (by omega) (by omega)).trans
        (by rw [Finset.sum_const, nsmul_eq_mul])
  have hcard_sum : Sbd.card + Sint.card = S.card := by
    have h := Finset.sum_filter_add_sum_filter_not S
      (fun p ↦ p.1 = 0 ∨ p.2 = 0 ∨ p.1 + p.2 = n - 1) (fun _ ↦ (1 : ℕ))
    simpa [Sbd, Sint] using h
  have hbd_r : (Sbd.card : ℝ) ≤ 2 := by exact_mod_cast hbd_card
  have htot_r : (Sbd.card : ℝ) + (Sint.card : ℝ) ≤ (kmax : ℝ) := by
    exact_mod_cast (by omega : Sbd.card + Sint.card ≤ kmax)
  nlinarith

end

end Papers.arxiv_2307_13257
