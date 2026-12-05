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

public import Mathlib.Algebra.Ring.Parity
public import Papers.arxiv_2307_13257.Defs

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Higher-Dimensional Fractional Results and Integer Upper-Bound Constructions

Higher-dimensional fractional results and standard-hyperplane upper-bound constructions from
Section 3 of `arXiv:2307.13257v1` ("Covering triangular grids with multiplicity").

## Main declarations

- `prop_f2d`, `prop_conjfails`: $f^*(2, d) = 1 + 1/d$ and $f^*(3, 3) \le 11/6$.
- `stdCoverNum_one_upper`, `stdCoverNum_two_upper`, `stdCoverNum_three_upper`: finite-$n$
  standard-hyperplane upper bounds for Theorem `prop:1ce2ce` ($k = 1, 2, 3$).
- `upboundSlope`, `upboundSlope_odd`, `upboundSlope_even_le`, `upboundSlope_even_gt`:
  canonical slope $C_{d,k}$ of Proposition `upboundall` and Conjecture `megaconjecture`.
- `stdCoverNum_le_upboundSlope`, `coverNum_le_upboundSlope`, `prop_upboundall_odd`,
  `prop_upboundall_even`: Proposition `upboundall` via a unified block standard cover.
- `thm_3below_a_upper`, `thm_3below_b_upper`: standard-cover upper bounds for Theorem `3below`.

## Source correspondence & errata

- `arXiv:2307.13257v1` Section 3 (lines 594–601, 612, 628–645, 673–763, 817, 837).
- Minor typos fixed: lines 752 & 761 print $n - 1 - j$ instead of $n - 1 - c$ in the even-$d$
  diagonal block $B_j$; line 837 prints $r = k - (d + 1/2)$ instead of $r = k - (d + 1)/2$.
-/

namespace Papers.arxiv_2307_13257

open HyperplaneArrangement
open scoped BigOperators

public section

/-! ### 1. Private Combinatorial and `Finsupp` Helpers -/

private lemma finsupp_sum_ite_add {α : Type*} (q : α → Prop) [DecidablePred q] (w₁ w₂ : α →₀ ℝ) :
    (w₁ + w₂).sum (fun H r ↦ if q H then r else 0) =
      w₁.sum (fun H r ↦ if q H then r else 0) + w₂.sum (fun H r ↦ if q H then r else 0) :=
  Finsupp.sum_add_index' (fun _ ↦ by simp) (fun _ _ _ ↦ by split_ifs <;> ring)

private lemma finsupp_sum_ite_single {α : Type*} (q : α → Prop) [DecidablePred q]
    (H : α) (r : ℝ) :
    (Finsupp.single H r).sum (fun K t ↦ if q K then t else 0) = if q H then r else 0 :=
  Finsupp.sum_single_index (by simp)

private lemma finsupp_sum_ite_finset_sum {ι α : Type*} (q : α → Prop) [DecidablePred q]
    (s : Finset ι) (f : ι → α →₀ ℝ) :
    (∑ i ∈ s, f i).sum (fun H r ↦ if q H then r else 0) =
      ∑ i ∈ s, (f i).sum (fun H r ↦ if q H then r else 0) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, finsupp_sum_ite_add, ih, Finset.sum_insert ha]

private lemma finsupp_finset_sum_apply {ι α : Type*} (s : Finset ι) (f : ι → α →₀ ℝ) (a : α) :
    (∑ i ∈ s, f i) a = ∑ i ∈ s, f i a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.sum_insert hi, Finsupp.add_apply, ih, Finset.sum_insert hi]

private lemma fractionalCoverWeight_add {d : ℕ} (w₁ w₂ : AffineHyperplane ℝ (Fin d → ℝ) →₀ ℝ) :
    fractionalCoverWeight (w₁ + w₂) = fractionalCoverWeight w₁ + fractionalCoverWeight w₂ := by
  simp only [fractionalCoverWeight_def]
  exact Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)

private lemma fractionalCoverWeight_single {d : ℕ} (H : AffineHyperplane ℝ (Fin d → ℝ)) (r : ℝ) :
    fractionalCoverWeight (Finsupp.single H r) = r := by
  simp [fractionalCoverWeight_def]

private lemma fractionalCoverWeight_finset_sum {ι : Type*} {d : ℕ} (s : Finset ι)
    (f : ι → AffineHyperplane ℝ (Fin d → ℝ) →₀ ℝ) :
    fractionalCoverWeight (∑ i ∈ s, f i) = ∑ i ∈ s, fractionalCoverWeight (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [fractionalCoverWeight_def]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, fractionalCoverWeight_add, ih, Finset.sum_insert ha]

private lemma nat_ceil_div_eq (n : ℕ) {m : ℕ} (hm : 0 < m) :
    ⌈(n : ℝ) / (m : ℝ)⌉₊ = (n + m - 1) / m := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [Nat.div_eq_of_lt (by omega : m - 1 < m)]
  · have hpos : 0 < (n + m - 1) / m := Nat.div_pos (by omega) hm
    have hmR : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
    rw [Nat.ceil_eq_iff hpos.ne', lt_div_iff₀ hmR, div_le_iff₀ hmR]
    have hdm := Nat.div_add_mod (n + m - 1) m
    have hmlt := Nat.mod_lt (n + m - 1) hm
    have h1 : ((n + m - 1) / m - 1) * m < n := by
      have : ((n + m - 1) / m - 1) * m + m = m * ((n + m - 1) / m) := by
        rw [Nat.sub_one_mul, Nat.sub_add_cancel (Nat.le_mul_of_pos_left m hpos), mul_comm]
      omega
    exact ⟨by exact_mod_cast h1, by exact_mod_cast (show n ≤ ((n + m - 1) / m) * m by
      rw [mul_comm]; omega)⟩

private lemma coverMultiplicity_finset_bind {α : Type*} {d : ℕ} (s : Finset α)
    (f : α → Multiset (AffineHyperplane ℝ (Fin d → ℝ))) (p : Fin d → ℝ) :
    coverMultiplicity (s.val.bind f) p = ∑ a ∈ s, coverMultiplicity (f a) p := by
  have h : ∀ t : Multiset α, coverMultiplicity (t.bind f) p =
      (t.map fun a ↦ coverMultiplicity (f a) p).sum := fun t ↦ by
    induction t using Multiset.induction with
    | empty => simp
    | cons a t ih => simp [ih]
  exact h s.val

private lemma one_le_coverMultiplicity_map_of_mem {α : Type*} {d : ℕ} (s : Finset α)
    (f : α → AffineHyperplane ℝ (Fin d → ℝ)) (p : Fin d → ℝ) {a : α}
    (ha : a ∈ s) (hp : p ∈ f a) : 1 ≤ coverMultiplicity (s.val.map f) p := by
  classical
  obtain ⟨t, ht⟩ := Multiset.exists_cons_of_mem (Multiset.mem_map_of_mem f ha)
  rw [ht, coverMultiplicity_cons]; simp only [hp, ↓reduceIte]; omega

private lemma sum_range_ite_le (L a : ℕ) :
    ∑ j ∈ Finset.range L, (if a ≤ j then 1 else 0) = L - a := by
  induction L with
  | zero => simp
  | succ L ih => rw [Finset.sum_range_succ, ih]; split_ifs <;> omega

private lemma two_mul_sum_range_succ (L : ℕ) :
    2 * ∑ j ∈ Finset.range L, (j + 1) = L * (L + 1) := by
  induction L with
  | zero => simp
  | succ L ih => rw [Finset.sum_range_succ, mul_add, ih]; ring

private lemma nat_div_mod_of_eq {k q r m : ℕ} (hr1 : 1 ≤ r) (hr2 : r ≤ m)
    (hk : k = m * q + r) : (k - 1) / m = q ∧ (k - 1) % m + 1 = r := by
  have hm : 0 < m := by omega
  have hk1 : k - 1 = m * q + (r - 1) := by omega
  have hrlt : r - 1 < m := by omega
  exact ⟨by rw [hk1, Nat.mul_add_div hm, Nat.div_eq_of_lt hrlt, add_zero],
    by rw [hk1, Nat.mul_add_mod, Nat.mod_eq_of_lt hrlt]; omega⟩

/-! ### 2. Higher-Dimensional Fractional Results -/

private lemma triangularGrid_two_eq (d : ℕ) :
    triangularGrid d 2 =
      insert (0 : Fin d → ℝ) (Finset.univ.image fun i : Fin d ↦ Pi.single i (1 : ℝ)) := by
  ext p
  simp only [mem_triangularGrid_iff, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and]
  refine ⟨?_, ?_⟩
  · rintro ⟨x, hx, rfl⟩
    by_cases h0 : ∑ i : Fin d, x i = 0
    · left; rw [Finset.sum_eq_zero_iff] at h0; ext i; simp [h0 i (Finset.mem_univ i)]
    · right
      obtain ⟨i, hi⟩ : ∃ i : Fin d, x i ≠ 0 := by
        by_contra h; push Not at h; exact h0 (Finset.sum_eq_zero fun i _ ↦ h i)
      have := Finset.single_le_sum (f := x) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
      refine ⟨i, funext fun j ↦ ?_⟩
      by_cases hji : j = i
      · subst hji; simp [show x j = 1 by omega]
      · have := Finset.add_sum_erase Finset.univ x (Finset.mem_univ i)
        have := Finset.single_le_sum (f := x) (fun _ _ ↦ Nat.zero_le _)
          (Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩)
        simp [Pi.single_eq_of_ne hji, show x j = 0 by omega]
  · rintro (rfl | ⟨i, rfl⟩)
    · exact ⟨0, by simp, by ext j; simp⟩
    · exact ⟨Pi.single i 1, by simp, funext fun j ↦ by by_cases h : j = i <;> simp [h]⟩

private lemma card_triangularGrid_two (d : ℕ) : (triangularGrid d 2).card = d + 1 := by
  rw [triangularGrid_two_eq]
  have hnot : (0 : Fin d → ℝ) ∉ Finset.univ.image (fun i : Fin d ↦ Pi.single i (1 : ℝ)) := by
    simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
    intro i h; simpa using congrFun h i
  rw [Finset.card_insert_of_notMem hnot, Finset.card_image_of_injective _ (fun i j h ↦ by
    by_contra hij; simpa [Pi.single_eq_of_ne hij] using congrFun h i)]
  simp

/-- Proposition `prop:f2d` (`arXiv:2307.13257v1`, lines 687–697): for every $d \ge 1$,
$f^*(2, d) = 1 + 1/d$. -/
theorem prop_f2d {d : ℕ} (hd : 1 ≤ d) : fractionalCoverNum 2 d = 1 + 1 / (d : ℝ) := by
  classical
  have hd0 : 0 < d := hd; have hdR : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd0.ne'
  apply le_antisymm
  · let w : AffineHyperplane ℝ (Fin d → ℝ) →₀ ℝ :=
      (∑ i : Fin d, Finsupp.single (coordHyperplane i 0) (1 / (d : ℝ))) +
        Finsupp.single (diagHyperplane hd0 1) (1 / (d : ℝ))
    have hw_cov : IsFractionalCover 2 d w := by
      rw [isFractionalCover_iff]
      refine ⟨fun H ↦ ?_, fun p hp ↦ ?_⟩
      · simp only [w, Finsupp.add_apply, finsupp_finset_sum_apply]
        exact add_nonneg (Finset.sum_nonneg fun i _ ↦ by
          rw [Finsupp.single_apply]; split_ifs <;> positivity)
          (by rw [Finsupp.single_apply]; split_ifs <;> positivity)
      · rw [triangularGrid_two_eq, Finset.mem_insert, Finset.mem_image] at hp
        simp only [w, finsupp_sum_ite_add, finsupp_sum_ite_finset_sum, finsupp_sum_ite_single]
        rcases hp with rfl | ⟨j, -, rfl⟩
        · have h0 : ∀ i : Fin d, (0 : Fin d → ℝ) ∈ coordHyperplane i 0 := fun i ↦ by simp
          simp only [h0, ↓reduceIte, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul]
          have h1 : (d : ℝ) * (1 / (d : ℝ)) = 1 := by field_simp
          have h2 : (0 : ℝ) ≤ if (0 : Fin d → ℝ) ∈ diagHyperplane hd0 1 then 1 / (d : ℝ) else 0 :=
            by split_ifs <;> positivity
          linarith
        · have hdiag : (Pi.single j (1 : ℝ)) ∈ diagHyperplane hd0 1 := by simp
          simp only [hdiag, ↓reduceIte]
          have hcongr :
              (∑ i : Fin d, if (Pi.single j (1 : ℝ)) ∈ coordHyperplane i 0 then 1 / (d : ℝ)
                else 0) = ∑ i : Fin d, if i = j then (0 : ℝ) else 1 / (d : ℝ) :=
            Finset.sum_congr rfl fun i _ ↦ by by_cases hij : i = j <;> simp [hij]
          rw [hcongr, ← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
          simp only [↓reduceIte, zero_add]
          rw [show ∑ i ∈ Finset.univ.erase j, (if i = j then (0 : ℝ) else 1 / (d : ℝ)) =
              ∑ _i ∈ Finset.univ.erase j, (1 / (d : ℝ)) from
              Finset.sum_congr rfl fun i hi ↦ by simp [Finset.ne_of_mem_erase hi],
            Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ,
            Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub hd, Nat.cast_one]
          have : ((d : ℝ) - 1) * (1 / (d : ℝ)) + 1 / (d : ℝ) = 1 := by field_simp; ring
          linarith
    have hw_wt : fractionalCoverWeight w = 1 + 1 / (d : ℝ) := by
      simp only [w, fractionalCoverWeight_add, fractionalCoverWeight_finset_sum,
        fractionalCoverWeight_single, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]; field_simp
    exact hw_wt ▸ fractionalCoverNum_le hw_cov
  · have hmass : ∑ _p ∈ triangularGrid d 2, (1 / (d : ℝ)) ≤ fractionalCoverNum 2 d := by
      refine le_fractionalCoverNum_of_mass hd0 (fun _ ↦ 1 / (d : ℝ)) (fun _ _ ↦ by positivity) ?_
      intro H
      obtain ⟨p₀, hp₀, hp₀H⟩ : ∃ p ∈ triangularGrid d 2, p ∉ H := by
        by_contra hall; push Not at hall
        obtain ⟨f, hf, c, rfl⟩ := exists_dual_eq_of_affineHyperplane H
        have h0 := hall 0 (by rw [triangularGrid_two_eq]; exact Finset.mem_insert_self _ _)
        simp only [AffineHyperplane.mem_mkOfDual_iff, map_zero] at h0
        have hc : c = 0 := h0.symm
        have hbasis : ∀ i : Fin d, f (Pi.single i (1 : ℝ)) = 0 := fun i ↦ by
          have hi := hall (Pi.single i (1 : ℝ)) (by
            rw [triangularGrid_two_eq]
            exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
          simp only [AffineHyperplane.mem_mkOfDual_iff, hc] at hi; exact hi
        apply hf; refine LinearMap.ext fun v ↦ ?_
        rw [show v = ∑ i : Fin d, v i • Pi.single i (1 : ℝ) from
          funext fun j ↦ by simp [Finset.sum_apply, Pi.single_apply], map_sum]
        exact Finset.sum_eq_zero fun i _ ↦ by simp [hbasis i]
      have hss : (triangularGrid d 2).filter (fun p ↦ p ∈ H) ⊂ triangularGrid d 2 :=
        (Finset.ssubset_iff_of_subset (Finset.filter_subset _ _)).mpr ⟨p₀, hp₀, by simp [hp₀H]⟩
      have hcard : ((triangularGrid d 2).filter (fun p ↦ p ∈ H)).card ≤ d := by
        have hlt := Finset.card_lt_card hss; rw [card_triangularGrid_two] at hlt; omega
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard) (by positivity)).trans_eq
        (by field_simp)
    have htot : ∑ _p ∈ triangularGrid d 2, (1 / (d : ℝ)) = 1 + 1 / (d : ℝ) := by
      rw [Finset.sum_const, card_triangularGrid_two, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
      field_simp
    linarith

private noncomputable def pairHyperplane {i j : Fin 3} (hij : i ≠ j) (c : ℝ) :
    AffineHyperplane ℝ (Fin 3 → ℝ) :=
  AffineHyperplane.mkOfDual
    (f := LinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) i +
          LinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) j)
    (fun h ↦ by
      have := LinearMap.congr_fun h (Pi.single i (1 : ℝ))
      simp [Pi.single_eq_of_ne hij.symm] at this) c

/-- Proposition `conjfails` (`arXiv:2307.13257v1`, lines 701–711): $f^*(3, 3) \le 11/6$. -/
theorem prop_conjfails : fractionalCoverNum 3 3 ≤ 11 / 6 := by
  classical
  have h01 : (0 : Fin 3) ≠ 1 := by decide
  have h02 : (0 : Fin 3) ≠ 2 := by decide
  have h12 : (1 : Fin 3) ≠ 2 := by decide
  let w : AffineHyperplane ℝ (Fin 3 → ℝ) →₀ ℝ :=
    Finsupp.single (coordHyperplane (0 : Fin 3) 0) (1 / 3) +
    Finsupp.single (coordHyperplane (1 : Fin 3) 0) (1 / 3) +
    Finsupp.single (coordHyperplane (2 : Fin 3) 0) (1 / 3) +
    Finsupp.single (diagHyperplane (d := 3) (by decide) 2) (1 / 3) +
    Finsupp.single (pairHyperplane h01 1) (1 / 6) +
    Finsupp.single (pairHyperplane h02 1) (1 / 6) +
    Finsupp.single (pairHyperplane h12 1) (1 / 6)
  have hw_cov : IsFractionalCover 3 3 w := by
    rw [isFractionalCover_iff]
    refine ⟨fun H ↦ ?_, fun p hp ↦ ?_⟩
    · have hs : ∀ (K : AffineHyperplane ℝ (Fin 3 → ℝ)) (r : ℝ), 0 ≤ r →
          0 ≤ Finsupp.single K r H := fun K r hr ↦ by
        rw [Finsupp.single_apply]; split_ifs <;> linarith
      simp only [w, Finsupp.add_apply]
      exact add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg
        (hs _ _ (by norm_num)) (hs _ _ (by norm_num))) (hs _ _ (by norm_num)))
        (hs _ _ (by norm_num))) (hs _ _ (by norm_num))) (hs _ _ (by norm_num)))
        (hs _ _ (by norm_num))
    · rw [mem_triangularGrid_iff] at hp; rcases hp with ⟨x, hx, rfl⟩
      rw [Fin.sum_univ_three] at hx
      simp only [w, finsupp_sum_ite_add, finsupp_sum_ite_single, mem_coordHyperplane_iff,
        mem_diagHyperplane_iff, pairHyperplane, AffineHyperplane.mem_mkOfDual_iff,
        LinearMap.add_apply, LinearMap.proj_apply, Fin.sum_univ_three]
      rcases (show x 0 = 0 ∨ x 0 = 1 ∨ x 0 = 2 by omega) with h0 | h0 | h0 <;>
      rcases (show x 1 = 0 ∨ x 1 = 1 ∨ x 1 = 2 by omega) with h1 | h1 | h1 <;>
      rcases (show x 2 = 0 ∨ x 2 = 1 ∨ x 2 = 2 by omega) with h2 | h2 | h2
      all_goals first | omega | (simp [h0, h1, h2]; norm_num)
  have hw_wt : fractionalCoverWeight w = 11 / 6 := by
    simp only [w, fractionalCoverWeight_add, fractionalCoverWeight_single]; norm_num
  exact hw_wt ▸ fractionalCoverNum_le hw_cov

/-! ### 3. Finite-$n$ Standard-Cover Upper Bounds for $k = 1, 2$ -/

/-- Standard-hyperplane upper bound for Theorem `prop:1ce2ce`(a) (`arXiv:2307.13257v1`, line 612):
$f_{\mathrm{std}}(n, d, 1) \le n$ for every $d \ge 1$. -/
theorem stdCoverNum_one_upper (n : ℕ) {d : ℕ} (hd : 1 ≤ d) : stdCoverNum n d 1 ≤ n := by
  simpa [card_trivialStdKCover] using stdCoverNum_le_card (isStdKCover_trivialStdKCover n hd 1)

/-- Standard-hyperplane upper bound for Theorem `prop:1ce2ce`(b) (`arXiv:2307.13257v1`,
lines 628–645): $f_{\mathrm{std}}(n, d, 2) \le n + \lceil n / d \rceil$ for every $d \ge 1$. -/
theorem stdCoverNum_two_upper (n : ℕ) {d : ℕ} (hd : 1 ≤ d) :
    stdCoverNum n d 2 ≤ n + ⌈(n : ℝ) / (d : ℝ)⌉₊ := by
  rw [nat_ceil_div_eq n hd]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [stdCoverNum_zero_left]
  let b := (n + d - 1) / d; let S := n + b; let q := S / (d + 1); let r := S % (d + 1)
  have hSr : q * (d + 1) + r = S := by rw [mul_comm]; exact Nat.div_add_mod S (d + 1)
  have hrlt : r < d + 1 := Nat.mod_lt S (by omega)
  have hnb : n ≤ d * b := by
    have hdm : d * b + (n + d - 1) % d = n + d - 1 := Nat.div_add_mod (n + d - 1) d
    have := Nat.mod_lt (n + d - 1) hd; omega
  have hb_le : b ≤ n := by
    have hnd : n + d ≤ d * (n + 1) := by nlinarith
    have : b < n + 1 := Nat.div_lt_of_lt_mul (by omega : n + d - 1 < d * (n + 1)); omega
  have hq_le : q ≤ n := by
    have h2 : q * (d + 1) ≤ 2 * n := by omega
    nlinarith
  have hq_lt_of_rpos : 0 < r → q < n := fun hrpos ↦ by
    by_cases hd1 : d = 1
    · subst hd1
      have : b = n := by dsimp [b]; omega
      have : r = (2 * n) % 2 := by dsimp [r, S]; omega
      omega
    · have : 2 ≤ d := by omega
      have h2 : q * (d + 1) ≤ 2 * n := by omega
      nlinarith
  let t : Fin d → ℕ := fun i ↦ if i.val < r then q + 1 else q
  let C : Multiset (AffineHyperplane ℝ (Fin d → ℝ)) :=
    ((Finset.univ : Finset (Fin d)).val.bind fun i ↦
      (Finset.range (t i)).val.map fun c : ℕ ↦ coordHyperplane i (c : ℝ)) +
    ((Finset.range q).val.map fun c : ℕ ↦ diagHyperplane hd ((n - 1 - c : ℕ) : ℝ))
  have hsum_t : ∑ i : Fin d, t i = q * d + r := by
    rw [show ∑ i : Fin d, t i = ∑ i : Fin d, (q + if i.val < r then 1 else 0) from
        Finset.sum_congr rfl fun i _ ↦ by dsimp [t]; split_ifs <;> omega,
      Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul, mul_comm d q, Finset.sum_boole]
    have hbij : (Finset.univ.filter fun i : Fin d ↦ i.val < r).card = (Finset.range r).card :=
      Finset.card_bij (fun i _ ↦ i.val)
        (fun _ hi ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hi).2)
        (fun _ _ _ _ h ↦ Fin.ext h) fun m hm ↦
          ⟨⟨m, by have := Finset.mem_range.mp hm; omega⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hm⟩, rfl⟩
    simp [hbij]
  have hcardC : C.card = S := by
    simp only [C, Multiset.card_add, Multiset.card_bind, Function.comp_def, Multiset.card_map,
      Finset.card_val, Finset.card_range]
    change (∑ i : Fin d, t i) + q = S; rw [hsum_t]; nlinarith
  have hstd : IsStdKCover n d 2 C := by
    rw [isStdKCover_iff, isKCover_iff]
    refine ⟨fun p hp ↦ ?_, fun H hH ↦ ?_⟩
    · rw [mem_triangularGrid_iff] at hp; rcases hp with ⟨x, hx, rfl⟩
      let good := Finset.univ.filter fun i : Fin d ↦ x i < t i
      have hgood_le : good.card ≤
          coverMultiplicity
            ((Finset.univ : Finset (Fin d)).val.bind fun i ↦
              (Finset.range (t i)).val.map fun c : ℕ ↦ coordHyperplane i (c : ℝ))
            (fun j ↦ (x j : ℝ)) := by
        rw [coverMultiplicity_finset_bind]
        calc good.card = ∑ i : Fin d, if x i < t i then 1 else 0 := by simp [good, Finset.sum_boole]
          _ ≤ _ := Finset.sum_le_sum fun i _ ↦ by
                split_ifs with hlt
                · exact one_le_coverMultiplicity_map_of_mem (Finset.range (t i)) _ _
                    (Finset.mem_range.mpr hlt) (by simp)
                · exact Nat.zero_le _
      rw [show coverMultiplicity C (fun j ↦ (x j : ℝ)) = _ from coverMultiplicity_add _ _ _]
      have hdn : (d + 1) * n ≤ d * S := by dsimp only [S]; nlinarith
      have hnqdr : n ≤ q * d + r := by nlinarith
      by_cases hg2 : 2 ≤ good.card
      · omega
      have hg_pos : 1 ≤ good.card := by
        by_contra h0
        have hemp : good = ∅ := Finset.card_eq_zero.mp (by omega)
        have : q * d + r ≤ ∑ i : Fin d, x i := hsum_t ▸ Finset.sum_le_sum fun i _ ↦ by
          by_contra hlt
          have : i ∈ good := Finset.mem_filter.mpr ⟨Finset.mem_univ i, by omega⟩
          simp [hemp] at this
        omega
      obtain ⟨i₀, hi₀⟩ := Finset.card_eq_one.mp (by omega : good.card = 1)
      have hsum_ge : ∑ i ∈ Finset.univ.erase i₀, t i ≤ ∑ i : Fin d, x i :=
        (Finset.sum_le_sum fun i hi ↦ by
          by_contra hlt
          have hmem : i ∈ good := Finset.mem_filter.mpr ⟨Finset.mem_univ i, by omega⟩
          rw [hi₀, Finset.mem_singleton] at hmem; exact (Finset.ne_of_mem_erase hi) hmem).trans
          (Finset.sum_le_sum_of_subset (Finset.erase_subset i₀ Finset.univ))
      have hsum_erase : ∑ i ∈ Finset.univ.erase i₀, t i + t i₀ = q * d + r := by
        rw [add_comm, Finset.add_sum_erase _ _ (Finset.mem_univ i₀), hsum_t]
      have hn_le_sq : n ≤ (∑ i : Fin d, x i) + q := by
        rcases Nat.eq_zero_or_pos r with hr0 | hrpos
        · have : t i₀ = q := by simp [t, hr0]
          omega
        · have : n < q * d + r :=
            Nat.lt_of_mul_lt_mul_left (show (d + 1) * n < (d + 1) * (q * d + r) by nlinarith)
          have : t i₀ ≤ q + 1 := by dsimp [t]; split_ifs <;> omega
          omega
      have hdiag := one_le_coverMultiplicity_map_of_mem (Finset.range q)
        (fun c : ℕ ↦ diagHyperplane hd ((n - 1 - c : ℕ) : ℝ)) (fun j ↦ (x j : ℝ))
        (Finset.mem_range.mpr (by omega : n - 1 - ∑ i : Fin d, x i < q))
        (by rw [mem_diagHyperplane_iff,
          show n - 1 - (n - 1 - ∑ i : Fin d, x i) = ∑ i : Fin d, x i by omega]; simp)
      omega
    · rw [isStandardHyperplane_iff]
      simp only [C, Multiset.mem_add, Multiset.mem_bind, Multiset.mem_map, Finset.mem_val,
        Finset.mem_univ, Finset.mem_range, true_and] at hH
      rcases hH with ⟨i, c, hc, rfl⟩ | ⟨c, hc, rfl⟩
      · refine Or.inl ⟨i, c, ?_, rfl⟩
        dsimp [t] at hc; split_ifs at hc with hir
        · have := hq_lt_of_rpos (by omega); omega
        · omega
      · exact Or.inr ⟨hd, c, by omega, rfl⟩
  exact (stdCoverNum_le_card hstd).trans hcardC.le

/-! ### 4. Unified Block Standard Cover Construction -/

private noncomputable def blockStdCover (n : ℕ) {d : ℕ} (hd : 0 < d) (L M : ℕ) :
    Multiset (AffineHyperplane ℝ (Fin d → ℝ)) :=
  let b := (n + M - 1) / M
  (Finset.range L).val.bind fun j ↦
    ((Finset.univ : Finset (Fin d)).val.bind fun i ↦
      (Finset.range (min ((j + 1) * b) n)).val.map fun c : ℕ ↦ coordHyperplane i (c : ℝ)) +
    ((Finset.range (min ((j + 1) * b) n)).val.map fun c : ℕ ↦
      diagHyperplane hd ((n - 1 - c : ℕ) : ℝ))

private lemma card_blockStdCover_le (n : ℕ) {d : ℕ} (hd : 0 < d) (L M : ℕ) :
    (blockStdCover n hd L M).card ≤
      (d + 1) * ((n + M - 1) / M) * ∑ j ∈ Finset.range L, (j + 1) := by
  let b := (n + M - 1) / M
  have hcard : (blockStdCover n hd L M).card =
      ∑ j ∈ Finset.range L, (d + 1) * min ((j + 1) * b) n := by
    simp only [blockStdCover, Multiset.card_bind, Function.comp_def, Multiset.card_add,
      Multiset.card_map, Finset.card_val, Finset.card_range]
    change ∑ j ∈ Finset.range L, ((∑ _i : Fin d, min ((j + 1) * b) n) + min ((j + 1) * b) n) = _
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]; ring
  rw [hcard, Finset.mul_sum]
  exact Finset.sum_le_sum fun j _ ↦
    (Nat.mul_le_mul_left _ (Nat.min_le_left _ _)).trans_eq (by ring)

private lemma isStdKCover_blockStdCover (n : ℕ) {d k L M : ℕ} (hd : 0 < d) (hM : 1 ≤ M)
    (hrel : k + M = (d + 1) * L + 1) : IsStdKCover n d k (blockStdCover n hd L M) := by
  rw [isStdKCover_iff, isKCover_iff]
  refine ⟨fun p hp ↦ ?_, fun H hH ↦ ?_⟩
  · rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp at hp
    rw [mem_triangularGrid_iff] at hp; rcases hp with ⟨x, hx, rfl⟩
    let b := (n + M - 1) / M
    have hb_pos : 0 < b := Nat.div_pos (by omega) hM
    have hn_le : n ≤ b * M := by
      have hdm : M * b + (n + M - 1) % M = n + M - 1 := Nat.div_add_mod (n + M - 1) M
      have := Nat.mod_lt (n + M - 1) hM; rw [mul_comm]; omega
    have hdiv_lt : ∀ a j, a / b ≤ j → a < (j + 1) * b := fun a j hle ↦ by
      have := Nat.div_add_mod a b; have := Nat.mod_lt a hb_pos; nlinarith
    have hmul_ge :
        (∑ i : Fin d, (L - x i / b)) + (L - (n - 1 - ∑ i : Fin d, x i) / b) ≤
          coverMultiplicity (blockStdCover n hd L M) (fun i ↦ (x i : ℝ)) := by
      unfold blockStdCover; rw [coverMultiplicity_finset_bind]
      calc (∑ i : Fin d, (L - x i / b)) + (L - (n - 1 - ∑ i : Fin d, x i) / b)
          = (∑ i : Fin d, ∑ j ∈ Finset.range L, if x i / b ≤ j then 1 else 0) +
              ∑ j ∈ Finset.range L, if (n - 1 - ∑ i : Fin d, x i) / b ≤ j then 1 else 0 := by
            simp only [sum_range_ite_le]
        _ = ∑ j ∈ Finset.range L, ((∑ i : Fin d, if x i / b ≤ j then 1 else 0) +
              (if (n - 1 - ∑ i : Fin d, x i) / b ≤ j then 1 else 0)) := by
            rw [Finset.sum_comm, Finset.sum_add_distrib]
        _ ≤ _ := Finset.sum_le_sum fun j _ ↦ by
            rw [coverMultiplicity_add, coverMultiplicity_finset_bind]
            refine Nat.add_le_add (Finset.sum_le_sum fun i _ ↦ ?_) ?_
            · split_ifs with hle
              · have hxi_n : x i < n := lt_of_le_of_lt
                  (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)) hx
                exact one_le_coverMultiplicity_map_of_mem _ _ _
                  (Finset.mem_range.mpr (lt_min (hdiv_lt _ _ hle) hxi_n)) (by simp)
              · exact Nat.zero_le _
            · split_ifs with hle
              · let t := n - 1 - ∑ i : Fin d, x i
                exact one_le_coverMultiplicity_map_of_mem _ _ _
                  (Finset.mem_range.mpr (lt_min (hdiv_lt _ _ hle) (by omega)))
                  (by rw [mem_diagHyperplane_iff, show n - 1 - t = ∑ i : Fin d, x i by omega]; simp)
              · exact Nat.zero_le _
    let s := ∑ i : Fin d, x i; let C := ∑ i : Fin d, (L - x i / b); let t := n - 1 - s
    have hC_le : C ≤ d * L := (Finset.sum_le_sum fun i _ ↦ Nat.sub_le L _).trans (by simp)
    have hprod_le : b * (d * L - C) ≤ s := by
      have h2 : ∑ i : Fin d, (L - (L - x i / b)) = d * L - C := by
        have hadd : ∑ i : Fin d, ((L - (L - x i / b)) + (L - x i / b)) = d * L := by
          simp [fun i ↦ Nat.sub_add_cancel (Nat.sub_le L (x i / b))]
        rw [Finset.sum_add_distrib] at hadd; dsimp only [C]; omega
      rw [← h2, Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ ↦
        (Nat.mul_le_mul_left b (by generalize x i / b = u; omega)).trans (Nat.mul_div_le (x i) b)
    have hlt_M : d * L - C < M := Nat.lt_of_mul_lt_mul_left (show b * (d * L - C) < b * M by omega)
    have ht_lt : t < b * (M - (d * L - C)) := by rw [Nat.mul_sub_left_distrib]; omega
    have ht_div : t / b < M - (d * L - C) := Nat.div_lt_of_lt_mul ht_lt
    have hrel' : k + M = d * L + L + 1 := by nlinarith
    exact (show k ≤ C + (L - t / b) by omega).trans hmul_ge
  · rw [isStandardHyperplane_iff]
    simp only [blockStdCover, Multiset.mem_bind, Multiset.mem_add, Multiset.mem_map,
      Finset.mem_val, Finset.mem_range, Finset.mem_univ, true_and] at hH
    rcases hH with ⟨j, -, ⟨i, c, hc, rfl⟩ | ⟨c, hc, rfl⟩⟩
    · exact Or.inl ⟨i, c, lt_of_lt_of_le hc (Nat.min_le_right _ _), rfl⟩
    · exact Or.inr ⟨hd, c, lt_of_lt_of_le hc (Nat.min_le_right _ _), rfl⟩

private lemma stdCoverNum_le_block_real (n : ℕ) {d k L M : ℕ} (hd : 0 < d) (hM : 1 ≤ M)
    (hrel : k + M = (d + 1) * L + 1) :
    (stdCoverNum n d k : ℝ) ≤
      ((d : ℝ) + 1) * (L : ℝ) * ((L : ℝ) + 1) / (2 * (M : ℝ)) * (n : ℝ) +
        ((d : ℝ) + 1) * (L : ℝ) * ((L : ℝ) + 1) / 2 := by
  have hle := (stdCoverNum_le_card (isStdKCover_blockStdCover n hd hM hrel)).trans
    (card_blockStdCover_le n hd L M)
  have hsumR : ((∑ j ∈ Finset.range L, (j + 1) : ℕ) : ℝ) = (L : ℝ) * ((L : ℝ) + 1) / 2 := by
    have : (2 : ℝ) * ((∑ j ∈ Finset.range L, (j + 1) : ℕ) : ℝ) = (L : ℝ) * ((L : ℝ) + 1) := by
      exact_mod_cast two_mul_sum_range_succ L
    linarith
  have hbR : (((n + M - 1) / M : ℕ) : ℝ) ≤ (n : ℝ) / (M : ℝ) + 1 := by
    rw [← nat_ceil_div_eq n hM]; exact le_of_lt (Nat.ceil_lt_add_one (by positivity))
  have hleR : (stdCoverNum n d k : ℝ) ≤
      ((d : ℝ) + 1) * (((n + M - 1) / M : ℕ) : ℝ) * ((L : ℝ) * ((L : ℝ) + 1) / 2) := by
    rw [← hsumR]; exact_mod_cast hle
  have hmul := mul_le_mul_of_nonneg_left hbR
    (show (0 : ℝ) ≤ ((d : ℝ) + 1) * ((L : ℝ) * ((L : ℝ) + 1) / 2) by positivity)
  have h1 : ((d : ℝ) + 1) * (((n + M - 1) / M : ℕ) : ℝ) * ((L : ℝ) * ((L : ℝ) + 1) / 2) =
      ((d : ℝ) + 1) * ((L : ℝ) * ((L : ℝ) + 1) / 2) * (((n + M - 1) / M : ℕ) : ℝ) := by ring
  have h2 : ((d : ℝ) + 1) * ((L : ℝ) * ((L : ℝ) + 1) / 2) * ((n : ℝ) / (M : ℝ) + 1) =
      ((d : ℝ) + 1) * (L : ℝ) * ((L : ℝ) + 1) / (2 * (M : ℝ)) * (n : ℝ) +
        ((d : ℝ) + 1) * (L : ℝ) * ((L : ℝ) + 1) / 2 := by ring
  linarith

/-- Standard-hyperplane upper bound for Theorem `prop:1ce2ce`(c) (`arXiv:2307.13257v1`,
lines 673–681): $f_{\mathrm{std}}(n, d, 3) \le (d + 1) \lceil n / (d - 1) \rceil$ for $d \ge 3$. -/
theorem stdCoverNum_three_upper (n : ℕ) {d : ℕ} (hd : 3 ≤ d) :
    stdCoverNum n d 3 ≤ (d + 1) * ⌈(n : ℝ) / ((d - 1 : ℕ) : ℝ)⌉₊ := by
  have hd0 : 0 < d := by omega
  have hM : 1 ≤ d - 1 := by omega
  rw [nat_ceil_div_eq n hM]
  simpa using (stdCoverNum_le_card (isStdKCover_blockStdCover n hd0 hM
    (show 3 + (d - 1) = (d + 1) * 1 + 1 by omega))).trans (card_blockStdCover_le n hd0 1 (d - 1))

/-! ### 5. Canonical Slope $C_{d,k}$ and Proposition `upboundall` -/

/-- Canonical asymptotic upper-bound slope $C_{d,k}$ from Proposition `upboundall` and Conjecture
`megaconjecture` (`arXiv:2307.13257v1`, lines 714–720, 892–899). Returns `0` when `d = 0` or
`k = 0`. -/
noncomputable def upboundSlope (d k : ℕ) : ℝ :=
  if d = 0 ∨ k = 0 then 0
  else if d % 2 = 1 then
    let h := (d + 1) / 2; let q := (k - 1) / h; let r := (k - 1) % h + 1
    ((q : ℝ) + 1) * (1 + ((r : ℝ) - 1) / (((d : ℝ) + 1) * ((q : ℝ) + 2) / 2 - ((r : ℝ) - 1)))
  else
    let q := (k - 1) / (d + 1); let r := (k - 1) % (d + 1) + 1
    if r ≤ d / 2 + 1 then
      (2 * (q : ℝ) + 1) * (1 + ((r : ℝ) - 1) / (((d : ℝ) + 1) * ((q : ℝ) + 1) - ((r : ℝ) - 1)))
    else
      (2 * (q : ℝ) + 3) *
        (1 - ((d : ℝ) + 2 - (r : ℝ)) / (((d : ℝ) + 1) * ((q : ℝ) + 1) + ((d : ℝ) + 2 - (r : ℝ))))

/-- Closed-form evaluation of `upboundSlope d k` for odd `d`. -/
lemma upboundSlope_odd {d k q r : ℕ} (hd : Odd d) (hr1 : 1 ≤ r) (hr2 : r ≤ (d + 1) / 2)
    (hk : k = ((d + 1) / 2) * q + r) :
    upboundSlope d k = ((q : ℝ) + 1) *
      (1 + ((r : ℝ) - 1) / (((d : ℝ) + 1) * ((q : ℝ) + 2) / 2 - ((r : ℝ) - 1))) := by
  obtain ⟨m, rfl⟩ := hd
  have hmod : (2 * m + 1) % 2 = 1 := by omega
  have hne : ¬ (2 * m + 1 = 0 ∨ k = 0) := by omega
  obtain ⟨hq, hr⟩ := nat_div_mod_of_eq hr1 hr2 hk
  unfold upboundSlope; simp only [hne, hmod, ↓reduceIte, hq, hr]

/-- Closed-form evaluation of `upboundSlope d k` for even `d ≥ 2` and `1 ≤ r ≤ d / 2 + 1`. -/
lemma upboundSlope_even_le {d k q r : ℕ} (hd1 : 1 ≤ d) (hd : Even d) (hr1 : 1 ≤ r)
    (hr2 : r ≤ d / 2 + 1) (hk : k = (d + 1) * q + r) :
    upboundSlope d k = (2 * (q : ℝ) + 1) *
      (1 + ((r : ℝ) - 1) / (((d : ℝ) + 1) * ((q : ℝ) + 1) - ((r : ℝ) - 1))) := by
  obtain ⟨m, rfl⟩ := hd
  have hmod : (m + m) % 2 ≠ 1 := by omega
  have hne : ¬ (m + m = 0 ∨ k = 0) := by omega
  obtain ⟨hq, hr⟩ := nat_div_mod_of_eq hr1 (by omega : r ≤ m + m + 1) hk
  unfold upboundSlope; simp only [hne, hmod, hr2, ↓reduceIte, hq, hr]

/-- Closed-form evaluation of `upboundSlope d k` for even `d ≥ 2` and `d / 2 + 1 < r ≤ d + 1`. -/
lemma upboundSlope_even_gt {d k q r : ℕ} (hd1 : 1 ≤ d) (hd : Even d) (hr1 : d / 2 + 1 < r)
    (hr2 : r ≤ d + 1) (hk : k = (d + 1) * q + r) :
    upboundSlope d k = (2 * (q : ℝ) + 3) * (1 - ((d : ℝ) + 2 - (r : ℝ)) /
      (((d : ℝ) + 1) * ((q : ℝ) + 1) + ((d : ℝ) + 2 - (r : ℝ)))) := by
  obtain ⟨m, rfl⟩ := hd
  have hmod : (m + m) % 2 ≠ 1 := by omega
  have hne : ¬ (m + m = 0 ∨ k = 0) := by omega
  obtain ⟨hq, hr⟩ := nat_div_mod_of_eq (by omega) hr2 hk
  have hnotle : ¬ r ≤ (m + m) / 2 + 1 := by omega
  unfold upboundSlope; simp only [hne, hmod, hnotle, ↓reduceIte, hq, hr]

/-- Unified standard-cover upper bound $f_{\mathrm{std}}(n, d, k) \le C_{d,k} n + C$ for all
$d \ge 1$ and $k \ge 1$. -/
theorem stdCoverNum_le_upboundSlope {d k : ℕ} (hd : 1 ≤ d) (hk : 1 ≤ k) :
    ∃ C : ℝ, ∀ n : ℕ, (stdCoverNum n d k : ℝ) ≤ upboundSlope d k * (n : ℝ) + C := by
  rcases Nat.even_or_odd d with hdeven | hdodd
  · let q := (k - 1) / (d + 1); let r := (k - 1) % (d + 1) + 1
    have hr1 : 1 ≤ r := by omega
    have hr2 : r ≤ d + 1 := by have := Nat.mod_lt (k - 1) (show 0 < d + 1 by omega); omega
    have hk_eq : k = (d + 1) * q + r := by
      have hdm : (d + 1) * q + (k - 1) % (d + 1) = k - 1 := Nat.div_add_mod (k - 1) (d + 1); omega
    by_cases hle : r ≤ d / 2 + 1
    · let L := 2 * q + 1; let M := (d + 1) * (q + 1) - (r - 1)
      have hr_le : r ≤ (d + 1) * (q + 1) := by nlinarith
      have hM : 1 ≤ M := by dsimp [M]; omega
      have hrel : k + M = (d + 1) * L + 1 := by
        have : (d + 1) * q + (d + 1) * (q + 1) = (d + 1) * L := by dsimp [L]; ring
        dsimp [M]; omega
      have hMR : (M : ℝ) = ((d : ℝ) + 1) * ((q : ℝ) + 1) - ((r : ℝ) - 1) := by
        dsimp [M]; rw [Nat.cast_sub (by omega : r - 1 ≤ (d + 1) * (q + 1)), Nat.cast_sub hr1]
        push_cast; ring
      have hslope : ((d : ℝ) + 1) * (L : ℝ) * ((L : ℝ) + 1) / (2 * (M : ℝ)) = upboundSlope d k := by
        rw [upboundSlope_even_le hd hdeven hr1 hle hk_eq, ← hMR]
        have hMpos : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have hLR : (L : ℝ) = 2 * (q : ℝ) + 1 := by push_cast [L]; ring
        rw [hLR]; field_simp [hMpos]; rw [hMR]; ring
      exact ⟨_, fun n ↦ hslope ▸ stdCoverNum_le_block_real n hd hM hrel⟩
    · let L := 2 * q + 2; let M := (d + 1) * (q + 1) + (d + 2 - r)
      have hM : 1 ≤ M := by dsimp [M]; nlinarith
      have hrel : k + M = (d + 1) * L + 1 := by
        have : (d + 1) * q + (d + 1) * (q + 1) + (d + 1) = (d + 1) * L := by dsimp [L]; ring
        dsimp [M]; omega
      have hMR : (M : ℝ) = ((d : ℝ) + 1) * ((q : ℝ) + 1) + ((d : ℝ) + 2 - (r : ℝ)) := by
        dsimp [M]; rw [Nat.cast_add, Nat.cast_sub (by omega : r ≤ d + 2)]; push_cast; ring
      have hslope : ((d : ℝ) + 1) * (L : ℝ) * ((L : ℝ) + 1) / (2 * (M : ℝ)) = upboundSlope d k := by
        rw [upboundSlope_even_gt hd hdeven (by omega) hr2 hk_eq, ← hMR]
        have hMpos : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have hLR : (L : ℝ) = 2 * (q : ℝ) + 2 := by push_cast [L]; ring
        rw [hLR]; field_simp [hMpos]; rw [hMR]; ring
      exact ⟨_, fun n ↦ hslope ▸ stdCoverNum_le_block_real n hd hM hrel⟩
  · obtain ⟨m, rfl⟩ := hdodd
    let q := (k - 1) / (m + 1); let r := (k - 1) % (m + 1) + 1
    have hr1 : 1 ≤ r := by omega
    have hr2m : r ≤ m + 1 := by have := Nat.mod_lt (k - 1) (show 0 < m + 1 by omega); omega
    have hk_m : k = (m + 1) * q + r := by
      have hdm : (m + 1) * q + (k - 1) % (m + 1) = k - 1 := Nat.div_add_mod (k - 1) (m + 1); omega
    have hh : (2 * m + 1 + 1) / 2 = m + 1 := by omega
    let L := q + 1; let M := (m + 1) * (q + 2) - (r - 1)
    have hr_le : r ≤ (m + 1) * (q + 2) := by nlinarith
    have hM : 1 ≤ M := by dsimp [M]; omega
    have hrel : k + M = (2 * m + 1 + 1) * L + 1 := by
      have : (m + 1) * q + (m + 1) * (q + 2) = (2 * m + 1 + 1) * L := by dsimp [L]; ring
      dsimp [M]; omega
    have hMR : (M : ℝ) = (((2 * m + 1 : ℕ) : ℝ) + 1) * ((q : ℝ) + 2) / 2 - ((r : ℝ) - 1) := by
      dsimp [M]; rw [Nat.cast_sub (by omega : r - 1 ≤ (m + 1) * (q + 2)), Nat.cast_sub hr1]
      push_cast; ring
    have hslope : (((2 * m + 1 : ℕ) : ℝ) + 1) * (L : ℝ) * ((L : ℝ) + 1) / (2 * (M : ℝ)) =
        upboundSlope (2 * m + 1) k := by
      rw [upboundSlope_odd ⟨m, rfl⟩ hr1 (by omega) (by rw [hh]; exact hk_m), ← hMR]
      have hMpos : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hLR : (L : ℝ) = (q : ℝ) + 1 := by push_cast [L]; ring
      rw [hLR]; field_simp [hMpos]; rw [hMR]; ring
    exact ⟨_, fun n ↦ hslope ▸ stdCoverNum_le_block_real n (by omega) hM hrel⟩

/-- Unified general-cover upper bound $f(n, d, k) \le C_{d,k} n + C$ for all $d \ge 1$ and
$k \ge 1$. -/
theorem coverNum_le_upboundSlope {d k : ℕ} (hd : 1 ≤ d) (hk : 1 ≤ k) :
    ∃ C : ℝ, ∀ n : ℕ, (coverNum n d k : ℝ) ≤ upboundSlope d k * (n : ℝ) + C := by
  obtain ⟨C, hC⟩ := stdCoverNum_le_upboundSlope hd hk
  exact ⟨C, fun n ↦ (Nat.cast_le.mpr (coverNum_le_stdCoverNum n hd k)).trans (hC n)⟩

/-- Proposition `upboundall` (`arXiv:2307.13257v1`, lines 714–716) for odd dimension $d$: both
$f_{\mathrm{std}}(n, d, k)$ and $f(n, d, k)$ are bounded above by $C_{d,k} n + O_{d,k}(1)$. -/
theorem prop_upboundall_odd {d k q r : ℕ} (hd : Odd d) (hr1 : 1 ≤ r) (hr2 : r ≤ (d + 1) / 2)
    (hk : k = ((d + 1) / 2) * q + r) :
    ∃ C : ℝ, ∀ n : ℕ,
      let slope := ((q : ℝ) + 1) *
        (1 + ((r : ℝ) - 1) / (((d : ℝ) + 1) * ((q : ℝ) + 2) / 2 - ((r : ℝ) - 1)))
      (stdCoverNum n d k : ℝ) ≤ slope * (n : ℝ) + C ∧
      (coverNum n d k : ℝ) ≤ slope * (n : ℝ) + C := by
  have hd1 : 1 ≤ d := by obtain ⟨m, rfl⟩ := hd; omega
  obtain ⟨C, hC⟩ := stdCoverNum_le_upboundSlope hd1 (by omega : 1 ≤ k)
  rw [upboundSlope_odd hd hr1 hr2 hk] at hC
  exact ⟨C, fun n ↦ ⟨hC n, (Nat.cast_le.mpr (coverNum_le_stdCoverNum n hd1 k)).trans (hC n)⟩⟩

/-- Proposition `upboundall` (`arXiv:2307.13257v1`, lines 717–720) for even dimension $d \ge 2$:
both $f_{\mathrm{std}}(n, d, k)$ and $f(n, d, k)$ are bounded above by $C_{d,k} n + O_{d,k}(1)$. -/
theorem prop_upboundall_even {d k q r : ℕ} (hd1 : 1 ≤ d) (hd : Even d) (hr1 : 1 ≤ r)
    (hr2 : r ≤ d + 1) (hk : k = (d + 1) * q + r) :
    ∃ C : ℝ, ∀ n : ℕ,
      let slope := if r ≤ d / 2 + 1 then
        (2 * (q : ℝ) + 1) * (1 + ((r : ℝ) - 1) / (((d : ℝ) + 1) * ((q : ℝ) + 1) - ((r : ℝ) - 1)))
      else (2 * (q : ℝ) + 3) * (1 - ((d : ℝ) + 2 - (r : ℝ)) /
        (((d : ℝ) + 1) * ((q : ℝ) + 1) + ((d : ℝ) + 2 - (r : ℝ))))
      (stdCoverNum n d k : ℝ) ≤ slope * (n : ℝ) + C ∧
      (coverNum n d k : ℝ) ≤ slope * (n : ℝ) + C := by
  obtain ⟨C, hC⟩ := stdCoverNum_le_upboundSlope hd1 (by omega : 1 ≤ k)
  refine ⟨C, fun n ↦ ?_⟩
  dsimp only
  by_cases hle : r ≤ d / 2 + 1
  · simp only [hle, ↓reduceIte, ← upboundSlope_even_le hd1 hd hr1 hle hk]
    exact ⟨hC n, (Nat.cast_le.mpr (coverNum_le_stdCoverNum n hd1 k)).trans (hC n)⟩
  · simp only [hle, ↓reduceIte, ← upboundSlope_even_gt hd1 hd (by omega) hr2 hk]
    exact ⟨hC n, (Nat.cast_le.mpr (coverNum_le_stdCoverNum n hd1 k)).trans (hC n)⟩

/-! ### 6. Upper Bounds for Theorem `3below` -/

/-- Exact evaluation of `upboundSlope d k` in the regime $k \ge 2$, $d \ge 2k - 3$ of Theorem
`3below`(a) (`arXiv:2307.13257v1`, line 817). -/
lemma upboundSlope_eq_3below_a {d k : ℕ} (hk : 2 ≤ k) (hd : 2 * k - 3 ≤ d) :
    upboundSlope d k = 1 + ((k : ℝ) - 1) / ((d : ℝ) - (k : ℝ) + 2) := by
  have hden : (d : ℝ) - (k : ℝ) + 2 ≠ 0 := by
    have : (k : ℝ) ≤ (d : ℝ) + 1 := by exact_mod_cast (show k ≤ d + 1 by omega)
    linarith
  by_cases hdeq : d = 2 * k - 3
  · rw [upboundSlope_odd ⟨k - 2, by omega⟩ (q := 1) (r := 1) le_rfl (by omega) (by omega)]
    have hdk : (d : ℝ) = 2 * (k : ℝ) - 3 := by
      have : (d : ℝ) + 3 = 2 * (k : ℝ) := by exact_mod_cast (show d + 3 = 2 * k by omega)
      linarith
    have hden' : (d : ℝ) - (k : ℝ) + 2 = (k : ℝ) - 1 := by linarith
    have hk1 : (k : ℝ) - 1 ≠ 0 := by rw [← hden']; exact hden
    rw [hden', Nat.cast_one, sub_self, zero_div, add_zero, mul_one, div_self hk1]
  · rcases Nat.even_or_odd d with hdeven | hdodd
    · rw [upboundSlope_even_le (by omega) hdeven (q := 0) (r := k) (by omega) (by omega) (by omega)]
      simp only [Nat.cast_zero]
      rw [show ((d : ℝ) + 1) * (0 + 1) - ((k : ℝ) - 1) = (d : ℝ) - (k : ℝ) + 2 by ring]; ring
    · have hr2 : k ≤ (d + 1) / 2 := by obtain ⟨m, rfl⟩ := hdodd; omega
      rw [upboundSlope_odd hdodd (q := 0) (r := k) (by omega) hr2 (by omega)]
      simp only [Nat.cast_zero]
      rw [show ((d : ℝ) + 1) * (0 + 2) / 2 - ((k : ℝ) - 1) = (d : ℝ) - (k : ℝ) + 2 by ring]; ring

/-- Standard-hyperplane upper bound for Theorem `3below`(a) (`arXiv:2307.13257v1`, line 817):
for $k \ge 2$ and $d \ge 2k - 3$, $f_{\mathrm{std}}(n, d, k) \le (1 + \frac{k-1}{d-k+2}) n + C$. -/
theorem thm_3below_a_upper {d k : ℕ} (hk : 2 ≤ k) (hd : 2 * k - 3 ≤ d) :
    ∃ C : ℝ, ∀ n : ℕ,
      (stdCoverNum n d k : ℝ) ≤ (1 + ((k : ℝ) - 1) / ((d : ℝ) - (k : ℝ) + 2)) * (n : ℝ) + C := by
  rw [← upboundSlope_eq_3below_a hk hd]; exact stdCoverNum_le_upboundSlope (by omega) (by omega)

/-- Exact evaluation of `upboundSlope d k` in the regime $k \ge 3$, $k - 2 \le d \le 2k - 3$ of
Theorem `3below`(b) (`arXiv:2307.13257v1`, line 837). -/
lemma upboundSlope_eq_3below_b {d k : ℕ} (hk : 3 ≤ k) (hd1 : k - 2 ≤ d) (hd2 : d ≤ 2 * k - 3) :
    upboundSlope d k = 2 + (2 * (k : ℝ) - 3 - (d : ℝ)) / (2 * (d : ℝ) + 3 - (k : ℝ)) := by
  have hden : 2 * (d : ℝ) + 3 - (k : ℝ) ≠ 0 := by
    have : (k : ℝ) ≤ 2 * (d : ℝ) + 2 := by exact_mod_cast (show k ≤ 2 * d + 2 by omega)
    linarith
  by_cases hdeq : d = k - 2
  · have hdk : (d : ℝ) = (k : ℝ) - 2 := by
      have : (d : ℝ) + 2 = (k : ℝ) := by exact_mod_cast (show d + 2 = k by omega)
      linarith
    rw [show 2 * (k : ℝ) - 3 - (d : ℝ) = 2 * (d : ℝ) + 3 - (k : ℝ) by linarith, div_self hden]
    rcases Nat.even_or_odd d with hdeven | hdodd
    · rw [upboundSlope_even_le (by omega) hdeven (q := 1) (r := 1) le_rfl (by omega) (by omega)]
      simp only [Nat.cast_one]; ring
    · rw [upboundSlope_odd hdodd (q := 2) (r := 1) le_rfl (by omega)
        (by obtain ⟨m, rfl⟩ := hdodd; omega)]
      simp only [Nat.cast_one, Nat.cast_ofNat]; ring
  · rcases Nat.even_or_odd d with hdeven | hdodd
    · have hgt : d / 2 + 1 < k := by obtain ⟨m, rfl⟩ := hdeven; omega
      rw [upboundSlope_even_gt (by omega) hdeven (q := 0) (r := k) hgt (by omega) (by omega)]
      simp only [Nat.cast_zero]
      rw [show ((d : ℝ) + 1) * (0 + 1) + ((d : ℝ) + 2 - (k : ℝ)) = 2 * (d : ℝ) + 3 - (k : ℝ)
        by ring]; field_simp [hden]; ring
    · obtain ⟨m, rfl⟩ := hdodd
      let r := k - (m + 1)
      rw [upboundSlope_odd ⟨m, rfl⟩ (q := 1) (r := r) (by omega) (by omega) (by omega)]
      have hrR : (r : ℝ) = (k : ℝ) - ((m : ℝ) + 1) := by
        dsimp [r]; rw [Nat.cast_sub (by omega : m + 1 ≤ k)]; push_cast; ring
      have hdR : ((2 * m + 1 : ℕ) : ℝ) = 2 * (m : ℝ) + 1 := by push_cast; ring
      have hden' : 2 * (2 * (m : ℝ) + 1) + 3 - (k : ℝ) ≠ 0 := by simpa [hdR] using hden
      simp only [Nat.cast_one, hrR, hdR]
      rw [show (2 * (m : ℝ) + 1 + 1) * (1 + 2) / 2 - ((k : ℝ) - ((m : ℝ) + 1) - 1) =
        2 * (2 * (m : ℝ) + 1) + 3 - (k : ℝ) by ring]; field_simp [hden']; ring

/-- Standard-hyperplane upper bound for Theorem `3below`(b) (`arXiv:2307.13257v1`, line 837):
for $k \ge 3$ and $k - 2 \le d \le 2k - 3$,
$f_{\mathrm{std}}(n, d, k) \le (2 + \frac{2k-3-d}{2d+3-k}) n + C$. -/
theorem thm_3below_b_upper {d k : ℕ} (hk : 3 ≤ k) (hd1 : k - 2 ≤ d) (hd2 : d ≤ 2 * k - 3) :
    ∃ C : ℝ, ∀ n : ℕ,
      (stdCoverNum n d k : ℝ) ≤
        (2 + (2 * (k : ℝ) - 3 - (d : ℝ)) / (2 * (d : ℝ) + 3 - (k : ℝ))) * (n : ℝ) + C := by
  rw [← upboundSlope_eq_3below_b hk hd1 hd2]
  exact stdCoverNum_le_upboundSlope (by omega) (by omega)

end

end Papers.arxiv_2307_13257
