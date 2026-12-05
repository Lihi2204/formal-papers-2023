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

public import Papers.arxiv_2307_13257.Defs

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2307_13257.Geometry
import Papers.arxiv_2307_13257.HigherDimUpper

/-!
# Higher-Dimensional Small-$k$ Theorems and Inductive Dimension Steps

Exact small-multiplicity covering numbers and higher-dimensional inductive steps for
`arXiv:2307.13257v1` ("Covering triangular grids with multiplicity", Section 3).

## Main declarations

- `thm_prop_1ce2ce_a`, `thm_prop_1ce2ce_a_std`: $f(n, d, 1) = f_{\mathrm{std}}(n, d, 1) = n$.
- `thm_prop_1ce2ce_b`, `thm_prop_1ce2ce_b_std`:
  $f(n, d, 2) = f_{\mathrm{std}}(n, d, 2) = n + \lceil n / d \rceil$ (repaired unconditionally via
  the minimal missing slice $s$-argument, avoiding the face-intersection discrepancy at line 622).
- `thm_3below_a_dim_step`, `thm_3below_a_dim_step_std`: unconditional $d$-induction step for
  Theorem `3below`(a) & `prop:1ce2ce`(c) ($k \ge 2$, $d \ge 2k - 2$, lines 657–671, 799–813).
- `thm_st_step_general`, `thm_st_step_general_std`, `thm_3below_b_st_step`,
  `thm_3below_b_st_step_std`: unconditional $(s, t)$-averaging step over all $d + 1$ parallel
  classes for Theorem `3below`(b) ($k - 1 \le d \le 2k - 4$, subsuming $d = 2, k = 3$).
- `std_double_count_linear_step`: unified standard-cover face-interior base-case step via
  `std_face_interior_double_count` (covering $(d, k) = (3, 3)$, $d = 2k - 3$, and $d = k - 2$).

## Source correspondence & errata

- `arXiv:2307.13257v1` Section 3 (Theorem `prop:1ce2ce`(a)–(b), lines 597–598, 609–645; inductive
  dimension steps at lines 657–671, 799–813, 833–835).
- See `Papers/arxiv_2307_13257/Errata.lean` and `README.md#formalization-notes` for
  counterexamples to the face-intersection claim at line 622 and details of the unconditional
  repair of Theorem `prop:1ce2ce`(b).
-/

namespace Papers.arxiv_2307_13257

open HyperplaneArrangement
open scoped BigOperators

public section

/-! ### 1. Private Slice-Multiplicity and Parallel-Class Helpers -/

private lemma sum_count_finset_le_card {α : Type*} [DecidableEq α] (S : Finset α)
    (D : Multiset α) : ∑ a ∈ S, D.count a ≤ D.card := by
  induction D using Multiset.induction with
  | empty => simp
  | cons x D ih =>
    have hterm : ∀ a, Multiset.count a (x ::ₘ D) = D.count a + if x = a then 1 else 0 := fun a ↦ by
      by_cases h : x = a
      · subst h; simp
      · simp [Multiset.count_cons_of_ne (Ne.symm h), h]
    have hsplit : ∑ a ∈ S, Multiset.count a (x ::ₘ D) =
        (∑ a ∈ S, D.count a) + if x ∈ S then 1 else 0 := by
      rw [Finset.sum_congr rfl fun a _ ↦ hterm a, Finset.sum_add_distrib, Finset.sum_ite_eq]
    rw [hsplit, Multiset.card_cons]; split_ifs <;> omega

private lemma sum_count_range_le_par_card {d : ℕ} (i : Fin d) (t : ℕ)
    (C : Multiset (AffineHyperplane ℝ (Fin d → ℝ))) :
    (by classical exact ∑ r ∈ Finset.range t, C.count (coordHyperplane i (r : ℝ))) ≤
      (by classical exact (C.filter fun H ↦ H.Parallel (coordHyperplane i 0)).card) := by
  classical
  let Cpar := C.filter fun H ↦ H.Parallel (coordHyperplane i 0)
  have hcount : ∀ r : ℕ, C.count (coordHyperplane i (r : ℝ)) =
      Cpar.count (coordHyperplane i (r : ℝ)) := fun r ↦
    (Multiset.count_filter_of_pos (p := fun H : AffineHyperplane ℝ (Fin d → ℝ) ↦
      H.Parallel (coordHyperplane i 0)) (parallel_coordHyperplane_iff.mpr rfl)).symm
  have hinj : Function.Injective (fun r : ℕ ↦ coordHyperplane i (r : ℝ)) := fun _ _ h ↦
    Nat.cast_injective (coordHyperplane_eq_iff.mp h).2
  calc
    ∑ r ∈ Finset.range t, C.count (coordHyperplane i (r : ℝ))
        = ∑ r ∈ Finset.range t, Cpar.count (coordHyperplane i (r : ℝ)) :=
          Finset.sum_congr rfl fun r _ ↦ hcount r
    _ = ∑ H ∈ (Finset.range t).image (fun r : ℕ ↦ coordHyperplane i (r : ℝ)), Cpar.count H :=
          (Finset.sum_image (f := fun H ↦ Cpar.count H) fun _ _ _ _ h ↦ hinj h).symm
    _ ≤ Cpar.card := sum_count_finset_le_card _ Cpar

private lemma exists_zero_coord_count {d : ℕ} (i : Fin d)
    (C : Multiset (AffineHyperplane ℝ (Fin d → ℝ))) :
    ∃ s : ℕ, (by classical exact C.count (coordHyperplane i (s : ℝ))) = 0 := by
  classical
  by_contra hall; push Not at hall
  have hsum : C.card + 1 ≤ ∑ r ∈ Finset.range (C.card + 1), C.count (coordHyperplane i (r : ℝ)) :=
    (by simp : C.card + 1 = ∑ _r ∈ Finset.range (C.card + 1), 1).trans_le
      (Finset.sum_le_sum fun r _ ↦ Nat.pos_of_ne_zero (hall r))
  have hle := (sum_count_range_le_par_card i (C.card + 1) C).trans
    (Multiset.card_le_card (Multiset.filter_le _ _))
  omega

private lemma exists_min_le_one_zero_coord {d : ℕ} (i : Fin d)
    (C : Multiset (AffineHyperplane ℝ (Fin d → ℝ))) :
    ∃ s t : ℕ,
      (by classical exact C.count (coordHyperplane i (s : ℝ))) ≤ 1 ∧
      (by classical exact C.count (coordHyperplane i (t : ℝ))) = 0 ∧
      s + t ≤ (by classical exact (C.filter fun H ↦ H.Parallel (coordHyperplane i 0)).card) := by
  classical
  have hex0 := exists_zero_coord_count i C
  have hex1 : ∃ s : ℕ, C.count (coordHyperplane i (s : ℝ)) ≤ 1 :=
    let ⟨t, ht⟩ := hex0; ⟨t, by omega⟩
  let s := Nat.find hex1; let t := Nat.find hex0
  have ht0 : C.count (coordHyperplane i (t : ℝ)) = 0 := Nat.find_spec hex0
  have hst : s ≤ t := Nat.find_min' hex1 (by omega)
  have hsum_ite : ∑ r ∈ Finset.range t, (if r < s then 2 else 1) = s + t := by
    rw [show t = s + (t - s) by omega, Finset.sum_range_add]
    have h1 : ∑ r ∈ Finset.range s, (if r < s then 2 else 1) = 2 * s :=
      (Finset.sum_congr rfl (g := fun _ ↦ 2) fun r hr ↦ by simp [Finset.mem_range.mp hr]).trans
        (by simp [mul_comm])
    have h2 : ∑ r ∈ Finset.range (t - s), (if s + r < s then 2 else 1) = t - s :=
      (Finset.sum_congr rfl (g := fun _ ↦ 1) fun r _ ↦ by simp).trans (by simp)
    omega
  have hle_sum : s + t ≤ ∑ r ∈ Finset.range t, C.count (coordHyperplane i (r : ℝ)) := by
    rw [← hsum_ite]
    refine Finset.sum_le_sum fun r hr ↦ ?_
    have hne0 := Nat.find_min hex0 (Finset.mem_range.mp hr)
    split_ifs with hrs
    · have hgt1 := Nat.find_min hex1 hrs; omega
    · omega
  exact ⟨s, t, Nat.find_spec hex1, ht0, hle_sum.trans (sum_count_range_le_par_card i t C)⟩

private lemma exists_min_zero_coord {d : ℕ} (i : Fin d)
    (C : Multiset (AffineHyperplane ℝ (Fin d → ℝ))) :
    ∃ s : ℕ, (by classical exact C.count (coordHyperplane i (s : ℝ))) = 0 ∧
      s ≤ (by classical exact (C.filter fun H ↦ H.Parallel (coordHyperplane i 0)).card) := by
  obtain ⟨_, t, _, ht0, hst⟩ := exists_min_le_one_zero_coord i C
  exact ⟨t, ht0, by omega⟩

private lemma card_par_add_np {d : ℕ} (C : Multiset (AffineHyperplane ℝ (Fin d → ℝ)))
    (H₀ : AffineHyperplane ℝ (Fin d → ℝ)) :
    (by classical exact (C.filter fun H ↦ H.Parallel H₀).card) +
      (by classical exact (C.filter fun H ↦ ¬ H.Parallel H₀).card) = C.card := by
  classical
  rw [← Multiset.card_add, Multiset.filter_add_not]

private lemma obs_slice_coord_std' {n d k s : ℕ} (hd : 1 ≤ d) (i : Fin (d + 1))
    {C : Multiset (AffineHyperplane ℝ (Fin (d + 1) → ℝ))} (hC : IsStdKCover n (d + 1) k C) :
    stdCoverNum (n - s) d (k - (by classical exact C.count (coordHyperplane i (s : ℝ)))) ≤
      (by classical exact (C.filter fun H ↦ ¬ H.Parallel (coordHyperplane i 0)).card) := by
  by_cases hs : s < n
  · exact obs_slice_coord_std hd hs i hC
  · rw [Nat.sub_eq_zero_of_le (by omega), stdCoverNum_zero_left]; exact Nat.zero_le _

private lemma sum_par_classes_le_card {d : ℕ} (hd : 2 ≤ d)
    (C : Multiset (AffineHyperplane ℝ (Fin d → ℝ))) :
    (by classical exact
      (∑ i : Fin d, (C.filter fun H ↦ H.Parallel (coordHyperplane i 0)).card) +
        (C.filter fun H ↦ H.Parallel (diagHyperplane (by omega : 0 < d) 0)).card) ≤ C.card := by
  classical
  induction C using Multiset.induction with
  | empty => simp
  | cons H C ih =>
    have hstep : ∀ (P : AffineHyperplane ℝ (Fin d → ℝ) → Prop) [DecidablePred P],
        ((H ::ₘ C).filter P).card = (C.filter P).card + if P H then 1 else 0 := fun P _ ↦ by
      by_cases hP : P H
      · rw [Multiset.filter_cons_of_pos _ hP, Multiset.card_cons]; simp [hP]
      · rw [Multiset.filter_cons_of_neg _ hP]; simp [hP]
    have hsingle : (∑ i : Fin d, if H.Parallel (coordHyperplane i 0) then 1 else 0) +
        (if H.Parallel (diagHyperplane (by omega : 0 < d) 0) then 1 else 0) ≤ 1 := by
      by_cases hpar_c : ∃ i : Fin d, H.Parallel (coordHyperplane i 0)
      · obtain ⟨i₀, hi₀⟩ := hpar_c
        have hnot_d : ¬ H.Parallel (diagHyperplane (by omega : 0 < d) 0) := fun hdH ↦
          not_parallel_coordHyperplane_diagHyperplane hd i₀ 0 0 (hi₀.symm.trans hdH)
        have hsum_c : (∑ i : Fin d, if H.Parallel (coordHyperplane i 0) then 1 else 0) = 1 := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
          have hrest : ∑ i ∈ Finset.univ.erase i₀,
              (if H.Parallel (coordHyperplane i 0) then 1 else 0) = 0 :=
            Finset.sum_eq_zero fun i hi ↦ by
              have hnot : ¬ H.Parallel (coordHyperplane i 0) := fun hpi ↦
                Finset.ne_of_mem_erase hi (parallel_coordHyperplane_iff.mp (hpi.symm.trans hi₀))
              simp [hnot]
          simp [hi₀, hrest]
        simp [hsum_c, hnot_d]
      · push Not at hpar_c
        rw [Finset.sum_eq_zero fun i _ ↦ by simp [hpar_c i], zero_add]; split_ifs <;> omega
    have hsum_cons : (∑ i : Fin d,
        ((H ::ₘ C).filter fun K ↦ K.Parallel (coordHyperplane i 0)).card) =
        (∑ i : Fin d, (C.filter fun K ↦ K.Parallel (coordHyperplane i 0)).card) +
          ∑ i : Fin d, if H.Parallel (coordHyperplane i 0) then 1 else 0 := by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ ↦ hstep _
    rw [hsum_cons, hstep (fun K ↦ K.Parallel (diagHyperplane (by omega : 0 < d) 0)),
      Multiset.card_cons]
    omega

private lemma nat_sub_cast_ge (n s : ℕ) : (n : ℝ) - (s : ℝ) ≤ ((n - s : ℕ) : ℝ) := by
  by_cases h : s ≤ n
  · rw [Nat.cast_sub h]
  · rw [Nat.sub_eq_zero_of_le (by omega), Nat.cast_zero]
    have : (n : ℝ) ≤ (s : ℝ) := by exact_mod_cast (show n ≤ s by omega)
    linarith

/-! ### 2. Theorem `prop:1ce2ce`(a) and (b): Exact Covering Numbers for $k = 1, 2$ -/

private lemma le_coverNum_one : ∀ d : ℕ, 1 ≤ d → ∀ n : ℕ, n ≤ coverNum n d 1 := by
  intro d; induction d with
  | zero => intro hd; omega
  | succ d' ihd =>
    intro _
    rcases Nat.eq_zero_or_pos d' with rfl | hd'
    · intro n; rw [coverNum_dim_one]; omega
    · intro n; induction n with
      | zero => exact Nat.zero_le _
      | succ n' ihn =>
        classical
        obtain ⟨C, hC, hcard⟩ := exists_isKCover_card_eq (n' + 1) (d := d' + 1) (by omega) 1
        rw [← hcard]
        let H₀ : AffineHyperplane ℝ (Fin (d' + 1) → ℝ) := coordHyperplane ⟨0, by omega⟩ 0
        have hH₀ : IsBoundingHyperplane (d' + 1) (n' + 1) H₀ :=
          isBoundingHyperplane_iff.mpr ⟨Nat.succ_pos n', Or.inl ⟨⟨0, by omega⟩, rfl⟩⟩
        by_cases hmem : H₀ ∈ C
        · have hcnt : 1 ≤ C.count H₀ := Multiset.count_pos.mpr hmem
          have hbd := obs_boundary_cover (by omega : 1 ≤ n' + 1) hH₀ hC
          simp only [Nat.add_sub_cancel] at hbd; omega
        · exact (ihd hd' (n' + 1)).trans (obs_d_sub_two hH₀ hC hmem)

/-- Theorem `prop:1ce2ce`(a) (`arXiv:2307.13257v1`, line 597): for all $d \ge 1$ and $n \ge 0$,
$f(n, d, 1) = n$. -/
theorem thm_prop_1ce2ce_a {n d : ℕ} (hd : 1 ≤ d) : coverNum n d 1 = n :=
  le_antisymm ((coverNum_le_stdCoverNum n hd 1).trans (stdCoverNum_one_upper n hd))
    (le_coverNum_one d hd n)

/-- Theorem `prop:1ce2ce`(a) for standard covers: for all $d \ge 1$ and $n \ge 0$,
$f_{\mathrm{std}}(n, d, 1) = n$. -/
theorem thm_prop_1ce2ce_a_std {n d : ℕ} (hd : 1 ≤ d) : stdCoverNum n d 1 = n :=
  le_antisymm (stdCoverNum_one_upper n hd)
    ((thm_prop_1ce2ce_a hd).symm.le.trans (coverNum_le_stdCoverNum n hd 1))

private lemma mul_le_mul_coverNum_two :
    ∀ d : ℕ, 1 ≤ d → ∀ n : ℕ, (d + 1) * n ≤ d * coverNum n d 2 := by
  intro d; induction d with
  | zero => intro hd; omega
  | succ d' ihd =>
    intro _
    rcases Nat.eq_zero_or_pos d' with rfl | hd'
    · intro n; rw [coverNum_dim_one]; omega
    · intro n; induction n with
      | zero => simp
      | succ n' ihn =>
        classical
        obtain ⟨C, hC, hcard⟩ := exists_isKCover_card_eq (n' + 1) (d := d' + 1) (by omega) 2
        rw [← hcard]
        let i0 : Fin (d' + 1) := ⟨0, by omega⟩
        have hH₀ : IsBoundingHyperplane (d' + 1) (n' + 1) (coordHyperplane i0 0) :=
          isBoundingHyperplane_iff.mpr ⟨Nat.succ_pos n', Or.inl ⟨i0, rfl⟩⟩
        by_cases hm2 : 2 ≤ C.count (coordHyperplane i0 0)
        · have hbd := obs_boundary_cover (by omega : 1 ≤ n' + 1) hH₀ hC
          simp only [Nat.add_sub_cancel] at hbd; nlinarith
        · by_cases hm0 : C.count (coordHyperplane i0 0) = 0
          · have h1 : (d' + 1) * (n' + 1) ≤ d' * C.card :=
              (ihd hd' (n' + 1)).trans (Nat.mul_le_mul_left d'
                (obs_d_sub_two hH₀ hC (Multiset.count_eq_zero.mp hm0)))
            have h2 : d' * (d' + 2) * (n' + 1) ≤ (d' + 1) * (d' + 1) * (n' + 1) :=
              Nat.mul_le_mul_right (n' + 1) (by nlinarith)
            have h3 : (d' + 1) * ((d' + 1) * (n' + 1)) ≤ (d' + 1) * (d' * C.card) :=
              Nat.mul_le_mul_left (d' + 1) h1
            exact Nat.le_of_mul_le_mul_left (by nlinarith : d' * ((d' + 2) * (n' + 1)) ≤
              d' * ((d' + 1) * C.card)) hd'
          · have hm1 : C.count (coordHyperplane i0 0) = 1 := by omega
            obtain ⟨s, hs0, hs_le⟩ := exists_min_zero_coord i0 C
            have hpart := card_par_add_np C (coordHyperplane i0 0)
            have hslice0 := obs_slice_coord (s := 0) i0 hC
            simp only [Nat.sub_zero, Nat.cast_zero, hm1] at hslice0
            rw [show 2 - 1 = 1 by rfl, thm_prop_1ce2ce_a hd'] at hslice0
            by_cases hsn : n' + 1 ≤ s
            · have : 2 * (n' + 1) ≤ C.card := by omega
              nlinarith
            · have hslice_s := obs_slice_coord (s := s) i0 hC
              rw [hs0, Nat.sub_zero] at hslice_s
              have hsub_add : (n' + 1 - s) + s = n' + 1 := by omega
              have hle_np : (d' + 1) * (n' + 1 - s) ≤
                  d' * (C.filter fun H ↦ ¬ H.Parallel (coordHyperplane i0 0)).card :=
                (ihd hd' (n' + 1 - s)).trans (Nat.mul_le_mul_left d' hslice_s)
              have hle_par : d' * s ≤
                  d' * (C.filter fun H ↦ H.Parallel (coordHyperplane i0 0)).card :=
                Nat.mul_le_mul_left d' hs_le
              nlinarith

private lemma add_ceil_div_le_of_mul_le {n d m : ℕ} (hd : 1 ≤ d)
    (h : (d + 1) * n ≤ d * m) : n + ⌈(n : ℝ) / (d : ℝ)⌉₊ ≤ m := by
  have hnm : n ≤ m := Nat.le_of_mul_le_mul_left (show d * n ≤ d * m by nlinarith) hd
  have hceil : ⌈(n : ℝ) / (d : ℝ)⌉₊ ≤ m - n := by
    rw [Nat.ceil_le, div_le_iff₀ (Nat.cast_pos.mpr hd)]
    have hnat : n ≤ (m - n) * d := by
      have : (m - n) * d + n * d = m * d := by rw [← Nat.add_mul, Nat.sub_add_cancel hnm]
      nlinarith
    exact_mod_cast hnat
  omega

/-- Theorem `prop:1ce2ce`(b) (`arXiv:2307.13257v1`, line 598, repaired unconditionally without
using the refuted face-intersection claim at line 622): for all $d \ge 1$ and $n \ge 0$,
$f(n, d, 2) = n + \lceil n / d \rceil$. -/
theorem thm_prop_1ce2ce_b {n d : ℕ} (hd : 1 ≤ d) :
    coverNum n d 2 = n + ⌈(n : ℝ) / (d : ℝ)⌉₊ :=
  le_antisymm ((coverNum_le_stdCoverNum n hd 2).trans (stdCoverNum_two_upper n hd))
    (add_ceil_div_le_of_mul_le hd (mul_le_mul_coverNum_two d hd n))

/-- Theorem `prop:1ce2ce`(b) for standard covers: for all $d \ge 1$ and $n \ge 0$,
$f_{\mathrm{std}}(n, d, 2) = n + \lceil n / d \rceil$. -/
theorem thm_prop_1ce2ce_b_std {n d : ℕ} (hd : 1 ≤ d) :
    stdCoverNum n d 2 = n + ⌈(n : ℝ) / (d : ℝ)⌉₊ :=
  le_antisymm (stdCoverNum_two_upper n hd)
    ((thm_prop_1ce2ce_b hd).symm.le.trans (coverNum_le_stdCoverNum n hd 2))

/-! ### 3. Unconditional $d$-Inductive Step for Theorem `3below`(a) & `prop:1ce2ce`(c) -/

private lemma dim_step_3below_a_aux {d k : ℕ} (hk : 2 ≤ k) (hd : 2 * k - 2 ≤ d)
    {c₁ c₂ : ℝ} (hc₁ : 0 ≤ c₁)
    (P : ℕ → Multiset (AffineHyperplane ℝ (Fin d → ℝ)) → Prop) (F Gk Gkm1 : ℕ → ℕ)
    (hex : ∀ n, ∃ C, P n C ∧ C.card = F n)
    (hbd : ∀ n, 1 ≤ n → ∀ C, P n C →
      F (n - 1) + (by classical exact C.count (coordHyperplane ⟨0, by omega⟩ 0)) ≤ C.card)
    (hd2 : ∀ n, 1 ≤ n → ∀ C, P n C → coordHyperplane ⟨0, by omega⟩ 0 ∉ C → Gk n ≤ C.card)
    (hslice0 : ∀ n C, P n C →
      (by classical exact C.count (coordHyperplane ⟨0, by omega⟩ 0)) = 1 →
      Gkm1 n ≤ (by classical exact
        (C.filter fun H ↦ ¬ H.Parallel (coordHyperplane ⟨0, by omega⟩ 0)).card))
    (hslice_s : ∀ n s C, P n C →
      (by classical exact C.count (coordHyperplane ⟨0, by omega⟩ (s : ℝ))) = 0 →
      Gk (n - s) ≤ (by classical exact
        (C.filter fun H ↦ ¬ H.Parallel (coordHyperplane ⟨0, by omega⟩ 0)).card))
    (hprev_k : ∀ n : ℕ,
      (1 + ((k : ℝ) - 1) / (((d - 1 : ℕ) : ℝ) - (k : ℝ) + 2)) * (n : ℝ) - c₁ ≤ (Gk n : ℝ))
    (hprev_km1 : ∀ n : ℕ,
      (1 + (((k - 1 : ℕ) : ℝ) - 1) / (((d - 1 : ℕ) : ℝ) - ((k - 1 : ℕ) : ℝ) + 2)) * (n : ℝ) -
          c₂ ≤
        (Gkm1 n : ℝ)) :
    ∀ n : ℕ,
      (1 + ((k : ℝ) - 1) / ((d : ℝ) - (k : ℝ) + 2)) * (n : ℝ) - max c₁ c₂ ≤ (F n : ℝ) := by
  have hdR : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]
  have hkR : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
  have hdk1_pos : (0 : ℝ) < (d : ℝ) - (k : ℝ) + 1 := by
    have : (k : ℝ) ≤ (d : ℝ) := by exact_mod_cast (show k ≤ d by omega)
    linarith
  have hdk2_pos : (0 : ℝ) < (d : ℝ) - (k : ℝ) + 2 := by linarith
  have hk1_pos : (0 : ℝ) < (k : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  have h2k_le : 2 * (k : ℝ) - 2 ≤ (d : ℝ) := by
    have : (2 : ℝ) * (k : ℝ) ≤ (d : ℝ) + 2 := by exact_mod_cast (show 2 * k ≤ d + 2 by omega)
    linarith
  set α : ℝ := 1 + ((k : ℝ) - 1) / ((d : ℝ) - (k : ℝ) + 2)
  set lam : ℝ := ((k : ℝ) - 1) / ((d : ℝ) - (k : ℝ) + 1)
  have hlam_pos : 0 < lam := div_pos hk1_pos hdk1_pos
  have hα_le_two : α ≤ 2 := by
    have := (div_le_one hdk2_pos).mpr (show (k : ℝ) - 1 ≤ (d : ℝ) - (k : ℝ) + 2 by linarith)
    linarith
  intro n; induction n with
  | zero =>
    simp only [Nat.cast_zero, mul_zero, zero_sub]
    linarith [le_trans hc₁ (le_max_left c₁ c₂), Nat.cast_nonneg (α := ℝ) (F 0)]
  | succ n' ihn =>
    classical
    obtain ⟨C, hC, hcard⟩ := hex (n' + 1); rw [← hcard]
    let i0 : Fin d := ⟨0, by omega⟩
    let H₀ : AffineHyperplane ℝ (Fin d → ℝ) := coordHyperplane i0 0
    by_cases hm2 : 2 ≤ C.count H₀
    · have hstep := hbd (n' + 1) (by omega : 1 ≤ n' + 1) C hC
      simp only [Nat.add_sub_cancel] at hstep
      have hstepR : (F n' : ℝ) + (C.count H₀ : ℝ) ≤ (C.card : ℝ) := by exact_mod_cast hstep
      have hm2R : (2 : ℝ) ≤ (C.count H₀ : ℝ) := by exact_mod_cast hm2
      rw [show ((n' + 1 : ℕ) : ℝ) = (n' : ℝ) + 1 by push_cast; ring]; nlinarith
    · by_cases hm0 : C.count H₀ = 0
      · have hle : (Gk (n' + 1) : ℝ) ≤ (C.card : ℝ) := by
          exact_mod_cast hd2 (n' + 1) (Nat.succ_pos n') C hC (Multiset.count_eq_zero.mp hm0)
        have hpk : (1 + lam) * ((n' + 1 : ℕ) : ℝ) - c₁ ≤ (Gk (n' + 1) : ℝ) := by
          have h := hprev_k (n' + 1); rw [hdR] at h; convert h using 3; dsimp [lam]; ring
        have hslope_le : α ≤ 1 + lam := by
          have := div_le_div_of_nonneg_left hk1_pos.le hdk1_pos (by linarith :
            (d : ℝ) - (k : ℝ) + 1 ≤ (d : ℝ) - (k : ℝ) + 2)
          linarith
        nlinarith [le_max_left c₁ c₂, Nat.cast_nonneg (α := ℝ) (n' + 1)]
      · have hm1 : C.count H₀ = 1 := by omega
        obtain ⟨s, hs0, hs_le⟩ := exists_min_zero_coord i0 C
        have hpart : ((C.filter fun H ↦ H.Parallel H₀).card : ℝ) +
            ((C.filter fun H ↦ ¬ H.Parallel H₀).card : ℝ) = (C.card : ℝ) := by
          exact_mod_cast card_par_add_np C H₀
        have hsR : (s : ℝ) ≤ ((C.filter fun H ↦ H.Parallel H₀).card : ℝ) := by exact_mod_cast hs_le
        have h0_np : (Gkm1 (n' + 1) : ℝ) ≤ ((C.filter fun H ↦ ¬ H.Parallel H₀).card : ℝ) := by
          exact_mod_cast hslice0 (n' + 1) C hC hm1
        have hs_np : (Gk (n' + 1 - s) : ℝ) ≤ ((C.filter fun H ↦ ¬ H.Parallel H₀).card : ℝ) := by
          exact_mod_cast hslice_s (n' + 1) s C hC hs0
        have hp_km1 : (1 + ((k : ℝ) - 2) / ((d : ℝ) - (k : ℝ) + 2)) * ((n' + 1 : ℕ) : ℝ) - c₂ ≤
            (Gkm1 (n' + 1) : ℝ) := by
          have h := hprev_km1 (n' + 1); rw [hdR, hkR] at h; convert h using 3; ring
        have hp_k : (1 + lam) * ((n' + 1 - s : ℕ) : ℝ) - c₁ ≤ (Gk (n' + 1 - s) : ℝ) := by
          have h := hprev_k (n' + 1 - s); rw [hdR] at h; convert h using 3; dsimp [lam]; ring
        have hineq1 : (s : ℝ) +
            (1 + ((k : ℝ) - 2) / ((d : ℝ) - (k : ℝ) + 2)) * ((n' + 1 : ℕ) : ℝ) - c₂ ≤
            (C.card : ℝ) := by linarith
        have hineq2 : (s : ℝ) + (1 + lam) * (((n' + 1 : ℕ) : ℝ) - (s : ℝ)) - c₁ ≤
            (C.card : ℝ) := by nlinarith [nat_sub_cast_ge (n' + 1) s]
        have hcoeff : lam * (1 + ((k : ℝ) - 2) / ((d : ℝ) - (k : ℝ) + 2)) + (1 + lam) =
            (1 + lam) * α := by
          dsimp [lam, α]; field_simp [hdk1_pos.ne', hdk2_pos.ne']; ring
        have hcancel : lam * ((s : ℝ) +
            (1 + ((k : ℝ) - 2) / ((d : ℝ) - (k : ℝ) + 2)) * ((n' + 1 : ℕ) : ℝ) - c₂) +
            ((s : ℝ) + (1 + lam) * (((n' + 1 : ℕ) : ℝ) - (s : ℝ)) - c₁) =
            (1 + lam) * α * ((n' + 1 : ℕ) : ℝ) - (lam * c₂ + c₁) := by rw [← hcoeff]; ring
        have hcomb : (1 + lam) * α * ((n' + 1 : ℕ) : ℝ) - (lam * c₂ + c₁) ≤
            (1 + lam) * (C.card : ℝ) := by rw [← hcancel]; nlinarith
        have hfinal : (1 + lam) * (α * ((n' + 1 : ℕ) : ℝ) - max c₁ c₂) ≤
            (1 + lam) * (C.card : ℝ) := by nlinarith [le_max_left c₁ c₂, le_max_right c₁ c₂]
        exact le_of_mul_le_mul_left hfinal (by positivity)

/-- Unconditional dimension-induction step for Theorem `3below`(a) and Theorem `prop:1ce2ce`(c)
(`arXiv:2307.13257v1`, lines 657–671 and 799–813): for $k \ge 2$ and $d \ge 2k - 2$, linear lower
bounds in dimension $d - 1$ for multiplicities $k$ and $k - 1$ propagate to dimension $d$. -/
theorem thm_3below_a_dim_step {d k : ℕ} (hk : 2 ≤ k) (hd : 2 * k - 2 ≤ d) {c₁ c₂ : ℝ}
    (hprev_k : ∀ n : ℕ,
      (1 + ((k : ℝ) - 1) / (((d - 1 : ℕ) : ℝ) - (k : ℝ) + 2)) * (n : ℝ) - c₁ ≤
        (coverNum n (d - 1) k : ℝ))
    (hprev_km1 : ∀ n : ℕ,
      (1 + (((k - 1 : ℕ) : ℝ) - 1) / (((d - 1 : ℕ) : ℝ) - ((k - 1 : ℕ) : ℝ) + 2)) * (n : ℝ) -
          c₂ ≤
        (coverNum n (d - 1) (k - 1) : ℝ)) :
    ∀ n : ℕ,
      (1 + ((k : ℝ) - 1) / ((d : ℝ) - (k : ℝ) + 2)) * (n : ℝ) - max c₁ c₂ ≤
        (coverNum n d k : ℝ) := by
  have hc₁ : 0 ≤ c₁ := by have h := hprev_k 0; simp [coverNum_zero_left] at h; linarith
  obtain ⟨d', rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ d by omega)
  simp only [Nat.add_sub_cancel] at hprev_k hprev_km1 ⊢
  refine dim_step_3below_a_aux hk hd hc₁ (fun n C ↦ IsKCover n (d' + 1) k C)
    (fun n ↦ coverNum n (d' + 1) k) (fun n ↦ coverNum n d' k) (fun n ↦ coverNum n d' (k - 1))
    (fun n ↦ exists_isKCover_card_eq n (d := d' + 1) (by omega) k)
    (fun n hn C hC ↦ obs_boundary_cover hn
      (isBoundingHyperplane_iff.mpr ⟨hn, Or.inl ⟨⟨0, by omega⟩, rfl⟩⟩) hC)
    (fun n hn C hC hnot ↦ obs_d_sub_two
      (isBoundingHyperplane_iff.mpr ⟨hn, Or.inl ⟨⟨0, by omega⟩, rfl⟩⟩) hC hnot)
    (fun n C hC hm1 ↦ by
      have h := obs_slice_coord (s := 0) (⟨0, by omega⟩ : Fin (d' + 1)) hC
      simp only [Nat.sub_zero, Nat.cast_zero, hm1] at h; exact h)
    (fun n s C hC hs0 ↦ by
      have h := obs_slice_coord (s := s) (⟨0, by omega⟩ : Fin (d' + 1)) hC
      rw [hs0, Nat.sub_zero] at h; exact h)
    (by simpa [Nat.add_sub_cancel] using hprev_k)
    (by simpa [Nat.add_sub_cancel] using hprev_km1)

/-- Standard-cover analogue of `thm_3below_a_dim_step`. -/
theorem thm_3below_a_dim_step_std {d k : ℕ} (hk : 2 ≤ k) (hd : 2 * k - 2 ≤ d) {c₁ c₂ : ℝ}
    (hprev_k : ∀ n : ℕ,
      (1 + ((k : ℝ) - 1) / (((d - 1 : ℕ) : ℝ) - (k : ℝ) + 2)) * (n : ℝ) - c₁ ≤
        (stdCoverNum n (d - 1) k : ℝ))
    (hprev_km1 : ∀ n : ℕ,
      (1 + (((k - 1 : ℕ) : ℝ) - 1) / (((d - 1 : ℕ) : ℝ) - ((k - 1 : ℕ) : ℝ) + 2)) * (n : ℝ) -
          c₂ ≤
        (stdCoverNum n (d - 1) (k - 1) : ℝ)) :
    ∀ n : ℕ,
      (1 + ((k : ℝ) - 1) / ((d : ℝ) - (k : ℝ) + 2)) * (n : ℝ) - max c₁ c₂ ≤
        (stdCoverNum n d k : ℝ) := by
  have hc₁ : 0 ≤ c₁ := by have h := hprev_k 0; simp [stdCoverNum_zero_left] at h; linarith
  obtain ⟨d', rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ d by omega)
  have hd' : 1 ≤ d' := by omega
  simp only [Nat.add_sub_cancel] at hprev_k hprev_km1 ⊢
  refine dim_step_3below_a_aux hk hd hc₁ (fun n C ↦ IsStdKCover n (d' + 1) k C)
    (fun n ↦ stdCoverNum n (d' + 1) k) (fun n ↦ stdCoverNum n d' k)
    (fun n ↦ stdCoverNum n d' (k - 1))
    (fun n ↦ exists_isStdKCover_card_eq n (d := d' + 1) (by omega) k)
    (fun n hn C hC ↦ obs_boundary_std hn
      (isBoundingHyperplane_iff.mpr ⟨hn, Or.inl ⟨⟨0, by omega⟩, rfl⟩⟩) hC)
    (fun n hn C hC hnot ↦ obs_d_sub_two_std hd'
      (isBoundingHyperplane_iff.mpr ⟨hn, Or.inl ⟨⟨0, by omega⟩, rfl⟩⟩) hC hnot)
    (fun n C hC hm1 ↦ by
      have h := obs_slice_coord_std' hd' (s := 0) (⟨0, by omega⟩ : Fin (d' + 1)) hC
      simp only [Nat.sub_zero, Nat.cast_zero, hm1] at h; exact h)
    (fun n s C hC hs0 ↦ by
      have h := obs_slice_coord_std' hd' (s := s) (⟨0, by omega⟩ : Fin (d' + 1)) hC
      rw [hs0, Nat.sub_zero] at h; exact h)
    (by simpa [Nat.add_sub_cancel] using hprev_k)
    (by simpa [Nat.add_sub_cancel] using hprev_km1)

/-! ### 4. Unconditional $(s, t)$-Inductive Step for Theorem `3below`(b) -/

private lemma dir_st_bound {d' n : ℕ} {A B cA cB : ℝ} (hA : 0 < A) (hB : 0 < B)
    (i : Fin (d' + 1)) (C : Multiset (AffineHyperplane ℝ (Fin (d' + 1) → ℝ)))
    (hs_bound : ∀ s : ℕ, (by classical exact C.count (coordHyperplane i (s : ℝ))) ≤ 1 →
      A * ((n - s : ℕ) : ℝ) - cA ≤
        (by classical exact ((C.filter fun H ↦ ¬ H.Parallel (coordHyperplane i 0)).card : ℝ)))
    (ht_bound : ∀ t : ℕ, (by classical exact C.count (coordHyperplane i (t : ℝ))) = 0 →
      B * ((n - t : ℕ) : ℝ) - cB ≤
        (by classical exact ((C.filter fun H ↦ ¬ H.Parallel (coordHyperplane i 0)).card : ℝ))) :
    2 * (n : ℝ) - (1 / A + 1 / B) * (C.card : ℝ) - (cA / A + cB / B) ≤
      (1 - (1 / A + 1 / B)) *
        (by classical exact ((C.filter fun H ↦ H.Parallel (coordHyperplane i 0)).card : ℝ)) := by
  classical
  obtain ⟨s, t, hs1, ht0, hst⟩ := exists_min_le_one_zero_coord i C
  set Ci : ℝ := ((C.filter fun H ↦ H.Parallel (coordHyperplane i 0)).card : ℝ)
  set Cnp : ℝ := ((C.filter fun H ↦ ¬ H.Parallel (coordHyperplane i 0)).card : ℝ)
  have hpart : Ci + Cnp = (C.card : ℝ) := by
    dsimp only [Ci, Cnp]; exact_mod_cast card_par_add_np C (coordHyperplane i 0)
  have hAs : A * ((n : ℝ) - (s : ℝ)) - cA ≤ Cnp :=
    (sub_le_sub_right (mul_le_mul_of_nonneg_left (nat_sub_cast_ge n s) hA.le) cA).trans
      (hs_bound s hs1)
  have hBt : B * ((n : ℝ) - (t : ℝ)) - cB ≤ Cnp :=
    (sub_le_sub_right (mul_le_mul_of_nonneg_left (nat_sub_cast_ge n t) hB.le) cB).trans
      (ht_bound t ht0)
  have hs_ge : (n : ℝ) - (Cnp + cA) / A ≤ (s : ℝ) := by
    have := (le_div_iff₀' hA).mpr (show A * ((n : ℝ) - (s : ℝ)) ≤ Cnp + cA by linarith); linarith
  have ht_ge : (n : ℝ) - (Cnp + cB) / B ≤ (t : ℝ) := by
    have := (le_div_iff₀' hB).mpr (show B * ((n : ℝ) - (t : ℝ)) ≤ Cnp + cB by linarith); linarith
  have hstR : (s : ℝ) + (t : ℝ) ≤ Ci := by dsimp only [Ci]; exact_mod_cast hst
  have hrew : 2 * (n : ℝ) - (1 / A + 1 / B) * (C.card : ℝ) - (cA / A + cB / B) -
      (1 - (1 / A + 1 / B)) * Ci = (2 * (n : ℝ) - (Cnp + cA) / A - (Cnp + cB) / B) - Ci := by
    rw [← hpart]; field_simp [hA.ne', hB.ne']; ring
  linarith

private lemma st_step_general_aux {d' : ℕ} (hd' : 1 ≤ d')
    {A B cA cB : ℝ} (hA : 0 < A) (hB : 0 < B) (hAB : 1 / A + 1 / B ≤ 1)
    (P : ℕ → Multiset (AffineHyperplane ℝ (Fin (d' + 1) → ℝ)) → Prop)
    (F : ℕ → ℕ) (hF0 : F 0 = 0) (hcA : 0 ≤ cA) (hcB : 0 ≤ cB)
    (hex : ∀ n, ∃ C, P n C ∧ C.card = F n)
    (hflip : ∀ n, 0 < n → ∀ (i : Fin (d' + 1)) C, P n C →
      P n (C.map (AffineHyperplane.map (baryFlipEquiv n i))))
    (hs_bound : ∀ n (i : Fin (d' + 1)) C, P n C →
      ∀ s : ℕ, (by classical exact C.count (coordHyperplane i (s : ℝ))) ≤ 1 →
        A * ((n - s : ℕ) : ℝ) - cA ≤
          (by classical exact ((C.filter fun H ↦ ¬ H.Parallel (coordHyperplane i 0)).card : ℝ)))
    (ht_bound : ∀ n (i : Fin (d' + 1)) C, P n C →
      ∀ t : ℕ, (by classical exact C.count (coordHyperplane i (t : ℝ))) = 0 →
        B * ((n - t : ℕ) : ℝ) - cB ≤
          (by classical exact ((C.filter fun H ↦ ¬ H.Parallel (coordHyperplane i 0)).card : ℝ))) :
    ∀ n : ℕ,
      (2 * (((d' + 1 : ℕ) : ℝ) + 1) * (n : ℝ) -
          (((d' + 1 : ℕ) : ℝ) + 1) * (cA / A + cB / B)) /
        (1 + ((d' + 1 : ℕ) : ℝ) * (1 / A + 1 / B)) ≤ (F n : ℝ) := by
  have hden_pos : (0 : ℝ) < 1 + ((d' + 1 : ℕ) : ℝ) * (1 / A + 1 / B) := by positivity
  intro n
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [hF0, Nat.cast_zero, div_le_iff₀ hden_pos, zero_mul]
    linarith [show 0 ≤ (((d' + 1 : ℕ) : ℝ) + 1) * (cA / A + cB / B) by positivity]
  · classical
    obtain ⟨C, hC, hcard⟩ := hex n; rw [← hcard]
    set D : ℝ := ((d' + 1 : ℕ) : ℝ); set S : ℝ := 1 / A + 1 / B
    have hcoord : ∀ i : Fin (d' + 1),
        2 * (n : ℝ) - S * (C.card : ℝ) - (cA / A + cB / B) ≤
          (1 - S) * ((C.filter fun H ↦ H.Parallel (coordHyperplane i 0)).card : ℝ) := fun i ↦
      dir_st_bound hA hB i C (hs_bound n i C hC) (ht_bound n i C hC)
    have hdiag : 2 * (n : ℝ) - S * (C.card : ℝ) - (cA / A + cB / B) ≤
        (1 - S) *
          ((C.filter fun H ↦ H.Parallel (diagHyperplane (by omega : 0 < d' + 1) 0)).card : ℝ) := by
      let i0 : Fin (d' + 1) := ⟨0, by omega⟩
      let e := baryFlipEquiv n i0
      let C₁ := C.map (AffineHyperplane.map e)
      have hC₁ := hflip n hn i0 C hC
      have h1 := dir_st_bound hA hB i0 C₁ (hs_bound n i0 C₁ hC₁) (ht_bound n i0 C₁ hC₁)
      have hmap_bd : (diagHyperplane (by omega : 0 < d' + 1) ((n - 1 : ℕ) : ℝ)).map e =
          coordHyperplane i0 0 := by rw [baryFlipEquiv_map_diagHyperplane _ i0]; simp
      have hflt_eq : (C₁.filter fun H ↦ H.Parallel (coordHyperplane i0 0)).card =
          (C.filter fun H ↦ H.Parallel (diagHyperplane (by omega : 0 < d' + 1) 0)).card := by
        simp only [C₁, Multiset.filter_map, Multiset.card_map]
        refine congrArg Multiset.card (Multiset.filter_congr fun H _ ↦ ?_)
        rw [Function.comp_apply, ← hmap_bd, AffineHyperplane.parallel_map_iff]
        exact ⟨fun h ↦ h.trans (parallel_diagHyperplane _ _ _),
          fun h ↦ h.trans (parallel_diagHyperplane _ _ _)⟩
      rwa [Multiset.card_map, hflt_eq] at h1
    have hsum_coord : D * (2 * (n : ℝ) - S * (C.card : ℝ) - (cA / A + cB / B)) ≤
        (1 - S) * ∑ i : Fin (d' + 1),
          ((C.filter fun H ↦ H.Parallel (coordHyperplane i 0)).card : ℝ) := by
      rw [Finset.mul_sum]
      exact (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] :
        D * _ = ∑ _i : Fin (d' + 1), _).trans_le (Finset.sum_le_sum fun i _ ↦ hcoord i)
    have hpar_sum : (∑ i : Fin (d' + 1),
        ((C.filter fun H ↦ H.Parallel (coordHyperplane i 0)).card : ℝ)) +
        ((C.filter fun H ↦ H.Parallel (diagHyperplane (by omega : 0 < d' + 1) 0)).card : ℝ) ≤
        (C.card : ℝ) := by exact_mod_cast sum_par_classes_le_card (by omega : 2 ≤ d' + 1) C
    have htot : (D + 1) * (2 * (n : ℝ) - S * (C.card : ℝ) - (cA / A + cB / B)) ≤
        (1 - S) * (C.card : ℝ) :=
      (by linarith : (D + 1) * _ ≤ (1 - S) * _).trans
        (mul_le_mul_of_nonneg_left hpar_sum (by linarith))
    rw [div_le_iff₀ hden_pos]; linarith

/-- Unconditional $(s, t)$-averaging dimension-induction step for general $k$-covers:
combining dimension-$(d - 1)$ lower bounds for multiplicities $k - 1$ (slope $A$) and $k$
(slope $B$) with $1/A + 1/B \le 1$ over all $d + 1$ parallel classes of $T_d(n)$. -/
theorem thm_st_step_general {d k : ℕ} (hd : 2 ≤ d)
    {A B cA cB : ℝ} (hA : 0 < A) (hB : 0 < B) (hAB : 1 / A + 1 / B ≤ 1)
    (hcovA : ∀ m : ℕ, A * (m : ℝ) - cA ≤ (coverNum m (d - 1) (k - 1) : ℝ))
    (hcovB : ∀ m : ℕ, B * (m : ℝ) - cB ≤ (coverNum m (d - 1) k : ℝ)) :
    ∀ n : ℕ,
      (2 * ((d : ℝ) + 1) * (n : ℝ) - ((d : ℝ) + 1) * (cA / A + cB / B)) /
        (1 + (d : ℝ) * (1 / A + 1 / B)) ≤ (coverNum n d k : ℝ) := by
  obtain ⟨d', rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ d by omega)
  have hd' : 1 ≤ d' := by omega
  simp only [Nat.add_sub_cancel] at hcovA hcovB
  have hcA : 0 ≤ cA := by have h := hcovA 0; simp [coverNum_zero_left] at h; linarith
  have hcB : 0 ≤ cB := by have h := hcovB 0; simp [coverNum_zero_left] at h; linarith
  refine st_step_general_aux hd' hA hB hAB (fun n C ↦ IsKCover n (d' + 1) k C)
    (fun n ↦ coverNum n (d' + 1) k) (coverNum_zero_left _ _) hcA hcB
    (fun n ↦ exists_isKCover_card_eq n (d := d' + 1) (by omega) k)
    (fun n hn i C hC ↦ baryFlipEquiv_isKCover hn i hC)
    (fun n i C hC s hs1 ↦ (hcovA (n - s)).trans <| by
      exact_mod_cast (coverNum_mono_right hd' (by omega)).trans (obs_slice_coord (s := s) i hC))
    (fun n i C hC t ht0 ↦ (hcovB (n - t)).trans <| by
      have h := obs_slice_coord (s := t) i hC; rw [ht0, Nat.sub_zero] at h; exact_mod_cast h)

/-- Standard-cover analogue of `thm_st_step_general`. -/
theorem thm_st_step_general_std {d k : ℕ} (hd : 2 ≤ d)
    {A B cA cB : ℝ} (hA : 0 < A) (hB : 0 < B) (hAB : 1 / A + 1 / B ≤ 1)
    (hcovA : ∀ m : ℕ, A * (m : ℝ) - cA ≤ (stdCoverNum m (d - 1) (k - 1) : ℝ))
    (hcovB : ∀ m : ℕ, B * (m : ℝ) - cB ≤ (stdCoverNum m (d - 1) k : ℝ)) :
    ∀ n : ℕ,
      (2 * ((d : ℝ) + 1) * (n : ℝ) - ((d : ℝ) + 1) * (cA / A + cB / B)) /
        (1 + (d : ℝ) * (1 / A + 1 / B)) ≤ (stdCoverNum n d k : ℝ) := by
  obtain ⟨d', rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ d by omega)
  have hd' : 1 ≤ d' := by omega
  simp only [Nat.add_sub_cancel] at hcovA hcovB
  have hcA : 0 ≤ cA := by have h := hcovA 0; simp [stdCoverNum_zero_left] at h; linarith
  have hcB : 0 ≤ cB := by have h := hcovB 0; simp [stdCoverNum_zero_left] at h; linarith
  refine st_step_general_aux hd' hA hB hAB (fun n C ↦ IsStdKCover n (d' + 1) k C)
    (fun n ↦ stdCoverNum n (d' + 1) k) (stdCoverNum_zero_left _ _) hcA hcB
    (fun n ↦ exists_isStdKCover_card_eq n (d := d' + 1) (by omega) k)
    (fun n hn i C hC ↦ baryFlipEquiv_isStdKCover hn i hC)
    (fun n i C hC s hs1 ↦ (hcovA (n - s)).trans <| by
      exact_mod_cast (stdCoverNum_mono_right hd' (by omega)).trans
        (obs_slice_coord_std' hd' (s := s) i hC))
    (fun n i C hC t ht0 ↦ (hcovB (n - t)).trans <| by
      have h := obs_slice_coord_std' hd' (s := t) i hC
      rw [ht0, Nat.sub_zero] at h; exact_mod_cast h)

private lemma st_3below_b_params {d k : ℕ} (hk : 3 ≤ k) (hd1 : k - 1 ≤ d) (hd2 : d ≤ 2 * k - 4) :
    let A := 3 * (d : ℝ) / (2 * (d : ℝ) + 2 - (k : ℝ))
    let B := 3 * (d : ℝ) / (2 * (d : ℝ) + 1 - (k : ℝ))
    0 < A ∧ 0 < B ∧ 1 / A + 1 / B ≤ 1 ∧
      2 + (2 * ((k - 1 : ℕ) : ℝ) - 3 - ((d - 1 : ℕ) : ℝ)) /
        (2 * ((d - 1 : ℕ) : ℝ) + 3 - ((k - 1 : ℕ) : ℝ)) = A ∧
      2 + (2 * (k : ℝ) - 3 - ((d - 1 : ℕ) : ℝ)) /
        (2 * ((d - 1 : ℕ) : ℝ) + 3 - (k : ℝ)) = B ∧
      ∀ (c₁ c₂ : ℝ) (n : ℕ),
        (2 * ((d : ℝ) + 1) * (n : ℝ) - ((d : ℝ) + 1) * (c₁ / A + c₂ / B)) /
          (1 + (d : ℝ) * (1 / A + 1 / B)) =
        (2 + (2 * (k : ℝ) - 3 - (d : ℝ)) / (2 * (d : ℝ) + 3 - (k : ℝ))) * (n : ℝ) -
          ((d : ℝ) + 1) *
            (c₁ * (2 * (d : ℝ) + 2 - (k : ℝ)) + c₂ * (2 * (d : ℝ) + 1 - (k : ℝ))) /
            (2 * (d : ℝ) * (2 * (d : ℝ) + 3 - (k : ℝ))) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
  have hdk1 : (0 : ℝ) < 2 * (d : ℝ) + 1 - (k : ℝ) := by
    have : (k : ℝ) ≤ 2 * (d : ℝ) := by exact_mod_cast (show k ≤ 2 * d by omega)
    linarith
  have hdk2 : (0 : ℝ) < 2 * (d : ℝ) + 2 - (k : ℝ) := by linarith
  have hdk3 : (0 : ℝ) < 2 * (d : ℝ) + 3 - (k : ℝ) := by linarith
  have hdR : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]
  have hkR : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
  dsimp only
  refine ⟨by positivity, by positivity, ?_, ?_, ?_, fun c₁ c₂ n ↦ ?_⟩
  · have hsum : 1 / (3 * (d : ℝ) / (2 * (d : ℝ) + 2 - (k : ℝ))) +
        1 / (3 * (d : ℝ) / (2 * (d : ℝ) + 1 - (k : ℝ))) =
        (4 * (d : ℝ) + 3 - 2 * (k : ℝ)) / (3 * (d : ℝ)) := by
      rw [one_div_div, one_div_div, ← add_div]; congr 1; ring
    rw [hsum, div_le_one (by positivity)]
    have : (d : ℝ) + 4 ≤ 2 * (k : ℝ) := by exact_mod_cast (show d + 4 ≤ 2 * k by omega)
    linarith
  · rw [hdR, hkR, show 2 * ((d : ℝ) - 1) + 3 - ((k : ℝ) - 1) = 2 * (d : ℝ) + 2 - (k : ℝ) by ring,
      eq_div_iff hdk2.ne', add_mul, div_mul_cancel₀ _ hdk2.ne']; ring
  · rw [hdR, show 2 * ((d : ℝ) - 1) + 3 - (k : ℝ) = 2 * (d : ℝ) + 1 - (k : ℝ) by ring,
      eq_div_iff hdk1.ne', add_mul, div_mul_cancel₀ _ hdk1.ne']; ring
  · have hden : 1 + (d : ℝ) * (1 / (3 * (d : ℝ) / (2 * (d : ℝ) + 2 - (k : ℝ))) +
        1 / (3 * (d : ℝ) / (2 * (d : ℝ) + 1 - (k : ℝ)))) =
        2 * (2 * (d : ℝ) + 3 - (k : ℝ)) / 3 := by
      rw [one_div_div, one_div_div, ← add_div, mul_div_assoc', mul_comm (d : ℝ),
        mul_div_mul_right _ _ hd_pos.ne']
      ring
    have hnum : c₁ / (3 * (d : ℝ) / (2 * (d : ℝ) + 2 - (k : ℝ))) +
        c₂ / (3 * (d : ℝ) / (2 * (d : ℝ) + 1 - (k : ℝ))) =
        (c₁ * (2 * (d : ℝ) + 2 - (k : ℝ)) + c₂ * (2 * (d : ℝ) + 1 - (k : ℝ))) / (3 * (d : ℝ)) := by
      rw [div_div_eq_mul_div, div_div_eq_mul_div, ← add_div]
    rw [hden, hnum, div_eq_iff (show 2 * (2 * (d : ℝ) + 3 - (k : ℝ)) / 3 ≠ 0 by positivity)]
    have hden2 : 2 * (d : ℝ) * (2 * (d : ℝ) + 3 - (k : ℝ)) ≠ 0 := by positivity
    have h3d : 3 * (d : ℝ) ≠ 0 := by positivity
    field_simp [hdk3.ne', hden2, h3d]; ring

/-- Instantiation of `thm_st_step_general` for the entire intermediate regime
$k - 1 \le d \le 2k - 4$ ($k \ge 3$) of Theorem `3below`(b) (subsuming $d = 2, k = 3$). -/
theorem thm_3below_b_st_step {d k : ℕ} (hk : 3 ≤ k) (hd1 : k - 1 ≤ d) (hd2 : d ≤ 2 * k - 4)
    {c₁ c₂ : ℝ}
    (hprev_km1 : ∀ m : ℕ,
      (2 + (2 * ((k - 1 : ℕ) : ℝ) - 3 - ((d - 1 : ℕ) : ℝ)) /
        (2 * ((d - 1 : ℕ) : ℝ) + 3 - ((k - 1 : ℕ) : ℝ))) * (m : ℝ) - c₁ ≤
        (coverNum m (d - 1) (k - 1) : ℝ))
    (hprev_k : ∀ m : ℕ,
      (2 + (2 * (k : ℝ) - 3 - ((d - 1 : ℕ) : ℝ)) /
        (2 * ((d - 1 : ℕ) : ℝ) + 3 - (k : ℝ))) * (m : ℝ) - c₂ ≤
        (coverNum m (d - 1) k : ℝ)) :
    ∀ n : ℕ,
      (2 + (2 * (k : ℝ) - 3 - (d : ℝ)) / (2 * (d : ℝ) + 3 - (k : ℝ))) * (n : ℝ) -
        ((d : ℝ) + 1) *
          (c₁ * (2 * (d : ℝ) + 2 - (k : ℝ)) + c₂ * (2 * (d : ℝ) + 1 - (k : ℝ))) /
          (2 * (d : ℝ) * (2 * (d : ℝ) + 3 - (k : ℝ))) ≤
        (coverNum n d k : ℝ) := by
  obtain ⟨hA, hB, hAB, hAeq, hBeq, hformula⟩ := st_3below_b_params hk hd1 hd2
  intro n; rw [← hformula c₁ c₂ n]
  exact thm_st_step_general (by omega) hA hB hAB
    (fun m ↦ hAeq ▸ hprev_km1 m) (fun m ↦ hBeq ▸ hprev_k m) n

/-- Standard-cover analogue of `thm_3below_b_st_step`. -/
theorem thm_3below_b_st_step_std {d k : ℕ} (hk : 3 ≤ k) (hd1 : k - 1 ≤ d) (hd2 : d ≤ 2 * k - 4)
    {c₁ c₂ : ℝ}
    (hprev_km1 : ∀ m : ℕ,
      (2 + (2 * ((k - 1 : ℕ) : ℝ) - 3 - ((d - 1 : ℕ) : ℝ)) /
        (2 * ((d - 1 : ℕ) : ℝ) + 3 - ((k - 1 : ℕ) : ℝ))) * (m : ℝ) - c₁ ≤
        (stdCoverNum m (d - 1) (k - 1) : ℝ))
    (hprev_k : ∀ m : ℕ,
      (2 + (2 * (k : ℝ) - 3 - ((d - 1 : ℕ) : ℝ)) /
        (2 * ((d - 1 : ℕ) : ℝ) + 3 - (k : ℝ))) * (m : ℝ) - c₂ ≤
        (stdCoverNum m (d - 1) k : ℝ)) :
    ∀ n : ℕ,
      (2 + (2 * (k : ℝ) - 3 - (d : ℝ)) / (2 * (d : ℝ) + 3 - (k : ℝ))) * (n : ℝ) -
        ((d : ℝ) + 1) *
          (c₁ * (2 * (d : ℝ) + 2 - (k : ℝ)) + c₂ * (2 * (d : ℝ) + 1 - (k : ℝ))) /
          (2 * (d : ℝ) * (2 * (d : ℝ) + 3 - (k : ℝ))) ≤
        (stdCoverNum n d k : ℝ) := by
  obtain ⟨hA, hB, hAB, hAeq, hBeq, hformula⟩ := st_3below_b_params hk hd1 hd2
  intro n; rw [← hformula c₁ c₂ n]
  exact thm_st_step_general_std (by omega) hA hB hAB
    (fun m ↦ hAeq ▸ hprev_km1 m) (fun m ↦ hBeq ▸ hprev_k m) n

/-! ### 5. Standard-Cover Face-Interior Base-Case Helper -/

/-- Unified standard-cover face-interior double-counting step:
if $f_{\mathrm{std}}(n, d - 1, k - m) \ge \alpha n - c$ and
$\frac{d + 1}{d} \alpha \le m + 1$, then
$f_{\mathrm{std}}(n, d, k) \ge \frac{d + 1}{d} \alpha n - \frac{d + 1}{d} (\alpha d + c)$.
Covers all three standard-cover base cases ($(d, k) = (3, 3)$, $d = 2k - 3$, and $d = k - 2$). -/
theorem std_double_count_linear_step {d k m : ℕ} (hd : 2 ≤ d)
    {α c : ℝ} (hα : 0 < α) (hα_bd : ((d : ℝ) + 1) / (d : ℝ) * α ≤ (m : ℝ) + 1) (hc : 0 ≤ c)
    (hprev : ∀ n : ℕ, α * (n : ℝ) - c ≤ (stdCoverNum n (d - 1) (k - m) : ℝ)) :
    ∀ n : ℕ,
      (((d : ℝ) + 1) / (d : ℝ) * α) * (n : ℝ) -
          (((d : ℝ) + 1) / (d : ℝ)) * (α * (d : ℝ) + c) ≤
        (stdCoverNum n d k : ℝ) := by
  obtain ⟨d', rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ d by omega)
  have hd' : 1 ≤ d' := by omega
  simp only [Nat.add_sub_cancel] at hprev
  set D : ℝ := ((d' + 1 : ℕ) : ℝ); have hD_pos : 0 < D := by positivity
  set α' : ℝ := (D + 1) / D * α; set c' : ℝ := (D + 1) / D * (α * D + c)
  intro n; induction n with
  | zero =>
    simp only [Nat.cast_zero, mul_zero, zero_sub, stdCoverNum_zero_left]
    linarith [show 0 ≤ c' by positivity]
  | succ n' ihn =>
    by_cases hsmall : n' + 1 ≤ d' + 1
    · have hnD : ((n' + 1 : ℕ) : ℝ) ≤ D := by dsimp only [D]; exact_mod_cast hsmall
      have hle_c' : α' * ((n' + 1 : ℕ) : ℝ) ≤ c' :=
        (mul_le_mul_of_nonneg_left hnD (by positivity)).trans
          ((by dsimp [α']; ring : α' * D = (D + 1) / D * (α * D)).trans_le
            (mul_le_mul_of_nonneg_left (by linarith) (by positivity)))
      linarith [Nat.cast_nonneg (α := ℝ) (stdCoverNum (n' + 1) (d' + 1) k)]
    · classical
      obtain ⟨C, hC, hcard⟩ := exists_isStdKCover_card_eq (n' + 1) (d := d' + 1) (by omega) k
      rw [← hcard]
      by_cases hex : ∃ H, IsBoundingHyperplane (d' + 1) (n' + 1) H ∧ m + 1 ≤ C.count H
      · obtain ⟨H, hH, hmul⟩ := hex
        have hmulR : α' ≤ (C.count H : ℝ) := hα_bd.trans (by exact_mod_cast hmul)
        simpa [sub_eq_add_neg] using obs_boundary_std_bound (hn := Nat.succ_pos n')
          (α := α') (β := -c') (by simpa [sub_eq_add_neg] using ihn) hH hC hmulR
      · have hbound : ∀ H, IsBoundingHyperplane (d' + 1) (n' + 1) H → C.count H ≤ m :=
          fun H hH ↦ by by_contra hgt; exact hex ⟨H, hH, by omega⟩
        have hdc :=
          (std_face_interior_double_count hd' (by omega : d' + 2 ≤ n' + 1) hC hbound).trans
            (Nat.mul_le_mul_left (d' + 1) (Multiset.card_le_card (Multiset.filter_le _ _)))
        have hdcR : (D + 1) * (stdCoverNum (n' + 1 - (d' + 1)) d' (k - m) : ℝ) ≤
            D * (C.card : ℝ) := by
          rw [← (show ((d' + 2 : ℕ) : ℝ) = D + 1 by dsimp [D]; push_cast; ring)]
          dsimp only [D]; exact_mod_cast hdc
        have hp := hprev (n' + 1 - (d' + 1))
        rw [Nat.cast_sub (by omega : d' + 1 ≤ n' + 1)] at hp
        have hmul_dc : (D + 1) * (α * (((n' + 1 : ℕ) : ℝ) - D) - c) ≤ D * (C.card : ℝ) :=
          (mul_le_mul_of_nonneg_left hp (by positivity)).trans hdcR
        have hrew : α' * ((n' + 1 : ℕ) : ℝ) - c' =
            ((D + 1) * (α * (((n' + 1 : ℕ) : ℝ) - D) - c)) / D := by
          dsimp [α', c']; field_simp [hD_pos.ne']; ring
        rw [hrew, div_le_iff₀ hD_pos]; linarith

end

end Papers.arxiv_2307_13257
