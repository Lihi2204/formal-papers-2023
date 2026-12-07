/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiuzhao Hua, "Canonical forms for a class
   of pairs of commuting nilpotent matrices under simultaneous similarity", arXiv:2305.00176
   (v1), https://arxiv.org/abs/2305.00176. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2305_00176.CanonicalForm

import Mathlib.Tactic.LinearCombination

/-!
# Uniqueness of Canonical Forms and Full Theorem 3.1 (arXiv:2305.00176v1)

This module proves the uniqueness half of Theorem 3.1 (`main.tex:309-343`) from
Jiuzhao Hua, *Canonical forms for a class of pairs of commuting nilpotent matrices under
simultaneous similarity* (`arXiv:2305.00176v1`), and combines existence and uniqueness into the
complete classification theorem (`existsUnique_similar_canonicalFormPair`).

## Main declarations

* `canonicalRank_canonicalFormB`, `canonicalRank_canonicalFormB'`: the canonical rank of
  `B_{m,n,r}` and `B'_{m,n,r}` equals `r`.
* `not_areSimilarPairs_canonicalFormB_canonicalFormB'`: no first canonical form
  `(J_m ⊕ J_n, B_{m,n,r})`
  is simultaneously similar to a second canonical form `(J_m ⊕ J_n, B'_{m,n,r'})`.
* `eq_of_areSimilarPairs_canonicalFormB`: uniqueness of parameters in `B_{m,n,r}` under
  simultaneous similarity.
* `eq_of_areSimilarPairs_canonicalFormB'`: uniqueness of parameters in `B'_{m,n,r}` under
  simultaneous similarity.
* `unique_of_areSimilarPairs_canonicalFormPair`: uniqueness across all canonical pairs
  `(J_m ⊕ J_n, C)`.
* `existsUnique_similar_canonicalFormPair`: **Theorem 3.1**, establishing
  existence and uniqueness of the canonical form for every indecomposable commuting nilpotent pair
  `(A, B)` with `A` similar to `J_m ⊕ J_n` (`0 < n < m`).
-/

public section

namespace Papers.arxiv_2305_00176

open Matrix

/-! ### 1. Canonical rank of canonical forms and separation of types `B_{m,n,r}` vs `B'_{m,n,r}` -/

section CanonicalRankAndTypeSeparation

/-- Helper: any canonical-rank witness of rank `r` (`1 ≤ r ≤ n`) has `canonicalRank hmn B = r`. -/
theorem canonicalRank_eq_of_canonical_witness {m n r : ℕ} {K : Type*} [Field K]
    (hn : 0 < n) (hmn : n < m) (hr1 : 1 ≤ r) (hrn : r ≤ n)
    {B : Matrix (Fin (m + n)) (Fin (m + n)) K}
    (hB : B ∈ nilpotentCommutator (twoJordanBlock m n K))
    (hne : coeffB (Nat.le_of_lt hmn) B (n - r) ≠ 0 ∨ coeffC (Nat.le_of_lt hmn) B (n - r) ≠ 0)
    (hvan : ∀ i < n - r, coeffB (Nat.le_of_lt hmn) B i = 0 ∧ coeffC (Nat.le_of_lt hmn) B i = 0)
    (had : ∀ i : ℕ, 1 ≤ i → i ≤ n - r → coeffD B i = coeffA B i) :
    canonicalRank hmn B = r := by
  classical
  have hind := isIndecomposablePair_of_canonical_witness hn hmn hr1 hrn hB hne hvan had
  have hex : ∃ k < n,
      coeffB (Nat.le_of_lt hmn) B k ≠ 0 ∨ coeffC (Nat.le_of_lt hmn) B k ≠ 0 :=
    ⟨n - r, by omega, hne⟩
  have hfind : Nat.find hex = n - r := by
    apply le_antisymm
    · exact Nat.find_min' hex ⟨by omega, hne⟩
    · by_contra hlt
      have hlt' : Nat.find hex < n - r := Nat.not_le.mp hlt
      rcases (Nat.find_spec hex).2 with hb | hc
      · exact hb (hvan _ hlt').1
      · exact hc (hvan _ hlt').2
  simp only [canonicalRank_def, ↓reduceDIte, hex, hfind]
  split_ifs
  omega

/-- The canonical rank of `canonicalFormB (m := m) (n := n) r a b d` is `r`. -/
theorem canonicalRank_canonicalFormB {m n r : ℕ} {K : Type*} [Field K]
    (hn : 0 < n) (hmn : n < m) (hr1 : 1 ≤ r) (hrn : r ≤ n) (a b d : ℕ → K) :
    canonicalRank hmn (canonicalFormB (m := m) (n := n) r a b d) = r := by
  have hnm : n ≤ m := Nat.le_of_lt hmn
  refine canonicalRank_eq_of_canonical_witness hn hmn hr1 hrn
    (canonicalFormB_mem_nilpotentCommutator hn hmn a b d) ?_ ?_ ?_
  · right
    rw [canonicalFormB_def, coeffC_shortFormMatrix hnm _ _ _ _ (by omega)]
    simp
  · intro i hi
    rw [canonicalFormB_def, coeffB_shortFormMatrix hnm _ _ _ _ (by omega),
      coeffC_shortFormMatrix hnm _ _ _ _ (by omega)]
    simp [hi, Nat.ne_of_lt hi]
  · intro i hi1 hir
    rw [canonicalFormB_def, coeffD_shortFormMatrix _ _ _ _ (by omega),
      coeffA_shortFormMatrix _ _ _ _ (by omega)]
    have hi0 : i ≠ 0 := by omega
    have him : i < m - r := by omega
    simp [hi0, hir, him]

/-- The canonical rank of `canonicalFormB' (m := m) (n := n) r a c d` is `r`. -/
theorem canonicalRank_canonicalFormB' {m n r : ℕ} {K : Type*} [Field K]
    (hn : 0 < n) (hmn : n < m) (hr1 : 1 ≤ r) (hrn : r ≤ n) (a c d : ℕ → K) :
    canonicalRank hmn (canonicalFormB' (m := m) (n := n) r a c d) = r := by
  have hnm : n ≤ m := Nat.le_of_lt hmn
  refine canonicalRank_eq_of_canonical_witness hn hmn hr1 hrn
    (canonicalFormB'_mem_nilpotentCommutator hn hmn a c d) ?_ ?_ ?_
  · left
    rw [canonicalFormB'_def, coeffB_shortFormMatrix hnm _ _ _ _ (by omega)]
    simp
  · intro i hi
    rw [canonicalFormB'_def, coeffB_shortFormMatrix hnm _ _ _ _ (by omega),
      coeffC_shortFormMatrix hnm _ _ _ _ (by omega)]
    simp [Nat.ne_of_lt hi, Nat.le_of_lt hi]
  · intro i hi1 hir
    rw [canonicalFormB'_def, coeffD_shortFormMatrix _ _ _ _ (by omega),
      coeffA_shortFormMatrix _ _ _ _ (by omega)]
    have hi0 : i ≠ 0 := by omega
    have him : i < m - r := by omega
    simp [hi0, hir, him]

/-- No first canonical form `(J_m ⊕ J_n, B_{m,n,r})` is simultaneously similar to a second
canonical form `(J_m ⊕ J_n, B'_{m,n,r'})`. -/
theorem not_areSimilarPairs_canonicalFormB_canonicalFormB' {m n r r' : ℕ} {K : Type*} [Field K]
    (hn : 0 < n) (hmn : n < m) (hr1 : 1 ≤ r) (hrn : r ≤ n) (hr'1 : 1 ≤ r') (hr'n : r' ≤ n)
    (a b d a' c' d' : ℕ → K) :
    ¬ AreSimilarPairs (twoJordanBlock m n K) (canonicalFormB (m := m) (n := n) r a b d)
      (twoJordanBlock m n K) (canonicalFormB' (m := m) (n := n) r' a' c' d') := by
  intro hsim
  have hnm : n ≤ m := Nat.le_of_lt hmn
  obtain ⟨X, hXA, hXB⟩ := hsim
  have hX_mem : X ∈ stabilizerSubgroup (twoJordanBlock m n K) := hXA
  have hB1 := canonicalFormB_mem_nilpotentCommutator (r := r) hn hmn a b d
  have hrank := canonicalRank_conj_eq hmn hB1 hX_mem
  rw [hXB, canonicalRank_canonicalFormB hn hmn hr1 hrn a b d,
    canonicalRank_canonicalFormB' hn hmn hr'1 hr'n a' c' d'] at hrank
  subst r'
  obtain ⟨hx₀, hw₀, _, _, _, hc_lead⟩ :=
    stabilizerSubgroup_conj_leading_coeffs hn hmn hr1 hrn hB1
      (fun i hi ↦ by
        rw [canonicalFormB_def, coeffB_shortFormMatrix hnm _ _ _ _ (by omega),
          coeffC_shortFormMatrix hnm _ _ _ _ (by omega)]
        simp [hi, Nat.ne_of_lt hi])
      (fun i hi1 hir ↦ by
        rw [canonicalFormB_def, coeffD_shortFormMatrix _ _ _ _ (by omega),
          coeffA_shortFormMatrix _ _ _ _ (by omega)]
        have hi0 : i ≠ 0 := by omega
        have him : i < m - r := by omega
        simp [hi0, hir, him])
      hX_mem
  rw [hXB] at hc_lead
  have hc1 : coeffC hnm (canonicalFormB (m := m) (n := n) r a b d) (n - r) = 1 := by
    rw [canonicalFormB_def, coeffC_shortFormMatrix hnm _ _ _ _ (by omega)]
    simp
  have hc2 : coeffC hnm (canonicalFormB' (m := m) (n := n) r a' c' d') (n - r) = 0 := by
    rw [canonicalFormB'_def, coeffC_shortFormMatrix hnm _ _ _ _ (by omega)]
    simp
  rw [hc1, hc2, one_mul] at hc_lead
  exact mul_ne_zero hx₀ (inv_ne_zero hw₀) hc_lead.symm

end CanonicalRankAndTypeSeparation

/-! ### 2. Common short-form commutator helpers for uniqueness -/

section UniquenessHelpers

private theorem polyMul_unit_left_eq_iff {K : Type*} [Field K]
    {x f g : ℕ → K} (hx₀ : x 0 ≠ 0) (N : ℕ)
    (hprev : ∀ j < N, f j = g j) :
    polyMul x f N = polyMul x g N ↔ f N = g N := by
  have hsum :
      ∑ i ∈ (Finset.range (N + 1)).erase 0, x i * f (N - i) =
        ∑ i ∈ (Finset.range (N + 1)).erase 0, x i * g (N - i) := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    obtain ⟨hi0, hi_mem⟩ := Finset.mem_erase.mp hi
    have hi_le : i ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi_mem)
    rw [hprev (N - i) (by omega)]
  rw [polyMul_def, polyMul_def,
    ← Finset.add_sum_erase _ _ (Finset.mem_range.mpr (Nat.zero_lt_succ N)),
    ← Finset.add_sum_erase _ _ (Finset.mem_range.mpr (Nat.zero_lt_succ N)),
    hsum, Nat.sub_zero]
  constructor
  · intro h
    have hmul : x 0 * (f N - g N) = 0 := by linear_combination h
    exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hx₀)
  · intro h
    rw [h]

private theorem polyMul_flip {R : Type*} [CommSemiring R] (f g : ℕ → R) (N : ℕ) :
    polyMul f g N = polyMul g f N := by
  rw [polyMul_def, polyMul_def, ← Finset.sum_flip]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hi_le : i ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [Nat.sub_sub_self hi_le, mul_comm]

private theorem polyMul_shifted_sum {R : Type*} [Semiring R]
    (f g : ℕ → R) (s v : ℕ) (hvan : ∀ i < s, f i = 0) :
    polyMul f g (s + v) = ∑ u ∈ Finset.range (v + 1), f (s + u) * g (v - u) := by
  rw [polyMul_def, show s + v + 1 = s + (v + 1) by omega, Finset.sum_range_add]
  have h0 : ∑ i ∈ Finset.range s, f i * g (s + v - i) = 0 := by
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    rw [hvan i (Finset.mem_range.mp hi), zero_mul]
  rw [h0, zero_add]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  have hidx : s + v - (s + u) = v - u := by omega
  rw [hidx]

private theorem sum_range_double_diag {R : Type*} [AddCommMonoid R]
    (T : ℕ → ℕ → R) (t : ℕ) :
    (∑ u ∈ Finset.range (t + 1), ∑ p ∈ Finset.range (t - u + 1), T u p) =
      ∑ v ∈ Finset.range (t + 1), ∑ u ∈ Finset.range (v + 1), T u (v - u) := by
  induction t with
  | zero => simp
  | succ d ih =>
    have h_outer :
        (∑ u ∈ Finset.range (d + 1 + 1), ∑ p ∈ Finset.range (d + 1 - u + 1), T u p) =
          (∑ u ∈ Finset.range (d + 1), ∑ p ∈ Finset.range (d + 1 - u + 1), T u p) +
            T (d + 1) 0 := by
      rw [Finset.sum_range_succ (fun u ↦ ∑ p ∈ Finset.range (d + 1 - u + 1), T u p)]
      simp
    rw [h_outer, Finset.sum_range_succ (fun v ↦ ∑ u ∈ Finset.range (v + 1), T u (v - u))]
    have hsplit :
        (∑ u ∈ Finset.range (d + 1), ∑ p ∈ Finset.range (d + 1 - u + 1), T u p) =
          (∑ u ∈ Finset.range (d + 1), ∑ p ∈ Finset.range (d - u + 1), T u p) +
            ∑ u ∈ Finset.range (d + 1), T u (d + 1 - u) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun u hu ↦ ?_
      have hu_le : u ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hu)
      have hidx : d + 1 - u = d - u + 1 := by omega
      rw [hidx, Finset.sum_range_succ]
    rw [hsplit, ih]
    conv_rhs =>
      rw [show d + (1 + 1) = (d + 1) + 1 by omega,
        Finset.sum_range_succ (fun u ↦ T u (d + 1 - u)), Nat.sub_self (d + 1)]
    ac_rfl

private theorem coeffA_eq_below_sub_of_conj {m n r : ℕ} {K : Type*} [Field K]
    (hmn : n < m) (hrn : r ≤ n)
    {C₁ C₂ : Matrix (Fin (m + n)) (Fin (m + n)) K}
    {X : (Matrix (Fin (m + n)) (Fin (m + n)) K)ˣ}
    (hX_mem : X ∈ stabilizerSubgroup (twoJordanBlock m n K))
    (hC₁_comm : Commute (twoJordanBlock m n K) C₁)
    (hC₂_comm : Commute (twoJordanBlock m n K) C₂)
    (hXC : X.inv * C₁ * X.val = C₂)
    (hx₀ : coeffA X.val 0 ≠ 0)
    (hB₁_van : ∀ i < n - r, coeffB (Nat.le_of_lt hmn) C₁ i = 0)
    (hC₂_van : ∀ i < n - r, coeffC (Nat.le_of_lt hmn) C₂ i = 0) :
    ∀ k < m - r, coeffA C₂ k = coeffA C₁ k := by
  have hnm : n ≤ m := Nat.le_of_lt hmn
  have hsfX := (commute_twoJordanBlock_iff hnm X.val).mp (commute_of_mem_stabilizerSubgroup hX_mem)
  have hsfC₁ := (commute_twoJordanBlock_iff hnm C₁).mp hC₁_comm
  have hsfC₂ := (commute_twoJordanBlock_iff hnm C₂).mp hC₂_comm
  have hmul : X.val * C₂ = C₁ * X.val := by
    calc
      X.val * C₂ = X.val * (X.inv * C₁ * X.val) := by rw [hXC]
      _ = (X.val * X.inv) * C₁ * X.val := by simp only [mul_assoc]
      _ = C₁ * X.val := by simp
  rw [hsfX, hsfC₁, hsfC₂, shortFormMatrix_mul hnm, shortFormMatrix_mul hnm] at hmul
  intro k hk
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    have hkm : k < m := by omega
    have h11 := congrArg (fun M ↦ coeffA M k) hmul
    rw [coeffA_shortFormMatrix _ _ _ _ hkm, coeffA_shortFormMatrix _ _ _ _ hkm] at h11
    have hsh_lhs :
        polyShift (m - n) (polyMul (coeffB hnm X.val) (coeffC hnm C₂)) k = 0 := by
      rw [polyShift_apply]
      split_ifs with hsk
      · exact polyMul_eq_zero_of_right_vanish
          (fun j hj ↦ hC₂_van j (by omega)) (Nat.lt_succ_self _)
      · rfl
    have hsh_rhs :
        polyShift (m - n) (polyMul (coeffB hnm C₁) (coeffC hnm X.val)) k = 0 := by
      rw [polyShift_apply]
      split_ifs with hsk
      · exact polyMul_eq_zero_of_left_vanish
          (fun j hj ↦ hB₁_van j (by omega)) (Nat.lt_succ_self _)
      · rfl
    rw [hsh_lhs, hsh_rhs, add_zero, add_zero, polyMul_flip (coeffA C₁)] at h11
    exact (polyMul_unit_left_eq_iff hx₀ k (fun j hj ↦ ih j hj (by omega))).mp h11

end UniquenessHelpers

/-! ### 3. Uniqueness of parameters in `B_{m,n,r}` (Case I) -/

section UniquenessCaseI

/-- **Uniqueness for the first canonical form `B_{m,n,r}`** (`main.tex:309-343`):
if `(J_m ⊕ J_n, B_{m,n,r}(a₁, b₁, d₁))` and `(J_m ⊕ J_n, B_{m,n,r'}(a₂, b₂, d₂))` are
simultaneously similar (`0 < n < m`), then `B_{m,n,r}(a₁, b₁, d₁) = B_{m,n,r'}(a₂, b₂, d₂)`. -/
theorem eq_of_areSimilarPairs_canonicalFormB {m n r r' : ℕ} {K : Type*} [Field K]
    (hn : 0 < n) (hmn : n < m) (hr1 : 1 ≤ r) (hrn : r ≤ n) (hr'1 : 1 ≤ r') (hr'n : r' ≤ n)
    (a₁ b₁ d₁ a₂ b₂ d₂ : ℕ → K)
    (hsim : AreSimilarPairs (twoJordanBlock m n K)
      (canonicalFormB (m := m) (n := n) r a₁ b₁ d₁)
      (twoJordanBlock m n K)
      (canonicalFormB (m := m) (n := n) r' a₂ b₂ d₂)) :
    canonicalFormB (m := m) (n := n) r a₁ b₁ d₁ = canonicalFormB (m := m) (n := n) r' a₂ b₂ d₂ := by
  have hnm : n ≤ m := Nat.le_of_lt hmn
  have hm : 0 < m := lt_trans hn hmn
  obtain ⟨X, hXA, hXB⟩ := hsim
  have hX_mem : X ∈ stabilizerSubgroup (twoJordanBlock m n K) := hXA
  set C₁ := canonicalFormB (m := m) (n := n) r a₁ b₁ d₁
  set C₂ := canonicalFormB (m := m) (n := n) r' a₂ b₂ d₂
  have hC₁ := canonicalFormB_mem_nilpotentCommutator (r := r) hn hmn a₁ b₁ d₁
  have hC₂ := canonicalFormB_mem_nilpotentCommutator (r := r') hn hmn a₂ b₂ d₂
  have hrank := canonicalRank_conj_eq hmn hC₁ hX_mem
  rw [hXB, canonicalRank_canonicalFormB hn hmn hr1 hrn a₁ b₁ d₁,
    canonicalRank_canonicalFormB hn hmn hr'1 hr'n a₂ b₂ d₂] at hrank
  subst r'
  obtain ⟨hcommC₁, _, _⟩ := (mem_nilpotentCommutator_twoJordanBlock_iff hn hmn C₁).mp hC₁
  obtain ⟨hcommC₂, _, _⟩ := (mem_nilpotentCommutator_twoJordanBlock_iff hn hmn C₂).mp hC₂
  have hvan₁ : ∀ i < n - r, coeffB hnm C₁ i = 0 ∧ coeffC hnm C₁ i = 0 := by
    intro i hi
    rw [show C₁ = canonicalFormB (m := m) (n := n) r a₁ b₁ d₁ from rfl, canonicalFormB_def,
      coeffB_shortFormMatrix hnm _ _ _ _ (by omega),
      coeffC_shortFormMatrix hnm _ _ _ _ (by omega)]
    simp [hi, Nat.ne_of_lt hi]
  have hvan₂ : ∀ i < n - r, coeffB hnm C₂ i = 0 ∧ coeffC hnm C₂ i = 0 := by
    intro i hi
    rw [show C₂ = canonicalFormB (m := m) (n := n) r a₂ b₂ d₂ from rfl, canonicalFormB_def,
      coeffB_shortFormMatrix hnm _ _ _ _ (by omega),
      coeffC_shortFormMatrix hnm _ _ _ _ (by omega)]
    simp [hi, Nat.ne_of_lt hi]
  have had₁ : ∀ i : ℕ, 1 ≤ i → i ≤ n - r → coeffD C₁ i = coeffA C₁ i := by
    intro i hi1 hir
    rw [show C₁ = canonicalFormB (m := m) (n := n) r a₁ b₁ d₁ from rfl, canonicalFormB_def,
      coeffD_shortFormMatrix _ _ _ _ (by omega), coeffA_shortFormMatrix _ _ _ _ (by omega)]
    have hi0 : i ≠ 0 := by omega
    have him : i < m - r := by omega
    simp [hi0, hir, him]
  obtain ⟨hx₀, hw₀, _, _, _, hc_lead⟩ :=
    stabilizerSubgroup_conj_leading_coeffs hn hmn hr1 hrn hC₁ hvan₁ had₁ hX_mem
  rw [hXB] at hc_lead
  have hc₁_all : ∀ k < n, coeffC hnm C₁ k = if k = n - r then 1 else 0 := by
    intro k hk
    rw [show C₁ = canonicalFormB (m := m) (n := n) r a₁ b₁ d₁ from rfl, canonicalFormB_def,
      coeffC_shortFormMatrix hnm _ _ _ _ hk]
  have hc₂_all : ∀ k < n, coeffC hnm C₂ k = if k = n - r then 1 else 0 := by
    intro k hk
    rw [show C₂ = canonicalFormB (m := m) (n := n) r a₂ b₂ d₂ from rfl, canonicalFormB_def,
      coeffC_shortFormMatrix hnm _ _ _ _ hk]
  have hwx₀ : coeffD X.val 0 = coeffA X.val 0 := by
    have hc1 := hc₁_all (n - r) (by omega)
    have hc2 := hc₂_all (n - r) (by omega)
    simp only [↓reduceIte] at hc1 hc2
    rw [hc1, hc2, one_mul] at hc_lead
    have hmul : coeffA X.val 0 = coeffD X.val 0 := by
      calc
        coeffA X.val 0 = (coeffA X.val 0 * (coeffD X.val 0)⁻¹) * coeffD X.val 0 := by
          rw [mul_assoc, inv_mul_cancel₀ hw₀, mul_one]
        _ = 1 * coeffD X.val 0 := by rw [← hc_lead]
        _ = coeffD X.val 0 := one_mul _
    exact hmul.symm
  have ha_lt : ∀ k < m - r, coeffA C₂ k = coeffA C₁ k :=
    coeffA_eq_below_sub_of_conj hmn hrn hX_mem hcommC₁ hcommC₂ hXB hx₀
      (fun i hi ↦ (hvan₁ i hi).1) (fun i hi ↦ (hvan₂ i hi).2)
  have ha₁_ge : ∀ k, m - r ≤ k → k < m → coeffA C₁ k = 0 := by
    intro k hge hk
    rw [show C₁ = canonicalFormB (m := m) (n := n) r a₁ b₁ d₁ from rfl, canonicalFormB_def,
      coeffA_shortFormMatrix _ _ _ _ hk]
    have hk0 : k ≠ 0 := by omega
    have hlt : ¬ k < m - r := by omega
    simp [hk0, hlt]
  have ha₂_ge : ∀ k, m - r ≤ k → k < m → coeffA C₂ k = 0 := by
    intro k hge hk
    rw [show C₂ = canonicalFormB (m := m) (n := n) r a₂ b₂ d₂ from rfl, canonicalFormB_def,
      coeffA_shortFormMatrix _ _ _ _ hk]
    have hk0 : k ≠ 0 := by omega
    have hlt : ¬ k < m - r := by omega
    simp [hk0, hlt]
  have ha_all : ∀ k < m, coeffA C₂ k = coeffA C₁ k := by
    intro k hk
    by_cases hlt : k < m - r
    · exact ha_lt k hlt
    · rw [ha₂_ge k (by omega) hk, ha₁_ge k (by omega) hk]
  have hd_le : ∀ k ≤ n - r, coeffD C₂ k = coeffD C₁ k := by
    intro k hk
    rw [show C₁ = canonicalFormB (m := m) (n := n) r a₁ b₁ d₁ from rfl,
      show C₂ = canonicalFormB (m := m) (n := n) r a₂ b₂ d₂ from rfl,
      canonicalFormB_def, canonicalFormB_def,
      coeffD_shortFormMatrix _ _ _ _ (by omega), coeffD_shortFormMatrix _ _ _ _ (by omega)]
    by_cases hk0 : k = 0
    · simp [hk0]
    · simp only [hk0, hk, ↓reduceIte]
      have h1 : coeffA C₁ k = a₁ k := by
        rw [show C₁ = canonicalFormB (m := m) (n := n) r a₁ b₁ d₁ from rfl, canonicalFormB_def,
          coeffA_shortFormMatrix _ _ _ _ (by omega)]
        have hkm : k < m - r := by omega
        simp [hk0, hkm]
      have h2 : coeffA C₂ k = a₂ k := by
        rw [show C₂ = canonicalFormB (m := m) (n := n) r a₂ b₂ d₂ from rfl, canonicalFormB_def,
          coeffA_shortFormMatrix _ _ _ _ (by omega)]
        have hkm : k < m - r := by omega
        simp [hk0, hkm]
      rw [← h1, ← h2]
      exact ha_lt k (by omega)
  have hda₁_le : ∀ k ≤ n - r, coeffD C₁ k = coeffA C₁ k := by
    intro k hk
    by_cases hk0 : k = 0
    · subst hk0
      rw [show C₁ = canonicalFormB (m := m) (n := n) r a₁ b₁ d₁ from rfl, canonicalFormB_def,
        coeffD_shortFormMatrix _ _ _ _ hn, coeffA_shortFormMatrix _ _ _ _ hm]
      simp
    · exact had₁ k (Nat.one_le_iff_ne_zero.mpr hk0) hk
  have hsfX := (commute_twoJordanBlock_iff hnm X.val).mp (commute_of_mem_stabilizerSubgroup hX_mem)
  have hsfC₁ := (commute_twoJordanBlock_iff hnm C₁).mp hcommC₁
  have hsfC₂ := (commute_twoJordanBlock_iff hnm C₂).mp hcommC₂
  have hmul : X.val * C₂ = C₁ * X.val := by
    calc
      X.val * C₂ = X.val * (X.inv * C₁ * X.val) := by rw [hXB]
      _ = (X.val * X.inv) * C₁ * X.val := by simp only [mul_assoc]
      _ = C₁ * X.val := by simp
  rw [hsfX, hsfC₁, hsfC₂, shortFormMatrix_mul hnm, shortFormMatrix_mul hnm] at hmul
  -- Relation `y v = ∑ u ∈ range (v + 1), B₁ (n - r + u) * z (v - u)` for `v < r`
  have hy_eq : ∀ v < r,
      coeffB hnm X.val v =
        ∑ u ∈ Finset.range (v + 1), coeffB hnm C₁ (n - r + u) * coeffC hnm X.val (v - u) := by
    intro v hv
    have hk : m - r + v < m := by omega
    have h11 := congrArg (fun M ↦ coeffA M (m - r + v)) hmul
    rw [coeffA_shortFormMatrix _ _ _ _ hk, coeffA_shortFormMatrix _ _ _ _ hk] at h11
    have hA_cancel :
        polyMul (coeffA X.val) (coeffA C₂) (m - r + v) =
          polyMul (coeffA C₁) (coeffA X.val) (m - r + v) := by
      rw [polyMul_flip (coeffA C₁)]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hi_le : i ≤ m - r + v := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      rw [ha_all (m - r + v - i) (by omega)]
    have hsh_lhs :
        polyShift (m - n) (polyMul (coeffB hnm X.val) (coeffC hnm C₂)) (m - r + v) =
          coeffB hnm X.val v := by
      rw [polyShift_apply]
      have hsk : m - n ≤ m - r + v := by omega
      simp only [hsk, ↓reduceIte]
      have hsub_eq : m - r + v - (m - n) = n - r + v := by omega
      rw [hsub_eq, polyMul_def, Finset.sum_eq_single v]
      · have hnr : n - r + v - v = n - r := by omega
        rw [hnr, hc₂_all (n - r) (by omega)]
        simp
      · intro i hi hne
        have hi_le : i ≤ n - r + v := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        have hsub_ne : n - r + v - i ≠ n - r := by omega
        rw [hc₂_all (n - r + v - i) (by omega)]
        simp [hsub_ne]
      · intro hmem
        exact False.elim (hmem (Finset.mem_range.mpr (by omega)))
    have hsh_rhs :
        polyShift (m - n) (polyMul (coeffB hnm C₁) (coeffC hnm X.val)) (m - r + v) =
          ∑ u ∈ Finset.range (v + 1),
            coeffB hnm C₁ (n - r + u) * coeffC hnm X.val (v - u) := by
      rw [polyShift_apply]
      have hsk : m - n ≤ m - r + v := by omega
      simp only [hsk, ↓reduceIte]
      have hsub_eq : m - r + v - (m - n) = n - r + v := by omega
      rw [hsub_eq]
      exact polyMul_shifted_sum (coeffB hnm C₁) (coeffC hnm X.val) (n - r) v
        (fun i hi ↦ (hvan₁ i hi).1)
    rw [hA_cancel, hsh_lhs, hsh_rhs] at h11
    linear_combination h11
  -- Relation `w q - x q = ∑ p ∈ range (q + 1), (D₁ (n - r + q - p) - A₁ (n - r + q - p)) * z p`
  have hwx_diff : ∀ q < r,
      coeffD X.val q - coeffA X.val q =
        ∑ p ∈ Finset.range (q + 1),
          (coeffD C₁ (n - r + q - p) - coeffA C₁ (n - r + q - p)) * coeffC hnm X.val p := by
    intro q hq
    have hk : n - r + q < n := by omega
    have h21 := congrArg (fun M ↦ coeffC hnm M (n - r + q)) hmul
    rw [coeffC_shortFormMatrix hnm _ _ _ _ hk, coeffC_shortFormMatrix hnm _ _ _ _ hk] at h21
    have hwc₂ : polyMul (coeffD X.val) (coeffC hnm C₂) (n - r + q) = coeffD X.val q := by
      rw [polyMul_def, Finset.sum_eq_single q]
      · have hnr : n - r + q - q = n - r := by omega
        rw [hnr, hc₂_all (n - r) (by omega)]
        simp
      · intro i hi hne
        have hi_le : i ≤ n - r + q := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        have hsub_ne : n - r + q - i ≠ n - r := by omega
        rw [hc₂_all (n - r + q - i) (by omega)]
        simp [hsub_ne]
      · intro hmem
        exact False.elim (hmem (Finset.mem_range.mpr (by omega)))
    have hc₁x : polyMul (coeffC hnm C₁) (coeffA X.val) (n - r + q) = coeffA X.val q := by
      rw [polyMul_def, Finset.sum_eq_single (n - r)]
      · have hsub : n - r + q - (n - r) = q := by omega
        rw [hsub, hc₁_all (n - r) (by omega)]
        simp
      · intro i hi hne
        have hi_le : i ≤ n - r + q := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        rw [hc₁_all i (by omega)]
        simp [hne]
      · intro hmem
        exact False.elim (hmem (Finset.mem_range.mpr (by omega)))
    have hza₂ :
        polyMul (coeffC hnm X.val) (coeffA C₂) (n - r + q) =
          polyMul (coeffA C₁) (coeffC hnm X.val) (n - r + q) := by
      rw [polyMul_flip (coeffA C₁)]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hi_le : i ≤ n - r + q := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      rw [ha_all (n - r + q - i) (by omega)]
    rw [hwc₂, hc₁x, hza₂] at h21
    have hdiff_full :
        coeffD X.val q - coeffA X.val q =
          ∑ p ∈ Finset.range (n - r + q + 1),
            (coeffD C₁ (n - r + q - p) - coeffA C₁ (n - r + q - p)) * coeffC hnm X.val p := by
      have hdiff0 :
          coeffD X.val q - coeffA X.val q =
            (∑ i ∈ Finset.range (n - r + q + 1),
              coeffD C₁ i * coeffC hnm X.val (n - r + q - i)) -
              ∑ i ∈ Finset.range (n - r + q + 1),
                coeffA C₁ i * coeffC hnm X.val (n - r + q - i) := by
        rw [← polyMul_def, ← polyMul_def]
        linear_combination h21
      rw [hdiff0, ← Finset.sum_sub_distrib, ← Finset.sum_flip]
      refine Finset.sum_congr rfl fun p hp ↦ ?_
      have hp_le : p ≤ n - r + q := Nat.lt_succ_iff.mp (Finset.mem_range.mp hp)
      rw [Nat.sub_sub_self hp_le]
      ring
    rw [hdiff_full, show n - r + q + 1 = (q + 1) + (n - r) by omega, Finset.sum_range_add]
    have htail :
        ∑ i ∈ Finset.range (n - r),
          (coeffD C₁ (n - r + q - (q + 1 + i)) - coeffA C₁ (n - r + q - (q + 1 + i))) *
            coeffC hnm X.val (q + 1 + i) = 0 := by
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      have hlt : n - r + q - (q + 1 + i) ≤ n - r := by omega
      rw [hda₁_le _ hlt, sub_self, zero_mul]
    rw [htail, add_zero]
  -- Simultaneous strong induction on `t < r` for `B₂ (n - r + t)` and `D₂ (n - r + t)`
  have hBD_gt : ∀ t < r,
      coeffB hnm C₂ (n - r + t) = coeffB hnm C₁ (n - r + t) ∧
        coeffD C₂ (n - r + t) = coeffD C₁ (n - r + t) := by
    intro t ht
    induction t using Nat.strong_induction_on with
    | ind t ih =>
      have hk : n - r + t < n := by omega
      -- Step 1: prove `D₂ (n - r + t) = D₁ (n - r + t)` from `(22)` at `n - r + t`
      have hD_step : coeffD C₂ (n - r + t) = coeffD C₁ (n - r + t) := by
        have h22 := congrArg (fun M ↦ coeffD M (n - r + t)) hmul
        rw [coeffD_shortFormMatrix _ _ _ _ hk, coeffD_shortFormMatrix _ _ _ _ hk] at h22
        have hsh_eq :
            polyShift (m - n) (polyMul (coeffC hnm X.val) (coeffB hnm C₂)) (n - r + t) =
              polyShift (m - n) (polyMul (coeffC hnm C₁) (coeffB hnm X.val)) (n - r + t) := by
          rw [polyShift_apply, polyShift_apply]
          split_ifs with hsk
          · by_cases hlt_nr : n - r + t - (m - n) < n - r
            · rw [polyMul_eq_zero_of_right_vanish
                (fun j hj ↦ (hvan₂ j (by omega)).1) (Nat.lt_succ_self _),
                polyMul_eq_zero_of_left_vanish
                (fun j hj ↦ (hvan₁ j (by omega)).2) (Nat.lt_succ_self _)]
            · obtain ⟨v, hv_eq⟩ : ∃ v, n - r + t - (m - n) = n - r + v :=
                ⟨n - r + t - (m - n) - (n - r), by omega⟩
              have hv_lt : v < t := by omega
              rw [hv_eq, polyMul_flip (coeffC hnm X.val),
                polyMul_shifted_sum (coeffB hnm C₂) (coeffC hnm X.val) (n - r) v
                  (fun i hi ↦ (hvan₂ i hi).1),
                polyMul_shifted_sum (coeffC hnm C₁) (coeffB hnm X.val) (n - r) v
                  (fun i hi ↦ (hvan₁ i hi).2)]
              have hc₁_term :
                  (∑ u ∈ Finset.range (v + 1),
                    coeffC hnm C₁ (n - r + u) * coeffB hnm X.val (v - u)) =
                  coeffB hnm X.val v := by
                rw [Finset.sum_eq_single 0]
                · rw [Nat.add_zero, Nat.sub_zero, hc₁_all (n - r) (by omega)]
                  simp
                · intro u hu hu0
                  have hu_le : u ≤ v := Nat.lt_succ_iff.mp (Finset.mem_range.mp hu)
                  rw [hc₁_all (n - r + u) (by omega)]
                  simp [hu0]
                · intro hmem
                  exact False.elim (hmem (Finset.mem_range.mpr (Nat.zero_lt_succ v)))
              rw [hc₁_term, hy_eq v (by omega)]
              refine Finset.sum_congr rfl fun u hu ↦ ?_
              have hu_le : u ≤ v := Nat.lt_succ_iff.mp (Finset.mem_range.mp hu)
              rw [(ih u (lt_of_le_of_lt hu_le hv_lt) (lt_trans (lt_of_le_of_lt hu_le hv_lt) ht)).1]
          · rfl
        rw [hsh_eq, polyMul_flip (coeffD C₁)] at h22
        have hwd_eq :
            polyMul (coeffD X.val) (coeffD C₂) (n - r + t) =
              polyMul (coeffD X.val) (coeffD C₁) (n - r + t) := by
          linear_combination h22
        refine (polyMul_unit_left_eq_iff hw₀ (n - r + t) fun j hj ↦ ?_).mp hwd_eq
        by_cases hj_le : j ≤ n - r
        · exact hd_le j hj_le
        · obtain ⟨u, rfl⟩ : ∃ u, j = n - r + u := ⟨j - (n - r), by omega⟩
          exact (ih u (by omega) (by omega)).2
      -- Step 2: prove `B₂ (n - r + t) = B₁ (n - r + t)` from `(12)` at `n - r + t`
      have hB_step : coeffB hnm C₂ (n - r + t) = coeffB hnm C₁ (n - r + t) := by
        have h12 := congrArg (fun M ↦ coeffB hnm M (n - r + t)) hmul
        rw [coeffB_shortFormMatrix hnm _ _ _ _ hk, coeffB_shortFormMatrix hnm _ _ _ _ hk] at h12
        have hD_le_t : ∀ j ≤ n - r + t, coeffD C₂ j = coeffD C₁ j := by
          intro j hj
          by_cases hj_le : j ≤ n - r
          · exact hd_le j hj_le
          · by_cases hjt : j = n - r + t
            · subst hjt; exact hD_step
            · obtain ⟨u, rfl⟩ : ∃ u, j = n - r + u := ⟨j - (n - r), by omega⟩
              exact (ih u (by omega) (by omega)).2
        have hyD_sub :
            polyMul (coeffB hnm X.val) (coeffD C₂) (n - r + t) -
              polyMul (coeffA C₁) (coeffB hnm X.val) (n - r + t) =
            ∑ v ∈ Finset.range (t + 1),
              coeffB hnm X.val v * (coeffD C₁ (n - r + t - v) - coeffA C₁ (n - r + t - v)) := by
          rw [polyMul_flip (coeffA C₁), polyMul_def, polyMul_def, ← Finset.sum_sub_distrib]
          have hterm :
              (∑ v ∈ Finset.range (n - r + t + 1),
                (coeffB hnm X.val v * coeffD C₂ (n - r + t - v) -
                  coeffB hnm X.val v * coeffA C₁ (n - r + t - v))) =
              ∑ v ∈ Finset.range (n - r + t + 1),
                coeffB hnm X.val v * (coeffD C₁ (n - r + t - v) - coeffA C₁ (n - r + t - v)) := by
            refine Finset.sum_congr rfl fun v hv ↦ ?_
            have hv_le : v ≤ n - r + t := Nat.lt_succ_iff.mp (Finset.mem_range.mp hv)
            rw [hD_le_t (n - r + t - v) (by omega)]
            ring
          rw [hterm, show n - r + t + 1 = (t + 1) + (n - r) by omega, Finset.sum_range_add]
          have htail :
              ∑ i ∈ Finset.range (n - r),
                coeffB hnm X.val (t + 1 + i) *
                  (coeffD C₁ (n - r + t - (t + 1 + i)) - coeffA C₁ (n - r + t - (t + 1 + i))) =
                0 := by
            refine Finset.sum_eq_zero fun i _ ↦ ?_
            have hlt : n - r + t - (t + 1 + i) ≤ n - r := by omega
            rw [hda₁_le _ hlt, sub_self, mul_zero]
          rw [htail, add_zero]
        have hBw_sub :
            polyMul (coeffB hnm C₁) (coeffD X.val) (n - r + t) -
              polyMul (coeffA X.val) (coeffB hnm C₁) (n - r + t) =
            ∑ v ∈ Finset.range (t + 1),
              coeffB hnm X.val v * (coeffD C₁ (n - r + t - v) - coeffA C₁ (n - r + t - v)) := by
          rw [polyMul_flip (coeffA X.val),
            polyMul_shifted_sum (coeffB hnm C₁) (coeffD X.val) (n - r) t
              (fun i hi ↦ (hvan₁ i hi).1),
            polyMul_shifted_sum (coeffB hnm C₁) (coeffA X.val) (n - r) t
              (fun i hi ↦ (hvan₁ i hi).1),
            ← Finset.sum_sub_distrib]
          have hexp :
              (∑ u ∈ Finset.range (t + 1),
                (coeffB hnm C₁ (n - r + u) * coeffD X.val (t - u) -
                  coeffB hnm C₁ (n - r + u) * coeffA X.val (t - u))) =
              ∑ u ∈ Finset.range (t + 1), ∑ p ∈ Finset.range (t - u + 1),
                coeffB hnm C₁ (n - r + u) *
                  (coeffD C₁ (n - r + (t - u) - p) - coeffA C₁ (n - r + (t - u) - p)) *
                  coeffC hnm X.val p := by
            refine Finset.sum_congr rfl fun u hu ↦ ?_
            have hu_le : u ≤ t := Nat.lt_succ_iff.mp (Finset.mem_range.mp hu)
            have hdiff := hwx_diff (t - u) (by omega)
            calc
              coeffB hnm C₁ (n - r + u) * coeffD X.val (t - u) -
                  coeffB hnm C₁ (n - r + u) * coeffA X.val (t - u) =
                coeffB hnm C₁ (n - r + u) * (coeffD X.val (t - u) - coeffA X.val (t - u)) := by
                ring
              _ = coeffB hnm C₁ (n - r + u) *
                  ∑ p ∈ Finset.range (t - u + 1),
                    (coeffD C₁ (n - r + (t - u) - p) - coeffA C₁ (n - r + (t - u) - p)) *
                      coeffC hnm X.val p := by rw [hdiff]
              _ = ∑ p ∈ Finset.range (t - u + 1),
                  coeffB hnm C₁ (n - r + u) *
                    (coeffD C₁ (n - r + (t - u) - p) - coeffA C₁ (n - r + (t - u) - p)) *
                    coeffC hnm X.val p := by
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun p _ ↦ by ring
          rw [hexp, sum_range_double_diag]
          refine Finset.sum_congr rfl fun v hv ↦ ?_
          have hv_le : v ≤ t := Nat.lt_succ_iff.mp (Finset.mem_range.mp hv)
          rw [hy_eq v (by omega), Finset.sum_mul]
          refine Finset.sum_congr rfl fun u hu ↦ ?_
          have hu_le : u ≤ v := Nat.lt_succ_iff.mp (Finset.mem_range.mp hu)
          have hidx : n - r + (t - u) - (v - u) = n - r + t - v := by omega
          rw [hidx]
          ring
        have hxB_eq :
            polyMul (coeffA X.val) (coeffB hnm C₂) (n - r + t) =
              polyMul (coeffA X.val) (coeffB hnm C₁) (n - r + t) := by
          linear_combination h12 - hyD_sub + hBw_sub
        refine (polyMul_unit_left_eq_iff hx₀ (n - r + t) fun j hj ↦ ?_).mp hxB_eq
        by_cases hj_lt : j < n - r
        · rw [(hvan₂ j hj_lt).1, (hvan₁ j hj_lt).1]
        · obtain ⟨u, rfl⟩ : ∃ u, j = n - r + u := ⟨j - (n - r), by omega⟩
          exact (ih u (by omega) (by omega)).1
      exact ⟨hB_step, hD_step⟩
  -- Assemble all four blocks `A, B, C, D`
  have hb_all : ∀ k < n, coeffB hnm C₂ k = coeffB hnm C₁ k := by
    intro k hk
    by_cases hlt : k < n - r
    · rw [(hvan₂ k hlt).1, (hvan₁ k hlt).1]
    · obtain ⟨t, rfl⟩ : ∃ t, k = n - r + t := ⟨k - (n - r), by omega⟩
      exact (hBD_gt t (by omega)).1
  have hd_all : ∀ k < n, coeffD C₂ k = coeffD C₁ k := by
    intro k hk
    by_cases hle : k ≤ n - r
    · exact hd_le k hle
    · obtain ⟨t, rfl⟩ : ∃ t, k = n - r + t := ⟨k - (n - r), by omega⟩
      exact (hBD_gt t (by omega)).2
  rw [hsfC₁, hsfC₂]
  exact shortFormMatrix_congr (fun k hk ↦ (ha_all k hk).symm) (fun k hk ↦ (hb_all k hk).symm)
    (fun k hk ↦ (hc₁_all k hk).trans (hc₂_all k hk).symm) (fun k hk ↦ (hd_all k hk).symm)

end UniquenessCaseI

/-! ### 4. Uniqueness of parameters in `B'_{m,n,r}` (Case II) -/

section UniquenessCaseII

/-- **Uniqueness for the second canonical form `B'_{m,n,r}`** (`main.tex:309-343`):
if `(J_m ⊕ J_n, B'_{m,n,r}(a₁, c₁, d₁))` and `(J_m ⊕ J_n, B'_{m,n,r'}(a₂, c₂, d₂))` are
simultaneously similar (`0 < n < m`), then `B'_{m,n,r}(a₁, c₁, d₁) = B'_{m,n,r'}(a₂, c₂, d₂)`. -/
theorem eq_of_areSimilarPairs_canonicalFormB' {m n r r' : ℕ} {K : Type*} [Field K]
    (hn : 0 < n) (hmn : n < m) (hr1 : 1 ≤ r) (hrn : r ≤ n) (hr'1 : 1 ≤ r') (hr'n : r' ≤ n)
    (a₁ c₁ d₁ a₂ c₂ d₂ : ℕ → K)
    (hsim : AreSimilarPairs (twoJordanBlock m n K)
      (canonicalFormB' (m := m) (n := n) r a₁ c₁ d₁)
      (twoJordanBlock m n K)
      (canonicalFormB' (m := m) (n := n) r' a₂ c₂ d₂)) :
    canonicalFormB' (m := m) (n := n) r a₁ c₁ d₁ =
      canonicalFormB' (m := m) (n := n) r' a₂ c₂ d₂ := by
  have hnm : n ≤ m := Nat.le_of_lt hmn
  have hm : 0 < m := lt_trans hn hmn
  obtain ⟨X, hXA, hXB⟩ := hsim
  have hX_mem : X ∈ stabilizerSubgroup (twoJordanBlock m n K) := hXA
  set C₁ := canonicalFormB' (m := m) (n := n) r a₁ c₁ d₁
  set C₂ := canonicalFormB' (m := m) (n := n) r' a₂ c₂ d₂
  have hC₁ := canonicalFormB'_mem_nilpotentCommutator (r := r) hn hmn a₁ c₁ d₁
  have hC₂ := canonicalFormB'_mem_nilpotentCommutator (r := r') hn hmn a₂ c₂ d₂
  have hrank := canonicalRank_conj_eq hmn hC₁ hX_mem
  rw [hXB, canonicalRank_canonicalFormB' hn hmn hr1 hrn a₁ c₁ d₁,
    canonicalRank_canonicalFormB' hn hmn hr'1 hr'n a₂ c₂ d₂] at hrank
  subst r'
  obtain ⟨hcommC₁, _, _⟩ := (mem_nilpotentCommutator_twoJordanBlock_iff hn hmn C₁).mp hC₁
  obtain ⟨hcommC₂, _, _⟩ := (mem_nilpotentCommutator_twoJordanBlock_iff hn hmn C₂).mp hC₂
  have hvan₁ : ∀ i < n - r, coeffB hnm C₁ i = 0 ∧ coeffC hnm C₁ i = 0 := by
    intro i hi
    rw [show C₁ = canonicalFormB' (m := m) (n := n) r a₁ c₁ d₁ from rfl, canonicalFormB'_def,
      coeffB_shortFormMatrix hnm _ _ _ _ (by omega),
      coeffC_shortFormMatrix hnm _ _ _ _ (by omega)]
    simp [Nat.ne_of_lt hi, Nat.le_of_lt hi]
  have hvan₂ : ∀ i < n - r, coeffB hnm C₂ i = 0 ∧ coeffC hnm C₂ i = 0 := by
    intro i hi
    rw [show C₂ = canonicalFormB' (m := m) (n := n) r a₂ c₂ d₂ from rfl, canonicalFormB'_def,
      coeffB_shortFormMatrix hnm _ _ _ _ (by omega),
      coeffC_shortFormMatrix hnm _ _ _ _ (by omega)]
    simp [Nat.ne_of_lt hi, Nat.le_of_lt hi]
  have had₁ : ∀ i : ℕ, 1 ≤ i → i ≤ n - r → coeffD C₁ i = coeffA C₁ i := by
    intro i hi1 hir
    rw [show C₁ = canonicalFormB' (m := m) (n := n) r a₁ c₁ d₁ from rfl, canonicalFormB'_def,
      coeffD_shortFormMatrix _ _ _ _ (by omega), coeffA_shortFormMatrix _ _ _ _ (by omega)]
    have hi0 : i ≠ 0 := by omega
    have him : i < m - r := by omega
    simp [hi0, hir, him]
  obtain ⟨hx₀, hw₀, _, _, hb_lead, _⟩ :=
    stabilizerSubgroup_conj_leading_coeffs hn hmn hr1 hrn hC₁ hvan₁ had₁ hX_mem
  rw [hXB] at hb_lead
  have hb₁_all : ∀ k < n, coeffB hnm C₁ k = if k = n - r then 1 else 0 := by
    intro k hk
    rw [show C₁ = canonicalFormB' (m := m) (n := n) r a₁ c₁ d₁ from rfl, canonicalFormB'_def,
      coeffB_shortFormMatrix hnm _ _ _ _ hk]
  have hb₂_all : ∀ k < n, coeffB hnm C₂ k = if k = n - r then 1 else 0 := by
    intro k hk
    rw [show C₂ = canonicalFormB' (m := m) (n := n) r a₂ c₂ d₂ from rfl, canonicalFormB'_def,
      coeffB_shortFormMatrix hnm _ _ _ _ hk]
  have hc₁_le : ∀ k ≤ n - r, coeffC hnm C₁ k = 0 := by
    intro k hk
    rw [show C₁ = canonicalFormB' (m := m) (n := n) r a₁ c₁ d₁ from rfl, canonicalFormB'_def,
      coeffC_shortFormMatrix hnm _ _ _ _ (by omega)]
    simp [hk]
  have hc₂_le : ∀ k ≤ n - r, coeffC hnm C₂ k = 0 := by
    intro k hk
    rw [show C₂ = canonicalFormB' (m := m) (n := n) r a₂ c₂ d₂ from rfl, canonicalFormB'_def,
      coeffC_shortFormMatrix hnm _ _ _ _ (by omega)]
    simp [hk]
  have hwx₀ : coeffD X.val 0 = coeffA X.val 0 := by
    have hb1 := hb₁_all (n - r) (by omega)
    have hb2 := hb₂_all (n - r) (by omega)
    simp only [↓reduceIte] at hb1 hb2
    rw [hb1, hb2, one_mul] at hb_lead
    calc
      coeffD X.val 0 = (coeffD X.val 0 * (coeffA X.val 0)⁻¹) * coeffA X.val 0 := by
        rw [mul_assoc, inv_mul_cancel₀ hx₀, mul_one]
      _ = 1 * coeffA X.val 0 := by rw [← hb_lead]
      _ = coeffA X.val 0 := one_mul _
  have ha_lt : ∀ k < m - r, coeffA C₂ k = coeffA C₁ k :=
    coeffA_eq_below_sub_of_conj hmn hrn hX_mem hcommC₁ hcommC₂ hXB hx₀
      (fun i hi ↦ (hvan₁ i hi).1) (fun i hi ↦ (hvan₂ i hi).2)
  have ha₁_ge : ∀ k, m - r ≤ k → k < m → coeffA C₁ k = 0 := by
    intro k hge hk
    rw [show C₁ = canonicalFormB' (m := m) (n := n) r a₁ c₁ d₁ from rfl, canonicalFormB'_def,
      coeffA_shortFormMatrix _ _ _ _ hk]
    have hk0 : k ≠ 0 := by omega
    have hlt : ¬ k < m - r := by omega
    simp [hk0, hlt]
  have ha₂_ge : ∀ k, m - r ≤ k → k < m → coeffA C₂ k = 0 := by
    intro k hge hk
    rw [show C₂ = canonicalFormB' (m := m) (n := n) r a₂ c₂ d₂ from rfl, canonicalFormB'_def,
      coeffA_shortFormMatrix _ _ _ _ hk]
    have hk0 : k ≠ 0 := by omega
    have hlt : ¬ k < m - r := by omega
    simp [hk0, hlt]
  have ha_all : ∀ k < m, coeffA C₂ k = coeffA C₁ k := by
    intro k hk
    by_cases hlt : k < m - r
    · exact ha_lt k hlt
    · rw [ha₂_ge k (by omega) hk, ha₁_ge k (by omega) hk]
  have hd_le : ∀ k ≤ n - r, coeffD C₂ k = coeffD C₁ k := by
    intro k hk
    rw [show C₁ = canonicalFormB' (m := m) (n := n) r a₁ c₁ d₁ from rfl,
      show C₂ = canonicalFormB' (m := m) (n := n) r a₂ c₂ d₂ from rfl,
      canonicalFormB'_def, canonicalFormB'_def,
      coeffD_shortFormMatrix _ _ _ _ (by omega), coeffD_shortFormMatrix _ _ _ _ (by omega)]
    by_cases hk0 : k = 0
    · simp [hk0]
    · simp only [hk0, hk, ↓reduceIte]
      have h1 : coeffA C₁ k = a₁ k := by
        rw [show C₁ = canonicalFormB' (m := m) (n := n) r a₁ c₁ d₁ from rfl, canonicalFormB'_def,
          coeffA_shortFormMatrix _ _ _ _ (by omega)]
        have hkm : k < m - r := by omega
        simp [hk0, hkm]
      have h2 : coeffA C₂ k = a₂ k := by
        rw [show C₂ = canonicalFormB' (m := m) (n := n) r a₂ c₂ d₂ from rfl, canonicalFormB'_def,
          coeffA_shortFormMatrix _ _ _ _ (by omega)]
        have hkm : k < m - r := by omega
        simp [hk0, hkm]
      rw [← h1, ← h2]
      exact ha_lt k (by omega)
  have hda₁_le : ∀ k ≤ n - r, coeffD C₁ k = coeffA C₁ k := by
    intro k hk
    by_cases hk0 : k = 0
    · subst hk0
      rw [show C₁ = canonicalFormB' (m := m) (n := n) r a₁ c₁ d₁ from rfl, canonicalFormB'_def,
        coeffD_shortFormMatrix _ _ _ _ hn, coeffA_shortFormMatrix _ _ _ _ hm]
      simp
    · exact had₁ k (Nat.one_le_iff_ne_zero.mpr hk0) hk
  have hsfX := (commute_twoJordanBlock_iff hnm X.val).mp (commute_of_mem_stabilizerSubgroup hX_mem)
  have hsfC₁ := (commute_twoJordanBlock_iff hnm C₁).mp hcommC₁
  have hsfC₂ := (commute_twoJordanBlock_iff hnm C₂).mp hcommC₂
  have hmul : X.val * C₂ = C₁ * X.val := by
    calc
      X.val * C₂ = X.val * (X.inv * C₁ * X.val) := by rw [hXB]
      _ = (X.val * X.inv) * C₁ * X.val := by simp only [mul_assoc]
      _ = C₁ * X.val := by simp
  rw [hsfX, hsfC₁, hsfC₂, shortFormMatrix_mul hnm, shortFormMatrix_mul hnm] at hmul
  -- Relation `z v = ∑ u ∈ range (v + 1), C₂ (n - r + u) * y (v - u)` for `v < r`
  have hz_eq : ∀ v < r,
      coeffC hnm X.val v =
        ∑ u ∈ Finset.range (v + 1), coeffC hnm C₂ (n - r + u) * coeffB hnm X.val (v - u) := by
    intro v hv
    have hk : m - r + v < m := by omega
    have h11 := congrArg (fun M ↦ coeffA M (m - r + v)) hmul
    rw [coeffA_shortFormMatrix _ _ _ _ hk, coeffA_shortFormMatrix _ _ _ _ hk] at h11
    have hA_cancel :
        polyMul (coeffA X.val) (coeffA C₂) (m - r + v) =
          polyMul (coeffA C₁) (coeffA X.val) (m - r + v) := by
      rw [polyMul_flip (coeffA C₁)]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hi_le : i ≤ m - r + v := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      rw [ha_all (m - r + v - i) (by omega)]
    have hsh_lhs :
        polyShift (m - n) (polyMul (coeffB hnm X.val) (coeffC hnm C₂)) (m - r + v) =
          ∑ u ∈ Finset.range (v + 1),
            coeffC hnm C₂ (n - r + u) * coeffB hnm X.val (v - u) := by
      rw [polyShift_apply]
      have hsk : m - n ≤ m - r + v := by omega
      simp only [hsk, ↓reduceIte]
      have hsub_eq : m - r + v - (m - n) = n - r + v := by omega
      rw [hsub_eq, polyMul_flip (coeffB hnm X.val)]
      exact polyMul_shifted_sum (coeffC hnm C₂) (coeffB hnm X.val) (n - r) v
        (fun i hi ↦ (hvan₂ i hi).2)
    have hsh_rhs :
        polyShift (m - n) (polyMul (coeffB hnm C₁) (coeffC hnm X.val)) (m - r + v) =
          coeffC hnm X.val v := by
      rw [polyShift_apply]
      have hsk : m - n ≤ m - r + v := by omega
      simp only [hsk, ↓reduceIte]
      have hsub_eq : m - r + v - (m - n) = n - r + v := by omega
      rw [hsub_eq, polyMul_def, Finset.sum_eq_single (n - r)]
      · have hsub : n - r + v - (n - r) = v := by omega
        rw [hsub, hb₁_all (n - r) (by omega)]
        simp
      · intro i hi hne
        have hi_le : i ≤ n - r + v := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        rw [hb₁_all i (by omega)]
        simp [hne]
      · intro hmem
        exact False.elim (hmem (Finset.mem_range.mpr (by omega)))
    rw [hA_cancel, hsh_lhs, hsh_rhs] at h11
    linear_combination -h11
  -- Simultaneous strong induction on `t < r` for `C₂ (n - r + t)` and `D₂ (n - r + t)`
  have hCD_gt : ∀ t < r,
      coeffC hnm C₂ (n - r + t) = coeffC hnm C₁ (n - r + t) ∧
        coeffD C₂ (n - r + t) = coeffD C₁ (n - r + t) := by
    intro t ht
    induction t using Nat.strong_induction_on with
    | ind t ih =>
      have hk : n - r + t < n := by omega
      -- Step 1: prove `D₂ (n - r + t) = D₁ (n - r + t)` from `(22)` at `n - r + t`
      have hD_step : coeffD C₂ (n - r + t) = coeffD C₁ (n - r + t) := by
        have h22 := congrArg (fun M ↦ coeffD M (n - r + t)) hmul
        rw [coeffD_shortFormMatrix _ _ _ _ hk, coeffD_shortFormMatrix _ _ _ _ hk] at h22
        have hsh_eq :
            polyShift (m - n) (polyMul (coeffC hnm X.val) (coeffB hnm C₂)) (n - r + t) =
              polyShift (m - n) (polyMul (coeffC hnm C₁) (coeffB hnm X.val)) (n - r + t) := by
          rw [polyShift_apply, polyShift_apply]
          split_ifs with hsk
          · by_cases hlt_nr : n - r + t - (m - n) < n - r
            · rw [polyMul_eq_zero_of_right_vanish
                (fun j hj ↦ (hvan₂ j (by omega)).1) (Nat.lt_succ_self _),
                polyMul_eq_zero_of_left_vanish
                (fun j hj ↦ (hvan₁ j (by omega)).2) (Nat.lt_succ_self _)]
            · obtain ⟨v, hv_eq⟩ : ∃ v, n - r + t - (m - n) = n - r + v :=
                ⟨n - r + t - (m - n) - (n - r), by omega⟩
              have hv_lt : v < t := by omega
              rw [hv_eq, polyMul_flip (coeffC hnm X.val),
                polyMul_shifted_sum (coeffB hnm C₂) (coeffC hnm X.val) (n - r) v
                  (fun i hi ↦ (hvan₂ i hi).1),
                polyMul_shifted_sum (coeffC hnm C₁) (coeffB hnm X.val) (n - r) v
                  (fun i hi ↦ (hvan₁ i hi).2)]
              have hb₂_term :
                  (∑ u ∈ Finset.range (v + 1),
                    coeffB hnm C₂ (n - r + u) * coeffC hnm X.val (v - u)) =
                  coeffC hnm X.val v := by
                rw [Finset.sum_eq_single 0]
                · rw [Nat.add_zero, Nat.sub_zero, hb₂_all (n - r) (by omega)]
                  simp
                · intro u hu hu0
                  have hu_le : u ≤ v := Nat.lt_succ_iff.mp (Finset.mem_range.mp hu)
                  rw [hb₂_all (n - r + u) (by omega)]
                  simp [hu0]
                · intro hmem
                  exact False.elim (hmem (Finset.mem_range.mpr (Nat.zero_lt_succ v)))
              rw [hb₂_term, hz_eq v (by omega)]
              refine Finset.sum_congr rfl fun u hu ↦ ?_
              have hu_le : u ≤ v := Nat.lt_succ_iff.mp (Finset.mem_range.mp hu)
              rw [(ih u (lt_of_le_of_lt hu_le hv_lt) (lt_trans (lt_of_le_of_lt hu_le hv_lt) ht)).1]
          · rfl
        rw [hsh_eq, polyMul_flip (coeffD C₁)] at h22
        have hwd_eq :
            polyMul (coeffD X.val) (coeffD C₂) (n - r + t) =
              polyMul (coeffD X.val) (coeffD C₁) (n - r + t) := by
          linear_combination h22
        refine (polyMul_unit_left_eq_iff hw₀ (n - r + t) fun j hj ↦ ?_).mp hwd_eq
        by_cases hj_le : j ≤ n - r
        · exact hd_le j hj_le
        · obtain ⟨u, rfl⟩ : ∃ u, j = n - r + u := ⟨j - (n - r), by omega⟩
          exact (ih u (by omega) (by omega)).2
      -- Step 2: prove `C₂ (n - r + t) = C₁ (n - r + t)` from `(21)` at `n - r + t`
      have hC_step : coeffC hnm C₂ (n - r + t) = coeffC hnm C₁ (n - r + t) := by
        have h21 := congrArg (fun M ↦ coeffC hnm M (n - r + t)) hmul
        rw [coeffC_shortFormMatrix hnm _ _ _ _ hk, coeffC_shortFormMatrix hnm _ _ _ _ hk] at h21
        have hD_le_t : ∀ j ≤ n - r + t, coeffD C₂ j = coeffD C₁ j := by
          intro j hj
          by_cases hj_le : j ≤ n - r
          · exact hd_le j hj_le
          · by_cases hjt : j = n - r + t
            · subst hjt; exact hD_step
            · obtain ⟨u, rfl⟩ : ∃ u, j = n - r + u := ⟨j - (n - r), by omega⟩
              exact (ih u (by omega) (by omega)).2
        -- From `(12)` at `n - r + q` (`q ≤ t`), express `w q - x q` in terms of `y`
        have hwx_diff : ∀ q ≤ t,
            coeffD X.val q - coeffA X.val q =
              ∑ p ∈ Finset.range (q + 1),
                (coeffD C₁ (n - r + q - p) - coeffA C₁ (n - r + q - p)) *
                  coeffB hnm X.val p := by
          intro q hq
          have hkq : n - r + q < n := by omega
          have h12 := congrArg (fun M ↦ coeffB hnm M (n - r + q)) hmul
          rw [coeffB_shortFormMatrix hnm _ _ _ _ hkq,
            coeffB_shortFormMatrix hnm _ _ _ _ hkq] at h12
          have hxb₂ : polyMul (coeffA X.val) (coeffB hnm C₂) (n - r + q) = coeffA X.val q := by
            rw [polyMul_def, Finset.sum_eq_single q]
            · have hnr : n - r + q - q = n - r := by omega
              rw [hnr, hb₂_all (n - r) (by omega)]
              simp
            · intro i hi hne
              have hi_le : i ≤ n - r + q := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
              have hsub_ne : n - r + q - i ≠ n - r := by omega
              rw [hb₂_all (n - r + q - i) (by omega)]
              simp [hsub_ne]
            · intro hmem
              exact False.elim (hmem (Finset.mem_range.mpr (by omega)))
          have hb₁w : polyMul (coeffB hnm C₁) (coeffD X.val) (n - r + q) = coeffD X.val q := by
            rw [polyMul_def, Finset.sum_eq_single (n - r)]
            · have hsub : n - r + q - (n - r) = q := by omega
              rw [hsub, hb₁_all (n - r) (by omega)]
              simp
            · intro i hi hne
              have hi_le : i ≤ n - r + q := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
              rw [hb₁_all i (by omega)]
              simp [hne]
            · intro hmem
              exact False.elim (hmem (Finset.mem_range.mpr (by omega)))
          have hdiff_full :
              coeffD X.val q - coeffA X.val q =
                ∑ p ∈ Finset.range (n - r + q + 1),
                  (coeffD C₁ (n - r + q - p) - coeffA C₁ (n - r + q - p)) *
                    coeffB hnm X.val p := by
            have hdiff0 :
                coeffD X.val q - coeffA X.val q =
                  (∑ p ∈ Finset.range (n - r + q + 1),
                    coeffB hnm X.val p * coeffD C₂ (n - r + q - p)) -
                    ∑ p ∈ Finset.range (n - r + q + 1),
                      coeffB hnm X.val p * coeffA C₁ (n - r + q - p) := by
              rw [hxb₂, hb₁w, polyMul_flip (coeffA C₁), polyMul_def, polyMul_def] at h12
              linear_combination -h12
            rw [hdiff0, ← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun p hp ↦ ?_
            have hp_le : p ≤ n - r + q := Nat.lt_succ_iff.mp (Finset.mem_range.mp hp)
            rw [hD_le_t (n - r + q - p) (by omega)]
            ring
          rw [hdiff_full, show n - r + q + 1 = (q + 1) + (n - r) by omega, Finset.sum_range_add]
          have htail :
              ∑ i ∈ Finset.range (n - r),
                (coeffD C₁ (n - r + q - (q + 1 + i)) - coeffA C₁ (n - r + q - (q + 1 + i))) *
                  coeffB hnm X.val (q + 1 + i) = 0 := by
            refine Finset.sum_eq_zero fun i _ ↦ ?_
            have hlt : n - r + q - (q + 1 + i) ≤ n - r := by omega
            rw [hda₁_le _ hlt, sub_self, zero_mul]
          rw [htail, add_zero]
        cases t with
        | zero =>
          rw [Nat.add_zero, hc₂_le (n - r) (le_refl _), hc₁_le (n - r) (le_refl _)]
        | succ d =>
          have hzD_sub :
              polyMul (coeffD C₁) (coeffC hnm X.val) (n - r + (d + 1)) -
                polyMul (coeffC hnm X.val) (coeffA C₂) (n - r + (d + 1)) =
              ∑ v ∈ Finset.range (d + 1),
                coeffC hnm X.val v *
                  (coeffD C₁ (n - r + (d + 1) - v) - coeffA C₁ (n - r + (d + 1) - v)) := by
            rw [polyMul_flip (coeffD C₁), polyMul_def, polyMul_def, ← Finset.sum_sub_distrib]
            have hterm :
                (∑ v ∈ Finset.range (n - r + (d + 1) + 1),
                  (coeffC hnm X.val v * coeffD C₁ (n - r + (d + 1) - v) -
                    coeffC hnm X.val v * coeffA C₂ (n - r + (d + 1) - v))) =
                ∑ v ∈ Finset.range (n - r + (d + 1) + 1),
                  coeffC hnm X.val v *
                    (coeffD C₁ (n - r + (d + 1) - v) - coeffA C₁ (n - r + (d + 1) - v)) := by
              refine Finset.sum_congr rfl fun v hv ↦ ?_
              have hv_le : v ≤ n - r + (d + 1) := Nat.lt_succ_iff.mp (Finset.mem_range.mp hv)
              rw [ha_all (n - r + (d + 1) - v) (by omega)]
              ring
            rw [hterm, show n - r + (d + 1) + 1 = (d + 1) + (n - r + 1) by omega,
              Finset.sum_range_add]
            have htail :
                ∑ i ∈ Finset.range (n - r + 1),
                  coeffC hnm X.val (d + 1 + i) *
                    (coeffD C₁ (n - r + (d + 1) - (d + 1 + i)) -
                      coeffA C₁ (n - r + (d + 1) - (d + 1 + i))) = 0 := by
              refine Finset.sum_eq_zero fun i _ ↦ ?_
              have hlt : n - r + (d + 1) - (d + 1 + i) ≤ n - r := by omega
              rw [hda₁_le _ hlt, sub_self, mul_zero]
            rw [htail, add_zero]
          have hCw_sub :
              polyMul (coeffC hnm C₂) (coeffD X.val) (n - r + (d + 1)) -
                polyMul (coeffC hnm C₁) (coeffA X.val) (n - r + (d + 1)) =
              coeffD X.val 0 *
                (coeffC hnm C₂ (n - r + (d + 1)) - coeffC hnm C₁ (n - r + (d + 1))) +
              ∑ v ∈ Finset.range (d + 1),
                coeffC hnm X.val v *
                  (coeffD C₁ (n - r + (d + 1) - v) - coeffA C₁ (n - r + (d + 1) - v)) := by
            rw [polyMul_shifted_sum (coeffC hnm C₂) (coeffD X.val) (n - r) (d + 1)
                (fun i hi ↦ (hvan₂ i hi).2),
              polyMul_shifted_sum (coeffC hnm C₁) (coeffA X.val) (n - r) (d + 1)
                (fun i hi ↦ (hvan₁ i hi).2),
              ← Finset.sum_sub_distrib, Finset.sum_range_succ]
            have hlast :
                coeffC hnm C₂ (n - r + (d + 1)) * coeffD X.val (d + 1 - (d + 1)) -
                  coeffC hnm C₁ (n - r + (d + 1)) * coeffA X.val (d + 1 - (d + 1)) =
                coeffD X.val 0 *
                  (coeffC hnm C₂ (n - r + (d + 1)) - coeffC hnm C₁ (n - r + (d + 1))) := by
              rw [Nat.sub_self, hwx₀]
              ring
            rw [hlast, add_comm]
            congr 1
            have hzero_term :
                (∑ u ∈ Finset.range (d + 1),
                  (coeffC hnm C₂ (n - r + u) * coeffD X.val (d + 1 - u) -
                    coeffC hnm C₁ (n - r + u) * coeffA X.val (d + 1 - u))) =
                ∑ u ∈ Finset.range (d + 1), ∑ p ∈ Finset.range (d - u + 1),
                  coeffC hnm C₂ (n - r + u) *
                    (coeffD C₁ (n - r + (d + 1 - u) - p) - coeffA C₁ (n - r + (d + 1 - u) - p)) *
                    coeffB hnm X.val p := by
              refine Finset.sum_congr rfl fun u hu ↦ ?_
              have hu_lt : u < d + 1 := Finset.mem_range.mp hu
              by_cases hu0 : u = 0
              · subst hu0
                rw [Nat.add_zero, hc₂_le (n - r) (le_refl _), hc₁_le (n - r) (le_refl _)]
                simp
              · have hc_eq : coeffC hnm C₂ (n - r + u) = coeffC hnm C₁ (n - r + u) :=
                  (ih u hu_lt (by omega)).1
                have hdiff := hwx_diff (d + 1 - u) (by omega)
                have hidx_eq : d + 1 - u = (d - u) + 1 := by omega
                rw [hc_eq]
                calc
                  coeffC hnm C₁ (n - r + u) * coeffD X.val (d + 1 - u) -
                      coeffC hnm C₁ (n - r + u) * coeffA X.val (d + 1 - u) =
                    coeffC hnm C₁ (n - r + u) *
                      (coeffD X.val (d + 1 - u) - coeffA X.val (d + 1 - u)) := by ring
                  _ = coeffC hnm C₁ (n - r + u) *
                      ∑ p ∈ Finset.range (d - u + 1 + 1),
                        (coeffD C₁ (n - r + (d + 1 - u) - p) -
                          coeffA C₁ (n - r + (d + 1 - u) - p)) *
                          coeffB hnm X.val p := by rw [hdiff, hidx_eq]
                  _ = ∑ p ∈ Finset.range (d - u + 1 + 1),
                      coeffC hnm C₁ (n - r + u) *
                        (coeffD C₁ (n - r + (d + 1 - u) - p) -
                          coeffA C₁ (n - r + (d + 1 - u) - p)) *
                        coeffB hnm X.val p := by
                    rw [Finset.mul_sum]
                    refine Finset.sum_congr rfl fun p _ ↦ by ring
                  _ = ∑ p ∈ Finset.range (d - u + 1),
                      coeffC hnm C₁ (n - r + u) *
                        (coeffD C₁ (n - r + (d + 1 - u) - p) -
                          coeffA C₁ (n - r + (d + 1 - u) - p)) *
                        coeffB hnm X.val p := by
                    rw [Finset.sum_range_succ]
                    have hzero_end :
                        n - r + (d + 1 - u) - (d - u + 1) ≤ n - r := by omega
                    rw [hda₁_le _ hzero_end, sub_self, mul_zero, zero_mul, add_zero]
            rw [hzero_term, sum_range_double_diag]
            refine Finset.sum_congr rfl fun v hv ↦ ?_
            have hv_le : v ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hv)
            rw [hz_eq v (by omega), Finset.sum_mul]
            refine Finset.sum_congr rfl fun u hu ↦ ?_
            have hu_le : u ≤ v := Nat.lt_succ_iff.mp (Finset.mem_range.mp hu)
            have hidx : n - r + (d + 1 - u) - (v - u) = n - r + (d + 1) - v := by omega
            rw [hidx]
            ring
          rw [polyMul_flip (coeffC hnm C₂)] at hCw_sub
          have hwC_mul :
              coeffD X.val 0 *
                (coeffC hnm C₂ (n - r + (d + 1)) - coeffC hnm C₁ (n - r + (d + 1))) = 0 := by
            linear_combination -hCw_sub + hzD_sub + h21
          exact sub_eq_zero.mp ((mul_eq_zero.mp hwC_mul).resolve_left hw₀)
      exact ⟨hC_step, hD_step⟩
  -- Assemble all four blocks `A, B, C, D`
  have hc_all : ∀ k < n, coeffC hnm C₂ k = coeffC hnm C₁ k := by
    intro k hk
    by_cases hle : k ≤ n - r
    · rw [hc₂_le k hle, hc₁_le k hle]
    · obtain ⟨t, rfl⟩ : ∃ t, k = n - r + t := ⟨k - (n - r), by omega⟩
      exact (hCD_gt t (by omega)).1
  have hd_all : ∀ k < n, coeffD C₂ k = coeffD C₁ k := by
    intro k hk
    by_cases hle : k ≤ n - r
    · exact hd_le k hle
    · obtain ⟨t, rfl⟩ : ∃ t, k = n - r + t := ⟨k - (n - r), by omega⟩
      exact (hCD_gt t (by omega)).2
  rw [hsfC₁, hsfC₂]
  exact shortFormMatrix_congr (fun k hk ↦ (ha_all k hk).symm)
    (fun k hk ↦ (hb₁_all k hk).trans (hb₂_all k hk).symm)
    (fun k hk ↦ (hc_all k hk).symm) (fun k hk ↦ (hd_all k hk).symm)

end UniquenessCaseII

/-! ### 5. Full Theorem 3.1: Existence and uniqueness -/

section Theorem3_1_Full

/-- **Uniqueness of canonical form pairs `(J_m ⊕ J_n, C)`** (`main.tex:309-343`):
if two canonical form pairs `(J_m ⊕ J_n, C₁)` and `(J_m ⊕ J_n, C₂)` (`0 < n < m`) are
simultaneously similar, then `C₁ = C₂`. -/
theorem unique_of_areSimilarPairs_canonicalFormPair {m n : ℕ} {K : Type*} [Field K]
    (hn : 0 < n) (hmn : n < m) {C₁ C₂ : Matrix (Fin (m + n)) (Fin (m + n)) K}
    (hcan₁ : IsCanonicalFormPair (twoJordanBlock m n K) C₁)
    (hcan₂ : IsCanonicalFormPair (twoJordanBlock m n K) C₂)
    (hsim : AreSimilarPairs (twoJordanBlock m n K) C₁ (twoJordanBlock m n K) C₂) :
    C₁ = C₂ := by
  rcases hcan₁.2 with ⟨r, hr1, hrn, a₁, b₁, d₁, rfl⟩ | ⟨r, hr1, hrn, a₁, c₁, d₁, rfl⟩ <;>
    rcases hcan₂.2 with ⟨r', hr'1, hr'n, a₂, b₂, d₂, rfl⟩ | ⟨r', hr'1, hr'n, a₂, c₂, d₂, rfl⟩
  · exact eq_of_areSimilarPairs_canonicalFormB hn hmn hr1 hrn hr'1 hr'n a₁ b₁ d₁ a₂ b₂ d₂ hsim
  · exact False.elim
      (not_areSimilarPairs_canonicalFormB_canonicalFormB'
        hn hmn hr1 hrn hr'1 hr'n a₁ b₁ d₁ a₂ c₂ d₂ hsim)
  · exact False.elim
      (not_areSimilarPairs_canonicalFormB_canonicalFormB'
        hn hmn hr'1 hr'n hr1 hrn a₂ b₂ d₂ a₁ c₁ d₁ hsim.symm)
  · exact eq_of_areSimilarPairs_canonicalFormB' hn hmn hr1 hrn hr'1 hr'n a₁ c₁ d₁ a₂ c₂ d₂ hsim

/-- **Theorem 3.1 (`main.tex:309-343`, Hua, `arXiv:2305.00176v1`).**
Let `0 < n < m` and let `(A, B)` be an indecomposable pair of commuting nilpotent matrices of
order `(m + n) × (m + n)` over a field `K` such that `A` is similar to `J_m ⊕ J_n`. Then there
exists a **unique** matrix `C` such that `(J_m ⊕ J_n, C)` is a canonical pair (`C = B_{m,n,r}`
or `C = B'_{m,n,r}` for some `1 ≤ r ≤ n`) and `(A, B)` is simultaneously similar to
`(J_m ⊕ J_n, C)`. -/
theorem existsUnique_similar_canonicalFormPair {m n : ℕ} {K : Type*} [Field K]
    (hn : 0 < n) (hmn : n < m) {A B : Matrix (Fin (m + n)) (Fin (m + n)) K}
    (hpair : IsCommutingNilpotentPair A B)
    (hind : IsIndecomposablePair A B)
    (hA : A.IsSimilar (twoJordanBlock m n K)) :
    ∃! C : Matrix (Fin (m + n)) (Fin (m + n)) K,
      IsCanonicalFormPair (twoJordanBlock m n K) C ∧
      AreSimilarPairs A B (twoJordanBlock m n K) C := by
  obtain ⟨C, hcan, hsim⟩ := exists_similar_canonicalFormPair hn hmn hpair hind hA
  refine ⟨C, ⟨hcan, hsim⟩, fun C' ⟨hcan', hsim'⟩ ↦ ?_⟩
  exact (unique_of_areSimilarPairs_canonicalFormPair hn hmn hcan hcan' (hsim.symm.trans hsim')).symm

end Theorem3_1_Full

end Papers.arxiv_2305_00176
