/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergii Favorov, "Generalized Fourier
   quasicrystals and almost periodic sets", arXiv:2308.07585v1,
   https://arxiv.org/abs/2308.07585. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2308_07585.Defs

/-!
# Local Counting Bounds and Asymptotic Density of Almost Periodic Multisets

Formalization of the local counting bounds and uniform asymptotic density for Krein–Levin almost
periodic multisets `A = {a_n}_{n ∈ ℤ} ⊂ ℝ` from Section 2 of S. Yu. Favorov, *"Generalized
Fourier quasicrystals and almost periodic sets"* (`arXiv:2308.07585v1`):

1. **Uniform local counting bounds**:
   every closed unit interval `[x, x + 1]` contains at most `k₁` points of `A` (with multiplicity),
   and every half-open interval `[x, x + h)` (`h ≥ 0`) contains at most `k₁ * (h + 1)` points.
   In particular, `A` is relatively dense in `ℝ` and `#(A ∩ [u, v]) = O(v - u + 1)`.
2. **Translation and subdivision stability**:
   there exists `k₂ : ℕ` such that `|# (A ∩ [x₁, x₁ + h)) - # (A ∩ [x₂, x₂ + h))| ≤ k₂` for all
   `x₁, x₂, h ∈ ℝ`, and `|# (A ∩ [x, x + h)) - (1 / M) # (A ∩ [x, x + M h))| ≤ k₂` for
   all `x ∈ ℝ`, `h > 0`, and `M ≥ 1`.
3. **Uniform asymptotic density**:
   there exists a unique strictly positive real number `d = multisetDensity a > 0` such that
   `# (A ∩ [x, x + h)) / h → d` as `h → ∞` uniformly in `x ∈ ℝ`.

## Main declarations

* `Papers.arxiv_2308_07585.IsAlmostPeriodicMultiset.exists_unit_bound`,
  `Papers.arxiv_2308_07585.IsAlmostPeriodicMultiset.exists_interval_bound`,
  `Papers.arxiv_2308_07585.IsAlmostPeriodicMultiset.multisetCount_Icc_le`,
  `Papers.arxiv_2308_07585.IsAlmostPeriodicMultiset.exists_Ico_one_le`,
  `Papers.arxiv_2308_07585.IsAlmostPeriodicMultiset.isRelativelyDense_range`.
* `Papers.arxiv_2308_07585.IsAlmostPeriodicMultiset.exists_shift_diff_bound`,
  `Papers.arxiv_2308_07585.IsAlmostPeriodicMultiset.exists_subdivision_bound`.
* `Papers.arxiv_2308_07585.IsAlmostPeriodicMultiset.exists_density`,
  `Papers.arxiv_2308_07585.multisetDensity`,
  `Papers.arxiv_2308_07585.multisetDensity_pos`,
  `Papers.arxiv_2308_07585.multisetDensity_spec`,
  `Papers.arxiv_2308_07585.multisetDensity_unique`,
  `Papers.arxiv_2308_07585.multisetDensity_comp_perm`,
  `Papers.arxiv_2308_07585.multisetDensity_const_mul`,
  `Papers.arxiv_2308_07585.IsAlmostPeriodicMultiset.exists_perm_monotone`.

## Source correspondence

* `main.tex` (`arXiv:2308.07585v1`, Equations (4)–(5), `main.tex:175,208`): Proposition 1
  (`main.tex:165-167`), Proposition 2 (`main.tex:172-178`), and Proposition 3
  (`main.tex:193-198`).

## Formalization Notes

None.
-/

open Filter MeasureTheory Metric Set
open scoped Topology

namespace Papers.arxiv_2308_07585

public section

/-! ### Auxiliary Counting Helpers -/

private lemma multisetCount_le_of_perm_shift {a : ℤ → ℝ} (ha : IsLocallyFiniteSeq a)
    {S T : Set ℝ} {u v : ℝ} (hT : T ⊆ Icc u v) (σ : Equiv.Perm ℤ) {τ δ : ℝ}
    (hσ : ∀ n : ℤ, |a n + τ - a (σ n)| ≤ δ)
    (hmap : ∀ x ∈ S, Icc (x + τ - δ) (x + τ + δ) ⊆ T) :
    multisetCount a S ≤ multisetCount a T := by
  have himg : σ '' {n : ℤ | a n ∈ S} ⊆ {m : ℤ | a m ∈ T} := by
    rintro _ ⟨n, hn, rfl⟩
    have h1 : a n + τ - δ ≤ a (σ n) ∧ a (σ n) ≤ a n + τ + δ := by
      have habs := abs_le.1 (hσ n)
      exact ⟨by linarith [habs.1], by linarith [habs.2]⟩
    exact hmap (a n) hn h1
  rw [multisetCount_def, multisetCount_def, ← Set.ncard_image_of_injective _ σ.injective]
  exact Set.ncard_le_ncard himg (ha.finite_preimage_of_subset_Icc hT)

private lemma multisetCount_biUnion_le (a : ℤ → ℝ) (s : Finset ℕ) (f : ℕ → Set ℝ) :
    multisetCount a (⋃ m ∈ s, f m) ≤ ∑ m ∈ s, multisetCount a (f m) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp [multisetCount_def]
  | @insert m s hm ih =>
    have hunion : {n : ℤ | a n ∈ ⋃ i ∈ insert m s, f i} =
        {n : ℤ | a n ∈ f m} ∪ {n : ℤ | a n ∈ ⋃ i ∈ s, f i} := by
      ext n
      simp
    rw [Finset.sum_insert hm, multisetCount_def, hunion]
    exact (Set.ncard_union_le _ _).trans (Nat.add_le_add_left ih _)

private lemma multisetCount_Ico_split {a : ℤ → ℝ} (ha : IsLocallyFiniteSeq a)
    {u v w : ℝ} (huv : u ≤ v) (hvw : v ≤ w) :
    multisetCount a (Ico u w) = multisetCount a (Ico u v) + multisetCount a (Ico v w) := by
  rw [← Set.Ico_union_Ico_eq_Ico huv hvw]
  exact multisetCount_union_of_subset_Icc ha Set.Ico_disjoint_Ico_same
    (Ico_subset_Icc_self.trans (Icc_subset_Icc_right hvw))
    (Ico_subset_Icc_self.trans (Icc_subset_Icc_left huv))

private lemma multisetCount_Ico_nat_mul {a : ℤ → ℝ} (ha : IsLocallyFiniteSeq a)
    (x h : ℝ) (hh : 0 ≤ h) (M : ℕ) :
    multisetCount a (Ico x (x + (M : ℝ) * h)) =
      ∑ m ∈ Finset.range M, multisetCount a (Ico (x + (m : ℝ) * h) (x + (m : ℝ) * h + h)) := by
  induction M with
  | zero =>
    simp [multisetCount_def]
  | succ M ih =>
    have hx1 : x ≤ x + (M : ℝ) * h := by nlinarith
    have hx2 : x + (M : ℝ) * h ≤ x + (M : ℝ) * h + h := by linarith
    have heq : x + ((M + 1 : ℕ) : ℝ) * h = x + (M : ℝ) * h + h := by
      push_cast
      ring
    rw [heq, multisetCount_Ico_split ha hx1 hx2, ih, Finset.sum_range_succ]

/-! ### Uniform Local Counting Bounds -/

/-- Every almost periodic multiset `A = {a_n}_{n ∈ ℤ}` has a uniform upper bound `k₁ > 0` on
the multiplicity-counted number of points in any closed unit interval `[x, x + 1]`. -/
theorem IsAlmostPeriodicMultiset.exists_unit_bound {a : ℤ → ℝ} (ha : IsAlmostPeriodicMultiset a) :
    ∃ k₁ : ℕ, 0 < k₁ ∧ ∀ x : ℝ, multisetCount a (Icc x (x + 1)) ≤ k₁ := by
  obtain ⟨L₁, hL₁, hrel₁⟩ := isRelativelyDense_real_iff_Ioo.1 (ha.2 1 zero_lt_one)
  refine ⟨multisetCount a (Icc (-1) (L₁ + 2)) + 1, Nat.succ_pos _, fun x ↦ ?_⟩
  obtain ⟨τ, hτ, σ, δ, hδ, hσ⟩ := hrel₁ (-x)
  have hle : multisetCount a (Icc x (x + 1)) ≤ multisetCount a (Icc (-1) (L₁ + 2)) :=
    multisetCount_le_of_perm_shift ha.1 Subset.rfl σ hσ fun z hz ↦
      Icc_subset_Icc (by linarith [hz.1, hτ.1]) (by linarith [hz.2, hτ.2])
  exact hle.trans (Nat.le_succ _)

/-- For any almost periodic multiset `A = {a_n}_{n ∈ ℤ}`, there exists `k₁ > 0` such that
`multisetCount a (Icc x (x + 1)) ≤ k₁` for all `x ∈ ℝ` and
`multisetCount a (Ico x (x + h)) ≤ k₁ * (h + 1)` for all `x ∈ ℝ` and `h ≥ 0`. -/
theorem IsAlmostPeriodicMultiset.exists_interval_bound {a : ℤ → ℝ}
    (ha : IsAlmostPeriodicMultiset a) :
    ∃ k₁ : ℕ, 0 < k₁ ∧
      (∀ x : ℝ, multisetCount a (Icc x (x + 1)) ≤ k₁) ∧
      (∀ x h : ℝ, 0 ≤ h → (multisetCount a (Ico x (x + h)) : ℝ) ≤ (k₁ : ℝ) * (h + 1)) := by
  obtain ⟨k₁, hk₁, hunit⟩ := ha.exists_unit_bound
  refine ⟨k₁, hk₁, hunit, fun x h hh ↦ ?_⟩
  let M : ℕ := ⌊h⌋₊ + 1
  have hsub : Ico x (x + h) ⊆ ⋃ m ∈ Finset.range M, Icc (x + (m : ℝ)) (x + (m : ℝ) + 1) := by
    intro y hy
    have hltM : y - x < (M : ℝ) := by
      have hfloor : h < (⌊h⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one h
      have hMcast : (M : ℝ) = (⌊h⌋₊ : ℝ) + 1 := by simp [M]
      linarith [hy.2]
    have hyx : 0 ≤ y - x := by linarith [hy.1]
    have hm_lt : ⌊y - x⌋₊ < M := (Nat.floor_lt hyx).2 hltM
    refine mem_iUnion₂.2 ⟨⌊y - x⌋₊, Finset.mem_range.2 hm_lt, ?_⟩
    exact ⟨by linarith [Nat.floor_le hyx], by linarith [Nat.lt_floor_add_one (y - x)]⟩
  have hcov : ⋃ m ∈ Finset.range M, Icc (x + (m : ℝ)) (x + (m : ℝ) + 1) ⊆
      Icc x (x + (M : ℝ)) := by
    refine iUnion₂_subset fun m hm ↦ ?_
    have hm_le : (m : ℝ) + 1 ≤ (M : ℝ) := by
      have : m + 1 ≤ M := Finset.mem_range.1 hm
      exact_mod_cast this
    exact Icc_subset_Icc (by linarith [Nat.cast_nonneg (α := ℝ) m]) (by linarith)
  have hcount : multisetCount a (Ico x (x + h)) ≤ M * k₁ := by
    calc multisetCount a (Ico x (x + h))
        ≤ multisetCount a (⋃ m ∈ Finset.range M, Icc (x + (m : ℝ)) (x + (m : ℝ) + 1)) :=
          multisetCount_mono_of_subset_Icc ha.1 hsub hcov
      _ ≤ ∑ m ∈ Finset.range M, multisetCount a (Icc (x + (m : ℝ)) (x + (m : ℝ) + 1)) :=
          multisetCount_biUnion_le a (Finset.range M) _
      _ ≤ ∑ _m ∈ Finset.range M, k₁ := Finset.sum_le_sum fun m _ ↦ hunit (x + (m : ℝ))
      _ = M * k₁ := by simp
  have hM_le : (M : ℝ) ≤ h + 1 := by
    have hMcast : (M : ℝ) = (⌊h⌋₊ : ℝ) + 1 := by simp [M]
    linarith [Nat.floor_le hh]
  calc (multisetCount a (Ico x (x + h)) : ℝ)
      ≤ ((M * k₁ : ℕ) : ℝ) := by exact_mod_cast hcount
    _ = (M : ℝ) * (k₁ : ℝ) := by push_cast; ring
    _ ≤ (h + 1) * (k₁ : ℝ) := mul_le_mul_of_nonneg_right hM_le (Nat.cast_nonneg k₁)
    _ = (k₁ : ℝ) * (h + 1) := mul_comm _ _

/-- Linear upper bound `multisetCount a (Icc u v) ≤ k₁ * (v - u + 2)` on any compact interval
`[u, v]` (`u ≤ v`) for an almost periodic multiset `A = {a_n}_{n ∈ ℤ}`. -/
theorem IsAlmostPeriodicMultiset.multisetCount_Icc_le {a : ℤ → ℝ}
    (ha : IsAlmostPeriodicMultiset a) :
    ∃ k₁ : ℕ, 0 < k₁ ∧ ∀ u v : ℝ, u ≤ v →
      (multisetCount a (Icc u v) : ℝ) ≤ (k₁ : ℝ) * (v - u + 2) := by
  obtain ⟨k₁, hk₁, _, hinter⟩ := ha.exists_interval_bound
  refine ⟨k₁, hk₁, fun u v huv ↦ ?_⟩
  have hsub : Icc u v ⊆ Ico u (u + (v - u + 1)) := fun z hz ↦ ⟨hz.1, by linarith [hz.2]⟩
  have hle : multisetCount a (Icc u v) ≤ multisetCount a (Ico u (u + (v - u + 1))) :=
    multisetCount_mono_of_subset_Icc ha.1 (u := u) (v := u + (v - u + 1)) hsub Ico_subset_Icc_self
  calc (multisetCount a (Icc u v) : ℝ)
      ≤ (multisetCount a (Ico u (u + (v - u + 1))) : ℝ) := by exact_mod_cast hle
    _ ≤ (k₁ : ℝ) * ((v - u + 1) + 1) := hinter u (v - u + 1) (by linarith)
    _ = (k₁ : ℝ) * (v - u + 2) := by ring

/-- Every almost periodic multiset `A = {a_n}_{n ∈ ℤ}` has a uniform positive step `P > 0`
such that every half-open interval `[x, x + P)` contains at least one point of `A`. -/
theorem IsAlmostPeriodicMultiset.exists_Ico_one_le {a : ℤ → ℝ} (ha : IsAlmostPeriodicMultiset a) :
    ∃ P : ℝ, 0 < P ∧ ∀ x : ℝ, 1 ≤ multisetCount a (Ico x (x + P)) := by
  obtain ⟨L₁, hL₁, hrel₁⟩ := isRelativelyDense_real_iff_Ioo.1 (ha.2 1 zero_lt_one)
  refine ⟨L₁ + 2, by linarith, fun x ↦ ?_⟩
  obtain ⟨τ, hτ, σ, δ, hδ, hσ⟩ := hrel₁ (x + 1 - a 0)
  have hmem : σ 0 ∈ {n : ℤ | a n ∈ Ico x (x + (L₁ + 2))} := by
    have habs := abs_le.1 (hσ 0)
    exact ⟨by linarith [habs.1, hτ.1], by linarith [habs.2, hτ.2]⟩
  have hfin : {n : ℤ | a n ∈ Ico x (x + (L₁ + 2))}.Finite :=
    ha.1.finite_preimage_of_subset_Icc Ico_subset_Icc_self
  rw [multisetCount_def]
  exact Nat.succ_le_of_lt ((Set.ncard_pos hfin).2 ⟨σ 0, hmem⟩)

/-- The support `Set.range a` of any almost periodic multiset `A = {a_n}_{n ∈ ℤ}` is relatively
dense in `ℝ`. -/
theorem IsAlmostPeriodicMultiset.isRelativelyDense_range {a : ℤ → ℝ}
    (ha : IsAlmostPeriodicMultiset a) :
    IsRelativelyDense (Set.range a) := by
  obtain ⟨P, hP, hcount⟩ := ha.exists_Ico_one_le
  refine isRelativelyDense_real_iff_Ioo.2 ⟨P + 1, by linarith, fun x ↦ ?_⟩
  have h1 : 1 ≤ {n : ℤ | a n ∈ Ico (x + 1 / 2) (x + 1 / 2 + P)}.ncard := by
    simpa only [multisetCount_def] using hcount (x + 1 / 2)
  have hfin : {n : ℤ | a n ∈ Ico (x + 1 / 2) (x + 1 / 2 + P)}.Finite :=
    ha.1.finite_preimage_of_subset_Icc Ico_subset_Icc_self
  obtain ⟨n, hn⟩ := (Set.ncard_pos hfin).1 (Nat.pos_of_ne_zero (by omega))
  exact ⟨a n, ⟨by linarith [hn.1], by linarith [hn.2]⟩, n, rfl⟩

/-! ### Translation and Subdivision Stability -/

/-- For any almost periodic multiset `A = {a_n}_{n ∈ ℤ}`, there exists `k₂ : ℕ` bounding the
difference of counts `|# (A ∩ [x₁, x₁ + h)) - # (A ∩ [x₂, x₂ + h))|` uniformly over all
`x₁, x₂, h ∈ ℝ`. -/
theorem IsAlmostPeriodicMultiset.exists_shift_diff_bound {a : ℤ → ℝ}
    (ha : IsAlmostPeriodicMultiset a) :
    ∃ k₂ : ℕ, ∀ x₁ x₂ h : ℝ,
      |(multisetCount a (Ico x₁ (x₁ + h)) : ℝ) - (multisetCount a (Ico x₂ (x₂ + h)) : ℝ)| ≤ k₂ := by
  obtain ⟨k₁, _, hunit, hinter⟩ := ha.exists_interval_bound
  obtain ⟨L₁, hL₁, hrel₁⟩ := isRelativelyDense_real_iff_Ioo.1 (ha.2 1 zero_lt_one)
  have one_sided : ∀ u v h : ℝ, 0 ≤ h →
      (multisetCount a (Ico v (v + h)) : ℝ) ≤
        (multisetCount a (Ico u (u + h)) : ℝ) + (k₁ : ℝ) * (L₁ + 3) := by
    intro u v h hh
    obtain ⟨τ, hτ, σ, δ, hδ, hσ⟩ := hrel₁ (u - v)
    have hle : multisetCount a (Ico v (v + h)) ≤
        multisetCount a (Ico (u - 1) (u + h + L₁ + 1)) :=
      multisetCount_le_of_perm_shift ha.1 Ico_subset_Icc_self σ hσ fun z hz ↦
        Icc_subset_Ico (by linarith [hz.1, hτ.1]) (by linarith [hz.2, hτ.2])
    have hsplit : multisetCount a (Ico (u - 1) (u + h + L₁ + 1)) =
        multisetCount a (Ico (u - 1) u) + multisetCount a (Ico u (u + h)) +
          multisetCount a (Ico (u + h) (u + h + L₁ + 1)) := by
      rw [multisetCount_Ico_split ha.1 (u := u - 1) (v := u + h) (w := u + h + L₁ + 1)
          (by linarith) (by linarith),
        multisetCount_Ico_split ha.1 (u := u - 1) (v := u) (w := u + h)
          (by linarith) (by linarith)]
    have hleft : multisetCount a (Ico (u - 1) u) ≤ k₁ := by
      have heq : Ico (u - 1) u = Ico (u - 1) ((u - 1) + 1) := by ring_nf
      rw [heq]
      exact (multisetCount_mono_of_subset_Icc ha.1 Ico_subset_Icc_self Subset.rfl).trans
        (hunit (u - 1))
    have hright : (multisetCount a (Ico (u + h) (u + h + L₁ + 1)) : ℝ) ≤
        (k₁ : ℝ) * (L₁ + 2) := by
      have heq : Ico (u + h) (u + h + L₁ + 1) = Ico (u + h) ((u + h) + (L₁ + 1)) := by
        congr 1; ring
      rw [heq]
      exact (hinter (u + h) (L₁ + 1) (by linarith)).trans
        (by nlinarith [Nat.cast_nonneg (α := ℝ) k₁])
    have hcast : (multisetCount a (Ico v (v + h)) : ℝ) ≤
        (multisetCount a (Ico (u - 1) u) : ℝ) + (multisetCount a (Ico u (u + h)) : ℝ) +
          (multisetCount a (Ico (u + h) (u + h + L₁ + 1)) : ℝ) := by
      have hnat : multisetCount a (Ico v (v + h)) ≤
          multisetCount a (Ico (u - 1) u) + multisetCount a (Ico u (u + h)) +
            multisetCount a (Ico (u + h) (u + h + L₁ + 1)) := hsplit ▸ hle
      exact_mod_cast hnat
    have hleftR : (multisetCount a (Ico (u - 1) u) : ℝ) ≤ (k₁ : ℝ) := by exact_mod_cast hleft
    linarith
  refine ⟨⌈(k₁ : ℝ) * (L₁ + 3)⌉₊, fun x₁ x₂ h ↦ ?_⟩
  rcases le_or_gt 0 h with hh | hh
  · have hceil : (k₁ : ℝ) * (L₁ + 3) ≤ (⌈(k₁ : ℝ) * (L₁ + 3)⌉₊ : ℝ) := Nat.le_ceil _
    exact abs_sub_le_iff.2 ⟨by linarith [one_sided x₂ x₁ h hh], by linarith [one_sided x₁ x₂ h hh]⟩
  · have he₁ : Ico x₁ (x₁ + h) = ∅ := Ico_eq_empty (by linarith)
    have he₂ : Ico x₂ (x₂ + h) = ∅ := Ico_eq_empty (by linarith)
    simp only [multisetCount_def, he₁, he₂, mem_empty_iff_false, ofPred_false, ncard_empty,
      CharP.cast_eq_zero, sub_self, abs_zero]
    positivity

/-- For any almost periodic multiset `A = {a_n}_{n ∈ ℤ}`, there exists `k₂ : ℕ` bounding both
`|(multisetCount a (Ico x₁ (x₁ + h)) : ℝ) - (multisetCount a (Ico x₂ (x₂ + h)) : ℝ)| ≤ k₂` for all
`x₁, x₂, h ∈ ℝ` and
`|(multisetCount a (Ico x (x + h)) : ℝ) - (1 / M) * (multisetCount a (Ico x (x + M * h)) : ℝ)| ≤ k₂`
for all `x ∈ ℝ`, `h > 0`, and `M ≥ 1`. -/
theorem IsAlmostPeriodicMultiset.exists_subdivision_bound {a : ℤ → ℝ}
    (ha : IsAlmostPeriodicMultiset a) :
    ∃ k₂ : ℕ,
      (∀ x₁ x₂ h : ℝ,
        |(multisetCount a (Ico x₁ (x₁ + h)) : ℝ) - (multisetCount a (Ico x₂ (x₂ + h)) : ℝ)| ≤ k₂) ∧
      (∀ x h : ℝ, 0 < h → ∀ M : ℕ, 1 ≤ M →
        |(multisetCount a (Ico x (x + h)) : ℝ) -
          (1 / (M : ℝ)) * (multisetCount a (Ico x (x + (M : ℝ) * h)) : ℝ)| ≤ k₂) := by
  obtain ⟨k₂, hshift⟩ := ha.exists_shift_diff_bound
  refine ⟨k₂, hshift, fun x h hh M hM ↦ ?_⟩
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (by omega)
  have hsum_nat : (multisetCount a (Ico x (x + (M : ℝ) * h)) : ℝ) =
      ∑ m ∈ Finset.range M,
        (multisetCount a (Ico (x + (m : ℝ) * h) (x + (m : ℝ) * h + h)) : ℝ) := by
    rw [multisetCount_Ico_nat_mul ha.1 x h hh.le M]
    push_cast
    rfl
  set c : ℝ := (multisetCount a (Ico x (x + h)) : ℝ)
  have hdiff : c - (1 / (M : ℝ)) * (multisetCount a (Ico x (x + (M : ℝ) * h)) : ℝ) =
      (1 / (M : ℝ)) * ∑ m ∈ Finset.range M,
        (c - (multisetCount a (Ico (x + (m : ℝ) * h) (x + (m : ℝ) * h + h)) : ℝ)) := by
    rw [hsum_nat, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    field_simp [hMpos.ne']
    simp only [mul_comm h _]
  rw [hdiff, abs_mul, abs_of_pos (one_div_pos.2 hMpos)]
  calc (1 / (M : ℝ)) *
        |∑ m ∈ Finset.range M,
          (c - (multisetCount a (Ico (x + (m : ℝ) * h) (x + (m : ℝ) * h + h)) : ℝ))|
      ≤ (1 / (M : ℝ)) * ∑ m ∈ Finset.range M,
          |c - (multisetCount a (Ico (x + (m : ℝ) * h) (x + (m : ℝ) * h + h)) : ℝ)| :=
        mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (one_div_nonneg.2 hMpos.le)
    _ ≤ (1 / (M : ℝ)) * ∑ _m ∈ Finset.range M, (k₂ : ℝ) := by
        have hsum_le : ∑ m ∈ Finset.range M,
            |c - (multisetCount a (Ico (x + (m : ℝ) * h) (x + (m : ℝ) * h + h)) : ℝ)| ≤
            ∑ _m ∈ Finset.range M, (k₂ : ℝ) :=
          Finset.sum_le_sum fun m _ ↦ hshift x (x + (m : ℝ) * h) h
        exact mul_le_mul_of_nonneg_left hsum_le (one_div_nonneg.2 hMpos.le)
    _ = (k₂ : ℝ) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        field_simp [hMpos.ne']

/-! ### Uniform Asymptotic Density -/

private noncomputable def densityRatio (a : ℤ → ℝ) (x h : ℝ) : ℝ :=
  (multisetCount a (Ico x (x + h)) : ℝ) / h

private lemma densityRatio_rat_diff {a : ℤ → ℝ} {k₂ : ℕ}
    (hshift : ∀ x₁ x₂ h : ℝ,
      |(multisetCount a (Ico x₁ (x₁ + h)) : ℝ) - (multisetCount a (Ico x₂ (x₂ + h)) : ℝ)| ≤ k₂)
    (hsubdiv : ∀ x h : ℝ, 0 < h → ∀ M : ℕ, 1 ≤ M →
      |(multisetCount a (Ico x (x + h)) : ℝ) -
        (1 / (M : ℝ)) * (multisetCount a (Ico x (x + (M : ℝ) * h)) : ℝ)| ≤ k₂)
    {x₁ x₂ h₁ h₂ : ℝ} (hh₁ : 0 < h₁) (hh₂ : 0 < h₂)
    {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q) (hrat : (q : ℝ) * h₁ = (p : ℝ) * h₂) :
    |densityRatio a x₁ h₁ - densityRatio a x₂ h₂| ≤ (k₂ : ℝ) * (2 / h₁ + 1 / h₂) := by
  have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have hqh₁ : 0 < (q : ℝ) * h₁ := mul_pos (by linarith) hh₁
  have hterm1 : |densityRatio a x₁ h₁ - densityRatio a x₁ ((q : ℝ) * h₁)| ≤ (k₂ : ℝ) / h₁ := by
    have heq : densityRatio a x₁ h₁ - densityRatio a x₁ ((q : ℝ) * h₁) =
        ((multisetCount a (Ico x₁ (x₁ + h₁)) : ℝ) -
          (1 / (q : ℝ)) * (multisetCount a (Ico x₁ (x₁ + (q : ℝ) * h₁)) : ℝ)) / h₁ := by
      simp only [densityRatio]
      field_simp [hh₁.ne', (by linarith : (q : ℝ) ≠ 0)]
    rw [heq, abs_div, abs_of_pos hh₁]
    exact div_le_div_of_nonneg_right (hsubdiv x₁ h₁ hh₁ q hq) hh₁.le
  have hterm2 : |densityRatio a x₁ ((q : ℝ) * h₁) - densityRatio a x₂ ((p : ℝ) * h₂)| ≤
      (k₂ : ℝ) / h₁ := by
    have heq : densityRatio a x₁ ((q : ℝ) * h₁) - densityRatio a x₂ ((p : ℝ) * h₂) =
        ((multisetCount a (Ico x₁ (x₁ + (q : ℝ) * h₁)) : ℝ) -
          (multisetCount a (Ico x₂ (x₂ + (q : ℝ) * h₁)) : ℝ)) / ((q : ℝ) * h₁) := by
      simp only [densityRatio, hrat]
      ring
    rw [heq, abs_div, abs_of_pos hqh₁]
    calc |(multisetCount a (Ico x₁ (x₁ + (q : ℝ) * h₁)) : ℝ) -
            (multisetCount a (Ico x₂ (x₂ + (q : ℝ) * h₁)) : ℝ)| / ((q : ℝ) * h₁)
        ≤ (k₂ : ℝ) / ((q : ℝ) * h₁) :=
          div_le_div_of_nonneg_right (hshift x₁ x₂ ((q : ℝ) * h₁)) hqh₁.le
      _ ≤ (k₂ : ℝ) / h₁ :=
          div_le_div_of_nonneg_left (Nat.cast_nonneg k₂) hh₁ (by nlinarith)
  have hterm3 : |densityRatio a x₂ ((p : ℝ) * h₂) - densityRatio a x₂ h₂| ≤ (k₂ : ℝ) / h₂ := by
    have heq : densityRatio a x₂ ((p : ℝ) * h₂) - densityRatio a x₂ h₂ =
        -(((multisetCount a (Ico x₂ (x₂ + h₂)) : ℝ) -
          (1 / (p : ℝ)) * (multisetCount a (Ico x₂ (x₂ + (p : ℝ) * h₂)) : ℝ)) / h₂) := by
      simp only [densityRatio]
      field_simp [hh₂.ne', (by linarith : (p : ℝ) ≠ 0)]
      ring
    rw [heq, abs_neg, abs_div, abs_of_pos hh₂]
    exact div_le_div_of_nonneg_right (hsubdiv x₂ h₂ hh₂ p hp) hh₂.le
  calc |densityRatio a x₁ h₁ - densityRatio a x₂ h₂|
      = |(densityRatio a x₁ h₁ - densityRatio a x₁ ((q : ℝ) * h₁)) +
          (densityRatio a x₁ ((q : ℝ) * h₁) - densityRatio a x₂ ((p : ℝ) * h₂)) +
          (densityRatio a x₂ ((p : ℝ) * h₂) - densityRatio a x₂ h₂)| := by ring_nf
    _ ≤ |densityRatio a x₁ h₁ - densityRatio a x₁ ((q : ℝ) * h₁)| +
          |densityRatio a x₁ ((q : ℝ) * h₁) - densityRatio a x₂ ((p : ℝ) * h₂)| +
          |densityRatio a x₂ ((p : ℝ) * h₂) - densityRatio a x₂ h₂| := by
        linarith [abs_add_le (densityRatio a x₁ h₁ - densityRatio a x₁ ((q : ℝ) * h₁) +
          (densityRatio a x₁ ((q : ℝ) * h₁) - densityRatio a x₂ ((p : ℝ) * h₂)))
          (densityRatio a x₂ ((p : ℝ) * h₂) - densityRatio a x₂ h₂),
          abs_add_le (densityRatio a x₁ h₁ - densityRatio a x₁ ((q : ℝ) * h₁))
          (densityRatio a x₁ ((q : ℝ) * h₁) - densityRatio a x₂ ((p : ℝ) * h₂))]
    _ ≤ (k₂ : ℝ) / h₁ + (k₂ : ℝ) / h₁ + (k₂ : ℝ) / h₂ := by linarith
    _ = (k₂ : ℝ) * (2 / h₁ + 1 / h₂) := by ring

private lemma densityRatio_floor_diff {a : ℤ → ℝ} (ha : IsLocallyFiniteSeq a) {k₁ : ℕ}
    (hunit : ∀ x : ℝ, multisetCount a (Icc x (x + 1)) ≤ k₁)
    (hinter : ∀ x h : ℝ, 0 ≤ h → (multisetCount a (Ico x (x + h)) : ℝ) ≤ (k₁ : ℝ) * (h + 1))
    (x h : ℝ) (hh : 1 ≤ h) :
    |densityRatio a x h - densityRatio a x (⌊h⌋₊ : ℝ)| ≤ 2 * (k₁ : ℝ) / h := by
  let n : ℕ := ⌊h⌋₊
  have hn1 : 1 ≤ n := (Nat.one_le_floor_iff h).2 hh
  have hnR1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
  have hnpos : (0 : ℝ) < (n : ℝ) := by linarith
  have hhpos : (0 : ℝ) < h := by linarith
  have hn_le : (n : ℝ) ≤ h := Nat.floor_le (by linarith)
  have hh_lt : h < (n : ℝ) + 1 := Nat.lt_floor_add_one h
  have hsplit : multisetCount a (Ico x (x + h)) =
      multisetCount a (Ico x (x + (n : ℝ))) + multisetCount a (Ico (x + (n : ℝ)) (x + h)) :=
    multisetCount_Ico_split ha (by linarith) (by linarith)
  set A : ℝ := (multisetCount a (Ico x (x + (n : ℝ))) : ℝ)
  set B : ℝ := (multisetCount a (Ico (x + (n : ℝ)) (x + h)) : ℝ)
  have hAB : (multisetCount a (Ico x (x + h)) : ℝ) = A + B := by
    rw [hsplit]
    push_cast
    rfl
  have hdiff : densityRatio a x h - densityRatio a x (n : ℝ) =
      B / h - A * (h - (n : ℝ)) / (h * (n : ℝ)) := by
    simp only [densityRatio, hAB]
    field_simp [hhpos.ne', hnpos.ne']
    ring
  have hB_le : B ≤ (k₁ : ℝ) := by
    have hsub : Ico (x + (n : ℝ)) (x + h) ⊆ Icc (x + (n : ℝ)) ((x + (n : ℝ)) + 1) :=
      fun z hz ↦ ⟨hz.1, by linarith [hz.2]⟩
    have hle : multisetCount a (Ico (x + (n : ℝ)) (x + h)) ≤ k₁ :=
      (multisetCount_mono_of_subset_Icc ha hsub Subset.rfl).trans (hunit (x + (n : ℝ)))
    change (multisetCount a (Ico (x + (n : ℝ)) (x + h)) : ℝ) ≤ (k₁ : ℝ)
    exact_mod_cast hle
  have hB_div : 0 ≤ B / h ∧ B / h ≤ 2 * (k₁ : ℝ) / h :=
    ⟨div_nonneg (Nat.cast_nonneg _) hhpos.le,
      div_le_div_of_nonneg_right (by linarith [Nat.cast_nonneg (α := ℝ) k₁]) hhpos.le⟩
  have hA_le : A ≤ 2 * (k₁ : ℝ) * (n : ℝ) :=
    (hinter x (n : ℝ) hnpos.le).trans (by nlinarith [Nat.cast_nonneg (α := ℝ) k₁])
  have hA_div : 0 ≤ A * (h - (n : ℝ)) / (h * (n : ℝ)) ∧
      A * (h - (n : ℝ)) / (h * (n : ℝ)) ≤ 2 * (k₁ : ℝ) / h := by
    refine ⟨div_nonneg (mul_nonneg (Nat.cast_nonneg _) (by linarith))
      (mul_nonneg hhpos.le hnpos.le), ?_⟩
    rw [div_le_div_iff₀ (mul_pos hhpos hnpos) hhpos]
    have h1 : A * (h - (n : ℝ)) ≤ (2 * (k₁ : ℝ) * (n : ℝ)) * 1 :=
      mul_le_mul hA_le (by linarith) (by linarith) (by positivity)
    calc A * (h - (n : ℝ)) * h
        ≤ (2 * (k₁ : ℝ) * (n : ℝ) * 1) * h := mul_le_mul_of_nonneg_right h1 hhpos.le
      _ = 2 * (k₁ : ℝ) * (h * (n : ℝ)) := by ring
  rw [hdiff]
  exact abs_sub_le_iff.2 ⟨by linarith [hB_div.2, hA_div.1], by linarith [hB_div.1, hA_div.2]⟩

private lemma densityRatio_general_diff {a : ℤ → ℝ} (ha : IsAlmostPeriodicMultiset a)
    {k₁ k₂ : ℕ}
    (hunit : ∀ x : ℝ, multisetCount a (Icc x (x + 1)) ≤ k₁)
    (hinter : ∀ x h : ℝ, 0 ≤ h → (multisetCount a (Ico x (x + h)) : ℝ) ≤ (k₁ : ℝ) * (h + 1))
    (hshift : ∀ x₁ x₂ h : ℝ,
      |(multisetCount a (Ico x₁ (x₁ + h)) : ℝ) - (multisetCount a (Ico x₂ (x₂ + h)) : ℝ)| ≤ k₂)
    (hsubdiv : ∀ x h : ℝ, 0 < h → ∀ M : ℕ, 1 ≤ M →
      |(multisetCount a (Ico x (x + h)) : ℝ) -
        (1 / (M : ℝ)) * (multisetCount a (Ico x (x + (M : ℝ) * h)) : ℝ)| ≤ k₂)
    {x₁ x₂ h₁ h₂ : ℝ} (hh₁ : 1 ≤ h₁) (hh₂ : 1 ≤ h₂) :
    |densityRatio a x₁ h₁ - densityRatio a x₂ h₂| ≤
      (2 * (k₁ : ℝ) + 4 * (k₂ : ℝ)) / h₁ + (2 * (k₁ : ℝ) + 2 * (k₂ : ℝ)) / h₂ := by
  let n₁ : ℕ := ⌊h₁⌋₊
  let n₂ : ℕ := ⌊h₂⌋₊
  have hn₁ : 1 ≤ n₁ := (Nat.one_le_floor_iff h₁).2 hh₁
  have hn₂ : 1 ≤ n₂ := (Nat.one_le_floor_iff h₂).2 hh₂
  have hn₁pos : (0 : ℝ) < (n₁ : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (by omega)
  have hn₂pos : (0 : ℝ) < (n₂ : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (by omega)
  have hh₁_le : h₁ ≤ 2 * (n₁ : ℝ) := by
    have : (1 : ℝ) ≤ (n₁ : ℝ) := by exact_mod_cast hn₁
    linarith [Nat.lt_floor_add_one h₁]
  have hh₂_le : h₂ ≤ 2 * (n₂ : ℝ) := by
    have : (1 : ℝ) ≤ (n₂ : ℝ) := by exact_mod_cast hn₂
    linarith [Nat.lt_floor_add_one h₂]
  have h1 : |densityRatio a x₁ h₁ - densityRatio a x₁ (n₁ : ℝ)| ≤ 2 * (k₁ : ℝ) / h₁ :=
    densityRatio_floor_diff ha.1 hunit hinter x₁ h₁ hh₁
  have h2 : |densityRatio a x₂ h₂ - densityRatio a x₂ (n₂ : ℝ)| ≤ 2 * (k₁ : ℝ) / h₂ :=
    densityRatio_floor_diff ha.1 hunit hinter x₂ h₂ hh₂
  have hrat := densityRatio_rat_diff (x₁ := x₁) (x₂ := x₂) hshift hsubdiv hn₁pos hn₂pos hn₁ hn₂
    (by ring : (n₂ : ℝ) * (n₁ : ℝ) = (n₁ : ℝ) * (n₂ : ℝ))
  have hinv₁ : (k₂ : ℝ) * (2 / (n₁ : ℝ)) ≤ 4 * (k₂ : ℝ) / h₁ := by
    rw [show (k₂ : ℝ) * (2 / (n₁ : ℝ)) = 2 * (k₂ : ℝ) / (n₁ : ℝ) by ring,
      div_le_div_iff₀ hn₁pos (by linarith : 0 < h₁)]
    nlinarith [Nat.cast_nonneg (α := ℝ) k₂]
  have hinv₂ : (k₂ : ℝ) * (1 / (n₂ : ℝ)) ≤ 2 * (k₂ : ℝ) / h₂ := by
    rw [show (k₂ : ℝ) * (1 / (n₂ : ℝ)) = (k₂ : ℝ) / (n₂ : ℝ) by ring,
      div_le_div_iff₀ hn₂pos (by linarith : 0 < h₂)]
    nlinarith [Nat.cast_nonneg (α := ℝ) k₂]
  have htri : |densityRatio a x₁ h₁ - densityRatio a x₂ h₂| ≤
      |densityRatio a x₁ h₁ - densityRatio a x₁ (n₁ : ℝ)| +
        |densityRatio a x₁ (n₁ : ℝ) - densityRatio a x₂ (n₂ : ℝ)| +
        |densityRatio a x₂ (n₂ : ℝ) - densityRatio a x₂ h₂| := by
    calc |densityRatio a x₁ h₁ - densityRatio a x₂ h₂|
        = |(densityRatio a x₁ h₁ - densityRatio a x₁ (n₁ : ℝ)) +
            (densityRatio a x₁ (n₁ : ℝ) - densityRatio a x₂ (n₂ : ℝ)) +
            (densityRatio a x₂ (n₂ : ℝ) - densityRatio a x₂ h₂)| := by ring_nf
      _ ≤ |densityRatio a x₁ h₁ - densityRatio a x₁ (n₁ : ℝ)| +
            |densityRatio a x₁ (n₁ : ℝ) - densityRatio a x₂ (n₂ : ℝ)| +
            |densityRatio a x₂ (n₂ : ℝ) - densityRatio a x₂ h₂| := by
          linarith [abs_add_le (densityRatio a x₁ h₁ - densityRatio a x₁ (n₁ : ℝ) +
            (densityRatio a x₁ (n₁ : ℝ) - densityRatio a x₂ (n₂ : ℝ)))
            (densityRatio a x₂ (n₂ : ℝ) - densityRatio a x₂ h₂),
            abs_add_le (densityRatio a x₁ h₁ - densityRatio a x₁ (n₁ : ℝ))
            (densityRatio a x₁ (n₁ : ℝ) - densityRatio a x₂ (n₂ : ℝ))]
  calc |densityRatio a x₁ h₁ - densityRatio a x₂ h₂|
      ≤ |densityRatio a x₁ h₁ - densityRatio a x₁ (n₁ : ℝ)| +
          |densityRatio a x₁ (n₁ : ℝ) - densityRatio a x₂ (n₂ : ℝ)| +
          |densityRatio a x₂ (n₂ : ℝ) - densityRatio a x₂ h₂| := htri
    _ ≤ 2 * (k₁ : ℝ) / h₁ + (k₂ : ℝ) * (2 / (n₁ : ℝ) + 1 / (n₂ : ℝ)) + 2 * (k₁ : ℝ) / h₂ :=
        add_le_add (add_le_add h1 hrat) (by rw [abs_sub_comm]; exact h2)
    _ = 2 * (k₁ : ℝ) / h₁ + (k₂ : ℝ) * (2 / (n₁ : ℝ)) +
          ((k₂ : ℝ) * (1 / (n₂ : ℝ)) + 2 * (k₁ : ℝ) / h₂) := by ring
    _ ≤ (2 * (k₁ : ℝ) + 4 * (k₂ : ℝ)) / h₁ + (2 * (k₁ : ℝ) + 2 * (k₂ : ℝ)) / h₂ := by
        rw [add_div, add_div]
        linarith

/-- Every almost periodic multiset `A = {a_n}_{n ∈ ℤ}` possesses a strictly positive uniform
asymptotic density `d > 0` such that `multisetCount a (Ico x (x + h)) / h → d` as `h → ∞`
uniformly in `x ∈ ℝ`. -/
theorem IsAlmostPeriodicMultiset.exists_density {a : ℤ → ℝ} (ha : IsAlmostPeriodicMultiset a) :
    ∃ d : ℝ, 0 < d ∧ ∀ η > 0, ∃ N : ℝ, 0 < N ∧
      ∀ x h : ℝ, N < h → |(multisetCount a (Ico x (x + h)) : ℝ) / h - d| < η := by
  obtain ⟨k₁, _, hunit, hinter⟩ := ha.exists_interval_bound
  obtain ⟨k₂, hshift, hsubdiv⟩ := ha.exists_subdivision_bound
  let u : ℕ → ℝ := fun m ↦ densityRatio a 0 ((m + 1 : ℕ) : ℝ)
  have hcauchy : CauchySeq u := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    let N : ℕ := ⌊3 * (k₂ : ℝ) / ε⌋₊ + 1
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    have hmpos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
    have hnpos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    have hNpos : (0 : ℝ) < (N : ℝ) := by
      have : 1 ≤ N := Nat.succ_le_succ (Nat.zero_le _)
      exact_mod_cast Nat.pos_of_ne_zero (by omega)
    have hN_le_m : (N : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast hm.trans (Nat.le_succ m)
    have hN_le_n : (N : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast hn.trans (Nat.le_succ n)
    have hrat : (((n + 1 : ℕ) : ℝ)) * ((m + 1 : ℕ) : ℝ) =
        (((m + 1 : ℕ) : ℝ)) * ((n + 1 : ℕ) : ℝ) := by ring
    have hbound := densityRatio_rat_diff (x₁ := 0) (x₂ := 0) hshift hsubdiv hmpos hnpos
      (Nat.succ_le_succ (Nat.zero_le m)) (Nat.succ_le_succ (Nat.zero_le n)) hrat
    have h3 : (k₂ : ℝ) * (2 / ((m + 1 : ℕ) : ℝ) + 1 / ((n + 1 : ℕ) : ℝ)) ≤
        3 * (k₂ : ℝ) / (N : ℝ) := by
      have hdm : (k₂ : ℝ) / ((m + 1 : ℕ) : ℝ) ≤ (k₂ : ℝ) / (N : ℝ) :=
        div_le_div_of_nonneg_left (Nat.cast_nonneg k₂) hNpos hN_le_m
      have hdn : (k₂ : ℝ) / ((n + 1 : ℕ) : ℝ) ≤ (k₂ : ℝ) / (N : ℝ) :=
        div_le_div_of_nonneg_left (Nat.cast_nonneg k₂) hNpos hN_le_n
      calc (k₂ : ℝ) * (2 / ((m + 1 : ℕ) : ℝ) + 1 / ((n + 1 : ℕ) : ℝ))
          = 2 * ((k₂ : ℝ) / ((m + 1 : ℕ) : ℝ)) + (k₂ : ℝ) / ((n + 1 : ℕ) : ℝ) := by ring
        _ ≤ 2 * ((k₂ : ℝ) / (N : ℝ)) + (k₂ : ℝ) / (N : ℝ) := by linarith
        _ = 3 * (k₂ : ℝ) / (N : ℝ) := by ring
    have hN_gt : 3 * (k₂ : ℝ) / ε < (N : ℝ) := by
      have hfl := Nat.lt_floor_add_one (3 * (k₂ : ℝ) / ε)
      have hNcast : (N : ℝ) = (⌊3 * (k₂ : ℝ) / ε⌋₊ : ℝ) + 1 := by simp [N]
      linarith
    have hlt : 3 * (k₂ : ℝ) / (N : ℝ) < ε := by
      rw [div_lt_iff₀ hNpos]
      have hmul := (div_lt_iff₀ hε).1 hN_gt
      linarith
    rw [Real.dist_eq]
    exact hbound.trans_lt (h3.trans_lt hlt)
  obtain ⟨d, hd_lim⟩ := cauchySeq_tendsto_of_complete hcauchy
  let C : ℝ := 2 * (k₁ : ℝ) + 4 * (k₂ : ℝ) + 1
  have hC : 0 < C := by positivity
  have hunif : ∀ η > 0, ∃ N : ℝ, 0 < N ∧
      ∀ x h : ℝ, N < h → |(multisetCount a (Ico x (x + h)) : ℝ) / h - d| < η := by
    intro η hη
    refine ⟨2 * C / η + 1, by positivity, fun x h hh ↦ ?_⟩
    have hh1 : 1 ≤ h := by
      have : 0 < 2 * C / η := by positivity
      linarith
    have hlim_lhs : Tendsto (fun m : ℕ ↦ |densityRatio a x h - u m|) atTop
        (𝓝 |densityRatio a x h - d|) :=
      (tendsto_const_nhds.sub hd_lim).norm
    have hlim_rhs : Tendsto (fun m : ℕ ↦ C / h + C / ((m + 1 : ℕ) : ℝ)) atTop (𝓝 (C / h + 0)) := by
      refine tendsto_const_nhds.add ?_
      have hnat : Tendsto (fun m : ℕ ↦ ((m + 1 : ℕ) : ℝ)) atTop atTop :=
        tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
      exact tendsto_const_nhds.div_atTop hnat
    have hle_lim : |densityRatio a x h - d| ≤ C / h + 0 := by
      refine le_of_tendsto_of_tendsto hlim_lhs hlim_rhs (Eventually.of_forall fun m ↦ ?_)
      have hm1 : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le m)
      have hg := densityRatio_general_diff (x₁ := x) (x₂ := 0) ha hunit hinter hshift hsubdiv
        hh1 hm1
      have hC1 : (2 * (k₁ : ℝ) + 4 * (k₂ : ℝ)) / h ≤ C / h :=
        div_le_div_of_nonneg_right (by simp only [C]; linarith) (by linarith)
      have hC2 : (2 * (k₁ : ℝ) + 2 * (k₂ : ℝ)) / ((m + 1 : ℕ) : ℝ) ≤ C / ((m + 1 : ℕ) : ℝ) :=
        div_le_div_of_nonneg_right (by simp only [C]; linarith [Nat.cast_nonneg (α := ℝ) k₂])
          (by linarith)
      exact hg.trans (add_le_add hC1 hC2)
    have hCh : C / h < η := by
      rw [div_lt_iff₀ (by linarith)]
      have h1 : 2 * C / η < h := by linarith
      have h2 := (div_lt_iff₀ hη).1 h1
      linarith
    simpa [densityRatio] using hle_lim.trans_lt (by linarith)
  refine ⟨d, ?_, hunif⟩
  obtain ⟨P, hP, hPcount⟩ := ha.exists_Ico_one_le
  obtain ⟨N, hN, hNspec⟩ := hunif (1 / (2 * P)) (by positivity)
  let m : ℕ := ⌊N / P⌋₊ + 1
  have hmpos : (0 : ℝ) < (m : ℝ) := by
    have : 1 ≤ m := Nat.succ_le_succ (Nat.zero_le _)
    exact_mod_cast Nat.pos_of_ne_zero (by omega)
  have hmP_gt : N < (m : ℝ) * P := by
    have hfl := Nat.lt_floor_add_one (N / P)
    have hmcast : (m : ℝ) = (⌊N / P⌋₊ : ℝ) + 1 := by simp [m]
    have hdiv : N / P < (m : ℝ) := by linarith
    exact (div_lt_iff₀ hP).1 hdiv
  have hcount_m : (m : ℝ) ≤ (multisetCount a (Ico 0 (0 + (m : ℝ) * P)) : ℝ) := by
    have hnat : m ≤ multisetCount a (Ico 0 (0 + (m : ℝ) * P)) := by
      rw [multisetCount_Ico_nat_mul ha.1 0 P hP.le m]
      calc m = ∑ _j ∈ Finset.range m, 1 := by simp
        _ ≤ ∑ j ∈ Finset.range m, multisetCount a (Ico (0 + (j : ℝ) * P) (0 + (j : ℝ) * P + P)) :=
            Finset.sum_le_sum fun j _ ↦ hPcount (0 + (j : ℝ) * P)
    exact_mod_cast hnat
  have hratio_ge : 1 / P ≤ (multisetCount a (Ico 0 (0 + (m : ℝ) * P)) : ℝ) / ((m : ℝ) * P) := by
    rw [div_le_div_iff₀ hP (mul_pos hmpos hP)]
    nlinarith
  have hclose := abs_lt.1 (hNspec 0 ((m : ℝ) * P) hmP_gt)
  have hhalf : 1 / (2 * P) < d := by
    have : 1 / P - 1 / (2 * P) = 1 / (2 * P) := by field_simp [hP.ne']; ring
    linarith [hclose.1]
  linarith [show (0 : ℝ) < 1 / (2 * P) by positivity]

/-- The uniform asymptotic density `d = lim_{h → ∞} # (A ∩ [x, x + h)) / h` of an almost periodic
multiset `A = {a_n}_{n ∈ ℤ}` (defaulting to `0` when `a` is not almost periodic). -/
noncomputable def multisetDensity (a : ℤ → ℝ) : ℝ := by
  classical
  exact if ha : IsAlmostPeriodicMultiset a then ha.exists_density.choose else 0

/-- The asymptotic density `multisetDensity a` of any almost periodic multiset is strictly
positive. -/
theorem multisetDensity_pos {a : ℤ → ℝ} (ha : IsAlmostPeriodicMultiset a) :
    0 < multisetDensity a := by
  simp only [multisetDensity, dite_eq_left ha]
  exact ha.exists_density.choose_spec.1

/-- Uniform convergence `# (A ∩ [x, x + h)) / h → multisetDensity a` as `h → ∞` uniformly in
`x ∈ ℝ`. -/
theorem multisetDensity_spec {a : ℤ → ℝ} (ha : IsAlmostPeriodicMultiset a) :
    ∀ η > 0, ∃ N : ℝ, 0 < N ∧
      ∀ x h : ℝ, N < h → |(multisetCount a (Ico x (x + h)) : ℝ) / h - multisetDensity a| < η := by
  simp only [multisetDensity, dite_eq_left ha]
  exact ha.exists_density.choose_spec.2

/-- Any real number `d'` realizing the uniform asymptotic density limit of an almost periodic
multiset `a : ℤ → ℝ` coincides with `multisetDensity a`. -/
theorem multisetDensity_unique {a : ℤ → ℝ} (ha : IsAlmostPeriodicMultiset a) {d' : ℝ}
    (hd' : ∀ η > 0, ∃ N : ℝ, 0 < N ∧
      ∀ x h : ℝ, N < h → |(multisetCount a (Ico x (x + h)) : ℝ) / h - d'| < η) :
    d' = multisetDensity a := by
  refine eq_of_forall_dist_le fun ε hε ↦ ?_
  obtain ⟨N₁, _, hN₁⟩ := hd' (ε / 2) (half_pos hε)
  obtain ⟨N₂, _, hN₂⟩ := multisetDensity_spec ha (ε / 2) (half_pos hε)
  let h : ℝ := max N₁ N₂ + 1
  have h1 : N₁ < h := lt_of_le_of_lt (le_max_left _ _) (lt_add_one _)
  have h2 : N₂ < h := lt_of_le_of_lt (le_max_right _ _) (lt_add_one _)
  rw [Real.dist_eq]
  calc |d' - multisetDensity a|
      = |(multisetCount a (Ico 0 (0 + h)) : ℝ) / h - multisetDensity a -
          ((multisetCount a (Ico 0 (0 + h)) : ℝ) / h - d')| := by ring_nf
    _ ≤ |(multisetCount a (Ico 0 (0 + h)) : ℝ) / h - multisetDensity a| +
          |(multisetCount a (Ico 0 (0 + h)) : ℝ) / h - d'| := abs_sub _ _
    _ ≤ ε / 2 + ε / 2 := add_le_add (hN₂ 0 h h2).le (hN₁ 0 h h1).le
    _ = ε := add_halves ε

/-- Re-indexing an almost periodic multiset by a bijection `π : Equiv.Perm ℤ` preserves its
asymptotic density. -/
theorem multisetDensity_comp_perm {a : ℤ → ℝ} (ha : IsAlmostPeriodicMultiset a)
    (π : Equiv.Perm ℤ) :
    multisetDensity (a ∘ π) = multisetDensity a := by
  have ha' : IsAlmostPeriodicMultiset (a ∘ π) := (isAlmostPeriodicMultiset_comp_perm π).2 ha
  refine (multisetDensity_unique ha' fun η hη ↦ ?_).symm
  obtain ⟨N, hN, hspec⟩ := multisetDensity_spec ha η hη
  refine ⟨N, hN, fun x h hh ↦ ?_⟩
  have hcount : multisetCount (a ∘ π) (Ico x (x + h)) = multisetCount a (Ico x (x + h)) := by
    have himg : π '' {n : ℤ | (a ∘ π) n ∈ Ico x (x + h)} = {m : ℤ | a m ∈ Ico x (x + h)} := by
      ext m
      exact ⟨by rintro ⟨n, hn, rfl⟩; exact hn,
        fun hm ↦ ⟨π.symm m, by simpa using hm, by simp⟩⟩
    rw [multisetCount_def, multisetCount_def, ← himg,
      Set.ncard_image_of_injective _ π.injective]
  rw [hcount]
  exact hspec x h hh

/-- Positive rescaling `n ↦ c * a n` (`c > 0`) scales the asymptotic density by `c⁻¹`. -/
theorem multisetDensity_const_mul {a : ℤ → ℝ} (ha : IsAlmostPeriodicMultiset a)
    {c : ℝ} (hc : 0 < c) :
    multisetDensity (fun n ↦ c * a n) = multisetDensity a / c := by
  have ha' : IsAlmostPeriodicMultiset (fun n ↦ c * a n) := ha.const_mul hc
  refine (multisetDensity_unique ha' fun η hη ↦ ?_).symm
  obtain ⟨N, hN, hspec⟩ := multisetDensity_spec ha (c * η) (mul_pos hc hη)
  refine ⟨c * N, mul_pos hc hN, fun x h hh ↦ ?_⟩
  have hcount : multisetCount (fun n ↦ c * a n) (Ico x (x + h)) =
      multisetCount a (Ico (x / c) (x / c + h / c)) := by
    have h1 : ∀ n : ℤ, x / c ≤ a n ↔ x ≤ c * a n := fun n ↦ by rw [div_le_iff₀ hc, mul_comm]
    have h2 : ∀ n : ℤ, a n < x / c + h / c ↔ c * a n < x + h := fun n ↦ by
      rw [← add_div, lt_div_iff₀ hc, mul_comm]
    have heq : {n : ℤ | c * a n ∈ Ico x (x + h)} =
        {n : ℤ | a n ∈ Ico (x / c) (x / c + h / c)} := by
      ext n
      simp only [mem_ofPred_eq, mem_Ico, h1, h2]
    rw [multisetCount_def, multisetCount_def, heq]
  have hh' : N < h / c := (lt_div_iff₀ hc).2 (by linarith)
  have hratio : (multisetCount (fun n ↦ c * a n) (Ico x (x + h)) : ℝ) / h -
      multisetDensity a / c =
      ((multisetCount a (Ico (x / c) (x / c + h / c)) : ℝ) / (h / c) - multisetDensity a) / c := by
    rw [hcount]
    field_simp [hc.ne']
  rw [hratio, abs_div, abs_of_pos hc, div_lt_iff₀ hc, mul_comm]
  exact hspec (x / c) (h / c) hh'

end

private lemma exists_equiv_nat_of_key {S : Set ℤ} (hS_inf : S.Infinite)
    {α : Type*} [LinearOrder α] (key : ℤ → α) (hkey_inj : Function.Injective key)
    (hfin : ∀ n ∈ S, {m : ℤ | m ∈ S ∧ key m < key n}.Finite) :
    ∃ e : ↥S ≃ ℕ, ∀ x y : ↥S, e x ≤ e y → key x.1 ≤ key y.1 := by
  classical
  let pred : ↥S → Finset ℤ := fun n ↦ (hfin n.1 n.2).toFinset
  let rank : ↥S → ℕ := fun n ↦ (pred n).card
  have hmem_pred : ∀ (n : ↥S) (m : ℤ), m ∈ pred n ↔ m ∈ S ∧ key m < key n.1 := by
    intro n m
    simp [pred]
  have hstrict : ∀ x y : ↥S, key x.1 < key y.1 → rank x < rank y := by
    intro x y hxy
    refine Finset.card_lt_card ⟨fun m hm ↦ ?_, fun hsub ↦ ?_⟩
    · obtain ⟨hmS, hmx⟩ := (hmem_pred x m).1 hm
      exact (hmem_pred y m).2 ⟨hmS, hmx.trans hxy⟩
    · have hx_in : x.1 ∈ pred y := (hmem_pred y x.1).2 ⟨x.2, hxy⟩
      have hx_not : x.1 ∉ pred x := fun h ↦ lt_irrefl _ ((hmem_pred x x.1).1 h).2
      exact hx_not (hsub hx_in)
  have hmono_rank : ∀ x y : ↥S, rank x ≤ rank y → key x.1 ≤ key y.1 := by
    intro x y hle
    by_contra hlt
    exact (not_le_of_gt (hstrict y x (lt_of_not_ge hlt))) hle
  have hrank_inj : Function.Injective rank := by
    intro x y heq
    have h1 : key x.1 ≤ key y.1 := hmono_rank x y heq.le
    have h2 : key y.1 ≤ key x.1 := hmono_rank y x heq.ge
    exact Subtype.ext (hkey_inj (le_antisymm h1 h2))
  have hrank_surj : Function.Surjective rank := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      have hS_coe_inf : Infinite ↥S := Set.infinite_coe_iff.mpr hS_inf
      have hex_ge : ∃ n₀ : ↥S, k ≤ rank n₀ := by
        by_contra hlt
        push Not at hlt
        let f : ↥S → Fin k := fun x ↦ ⟨rank x, hlt x⟩
        have hf : Function.Injective f := fun x y h ↦
          hrank_inj (congrArg Fin.val h)
        exact (Finite.of_injective f hf).false
      obtain ⟨n₀, hn₀⟩ := hex_ge
      let F : Finset ℤ := insert n₀.1
        ((pred n₀).filter fun m ↦ ∃ hm : m ∈ S, k ≤ rank ⟨m, hm⟩)
      have hF_ne : F.Nonempty := ⟨n₀.1, Finset.mem_insert_self _ _⟩
      obtain ⟨m_star, hm_star_F, hm_star_min⟩ := F.exists_min_image key hF_ne
      have hm_star_spec : ∃ hm : m_star ∈ S, k ≤ rank ⟨m_star, hm⟩ := by
        rcases Finset.mem_insert.1 hm_star_F with rfl | hmem
        · exact ⟨n₀.2, hn₀⟩
        · exact (Finset.mem_filter.1 hmem).2
      obtain ⟨hm_star_S, hrank_ge⟩ := hm_star_spec
      let x_star : ↥S := ⟨m_star, hm_star_S⟩
      have hx_star_le_n₀ : key x_star.1 ≤ key n₀.1 := hm_star_min n₀.1 (Finset.mem_insert_self _ _)
      have hle_k : rank x_star ≤ k := by
        let g : ℤ → ℕ := fun m ↦ if hm : m ∈ S then rank ⟨m, hm⟩ else 0
        have hg_mem : ∀ m ∈ pred x_star, g m ∈ Finset.range k := by
          intro m hm
          obtain ⟨hmS, hmx⟩ := (hmem_pred x_star m).1 hm
          have hmn₀ : m ∈ pred n₀ := (hmem_pred n₀ m).2 ⟨hmS, hmx.trans_le hx_star_le_n₀⟩
          have hlt_k : rank ⟨m, hmS⟩ < k := by
            by_contra hge
            have hk_le : k ≤ rank ⟨m, hmS⟩ := not_lt.1 hge
            have hmF : m ∈ F := Finset.mem_insert_of_mem
              (Finset.mem_filter.2 ⟨hmn₀, hmS, hk_le⟩)
            exact (not_le_of_gt hmx) (hm_star_min m hmF)
          simp only [g, hmS, ↓reduceDIte, Finset.mem_range]
          exact hlt_k
        have hg_inj : Set.InjOn g (pred x_star : Set ℤ) := by
          intro m₁ hm₁ m₂ hm₂ heq
          have hm₁S : m₁ ∈ S := ((hmem_pred x_star m₁).1 hm₁).1
          have hm₂S : m₂ ∈ S := ((hmem_pred x_star m₂).1 hm₂).1
          simp only [g, hm₁S, hm₂S, ↓reduceDIte] at heq
          exact congrArg Subtype.val (hrank_inj heq)
        simpa [rank] using Finset.card_le_card_of_injOn g hg_mem hg_inj
      have hk_le : k ≤ rank x_star := hrank_ge
      exact ⟨x_star, le_antisymm hle_k hk_le⟩
  let e : ↥S ≃ ℕ := Equiv.ofBijective rank ⟨hrank_inj, hrank_surj⟩
  refine ⟨e, fun x y hle ↦ hmono_rank x y hle⟩

public section

/-- Every almost periodic multiset `a : ℤ → ℝ` admits a re-indexing permutation `π : Equiv.Perm ℤ`
such that `a ∘ π` is monotone (`a (π n) ≤ a (π m)` for `n ≤ m`). -/
theorem IsAlmostPeriodicMultiset.exists_perm_monotone {a : ℤ → ℝ}
    (ha : IsAlmostPeriodicMultiset a) :
    ∃ π : Equiv.Perm ℤ, Monotone (a ∘ π) := by
  obtain ⟨P, hPpos, hP⟩ := ha.exists_Ico_one_le
  let S_pos : Set ℤ := {n : ℤ | 0 ≤ a n}
  let S_neg : Set ℤ := {n : ℤ | a n < 0}
  have hS_pos_inf : S_pos.Infinite := by
    by_contra hfin
    rw [Set.not_infinite] at hfin
    let R : ℝ := if hne : hfin.toFinset.Nonempty then max 0 (hfin.toFinset.sup' hne a) + 1 else 1
    have hcount := hP R
    have hne_ico : {n : ℤ | a n ∈ Ico R (R + P)}.Nonempty := by
      by_contra hempty
      rw [Set.not_nonempty_iff_eq_empty] at hempty
      simp only [multisetCount_def, hempty, ncard_empty] at hcount
      omega
    obtain ⟨n, hnR, _⟩ := hne_ico
    have hRpos : 0 < R := by
      dsimp only [R]
      split_ifs with hne
      · linarith [le_max_left 0 (hfin.toFinset.sup' hne a)]
      · norm_num
    have hnS : n ∈ S_pos := le_trans hRpos.le hnR
    have hn_mem : n ∈ hfin.toFinset := hfin.mem_toFinset.2 hnS
    have hle_R : a n < R := by
      dsimp only [R]
      split_ifs with hne
      · have hle_sup := Finset.le_sup' a hn_mem
        linarith [le_max_right 0 (hfin.toFinset.sup' hne a)]
      · exact False.elim (hne ⟨n, hn_mem⟩)
    linarith
  have hS_neg_inf : S_neg.Infinite := by
    by_contra hfin
    rw [Set.not_infinite] at hfin
    let R : ℝ := if hne : hfin.toFinset.Nonempty then min 0 (hfin.toFinset.inf' hne a) - 1 else -1
    have hcount := hP (R - P)
    have hne_ico : {n : ℤ | a n ∈ Ico (R - P) ((R - P) + P)}.Nonempty := by
      by_contra hempty
      rw [Set.not_nonempty_iff_eq_empty] at hempty
      simp only [multisetCount_def, hempty, ncard_empty] at hcount
      omega
    obtain ⟨n, _, hnR⟩ := hne_ico
    have hnR' : a n < R := by linarith
    have hRneg : R < 0 := by
      dsimp only [R]
      split_ifs with hne
      · linarith [min_le_left 0 (hfin.toFinset.inf' hne a)]
      · norm_num
    have hnS : n ∈ S_neg := hnR'.trans hRneg
    have hn_mem : n ∈ hfin.toFinset := hfin.mem_toFinset.2 hnS
    have hge_R : R < a n := by
      dsimp only [R]
      split_ifs with hne
      · have hinf_le := Finset.inf'_le a hn_mem
        linarith [min_le_right 0 (hfin.toFinset.inf' hne a)]
      · exact False.elim (hne ⟨n, hn_mem⟩)
    linarith
  let keyPos : ℤ → ℝ ×ₗ ℤ := fun n ↦ toLex (a n, n)
  have hkeyPos_inj : Function.Injective keyPos := fun n₁ n₂ h ↦ by
    have := congrArg (fun x : ℝ ×ₗ ℤ ↦ (ofLex x).2) h
    simpa [keyPos] using this
  have hfinPos : ∀ n ∈ S_pos, {m : ℤ | m ∈ S_pos ∧ keyPos m < keyPos n}.Finite := by
    intro n _
    refine (ha.1 0 (a n)).subset fun m ⟨hmS, hm_lt⟩ ↦ ?_
    have hm_le : a m ≤ a n := by
      rw [Prod.Lex.lt_iff] at hm_lt
      rcases hm_lt with hlt | ⟨heq, _⟩
      · exact hlt.le
      · exact heq.le
    exact ⟨hmS, hm_le⟩
  obtain ⟨ePos, hePos⟩ := exists_equiv_nat_of_key hS_pos_inf keyPos hkeyPos_inj hfinPos
  let keyNeg : ℤ → ℝ ×ₗ ℤ := fun n ↦ toLex (-a n, -n)
  have hkeyNeg_inj : Function.Injective keyNeg := fun n₁ n₂ h ↦ by
    have := congrArg (fun x : ℝ ×ₗ ℤ ↦ (ofLex x).2) h
    simp only [keyNeg, ofLex_toLex, neg_inj] at this
    exact this
  have hfinNeg : ∀ n ∈ S_neg, {m : ℤ | m ∈ S_neg ∧ keyNeg m < keyNeg n}.Finite := by
    intro n _
    refine (ha.1 (a n) 0).subset fun m ⟨hmS, hm_lt⟩ ↦ ?_
    have hn_le_m : a n ≤ a m := by
      rw [Prod.Lex.lt_iff] at hm_lt
      rcases hm_lt with hlt | ⟨heq, _⟩
      · simp only [keyNeg, ofLex_toLex] at hlt; linarith
      · simp only [keyNeg, ofLex_toLex] at heq; linarith
    exact ⟨hn_le_m, (hmS : a m < 0).le⟩
  obtain ⟨eNeg, heNeg⟩ := exists_equiv_nat_of_key hS_neg_inf keyNeg hkeyNeg_inj hfinNeg
  let eSum : ℤ ≃ ↥S_pos ⊕ ↥S_neg :=
    { toFun := fun n ↦ if h : 0 ≤ a n then Sum.inl ⟨n, h⟩ else Sum.inr ⟨n, lt_of_not_ge h⟩
      invFun := Sum.elim Subtype.val Subtype.val
      left_inv := fun n ↦ by by_cases h : 0 ≤ a n <;> simp [h]
      right_inv := fun s ↦ by
        rcases s with ⟨n, hn⟩ | ⟨n, hn⟩
        · have h0 : 0 ≤ a n := hn
          simp [h0]
        · have h0 : ¬ 0 ≤ a n := not_le.2 hn
          simp [h0] }
  let eNatSum : ℕ ⊕ ℕ ≃ ℤ :=
    { toFun := Sum.elim Int.ofNat Int.negSucc
      invFun := fun n ↦ match n with
        | Int.ofNat k => Sum.inl k
        | Int.negSucc k => Sum.inr k
      left_inv := fun s ↦ by rcases s with k | k <;> rfl
      right_inv := fun n ↦ by cases n <;> rfl }
  let π : Equiv.Perm ℤ := eNatSum.symm.trans ((ePos.symm.sumCongr eNeg.symm).trans eSum.symm)
  refine ⟨π, fun n₁ n₂ hle ↦ ?_⟩
  cases n₁ with
  | ofNat k₁ =>
    cases n₂ with
    | ofNat k₂ =>
      have hk : k₁ ≤ k₂ := by
        simp only [Int.ofNat_eq_natCast] at hle
        exact_mod_cast hle
      have hkey := hePos (ePos.symm k₁) (ePos.symm k₂) (by simpa using hk)
      rw [Prod.Lex.le_iff] at hkey
      have hle' : a (ePos.symm k₁).1 ≤ a (ePos.symm k₂).1 := by
        rcases hkey with hlt | ⟨heq, _⟩
        · exact hlt.le
        · exact heq.le
      simpa [π, eNatSum, eSum, Int.ofNat_eq_natCast] using hle'
    | negSucc k₂ =>
      exfalso
      simp only [Int.ofNat_eq_natCast, Int.negSucc_eq] at hle
      omega
  | negSucc k₁ =>
    cases n₂ with
    | ofNat k₂ =>
      have h1 : a (eNeg.symm k₁).1 < 0 := (eNeg.symm k₁).2
      have h2 : 0 ≤ a (ePos.symm k₂).1 := (ePos.symm k₂).2
      simpa [π, eNatSum, eSum, Int.ofNat_eq_natCast] using (h1.trans_le h2).le
    | negSucc k₂ =>
      have hk : k₂ ≤ k₁ := by
        simp only [Int.negSucc_eq] at hle
        omega
      have hkey := heNeg (eNeg.symm k₂) (eNeg.symm k₁) (by simpa using hk)
      rw [Prod.Lex.le_iff] at hkey
      have hle' : a (eNeg.symm k₁).1 ≤ a (eNeg.symm k₂).1 := by
        rcases hkey with hlt | ⟨heq, _⟩
        · simp only [keyNeg, ofLex_toLex] at hlt; linarith
        · simp only [keyNeg, ofLex_toLex] at heq; linarith
      simpa [π, eNatSum, eSum] using hle'

end
end Papers.arxiv_2308_07585
