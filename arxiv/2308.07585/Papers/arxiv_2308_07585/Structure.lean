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

public import Papers.arxiv_2308_07585.Density

import Mathlib.Analysis.PSeries
import Mathlib.Order.Int.ConditionallyCompleteOrder

/-!
# Structure Theorem for Almost Periodic Multisets and Series Convergence

Formalization of Theorem 1 and Corollary 1 from Section 2 of
S. Yu. Favorov, *"Generalized Fourier quasicrystals and almost periodic sets"*
(`arXiv:2308.07585v1`):

1. **Representation of monotone almost periodic multisets (Theorem 1, Eq. (6))**:
   every monotone almost periodic multiset `A = {a_n}_{n ∈ ℤ} ⊂ ℝ` of asymptotic density
   `d = multisetDensity a > 0` admits the representation `a_n = n / d + φ(n)`, where
   `φ : ℤ → ℝ` is a Bohr almost periodic sequence on `ℤ` (and in particular uniformly bounded).
2. **Principal-value and symmetric reciprocal series (Corollary 1)**:
   whenever `a_n ≠ 0` for all `n ∈ ℤ`, the symmetric partial sums `∑_{|a_n| < R} 1 / a_n`
   converge to a finite limit `α_0` as `R → ∞`, and for every monotone `A` and `z ∈ ℂ \ A` the
   paired series `∑_{n ≥ 1} ((z - a_n)⁻¹ + (z - a_{-n})⁻¹)` converges absolutely.

## Main declarations

* `Papers.arxiv_2308_07585.theorem1_representation`,
  `Papers.arxiv_2308_07585.theorem1_exists_perturbation`,
  `Papers.arxiv_2308_07585.theorem1_bounded_perturbation`.
* `Papers.arxiv_2308_07585.corollary1_principal_value`,
  `Papers.arxiv_2308_07585.corollary1_symm_summable_norm`,
  `Papers.arxiv_2308_07585.corollary1_symm_summable`.

## Source correspondence

* `main.tex` (`arXiv:2308.07585v1`, Equations (6)–(7), `main.tex:235,249`): Theorem 1
  (`main.tex:232-238`) and Corollary 1 (`main.tex:291-301`).

## Formalization Notes

None.
-/

open Filter MeasureTheory Metric Set
open scoped Topology

namespace Papers.arxiv_2308_07585

public section

/-! ### Auxiliary Properties of Bohr Almost Periodic Sequences on `ℤ` -/

private lemma isIntBohrAlmostPeriodic_const (c : ℝ) :
    IsIntBohrAlmostPeriodic (fun _ : ℤ ↦ c) := by
  intro ε hε
  refine ⟨2, by omega, fun m ↦ ⟨m + 1, ⟨by omega, by omega⟩, 0, hε, fun _ ↦ ?_⟩⟩
  simp

private lemma isIntBohrAlmostPeriodic_congr {φ ψ : ℤ → ℝ}
    (hφ : IsIntBohrAlmostPeriodic φ) (hfg : ∀ n : ℤ, φ n = ψ n) :
    IsIntBohrAlmostPeriodic ψ := by
  have heq : φ = ψ := funext hfg
  subst heq
  exact hφ

private lemma isIntBohrAlmostPeriodic_const_mul {φ : ℤ → ℝ}
    (hφ : IsIntBohrAlmostPeriodic φ) (c : ℝ) :
    IsIntBohrAlmostPeriodic (fun n : ℤ ↦ c * φ n) := by
  by_cases hc : c = 0
  · subst hc
    simpa only [zero_mul] using isIntBohrAlmostPeriodic_const 0
  · have hcabs : 0 < |c| := abs_pos.2 hc
    intro ε hε
    obtain ⟨L, hL, hrel⟩ := hφ (ε / |c|) (div_pos hε hcabs)
    refine ⟨L, hL, fun m ↦ ?_⟩
    obtain ⟨h, hh, δ, hδ, hle⟩ := hrel m
    have hδ' : |c| * δ < ε := by
      have h1 := (mul_lt_mul_iff_right₀ hcabs).2 hδ
      rwa [mul_div_cancel₀ _ hcabs.ne'] at h1
    refine ⟨h, hh, |c| * δ, hδ', fun n ↦ ?_⟩
    calc |c * φ (n + h) - c * φ n|
        = |c| * |φ (n + h) - φ n| := by rw [← mul_sub, abs_mul]
      _ ≤ |c| * δ := mul_le_mul_of_nonneg_left (hle n) hcabs.le

private lemma isIntBohrAlmostPeriodic_add_const {φ : ℤ → ℝ}
    (hφ : IsIntBohrAlmostPeriodic φ) (c : ℝ) :
    IsIntBohrAlmostPeriodic (fun n : ℤ ↦ φ n + c) := by
  intro ε hε
  obtain ⟨L, hL, hrel⟩ := hφ ε hε
  refine ⟨L, hL, fun m ↦ ?_⟩
  obtain ⟨h, hh, δ, hδ, hle⟩ := hrel m
  exact ⟨h, hh, δ, hδ, fun n ↦ by simpa only [add_sub_add_right_eq_sub] using hle n⟩

private lemma isIntBohrAlmostPeriodic_comp_add_right (φ : ℤ → ℝ) (n₀ : ℤ) :
    IsIntBohrAlmostPeriodic (fun n : ℤ ↦ φ (n + n₀)) ↔ IsIntBohrAlmostPeriodic φ := by
  have heq : ∀ ε : ℝ, intAlmostPeriods (fun n : ℤ ↦ φ (n + n₀)) ε = intAlmostPeriods φ ε := by
    intro ε
    ext h
    simp only [mem_intAlmostPeriods_iff]
    refine ⟨fun ⟨δ, hδ, hle⟩ ↦ ⟨δ, hδ, fun n ↦ ?_⟩, fun ⟨δ, hδ, hle⟩ ↦ ⟨δ, hδ, fun n ↦ ?_⟩⟩
    · have h1 := hle (n - n₀)
      rwa [show n - n₀ + h + n₀ = n + h by ring, sub_add_cancel] at h1
    · simpa only [add_right_comm] using hle (n + n₀)
  simp only [isIntBohrAlmostPeriodic_iff, heq]

private lemma exists_strict_step {a : ℤ → ℝ} (ha : IsAlmostPeriodicMultiset a)
    (hmono : Monotone a) : ∃ n₀ : ℤ, a n₀ < a (n₀ + 1) := by
  by_contra hnot
  push Not at hnot
  have hle_nat : ∀ k : ℕ, a (k : ℤ) ≤ a 0 := by
    intro k
    induction k with
    | zero => exact le_rfl
    | succ k ih =>
      have hk : ((k + 1 : ℕ) : ℤ) = (k : ℤ) + 1 := by push_cast; ring
      rw [hk]
      exact (hnot (k : ℤ)).trans ih
  obtain ⟨_, ⟨m, rfl⟩, hgt⟩ := isRelativelyDense_exists_gt ha.isRelativelyDense_range (a 0)
  by_cases hm : 0 ≤ m
  · have hcast : (m.toNat : ℤ) = m := Int.toNat_of_nonneg hm
    have h1 := hle_nat m.toNat
    rw [hcast] at h1
    linarith
  · exact not_lt.2 (hmono (by omega : m ≤ 0)) hgt

/-! ### Gap Grid and Block Bijection Structure -/

private lemma multisetCount_Ico_add {a : ℤ → ℝ} (ha : IsLocallyFiniteSeq a)
    {u v w : ℝ} (huv : u ≤ v) (hvw : v ≤ w) :
    multisetCount a (Ico u w) = multisetCount a (Ico u v) + multisetCount a (Ico v w) := by
  rw [← Set.Ico_union_Ico_eq_Ico huv hvw]
  exact multisetCount_union_of_subset_Icc ha Set.Ico_disjoint_Ico_same
    (Ico_subset_Icc_self.trans (Icc_subset_Icc_right hvw))
    (Ico_subset_Icc_self.trans (Icc_subset_Icc_left huv))

private lemma exists_gap_grid {a : ℤ → ℝ} (ha : IsAlmostPeriodicMultiset a) :
    ∃ (t : ℤ → ℝ) (η₀ : ℝ), 0 < η₀ ∧
      (∀ m : ℤ, (m : ℝ) < t m ∧ t m < (m : ℝ) + 1) ∧
      (∀ m n : ℤ, η₀ ≤ |a n - t m|) := by
  classical
  obtain ⟨k₁, hk₁, hunit⟩ := ha.exists_unit_bound
  let M : ℕ := 2 * k₁ + 1
  have hMpos : (0 : ℝ) < (M : ℝ) := by positivity
  let J : ℤ → ℕ → Set ℝ := fun m j ↦
    Ico ((m : ℝ) + (j : ℝ) / (M : ℝ)) ((m : ℝ) + ((j + 1 : ℕ) : ℝ) / (M : ℝ))
  have hsum : ∀ (m : ℤ) (r : ℕ),
      ∑ j ∈ Finset.range r, multisetCount a (J m j) =
        multisetCount a (Ico (m : ℝ) ((m : ℝ) + (r : ℝ) / (M : ℝ))) := by
    intro m r
    induction r with
    | zero =>
      simp [multisetCount_def]
    | succ r ih =>
      have h1 : (m : ℝ) ≤ (m : ℝ) + (r : ℝ) / (M : ℝ) :=
        le_add_of_nonneg_right (by positivity)
      have h2 : (m : ℝ) + (r : ℝ) / (M : ℝ) ≤ (m : ℝ) + ((r + 1 : ℕ) : ℝ) / (M : ℝ) := by
        gcongr
        exact Nat.le_succ r
      rw [Finset.sum_range_succ, ih, ← multisetCount_Ico_add ha.1 h1 h2]
  have hex : ∀ m : ℤ, ∃ j < M, ∀ n : ℤ, a n ∉ J m j := by
    intro m
    have htot : ∑ j ∈ Finset.range M, multisetCount a (J m j) ≤ k₁ := by
      rw [hsum m M, div_self hMpos.ne']
      exact (multisetCount_mono_of_subset_Icc ha.1 Ico_subset_Icc_self Subset.rfl).trans
        (hunit (m : ℝ))
    have hex0 : ∃ j ∈ Finset.range M, multisetCount a (J m j) = 0 := by
      by_contra hall
      push Not at hall
      have hge : M ≤ ∑ j ∈ Finset.range M, multisetCount a (J m j) := by
        calc M = ∑ _j ∈ Finset.range M, 1 := by simp
          _ ≤ ∑ j ∈ Finset.range M, multisetCount a (J m j) :=
              Finset.sum_le_sum fun j hj ↦ Nat.one_le_iff_ne_zero.2 (hall j hj)
      omega
    obtain ⟨j, hjM, hj0⟩ := hex0
    have hfin : {n : ℤ | a n ∈ J m j}.Finite := by
      refine ha.1.finite_preimage_of_subset_Icc (u := (m : ℝ)) (v := (m : ℝ) + 1) ?_
      intro x hx
      have hj_le : ((j + 1 : ℕ) : ℝ) / (M : ℝ) ≤ 1 := by
        rw [div_le_one hMpos]
        exact_mod_cast Finset.mem_range.1 hjM
      exact ⟨by linarith [hx.1, show (0 : ℝ) ≤ (j : ℝ) / (M : ℝ) by positivity],
        by linarith [hx.2]⟩
    have hemp : {n : ℤ | a n ∈ J m j} = ∅ := (Set.ncard_eq_zero hfin).1 hj0
    refine ⟨j, Finset.mem_range.1 hjM, fun n hn ↦ ?_⟩
    have : n ∈ ({n : ℤ | a n ∈ J m j} : Set ℤ) := hn
    rw [hemp] at this
    exact this
  let jIdx : ℤ → ℕ := fun m ↦ (hex m).choose
  let t : ℤ → ℝ := fun m ↦ (m : ℝ) + ((jIdx m : ℝ) + 1 / 2) / (M : ℝ)
  refine ⟨t, 1 / (2 * (M : ℝ)), by positivity, fun m ↦ ?_, fun m n ↦ ?_⟩
  · have hj_lt : (jIdx m : ℝ) + 1 ≤ (M : ℝ) := by exact_mod_cast (hex m).choose_spec.1
    have hlow : (0 : ℝ) < ((jIdx m : ℝ) + 1 / 2) / (M : ℝ) := by positivity
    have hhigh : ((jIdx m : ℝ) + 1 / 2) / (M : ℝ) < 1 := by
      rw [div_lt_one hMpos]
      linarith
    exact ⟨by dsimp only [t]; linarith, by dsimp only [t]; linarith⟩
  · have hnot : a n ∉ J m (jIdx m) := (hex m).choose_spec.2 n
    simp only [J, mem_Ico, not_and_or, not_le, not_lt] at hnot
    have hmid1 : t m - ((m : ℝ) + (jIdx m : ℝ) / (M : ℝ)) = 1 / (2 * (M : ℝ)) := by
      dsimp only [t]
      field_simp [hMpos.ne']
      ring
    have hmid2 : ((m : ℝ) + ((jIdx m + 1 : ℕ) : ℝ) / (M : ℝ)) - t m = 1 / (2 * (M : ℝ)) := by
      dsimp only [t]
      push_cast
      field_simp [hMpos.ne']
      ring
    rcases hnot with hlt | hge
    · exact le_abs.2 (Or.inr (by linarith))
    · exact le_abs.2 (Or.inl (by linarith))

private noncomputable def cutIdx (a : ℤ → ℝ) (c : ℝ) : ℤ :=
  sSup {n : ℤ | a n ≤ c}

private lemma mem_Iic_cutIdx_iff {a : ℤ → ℝ} (ha : IsAlmostPeriodicMultiset a)
    (hmono : Monotone a) (c : ℝ) (n : ℤ) :
    n ≤ cutIdx a c ↔ a n ≤ c := by
  have hne : {n : ℤ | a n ≤ c}.Nonempty := by
    obtain ⟨_, ⟨k, rfl⟩, hlt⟩ := isRelativelyDense_exists_lt ha.isRelativelyDense_range c
    exact ⟨k, hlt.le⟩
  have hbdd : BddAbove {n : ℤ | a n ≤ c} := by
    obtain ⟨_, ⟨k, rfl⟩, hgt⟩ := isRelativelyDense_exists_gt ha.isRelativelyDense_range c
    refine ⟨k, fun m hm ↦ le_of_not_gt fun hmk ↦ ?_⟩
    exact not_lt.2 hm (hgt.trans_le (hmono hmk.le))
  have hmem : a (cutIdx a c) ≤ c := Int.csSup_mem hne hbdd
  exact ⟨fun hle ↦ (hmono hle).trans hmem, fun ha_le ↦ le_csSup hbdd ha_le⟩

private lemma block_le_left_of_shift {a : ℤ → ℝ} (hmono : Monotone a)
    {σ : Equiv.Perm ℤ} {u u' : ℤ → ℤ} {h m n₀ : ℤ} {τ δ : ℝ}
    (hmap : ∀ k : ℤ, k ≤ u m ↔ σ k ≤ u' m)
    (hσ : ∀ k : ℤ, |a k + τ - a (σ k)| ≤ δ)
    (hu'_eq : u' m = u m + h)
    (hn₀_low : u m < n₀) :
    a (n₀ + h) ≤ a n₀ + τ + δ := by
  by_contra hgt
  push Not at hgt
  let L : Finset ℤ := Finset.Ioc (u m) n₀
  have himg : L.image σ ⊆ Finset.Ioo (u' m) (n₀ + h) := by
    intro k hk
    obtain ⟨n, hnL, rfl⟩ := Finset.mem_image.1 hk
    obtain ⟨hn_gt, hn_le⟩ := Finset.mem_Ioc.1 hnL
    have hσ_gt : u' m < σ n := by
      rw [← not_le, ← hmap]
      exact not_le.2 hn_gt
    have hσ_lt : σ n < n₀ + h := by
      refine lt_of_not_ge fun hge ↦ ?_
      have h1 : a (n₀ + h) ≤ a (σ n) := hmono hge
      have h2 : a (σ n) ≤ a n + τ + δ := by linarith [(abs_le.1 (hσ n)).1]
      have h3 : a n ≤ a n₀ := hmono hn_le
      linarith
    exact Finset.mem_Ioo.2 ⟨hσ_gt, hσ_lt⟩
  have hcard_le : (L.image σ).card ≤ (Finset.Ioo (u' m) (n₀ + h)).card :=
    Finset.card_le_card himg
  rw [Finset.card_image_of_injective _ σ.injective] at hcard_le
  have hL_card : L.card = (n₀ - u m).toNat := Int.card_Ioc (u m) n₀
  have hR_card : (Finset.Ioo (u' m) (n₀ + h)).card = (n₀ - u m - 1).toNat := by
    rw [Int.card_Ioo, hu'_eq]
    ring_nf
  rw [hL_card, hR_card] at hcard_le
  omega

private lemma block_ge_right_of_shift {a : ℤ → ℝ} (hmono : Monotone a)
    {σ : Equiv.Perm ℤ} {u u' : ℤ → ℤ} {h m n₀ : ℤ} {τ δ : ℝ}
    (hmap : ∀ k : ℤ, k ≤ u (m + 1) ↔ σ k ≤ u' (m + 1))
    (hσ : ∀ k : ℤ, |a k + τ - a (σ k)| ≤ δ)
    (hu'_eq : u' (m + 1) = u (m + 1) + h)
    (hn₀_high : n₀ ≤ u (m + 1)) :
    a n₀ + τ - δ ≤ a (n₀ + h) := by
  by_contra hlt
  push Not at hlt
  let R : Finset ℤ := Finset.Icc n₀ (u (m + 1))
  have himg : R.image σ ⊆ Finset.Ioc (n₀ + h) (u' (m + 1)) := by
    intro k hk
    obtain ⟨n, hnR, rfl⟩ := Finset.mem_image.1 hk
    obtain ⟨hn_ge, hn_le⟩ := Finset.mem_Icc.1 hnR
    have hσ_gt : n₀ + h < σ n := by
      refine lt_of_not_ge fun hge ↦ ?_
      have h1 : a (σ n) ≤ a (n₀ + h) := hmono hge
      have h2 : a n + τ - δ ≤ a (σ n) := by linarith [(abs_le.1 (hσ n)).2]
      have h3 : a n₀ ≤ a n := hmono hn_ge
      linarith
    have hσ_le : σ n ≤ u' (m + 1) := (hmap n).1 hn_le
    exact Finset.mem_Ioc.2 ⟨hσ_gt, hσ_le⟩
  have hcard_le : (R.image σ).card ≤ (Finset.Ioc (n₀ + h) (u' (m + 1))).card :=
    Finset.card_le_card himg
  rw [Finset.card_image_of_injective _ σ.injective] at hcard_le
  have hR_card : R.card = (u (m + 1) + 1 - n₀).toNat := Int.card_Icc n₀ (u (m + 1))
  have hT_card : (Finset.Ioc (n₀ + h) (u' (m + 1))).card = (u (m + 1) - n₀).toNat := by
    rw [Int.card_Ioc, hu'_eq]
    ring_nf
  rw [hR_card, hT_card] at hcard_le
  omega

private lemma exists_translation_of_almostPeriod {a : ℤ → ℝ}
    (ha : IsAlmostPeriodicMultiset a) (hmono : Monotone a)
    {t : ℤ → ℝ} {η₀ ε₀ τ : ℝ} (hε₀ : 0 < ε₀) (h2ε₀ : 2 * ε₀ ≤ η₀)
    (ht_bounds : ∀ m : ℤ, (m : ℝ) < t m ∧ t m < (m : ℝ) + 1)
    (ht_gap : ∀ m n : ℤ, η₀ ≤ |a n - t m|)
    (hτ : τ ∈ multisetAlmostPeriods a ε₀) :
    ∃ (h : ℤ) (δ : ℝ), δ < ε₀ ∧ ∀ n : ℤ, |a n + τ - a (n + h)| ≤ δ := by
  obtain ⟨σ, δ, hδ, hσ⟩ := hτ
  have hcut : ∀ m n : ℤ, a n ≤ t m ↔ a (σ n) ≤ t m + τ := by
    intro m n
    have habs : |a n + τ - a (σ n)| ≤ δ := hσ n
    have hgap : η₀ ≤ |a n - t m| := ht_gap m n
    constructor
    · intro hle
      have hneg : a n - t m < 0 := by
        refine lt_of_le_of_ne (sub_nonpos.2 hle) fun heq ↦ ?_
        rw [heq, abs_zero] at hgap
        linarith
      rw [abs_of_neg hneg] at hgap
      linarith [(abs_le.1 habs).1]
    · intro hle
      by_contra hgt
      push Not at hgt
      rw [abs_of_pos (sub_pos.2 hgt)] at hgap
      linarith [(abs_le.1 habs).2]
  let u : ℤ → ℤ := fun m ↦ cutIdx a (t m)
  let u' : ℤ → ℤ := fun m ↦ cutIdx a (t m + τ)
  have hu_iff : ∀ m n : ℤ, n ≤ u m ↔ σ n ≤ u' m := by
    intro m n
    rw [mem_Iic_cutIdx_iff ha hmono, mem_Iic_cutIdx_iff ha hmono]
    exact hcut m n
  have hu_step : ∀ m : ℤ, u' (m + 1) - u (m + 1) = u' m - u m := by
    intro m
    have htm : t m ≤ t (m + 1) := by
      have h1 := (ht_bounds m).2
      have h2 := (ht_bounds (m + 1)).1
      push_cast at h2
      linarith
    have hum : u m ≤ u (m + 1) :=
      (mem_Iic_cutIdx_iff ha hmono _ _).2 (((mem_Iic_cutIdx_iff ha hmono _ _).1 le_rfl).trans htm)
    have hu'm : u' m ≤ u' (m + 1) :=
      (mem_Iic_cutIdx_iff ha hmono _ _).2
        (((mem_Iic_cutIdx_iff ha hmono _ _).1 le_rfl).trans (by linarith))
    have himg : (Finset.Ioc (u m) (u (m + 1))).image σ = Finset.Ioc (u' m) (u' (m + 1)) := by
      ext k
      simp only [Finset.mem_image, Finset.mem_Ioc]
      refine ⟨?_, ?_⟩
      · rintro ⟨n, ⟨h1, h2⟩, rfl⟩
        exact ⟨not_le.1 fun hle ↦ not_le.2 h1 ((hu_iff m n).2 hle), (hu_iff (m + 1) n).1 h2⟩
      · rintro ⟨h1, h2⟩
        refine ⟨σ.symm k, ⟨?_, ?_⟩, σ.apply_symm_apply k⟩
        · refine not_le.1 fun hle ↦ not_le.2 h1 ?_
          simpa only [Equiv.apply_symm_apply] using (hu_iff m (σ.symm k)).1 hle
        · exact (hu_iff (m + 1) (σ.symm k)).2 (by simpa only [Equiv.apply_symm_apply] using h2)
    have hcard : (Finset.Ioc (u m) (u (m + 1))).card = (Finset.Ioc (u' m) (u' (m + 1))).card := by
      rw [← himg, Finset.card_image_of_injective _ σ.injective]
    rw [Int.card_Ioc, Int.card_Ioc] at hcard
    omega
  let h : ℤ := u' 0 - u 0
  have hu'_eq : ∀ m : ℤ, u' m = u m + h := by
    intro m
    have hdiff : u' m - u m = h := by
      induction m using Int.induction_on with
      | zero => rfl
      | succ k ih => rw [hu_step k, ih]
      | pred k ih =>
        have hs := hu_step (-(k : ℤ) - 1)
        rw [sub_add_cancel] at hs
        linarith
    linarith
  refine ⟨h, δ, hδ, fun n₀ ↦ ?_⟩
  have hex_m : ∃ m : ℤ, u m < n₀ ∧ n₀ ≤ u (m + 1) := by
    let m₁ : ℤ := ⌊a n₀⌋ - 1
    let m₂ : ℤ := ⌊a n₀⌋ + 1
    have hm₁ : u m₁ < n₀ := by
      rw [← not_le, mem_Iic_cutIdx_iff ha hmono]
      have h1 := (ht_bounds m₁).2
      have h2 : (m₁ : ℝ) + 1 ≤ a n₀ := by
        dsimp only [m₁]
        push_cast
        linarith [Int.floor_le (a n₀)]
      linarith
    have hm₂ : n₀ ≤ u m₂ := by
      rw [mem_Iic_cutIdx_iff ha hmono]
      have h1 := (ht_bounds m₂).1
      have h2 : a n₀ < (m₂ : ℝ) := by
        dsimp only [m₂]
        push_cast
        exact Int.lt_floor_add_one (a n₀)
      linarith
    have hrec : ∀ k : ℕ, u m₁ < n₀ → n₀ ≤ u (m₁ + (k : ℤ)) →
        ∃ m : ℤ, u m < n₀ ∧ n₀ ≤ u (m + 1) := by
      intro k
      induction k with
      | zero =>
        intro h1 h2
        rw [Nat.cast_zero, add_zero] at h2
        exact absurd h2 (not_le.2 h1)
      | succ k ih =>
        intro h1 h2
        by_cases hmid : n₀ ≤ u (m₁ + (k : ℤ))
        · exact ih h1 hmid
        · refine ⟨m₁ + (k : ℤ), not_le.1 hmid, ?_⟩
          have hkcast : m₁ + ((k + 1 : ℕ) : ℤ) = m₁ + (k : ℤ) + 1 := by push_cast; ring
          rwa [hkcast] at h2
    have hm_le : m₁ ≤ m₂ := by dsimp only [m₁, m₂]; linarith
    have hcast : m₁ + ((m₂ - m₁).toNat : ℤ) = m₂ := by
      rw [Int.toNat_of_nonneg (sub_nonneg.2 hm_le), add_sub_cancel]
    exact hrec (m₂ - m₁).toNat hm₁ (by rwa [hcast])
  obtain ⟨m, hn₀_low, hn₀_high⟩ := hex_m
  have hle1 := block_le_left_of_shift hmono (hu_iff m) hσ (hu'_eq m) hn₀_low
  have hle2 := block_ge_right_of_shift hmono (hu_iff (m + 1)) hσ (hu'_eq (m + 1)) hn₀_high
  exact abs_le.2 ⟨by linarith, by linarith⟩

/-! ### Asymptotic Growth and Theorem 1 -/

private lemma linear_asymptotic_pos {a : ℤ → ℝ}
    (ha : IsAlmostPeriodicMultiset a) (hmono : Monotone a)
    (hd : multisetDensity a = 1) (ha01 : a 0 < a 1)
    {η' : ℝ} (hη'pos : 0 < η') (hη'le1 : η' ≤ 1) :
    ∃ K₁ : ℕ, ∀ m : ℕ, K₁ ≤ m → |a (m : ℤ) - a 0 - (m : ℝ)| ≤ η' * (m : ℝ) := by
  let η₁ : ℝ := η' / 4
  have hη₁pos : 0 < η₁ := by positivity
  obtain ⟨N₀, hN₀pos, hdens⟩ := multisetDensity_spec ha η₁ hη₁pos
  obtain ⟨k₁, hk₁, _, hinter⟩ := ha.exists_interval_bound
  have hk₁pos : (0 : ℝ) < (k₁ : ℝ) := Nat.cast_pos.2 hk₁
  let B₁ : ℝ := max (k₁ * (N₀ + 2)) (max (16 / η' + 4) ((N₀ + (a 1 - a 0)) / (η' / 2) + 1))
  refine ⟨⌊B₁⌋₊ + 1, fun m hm ↦ ?_⟩
  have hm_gt : B₁ < (m : ℝ) := by
    have hfl := Nat.lt_floor_add_one B₁
    have hmcast : ((⌊B₁⌋₊ + 1 : ℕ) : ℝ) = (⌊B₁⌋₊ : ℝ) + 1 := by push_cast; ring
    have hm_ge : ((⌊B₁⌋₊ + 1 : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    linarith
  have hm_gt1 : k₁ * (N₀ + 2) < (m : ℝ) := (le_max_left _ _).trans_lt hm_gt
  have hm_gt2 : 16 / η' + 4 < (m : ℝ) :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans_lt hm_gt
  have hm_gt3 : (N₀ + (a 1 - a 0)) / (η' / 2) + 1 < (m : ℝ) :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans_lt hm_gt
  have hm1 : 1 ≤ m := by
    have hpos : (0 : ℝ) < 16 / η' := by positivity
    have : (1 : ℝ) < (m : ℝ) := by linarith
    exact Nat.one_le_iff_ne_zero.2 fun h0 ↦ by simp [h0] at this; norm_num at this
  let h : ℝ := a (m : ℤ) - a 0 + 1
  have hge1 : 1 ≤ h := by
    dsimp only [h]
    linarith [hmono (Nat.cast_nonneg m)]
  have hcount_ge : (m : ℝ) + 1 ≤ (multisetCount a (Ico (a 0) (a 0 + h)) : ℝ) := by
    have hsub : (Finset.Icc (0 : ℤ) (m : ℤ) : Set ℤ) ⊆ {n : ℤ | a n ∈ Ico (a 0) (a 0 + h)} := by
      intro n hn
      obtain ⟨hn0, hnm⟩ := Finset.mem_Icc.1 hn
      exact ⟨hmono hn0, by dsimp only [h]; linarith [hmono hnm]⟩
    have hfin : {n : ℤ | a n ∈ Ico (a 0) (a 0 + h)}.Finite :=
      ha.1.finite_preimage_of_subset_Icc Ico_subset_Icc_self
    have hcard : (Finset.Icc (0 : ℤ) (m : ℤ)).card ≤ multisetCount a (Ico (a 0) (a 0 + h)) := by
      rw [multisetCount_def, ← Set.ncard_coe_finset]
      exact Set.ncard_le_ncard hsub hfin
    rw [Int.card_Icc] at hcard
    have htoNat : ((m : ℤ) + 1 - 0).toNat = m + 1 := by omega
    rw [htoNat] at hcard
    exact_mod_cast hcard
  have hh_gt_N₀ : N₀ < h := by
    have hub := hinter (a 0) h (by linarith)
    nlinarith
  have hdens_h := abs_lt.1 (hdens (a 0) h hh_gt_N₀)
  rw [hd] at hdens_h
  have hcount_lt : (multisetCount a (Ico (a 0) (a 0 + h)) : ℝ) < (1 + η₁) * h := by
    have hdiv : (multisetCount a (Ico (a 0) (a 0 + h)) : ℝ) / h < 1 + η₁ := by
      linarith [hdens_h.2]
    exact (div_lt_iff₀ (by linarith : 0 < h)).1 hdiv
  have hlow_m : (1 - η') * (m : ℝ) ≤ a (m : ℤ) - a 0 := by
    have hpoly : (1 - 2 * η₁) * (1 + η₁) ≤ 1 := by
      dsimp only [η₁]
      nlinarith
    have hstep1 : (1 - 2 * η₁) * ((m : ℝ) + 1) ≤ (1 - 2 * η₁) * ((1 + η₁) * h) :=
      mul_le_mul_of_nonneg_left (by linarith) (by dsimp only [η₁]; linarith)
    have hstep2 : (1 - 2 * η₁) * ((1 + η₁) * h) ≤ 1 * h := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right hpoly (by linarith)
    have hη'_m : 4 ≤ η' * (m : ℝ) := by
      have hmul := (div_lt_iff₀ hη'pos).1 (by linarith : 16 / η' < (m : ℝ))
      linarith
    dsimp only [h, η₁] at hstep1 hstep2
    nlinarith
  have hup_m : a (m : ℤ) - a 0 ≤ (1 + η') * (m : ℝ) := by
    let h₂ : ℝ := a (m : ℤ) - a 1
    have hh₂_nonneg : 0 ≤ h₂ := by
      dsimp only [h₂]
      have : (1 : ℤ) ≤ (m : ℤ) := by exact_mod_cast hm1
      linarith [hmono this]
    have hmul3 : N₀ + (a 1 - a 0) < (m : ℝ) * (η' / 2) :=
      (div_lt_iff₀ (half_pos hη'pos)).1 (by linarith : (N₀ + (a 1 - a 0)) / (η' / 2) < (m : ℝ))
    by_cases hh₂_le : h₂ ≤ N₀
    · dsimp only [h₂] at hh₂_le
      nlinarith
    · push Not at hh₂_le
      have hdens_h₂ := abs_lt.1 (hdens (a 1) h₂ hh₂_le)
      rw [hd] at hdens_h₂
      have hcount_gt : (1 - η₁) * h₂ < (multisetCount a (Ico (a 1) (a 1 + h₂)) : ℝ) := by
        have hdiv : 1 - η₁ < (multisetCount a (Ico (a 1) (a 1 + h₂)) : ℝ) / h₂ := by
          linarith [hdens_h₂.1]
        exact (lt_div_iff₀ (by linarith : 0 < h₂)).1 hdiv
      have hcount_le_m : (multisetCount a (Ico (a 1) (a 1 + h₂)) : ℝ) ≤ (m : ℝ) := by
        have heq : a 1 + h₂ = a (m : ℤ) := by dsimp only [h₂]; ring
        rw [heq]
        have hsub : {n : ℤ | a n ∈ Ico (a 1) (a (m : ℤ))} ⊆
            (Finset.Ico (1 : ℤ) (m : ℤ) : Set ℤ) := by
          intro n ⟨hn1, hnm⟩
          simp only [Finset.coe_Ico, mem_Ico]
          have hn_pos : 0 < n := not_le.1 fun hle ↦ by linarith [hmono hle]
          refine ⟨by omega, not_le.1 fun hle ↦ ?_⟩
          linarith [hmono hle]
        have hcard : multisetCount a (Ico (a 1) (a (m : ℤ))) ≤
            (Finset.Ico (1 : ℤ) (m : ℤ)).card := by
          rw [multisetCount_def, ← Set.ncard_coe_finset]
          exact Set.ncard_le_ncard hsub (Finset.finite_toSet _)
        rw [Int.card_Ico] at hcard
        have htoNat : ((m : ℤ) - 1).toNat ≤ m := by omega
        exact_mod_cast hcard.trans htoNat
      have hpoly2 : 1 ≤ (1 - η₁) * (1 + η' / 2) := by
        dsimp only [η₁]
        nlinarith
      dsimp only [h₂, η₁] at hcount_gt
      nlinarith
  exact abs_le.2 ⟨by linarith, by linarith⟩

private lemma linear_asymptotic_neg {a : ℤ → ℝ}
    (ha : IsAlmostPeriodicMultiset a) (hmono : Monotone a)
    (hd : multisetDensity a = 1)
    {η' : ℝ} (hη'pos : 0 < η') (hη'le1 : η' ≤ 1) :
    ∃ K₂ : ℕ, ∀ m : ℕ, K₂ ≤ m →
      |a (-(m : ℤ)) - a 0 - (-(m : ℤ) : ℝ)| ≤ η' * (m : ℝ) := by
  let η₁ : ℝ := η' / 4
  have hη₁pos : 0 < η₁ := by positivity
  obtain ⟨N₀, hN₀pos, hdens⟩ := multisetDensity_spec ha η₁ hη₁pos
  obtain ⟨k₁, hk₁, hunit, hinter⟩ := ha.exists_interval_bound
  have hk₁pos : (0 : ℝ) < (k₁ : ℝ) := Nat.cast_pos.2 hk₁
  let B₂ : ℝ := max (k₁ * (N₀ + 2)) (max (16 / η' + 4) ((N₀ + (k₁ : ℝ)) / (η' / 2) + 1))
  refine ⟨⌊B₂⌋₊ + 1, fun m hm ↦ ?_⟩
  have hm_gt : B₂ < (m : ℝ) := by
    have hfl := Nat.lt_floor_add_one B₂
    have hmcast : ((⌊B₂⌋₊ + 1 : ℕ) : ℝ) = (⌊B₂⌋₊ : ℝ) + 1 := by push_cast; ring
    have hm_ge : ((⌊B₂⌋₊ + 1 : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    linarith
  have hm_gt1 : k₁ * (N₀ + 2) < (m : ℝ) := (le_max_left _ _).trans_lt hm_gt
  have hm_gt2 : 16 / η' + 4 < (m : ℝ) :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans_lt hm_gt
  have hm_gt3 : (N₀ + (k₁ : ℝ)) / (η' / 2) + 1 < (m : ℝ) :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans_lt hm_gt
  let h : ℝ := a 0 - a (-(m : ℤ)) + 1
  have hge1 : 1 ≤ h := by
    dsimp only [h]
    have : -(m : ℤ) ≤ 0 := by omega
    linarith [hmono this]
  have hcount_ge : (m : ℝ) + 1 ≤
      (multisetCount a (Ico (a (-(m : ℤ))) (a (-(m : ℤ)) + h)) : ℝ) := by
    have hsub : (Finset.Icc (-(m : ℤ)) 0 : Set ℤ) ⊆
        {n : ℤ | a n ∈ Ico (a (-(m : ℤ))) (a (-(m : ℤ)) + h)} := by
      intro n hn
      obtain ⟨hnm, hn0⟩ := Finset.mem_Icc.1 hn
      exact ⟨hmono hnm, by dsimp only [h]; linarith [hmono hn0]⟩
    have hfin : {n : ℤ | a n ∈ Ico (a (-(m : ℤ))) (a (-(m : ℤ)) + h)}.Finite :=
      ha.1.finite_preimage_of_subset_Icc Ico_subset_Icc_self
    have hcard : (Finset.Icc (-(m : ℤ)) 0).card ≤
        multisetCount a (Ico (a (-(m : ℤ))) (a (-(m : ℤ)) + h)) := by
      rw [multisetCount_def, ← Set.ncard_coe_finset]
      exact Set.ncard_le_ncard hsub hfin
    rw [Int.card_Icc] at hcard
    have htoNat : ((0 : ℤ) + 1 - -(m : ℤ)).toNat = m + 1 := by omega
    rw [htoNat] at hcard
    exact_mod_cast hcard
  have hh_gt_N₀ : N₀ < h := by
    have hub := hinter (a (-(m : ℤ))) h (by linarith)
    nlinarith
  have hdens_h := abs_lt.1 (hdens (a (-(m : ℤ))) h hh_gt_N₀)
  rw [hd] at hdens_h
  have hcount_lt : (multisetCount a (Ico (a (-(m : ℤ))) (a (-(m : ℤ)) + h)) : ℝ) <
      (1 + η₁) * h := by
    have hdiv : (multisetCount a (Ico (a (-(m : ℤ))) (a (-(m : ℤ)) + h)) : ℝ) / h < 1 + η₁ := by
      linarith [hdens_h.2]
    exact (div_lt_iff₀ (by linarith : 0 < h)).1 hdiv
  have hlow_m : (1 - η') * (m : ℝ) ≤ a 0 - a (-(m : ℤ)) := by
    have hpoly : (1 - 2 * η₁) * (1 + η₁) ≤ 1 := by
      dsimp only [η₁]
      nlinarith
    have hstep1 : (1 - 2 * η₁) * ((m : ℝ) + 1) ≤ (1 - 2 * η₁) * ((1 + η₁) * h) :=
      mul_le_mul_of_nonneg_left (by linarith) (by dsimp only [η₁]; linarith)
    have hstep2 : (1 - 2 * η₁) * ((1 + η₁) * h) ≤ 1 * h := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right hpoly (by linarith)
    have hη'_m : 4 ≤ η' * (m : ℝ) := by
      have hmul := (div_lt_iff₀ hη'pos).1 (by linarith : 16 / η' < (m : ℝ))
      linarith
    dsimp only [h, η₁] at hstep1 hstep2
    nlinarith
  have hup_m : a 0 - a (-(m : ℤ)) ≤ (1 + η') * (m : ℝ) := by
    let h₂ : ℝ := a 0 - a (-(m : ℤ))
    have hh₂_nonneg : 0 ≤ h₂ := by
      dsimp only [h₂]
      have : -(m : ℤ) ≤ 0 := by omega
      linarith [hmono this]
    have hmul3 : N₀ + (k₁ : ℝ) < (m : ℝ) * (η' / 2) :=
      (div_lt_iff₀ (half_pos hη'pos)).1 (by linarith : (N₀ + (k₁ : ℝ)) / (η' / 2) < (m : ℝ))
    by_cases hh₂_le : h₂ ≤ N₀
    · dsimp only [h₂] at hh₂_le
      nlinarith
    · push Not at hh₂_le
      have hdens_h₂ := abs_lt.1 (hdens (a (-(m : ℤ))) h₂ hh₂_le)
      rw [hd] at hdens_h₂
      have hcount_gt : (1 - η₁) * h₂ <
          (multisetCount a (Ico (a (-(m : ℤ))) (a (-(m : ℤ)) + h₂)) : ℝ) := by
        have hdiv : 1 - η₁ <
            (multisetCount a (Ico (a (-(m : ℤ))) (a (-(m : ℤ)) + h₂)) : ℝ) / h₂ := by
          linarith [hdens_h₂.1]
        exact (lt_div_iff₀ (by linarith : 0 < h₂)).1 hdiv
      have hcount_le_mk : (multisetCount a (Ico (a (-(m : ℤ))) (a (-(m : ℤ)) + h₂)) : ℝ) ≤
          (m : ℝ) + (k₁ : ℝ) := by
        have heq : a (-(m : ℤ)) + h₂ = a 0 := by dsimp only [h₂]; ring
        rw [heq]
        have hsub : {n : ℤ | a n ∈ Ico (a (-(m : ℤ))) (a 0)} ⊆
            (Finset.Ioo (-(m : ℤ)) 0 : Set ℤ) ∪
              {n : ℤ | a n ∈ Icc (a (-(m : ℤ))) (a (-(m : ℤ)) + 1)} := by
          intro n ⟨hnm, hn0⟩
          by_cases heq_n : a n = a (-(m : ℤ))
          · exact Or.inr ⟨le_of_eq heq_n.symm, by linarith⟩
          · refine Or.inl ?_
            simp only [Finset.coe_Ioo, mem_Ioo]
            refine ⟨not_le.1 fun hle ↦ ?_, not_le.1 fun hle ↦ ?_⟩
            · exact heq_n (le_antisymm (hmono hle) hnm)
            · linarith [hmono hle]
        have hfin1 : ((Finset.Ioo (-(m : ℤ)) 0 : Set ℤ)).Finite := Finset.finite_toSet _
        have hfin2 : {n : ℤ | a n ∈ Icc (a (-(m : ℤ))) (a (-(m : ℤ)) + 1)}.Finite :=
          ha.1 _ _
        have hcard : multisetCount a (Ico (a (-(m : ℤ))) (a 0)) ≤ m + k₁ := by
          rw [multisetCount_def]
          calc {n : ℤ | a n ∈ Ico (a (-(m : ℤ))) (a 0)}.ncard
              ≤ (((Finset.Ioo (-(m : ℤ)) 0 : Set ℤ)) ∪
                  {n : ℤ | a n ∈ Icc (a (-(m : ℤ))) (a (-(m : ℤ)) + 1)}).ncard :=
                Set.ncard_le_ncard hsub (hfin1.union hfin2)
            _ ≤ ((Finset.Ioo (-(m : ℤ)) 0 : Set ℤ)).ncard +
                  {n : ℤ | a n ∈ Icc (a (-(m : ℤ))) (a (-(m : ℤ)) + 1)}.ncard :=
                Set.ncard_union_le _ _
            _ ≤ m + k₁ := by
                rw [Set.ncard_coe_finset, Int.card_Ioo]
                have htoNat : ((0 : ℤ) - -(m : ℤ) - 1).toNat ≤ m := by omega
                exact Nat.add_le_add htoNat (hunit (a (-(m : ℤ))))
        exact_mod_cast hcard
      have hpoly2 : 1 ≤ (1 - η₁) * (1 + η' / 2) := by
        dsimp only [η₁]
        nlinarith
      dsimp only [h₂, η₁] at hcount_gt
      nlinarith
  push_cast
  exact abs_le.2 ⟨by linarith, by linarith⟩

private lemma linear_asymptotic_of_density_one {a : ℤ → ℝ}
    (ha : IsAlmostPeriodicMultiset a) (hmono : Monotone a)
    (hd : multisetDensity a = 1) (ha01 : a 0 < a 1) :
    ∀ η > 0, ∃ K : ℕ, ∀ k : ℤ, K ≤ k.natAbs → |a k - a 0 - (k : ℝ)| ≤ η * (k.natAbs : ℝ) := by
  intro η hη
  let η' : ℝ := min η 1
  have hη'pos : 0 < η' := lt_min hη zero_lt_one
  have hη'le1 : η' ≤ 1 := min_le_right η 1
  have hη'le : η' ≤ η := min_le_left η 1
  obtain ⟨K₁, hK₁⟩ := linear_asymptotic_pos ha hmono hd ha01 hη'pos hη'le1
  obtain ⟨K₂, hK₂⟩ := linear_asymptotic_neg ha hmono hd hη'pos hη'le1
  refine ⟨max K₁ K₂, fun k hk ↦ ?_⟩
  set m : ℕ := k.natAbs
  rcases Int.natAbs_eq k with hpos | hneg
  · rw [hpos]
    have hm : K₁ ≤ m := (le_max_left K₁ K₂).trans hk
    exact (hK₁ m hm).trans (mul_le_mul_of_nonneg_right hη'le (Nat.cast_nonneg m))
  · rw [hneg]
    have hm : K₂ ≤ m := (le_max_right K₁ K₂).trans hk
    simpa only [Int.cast_neg, Int.cast_natCast] using
      (hK₂ m hm).trans (mul_le_mul_of_nonneg_right hη'le (Nat.cast_nonneg m))

private lemma period_shift_close {a : ℤ → ℝ}
    (ha : IsAlmostPeriodicMultiset a) (hmono : Monotone a)
    (hd : multisetDensity a = 1) (ha01 : a 0 < a 1)
    {h : ℤ} {τ ε₀ : ℝ} (hε₀ : 0 ≤ ε₀)
    (hstep : ∀ n : ℤ, |a n + τ - a (n + h)| ≤ ε₀) :
    |(h : ℝ) - τ| ≤ ε₀ := by
  have htele : ∀ N : ℕ, |a ((N : ℤ) * h) - a 0 - (N : ℝ) * τ| ≤ (N : ℝ) * ε₀ := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      have hk : ((N + 1 : ℕ) : ℤ) * h = (N : ℤ) * h + h := by push_cast; ring
      have hkR : ((N + 1 : ℕ) : ℝ) * τ = (N : ℝ) * τ + τ := by push_cast; ring
      rw [hk, hkR]
      have h1 : |a ((N : ℤ) * h + h) - (a ((N : ℤ) * h) + τ)| ≤ ε₀ := by
        rw [abs_sub_comm]
        exact hstep ((N : ℤ) * h)
      have h1' : |a ((N : ℤ) * h + h) - a ((N : ℤ) * h) - τ| ≤ ε₀ := by
        simpa only [sub_sub] using h1
      calc |a ((N : ℤ) * h + h) - a 0 - ((N : ℝ) * τ + τ)|
          = |(a ((N : ℤ) * h + h) - a ((N : ℤ) * h) - τ) +
              (a ((N : ℤ) * h) - a 0 - (N : ℝ) * τ)| := by ring_nf
        _ ≤ |a ((N : ℤ) * h + h) - a ((N : ℤ) * h) - τ| +
              |a ((N : ℤ) * h) - a 0 - (N : ℝ) * τ| := abs_add_le _ _
        _ ≤ ε₀ + (N : ℝ) * ε₀ := add_le_add h1' ih
        _ = ((N + 1 : ℕ) : ℝ) * ε₀ := by push_cast; ring
  by_cases hh0 : h = 0
  · subst hh0
    have h1 := htele 1
    simpa using h1
  · have hhab_pos : 1 ≤ h.natAbs := Nat.one_le_iff_ne_zero.2 (Int.natAbs_ne_zero.2 hh0)
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    let η : ℝ := ε / (h.natAbs : ℝ)
    have hη : 0 < η := div_pos hε (Nat.cast_pos.2 (by omega))
    obtain ⟨K, hK⟩ := linear_asymptotic_of_density_one ha hmono hd ha01 η hη
    let N : ℕ := max K 1
    have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.2 (by omega)
    have hNh_ge : K ≤ ((N : ℤ) * h).natAbs := by
      rw [Int.natAbs_mul, Int.natAbs_natCast]
      calc K ≤ N := le_max_left K 1
        _ = N * 1 := (mul_one N).symm
        _ ≤ N * h.natAbs := Nat.mul_le_mul_left N hhab_pos
    have hasym := hK ((N : ℤ) * h) hNh_ge
    have hnatAbs_cast : (((N : ℤ) * h).natAbs : ℝ) = (N : ℝ) * (h.natAbs : ℝ) := by
      rw [Int.natAbs_mul, Int.natAbs_natCast, Nat.cast_mul]
    rw [hnatAbs_cast] at hasym
    have hmul_bound : (N : ℝ) * |(h : ℝ) - τ| ≤ (N : ℝ) * (ε₀ + ε) := by
      have heq : (N : ℝ) * ((h : ℝ) - τ) =
          (a ((N : ℤ) * h) - a 0 - (N : ℝ) * τ) -
            (a ((N : ℤ) * h) - a 0 - (((N : ℤ) * h : ℤ) : ℝ)) := by
        push_cast
        ring
      nth_rw 1 [← abs_of_pos hNpos]
      rw [← abs_mul, heq]
      calc |(a ((N : ℤ) * h) - a 0 - (N : ℝ) * τ) -
              (a ((N : ℤ) * h) - a 0 - (((N : ℤ) * h : ℤ) : ℝ))|
          ≤ |a ((N : ℤ) * h) - a 0 - (N : ℝ) * τ| +
              |a ((N : ℤ) * h) - a 0 - (((N : ℤ) * h : ℤ) : ℝ)| := abs_sub _ _
        _ ≤ (N : ℝ) * ε₀ + η * ((N : ℝ) * (h.natAbs : ℝ)) := add_le_add (htele N) hasym
        _ = (N : ℝ) * (ε₀ + ε) := by
            dsimp only [η]
            field_simp [(Nat.cast_pos.2 (by omega : 0 < h.natAbs)).ne']
    exact (mul_le_mul_iff_right₀ hNpos).1 hmul_bound

private theorem theorem1_density_one_strict {a : ℤ → ℝ}
    (ha : IsAlmostPeriodicMultiset a) (hmono : Monotone a)
    (hd : multisetDensity a = 1) (ha01 : a 0 < a 1) :
    IsIntBohrAlmostPeriodic (fun n : ℤ ↦ a n - (n : ℝ)) := by
  obtain ⟨t, η₀, hη₀, ht_bounds, ht_gap⟩ := exists_gap_grid ha
  let φ : ℤ → ℝ := fun n ↦ a n - (n : ℝ)
  intro ε hε
  let ε₀ : ℝ := min (ε / 2) (η₀ / 2)
  have hε₀ : 0 < ε₀ := lt_min (half_pos hε) (half_pos hη₀)
  have h2ε₀_le_ε : 2 * ε₀ ≤ ε := by linarith [min_le_left (ε / 2) (η₀ / 2)]
  have h2ε₀_le_η₀ : 2 * ε₀ ≤ η₀ := by linarith [min_le_right (ε / 2) (η₀ / 2)]
  obtain ⟨L, hL, hrel⟩ := isRelativelyDense_real_iff_Ioo.1 (ha.2 ε₀ hε₀)
  refine ⟨⌊L + 2 * ε₀⌋₊ + 2, by omega, fun m ↦ ?_⟩
  obtain ⟨τ, hτ_mem, hτ_ap⟩ := hrel ((m : ℝ) + ε₀)
  obtain ⟨h, δ, hδ, hstep⟩ :=
    exists_translation_of_almostPeriod ha hmono hε₀ h2ε₀_le_η₀ ht_bounds ht_gap hτ_ap
  have hhτ : |(h : ℝ) - τ| ≤ ε₀ :=
    period_shift_close ha hmono hd ha01 hε₀.le fun n ↦ (hstep n).trans hδ.le
  have hhτ_abs := abs_le.1 hhτ
  refine ⟨h, ⟨?_, ?_⟩, δ + ε₀, by linarith, fun n ↦ ?_⟩
  · have hm_lt : (m : ℝ) < (h : ℝ) := by linarith [hτ_mem.1, hhτ_abs.1]
    exact_mod_cast hm_lt
  · have hh_lt : (h : ℝ) < (m : ℝ) + ((⌊L + 2 * ε₀⌋₊ + 2 : ℕ) : ℝ) := by
      have hfl := Nat.lt_floor_add_one (L + 2 * ε₀)
      have hcast : ((⌊L + 2 * ε₀⌋₊ + 2 : ℕ) : ℝ) = (⌊L + 2 * ε₀⌋₊ : ℝ) + 2 := by push_cast; ring
      linarith [hτ_mem.2, hhτ_abs.2]
    exact_mod_cast hh_lt
  · have hdiff : φ (n + h) - φ n = (a (n + h) - (a n + τ)) + (τ - (h : ℝ)) := by
      dsimp only [φ]
      push_cast
      ring
    rw [hdiff]
    calc |(a (n + h) - (a n + τ)) + (τ - (h : ℝ))|
        ≤ |a (n + h) - (a n + τ)| + |τ - (h : ℝ)| := abs_add_le _ _
      _ = |a n + τ - a (n + h)| + |(h : ℝ) - τ| := by rw [abs_sub_comm, abs_sub_comm τ]
      _ ≤ δ + ε₀ := add_le_add (hstep n) hhτ

/-! ### Theorem 1: Representation and Boundedness of Perturbations -/

/-- **Theorem 1:** For every monotone almost periodic multiset
`a : ℤ → ℝ` with asymptotic density `d = multisetDensity a`, the remainder sequence
`n ↦ a n - n / d` is Bohr almost periodic on `ℤ`. -/
theorem theorem1_representation {a : ℤ → ℝ} (ha : IsAlmostPeriodicMultiset a) (hmono : Monotone a) :
    IsIntBohrAlmostPeriodic (fun n : ℤ ↦ a n - (n : ℝ) / multisetDensity a) := by
  set d : ℝ := multisetDensity a
  have hd : 0 < d := multisetDensity_pos ha
  let a' : ℤ → ℝ := fun n ↦ d * a n
  have ha' : IsAlmostPeriodicMultiset a' := ha.const_mul hd
  have hmono' : Monotone a' := fun m n hmn ↦ mul_le_mul_of_nonneg_left (hmono hmn) hd.le
  have hd' : multisetDensity a' = 1 := by
    dsimp only [a', d]
    rw [multisetDensity_const_mul ha hd, div_self hd.ne']
  obtain ⟨n₀, ha'01⟩ := exists_strict_step ha' hmono'
  let b : ℤ → ℝ := fun n ↦ a' (n + n₀)
  have hb : IsAlmostPeriodicMultiset b :=
    (isAlmostPeriodicMultiset_comp_perm (Equiv.addRight n₀)).2 ha'
  have hmonob : Monotone b := fun m n hmn ↦ hmono' (by linarith)
  have hdb : multisetDensity b = 1 := by
    rw [← hd']
    exact multisetDensity_comp_perm ha' (Equiv.addRight n₀)
  have hb01 : b 0 < b 1 := by
    dsimp only [b]
    simpa only [zero_add, add_comm 1 n₀] using ha'01
  have hφb : IsIntBohrAlmostPeriodic (fun n : ℤ ↦ b n - (n : ℝ)) :=
    theorem1_density_one_strict hb hmonob hdb hb01
  have hφb_shift : IsIntBohrAlmostPeriodic (fun n : ℤ ↦ (b n - (n : ℝ)) + (-(n₀ : ℝ))) :=
    isIntBohrAlmostPeriodic_add_const hφb (-(n₀ : ℝ))
  have hφa'_shift : IsIntBohrAlmostPeriodic (fun n : ℤ ↦ a' (n + n₀) - ((n + n₀ : ℤ) : ℝ)) := by
    refine isIntBohrAlmostPeriodic_congr hφb_shift fun n ↦ ?_
    dsimp only [b]
    push_cast
    ring
  have hφa' : IsIntBohrAlmostPeriodic (fun n : ℤ ↦ a' n - (n : ℝ)) :=
    (isIntBohrAlmostPeriodic_comp_add_right (fun n : ℤ ↦ a' n - (n : ℝ)) n₀).1 hφa'_shift
  refine isIntBohrAlmostPeriodic_congr (isIntBohrAlmostPeriodic_const_mul hφa' d⁻¹) fun n ↦ ?_
  dsimp only [a']
  field_simp [hd.ne']

/-- **Theorem 1 (`main.tex:232-238`, existential form):** Every monotone almost periodic multiset
`a : ℤ → ℝ` admits a decomposition `a n = n / multisetDensity a + φ n` with
`IsIntBohrAlmostPeriodic φ`. -/
theorem theorem1_exists_perturbation {a : ℤ → ℝ} (ha : IsAlmostPeriodicMultiset a)
    (hmono : Monotone a) :
    ∃ φ : ℤ → ℝ, IsIntBohrAlmostPeriodic φ ∧
      ∀ n : ℤ, a n = (n : ℝ) / multisetDensity a + φ n :=
  ⟨fun n ↦ a n - (n : ℝ) / multisetDensity a, theorem1_representation ha hmono,
    fun _n ↦ (add_sub_cancel _ _).symm⟩

/-- **Theorem 1 (`main.tex:232-238`, uniform boundedness):** For every monotone almost periodic
multiset `a : ℤ → ℝ`, the perturbation `n ↦ a n - n / multisetDensity a` is uniformly bounded on
`ℤ`. -/
theorem theorem1_bounded_perturbation {a : ℤ → ℝ} (ha : IsAlmostPeriodicMultiset a)
    (hmono : Monotone a) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ n : ℤ, |a n - (n : ℝ) / multisetDensity a| ≤ M :=
  (theorem1_representation ha hmono).exists_abs_le

/-! ### Corollary 1: Principal Value and Symmetric Series Convergence -/

/-- **Corollary 1 (`main.tex:296-300`, absolute convergence of paired series):** For any monotone
almost periodic multiset `a : ℤ → ℝ` and any `z ∈ ℂ` outside `Set.range (fun n ↦ (a n : ℂ))`,
the paired reciprocal series `∑_{n ≥ 1} ‖(z - a_n)⁻¹ + (z - a_{-n})⁻¹‖` converges. -/
theorem corollary1_symm_summable_norm {a : ℤ → ℝ} (ha : IsAlmostPeriodicMultiset a)
    (hmono : Monotone a) {z : ℂ} (hz : ∀ n : ℤ, z ≠ (a n : ℂ)) :
    Summable (fun n : ℕ ↦
      ‖(z - (a ((n : ℤ) + 1) : ℂ))⁻¹ + (z - (a (-((n : ℤ) + 1)) : ℂ))⁻¹‖) := by
  set d : ℝ := multisetDensity a
  have hd : 0 < d := multisetDensity_pos ha
  obtain ⟨M, hM0, hM⟩ := theorem1_bounded_perturbation ha hmono
  let φ : ℤ → ℝ := fun n ↦ a n - (n : ℝ) / d
  let C : ℝ := (2 * ‖z‖ + 2 * M) * (4 * d ^ 2)
  have hC : 0 ≤ C := by positivity
  let N₀ : ℕ := ⌈2 * d * (‖z‖ + M + 1)⌉₊
  have hp : Summable (fun n : ℕ ↦ C / ((n + 1 : ℕ) : ℝ) ^ 2) := by
    have hbase : Summable (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ) ^ 2) :=
      Real.summable_one_div_nat_pow.2 one_lt_two
    have hshift : Summable (fun n : ℕ ↦ (1 : ℝ) / ((n + 1 : ℕ) : ℝ) ^ 2) :=
      (summable_nat_add_iff 1).2 hbase
    simpa only [mul_one_div] using hshift.mul_left C
  rw [← summable_nat_add_iff N₀] at hp ⊢
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hp
  let m : ℕ := n + N₀
  let k : ℝ := ((m + 1 : ℕ) : ℝ)
  have hkpos : 0 < k := by positivity
  have hk_ge : 2 * d * (‖z‖ + M + 1) ≤ k := by
    have hfl := Nat.le_ceil (2 * d * (‖z‖ + M + 1))
    have hN₀_le : (N₀ : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.le_add_left N₀ n
    have hm_lt : (m : ℝ) ≤ k := by dsimp only [k]; push_cast; linarith
    linarith
  let u₁ : ℂ := z - (a ((m : ℤ) + 1) : ℂ)
  let u₂ : ℂ := z - (a (-((m : ℤ) + 1)) : ℂ)
  have hu₁_ne : u₁ ≠ 0 := sub_ne_zero.2 (hz ((m : ℤ) + 1))
  have hu₂_ne : u₂ ≠ 0 := sub_ne_zero.2 (hz (-((m : ℤ) + 1)))
  have hsum_eq : u₁⁻¹ + u₂⁻¹ = (u₁ + u₂) / (u₁ * u₂) := by
    field_simp [hu₁_ne, hu₂_ne]
    ring
  have hnum_norm : ‖u₁ + u₂‖ ≤ 2 * ‖z‖ + 2 * M := by
    have hu_sum : u₁ + u₂ = 2 * z - ((φ ((m : ℤ) + 1) + φ (-((m : ℤ) + 1)) : ℝ) : ℂ) := by
      dsimp only [u₁, u₂, φ]
      push_cast
      ring
    rw [hu_sum]
    calc ‖2 * z - ((φ ((m : ℤ) + 1) + φ (-((m : ℤ) + 1)) : ℝ) : ℂ)‖
        ≤ ‖2 * z‖ + ‖((φ ((m : ℤ) + 1) + φ (-((m : ℤ) + 1)) : ℝ) : ℂ)‖ := norm_sub_le _ _
      _ = 2 * ‖z‖ + |φ ((m : ℤ) + 1) + φ (-((m : ℤ) + 1))| := by
          rw [norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs]
      _ ≤ 2 * ‖z‖ + (|φ ((m : ℤ) + 1)| + |φ (-((m : ℤ) + 1))|) := by
          gcongr
          exact abs_add_le _ _
      _ ≤ 2 * ‖z‖ + (M + M) := by
          gcongr
          · exact hM ((m : ℤ) + 1)
          · exact hM (-((m : ℤ) + 1))
      _ = 2 * ‖z‖ + 2 * M := by ring
  have hlow_step : k / (2 * d) ≤ a ((m : ℤ) + 1) - ‖z‖ ∧
      k / (2 * d) ≤ -a (-((m : ℤ) + 1)) - ‖z‖ := by
    have hmul : (2 * d) * (‖z‖ + M) ≤ k := by linarith
    have hkd : ‖z‖ + M ≤ k / (2 * d) := (le_div_iff₀ (by positivity)).2 (by linarith)
    have hk_half : k / (2 * d) + k / (2 * d) = k / d := by field_simp [hd.ne']; ring
    have hφ1 : -M ≤ φ ((m : ℤ) + 1) := (abs_le.1 (hM ((m : ℤ) + 1))).1
    have hφ2 : φ (-((m : ℤ) + 1)) ≤ M := (abs_le.1 (hM (-((m : ℤ) + 1)))).2
    have ha1 : a ((m : ℤ) + 1) = k / d + φ ((m : ℤ) + 1) := by
      dsimp only [φ, k]; push_cast; ring
    have ha2 : a (-((m : ℤ) + 1)) = -(k / d) + φ (-((m : ℤ) + 1)) := by
      dsimp only [φ, k]; push_cast; ring
    exact ⟨by linarith, by linarith⟩
  have hu₁_norm : k / (2 * d) ≤ ‖u₁‖ := by
    calc k / (2 * d) ≤ a ((m : ℤ) + 1) - ‖z‖ := hlow_step.1
      _ ≤ a ((m : ℤ) + 1) - z.re := by linarith [Complex.re_le_norm z]
      _ ≤ |z.re - a ((m : ℤ) + 1)| := by linarith [neg_le_abs (z.re - a ((m : ℤ) + 1))]
      _ = |u₁.re| := by simp [u₁]
      _ ≤ ‖u₁‖ := Complex.abs_re_le_norm u₁
  have hu₂_norm : k / (2 * d) ≤ ‖u₂‖ := by
    have hneg_re : -‖z‖ ≤ z.re := neg_le_of_abs_le (Complex.abs_re_le_norm z)
    calc k / (2 * d) ≤ -a (-((m : ℤ) + 1)) - ‖z‖ := hlow_step.2
      _ ≤ z.re - a (-((m : ℤ) + 1)) := by linarith
      _ ≤ |z.re - a (-((m : ℤ) + 1))| := le_abs_self _
      _ = |u₂.re| := by simp [u₂]
      _ ≤ ‖u₂‖ := Complex.abs_re_le_norm u₂
  have hden_norm : k ^ 2 / (4 * d ^ 2) ≤ ‖u₁ * u₂‖ := by
    rw [norm_mul]
    calc k ^ 2 / (4 * d ^ 2) = (k / (2 * d)) * (k / (2 * d)) := by ring
      _ ≤ ‖u₁‖ * ‖u₂‖ := mul_le_mul hu₁_norm hu₂_norm (by positivity) (norm_nonneg u₁)
  change ‖u₁⁻¹ + u₂⁻¹‖ ≤ C / k ^ 2
  rw [hsum_eq, norm_div]
  calc ‖u₁ + u₂‖ / ‖u₁ * u₂‖
      ≤ (2 * ‖z‖ + 2 * M) / (k ^ 2 / (4 * d ^ 2)) :=
        div_le_div₀ (by positivity) hnum_norm (by positivity) hden_norm
    _ = C / k ^ 2 := by
        dsimp only [C]
        field_simp [hd.ne', hkpos.ne']

/-- **Corollary 1 (`main.tex:296-300`, convergence of paired series):** For any monotone almost
periodic multiset `a : ℤ → ℝ` and any `z ∈ ℂ` outside `Set.range (fun n ↦ (a n : ℂ))`, the
paired reciprocal series `∑_{n ≥ 1} ((z - a_n)⁻¹ + (z - a_{-n})⁻¹)` is summable in `ℂ`. -/
theorem corollary1_symm_summable {a : ℤ → ℝ} (ha : IsAlmostPeriodicMultiset a)
    (hmono : Monotone a) {z : ℂ} (hz : ∀ n : ℤ, z ≠ (a n : ℂ)) :
    Summable (fun n : ℕ ↦
      (z - (a ((n : ℤ) + 1) : ℂ))⁻¹ + (z - (a (-((n : ℤ) + 1)) : ℂ))⁻¹) :=
  (corollary1_symm_summable_norm ha hmono hz).of_norm

private lemma corollary1_principal_value_of_monotone {a : ℤ → ℝ} (ha : IsAlmostPeriodicMultiset a)
    (hmono : Monotone a) (hzero : ∀ n : ℤ, a n ≠ 0) :
    ∃ α₀ : ℝ, Filter.Tendsto
      (fun R : ℝ ↦
        have : Fintype {n : ℤ | |a n| < R} :=
          ((ha.1 (-R) R).subset fun _ hn ↦ ⟨(abs_lt.1 hn).1.le, (abs_lt.1 hn).2.le⟩).fintype
        ∑ n ∈ ({n : ℤ | |a n| < R}).toFinset, (a n)⁻¹)
      Filter.atTop (𝓝 α₀) := by
  have hz0 : ∀ n : ℤ, (0 : ℂ) ≠ (a n : ℂ) := fun n h ↦
    hzero n (Complex.ofReal_eq_zero.1 h.symm)
  have hcsum := corollary1_symm_summable ha hmono hz0
  let s : ℕ → ℝ := fun n ↦ (a ((n : ℤ) + 1))⁻¹ + (a (-((n : ℤ) + 1)))⁻¹
  have hsum_s : Summable s := by
    have hre : Summable (fun n : ℕ ↦
        -(((0 : ℂ) - (a ((n : ℤ) + 1) : ℂ))⁻¹ + ((0 : ℂ) - (a (-((n : ℤ) + 1)) : ℂ))⁻¹).re) :=
      (Complex.reCLM.summable hcsum).neg
    refine hre.congr fun n ↦ ?_
    simp only [zero_sub, ← Complex.ofReal_neg, ← Complex.ofReal_inv, Complex.add_re,
      Complex.ofReal_re, inv_neg, s]
    ring
  set d : ℝ := multisetDensity a
  have hd : 0 < d := multisetDensity_pos ha
  obtain ⟨M, hM0, hM⟩ := theorem1_bounded_perturbation ha hmono
  let N₁ : ℝ → ℕ := fun R ↦ ⌊d * (R - M - 1)⌋₊
  let N₂ : ℝ → ℕ := fun R ↦ ⌊d * (R + M)⌋₊
  have hIcc_eq : ∀ N : ℕ,
      ∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), (a n)⁻¹ = (a 0)⁻¹ + ∑ k ∈ Finset.range N, s k := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      have hsplit : Finset.Icc (-((N + 1 : ℕ) : ℤ)) ((N + 1 : ℕ) : ℤ) =
          insert ((N : ℤ) + 1) (insert (-((N : ℤ) + 1)) (Finset.Icc (-(N : ℤ)) (N : ℤ))) := by
        ext k
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      have hnot1 : ((N : ℤ) + 1) ∉ insert (-((N : ℤ) + 1)) (Finset.Icc (-(N : ℤ)) (N : ℤ)) := by
        simp only [Finset.mem_insert, Finset.mem_Icc]
        omega
      have hnot2 : (-((N : ℤ) + 1)) ∉ Finset.Icc (-(N : ℤ)) (N : ℤ) := by
        simp only [Finset.mem_Icc]
        omega
      rw [hsplit, Finset.sum_insert hnot1, Finset.sum_insert hnot2, ih, Finset.sum_range_succ]
      dsimp only [s]
      ring
  let α₀ : ℝ := (a 0)⁻¹ + ∑' k : ℕ, s k
  refine ⟨α₀, ?_⟩
  have hlim_main : Tendsto (fun R : ℝ ↦ ∑ n ∈ Finset.Icc (-(N₁ R : ℤ)) (N₁ R : ℤ), (a n)⁻¹)
      atTop (𝓝 α₀) := by
    have hshift1 : Tendsto (fun R : ℝ ↦ R - M - 1) atTop atTop := by
      have h1 : Tendsto (fun R : ℝ ↦ R + (-M - 1)) atTop atTop :=
        tendsto_id.atTop_add tendsto_const_nhds
      refine h1.congr fun R ↦ ?_
      ring
    have hN₁_top : Tendsto N₁ atTop atTop :=
      tendsto_nat_floor_atTop.comp (hshift1.const_mul_atTop hd)
    have hlim_sum := (hsum_s.hasSum.tendsto_sum_nat.comp hN₁_top).const_add (a 0)⁻¹
    refine hlim_sum.congr fun R ↦ ?_
    exact (hIcc_eq (N₁ R)).symm
  let K : ℝ := 2 * (d * (2 * M + 1) + 1)
  have hK : 0 ≤ K := by positivity
  have hlim_err : Tendsto (fun R : ℝ ↦ K / (R - 2 * M - 1)) atTop (𝓝 0) := by
    have hshift2 : Tendsto (fun R : ℝ ↦ R - 2 * M - 1) atTop atTop := by
      have h1 : Tendsto (fun R : ℝ ↦ R + (-2 * M - 1)) atTop atTop :=
        tendsto_id.atTop_add tendsto_const_nhds
      refine h1.congr fun R ↦ ?_
      ring
    exact tendsto_const_nhds.div_atTop hshift2
  rw [Metric.tendsto_nhds] at hlim_main hlim_err ⊢
  intro ε hε
  filter_upwards [hlim_main (ε / 2) (half_pos hε), hlim_err (ε / 2) (half_pos hε),
    eventually_gt_atTop (2 * M + 2)] with R hmain herr hR
  rw [Real.dist_eq] at hmain herr ⊢
  have hR_sub : 0 < R - 2 * M - 1 := by linarith
  rw [sub_zero, abs_of_pos (div_pos (by positivity) hR_sub)] at herr
  have hR_sub1 : 0 < d * (R - M - 1) := mul_pos hd (by linarith)
  have hN₁_le_N₂ : N₁ R ≤ N₂ R := Nat.floor_mono (by nlinarith)
  have hfinR : {n : ℤ | |a n| < R}.Finite :=
    (ha.1 (-R) R).subset fun _ hn ↦ ⟨(abs_lt.1 hn).1.le, (abs_lt.1 hn).2.le⟩
  let S : Finset ℤ :=
    have : Fintype {n : ℤ | |a n| < R} := hfinR.fintype
    ({n : ℤ | |a n| < R}).toFinset
  have hmem_S : ∀ n : ℤ, n ∈ S ↔ |a n| < R := by
    intro n
    simp only [S, Set.mem_toFinset, Set.mem_ofPred_eq]
  have hnatAbs_real : ∀ n : ℤ, (n.natAbs : ℝ) = |(n : ℝ)| := by
    intro n
    cases n with
    | ofNat m => simp
    | negSucc m =>
      simp only [Int.natAbs_negSucc, Int.cast_negSucc]
      rw [abs_neg, abs_of_nonneg (by positivity)]
  have hI₁_sub : Finset.Icc (-(N₁ R : ℤ)) (N₁ R : ℤ) ⊆ S := by
    intro n hn
    rw [hmem_S]
    obtain ⟨hn1, hn2⟩ := Finset.mem_Icc.1 hn
    have hnat_le : (n.natAbs : ℝ) ≤ d * (R - M - 1) := by
      have h1 : n.natAbs ≤ N₁ R := by omega
      exact (Nat.cast_le.2 h1).trans (Nat.floor_le hR_sub1.le)
    have habs_n : |(n : ℝ)| ≤ d * (R - M - 1) := (hnatAbs_real n) ▸ hnat_le
    have hφ : -M ≤ a n - (n : ℝ) / d ∧ a n - (n : ℝ) / d ≤ M := abs_le.1 (hM n)
    have hdiv : |(n : ℝ)| / d ≤ R - M - 1 := (div_le_iff₀ hd).2 (by linarith)
    have hdiv_abs : |(n : ℝ) / d| ≤ R - M - 1 := by
      rwa [abs_div, abs_of_pos hd]
    have hdiv_b := abs_le.1 hdiv_abs
    exact abs_lt.2 ⟨by linarith, by linarith⟩
  have hS_sub : S ⊆ Finset.Icc (-(N₂ R : ℤ)) (N₂ R : ℤ) := by
    intro n hn
    rw [hmem_S] at hn
    have hφ : -M ≤ a n - (n : ℝ) / d ∧ a n - (n : ℝ) / d ≤ M := abs_le.1 (hM n)
    have ha_abs := abs_lt.1 hn
    have hdiv_b : |(n : ℝ) / d| < R + M := abs_lt.2 ⟨by linarith, by linarith⟩
    rw [abs_div, abs_of_pos hd, div_lt_iff₀ hd] at hdiv_b
    have hnat_lt : (n.natAbs : ℝ) < d * (R + M) := by
      rw [hnatAbs_real]
      linarith
    have hnat_le : n.natAbs ≤ N₂ R := by
      have hfl := Nat.lt_floor_add_one (d * (R + M))
      have hlt_cast : (n.natAbs : ℝ) < ((N₂ R + 1 : ℕ) : ℝ) := by
        dsimp only [N₂]
        push_cast
        linarith
      have hlt_nat : n.natAbs < N₂ R + 1 := by exact_mod_cast hlt_cast
      omega
    exact Finset.mem_Icc.2 ⟨by omega, by omega⟩
  let I₁ : Finset ℤ := Finset.Icc (-(N₁ R : ℤ)) (N₁ R : ℤ)
  let I₂ : Finset ℤ := Finset.Icc (-(N₂ R : ℤ)) (N₂ R : ℤ)
  have hdiff_sum : (∑ n ∈ S, (a n)⁻¹) - (∑ n ∈ I₁, (a n)⁻¹) = ∑ n ∈ S \ I₁, (a n)⁻¹ :=
    (Finset.sum_sdiff_eq_sub hI₁_sub).symm
  have hcard_sdiff : ((S \ I₁).card : ℝ) ≤ K := by
    have hsub_diff : S \ I₁ ⊆
        Finset.Ico (-(N₂ R : ℤ)) (-(N₁ R : ℤ)) ∪ Finset.Ioc (N₁ R : ℤ) (N₂ R : ℤ) := by
      intro n hn
      obtain ⟨hnS, hnI₁⟩ := Finset.mem_sdiff.1 hn
      obtain ⟨hlow, hhigh⟩ := Finset.mem_Icc.1 (hS_sub hnS)
      simp only [I₁, Finset.mem_Icc, not_and_or, not_le] at hnI₁
      simp only [Finset.mem_union, Finset.mem_Ico, Finset.mem_Ioc]
      rcases hnI₁ with h1 | h2
      · exact Or.inl ⟨hlow, h1⟩
      · exact Or.inr ⟨h2, hhigh⟩
    have hcard_nat : (S \ I₁).card ≤ 2 * (N₂ R - N₁ R) := by
      calc (S \ I₁).card
          ≤ (Finset.Ico (-(N₂ R : ℤ)) (-(N₁ R : ℤ)) ∪ Finset.Ioc (N₁ R : ℤ) (N₂ R : ℤ)).card :=
            Finset.card_le_card hsub_diff
        _ ≤ (Finset.Ico (-(N₂ R : ℤ)) (-(N₁ R : ℤ))).card +
              (Finset.Ioc (N₁ R : ℤ) (N₂ R : ℤ)).card :=
            Finset.card_union_le _ _
        _ = 2 * (N₂ R - N₁ R) := by
            rw [Int.card_Ico, Int.card_Ioc]
            omega
    have hcast_diff : ((N₂ R - N₁ R : ℕ) : ℝ) = (N₂ R : ℝ) - (N₁ R : ℝ) :=
      Nat.cast_sub hN₁_le_N₂
    have hRM : 0 ≤ d * (R + M) := mul_nonneg hd.le (by linarith)
    have hN₂_le : (N₂ R : ℝ) ≤ d * (R + M) := Nat.floor_le hRM
    have hN₁_gt : d * (R - M - 1) - 1 < (N₁ R : ℝ) := by
      linarith [Nat.lt_floor_add_one (d * (R - M - 1))]
    calc ((S \ I₁).card : ℝ)
        ≤ ((2 * (N₂ R - N₁ R) : ℕ) : ℝ) := by exact_mod_cast hcard_nat
      _ = 2 * ((N₂ R : ℝ) - (N₁ R : ℝ)) := by push_cast; rw [hcast_diff]
      _ ≤ 2 * (d * (R + M) - (d * (R - M - 1) - 1)) := by linarith
      _ = K := by dsimp only [K]; ring
  have hterm_le : ∀ n ∈ S \ I₁, |(a n)⁻¹| ≤ 1 / (R - 2 * M - 1) := by
    intro n hn
    obtain ⟨_, hnI₁⟩ := Finset.mem_sdiff.1 hn
    simp only [I₁, Finset.mem_Icc, not_and_or, not_le] at hnI₁
    have hnat_gt : N₁ R < n.natAbs := by omega
    have hnat_ge : (N₁ R : ℝ) + 1 ≤ (n.natAbs : ℝ) := by exact_mod_cast hnat_gt
    have hN₁_gt : d * (R - M - 1) < (N₁ R : ℝ) + 1 := Nat.lt_floor_add_one _
    have habs_n : d * (R - M - 1) < |(n : ℝ)| := by
      rw [← hnatAbs_real]
      exact hN₁_gt.trans_le hnat_ge
    have hdiv : R - M - 1 < |(n : ℝ)| / d := (lt_div_iff₀ hd).2 (by linarith)
    have hdiv_abs : R - M - 1 < |(n : ℝ) / d| := by
      rwa [abs_div, abs_of_pos hd]
    have hφ : -M ≤ a n - (n : ℝ) / d ∧ a n - (n : ℝ) / d ≤ M := abs_le.1 (hM n)
    have ha_low : R - 2 * M - 1 ≤ |a n| := by
      rcases lt_or_ge ((n : ℝ) / d) 0 with hneg | hnonneg
      · rw [abs_of_neg hneg] at hdiv_abs
        have : a n ≤ -(R - 2 * M - 1) := by linarith
        linarith [neg_le_abs (a n)]
      · rw [abs_of_nonneg hnonneg] at hdiv_abs
        have : R - 2 * M - 1 ≤ a n := by linarith
        linarith [le_abs_self (a n)]
    rw [abs_inv, ← one_div]
    exact one_div_le_one_div_of_le hR_sub ha_low
  have hdiff_bound : |(∑ n ∈ S, (a n)⁻¹) - (∑ n ∈ I₁, (a n)⁻¹)| ≤ K / (R - 2 * M - 1) := by
    rw [hdiff_sum]
    calc |∑ n ∈ S \ I₁, (a n)⁻¹|
        ≤ ∑ n ∈ S \ I₁, |(a n)⁻¹| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _n ∈ S \ I₁, (1 / (R - 2 * M - 1)) := Finset.sum_le_sum hterm_le
      _ = ((S \ I₁).card : ℝ) * (1 / (R - 2 * M - 1)) := by simp
      _ ≤ K * (1 / (R - 2 * M - 1)) :=
          mul_le_mul_of_nonneg_right hcard_sdiff (one_div_nonneg.2 hR_sub.le)
      _ = K / (R - 2 * M - 1) := by ring
  calc |(∑ n ∈ S, (a n)⁻¹) - α₀|
      = |((∑ n ∈ S, (a n)⁻¹) - (∑ n ∈ I₁, (a n)⁻¹)) + ((∑ n ∈ I₁, (a n)⁻¹) - α₀)| := by ring_nf
    _ ≤ |(∑ n ∈ S, (a n)⁻¹) - (∑ n ∈ I₁, (a n)⁻¹)| + |(∑ n ∈ I₁, (a n)⁻¹) - α₀| :=
        abs_add_le _ _
    _ < ε / 2 + ε / 2 := add_lt_add_of_le_of_lt (hdiff_bound.trans herr.le) hmain
    _ = ε := add_halves ε

/-- **Corollary 1 (`main.tex:291-295`, principal-value limit):** For any almost periodic multiset
`a : ℤ → ℝ` with `a n ≠ 0` for all `n ∈ ℤ`, the symmetric partial sums
`∑_{|a n| < R} (a n)⁻¹` converge to a finite limit `α₀ : ℝ` as `R → ∞`. -/
theorem corollary1_principal_value {a : ℤ → ℝ} (ha : IsAlmostPeriodicMultiset a)
    (hzero : ∀ n : ℤ, a n ≠ 0) :
    ∃ α₀ : ℝ, Filter.Tendsto
      (fun R : ℝ ↦
        have : Fintype {n : ℤ | |a n| < R} :=
          ((ha.1 (-R) R).subset fun _ hn ↦ ⟨(abs_lt.1 hn).1.le, (abs_lt.1 hn).2.le⟩).fintype
        ∑ n ∈ ({n : ℤ | |a n| < R}).toFinset, (a n)⁻¹)
      Filter.atTop (𝓝 α₀) := by
  obtain ⟨π, hmono⟩ := ha.exists_perm_monotone
  have ha' : IsAlmostPeriodicMultiset (a ∘ π) := (isAlmostPeriodicMultiset_comp_perm π).2 ha
  have hzero' : ∀ n : ℤ, (a ∘ π) n ≠ 0 := fun n ↦ hzero (π n)
  obtain ⟨α₀, hlim⟩ := corollary1_principal_value_of_monotone ha' hmono hzero'
  refine ⟨α₀, hlim.congr fun R ↦ ?_⟩
  refine Finset.sum_equiv π (fun n ↦ ?_) (fun _ _ ↦ rfl)
  simp only [Set.mem_toFinset, Set.mem_ofPred_eq, Function.comp_apply]

end
end Papers.arxiv_2308_07585
