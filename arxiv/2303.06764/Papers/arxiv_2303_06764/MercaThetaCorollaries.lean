module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cristina Ballantine, "Combinatorial proofs
   of theorems of Merca on the sum of different parts congruent to $r$ modulo $m$ in all
   partitions of $n$", arXiv:2303.06764v2 (arXiv:2303.06764), https://arxiv.org/abs/2303.06764v2.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_06764.QSeriesIdentities

import TauCeti.Combinatorics.Enumerative.Partition.Small

/-!
# Merca's Theta-Series Corollaries 4.2, 4.4(i), 4.6, 4.7(i), 4.9, and 4.10

Formalization under standard Lean axioms of Merca's Corollaries 4.2, 4.4(i), 4.6, 4.7(i), 4.9,
and 4.10 and Ballantine's $(n = 10, m = 3)$ non-divisibility remark from Section 2 of
`arXiv:2303.06764v2` (`arXiv:2303.06764`).

## Main declarations

- **Merca's Corollaries 4.2, 4.4(i), 4.6, 4.7(i), 4.9, and 4.10**: `merc_cor_4_2`, `merc_cor_4_4`,
  `merc_cor_4_6`, `merc_cor_4_7`, `merc_cor_4_9`, and `merc_cor_4_10`.
- **Ballantine's $(n = 10, m = 3)$ remark on Mahanta–Saikia Corollary 2.13**:
  `merc_cor_4_10_example_10_3`, verifying that $3 \nmid 10$ and both sides of the $j = 0$-based
  Corollary 4.10 evaluate to $2$ (whereas starting at $j = 1$ differs from $2$).
- **Compiled-source discrepancy counterexamples**: `erratum_cor_4_7_spurious_r`,
  `erratum_cor_4_9_lower_limit`, and `erratum_cor_4_10_lower_limit`.

## Source correspondence

Corresponds to Section 2 (, , , ,
, , and the post- remark) of
`main.tex` (`arXiv:2303.06764v2`, `arXiv:2303.06764`).

## Formalization Notes

1. Corollary 4.7(i) prints a spurious $-r$ in the right-hand argument
   $n - mj - r$ (`erratum_cor_4_7_spurious_r` at $m = 2, r = 1, n = 2$, where $1 \neq 0$).
2. Corollary 4.9 starts the left-hand sum at $j = 1$ instead of $j = 0$,
   omitting the $j = 0$ term $a_{r,m}(n)$ (`erratum_cor_4_9_lower_limit` at $m = 2, r = 1, n = 1$,
   where $0 \neq 1$).
3. Corollary 4.10 starts the left-hand sum at $j = 1$ instead of $j = 0$,
   omitting the $j = 0$ term $s_m(n)$ (`erratum_cor_4_10_lower_limit` at $m = 1, n = 3$, where
   $-3 \neq 4$, and confirmed by the author's own $(n = 10, m = 3)$ value $2$ in
   `merc_cor_4_10_example_10_3`).
-/

public section

open scoped BigOperators Finset PowerSeries

namespace Papers.arxiv_2303_06764

/-! ### Merca's Corollaries 4.2, 4.4(i), 4.6, 4.7(i), 4.9, and 4.10 -/

private lemma finsum_int_even_eq_zero_add_two_mul (H : ℤ → ℤ) (N : ℕ)
    (heven : ∀ j : ℕ, H (-(j : ℤ)) = H (j : ℤ))
    (hsupp : ∀ k : ℤ, (N : ℤ) < |k| → H k = 0) :
    (∑ᶠ k : ℤ, H k) = H 0 + 2 * ∑ j ∈ Finset.Icc 1 N, H j := by
  rw [Int.finsum_eq_sum_Icc_symm hsupp]
  have hsplit : Finset.Icc (-(N : ℤ)) N =
      insert (0 : ℤ) ((Finset.Icc 1 N).image (fun j : ℕ ↦ (j : ℤ)) ∪
        (Finset.Icc 1 N).image (fun j : ℕ ↦ -(j : ℤ))) := by
    ext k
    simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_union, Finset.mem_image]
    constructor
    · intro hk
      rcases lt_trichotomy k 0 with hk0 | rfl | hk0
      · right; right
        exact ⟨(-k).toNat, ⟨by omega, by omega⟩, by omega⟩
      · left; rfl
      · right; left
        exact ⟨k.toNat, ⟨by omega, by omega⟩, by omega⟩
    · rintro (rfl | ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩) <;> omega
  have hnotmem : (0 : ℤ) ∉ (Finset.Icc 1 N).image (fun j : ℕ ↦ (j : ℤ)) ∪
      (Finset.Icc 1 N).image (fun j : ℕ ↦ -(j : ℤ)) := by
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_Icc, not_or, not_exists, not_and]
    constructor <;> intro j hj <;> omega
  have hdisj : Disjoint ((Finset.Icc 1 N).image (fun j : ℕ ↦ (j : ℤ)))
      ((Finset.Icc 1 N).image (fun j : ℕ ↦ -(j : ℤ))) := by
    rw [Finset.disjoint_left]
    simp only [Finset.mem_image, Finset.mem_Icc]
    rintro k ⟨j₁, hj₁, rfl⟩ ⟨j₂, hj₂, h⟩
    omega
  rw [hsplit, Finset.sum_insert hnotmem, Finset.sum_union hdisj,
    Finset.sum_image (fun a _ b _ h ↦ Nat.cast_injective h),
    Finset.sum_image (fun a _ b _ h ↦ Nat.cast_injective (neg_inj.mp h))]
  have hneg : (∑ x ∈ Finset.Icc 1 N, H (-(x : ℤ))) = ∑ x ∈ Finset.Icc 1 N, H x :=
    Finset.sum_congr rfl fun j _ ↦ heven j
  rw [hneg, two_mul]

private lemma sum_fin_succ_eq_zero_add_two_mul (F : ℕ → ℤ) (a n m : ℕ) :
    (∑ i : Fin (n + 1),
      (if (i : ℕ) = 0 then (1 : ℤ) else 2 * (-1 : ℤ) ^ (i : ℕ)) *
        Int.extendZero F
          ((m : ℤ) - ((if (i : ℕ) = 0 then 0 else a * (i : ℕ) ^ 2 : ℕ) : ℤ))) =
      F m + 2 * ∑ j ∈ Finset.Icc 1 n,
        (-1 : ℤ) ^ j * Int.extendZero F ((m : ℤ) - ((a * j ^ 2 : ℕ) : ℤ)) := by
  rw [Fin.sum_univ_succ]
  simp only [Fin.val_zero, ↓reduceIte, CharP.cast_eq_zero, sub_zero,
    Int.extendZero_of_nonneg _ (Int.natCast_nonneg m), Int.toNat_natCast, one_mul,
    Fin.val_succ, Nat.succ_ne_zero]
  simp_rw [mul_assoc]
  rw [← Finset.mul_sum]
  refine congrArg (fun x ↦ F m + 2 * x)
    (Finset.sum_nbij (fun j : Fin n ↦ (j : ℕ) + 1) ?_ ?_ ?_ fun _ _ ↦ rfl)
  · intro j _
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  · intro j₁ _ j₂ _ h
    dsimp at h
    exact Fin.ext (by omega)
  · intro k hk
    rw [Finset.mem_coe, Finset.mem_Icc] at hk
    exact ⟨⟨k - 1, by omega⟩, Finset.mem_univ _, by dsimp; omega⟩

private lemma fin_sq_recurrence (a : ℕ) (ha : 1 ≤ a) (g : ℕ → ℤ)
    (hg : ∀ N : ℕ, (∑ᶠ k : ℤ, k.negOnePow •
      Int.extendZero (fun m ↦ (Fintype.card m.Partition : ℤ)) ((N : ℤ) - (a : ℤ) * k ^ 2)) =
      g N) (n N : ℕ) (hNn : N ≤ n) :
    ∑ i : Fin (n + 1),
      (if (i : ℕ) = 0 then (1 : ℤ) else 2 * (-1 : ℤ) ^ (i : ℕ)) *
        Int.extendZero (fun k ↦ (Fintype.card k.Partition : ℤ))
          ((N : ℤ) - ((if (i : ℕ) = 0 then 0 else a * (i : ℕ) ^ 2 : ℕ) : ℤ)) = g N := by
  let F : ℕ → ℤ := fun m ↦ (Fintype.card m.Partition : ℤ)
  have h1 := sum_fin_succ_eq_zero_add_two_mul F a n N
  have hsub : (∑ j ∈ Finset.Icc 1 n,
        (-1 : ℤ) ^ j * Int.extendZero F ((N : ℤ) - ((a * j ^ 2 : ℕ) : ℤ))) =
      ∑ j ∈ Finset.Icc 1 N,
        (-1 : ℤ) ^ j * Int.extendZero F ((N : ℤ) - ((a * j ^ 2 : ℕ) : ℤ)) := by
    refine (Finset.sum_subset (Finset.Icc_subset_Icc_right hNn) fun j hj hnmem ↦ ?_).symm
    rw [Finset.mem_Icc] at hj hnmem
    have hNj : N < j := by omega
    have hlt : N < a * j ^ 2 := by nlinarith
    rw [Int.extendZero_of_neg _ (by omega), mul_zero]
  let H : ℤ → ℤ := fun k ↦ k.negOnePow • Int.extendZero F ((N : ℤ) - (a : ℤ) * k ^ 2)
  have heven : ∀ j : ℕ, H (-(j : ℤ)) = H (j : ℤ) := fun j ↦ by
    simp [H]
  have hsupp : ∀ k : ℤ, (N : ℤ) < |k| → H k = 0 := fun k hk ↦ by
    dsimp [H]
    have hkn : N < k.natAbs := Int.ofNat_lt.mp (by simpa [Int.natCast_natAbs] using hk)
    have hlt : N < a * k.natAbs ^ 2 := by nlinarith
    have hsq : (a : ℤ) * k ^ 2 = ((a * k.natAbs ^ 2 : ℕ) : ℤ) := by
      rw [← Int.natAbs_sq k]
      push_cast
      rfl
    rw [hsq, Int.extendZero_of_neg _ (by omega), smul_zero]
  have hbilat := finsum_int_even_eq_zero_add_two_mul H N heven hsupp
  have hH0 : H 0 = F N := by
    simp [H]
  have hHj : ∀ j : ℕ, H (j : ℤ) =
      (-1 : ℤ) ^ j * Int.extendZero F ((N : ℤ) - ((a * j ^ 2 : ℕ) : ℤ)) := fun j ↦ by
    simp only [H]
    congr 2
  rw [h1, hsub]
  simp_rw [← hHj, ← hH0, ← hbilat]
  exact hg N

private lemma congruentPartSum_sq_transfer (a : ℕ) (ha : 1 ≤ a) (g : ℕ → ℤ)
    (hg : ∀ N : ℕ, (∑ᶠ k : ℤ, k.negOnePow •
      Int.extendZero (fun m ↦ (Fintype.card m.Partition : ℤ)) ((N : ℤ) - (a : ℤ) * k ^ 2)) =
      g N) {m r : ℕ} (hrm : r < m) (n : ℕ) :
    (congruentPartSum r m n : ℤ) +
      2 * ∑ᶠ j ∈ Set.Ici (1 : ℕ), (-1 : ℤ) ^ j *
        Int.extendZero (fun k ↦ (congruentPartSum r m k : ℤ)) ((n : ℤ) - ((a * j ^ 2 : ℕ) : ℤ)) =
      ∑ᶠ j : ℕ, ((m * j + r : ℕ) : ℤ) *
        Int.extendZero g ((n : ℤ) - ((m * j + r : ℕ) : ℤ)) := by
  let F : ℕ → ℤ := fun k ↦ (congruentPartSum r m k : ℤ)
  have htr := congruentPartSum_linear_transfer (Finset.univ : Finset (Fin (n + 1)))
    (fun i ↦ if (i : ℕ) = 0 then (1 : ℤ) else 2 * (-1 : ℤ) ^ (i : ℕ))
    (fun i ↦ if (i : ℕ) = 0 then 0 else a * (i : ℕ) ^ 2)
    g hrm n (fin_sq_recurrence a ha g hg n)
  rw [sum_fin_succ_eq_zero_add_two_mul F a n n] at htr
  have hici : (∑ᶠ j ∈ Set.Ici (1 : ℕ), (-1 : ℤ) ^ j *
        Int.extendZero F ((n : ℤ) - ((a * j ^ 2 : ℕ) : ℤ))) =
      ∑ j ∈ Finset.Icc 1 n, (-1 : ℤ) ^ j *
        Int.extendZero F ((n : ℤ) - ((a * j ^ 2 : ℕ) : ℤ)) := by
    simpa only [zsmul_eq_mul, Int.cast_id] using
      finsum_ici_one_extendZero_sub_eq_sum_Icc (fun j : ℕ ↦ (-1 : ℤ) ^ j) F
        (d := fun j ↦ a * j ^ 2) (n := n) (N := n) fun j hj ↦ by nlinarith
  rw [hici]
  exact htr

private lemma frequentPartSum_sq_transfer (a : ℕ) (ha : 1 ≤ a) (g : ℕ → ℤ)
    (hg : ∀ N : ℕ, (∑ᶠ k : ℤ, k.negOnePow •
      Int.extendZero (fun m ↦ (Fintype.card m.Partition : ℤ)) ((N : ℤ) - (a : ℤ) * k ^ 2)) =
      g N) {m : ℕ} (hm : 0 < m) (n : ℕ) :
    (frequentPartSum m n : ℤ) +
      2 * ∑ᶠ j ∈ Set.Ici (1 : ℕ), (-1 : ℤ) ^ j *
        Int.extendZero (fun k ↦ (frequentPartSum m k : ℤ)) ((n : ℤ) - ((a * j ^ 2 : ℕ) : ℤ)) =
      ∑ᶠ j : ℕ, (j : ℤ) * Int.extendZero g ((n : ℤ) - ((m * j : ℕ) : ℤ)) := by
  let F : ℕ → ℤ := fun k ↦ (frequentPartSum m k : ℤ)
  have htr := frequentPartSum_linear_transfer (Finset.univ : Finset (Fin (n + 1)))
    (fun i ↦ if (i : ℕ) = 0 then (1 : ℤ) else 2 * (-1 : ℤ) ^ (i : ℕ))
    (fun i ↦ if (i : ℕ) = 0 then 0 else a * (i : ℕ) ^ 2)
    g hm n (fin_sq_recurrence a ha g hg n)
  rw [sum_fin_succ_eq_zero_add_two_mul F a n n] at htr
  have hici : (∑ᶠ j ∈ Set.Ici (1 : ℕ), (-1 : ℤ) ^ j *
        Int.extendZero F ((n : ℤ) - ((a * j ^ 2 : ℕ) : ℤ))) =
      ∑ j ∈ Finset.Icc 1 n, (-1 : ℤ) ^ j *
        Int.extendZero F ((n : ℤ) - ((a * j ^ 2 : ℕ) : ℤ)) := by
    simpa only [zsmul_eq_mul, Int.cast_id] using
      finsum_ici_one_extendZero_sub_eq_sum_Icc (fun j : ℕ ↦ (-1 : ℤ) ^ j) F
        (d := fun j ↦ a * j ^ 2) (n := n) (N := n) fun j hj ↦ by nlinarith
  rw [hici]
  exact htr

private lemma recurrence_one_sq (N : ℕ) :
    (∑ᶠ k : ℤ, k.negOnePow •
      Int.extendZero (fun m ↦ (Fintype.card m.Partition : ℤ)) ((N : ℤ) - (1 : ℕ) * k ^ 2)) =
      parityDiffPartitionCount N := by
  have h := PowerSeries.coeff_mul_rescale_neg_one_ramanujanPhi (Nat.Partition.partitionSeries ℤ) N
  rw [partitionSeries_mul_rescale_neg_one_ramanujanPhi, coeff_parityDiffSeries, Int.cast_id] at h
  simpa only [Nat.cast_one, one_mul, Nat.Partition.coeff_partitionSeries, Int.cast_id] using h.symm

private lemma recurrence_two_sq (N : ℕ) :
    (∑ᶠ k : ℤ, k.negOnePow •
      Int.extendZero (fun m ↦ (Fintype.card m.Partition : ℤ)) ((N : ℤ) - (2 : ℕ) * k ^ 2)) =
      (oddDistinctsCount N : ℤ) := by
  have h := PowerSeries.coeff_mul_expand_two_rescale_neg_one_ramanujanPhi
    (Nat.Partition.partitionSeries ℤ) N
  rw [partitionSeries_mul_expand_two_rescale_neg_one_ramanujanPhi,
    Nat.Partition.coeff_oddDistinctsSeries, ← oddDistinctsCount_def] at h
  simpa only [Nat.cast_ofNat, Nat.Partition.coeff_partitionSeries, Int.cast_id] using h.symm

private lemma two_mul_tri_nat (k : ℕ) : 2 * (k * (k + 1) / 2) = k * (k + 1) :=
  Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_succ_self k))

private lemma le_tri_nat (k : ℕ) : k ≤ k * (k + 1) / 2 := by
  have := two_mul_tri_nat k
  rcases k with _ | _ <;> [simp; nlinarith]

private lemma range_tri_recurrence (n N : ℕ) (hNn : N ≤ n) :
    ∑ j ∈ Finset.range (n + 1), (-1 : ℤ) ^ (j * (j + 1) / 2) *
      Int.extendZero (fun k ↦ (Fintype.card k.Partition : ℤ))
        ((N : ℤ) - ((j * (j + 1) / 2 : ℕ) : ℤ)) =
      halfDistinctsCount (N : ℤ) := by
  have h := PowerSeries.coeff_mul_signedTriangularSeries (Nat.Partition.partitionSeries ℤ) N
  rw [partitionSeries_mul_signedTriangularSeries] at h
  have hrhs : (PowerSeries.expand 2 (NeZero.ne 2) (Nat.Partition.distinctsSeries ℤ)).coeff N =
      halfDistinctsCount (N : ℤ) := by
    rw [PowerSeries.coeff_expand 2 (NeZero.ne 2)]
    split_ifs with h2
    · obtain ⟨m, rfl⟩ := h2
      rw [Nat.Partition.coeff_distinctsSeries, ← distinctsCount_def,
        Nat.mul_div_cancel_left m Nat.two_pos, Nat.cast_mul, Nat.cast_ofNat,
        halfDistinctsCount_two_mul]
    · rw [halfDistinctsCount_def, ite_eq_right]
      rintro ⟨_, ⟨m, hm⟩⟩
      exact h2 ⟨m.toNat, by omega⟩
  rw [hrhs] at h
  have hterm : ∀ k : ℕ,
      (Int.ceilHalf (k : ℤ)).negOnePow •
        Int.extendZero (fun m ↦ (Nat.Partition.partitionSeries ℤ).coeff m)
          ((N : ℤ) - ((k * (k + 1) / 2 : ℕ) : ℤ)) =
      (-1 : ℤ) ^ (k * (k + 1) / 2) *
        Int.extendZero (fun m ↦ (Fintype.card m.Partition : ℤ))
          ((N : ℤ) - ((k * (k + 1) / 2 : ℕ) : ℤ)) := fun k ↦ by
    rw [Units.smul_def, zsmul_eq_mul, Int.cast_id, Int.negOnePow_ceilHalf_eq_negOnePow_tri]
    rw [← @Int.cast_id (((((k * (k + 1) / 2 : ℕ) : ℤ).negOnePow) : ℤ)), Int.coe_negOnePow,
      Int.natAbs_natCast]
    simp only [Nat.Partition.coeff_partitionSeries]
  simp_rw [hterm] at h
  rw [Int.finsum_eq_sum_range] at h
  · exact h.symm
  · intro k hk
    have hlt : N < k * (k + 1) / 2 := lt_of_lt_of_le (by omega) (le_tri_nat k)
    rw [Int.extendZero_of_neg _ (by omega), mul_zero]

private lemma extendZero_halfDistinctsCount (z : ℤ) :
    Int.extendZero (fun k : ℕ ↦ halfDistinctsCount (k : ℤ)) z = halfDistinctsCount z := by
  rcases le_or_gt 0 z with hz | hz
  · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hz
    rw [Int.extendZero_of_nonneg _ (Int.natCast_nonneg n), Int.toNat_natCast]
  · rw [Int.extendZero_of_neg _ hz, halfDistinctsCount_neg hz]

/-- Square-shift recurrence for congruent distinct part sums: for $0 \le r < m$ and $n \ge 0$,
$a_{r,m}(n) + 2 \sum_{j=1}^\infty (-1)^j a_{r,m}(n - j^2) =
\sum_{j=0}^\infty (mj + r) p_{e,o}(n - mj - r)$. -/
theorem merc_cor_4_2 {m r : ℕ} (hrm : r < m) (n : ℕ) :
    (congruentPartSum r m n : ℤ) +
      2 * ∑ᶠ j ∈ Set.Ici (1 : ℕ), (-1 : ℤ) ^ j *
        Int.extendZero (fun k ↦ (congruentPartSum r m k : ℤ)) ((n : ℤ) - ((j ^ 2 : ℕ) : ℤ)) =
      ∑ᶠ j : ℕ, ((m * j + r : ℕ) : ℤ) *
        Int.extendZero parityDiffPartitionCount ((n : ℤ) - ((m * j + r : ℕ) : ℤ)) := by
  simpa only [one_mul] using
    congruentPartSum_sq_transfer 1 Nat.one_pos parityDiffPartitionCount recurrence_one_sq hrm n

/-- Square-shift recurrence for frequent distinct part sums: for $m > 0$ and $n \ge 0$,
$s_m(n) + 2 \sum_{j=1}^\infty (-1)^j s_m(n - j^2) = \sum_{j=0}^\infty j p_{e,o}(n - mj)$. -/
theorem merc_cor_4_4 {m : ℕ} (hm : 0 < m) (n : ℕ) :
    (frequentPartSum m n : ℤ) +
      2 * ∑ᶠ j ∈ Set.Ici (1 : ℕ), (-1 : ℤ) ^ j *
        Int.extendZero (fun k ↦ (frequentPartSum m k : ℤ)) ((n : ℤ) - ((j ^ 2 : ℕ) : ℤ)) =
      ∑ᶠ j : ℕ, (j : ℤ) *
        Int.extendZero parityDiffPartitionCount ((n : ℤ) - ((m * j : ℕ) : ℤ)) := by
  simpa only [one_mul] using
    frequentPartSum_sq_transfer 1 Nat.one_pos parityDiffPartitionCount recurrence_one_sq hm n

/-- Double-square-shift recurrence for congruent distinct part sums: for $0 \le r < m$ and
$n \ge 0$, $a_{r,m}(n) + 2 \sum_{j=1}^\infty (-1)^j a_{r,m}(n - 2j^2) =
\sum_{j=0}^\infty (mj + r) q_{\mathrm{odd}}(n - mj - r)$. -/
theorem merc_cor_4_6 {m r : ℕ} (hrm : r < m) (n : ℕ) :
    (congruentPartSum r m n : ℤ) +
      2 * ∑ᶠ j ∈ Set.Ici (1 : ℕ), (-1 : ℤ) ^ j *
        Int.extendZero (fun k ↦ (congruentPartSum r m k : ℤ)) ((n : ℤ) - ((2 * j ^ 2 : ℕ) : ℤ)) =
      ∑ᶠ j : ℕ, ((m * j + r : ℕ) : ℤ) *
        Int.extendZero (fun k ↦ (oddDistinctsCount k : ℤ)) ((n : ℤ) - ((m * j + r : ℕ) : ℤ)) :=
  congruentPartSum_sq_transfer 2 (by omega) (fun k ↦ (oddDistinctsCount k : ℤ))
    recurrence_two_sq hrm n

/-- Double-square-shift recurrence for frequent distinct part sums: for $m > 0$ and $n \ge 0$,
$s_m(n) + 2 \sum_{j=1}^\infty (-1)^j s_m(n - 2j^2) =
\sum_{j=0}^\infty j q_{\mathrm{odd}}(n - mj)$. -/
theorem merc_cor_4_7 {m : ℕ} (hm : 0 < m) (n : ℕ) :
    (frequentPartSum m n : ℤ) +
      2 * ∑ᶠ j ∈ Set.Ici (1 : ℕ), (-1 : ℤ) ^ j *
        Int.extendZero (fun k ↦ (frequentPartSum m k : ℤ)) ((n : ℤ) - ((2 * j ^ 2 : ℕ) : ℤ)) =
      ∑ᶠ j : ℕ, (j : ℤ) *
        Int.extendZero (fun k ↦ (oddDistinctsCount k : ℤ)) ((n : ℤ) - ((m * j : ℕ) : ℤ)) :=
  frequentPartSum_sq_transfer 2 (by omega) (fun k ↦ (oddDistinctsCount k : ℤ))
    recurrence_two_sq hm n

/-- Signed-triangular recurrence for congruent distinct part sums: for $0 \le r < m$ and
$n \ge 0$, $\sum_{j=0}^\infty (-1)^{j(j+1)/2} a_{r,m}(n - j(j+1)/2) =
\sum_{j=0}^\infty (mj + r) q\left(\frac{n - mj - r}{2}\right)$. -/
theorem merc_cor_4_9 {m r : ℕ} (hrm : r < m) (n : ℕ) :
    ∑ᶠ j : ℕ, (-1 : ℤ) ^ (j * (j + 1) / 2) *
      Int.extendZero (fun k ↦ (congruentPartSum r m k : ℤ))
        ((n : ℤ) - ((j * (j + 1) / 2 : ℕ) : ℤ)) =
      ∑ᶠ j : ℕ, ((m * j + r : ℕ) : ℤ) * halfDistinctsCount ((n : ℤ) - ((m * j + r : ℕ) : ℤ)) := by
  have htr := congruentPartSum_linear_transfer (Finset.range (n + 1))
    (fun j ↦ (-1 : ℤ) ^ (j * (j + 1) / 2)) (fun j ↦ j * (j + 1) / 2)
    (fun k ↦ halfDistinctsCount (k : ℤ)) hrm n (range_tri_recurrence n)
  simp_rw [extendZero_halfDistinctsCount] at htr
  rw [← htr, Int.finsum_eq_sum_range]
  intro j hj
  have hlt : n < j * (j + 1) / 2 := lt_of_lt_of_le (by omega) (le_tri_nat j)
  rw [Int.extendZero_of_neg _ (by omega), mul_zero]

/-- Signed-triangular recurrence for frequent distinct part sums: for $m > 0$ and $n \ge 0$,
$\sum_{j=0}^\infty (-1)^{j(j+1)/2} s_m(n - j(j+1)/2) =
\sum_{j=0}^\infty j q\left(\frac{n - mj}{2}\right)$. -/
theorem merc_cor_4_10 {m : ℕ} (hm : 0 < m) (n : ℕ) :
    ∑ᶠ j : ℕ, (-1 : ℤ) ^ (j * (j + 1) / 2) *
      Int.extendZero (fun k ↦ (frequentPartSum m k : ℤ))
        ((n : ℤ) - ((j * (j + 1) / 2 : ℕ) : ℤ)) =
      ∑ᶠ j : ℕ, (j : ℤ) * halfDistinctsCount ((n : ℤ) - ((m * j : ℕ) : ℤ)) := by
  have htr := frequentPartSum_linear_transfer (Finset.range (n + 1))
    (fun j ↦ (-1 : ℤ) ^ (j * (j + 1) / 2)) (fun j ↦ j * (j + 1) / 2)
    (fun k ↦ halfDistinctsCount (k : ℤ)) hm n (range_tri_recurrence n)
  simp_rw [extendZero_halfDistinctsCount] at htr
  rw [← htr, Int.finsum_eq_sum_range]
  intro j hj
  have hlt : n < j * (j + 1) / 2 := lt_of_lt_of_le (by omega) (le_tri_nat j)
  rw [Int.extendZero_of_neg _ (by omega), mul_zero]

/-! ### Ballantine's $(n = 10, m = 3)$ Remark and Compiled-Source Discrepancy Counterexamples -/

private lemma partition_one_parts (p : Nat.Partition 1) : p.parts = {1} := by
  have hs := Multiset.pairwise_sort p.parts (· ≥ ·)
  have hp : ∀ x ∈ p.parts.sort (· ≥ ·), 0 < x := fun _ hx ↦ p.parts_pos (by simpa using hx)
  have hsum : (p.parts.sort (· ≥ ·)).sum = 1 := by
    rw [← Multiset.sum_coe, Multiset.sort_eq, p.parts_sum]
  have hsort : p.parts.sort (· ≥ ·) = [1] := by
    generalize p.parts.sort (· ≥ ·) = w at hs hp hsum
    rcases w with _ | ⟨a, _ | ⟨b, t⟩⟩ <;> simp_all ; omega
  rw [← Multiset.sort_eq p.parts (· ≥ ·), hsort]
  rfl

private theorem univ_partition_one :
    (Finset.univ : Finset (Nat.Partition 1)) = {Nat.Partition.indiscrete 1} := by
  ext p
  simp only [Finset.mem_univ, Finset.mem_singleton, Nat.Partition.ext_iff, partition_one_parts p,
    Nat.Partition.indiscrete_parts one_ne_zero]

private theorem distinctsCount_one : distinctsCount 1 = 1 := by
  rw [distinctsCount_def]
  have hset : Nat.Partition.distincts 1 = {Nat.Partition.indiscrete 1} := by
    ext p
    simp [Nat.Partition.distincts, Nat.Partition.ext_iff]
  rw [hset, Finset.card_singleton]

private def partTwo : Nat.Partition 2 :=
  { parts := {2}, parts_pos := by simp, parts_sum := by simp }

private def partOneOne : Nat.Partition 2 :=
  { parts := {1, 1}, parts_pos := by simp, parts_sum := by simp }

private theorem partition_two_eq (p : Nat.Partition 2) : p = partTwo ∨ p = partOneOne := by
  have hs := Multiset.pairwise_sort p.parts (· ≥ ·)
  have hp : ∀ x ∈ p.parts.sort (· ≥ ·), 0 < x := fun _ hx ↦ p.parts_pos (by simpa using hx)
  have hsum : (p.parts.sort (· ≥ ·)).sum = 2 := by
    rw [← Multiset.sum_coe, Multiset.sort_eq, p.parts_sum]
  have hsort : p.parts.sort (· ≥ ·) = [2] ∨ p.parts.sort (· ≥ ·) = [1, 1] := by
    generalize p.parts.sort (· ≥ ·) = w at hs hp hsum
    rcases w with _ | ⟨a, _ | ⟨b, _ | ⟨c, t⟩⟩⟩ <;> simp_all <;> omega
  rcases hsort with h | h
  · left; ext1; rw [← Multiset.sort_eq p.parts (· ≥ ·), h]; rfl
  · right; ext1; rw [← Multiset.sort_eq p.parts (· ≥ ·), h]; rfl

private theorem univ_partition_two :
    (Finset.univ : Finset (Nat.Partition 2)) = {partTwo, partOneOne} := by
  ext p
  simpa using partition_two_eq p

private theorem part_two_ne : partTwo ≠ partOneOne := fun h ↦ by
  have hc := congrArg (fun p : Nat.Partition 2 ↦ p.parts.card) h
  simp [partTwo, partOneOne] at hc

private theorem distinctsCount_two : distinctsCount 2 = 1 := by
  rw [distinctsCount_def]
  have hset : Nat.Partition.distincts 2 = {partTwo} := by
    ext p
    rcases partition_two_eq p with rfl | rfl
    · simp [Nat.Partition.distincts, partTwo]
    · simp only [Finset.mem_singleton, part_two_ne.symm, iff_false]
      simp [Nat.Partition.distincts, partOneOne]
  rw [hset, Finset.card_singleton]

private theorem frequentPartSum_two_two : frequentPartSum 2 2 = 1 := by
  rw [frequentPartSum_def, univ_partition_two, Finset.sum_pair part_two_ne]
  decide

private theorem frequentPartSum_one_two : frequentPartSum 1 2 = 3 := by
  rw [frequentPartSum_def, univ_partition_two, Finset.sum_pair part_two_ne]
  decide

/-- Concrete evaluation at $(n, m) = (10, 3)$: $3 \nmid 10$, both sides of the $j = 0$-based
signed-triangular recurrence for $s_3(10)$ equal $2$ (nonzero despite $3 \nmid 10$), whereas
starting the left-hand sum at $j = 1$ strictly differs from $2$. -/
theorem merc_cor_4_10_example_10_3 :
    ¬ (3 ∣ 10) ∧
    (∑ᶠ j : ℕ, (-1 : ℤ) ^ (j * (j + 1) / 2) *
      Int.extendZero (fun k ↦ (frequentPartSum 3 k : ℤ))
        (((10 : ℕ) : ℤ) - ((j * (j + 1) / 2 : ℕ) : ℤ)) = 2) ∧
    (∑ᶠ j : ℕ, (j : ℤ) * halfDistinctsCount (((10 : ℕ) : ℤ) - ((3 * j : ℕ) : ℤ)) = 2) ∧
    (∑ᶠ j ∈ Set.Ici (1 : ℕ), (-1 : ℤ) ^ (j * (j + 1) / 2) *
      Int.extendZero (fun k ↦ (frequentPartSum 3 k : ℤ))
        (((10 : ℕ) : ℤ) - ((j * (j + 1) / 2 : ℕ) : ℤ)) ≠ 2) := by
  have hrhs : (∑ᶠ j : ℕ, (j : ℤ) *
      halfDistinctsCount (((10 : ℕ) : ℤ) - ((3 * j : ℕ) : ℤ))) = 2 := by
    rw [Int.finsum_eq_sum_range (B := 4)]
    · simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
      rw [show (Nat.cast 10 : ℤ) - (Nat.cast 3 : ℤ) = 2 * ((3 : ℕ) : ℤ) + 1 by norm_num,
        halfDistinctsCount_two_mul_add_one,
        show (Nat.cast 10 : ℤ) - (Nat.cast 6 : ℤ) = 2 * ((2 : ℕ) : ℤ) by norm_num,
        halfDistinctsCount_two_mul, distinctsCount_two,
        show (Nat.cast 10 : ℤ) - (Nat.cast 9 : ℤ) = 2 * ((0 : ℕ) : ℤ) + 1 by norm_num,
        halfDistinctsCount_two_mul_add_one]
      norm_num
    · intro j hj
      rw [halfDistinctsCount_neg (by omega), mul_zero]
  have hlhs : (∑ᶠ j : ℕ, (-1 : ℤ) ^ (j * (j + 1) / 2) *
      Int.extendZero (fun k ↦ (frequentPartSum 3 k : ℤ))
        (((10 : ℕ) : ℤ) - ((j * (j + 1) / 2 : ℕ) : ℤ))) = 2 :=
    (merc_cor_4_10 (m := 3) (by omega) 10).trans hrhs
  refine ⟨by omega, hlhs, hrhs, ?_⟩
  have hpos : 0 < frequentPartSum 3 10 := by
    rw [frequentPartSum_def]
    let p₀ : Nat.Partition 10 := TauCeti.Nat.Partition.ones 10
    have hp₀ : 0 < ∑ a ∈ p₀.parts.toFinset.filter (3 ≤ p₀.parts.count ·), a := by
      have hmem : 1 ∈ p₀.parts.toFinset.filter (3 ≤ p₀.parts.count ·) := by
        simp [p₀, TauCeti.Nat.Partition.ones_parts]
      exact lt_of_lt_of_le Nat.one_pos
        (Finset.single_le_sum (f := fun a : ℕ ↦ a) (fun _ _ ↦ Nat.zero_le _) hmem)
    exact lt_of_lt_of_le hp₀
      (Finset.single_le_sum
        (f := fun p : Nat.Partition 10 ↦ ∑ a ∈ p.parts.toFinset.filter (3 ≤ p.parts.count ·), a)
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ p₀))
  have hsplit : (∑ᶠ j : ℕ, (-1 : ℤ) ^ (j * (j + 1) / 2) *
      Int.extendZero (fun k ↦ (frequentPartSum 3 k : ℤ))
        (((10 : ℕ) : ℤ) - ((j * (j + 1) / 2 : ℕ) : ℤ))) =
      (frequentPartSum 3 10 : ℤ) +
        ∑ᶠ j ∈ Set.Ici (1 : ℕ), (-1 : ℤ) ^ (j * (j + 1) / 2) *
          Int.extendZero (fun k ↦ (frequentPartSum 3 k : ℤ))
            (((10 : ℕ) : ℤ) - ((j * (j + 1) / 2 : ℕ) : ℤ)) := by
    let g : ℕ → ℤ := fun j ↦ (-1 : ℤ) ^ (j * (j + 1) / 2) *
      Int.extendZero (fun k ↦ (frequentPartSum 3 k : ℤ))
        (((10 : ℕ) : ℤ) - ((j * (j + 1) / 2 : ℕ) : ℤ))
    have hg : ∀ j : ℕ, 10 < j → g j = 0 := fun j hj ↦ by
      have hlt : 10 < j * (j + 1) / 2 := lt_of_lt_of_le hj (le_tri_nat j)
      dsimp only [g]
      rw [Int.extendZero_of_neg _ (by omega), mul_zero]
    change (∑ᶠ j : ℕ, g j) = (frequentPartSum 3 10 : ℤ) + ∑ᶠ j ∈ Set.Ici (1 : ℕ), g j
    rw [Int.finsum_eq_sum_range (B := 11) (fun j hj ↦ hg j (by omega)),
      finsum_ici_one_eq_sum_Icc g hg, Finset.range_eq_Ico,
      Finset.sum_eq_sum_Ico_succ_bot (by omega), ← Finset.Ico_succ_right_eq_Icc]
    have hg0 : g 0 = (frequentPartSum 3 10 : ℤ) := by
      dsimp only [g]
      rw [Nat.zero_mul, Nat.zero_div, pow_zero, one_mul, Nat.cast_zero, sub_zero,
        Int.extendZero_of_nonneg _ (by omega), Int.toNat_natCast]
    rw [hg0]
    rfl
  omega

/-- Counterexample disproving the spurious $-r$ shift in the double-square frequent-part
recurrence at $m = 2, r = 1, n = 2$ ($1 \neq 0$, even under $0 \le r < m$). -/
theorem erratum_cor_4_7_spurious_r :
    ¬ (∀ m r n : ℕ, r < m →
      (frequentPartSum m n : ℤ) +
        2 * ∑ᶠ j ∈ Set.Ici (1 : ℕ), (-1 : ℤ) ^ j *
          Int.extendZero (fun k ↦ (frequentPartSum m k : ℤ))
            ((n : ℤ) - ((2 * j ^ 2 : ℕ) : ℤ)) =
        ∑ᶠ j : ℕ, (j : ℤ) *
          Int.extendZero (fun k ↦ (oddDistinctsCount k : ℤ))
            ((n : ℤ) - ((m * j : ℕ) : ℤ) - (r : ℤ))) := by
  intro h
  have h212 := h 2 1 2 (by omega)
  have hlhs_sum : (∑ᶠ j ∈ Set.Ici (1 : ℕ), (-1 : ℤ) ^ j *
      Int.extendZero (fun k ↦ (frequentPartSum 2 k : ℤ))
        (((2 : ℕ) : ℤ) - ((2 * j ^ 2 : ℕ) : ℤ))) = 0 := by
    have heq := finsum_ici_one_extendZero_sub_eq_sum_Icc (fun j : ℕ ↦ (-1 : ℤ) ^ j)
      (fun k ↦ (frequentPartSum 2 k : ℤ)) (d := fun j ↦ 2 * j ^ 2) (n := 2) (N := 1)
      fun j hj ↦ by nlinarith
    simp_rw [zsmul_eq_mul, Int.cast_id] at heq
    rw [heq]
    simp
  have hrhs_sum : (∑ᶠ j : ℕ, (j : ℤ) *
      Int.extendZero (fun k ↦ (oddDistinctsCount k : ℤ))
        (((2 : ℕ) : ℤ) - ((2 * j : ℕ) : ℤ) - ((1 : ℕ) : ℤ))) = 0 := by
    refine finsum_eq_zero_of_forall_eq_zero fun j ↦ ?_
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · simp
    · rw [Int.extendZero_of_neg _ (by omega), mul_zero]
  rw [frequentPartSum_two_two, hlhs_sum, hrhs_sum] at h212
  omega

/-- Counterexample disproving starting the left-hand sum of the signed-triangular congruent-part
recurrence at $j = 1$ at $m = 2, r = 1, n = 1$ ($0 \neq 1$). -/
theorem erratum_cor_4_9_lower_limit :
    ¬ (∀ m r n : ℕ, r < m →
      ∑ᶠ j ∈ Set.Ici (1 : ℕ), (-1 : ℤ) ^ (j * (j + 1) / 2) *
        Int.extendZero (fun k ↦ (congruentPartSum r m k : ℤ))
          ((n : ℤ) - ((j * (j + 1) / 2 : ℕ) : ℤ)) =
        ∑ᶠ j : ℕ, ((m * j + r : ℕ) : ℤ) *
          halfDistinctsCount ((n : ℤ) - ((m * j + r : ℕ) : ℤ))) := by
  intro h
  have h211 := h 2 1 1 (by omega)
  have hlhs : (∑ᶠ j ∈ Set.Ici (1 : ℕ), (-1 : ℤ) ^ (j * (j + 1) / 2) *
      Int.extendZero (fun k ↦ (congruentPartSum 1 2 k : ℤ))
        (((1 : ℕ) : ℤ) - ((j * (j + 1) / 2 : ℕ) : ℤ))) = 0 := by
    have heq := finsum_ici_one_extendZero_sub_eq_sum_Icc
      (fun j : ℕ ↦ (-1 : ℤ) ^ (j * (j + 1) / 2))
      (fun k ↦ (congruentPartSum 1 2 k : ℤ)) (d := fun j ↦ j * (j + 1) / 2) (n := 1) (N := 1)
      fun j hj ↦ lt_of_lt_of_le hj (le_tri_nat j)
    simp_rw [zsmul_eq_mul, Int.cast_id] at heq
    rw [heq]
    simp
  have hrhs : (∑ᶠ j : ℕ, ((2 * j + 1 : ℕ) : ℤ) *
      halfDistinctsCount (((1 : ℕ) : ℤ) - ((2 * j + 1 : ℕ) : ℤ))) = 1 := by
    rw [Int.finsum_eq_sum_range (B := 1)]
    · simp
    · intro j hj
      rw [halfDistinctsCount_neg (by omega), mul_zero]
  rw [hlhs, hrhs] at h211
  omega

/-- Counterexample disproving starting the left-hand sum of the signed-triangular frequent-part
recurrence at $j = 1$ at $m = 1, n = 3$ ($-3 \neq 4$). -/
theorem erratum_cor_4_10_lower_limit :
    ¬ (∀ m n : ℕ, 0 < m →
      ∑ᶠ j ∈ Set.Ici (1 : ℕ), (-1 : ℤ) ^ (j * (j + 1) / 2) *
        Int.extendZero (fun k ↦ (frequentPartSum m k : ℤ))
          ((n : ℤ) - ((j * (j + 1) / 2 : ℕ) : ℤ)) =
        ∑ᶠ j : ℕ, (j : ℤ) * halfDistinctsCount ((n : ℤ) - ((m * j : ℕ) : ℤ))) := by
  intro h
  have h13 := h 1 3 Nat.one_pos
  have hlhs : (∑ᶠ j ∈ Set.Ici (1 : ℕ), (-1 : ℤ) ^ (j * (j + 1) / 2) *
      Int.extendZero (fun k ↦ (frequentPartSum 1 k : ℤ))
        (((3 : ℕ) : ℤ) - ((j * (j + 1) / 2 : ℕ) : ℤ))) = -3 := by
    have heq := finsum_ici_one_extendZero_sub_eq_sum_Icc
      (fun j : ℕ ↦ (-1 : ℤ) ^ (j * (j + 1) / 2))
      (fun k ↦ (frequentPartSum 1 k : ℤ)) (d := fun j ↦ j * (j + 1) / 2) (n := 3) (N := 2)
      fun j hj ↦ by
        have ht := two_mul_tri_nat j
        have hj3 : 3 ≤ j := hj
        nlinarith
    simp_rw [zsmul_eq_mul, Int.cast_id] at heq
    rw [heq, Finset.sum_Icc_succ_top (by omega), Finset.Icc_self, Finset.sum_singleton]
    rw [show ((3 : ℕ) : ℤ) - ((1 * (1 + 1) / 2 : ℕ) : ℤ) = ((2 : ℕ) : ℤ) by norm_num,
      Int.extendZero_of_nonneg _ (by omega), Int.toNat_natCast, frequentPartSum_one_two]
    norm_num
  have hrhs : (∑ᶠ j : ℕ, (j : ℤ) *
      halfDistinctsCount (((3 : ℕ) : ℤ) - ((1 * j : ℕ) : ℤ))) = 4 := by
    rw [Int.finsum_eq_sum_range (B := 4)]
    · simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, one_mul]
      rw [show (Nat.cast 3 : ℤ) - (Nat.cast 3 : ℤ) = 0 by norm_num, halfDistinctsCount_zero,
        show (Nat.cast 3 : ℤ) - (Nat.cast 2 : ℤ) = 2 * ((0 : ℕ) : ℤ) + 1 by norm_num,
        halfDistinctsCount_two_mul_add_one,
        show (Nat.cast 3 : ℤ) - (Nat.cast 1 : ℤ) = 2 * ((1 : ℕ) : ℤ) by norm_num,
        halfDistinctsCount_two_mul, distinctsCount_one]
      norm_num
    · intro j hj
      rw [halfDistinctsCount_neg (by omega), mul_zero]
  rw [hlhs, hrhs] at h13
  omega

end Papers.arxiv_2303_06764
