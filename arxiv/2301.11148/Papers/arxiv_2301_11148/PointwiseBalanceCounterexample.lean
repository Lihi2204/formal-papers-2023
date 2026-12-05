module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shi-Qiang Chen, Csaba Sándor, Quan-Hui
   Yang, "On a problem of Nathanson related to minimal asymptotic bases of order $h$",
   arXiv:2301.11148, https://arxiv.org/abs/2301.11148, DOI: https://doi.org/10.5802/crmath.530.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import PaperLib.NumberTheory.AsymptoticBasis.BinaryPowerBasis

/-!
# Pointwise vs. Simultaneous Prefix Balance and Order-3 Counterexample

This module formalizes the quantifier-order analysis for the prefix-balance theorem in Shi-Qiang
Chen, Csaba Sándor, and Quan-Hui Yang, *On a problem of Nathanson related to minimal asymptotic
bases of order $h$* (`arXiv:2301.11148`, `main.tex`):

1. **Order-2 equivalence (`h = 2` sharpness)**:
   for any binary partition `W : Fin 2 → Set ℕ` of `ℕ`, the identity
   `(W 0 ∩ Set.Iio (2 * t)).ncard + (W 1 ∩ Set.Iio (2 * t)).ncard = 2 * t` forces
   `(W 0 ∩ Set.Iio (2 * t)).ncard = t ↔ (W 1 ∩ Set.Iio (2 * t)).ncard = t`, making the pointwise
   and simultaneous prefix-balance conditions equivalent in both `ℕ` and `ℤ`.
2. **Order-3 non-minimality criterion
   (`Papers.arxiv_2301_11148.essentialSumset_three_four_subset_Iic_of_pred_mem`,
   `Papers.arxiv_2301_11148.not_isMinimalAsymptoticAddBasisOfOrder_three_of_pred_mem`)**:
   if `W : Fin 3 → Set ℕ` partitions `ℕ` with `0, 2, 3 ∈ W 0`, `1 ∈ W 1`, and
   `∀ w ∈ W 2, 4 ≤ w ∧ w - 1 ∈ W 1`, then every integer `n > 36` in
   `3 • ⋃ i, (W i).binaryPowerBasis` already belongs to
   `3 • ((⋃ i, (W i).binaryPowerBasis) \ {4})`, so `4` has essential sumset contained in
   `Set.Iic 36` and `⋃ i, (W i).binaryPowerBasis` is not minimal of order `3`.
3. **Explicit ultimately 12-periodic counterexample
   (`Papers.arxiv_2301_11148.pointwisePartition`,
   `not_forall_isMinimalAsymptoticAddBasisOfOrder_of_pointwise_prefix_card`,
   `not_forall_isMinimalAsymptoticAddBasisOfOrder_of_int_pointwise_prefix_card`):
   an explicit partition `pointwisePartition : Fin 3 → Set ℕ` into three infinite sets satisfying
   `|(pointwisePartition j)(3t - 1)| = t` for infinitely many `t` for each `j` individually (at
   distinct residue classes of `t` modulo `4`), while failing to generate a minimal asymptotic
   basis of order `3`.

## Main declarations

- `Papers.arxiv_2301_11148.ncard_inter_Iio_two_add`,
  `Papers.arxiv_2301_11148.ncard_inter_Iio_two_mul_eq_iff`,
  `Papers.arxiv_2301_11148.infinite_simultaneous_Iio_card_two_iff`,
  `Papers.arxiv_2301_11148.infinite_simultaneous_Iic_card_two_iff`,
  `Papers.arxiv_2301_11148.infinite_int_simultaneous_prefix_card_two_iff`: equivalence between
  pointwise and simultaneous prefix balance when `h = 2`.
- `Papers.arxiv_2301_11148.essentialSumset_three_four_subset_Iic_of_pred_mem`,
  `Papers.arxiv_2301_11148.not_isMinimalAsymptoticAddBasisOfOrder_three_of_pred_mem`: general
  order-`3` non-minimality criterion via boundedness of `essentialSumset 3 4` by `36`.
- `Papers.arxiv_2301_11148.pointwiseColor`, `Papers.arxiv_2301_11148.pointwisePartition`:
  explicit ultimately `12`-periodic `3`-coloring and partition of `ℕ`.
- `Papers.arxiv_2301_11148.infinite_pointwise_prefix_card_pointwisePartition`,
  `Papers.arxiv_2301_11148.infinite_int_pointwise_prefix_card_pointwisePartition`,
  `Papers.arxiv_2301_11148.not_isMinimalAsymptoticAddBasisOfOrder_pointwisePartition`:
  pointwise prefix balance in `ℕ` and `ℤ` alongside failure of minimality at order `3`.
- `not_forall_isMinimalAsymptoticAddBasisOfOrder_of_pointwise_prefix_card`,
  `not_forall_isMinimalAsymptoticAddBasisOfOrder_of_int_pointwise_prefix_card`
  (in `Papers.arxiv_2301_11148`): negated universal statements refuting the pointwise quantifier
  reading for `h ≥ 3`.

## Source correspondence

Corresponds to the quantifier-order analysis of `\label{thm1}` (Section 1, line 119) versus its
proof in Section 3 (lines 164, 175, 184) of `main.tex`. See `README.md#formalization-notes`.
-/

public section

open scoped Pointwise

namespace Papers.arxiv_2301_11148

/-! ### 1. Equivalence of pointwise and simultaneous prefix balance for `h = 2` -/

/-- For any binary partition `W : Fin 2 → Set ℕ` of `ℕ`, prefix counts below `N` sum to `N`. -/
theorem ncard_inter_Iio_two_add {W : Fin 2 → Set ℕ}
    (hdisj : Pairwise fun i j ↦ Disjoint (W i) (W j)) (hcov : ⋃ j, W j = Set.univ) (N : ℕ) :
    (W 0 ∩ Set.Iio N).ncard + (W 1 ∩ Set.Iio N).ncard = N := by
  have hd : Disjoint (W 0 ∩ Set.Iio N) (W 1 ∩ Set.Iio N) :=
    (hdisj (by decide : (0 : Fin 2) ≠ 1)).mono Set.inter_subset_left Set.inter_subset_left
  have hunion : (W 0 ∩ Set.Iio N) ∪ (W 1 ∩ Set.Iio N) = Set.Iio N := by
    rw [← Set.union_inter_distrib_right]
    have h01 : W 0 ∪ W 1 = Set.univ := by
      ext n; simpa [Fin.exists_fin_two] using Set.ext_iff.mp hcov n
    rw [h01, Set.univ_inter]
  have hIio : (Set.Iio N).ncard = N := by
    rw [← Finset.coe_range N, Set.ncard_coe_finset, Finset.card_range]
  rw [← Set.ncard_union_eq hd ((Set.finite_Iio N).subset Set.inter_subset_right)
    ((Set.finite_Iio N).subset Set.inter_subset_right), hunion, hIio]

/-- For a binary partition `W : Fin 2 → Set ℕ` of `ℕ`, `W 0` has `t` elements below `2 * t`
if and only if `W 1` has `t` elements below `2 * t`. -/
theorem ncard_inter_Iio_two_mul_eq_iff {W : Fin 2 → Set ℕ}
    (hdisj : Pairwise fun i j ↦ Disjoint (W i) (W j)) (hcov : ⋃ j, W j = Set.univ) (t : ℕ) :
    (W 0 ∩ Set.Iio (2 * t)).ncard = t ↔ (W 1 ∩ Set.Iio (2 * t)).ncard = t := by
  have hsum := ncard_inter_Iio_two_add hdisj hcov (2 * t)
  omega

/-- For `h = 2`, pointwise infinitely-often prefix balance on `Set.Iio (2 * t)` is equivalent to
simultaneous infinitely-often prefix balance. -/
theorem infinite_simultaneous_Iio_card_two_iff {W : Fin 2 → Set ℕ}
    (hdisj : Pairwise fun i j ↦ Disjoint (W i) (W j)) (hcov : ⋃ j, W j = Set.univ) :
    (∀ j : Fin 2, {t : ℕ | (W j ∩ Set.Iio (2 * t)).ncard = t}.Infinite) ↔
      {t : ℕ | ∀ j : Fin 2, (W j ∩ Set.Iio (2 * t)).ncard = t}.Infinite := by
  refine ⟨fun h ↦ (h 0).mono fun t ht ↦ ?_, fun h j ↦ h.mono fun t ht ↦ ?_⟩
  · have ht0 : (W 0 ∩ Set.Iio (2 * t)).ncard = t := ht
    intro j
    fin_cases j
    · exact ht0
    · exact (ncard_inter_Iio_two_mul_eq_iff hdisj hcov t).mp ht0
  · exact (ht j)

/-- For `h = 2`, pointwise infinitely-often prefix balance on `Set.Iic (2 * t - 1)` (`1 ≤ t`) is
equivalent to simultaneous infinitely-often prefix balance. -/
theorem infinite_simultaneous_Iic_card_two_iff {W : Fin 2 → Set ℕ}
    (hdisj : Pairwise fun i j ↦ Disjoint (W i) (W j)) (hcov : ⋃ j, W j = Set.univ) :
    (∀ j : Fin 2, {t : ℕ | 1 ≤ t ∧ (W j ∩ Set.Iic (2 * t - 1)).ncard = t}.Infinite) ↔
      {t : ℕ | 1 ≤ t ∧ ∀ j : Fin 2, (W j ∩ Set.Iic (2 * t - 1)).ncard = t}.Infinite := by
  have hIic : ∀ (j : Fin 2) {t : ℕ}, 1 ≤ t → W j ∩ Set.Iic (2 * t - 1) = W j ∩ Set.Iio (2 * t) :=
    fun j _ ht ↦ Set.ext fun _ ↦ and_congr_right fun _ ↦ by
      simp only [Set.mem_Iic, Set.mem_Iio]; omega
  refine ⟨fun h ↦ (h 0).mono fun t ht ↦ ?_, fun h j ↦ h.mono fun t ht ↦ ?_⟩
  · have ht0 : 1 ≤ t ∧ (W 0 ∩ Set.Iic (2 * t - 1)).ncard = t := ht
    refine ⟨ht0.1, fun j ↦ ?_⟩
    have h0 := ht0.2
    rw [hIic 0 ht0.1] at h0
    fin_cases j <;> dsimp only <;> rw [hIic _ ht0.1]
    · exact h0
    · exact (ncard_inter_Iio_two_mul_eq_iff hdisj hcov t).mp h0
  · have ht' : 1 ≤ t ∧ ∀ i : Fin 2, (W i ∩ Set.Iic (2 * t - 1)).ncard = t := ht
    exact ⟨ht'.1, ht'.2 j⟩

/-- Integer-indexed equivalence between pointwise and simultaneous prefix balance for `h = 2`. -/
theorem infinite_int_simultaneous_prefix_card_two_iff {W : Fin 2 → Set ℕ}
    (hdisj : Pairwise fun i j ↦ Disjoint (W i) (W j)) (hcov : ⋃ j, W j = Set.univ) :
    (∀ j : Fin 2, {t : ℤ |
      ({n : ℕ | n ∈ W j ∧ (n : ℤ) ≤ 2 * t - 1}.ncard : ℤ) = t}.Infinite) ↔
    {t : ℤ | ∀ j : Fin 2,
      ({n : ℕ | n ∈ W j ∧ (n : ℤ) ≤ 2 * t - 1}.ncard : ℤ) = t}.Infinite := by
  refine ⟨fun h ↦ (h 0).mono fun t ht ↦ ?_, fun h j ↦ h.mono fun t ht ↦ ?_⟩
  · have ht0 : ({n : ℕ | n ∈ W 0 ∧ (n : ℤ) ≤ 2 * t - 1}.ncard : ℤ) = t := ht
    intro j
    fin_cases j <;> dsimp only
    · exact ht0
    · rcases lt_trichotomy t 0 with htneg | rfl | htpos
      · exfalso
        have hnonneg : (0 : ℤ) ≤ ({n : ℕ | n ∈ W 0 ∧ (n : ℤ) ≤ 2 * t - 1}.ncard : ℤ) :=
          Nat.cast_nonneg _
        omega
      · have hempty : {n : ℕ | n ∈ W 1 ∧ (n : ℤ) ≤ 2 * (0 : ℤ) - 1} = ∅ := by
          ext n; simp; omega
        change ({n : ℕ | n ∈ W 1 ∧ (n : ℤ) ≤ 2 * (0 : ℤ) - 1}.ncard : ℤ) = 0
        rw [hempty, Set.ncard_empty, Nat.cast_zero]
      · lift t to ℕ using htpos.le
        have hset : ∀ i : Fin 2,
            {n : ℕ | n ∈ W i ∧ (n : ℤ) ≤ 2 * (t : ℤ) - 1} = W i ∩ Set.Iio (2 * t) :=
          fun i ↦ Set.ext fun n ↦ and_congr_right fun _ ↦ by simp only [Set.mem_Iio]; omega
        rw [hset 0] at ht0
        change ({n : ℕ | n ∈ W 1 ∧ (n : ℤ) ≤ 2 * (t : ℤ) - 1}.ncard : ℤ) = (t : ℤ)
        rw [hset 1]
        exact_mod_cast (ncard_inter_Iio_two_mul_eq_iff hdisj hcov t).mp (by exact_mod_cast ht0)
  · exact (ht j)

/-! ### 2. General order-`3` non-minimality criterion -/

private lemma mem_three_nsmul_of_eq {S : Set ℕ} {x y z n : ℕ}
    (hx : x ∈ S) (hy : y ∈ S) (hz : z ∈ S) (heq : x + y + z = n) :
    n ∈ 3 • S := by
  rw [Set.mem_nsmul_iff_exists_fin_sum]
  refine ⟨![x, y, z], fun p ↦ by fin_cases p <;> assumption, ?_⟩
  simpa [Fin.sum_univ_three, add_assoc] using heq

private lemma exists_four_le_bitSupport_of_seventeen_le {b : ℕ} (hb : 17 ≤ b) :
    ∃ w ∈ b.bitSupport, 4 ≤ w := by
  by_contra! hlt
  have hsum := Nat.sum_two_pow_lt_two_pow (m := 4) hlt
  rw [Nat.sum_two_pow_bitSupport] at hsum
  omega

private lemma two_pow_ne_four_of_ne_two {u : ℕ} (hu : u ≠ 2) : 2 ^ u ≠ 4 := by
  rcases u with _ | _ | _ | u
  · decide
  · decide
  · exact absurd rfl hu
  · have h8 : 2 ^ 3 ≤ 2 ^ (u + 3) := Nat.pow_le_pow_right (by omega) (by omega)
    omega

private lemma sub_two_pow_mem_binaryPowerBasis {U : Set ℕ} {b u : ℕ}
    (hb : b ∈ U.binaryPowerBasis) (hu : u ∈ b.bitSupport) (hne : b ≠ 2 ^ u) :
    b - 2 ^ u ∈ U.binaryPowerBasis ∧ 2 ^ u + (b - 2 ^ u) = b := by
  have hsub : ({u} : Finset ℕ) ⊆ b.bitSupport := Finset.singleton_subset_iff.mpr hu
  have hle : 2 ^ u ≤ b := by simpa using Nat.sum_two_pow_le_of_subset_bitSupport hsub
  have hbits : (b - 2 ^ u).bitSupport = b.bitSupport \ {u} := by
    simpa using Nat.bitSupport_sub_sum_two_pow hsub
  refine ⟨Set.mem_binaryPowerBasis_iff.mpr ⟨by omega, ?_⟩, by omega⟩
  rw [hbits]
  exact Set.Subset.trans (fun _ hx ↦ (Finset.mem_sdiff.mp hx).1)
    (Set.bitSupport_subset_of_mem_binaryPowerBasis hb)

private lemma add_two_mem_binaryPowerBasis {U : Set ℕ} (h1 : 1 ∈ U) {b : ℕ}
    (hb : b ∈ U.binaryPowerBasis) (hnot1 : 1 ∉ b.bitSupport) :
    2 + b ∈ U.binaryPowerBasis := by
  have h2bits : (2 : ℕ).bitSupport = {1} := Nat.bitSupport_two_pow 1
  have hdisj : Disjoint (2 : ℕ).bitSupport b.bitSupport :=
    h2bits ▸ Finset.disjoint_singleton_left.mpr hnot1
  rw [Set.mem_binaryPowerBasis_iff]
  refine ⟨by omega, ?_⟩
  rw [Nat.bitSupport_add_of_disjoint hdisj, h2bits, Finset.coe_union, Finset.coe_singleton]
  exact Set.union_subset (Set.singleton_subset_iff.mpr h1)
    (Set.bitSupport_subset_of_mem_binaryPowerBasis hb)

private lemma four_split_or_add_mem_binaryPowerBasis_diff {U : Set ℕ}
    (h2 : 2 ∈ U) (h3 : 3 ∈ U) {b : ℕ} (hb : b ∈ U.binaryPowerBasis) :
    (b - 4 ∈ U.binaryPowerBasis \ {4} ∧ 4 + (b - 4) = b) ∨
      4 + b ∈ U.binaryPowerBasis \ {4} := by
  by_cases h23 : 2 ∈ b.bitSupport ∧ 3 ∈ b.bitSupport
  · left
    have hsub23 : ({2, 3} : Finset ℕ) ⊆ b.bitSupport := fun x hx ↦ by
      rcases Finset.mem_insert.mp hx with rfl | hx3
      · exact h23.1
      · exact (Finset.mem_singleton.mp hx3) ▸ h23.2
    have h12 : 12 ≤ b := by
      have hle := Nat.sum_two_pow_le_of_subset_bitSupport hsub23
      norm_num at hle; exact hle
    obtain ⟨hmem, heq⟩ := sub_two_pow_mem_binaryPowerBasis hb h23.1 (by omega)
    exact ⟨⟨hmem, by simp; omega⟩, heq⟩
  · right
    have hbpos : 0 < b := Set.pos_of_mem_binaryPowerBasis hb
    refine ⟨Set.mem_binaryPowerBasis_iff.mpr ⟨by omega, ?_⟩, by simp; omega⟩
    by_cases h2b : 2 ∈ b.bitSupport
    · have hnot3 : 3 ∉ b.bitSupport := fun h3b ↦ h23 ⟨h2b, h3b⟩
      have hsub2 : ({2} : Finset ℕ) ⊆ b.bitSupport := Finset.singleton_subset_iff.mpr h2b
      have hle4 : 4 ≤ b := by simpa using Nat.sum_two_pow_le_of_subset_bitSupport hsub2
      have hbits' : (b - 4).bitSupport = b.bitSupport \ {2} := by
        simpa using Nat.bitSupport_sub_sum_two_pow hsub2
      have h8bits : (8 : ℕ).bitSupport = {3} := Nat.bitSupport_two_pow 3
      have hdisj8 : Disjoint (8 : ℕ).bitSupport (b - 4).bitSupport := by
        rw [h8bits, hbits']
        exact Finset.disjoint_singleton_left.mpr fun h ↦ hnot3 (Finset.mem_sdiff.mp h).1
      have hrew : 4 + b = 8 + (b - 4) := by omega
      rw [hrew, Nat.bitSupport_add_of_disjoint hdisj8, h8bits, hbits', Finset.coe_union,
        Finset.coe_singleton]
      exact Set.union_subset (Set.singleton_subset_iff.mpr h3)
        (Set.Subset.trans (fun _ hx ↦ (Finset.mem_sdiff.mp hx).1)
          (Set.bitSupport_subset_of_mem_binaryPowerBasis hb))
    · have h4bits : (4 : ℕ).bitSupport = {2} := Nat.bitSupport_two_pow 2
      have hdisj4 : Disjoint (4 : ℕ).bitSupport b.bitSupport :=
        h4bits ▸ Finset.disjoint_singleton_left.mpr h2b
      rw [Nat.bitSupport_add_of_disjoint hdisj4, h4bits, Finset.coe_union, Finset.coe_singleton]
      exact Set.union_subset (Set.singleton_subset_iff.mpr h2)
        (Set.bitSupport_subset_of_mem_binaryPowerBasis hb)

private lemma four_add_mem_nsmul_of_mem_W2 {W : Fin 3 → Set ℕ}
    (hdisj : Pairwise fun i j ↦ Disjoint (W i) (W j))
    (h2 : 2 ∈ W 0) (h3 : 3 ∈ W 0) (h1 : 1 ∈ W 1)
    (hW2 : ∀ w ∈ W 2, 4 ≤ w ∧ w - 1 ∈ W 1) {b c : ℕ}
    (hb : b ∈ (W 2).binaryPowerBasis) (hc : c ∈ ⋃ i, (W i).binaryPowerBasis) :
    4 + b + c ∈ 3 • ((⋃ i, (W i).binaryPowerBasis) \ {4}) := by
  let A' : Set ℕ := (⋃ i, (W i).binaryPowerBasis) \ {4}
  have hW1_sub : (W 1).binaryPowerBasis ⊆ A' := fun z hz ↦
    ⟨Set.mem_iUnion.mpr ⟨1, hz⟩, fun hz4 ↦ by
      rw [Set.mem_singleton_iff] at hz4
      subst hz4
      exact Set.disjoint_left.mp (hdisj (by decide : (0 : Fin 3) ≠ 1)) h2
        ((Set.two_pow_mem_binaryPowerBasis_iff (w := 2)).mp hz)⟩
  have h8 : 8 ∈ A' :=
    ⟨Set.mem_iUnion.mpr ⟨0, by simpa using Set.two_pow_mem_binaryPowerBasis h3⟩, by decide⟩
  let G : Finset ℕ := b.bitSupport.image (· - 1)
  have hGne : G.Nonempty := (Set.bitSupport_nonempty_of_mem_binaryPowerBasis hb).image _
  have hGW1 : (G : Set ℕ) ⊆ W 1 := by
    intro v hv; obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hv
    exact (hW2 w (Set.bitSupport_subset_of_mem_binaryPowerBasis hb hw)).2
  have hnot1G : 1 ∉ G := by
    intro hv; obtain ⟨w, hw, hw1⟩ := Finset.mem_image.mp hv
    have := (hW2 w (Set.bitSupport_subset_of_mem_binaryPowerBasis hb hw)).1; omega
  let y : ℕ := ∑ v ∈ G, 2 ^ v
  have hyW1 : y ∈ (W 1).binaryPowerBasis := Set.sum_two_pow_mem_binaryPowerBasis hGW1 hGne
  have hyA' : y ∈ A' := hW1_sub hyW1
  have hybits : y.bitSupport = G := Nat.bitSupport_sum_two_pow G
  have hyy : y + y = b := by
    have hinj : ∀ w₁ ∈ b.bitSupport, ∀ w₂ ∈ b.bitSupport, w₁ - 1 = w₂ - 1 → w₁ = w₂ := by
      intro w₁ hw₁ w₂ hw₂ heq
      have := (hW2 w₁ (Set.bitSupport_subset_of_mem_binaryPowerBasis hb hw₁)).1
      have := (hW2 w₂ (Set.bitSupport_subset_of_mem_binaryPowerBasis hb hw₂)).1
      omega
    have hysum : y = ∑ w ∈ b.bitSupport, 2 ^ (w - 1) := Finset.sum_image hinj
    calc
      y + y = ∑ w ∈ b.bitSupport, (2 ^ (w - 1) + 2 ^ (w - 1)) := by
        rw [hysum, ← Finset.sum_add_distrib]
      _ = ∑ w ∈ b.bitSupport, 2 ^ w := Finset.sum_congr rfl fun w hw ↦ by
        have hw4 := (hW2 w (Set.bitSupport_subset_of_mem_binaryPowerBasis hb hw)).1
        have hpow : 2 ^ w = 2 ^ ((w - 1) + 1) := congrArg (2 ^ ·) (by omega)
        rw [hpow, pow_succ]; omega
      _ = b := Nat.sum_two_pow_bitSupport b
  by_cases hc4 : c = 4
  · subst hc4; exact mem_three_nsmul_of_eq h8 hyA' hyA' (by omega)
  · have hxA' : 2 + y ∈ A' := hW1_sub (add_two_mem_binaryPowerBasis h1 hyW1 (hybits ▸ hnot1G))
    exact mem_three_nsmul_of_eq hxA' hxA' ⟨hc, hc4⟩ (by omega)

private lemma four_add_mem_nsmul_of_mem_W01 {W : Fin 3 → Set ℕ}
    (hdisj : Pairwise fun i j ↦ Disjoint (W i) (W j)) (hcov : ⋃ i, W i = Set.univ)
    (h0 : 0 ∈ W 0) (h2 : 2 ∈ W 0) (h3 : 3 ∈ W 0) (h1 : 1 ∈ W 1) {b₁ b₂ : ℕ}
    (hb₁ : b₁ ∈ (W 0).binaryPowerBasis ∨ b₁ ∈ (W 1).binaryPowerBasis)
    (hb₂ : b₂ ∈ (W 0).binaryPowerBasis ∨ b₂ ∈ (W 1).binaryPowerBasis)
    (h17 : 17 ≤ b₁) :
    4 + b₁ + b₂ ∈ 3 • ((⋃ i, (W i).binaryPowerBasis) \ {4}) := by
  let A' : Set ℕ := (⋃ i, (W i).binaryPowerBasis) \ {4}
  have hW0_sub : (W 0).binaryPowerBasis \ {4} ⊆ A' :=
    Set.sdiff_subset_sdiff_left (Set.subset_iUnion (fun i ↦ (W i).binaryPowerBasis) 0)
  have hW1_sub : (W 1).binaryPowerBasis ⊆ A' := fun z hz ↦
    ⟨Set.mem_iUnion.mpr ⟨1, hz⟩, fun hz4 ↦ by
      rw [Set.mem_singleton_iff] at hz4
      subst hz4
      exact Set.disjoint_left.mp (hdisj (by decide : (0 : Fin 3) ≠ 1)) h2
        ((Set.two_pow_mem_binaryPowerBasis_iff (w := 2)).mp hz)⟩
  have hpowA' : ∀ u : ℕ, u ≠ 2 → 2 ^ u ∈ A' := fun u hu ↦ by
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hcov ▸ Set.mem_univ u)
    exact ⟨Set.mem_iUnion.mpr ⟨i, Set.two_pow_mem_binaryPowerBasis hi⟩,
      two_pow_ne_four_of_ne_two hu⟩
  have h1A' : 1 ∈ A' := by simpa using hpowA' 0 (by decide)
  have h2A' : 2 ∈ A' := by simpa using hpowA' 1 (by decide)
  have h8A' : 8 ∈ A' := by simpa using hpowA' 3 (by decide)
  have h5A' : 5 ∈ A' := by
    have h02 : (({0, 2} : Finset ℕ) : Set ℕ) ⊆ W 0 := by
      intro x hx; simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hx; rcases hx with rfl | rfl <;> assumption
    have hsum5 : ∑ v ∈ ({0, 2} : Finset ℕ), 2 ^ v = 5 := by decide
    exact hW0_sub ⟨hsum5 ▸ Set.sum_two_pow_mem_binaryPowerBasis h02 (by simp), by decide⟩
  have h12A' : 12 ∈ A' := by
    have h23 : (({2, 3} : Finset ℕ) : Set ℕ) ⊆ W 0 := by
      intro x hx; simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hx; rcases hx with rfl | rfl <;> assumption
    have hsum12 : ∑ v ∈ ({2, 3} : Finset ℕ), 2 ^ v = 12 := by decide
    exact hW0_sub ⟨hsum12 ▸ Set.sum_two_pow_mem_binaryPowerBasis h23 (by simp), by decide⟩
  obtain ⟨w, hw, hw4⟩ := exists_four_le_bitSupport_of_seventeen_le h17
  have hpow_w : 2 ^ w ∈ A' := hpowA' w (by omega)
  have hpow_wm1 : 2 ^ (w - 1) ∈ A' := hpowA' (w - 1) (by omega)
  have hpow_split : 2 ^ (w - 1) + 2 ^ (w - 1) = 2 ^ w := by
    have hpow : 2 ^ w = 2 ^ ((w - 1) + 1) := congrArg (2 ^ ·) (by omega)
    rw [hpow, pow_succ]; omega
  rcases hb₁ with hb₁0 | hb₁1
  · have hb₁A' : b₁ ∈ A' := hW0_sub ⟨hb₁0, by simp; omega⟩
    rcases hb₂ with hb₂0 | hb₂1
    · by_cases hb₂4 : b₂ = 4
      · subst hb₂4
        by_cases hbw : b₁ = 2 ^ w
        · exact mem_three_nsmul_of_eq h8A' hpow_wm1 hpow_wm1 (by omega)
        · by_cases hbw4 : b₁ = 2 ^ w + 4
          · exact mem_three_nsmul_of_eq h12A' hpow_wm1 hpow_wm1 (by omega)
          · obtain ⟨hdW0, hdeq⟩ := sub_two_pow_mem_binaryPowerBasis hb₁0 hw hbw
            exact mem_three_nsmul_of_eq h8A' hpow_w (hW0_sub ⟨hdW0, by simp; omega⟩) (by omega)
      · have hb₂A' : b₂ ∈ A' := hW0_sub ⟨hb₂0, hb₂4⟩
        rcases four_split_or_add_mem_binaryPowerBasis_diff h2 h3 hb₂0 with
          ⟨hb₂sub, hb₂eq⟩ | hb₂add
        · exact mem_three_nsmul_of_eq h8A' (hW0_sub hb₂sub) hb₁A' (by omega)
        · have h4b₂A' : 4 + b₂ ∈ A' := hW0_sub hb₂add
          by_cases hbw : b₁ = 2 ^ w
          · exact mem_three_nsmul_of_eq h4b₂A' hpow_wm1 hpow_wm1 (by omega)
          · by_cases hbw4 : b₁ = 2 ^ w + 4
            · exact mem_three_nsmul_of_eq h8A' hpow_w hb₂A' (by omega)
            · obtain ⟨hdW0, hdeq⟩ := sub_two_pow_mem_binaryPowerBasis hb₁0 hw hbw
              exact mem_three_nsmul_of_eq h4b₂A' hpow_w
                (hW0_sub ⟨hdW0, by simp; omega⟩) (by omega)
    · have hb₂A' : b₂ ∈ A' := hW1_sub hb₂1
      by_cases h1b₂ : 1 ∈ b₂.bitSupport
      · by_cases hb₂2 : b₂ = 2
        · subst hb₂2; exact mem_three_nsmul_of_eq h5A' h1A' hb₁A' (by omega)
        · obtain ⟨hc₂W1, hc₂eq⟩ := sub_two_pow_mem_binaryPowerBasis hb₂1 h1b₂ hb₂2
          rcases four_split_or_add_mem_binaryPowerBasis_diff h2 h3 hb₁0 with
            ⟨hb₁sub, hb₁eq⟩ | hb₁add
          · exact mem_three_nsmul_of_eq h8A' (hW0_sub hb₁sub) hb₂A' (by omega)
          · exact mem_three_nsmul_of_eq (hW0_sub hb₁add) h2A' (hW1_sub hc₂W1) (by omega)
      · exact mem_three_nsmul_of_eq h2A' (hW1_sub (add_two_mem_binaryPowerBasis h1 hb₂1 h1b₂))
          hb₁A' (by omega)
  · have hb₁A' : b₁ ∈ A' := hW1_sub hb₁1
    by_cases hb₂4 : b₂ = 4
    · subst hb₂4
      by_cases hbw : b₁ = 2 ^ w
      · exact mem_three_nsmul_of_eq h8A' hpow_wm1 hpow_wm1 (by omega)
      · obtain ⟨hcW1, hceq⟩ := sub_two_pow_mem_binaryPowerBasis hb₁1 hw hbw
        exact mem_three_nsmul_of_eq h8A' hpow_w (hW1_sub hcW1) (by omega)
    · have hb₂A' : b₂ ∈ A' := hb₂.elim (fun h ↦ hW0_sub ⟨h, hb₂4⟩) (fun h ↦ hW1_sub h)
      by_cases h1b₁ : 1 ∈ b₁.bitSupport
      · obtain ⟨hc₁W1, hc₁eq⟩ := sub_two_pow_mem_binaryPowerBasis hb₁1 h1b₁ (by omega)
        have hc₁A' : b₁ - 2 ∈ A' := hW1_sub hc₁W1
        rcases hb₂ with hb₂0 | hb₂1
        · rcases four_split_or_add_mem_binaryPowerBasis_diff h2 h3 hb₂0 with
            ⟨hb₂sub, hb₂eq⟩ | hb₂add
          · exact mem_three_nsmul_of_eq h8A' (hW0_sub hb₂sub) hb₁A' (by omega)
          · exact mem_three_nsmul_of_eq (hW0_sub hb₂add) h2A' hc₁A' (by omega)
        · by_cases h1b₂ : 1 ∈ b₂.bitSupport
          · by_cases hb₂2 : b₂ = 2
            · subst hb₂2; exact mem_three_nsmul_of_eq h5A' h1A' hb₁A' (by omega)
            · obtain ⟨hc₂W1, hc₂eq⟩ := sub_two_pow_mem_binaryPowerBasis hb₂1 h1b₂ hb₂2
              exact mem_three_nsmul_of_eq h8A' hc₁A' (hW1_sub hc₂W1) (by omega)
          · exact mem_three_nsmul_of_eq h2A' hb₁A'
              (hW1_sub (add_two_mem_binaryPowerBasis h1 hb₂1 h1b₂)) (by omega)
      · exact mem_three_nsmul_of_eq h2A' (hW1_sub (add_two_mem_binaryPowerBasis h1 hb₁1 h1b₁))
          hb₂A' (by omega)

/-- If `W : Fin 3 → Set ℕ` partitions `ℕ` with `0, 2, 3 ∈ W 0`, `1 ∈ W 1`, and every `w ∈ W 2`
satisfies `4 ≤ w` and `w - 1 ∈ W 1`, then the essential sumset of `4` in
`⋃ i, (W i).binaryPowerBasis` of order `3` is bounded above by `36`. -/
theorem essentialSumset_three_four_subset_Iic_of_pred_mem {W : Fin 3 → Set ℕ}
    (hdisj : Pairwise fun i j ↦ Disjoint (W i) (W j)) (hcov : ⋃ i, W i = Set.univ)
    (h0 : 0 ∈ W 0) (h2 : 2 ∈ W 0) (h3 : 3 ∈ W 0) (h1 : 1 ∈ W 1)
    (hW2 : ∀ w ∈ W 2, 4 ≤ w ∧ w - 1 ∈ W 1) :
    (⋃ i, (W i).binaryPowerBasis).essentialSumset 3 4 ⊆ Set.Iic 36 := by
  let A : Set ℕ := ⋃ i, (W i).binaryPowerBasis
  intro n hn
  rw [Set.mem_essentialSumset_iff] at hn
  obtain ⟨hnA, hnnot⟩ := hn
  rw [Set.mem_Iic]
  by_contra! hgt
  apply hnnot
  obtain ⟨x, hxA, rfl⟩ := (Set.mem_nsmul_iff_exists_fin_sum A 3 n).mp hnA
  have hsum_eq : ∑ p : Fin 3, x p = x 0 + x 1 + x 2 := by simp [Fin.sum_univ_three, add_assoc]
  have hpair : ∀ {u v : ℕ}, u ∈ A → v ∈ A → 32 < u + v → 4 + u + v ∈ 3 • (A \ {4}) := by
    intro u v hu hv huv
    have htri : ∀ z ∈ A,
        (z ∈ (W 0).binaryPowerBasis ∨ z ∈ (W 1).binaryPowerBasis) ∨
          z ∈ (W 2).binaryPowerBasis := fun z hz ↦ by
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hz
      fin_cases i
      · exact Or.inl (Or.inl hi)
      · exact Or.inl (Or.inr hi)
      · exact Or.inr hi
    rcases htri u hu with hu01 | hu2
    · rcases htri v hv with hv01 | hv2
      · by_cases hu17 : 17 ≤ u
        · exact four_add_mem_nsmul_of_mem_W01 hdisj hcov h0 h2 h3 h1 hu01 hv01 hu17
        · have hcomm : 4 + u + v = 4 + v + u := by omega
          exact hcomm ▸ four_add_mem_nsmul_of_mem_W01 hdisj hcov h0 h2 h3 h1 hv01 hu01 (by omega)
      · have hcomm : 4 + u + v = 4 + v + u := by omega
        exact hcomm ▸ four_add_mem_nsmul_of_mem_W2 hdisj h2 h3 h1 hW2 hv2 hu
    · exact four_add_mem_nsmul_of_mem_W2 hdisj h2 h3 h1 hW2 hu2 hv
  by_cases hx0 : x 0 = 4
  · have hrew : ∑ p : Fin 3, x p = 4 + x 1 + x 2 := by omega
    exact hrew ▸ hpair (hxA 1) (hxA 2) (by omega)
  · by_cases hx1 : x 1 = 4
    · have hrew : ∑ p : Fin 3, x p = 4 + x 0 + x 2 := by omega
      exact hrew ▸ hpair (hxA 0) (hxA 2) (by omega)
    · by_cases hx2 : x 2 = 4
      · have hrew : ∑ p : Fin 3, x p = 4 + x 0 + x 1 := by omega
        exact hrew ▸ hpair (hxA 0) (hxA 1) (by omega)
      · exact mem_three_nsmul_of_eq ⟨hxA 0, hx0⟩ ⟨hxA 1, hx1⟩ ⟨hxA 2, hx2⟩ hsum_eq.symm

/-- **Order-`3` non-minimality criterion via predecessor-shifted exponents.**
If `W : Fin 3 → Set ℕ` partitions `ℕ` with `0, 2, 3 ∈ W 0`, `1 ∈ W 1`, and
`∀ w ∈ W 2, 4 ≤ w ∧ w - 1 ∈ W 1`, then `⋃ i, (W i).binaryPowerBasis` is not a minimal asymptotic
additive basis of order `3`. -/
theorem not_isMinimalAsymptoticAddBasisOfOrder_three_of_pred_mem {W : Fin 3 → Set ℕ}
    (hdisj : Pairwise fun i j ↦ Disjoint (W i) (W j)) (hcov : ⋃ i, W i = Set.univ)
    (h0 : 0 ∈ W 0) (h2 : 2 ∈ W 0) (h3 : 3 ∈ W 0) (h1 : 1 ∈ W 1)
    (hW2 : ∀ w ∈ W 2, 4 ≤ w ∧ w - 1 ∈ W 1) :
    ¬ (⋃ i, (W i).binaryPowerBasis).IsMinimalAsymptoticAddBasisOfOrder 3 := by
  intro hmin
  rw [Set.isMinimalAsymptoticAddBasisOfOrder_iff_infinite_essentialSumset] at hmin
  have h4A : 4 ∈ ⋃ i, (W i).binaryPowerBasis :=
    Set.mem_iUnion.mpr ⟨0, by simpa using Set.two_pow_mem_binaryPowerBasis h2⟩
  have hfin : ((⋃ i, (W i).binaryPowerBasis).essentialSumset 3 4).Finite :=
    (Set.finite_Iic 36).subset
      (essentialSumset_three_four_subset_Iic_of_pred_mem hdisj hcov h0 h2 h3 h1 hW2)
  exact hfin.not_infinite (hmin.2 4 h4A)

/-! ### 3. Ultimately `12`-periodic counterexample partition and disproofs -/

/-- Ultimately `12`-periodic `3`-coloring of `ℕ` with initial prefix `[0, 1, 0, 0, 1, 2]` on
`0, …, 5` and repeating period `[1, 2, 1, 2, 1, 2, 0, 0, 0, 0, 1, 2]` for `n ≥ 6`. -/
def pointwiseColor (n : ℕ) : Fin 3 :=
  if hn : n < 6 then
    ![0, 1, 0, 0, 1, 2] ⟨n, hn⟩
  else
    ![1, 2, 1, 2, 1, 2, 0, 0, 0, 0, 1, 2] ⟨(n - 6) % 12, Nat.mod_lt _ (by omega)⟩

/-- Definitional unfolding of `Papers.arxiv_2301_11148.pointwiseColor`. -/
theorem pointwiseColor_def :
    pointwiseColor = fun n ↦
      if hn : n < 6 then
        ![0, 1, 0, 0, 1, 2] ⟨n, hn⟩
      else
        ![1, 2, 1, 2, 1, 2, 0, 0, 0, 0, 1, 2] ⟨(n - 6) % 12, Nat.mod_lt _ (by omega)⟩ := by
  rfl

/-- Initial-prefix formula for `pointwiseColor` when `n < 6`. -/
theorem pointwiseColor_of_lt_six {n : ℕ} (hn : n < 6) :
    pointwiseColor n = ![0, 1, 0, 0, 1, 2] ⟨n, hn⟩ := by
  unfold pointwiseColor
  simp [hn]

/-- Periodic-tail formula for `pointwiseColor` when `6 ≤ n`. -/
theorem pointwiseColor_of_six_le {n : ℕ} (hn : 6 ≤ n) :
    pointwiseColor n =
      ![1, 2, 1, 2, 1, 2, 0, 0, 0, 0, 1, 2] ⟨(n - 6) % 12, Nat.mod_lt _ (by omega)⟩ := by
  unfold pointwiseColor
  rw [dite_eq_right_iff]
  intro h
  omega

/-- Periodicity of `pointwiseColor` with period `12` for `n ≥ 6`. -/
theorem pointwiseColor_add_twelve {n : ℕ} (hn : 6 ≤ n) :
    pointwiseColor (n + 12) = pointwiseColor n := by
  rw [pointwiseColor_of_six_le (by omega), pointwiseColor_of_six_le hn]
  have hmod : (n + 12 - 6) % 12 = (n - 6) % 12 := by
    have hrew : n + 12 - 6 = (n - 6) + 12 := by omega
    rw [hrew, Nat.add_mod_right]
  congr 1
  exact Fin.ext hmod

/-- Partition `Fin 3 → Set ℕ` into the fibers of `pointwiseColor`. -/
def pointwisePartition (j : Fin 3) : Set ℕ :=
  {n : ℕ | pointwiseColor n = j}

/-- Definitional unfolding of `Papers.arxiv_2301_11148.pointwisePartition`. -/
theorem pointwisePartition_def (j : Fin 3) :
    pointwisePartition j = {n : ℕ | pointwiseColor n = j} := by
  rfl

/-- Membership characterization for `Papers.arxiv_2301_11148.pointwisePartition`. -/
@[simp]
theorem mem_pointwisePartition_iff {j : Fin 3} {n : ℕ} :
    n ∈ pointwisePartition j ↔ pointwiseColor n = j := by
  rfl

/-- The three fiber sets `pointwisePartition j` are pairwise disjoint. -/
theorem pairwise_disjoint_pointwisePartition :
    Pairwise fun i j ↦ Disjoint (pointwisePartition i) (pointwisePartition j) := by
  intro i j hij
  refine Set.disjoint_left.mpr fun n hni hnj ↦ hij ?_
  rw [mem_pointwisePartition_iff] at hni hnj
  exact hni.symm.trans hnj

/-- The three fiber sets `pointwisePartition j` cover `ℕ`. -/
theorem iUnion_pointwisePartition : ⋃ j, pointwisePartition j = Set.univ := by
  ext n
  simp

private lemma card_filter_pointwiseColor_add_twelve {a : ℕ} (ha : 6 ≤ a) (j : Fin 3) :
    ((Finset.range (a + 12)).filter (fun n ↦ pointwiseColor n = j)).card =
      ((Finset.range a).filter (fun n ↦ pointwiseColor n = j)).card + 4 := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le ha
  induction d with
  | zero => fin_cases j <;> decide
  | succ d ih =>
    have hstep : 6 + (d + 1) + 12 = (6 + d + 12) + 1 := by omega
    have hbase : 6 + (d + 1) = (6 + d) + 1 := by omega
    have ih' : ((Finset.range (6 + d + 12)).filter (fun n ↦ pointwiseColor n = j)).card =
        ((Finset.range (6 + d)).filter (fun n ↦ pointwiseColor n = j)).card + 4 := ih (by omega)
    rw [hstep, hbase]
    rw [Finset.range_add_one (n := 6 + d + 12), Finset.range_add_one (n := 6 + d)]
    have hper : pointwiseColor (6 + d + 12) = pointwiseColor (6 + d) := by
      have : 6 + d + 12 = (6 + d) + 12 := rfl
      rw [this, pointwiseColor_add_twelve (by omega)]
    rw [Finset.filter_insert, Finset.filter_insert, hper]
    by_cases hc : pointwiseColor (6 + d) = j
    · simp only [hc, ↓reduceIte]
      have h1 : 6 + d + 12 ∉ (Finset.range (6 + d + 12)).filter
          (fun n ↦ pointwiseColor n = j) := by simp
      have h2 : 6 + d ∉ (Finset.range (6 + d)).filter (fun n ↦ pointwiseColor n = j) := by
        simp
      rw [Finset.card_insert_of_notMem h1, Finset.card_insert_of_notMem h2, ih']
    · simp only [hc, ↓reduceIte]
      exact ih'

private lemma ncard_pointwisePartition_inter_Iio_eq_card_filter (j : Fin 3) (N : ℕ) :
    (pointwisePartition j ∩ Set.Iio N).ncard =
      ((Finset.range N).filter (fun n ↦ pointwiseColor n = j)).card := by
  have hset : pointwisePartition j ∩ Set.Iio N =
      (((Finset.range N).filter (fun n ↦ pointwiseColor n = j) : Finset ℕ) : Set ℕ) := by
    ext n; simp [and_comm]
  rw [hset, Set.ncard_coe_finset]

/-- Prefix count of `pointwisePartition 0` at `3 * (4 * m + 3)` equals `4 * m + 3`. -/
theorem ncard_pointwisePartition_zero_inter_Iio (m : ℕ) :
    (pointwisePartition 0 ∩ Set.Iio (3 * (4 * m + 3))).ncard = 4 * m + 3 := by
  rw [ncard_pointwisePartition_inter_Iio_eq_card_filter]
  induction m with
  | zero => decide
  | succ m ih =>
    have hrew : 3 * (4 * (m + 1) + 3) = 3 * (4 * m + 3) + 12 := by omega
    rw [hrew, card_filter_pointwiseColor_add_twelve (by omega), ih]; omega

/-- Prefix count of `pointwisePartition 1` at `3 * (4 * m + 2)` equals `4 * m + 2`. -/
theorem ncard_pointwisePartition_one_inter_Iio (m : ℕ) :
    (pointwisePartition 1 ∩ Set.Iio (3 * (4 * m + 2))).ncard = 4 * m + 2 := by
  rw [ncard_pointwisePartition_inter_Iio_eq_card_filter]
  induction m with
  | zero => decide
  | succ m ih =>
    have hrew : 3 * (4 * (m + 1) + 2) = 3 * (4 * m + 2) + 12 := by omega
    rw [hrew, card_filter_pointwiseColor_add_twelve (by omega), ih]; omega

/-- Prefix count of `pointwisePartition 2` at `3 * (4 * m + 4)` equals `4 * m + 4`. -/
theorem ncard_pointwisePartition_two_inter_Iio (m : ℕ) :
    (pointwisePartition 2 ∩ Set.Iio (3 * (4 * m + 4))).ncard = 4 * m + 4 := by
  rw [ncard_pointwisePartition_inter_Iio_eq_card_filter]
  induction m with
  | zero => decide
  | succ m ih =>
    have hrew : 3 * (4 * (m + 1) + 4) = 3 * (4 * m + 4) + 12 := by omega
    rw [hrew, card_filter_pointwiseColor_add_twelve (by omega), ih]; omega

/-- Each class `pointwisePartition j` achieves
`(pointwisePartition j ∩ Set.Iic (3 * t - 1)).ncard = t` for infinitely many `t ≥ 1`. -/
theorem infinite_pointwise_prefix_card_pointwisePartition :
    ∀ j : Fin 3,
      {t : ℕ | 1 ≤ t ∧ (pointwisePartition j ∩ Set.Iic (3 * t - 1)).ncard = t}.Infinite := by
  have hIic : ∀ (j : Fin 3) {t : ℕ}, 1 ≤ t →
      pointwisePartition j ∩ Set.Iic (3 * t - 1) = pointwisePartition j ∩ Set.Iio (3 * t) :=
    fun j _ ht ↦ Set.ext fun _ ↦ and_congr_right fun _ ↦ by
      simp only [Set.mem_Iic, Set.mem_Iio]; omega
  intro j
  fin_cases j
  · refine Set.infinite_of_injective_forall_mem (f := fun m : ℕ ↦ 4 * m + 3)
      (fun m₁ m₂ h ↦ by dsimp only at h; omega) fun m ↦ ⟨by omega, ?_⟩
    change (pointwisePartition 0 ∩ Set.Iic (3 * (4 * m + 3) - 1)).ncard = 4 * m + 3
    rw [hIic 0 (by omega)]
    exact ncard_pointwisePartition_zero_inter_Iio m
  · refine Set.infinite_of_injective_forall_mem (f := fun m : ℕ ↦ 4 * m + 2)
      (fun m₁ m₂ h ↦ by dsimp only at h; omega) fun m ↦ ⟨by omega, ?_⟩
    change (pointwisePartition 1 ∩ Set.Iic (3 * (4 * m + 2) - 1)).ncard = 4 * m + 2
    rw [hIic 1 (by omega)]
    exact ncard_pointwisePartition_one_inter_Iio m
  · refine Set.infinite_of_injective_forall_mem (f := fun m : ℕ ↦ 4 * m + 4)
      (fun m₁ m₂ h ↦ by dsimp only at h; omega) fun m ↦ ⟨by omega, ?_⟩
    change (pointwisePartition 2 ∩ Set.Iic (3 * (4 * m + 4) - 1)).ncard = 4 * m + 4
    rw [hIic 2 (by omega)]
    exact ncard_pointwisePartition_two_inter_Iio m

/-- Integer-indexed pointwise prefix balance for `pointwisePartition`. -/
theorem infinite_int_pointwise_prefix_card_pointwisePartition :
    ∀ j : Fin 3,
      {t : ℤ | ({n : ℕ | n ∈ pointwisePartition j ∧ (n : ℤ) ≤ 3 * t - 1}.ncard : ℤ) =
        t}.Infinite := by
  intro j
  refine ((infinite_pointwise_prefix_card_pointwisePartition j).image (f := Nat.cast)
    (fun _ _ _ _ h ↦ Nat.cast_inj.mp h)).mono ?_
  rintro _ ⟨t, ⟨ht1, htc⟩, rfl⟩
  change ({n : ℕ | n ∈ pointwisePartition j ∧ (n : ℤ) ≤ 3 * (t : ℤ) - 1}.ncard : ℤ) = (t : ℤ)
  have hset : {n : ℕ | n ∈ pointwisePartition j ∧ (n : ℤ) ≤ 3 * (t : ℤ) - 1} =
      pointwisePartition j ∩ Set.Iic (3 * t - 1) :=
    Set.ext fun n ↦ and_congr_right fun _ ↦ by simp only [Set.mem_Iic]; omega
  rw [hset, htc]

/-- Every fiber `pointwisePartition j` (`j : Fin 3`) is infinite. -/
theorem infinite_pointwisePartition : ∀ j : Fin 3, (pointwisePartition j).Infinite := by
  intro j
  by_contra hfin
  rw [Set.not_infinite] at hfin
  obtain ⟨t, ⟨-, htc⟩, hgt⟩ :=
    (infinite_pointwise_prefix_card_pointwisePartition j).exists_gt (pointwisePartition j).ncard
  have hle : (pointwisePartition j ∩ Set.Iic (3 * t - 1)).ncard ≤ (pointwisePartition j).ncard :=
    Set.ncard_le_ncard Set.inter_subset_left hfin
  omega

private lemma pred_mem_pointwisePartition_one_of_mem_two {w : ℕ}
    (hw : w ∈ pointwisePartition 2) : 4 ≤ w ∧ w - 1 ∈ pointwisePartition 1 := by
  rw [mem_pointwisePartition_iff] at hw ⊢
  by_cases h6 : w < 6
  · rcases w with _ | _ | _ | _ | _ | _ | w
    · exfalso; revert hw; decide
    · exfalso; revert hw; decide
    · exfalso; revert hw; decide
    · exfalso; revert hw; decide
    · exfalso; revert hw; decide
    · decide
    · omega
  · push Not at h6
    rw [pointwiseColor_of_six_le h6] at hw
    have hrmem : (![1, 2, 1, 2, 1, 2, 0, 0, 0, 0, 1, 2] : Fin 12 → Fin 3)
        ⟨(w - 6) % 12, Nat.mod_lt _ (by omega)⟩ = 2 := hw
    have hrcases : ∀ (rv : ℕ) (hrv : rv < 12),
        (![1, 2, 1, 2, 1, 2, 0, 0, 0, 0, 1, 2] : Fin 12 → Fin 3) ⟨rv, hrv⟩ = 2 →
        rv = 1 ∨ rv = 3 ∨ rv = 5 ∨ rv = 11 := by
      intro rv hrv hval
      rcases rv with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | rv
      · exfalso; revert hval; decide +revert
      · exact Or.inl rfl
      · exfalso; revert hval; decide +revert
      · exact Or.inr (Or.inl rfl)
      · exfalso; revert hval; decide +revert
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exfalso; revert hval; decide +revert
      · exfalso; revert hval; decide +revert
      · exfalso; revert hval; decide +revert
      · exfalso; revert hval; decide +revert
      · exfalso; revert hval; decide +revert
      · exact Or.inr (Or.inr (Or.inr rfl))
      · omega
    have hmod_cases : (w - 6) % 12 = 1 ∨ (w - 6) % 12 = 3 ∨ (w - 6) % 12 = 5 ∨
        (w - 6) % 12 = 11 := hrcases ((w - 6) % 12) (Nat.mod_lt _ (by omega)) hrmem
    have h1le : 1 ≤ (w - 6) % 12 := by rcases hmod_cases with h | h | h | h <;> omega
    have hw7 : 7 ≤ w := by
      have hdiv : 12 * ((w - 6) / 12) + (w - 6) % 12 = w - 6 := Nat.div_add_mod (w - 6) 12
      omega
    refine ⟨by omega, ?_⟩
    rw [pointwiseColor_of_six_le (by omega)]
    have hdiv : w - 6 = 12 * ((w - 6) / 12) + (w - 6) % 12 := (Nat.div_add_mod (w - 6) 12).symm
    have hwm1 : w - 1 - 6 = 12 * ((w - 6) / 12) + ((w - 6) % 12 - 1) := by omega
    have hmod_m1 : (w - 1 - 6) % 12 = (w - 6) % 12 - 1 := by
      rw [hwm1, Nat.mul_add_mod]
      exact Nat.mod_eq_of_lt (by have := Nat.mod_lt (w - 6) (by omega : 0 < 12); omega)
    rcases hmod_cases with h | h | h | h
    · have hfin : (⟨(w - 1 - 6) % 12, Nat.mod_lt _ (by omega)⟩ : Fin 12) = ⟨0, by decide⟩ :=
        Fin.ext (by dsimp only; omega)
      rw [hfin]; decide
    · have hfin : (⟨(w - 1 - 6) % 12, Nat.mod_lt _ (by omega)⟩ : Fin 12) = ⟨2, by decide⟩ :=
        Fin.ext (by dsimp only; omega)
      rw [hfin]; decide
    · have hfin : (⟨(w - 1 - 6) % 12, Nat.mod_lt _ (by omega)⟩ : Fin 12) = ⟨4, by decide⟩ :=
        Fin.ext (by dsimp only; omega)
      rw [hfin]; decide
    · have hfin : (⟨(w - 1 - 6) % 12, Nat.mod_lt _ (by omega)⟩ : Fin 12) = ⟨10, by decide⟩ :=
        Fin.ext (by dsimp only; omega)
      rw [hfin]; decide

/-- Despite satisfying pointwise prefix balance for each `j : Fin 3`,
`⋃ j, (pointwisePartition j).binaryPowerBasis` is not a minimal asymptotic additive basis of order
`3`. -/
theorem not_isMinimalAsymptoticAddBasisOfOrder_pointwisePartition :
    ¬ (⋃ j : Fin 3, (pointwisePartition j).binaryPowerBasis).IsMinimalAsymptoticAddBasisOfOrder
      3 := by
  refine not_isMinimalAsymptoticAddBasisOfOrder_three_of_pred_mem
    pairwise_disjoint_pointwisePartition iUnion_pointwisePartition
    (by rw [mem_pointwisePartition_iff]; decide)
    (by rw [mem_pointwisePartition_iff]; decide)
    (by rw [mem_pointwisePartition_iff]; decide)
    (by rw [mem_pointwisePartition_iff]; decide) ?_
  intro w hw
  exact pred_mem_pointwisePartition_one_of_mem_two hw

/-- **Disproof of the pointwise prefix-balance claim in `ℕ`.**
There exist `h ≥ 2` (namely `h = 3`) and a partition `W : Fin h → Set ℕ` of `ℕ` into infinite
sets such that every `W j` satisfies `|(W j ∩ Set.Iic (h * t - 1))| = t` for infinitely many
`t ≥ 1`, yet `⋃ j, (W j).binaryPowerBasis` is not a minimal asymptotic additive basis of order
`h`. -/
theorem not_forall_isMinimalAsymptoticAddBasisOfOrder_of_pointwise_prefix_card :
    ¬ ∀ (h : ℕ), 2 ≤ h → ∀ (W : Fin h → Set ℕ),
      (Pairwise fun i j ↦ Disjoint (W i) (W j)) →
      ⋃ j, W j = Set.univ →
      (∀ j, (W j).Infinite) →
      (∀ j, {t : ℕ | 1 ≤ t ∧ (W j ∩ Set.Iic (h * t - 1)).ncard = t}.Infinite) →
      (⋃ j, (W j).binaryPowerBasis).IsMinimalAsymptoticAddBasisOfOrder h := by
  intro hall
  exact not_isMinimalAsymptoticAddBasisOfOrder_pointwisePartition
    (hall 3 (by omega) pointwisePartition pairwise_disjoint_pointwisePartition
      iUnion_pointwisePartition infinite_pointwisePartition
      infinite_pointwise_prefix_card_pointwisePartition)

/-- **Disproof of the pointwise prefix-balance claim in `ℤ`.**
There exist `h ≥ 2` (namely `h = 3`) and a partition `W : Fin h → Set ℕ` of `ℕ` into infinite
sets such that every `W j` satisfies `({n ∈ W j | (n : ℤ) ≤ h * t - 1}.ncard : ℤ) = t` for
infinitely many integers `t : ℤ`, yet `⋃ j, (W j).binaryPowerBasis` is not a minimal asymptotic
additive basis of order `h`. -/
theorem not_forall_isMinimalAsymptoticAddBasisOfOrder_of_int_pointwise_prefix_card :
    ¬ ∀ (h : ℕ), 2 ≤ h → ∀ (W : Fin h → Set ℕ),
      (Pairwise fun i j ↦ Disjoint (W i) (W j)) →
      ⋃ j, W j = Set.univ →
      (∀ j, (W j).Infinite) →
      (∀ j, {t : ℤ |
        ({n : ℕ | n ∈ W j ∧ (n : ℤ) ≤ (h : ℤ) * t - 1}.ncard : ℤ) = t}.Infinite) →
      (⋃ j, (W j).binaryPowerBasis).IsMinimalAsymptoticAddBasisOfOrder h := by
  intro hall
  exact not_isMinimalAsymptoticAddBasisOfOrder_pointwisePartition
    (hall 3 (by omega) pointwisePartition pairwise_disjoint_pointwisePartition
      iUnion_pointwisePartition infinite_pointwisePartition
      infinite_int_pointwise_prefix_card_pointwisePartition)

end Papers.arxiv_2301_11148
