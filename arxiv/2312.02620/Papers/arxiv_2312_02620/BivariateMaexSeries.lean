module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Subhash Chand Bhoria, Pramod Eyyunni,
   Runqiao Li, "On the combinatorics of r-chain minimal and maximal excludants",
   arXiv:2312.02620, https://arxiv.org/abs/2312.02620v1, DOI:
   https://doi.org/10.1016/j.disc.2024.114187. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2312_02620.LargestPartSeries

import PaperLib.Analysis.QCalculus.QBinomial

/-!
# Bounded-Gap Series and Bivariate Generating Series $\mathbb{P}_r^+(z, q)$

Generating function over $\mathcal{P}_r^0(n)$ of $\mathrm{maex}(\lambda; r) - \Omega_r(\lambda)$,
definition of the bivariate generating series $\mathbb{P}_r^+(z, q)$ over $\mathcal{P}_r^+(n)$,
and its closed $q$-series identity for $0 < r$, $\lVert q \rVert < 1$, and $\lVert z q \rVert < 1$,
supporting Section 4 of `main.tex` (`arXiv:2312.02620`, *On the
combinatorics of $r$-chain minimal and maximal excludants*, Bhoria--Eyyunni--Li).

## Main declarations

All declarations live in the `Papers.arxiv_2312_02620` namespace:
* Bounded-gap generating function over $\mathcal{P}_r^0(n)$:
  `tsum_boundedGapPartitions_maexChain_sub_omegaCapWeight`.
* Bivariate generating series $\mathbb{P}_r^+(z, q)$ and its closed $q$-series evaluation:
  `bivariateMaexPlusSeries`, `bivariateMaexPlusSeries_def`,
  `bivariateMaexPlusSeries_eq_tsum_unboundedGapPartitions`, `bivariateMaexPlusSeries_eq`.

## Source correspondence

* `main.tex` (`arXiv:2312.02620`), Section 4:
  `tsum_boundedGapPartitions_maexChain_sub_omegaCapWeight`, `bivariateMaexPlusSeries`,
  `bivariateMaexPlusSeries_eq`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2312_02620

open Filter Nat.Partition
open scoped BigOperators Topology

/-! ### Bounded-Gap Series and Bivariate Series $\mathbb{P}_r^+(z, q)$ -/

/-- Generating function over $\mathcal{P}_r^0(n)$ of $\mathrm{maex}(\lambda; r) - \Omega_r(\lambda)$
for $0 < r$ and $\lVert q \rVert < 1$. -/
theorem tsum_boundedGapPartitions_maexChain_sub_omegaCapWeight {q : ℂ} (hq : ‖q‖ < 1) {r : ℕ}
    (hr : 0 < r) :
    (∑' n : ℕ,
      (∑ p ∈ boundedGapPartitions n r, ((maexChain p r : ℂ) - (omegaCapWeight r p : ℂ))) *
        q ^ n) =
      -TauCeti.qPochhammerInf (q ^ (r + 1)) (q ^ (r + 1)) / TauCeti.qPochhammerInf q q := by
  have hterm : ∀ n : ℕ,
      (∑ p ∈ boundedGapPartitions n r, ((maexChain p r : ℂ) - (omegaCapWeight r p : ℂ))) * q ^ n =
        -(((countRestricted n (r + 1)).card : ℂ) * q ^ n) := fun n ↦ by
    have hsum : (∑ p ∈ boundedGapPartitions n r,
        ((maexChain p r : ℂ) - (omegaCapWeight r p : ℂ))) =
        -((boundedGapPartitions n r).card : ℂ) := by
      calc (∑ p ∈ boundedGapPartitions n r, ((maexChain p r : ℂ) - (omegaCapWeight r p : ℂ)))
          = ∑ _p ∈ boundedGapPartitions n r, (-1 : ℂ) := Finset.sum_congr rfl fun p hp ↦ by
              rw [(mem_boundedGapPartitions_iff_maexChain_eq_zero hr).mp hp,
                omegaCapWeight_of_mem_boundedGapPartitions hp]; norm_num
        _ = -((boundedGapPartitions n r).card : ℂ) := by
              rw [Finset.sum_const, nsmul_eq_mul]; ring
    rw [hsum, card_boundedGapPartitions_eq_card_countRestricted, neg_mul]
  rw [tsum_congr hterm, tsum_neg, tsum_card_countRestricted_mul_pow hq (Nat.succ_pos r), neg_div]

/-- Bivariate generating series $\mathbb{P}_r^+(z, q)$ summing $|\mathcal{P}_r^+(m, n)| z^m q^n$
over all $n \ge 0$ and all $r$-chain maximal excludant values $m$ occurring in
`unboundedGapPartitions n r`. -/
noncomputable def bivariateMaexPlusSeries (r : ℕ) (z q : ℂ) : ℂ :=
  ∑' n : ℕ, (∑ m ∈ (unboundedGapPartitions n r).image (fun p ↦ maexChain p r),
    ((maexChainEqPartitions n r m).card : ℂ) * z ^ m) * q ^ n

/-- Definitional unfolding of `bivariateMaexPlusSeries`. -/
theorem bivariateMaexPlusSeries_def (r : ℕ) (z q : ℂ) :
    bivariateMaexPlusSeries r z q =
      ∑' n : ℕ, (∑ m ∈ (unboundedGapPartitions n r).image (fun p ↦ maexChain p r),
        ((maexChainEqPartitions n r m).card : ℂ) * z ^ m) * q ^ n := by rfl

/-- Partition-sum form of `bivariateMaexPlusSeries r z q` over `unboundedGapPartitions n r`. -/
theorem bivariateMaexPlusSeries_eq_tsum_unboundedGapPartitions (r : ℕ) (z q : ℂ) :
    bivariateMaexPlusSeries r z q =
      ∑' n : ℕ, (∑ p ∈ unboundedGapPartitions n r, z ^ maexChain p r) * q ^ n := by
  rw [bivariateMaexPlusSeries_def]
  refine tsum_congr fun n ↦ ?_
  congr 1
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun p : n.Partition ↦ maexChain p r)
    (fun _ hp ↦ Finset.mem_image_of_mem _ hp)]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [← maexChainEqPartitions_def,
    Finset.sum_congr rfl fun p hp ↦ by rw [(mem_maexChainEqPartitions.mp hp).2],
    Finset.sum_const, nsmul_eq_mul]

private lemma hasSum_card_countRestricted_largestPart_le {q : ℂ} (hq : ‖q‖ < 1) {m : ℕ}
    (hm : 0 < m) (k : ℕ) :
    HasSum (fun c : ℕ ↦
      (((countRestricted c m).filter fun ν ↦ ν.largestPart ≤ k).card : ℂ) * q ^ c)
      (TauCeti.qPochhammer (q ^ m) (q ^ m) k / TauCeti.qPochhammer q q k) := by
  induction k with
  | zero =>
    rw [TauCeti.qPochhammer_zero, TauCeti.qPochhammer_zero, div_one]
    refine (hasSum_ite_eq 0 (1 : ℂ)).congr_fun fun c ↦ ?_
    rcases Nat.eq_zero_or_pos c with rfl | hc
    · have : ((countRestricted 0 m).filter fun ν : (0 : ℕ).Partition ↦ ν.largestPart ≤ 0) =
          Finset.univ := by
        ext ν; simp [countRestricted]
      rw [ite_eq_left rfl, this, Finset.card_univ, Fintype.card_unique]; simp
    · rw [ite_eq_right hc.ne', Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr
        fun _ _ hν ↦ hc.ne' (largestPart_eq_zero_iff.mp (Nat.le_zero.mp hν))), Nat.cast_zero,
        zero_mul]
  | succ k ih =>
    let single : ℕ → ℕ := fun b ↦
      ((countRestricted b m).filter fun p : b.Partition ↦ ∀ x ∈ p.parts, x = k + 1).card
    have hsingle_eq : ∀ b : ℕ, single b = if ∃ j < m, b = (k + 1) * j then 1 else 0 := fun b ↦ by
      dsimp only [single]; split_ifs with h
      · obtain ⟨j, hjm, rfl⟩ := h
        let p₀ : ((k + 1) * j).Partition := ⟨Multiset.replicate j (k + 1),
          fun hx ↦ (Multiset.mem_replicate.mp hx).2 ▸ Nat.succ_pos k,
          by rw [Multiset.sum_replicate, smul_eq_mul, mul_comm]⟩
        suffices ((countRestricted ((k + 1) * j) m).filter
            fun p ↦ ∀ x ∈ p.parts, x = k + 1) = {p₀} by rw [this, Finset.card_singleton]
        refine Finset.eq_singleton_iff_unique_mem.mpr ⟨Finset.mem_filter.mpr
          ⟨by rw [countRestricted, Finset.mem_filter]; refine ⟨Finset.mem_univ _, fun i hi ↦ ?_⟩
              obtain rfl := (Multiset.mem_replicate.mp hi).2
              dsimp only [p₀]; rw [Multiset.count_replicate_self]; exact hjm,
            fun _ hx ↦ (Multiset.mem_replicate.mp hx).2⟩, fun p hp ↦ ?_⟩
        have hrep := Multiset.eq_replicate_card.mpr (Finset.mem_filter.mp hp).2
        have hs := congrArg Multiset.sum hrep
        rw [p.parts_sum, Multiset.sum_replicate, smul_eq_mul, mul_comm _ (k + 1)] at hs
        exact Nat.Partition.ext (by rw [hrep, Nat.eq_of_mul_eq_mul_left (Nat.succ_pos k) hs.symm])
      · refine Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun p hpm hall ↦ ?_)
        rw [countRestricted, Finset.mem_filter] at hpm
        have hrep := Multiset.eq_replicate_card.mpr hall
        have hs := congrArg Multiset.sum hrep
        rw [p.parts_sum, Multiset.sum_replicate, smul_eq_mul, mul_comm _ (k + 1)] at hs
        refine h ⟨p.parts.card, ?_, hs⟩
        rcases Nat.eq_zero_or_pos p.parts.card with hc0 | hcp
        · omega
        · have hmem : k + 1 ∈ p.parts := hrep ▸ Multiset.mem_replicate.mpr ⟨hcp.ne', rfl⟩
          have := hpm.2 (k + 1) hmem
          rwa [hrep, Multiset.count_replicate_self] at this
    have hsingle_sum : HasSum (fun b : ℕ ↦ (single b : ℂ) * q ^ b)
        ((1 - (q ^ m) ^ (k + 1)) / (1 - q ^ (k + 1))) := by
      have hinj : Function.Injective (fun j : ℕ ↦ (k + 1) * j) :=
        mul_right_injective₀ (Nat.succ_ne_zero k)
      have hsup : ∀ b ∉ (Finset.range m).image (fun j ↦ (k + 1) * j), (single b : ℂ) * q ^ b = 0 :=
        fun b hb ↦ by
          rw [hsingle_eq b, ite_eq_right (fun ⟨j, hjm, hbj⟩ ↦ hb (Finset.mem_image.mpr
            ⟨j, Finset.mem_range.mpr hjm, hbj.symm⟩)), Nat.cast_zero, zero_mul]
      have hts : HasSum (fun b : ℕ ↦ (single b : ℂ) * q ^ b)
          (∑ b ∈ (Finset.range m).image (fun j ↦ (k + 1) * j), (single b : ℂ) * q ^ b) :=
        hasSum_sum_of_ne_finset_zero hsup
      rw [Finset.sum_image (fun _ _ _ _ h ↦ hinj h)] at hts
      have hqne : q ^ (k + 1) ≠ 1 := fun heq ↦ by
        have hlt : ‖q ^ (k + 1)‖ < 1 := by
          rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (Nat.succ_ne_zero k)
        rw [heq, norm_one] at hlt; exact hlt.false
      have hgeom := geom_sum_eq hqne m
      rw [show (q ^ (k + 1)) ^ m - 1 = -((1 : ℂ) - (q ^ m) ^ (k + 1)) by
        rw [← pow_mul, ← pow_mul, mul_comm m (k + 1)]; ring,
        show q ^ (k + 1) - 1 = -(1 - q ^ (k + 1)) by ring, neg_div_neg_eq] at hgeom
      have hsum_eq : (∑ j ∈ Finset.range m, (single ((k + 1) * j) : ℂ) * q ^ ((k + 1) * j)) =
          (1 - (q ^ m) ^ (k + 1)) / (1 - q ^ (k + 1)) := by
        rw [← hgeom]; refine Finset.sum_congr rfl fun j hj ↦ ?_
        rw [hsingle_eq, ite_eq_left ⟨j, Finset.mem_range.mp hj, rfl⟩, Nat.cast_one, one_mul,
          pow_mul]
      rwa [hsum_eq] at hts
    have hnorm_ih : Summable fun c : ℕ ↦
        ‖(((countRestricted c m).filter fun ν ↦ ν.largestPart ≤ k).card : ℂ) * q ^ c‖ := by
      refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun c ↦ ?_)
        (summable_norm_card_countRestricted_mul_pow hq m)
      simp only [norm_mul, Complex.norm_natCast]
      exact mul_le_mul_of_nonneg_right
        (Nat.cast_le.mpr (Finset.card_le_card (Finset.filter_subset _ _))) (norm_nonneg _)
    have hnorm_s : Summable fun b : ℕ ↦ ‖(single b : ℂ) * q ^ b‖ := by
      refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun b ↦ ?_)
        (summable_norm_card_countRestricted_mul_pow hq m)
      simp only [single, norm_mul, Complex.norm_natCast]
      exact mul_le_mul_of_nonneg_right
        (Nat.cast_le.mpr (Finset.card_le_card (Finset.filter_subset _ _))) (norm_nonneg _)
    have hcauchy := hasSum_natCast_cauchy_antidiagonal hnorm_ih hnorm_s ih hsingle_sum
    have hrhs : (TauCeti.qPochhammer (q ^ m) (q ^ m) k / TauCeti.qPochhammer q q k) *
        ((1 - (q ^ m) ^ (k + 1)) / (1 - q ^ (k + 1))) =
        TauCeti.qPochhammer (q ^ m) (q ^ m) (k + 1) / TauCeti.qPochhammer q q (k + 1) := by
      rw [div_mul_div_comm, TauCeti.qPochhammer_succ, TauCeti.qPochhammer_succ, pow_succ',
        pow_succ']
    rw [hrhs] at hcauchy
    refine hcauchy.congr_fun fun c ↦ ?_
    congr 2
    let S := (Finset.antidiagonal c).sigma fun ab ↦
      ((countRestricted ab.1 m).filter fun ν ↦ ν.largestPart ≤ k) ×ˢ
        ((countRestricted ab.2 m).filter fun p ↦ ∀ x ∈ p.parts, x = k + 1)
    have hScard : S.card = ∑ ab ∈ Finset.antidiagonal c,
        ((countRestricted ab.1 m).filter fun ν ↦ ν.largestPart ≤ k).card * single ab.2 := by
      rw [Finset.card_sigma]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.card_product _ _
    let mkAdd : ∀ s ∈ S, c.Partition := fun s hs ↦
      ⟨s.2.1.parts + s.2.2.parts,
        fun hx ↦ (Multiset.mem_add.mp hx).elim s.2.1.parts_pos s.2.2.parts_pos,
        by rw [Multiset.sum_add, s.2.1.parts_sum, s.2.2.parts_sum,
          Finset.mem_antidiagonal.mp (Finset.mem_sigma.mp hs).1]⟩
    rw [← hScard]; symm
    refine Finset.card_bij mkAdd (fun s hs ↦ ?_) (fun s₁ hs₁ s₂ hs₂ heq ↦ ?_) (fun ν hν ↦ ?_)
    · obtain ⟨h1, h2⟩ := Finset.mem_product.mp (Finset.mem_sigma.mp hs).2
      obtain ⟨h1c, h1l⟩ := Finset.mem_filter.mp h1
      obtain ⟨h2c, h2e⟩ := Finset.mem_filter.mp h2
      rw [countRestricted, Finset.mem_filter] at h1c h2c
      refine Finset.mem_filter.mpr ⟨by
        rw [countRestricted, Finset.mem_filter]; refine ⟨Finset.mem_univ _, fun x hx ↦ ?_⟩
        change (s.2.1.parts + s.2.2.parts).count x < m at *
        rw [Multiset.count_add]
        rcases (Multiset.mem_add.mp hx) with hx1 | hx2
        · have hxk : x ≤ k := (le_largestPart_of_mem hx1).trans h1l
          have hn2 : x ∉ s.2.2.parts := fun h ↦ by have := h2e x h; omega
          rw [Multiset.count_eq_zero.mpr hn2, add_zero]; exact h1c.2 x hx1
        · obtain rfl := h2e x hx2
          have hn1 : k + 1 ∉ s.2.1.parts := fun h ↦
            ((le_largestPart_of_mem h).trans h1l).not_gt (Nat.lt_succ_self k)
          rw [Multiset.count_eq_zero.mpr hn1, zero_add]; exact h2c.2 _ hx2, ?_⟩
      rcases Nat.eq_zero_or_pos c with rfl | hc_pos
      · simp
      · have hm_in : (mkAdd s hs).largestPart ∈ s.2.1.parts + s.2.2.parts :=
          largestPart_mem_parts hc_pos (mkAdd s hs)
        exact (Multiset.mem_add.mp hm_in).elim
          (fun h ↦ ((le_largestPart_of_mem h).trans h1l).trans (Nat.le_succ k))
          (fun h ↦ (h2e _ h).le)
    · have hparts : s₁.2.1.parts + s₁.2.2.parts = s₂.2.1.parts + s₂.2.2.parts :=
        congrArg Nat.Partition.parts heq
      have hrec : ∀ s ∈ S, (s.2.1.parts + s.2.2.parts).filter (fun x ↦ x ≤ k) = s.2.1.parts ∧
          (s.2.1.parts + s.2.2.parts).filter (fun x ↦ x = k + 1) = s.2.2.parts := fun s hs ↦ by
        obtain ⟨h1, h2⟩ := Finset.mem_product.mp (Finset.mem_sigma.mp hs).2
        have h1l := (Finset.mem_filter.mp h1).2; have h2e := (Finset.mem_filter.mp h2).2
        refine ⟨by rw [Multiset.filter_add,
          Multiset.filter_eq_self.mpr (fun x hx ↦ (le_largestPart_of_mem hx).trans h1l),
          Multiset.filter_eq_nil.mpr (fun x hx hle ↦ by have := h2e x hx; omega), add_zero],
          by rw [Multiset.filter_add,
            Multiset.filter_eq_nil.mpr (fun x hx he ↦ by
              have := (le_largestPart_of_mem hx).trans h1l; omega),
            Multiset.filter_eq_self.mpr h2e, zero_add]⟩
      have hp₁ : s₁.2.1.parts = s₂.2.1.parts := by rw [← (hrec s₁ hs₁).1, hparts, (hrec s₂ hs₂).1]
      have hp₂ : s₁.2.2.parts = s₂.2.2.parts := by rw [← (hrec s₁ hs₁).2, hparts, (hrec s₂ hs₂).2]
      have hab : s₁.1 = s₂.1 := Prod.ext (by rw [← s₁.2.1.parts_sum, hp₁, s₂.2.1.parts_sum])
        (by rw [← s₁.2.2.parts_sum, hp₂, s₂.2.2.parts_sum])
      rcases s₁ with ⟨ab₁, p₁₁, p₁₂⟩; rcases s₂ with ⟨ab₂, p₂₁, p₂₂⟩; subst hab
      exact Sigma.ext rfl (heq_of_eq (Prod.ext (Nat.Partition.ext hp₁) (Nat.Partition.ext hp₂)))
    · obtain ⟨hνc, hνl⟩ := Finset.mem_filter.mp hν
      rw [countRestricted, Finset.mem_filter] at hνc
      let m₁ := ν.parts.filter (fun x ↦ x ≤ k)
      let m₂ := ν.parts.filter (fun x ↦ ¬ x ≤ k)
      have hadd : m₁ + m₂ = ν.parts := Multiset.filter_add_not _ ν.parts
      have hm₂_eq : ∀ x ∈ m₂, x = k + 1 := fun x hx ↦ by
        obtain ⟨hxp, hgt⟩ := Multiset.mem_filter.mp hx
        have := (le_largestPart_of_mem hxp).trans hνl; omega
      let p₁ : m₁.sum.Partition := ⟨m₁, fun hx ↦ ν.parts_pos (Multiset.mem_of_mem_filter hx), rfl⟩
      let p₂ : m₂.sum.Partition := ⟨m₂, fun hx ↦ ν.parts_pos (Multiset.mem_of_mem_filter hx), rfl⟩
      refine ⟨⟨(m₁.sum, m₂.sum), (p₁, p₂)⟩, Finset.mem_sigma.mpr
        ⟨by rw [Finset.mem_antidiagonal, ← Multiset.sum_add, hadd, ν.parts_sum],
          Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨by
            rw [countRestricted, Finset.mem_filter]; refine ⟨Finset.mem_univ _, fun x hx ↦ ?_⟩
            have hxp := Multiset.mem_of_mem_filter hx
            exact lt_of_le_of_lt (Multiset.count_le_of_le x (Multiset.filter_le _ _))
              (hνc.2 x hxp), by
            rcases Nat.eq_zero_or_pos m₁.sum with hs0 | hsp
            · change p₁.largestPart ≤ k
              rw [largestPart_eq_zero_iff.mpr hs0]; exact Nat.zero_le k
            · exact (Multiset.mem_filter.mp (largestPart_mem_parts hsp p₁)).2⟩,
            Finset.mem_filter.mpr ⟨by
              rw [countRestricted, Finset.mem_filter]; refine ⟨Finset.mem_univ _, fun x hx ↦ ?_⟩
              have hxp := Multiset.mem_of_mem_filter hx
              exact lt_of_le_of_lt (Multiset.count_le_of_le x (Multiset.filter_le _ _))
                (hνc.2 x hxp), hm₂_eq⟩⟩⟩, Nat.Partition.ext hadd⟩

private lemma card_boundedGap_smallestPart_one_card_eq {r : ℕ} (hr : 0 < r) (c k : ℕ) :
    ((boundedGapPartitions (c + (k + 1)) r).filter fun hi ↦
      hi.smallestPart = 1 ∧ hi.parts.card = k + 1).card =
      ((countRestricted c (r + 1)).filter fun ν ↦ ν.largestPart ≤ k).card := by
  have hb_pos : 0 < c + (k + 1) := by omega
  let Dom := (boundedGapPartitions (c + (k + 1)) r).filter fun hi ↦
    hi.smallestPart = 1 ∧ hi.parts.card = k + 1
  let mkErase : ∀ hi ∈ Dom, c.Partition := fun hi hhi ↦
    ⟨hi.conjugate.parts.erase (k + 1),
      fun hx ↦ hi.conjugate.parts_pos (Multiset.mem_of_mem_erase hx),
      by
        obtain ⟨_, _, hcard⟩ := Finset.mem_filter.mp hhi
        have hmem : hi.parts.card ∈ hi.conjugate.parts := by
          rw [← largestPart_conjugate]; exact largestPart_mem_parts hb_pos hi.conjugate
        rw [hcard] at hmem
        have hs := congrArg Multiset.sum (Multiset.cons_erase hmem)
        rw [Multiset.sum_cons, hi.conjugate.parts_sum] at hs; omega⟩
  refine Finset.card_bij mkErase
    (fun hi hhi ↦ ?_) (fun hi₁ h₁ hi₂ h₂ heq ↦ ?_) (fun ν hν ↦ ?_)
  · obtain ⟨hbg, hsm, hcard⟩ := Finset.mem_filter.mp hhi
    have hcr := mem_boundedGapPartitions_iff_conjugate_mem_countRestricted.mp hbg
    rw [countRestricted, Finset.mem_filter] at hcr
    have hcnt1 : hi.conjugate.parts.count (k + 1) = 1 := by
      have hcnt := count_conjugate_parts_card hb_pos hi
      rwa [hcard, hsm] at hcnt
    refine Finset.mem_filter.mpr ⟨by
      rw [countRestricted, Finset.mem_filter]; refine ⟨Finset.mem_univ _, fun x hx ↦ ?_⟩
      dsimp only [mkErase] at hx
      have hx_in := Multiset.mem_of_mem_erase hx
      exact lt_of_le_of_lt (Multiset.count_le_of_le x (Multiset.erase_le _ _))
        (hcr.2 x hx_in), ?_⟩
    rcases Nat.eq_zero_or_pos c with rfl | hc_pos
    · simp
    · have hlp_in : (mkErase hi hhi).largestPart ∈ hi.conjugate.parts.erase (k + 1) :=
        largestPart_mem_parts hc_pos (mkErase hi hhi)
      have hle_k1 : (mkErase hi hhi).largestPart ≤ k + 1 := by
        have := le_largestPart_of_mem (Multiset.mem_of_mem_erase hlp_in)
        rwa [largestPart_conjugate, hcard] at this
      have hne_k1 : (mkErase hi hhi).largestPart ≠ k + 1 := fun he ↦ by
        have hc := Multiset.count_pos.mpr (he ▸ hlp_in)
        rw [Multiset.count_erase_self, hcnt1] at hc; omega
      omega
  · obtain ⟨_, _, hc₁⟩ := Finset.mem_filter.mp h₁
    obtain ⟨_, _, hc₂⟩ := Finset.mem_filter.mp h₂
    have hm₁ : k + 1 ∈ hi₁.conjugate.parts := by
      have hm := largestPart_mem_parts hb_pos hi₁.conjugate
      rw [largestPart_conjugate, hc₁] at hm; exact hm
    have hm₂ : k + 1 ∈ hi₂.conjugate.parts := by
      have hm := largestPart_mem_parts hb_pos hi₂.conjugate
      rw [largestPart_conjugate, hc₂] at hm; exact hm
    have hconj_eq : hi₁.conjugate = hi₂.conjugate := Nat.Partition.ext <| by
      have hparts := congrArg Nat.Partition.parts heq
      dsimp only [mkErase] at hparts
      rw [← Multiset.cons_erase hm₁, ← Multiset.cons_erase hm₂, hparts]
    simpa only [conjugate_conjugate] using congrArg conjugate hconj_eq
  · obtain ⟨hνc, hνl⟩ := Finset.mem_filter.mp hν
    rw [countRestricted, Finset.mem_filter] at hνc
    let μ : (c + (k + 1)).Partition := ⟨(k + 1) ::ₘ ν.parts,
      fun hx ↦ (Multiset.mem_cons.mp hx).elim (fun h ↦ h ▸ Nat.succ_pos k) ν.parts_pos,
      by rw [Multiset.sum_cons, ν.parts_sum, add_comm]⟩
    have hnot : k + 1 ∉ ν.parts := fun h ↦ ((le_largestPart_of_mem h).trans hνl).not_gt (by omega)
    have hμ_cr : μ ∈ countRestricted (c + (k + 1)) (r + 1) := by
      rw [countRestricted, Finset.mem_filter]; refine ⟨Finset.mem_univ _, fun x hx ↦ ?_⟩
      dsimp only [μ] at hx ⊢; rw [Multiset.count_cons]
      rcases eq_or_ne x (k + 1) with rfl | hne
      · rw [ite_eq_left rfl, Multiset.count_eq_zero.mpr hnot]; omega
      · rw [ite_eq_right hne]
        exact hνc.2 x ((Multiset.mem_cons.mp hx).resolve_left hne)
    have hμ_lp : μ.largestPart = k + 1 := (largestPart_eq_iff (Nat.succ_pos k)).mpr
      ⟨Multiset.mem_cons_self _ _, fun a ha ↦ (Multiset.mem_cons.mp ha).elim le_of_eq
        fun h ↦ ((le_largestPart_of_mem h).trans hνl).trans (Nat.le_succ k)⟩
    refine ⟨μ.conjugate, Finset.mem_filter.mpr ⟨by
        rwa [mem_boundedGapPartitions_iff_conjugate_mem_countRestricted, conjugate_conjugate],
      by
        have hcard : μ.conjugate.parts.card = k + 1 := by
          rw [← largestPart_conjugate, conjugate_conjugate, hμ_lp]
        refine ⟨?_, hcard⟩
        rw [← count_conjugate_parts_card hb_pos μ.conjugate, conjugate_conjugate, hcard]
        dsimp only [μ]; rw [Multiset.count_cons_self, Multiset.count_eq_zero.mpr hnot]⟩,
      Nat.Partition.ext (by
        dsimp only [mkErase]; rw [conjugate_conjugate]; exact Multiset.erase_cons_head _ _)⟩

private lemma card_maexChainEq_partsGt_eq {r : ℕ} (hr : 0 < r) (m₀ k d : ℕ) :
    ((maexChainEqPartitions (d + (m₀ + r + 1) * (k + 1)) r (m₀ + r)).filter fun p ↦
      (p.parts.filter (fun x ↦ m₀ + r < x)).card = k + 1).card =
      ∑ ac ∈ Finset.antidiagonal d,
        (Finset.univ.filter fun lo : ac.1.Partition ↦ lo.largestPart ≤ m₀).card *
          ((countRestricted ac.2 (r + 1)).filter fun ν ↦ ν.largestPart ≤ k).card := by
  set m := m₀ + r
  have hm : 0 < m := by omega
  let S := (Finset.antidiagonal d).sigma fun ac ↦
    (Finset.univ.filter fun lo : ac.1.Partition ↦ lo.largestPart ≤ m₀) ×ˢ
      ((boundedGapPartitions (ac.2 + (k + 1)) r).filter fun hi ↦
        hi.smallestPart = 1 ∧ hi.parts.card = k + 1)
  have hScard : S.card = ∑ ac ∈ Finset.antidiagonal d,
      (Finset.univ.filter fun lo : ac.1.Partition ↦ lo.largestPart ≤ m₀).card *
        ((countRestricted ac.2 (r + 1)).filter fun ν ↦ ν.largestPart ≤ k).card := by
    rw [Finset.card_sigma]; refine Finset.sum_congr rfl fun ac _ ↦ ?_
    rw [Finset.card_product, card_boundedGap_smallestPart_one_card_eq hr ac.2 k]
  let mkShift : ∀ s ∈ S, (d + (m₀ + r + 1) * (k + 1)).Partition := fun s hs ↦
    ⟨s.2.1.parts + s.2.2.parts.map (· + m),
      fun hx ↦ (Multiset.mem_add.mp hx).elim s.2.1.parts_pos fun hmap ↦ by
        obtain ⟨y, _, rfl⟩ := Multiset.mem_map.mp hmap; omega,
      by
        have hcard : s.2.2.parts.card = k + 1 :=
          (Finset.mem_filter.mp (Finset.mem_product.mp (Finset.mem_sigma.mp hs).2).2).2.2
        have hac := Finset.mem_antidiagonal.mp (Finset.mem_sigma.mp hs).1
        rw [Multiset.sum_add, s.2.1.parts_sum, Multiset.sum_map_add, Multiset.map_id',
          s.2.2.parts_sum, Multiset.map_const', Multiset.sum_replicate, smul_eq_mul, hcard]
        dsimp only [m]; ring_nf; omega⟩
  rw [← hScard]; symm
  refine Finset.card_bij mkShift
    (fun s hs ↦ ?_) (fun s₁ hs₁ s₂ hs₂ heq ↦ ?_) (fun p hp ↦ ?_)
  · obtain ⟨hlo, hhi⟩ := Finset.mem_product.mp (Finset.mem_sigma.mp hs).2
    have hlo_lp : s.2.1.largestPart ≤ m₀ := (Finset.mem_filter.mp hlo).2
    obtain ⟨hhi_bg, hhi_sm, hhi_card⟩ := Finset.mem_filter.mp hhi
    let P := mkShift s hs
    have hb_pos : 0 < s.1.2 + (k + 1) := by omega
    have hhi_lp_pos : 0 < s.2.2.largestPart := largestPart_pos hb_pos s.2.2
    have hP_lp : P.largestPart = s.2.2.largestPart + m := by
      refine (largestPart_eq_iff (by omega)).mpr ⟨Multiset.mem_add.mpr (Or.inr
        (Multiset.mem_map.mpr ⟨s.2.2.largestPart, largestPart_mem_parts hb_pos s.2.2, rfl⟩)),
        fun a ha ↦ (Multiset.mem_add.mp ha).elim
          (fun h1 ↦ by have := (le_largestPart_of_mem h1).trans hlo_lp; omega)
          (fun h2 ↦ by
            obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.mp h2
            exact Nat.add_le_add_right (le_largestPart_of_mem hy) m)⟩
    have hm1_in : m + 1 ∈ P.parts := by
      have h1 := smallestPart_mem_parts hb_pos s.2.2
      rw [hhi_sm] at h1
      exact Multiset.mem_add.mpr (Or.inr (Multiset.mem_map.mpr ⟨1, h1, by omega⟩))
    have hmaex : maexChain P r = m := by
      rw [maexChain_eq_iff hm, hP_lp]
      refine ⟨by omega, by omega, fun x hx hxp ↦ ?_, fun j hmj hjl ↦ ?_⟩
      · rw [Finset.mem_Icc] at hx
        rcases Multiset.mem_add.mp hxp with h1 | h2
        · have := (le_largestPart_of_mem h1).trans hlo_lp; omega
        · obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.mp h2; have := s.2.2.parts_pos hy; omega
      · by_cases hjr : j < m + r
        · exact ⟨m + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hm1_in⟩
        · have hzero := (maexChain_eq_zero_iff hr).mp
            ((mem_boundedGapPartitions_iff_maexChain_eq_zero hr).mp hhi_bg)
          obtain ⟨y, hyI, hyp⟩ := hzero (j - m) (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)
          rw [Finset.mem_Icc] at hyI
          exact ⟨y + m, Finset.mem_Icc.mpr ⟨by omega, by omega⟩,
            Multiset.mem_add.mpr (Or.inr (Multiset.mem_map.mpr ⟨y, hyp, rfl⟩))⟩
    have hfilt : P.parts.filter (fun x ↦ m < x) = s.2.2.parts.map (· + m) := by
      dsimp only [P, mkShift]; rw [Multiset.filter_add,
        Multiset.filter_eq_nil.mpr (fun x hx hgt ↦ by
          have := (le_largestPart_of_mem hx).trans hlo_lp; omega), zero_add,
        Multiset.filter_eq_self.mpr (fun x hx ↦ by
          obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.mp hx; have := s.2.2.parts_pos hy; omega)]
    have hpos : 0 < maexChain P r := by rw [hmaex]; exact hm
    refine Finset.mem_filter.mpr ⟨mem_maexChainEqPartitions.mpr
      ⟨(mem_unboundedGapPartitions_iff_maexChain_pos hr).mpr hpos, hmaex⟩, ?_⟩
    change (P.parts.filter (fun x ↦ m < x)).card = k + 1
    rw [hfilt, Multiset.card_map, hhi_card]
  · have hparts : s₁.2.1.parts + s₁.2.2.parts.map (· + m) =
        s₂.2.1.parts + s₂.2.2.parts.map (· + m) := congrArg Nat.Partition.parts heq
    have hrec : ∀ s ∈ S, (s.2.1.parts + s.2.2.parts.map (· + m)).filter (fun x ↦ x ≤ m) =
          s.2.1.parts ∧
        (s.2.1.parts + s.2.2.parts.map (· + m)).filter (fun x ↦ m < x) =
          s.2.2.parts.map (· + m) := fun s hs ↦ by
      have hlo_lp := (Finset.mem_filter.mp (Finset.mem_product.mp (Finset.mem_sigma.mp hs).2).1).2
      refine ⟨by rw [Multiset.filter_add, Multiset.filter_eq_self.mpr (fun x hx ↦ by
          have := (le_largestPart_of_mem hx).trans hlo_lp; omega),
        Multiset.filter_eq_nil.mpr (fun x hx hle ↦ by
          obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.mp hx; have := s.2.2.parts_pos hy; omega),
        add_zero], by rw [Multiset.filter_add, Multiset.filter_eq_nil.mpr (fun x hx hgt ↦ by
          have := (le_largestPart_of_mem hx).trans hlo_lp; omega), zero_add,
        Multiset.filter_eq_self.mpr (fun x hx ↦ by
          obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.mp hx; have := s.2.2.parts_pos hy; omega)]⟩
    have hp₁ : s₁.2.1.parts = s₂.2.1.parts := by rw [← (hrec s₁ hs₁).1, hparts, (hrec s₂ hs₂).1]
    have hmap : s₁.2.2.parts.map (· + m) = s₂.2.2.parts.map (· + m) := by
      rw [← (hrec s₁ hs₁).2, hparts, (hrec s₂ hs₂).2]
    have hp₂ : s₁.2.2.parts = s₂.2.2.parts :=
      Multiset.map_injective (add_left_injective m) hmap
    have ha_eq : s₁.1.1 = s₂.1.1 := by rw [← s₁.2.1.parts_sum, hp₁, s₂.2.1.parts_sum]
    have hc_eq : s₁.1.2 = s₂.1.2 := by
      have := s₁.2.2.parts_sum; have := s₂.2.2.parts_sum; rw [hp₂] at *; omega
    have hac : s₁.1 = s₂.1 := Prod.ext ha_eq hc_eq
    rcases s₁ with ⟨ac₁, lo₁, hi₁⟩; rcases s₂ with ⟨ac₂, lo₂, hi₂⟩; subst hac
    exact Sigma.ext rfl (heq_of_eq (Prod.ext (Nat.Partition.ext hp₁) (Nat.Partition.ext hp₂)))
  · obtain ⟨hp_eq, hp_card⟩ := Finset.mem_filter.mp hp
    have hmaex : maexChain p r = m := (mem_maexChainEqPartitions.mp hp_eq).2
    obtain ⟨_, hml, hnot, hall⟩ := (maexChain_eq_iff hm).mp (hmaex : maexChain p r = m)
    have hpos : 0 < maexChain p r := by rw [hmaex]; exact hm
    have hm1_in : m + 1 ∈ p.parts := by
      have h1 := succ_maexChain_mem_parts_of_pos hpos
      rwa [hmaex] at h1
    let lo_parts := p.parts.filter (fun x ↦ ¬ m < x)
    let hi_raw := p.parts.filter (fun x ↦ m < x)
    let hi_parts := hi_raw.map (· - m)
    have hlo_le : ∀ x ∈ lo_parts, x ≤ m₀ := fun x hx ↦ by
      obtain ⟨hxp, hle⟩ := Multiset.mem_filter.mp hx
      by_contra! hgt
      exact hnot x (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) hxp
    have hmap_back : hi_parts.map (· + m) = hi_raw := by
      dsimp only [hi_parts]; rw [Multiset.map_map]; conv_rhs => rw [← Multiset.map_id' hi_raw]
      exact Multiset.map_congr rfl fun x hx ↦ Nat.sub_add_cancel (Multiset.mem_filter.mp hx).2.le
    have hp_split : lo_parts + hi_parts.map (· + m) = p.parts := by
      rw [hmap_back, add_comm]; exact Multiset.filter_add_not _ p.parts
    have hhi_card : hi_parts.card = k + 1 := by
      dsimp only [hi_parts, hi_raw]; rw [Multiset.card_map]; exact hp_card
    have hhi_pos : ∀ {y}, y ∈ hi_parts → 0 < y := fun hy ↦ by
      obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.mp hy
      have := (Multiset.mem_filter.mp hx).2; omega
    have hsum_hi : k + 1 ≤ hi_parts.sum := by
      rw [← hhi_card]
      have h1le : ∀ y ∈ hi_parts, 1 ≤ y := fun _ hy ↦ hhi_pos hy
      simpa only [smul_eq_mul, mul_one] using Multiset.card_nsmul_le_sum h1le
    let a := lo_parts.sum; let c := hi_parts.sum - (k + 1)
    have hac : a + c = d := by
      have hs := congrArg Multiset.sum hp_split
      rw [Multiset.sum_add, Multiset.sum_map_add, Multiset.map_id', Multiset.map_const',
        Multiset.sum_replicate, hhi_card, smul_eq_mul, p.parts_sum] at hs
      have hm_mul : (m₀ + r + 1) * (k + 1) = (k + 1) * (m₀ + r) + (k + 1) := by ring
      rw [hm_mul] at hs
      dsimp only [a, c, m] at hs ⊢; omega
    let lo : a.Partition := ⟨lo_parts, fun hx ↦ p.parts_pos (Multiset.mem_of_mem_filter hx), rfl⟩
    let hi : (c + (k + 1)).Partition := ⟨hi_parts, hhi_pos, (Nat.sub_add_cancel hsum_hi).symm⟩
    have hb_pos : 0 < c + (k + 1) := by omega
    have h1_in : 1 ∈ hi.parts := Multiset.mem_map.mpr
      ⟨m + 1, Multiset.mem_filter.mpr ⟨hm1_in, by omega⟩, by omega⟩
    have hhi_sm : hi.smallestPart = 1 :=
      (smallestPart_eq_iff Nat.one_pos).mpr ⟨h1_in, fun y hy ↦ hhi_pos hy⟩
    have hhi_lp : hi.largestPart + m = p.largestPart := by
      have hn_pos : 0 < d + (m₀ + r + 1) * (k + 1) :=
        Nat.add_pos_right d (Nat.mul_pos (by omega) (Nat.succ_pos k))
      have hlp_in := largestPart_mem_parts hn_pos p
      have hlp_hi : p.largestPart - m ∈ hi.parts := Multiset.mem_map.mpr
        ⟨p.largestPart, Multiset.mem_filter.mpr ⟨hlp_in, hml⟩, rfl⟩
      have hle1 := le_largestPart_of_mem hlp_hi
      obtain ⟨x₀, hx₀, hlp_eq⟩ := Multiset.mem_map.mp (largestPart_mem_parts hb_pos hi)
      have hle2 := le_largestPart_of_mem (Multiset.mem_of_mem_filter hx₀)
      omega
    have hhi_bg : hi ∈ boundedGapPartitions (c + (k + 1)) r := by
      rw [mem_boundedGapPartitions_iff_maexChain_eq_zero hr, maexChain_eq_zero_iff hr]
      intro t ht; rw [Finset.mem_Ico] at ht
      obtain ⟨x, hxI, hxp⟩ := hall (t + m) (by omega) (by omega)
      rw [Finset.mem_Icc] at hxI
      exact ⟨x - m, Finset.mem_Icc.mpr ⟨by omega, by omega⟩,
        Multiset.mem_map.mpr ⟨x, Multiset.mem_filter.mpr ⟨hxp, by omega⟩, rfl⟩⟩
    refine ⟨⟨(a, c), (lo, hi)⟩, Finset.mem_sigma.mpr ⟨Finset.mem_antidiagonal.mpr hac,
      Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        rcases Nat.eq_zero_or_pos a with ha0 | hap
        · change lo.largestPart ≤ m₀
          rw [largestPart_eq_zero_iff.mpr ha0]; exact Nat.zero_le m₀
        · exact hlo_le _ (largestPart_mem_parts hap lo)⟩,
        Finset.mem_filter.mpr ⟨hhi_bg, hhi_sm, hhi_card⟩⟩⟩,
      Nat.Partition.ext hp_split⟩

private lemma hasSum_card_maexChainEq_partsGt {q : ℂ} (hq : ‖q‖ < 1) {r : ℕ} (hr : 0 < r)
    (m₀ k : ℕ) :
    HasSum (fun n : ℕ ↦
      (((maexChainEqPartitions n r (m₀ + r)).filter fun p ↦
        (p.parts.filter (fun x ↦ m₀ + r < x)).card = k + 1).card : ℂ) * q ^ n)
      (q ^ ((m₀ + r + 1) * (k + 1)) * TauCeti.qPochhammer (q ^ (r + 1)) (q ^ (r + 1)) k /
        (TauCeti.qPochhammer q q m₀ * TauCeti.qPochhammer q q k)) := by
  let shift := (m₀ + r + 1) * (k + 1)
  have hinj : Function.Injective (fun d : ℕ ↦ d + shift) := add_left_injective shift
  have hsup : ∀ n ∉ Set.range (fun d : ℕ ↦ d + shift),
      (((maexChainEqPartitions n r (m₀ + r)).filter fun p ↦
        (p.parts.filter (fun x ↦ m₀ + r < x)).card = k + 1).card : ℂ) * q ^ n = 0 := by
    intro n hn
    have hlt : n < shift := by by_contra! hge; exact hn ⟨n - shift, Nat.sub_add_cancel hge⟩
    suffices ((maexChainEqPartitions n r (m₀ + r)).filter fun p ↦
        (p.parts.filter (fun x ↦ m₀ + r < x)).card = k + 1) = ∅ by
      rw [this, Finset.card_empty, Nat.cast_zero, zero_mul]
    refine Finset.filter_eq_empty_iff.mpr fun p _ hcard ↦ ?_
    let s := p.parts.filter (fun x ↦ m₀ + r < x)
    have hge_s : shift ≤ s.sum := by
      have hall : ∀ x ∈ s, m₀ + r + 1 ≤ x := fun x hx ↦ (Multiset.mem_filter.mp hx).2
      have hscard : s.card = k + 1 := hcard
      dsimp only [shift]; rw [← hscard, mul_comm]
      simpa only [smul_eq_mul] using Multiset.card_nsmul_le_sum hall
    have hle_n : s.sum ≤ n := by
      rw [← p.parts_sum, ← Multiset.filter_add_not (fun x ↦ m₀ + r < x) p.parts, Multiset.sum_add]
      exact Nat.le_add_right _ _
    omega
  rw [← hinj.hasSum_iff hsup]
  have hnorm_cr : Summable fun c : ℕ ↦
      ‖(((countRestricted c (r + 1)).filter fun ν ↦ ν.largestPart ≤ k).card : ℂ) * q ^ c‖ := by
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun c ↦ ?_)
      (summable_norm_card_countRestricted_mul_pow hq (r + 1))
    simp only [norm_mul, Complex.norm_natCast]
    exact mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (Finset.card_le_card (Finset.filter_subset _ _))) (norm_nonneg _)
  have hcauchy := (hasSum_natCast_cauchy_antidiagonal
    (summable_norm_card_largestPart_le_mul_pow hq m₀) hnorm_cr
    (hasSum_card_largestPart_le_mul_pow hq m₀)
    (hasSum_card_countRestricted_largestPart_le hq (Nat.succ_pos r) k)).mul_left (q ^ shift)
  have hrhs : q ^ shift * ((1 / TauCeti.qPochhammer q q m₀) *
      (TauCeti.qPochhammer (q ^ (r + 1)) (q ^ (r + 1)) k / TauCeti.qPochhammer q q k)) =
      q ^ shift * TauCeti.qPochhammer (q ^ (r + 1)) (q ^ (r + 1)) k /
        (TauCeti.qPochhammer q q m₀ * TauCeti.qPochhammer q q k) := by ring
  rw [hrhs] at hcauchy
  refine hcauchy.congr_fun fun d ↦ ?_
  dsimp only [Function.comp_apply, shift]
  rw [card_maexChainEq_partsGt_eq hr m₀ k d, pow_add]; ring

/-- Closed $q$-series identity for $\mathbb{P}_r^+(z, q)$ when $0 < r$, $\lVert q \rVert < 1$, and
$\lVert z q \rVert < 1$. -/
theorem bivariateMaexPlusSeries_eq {q z : ℂ} (hq : ‖q‖ < 1) (hzq : ‖z * q‖ < 1) {r : ℕ}
    (hr : 0 < r) :
    bivariateMaexPlusSeries r z q =
      z ^ r * ∑' k : ℕ,
        q ^ ((r + 1) * (k + 1)) * TauCeti.qPochhammer (q ^ (r + 1)) (q ^ (r + 1)) k /
          (TauCeti.qPochhammer q q k * TauCeti.qPochhammerInf (z * q ^ (k + 1)) q) := by
  rw [bivariateMaexPlusSeries_eq_tsum_unboundedGapPartitions]
  let S : ∀ n : ℕ, ℕ → ℕ → Finset n.Partition := fun n m₀ k ↦
    (maexChainEqPartitions n r (m₀ + r)).filter fun p : n.Partition ↦
      (p.parts.filter (fun x ↦ m₀ + r < x)).card = k + 1
  let F : ℕ × (ℕ × ℕ) → ℂ := fun x ↦ ((S x.1 x.2.1 x.2.2).card : ℂ) * z ^ (x.2.1 + r) * q ^ x.1
  have hvanish : ∀ n m₀ k : ℕ, (n ≤ m₀ ∨ n ≤ k) → S n m₀ k = ∅ := fun n m₀ k h ↦ by
    refine Finset.filter_eq_empty_iff.mpr fun p hp hcard ↦ ?_
    have hmaex := (mem_maexChainEqPartitions.mp hp).2
    have hlt := maexChain_lt_largestPart_of_pos (p := p) (r := r) (by omega)
    have hlp := largestPart_le p
    have hcle : (p.parts.filter (fun x ↦ m₀ + r < x)).card ≤ n := by
      have hp1 : p.parts.card ≤ p.parts.sum := by
        simpa only [smul_eq_mul, mul_one] using
          Multiset.card_nsmul_le_sum (a := 1) fun _ hx ↦ p.parts_pos hx
      rw [p.parts_sum] at hp1
      exact (Multiset.card_le_card (Multiset.filter_le _ _)).trans hp1
    omega
  have hmaps : ∀ (n : ℕ), ∀ p ∈ unboundedGapPartitions n r,
      (maexChain p r - r, (p.parts.filter (fun x ↦ maexChain p r < x)).card - 1) ∈
        Finset.range n ×ˢ Finset.range n := fun n p hp ↦ by
    have hmpos := (mem_unboundedGapPartitions_iff_maexChain_pos hr).mp hp
    have hlt := (maexChain_lt_largestPart_of_pos hmpos).trans_le (largestPart_le p)
    have hcpos : 1 ≤ (p.parts.filter (fun x ↦ maexChain p r < x)).card :=
      Multiset.card_pos_iff_exists_mem.mpr ⟨maexChain p r + 1,
        Multiset.mem_filter.mpr ⟨succ_maexChain_mem_parts_of_pos hmpos, by omega⟩⟩
    have hcle : (p.parts.filter (fun x ↦ maexChain p r < x)).card ≤ n := by
      have hp1 : p.parts.card ≤ p.parts.sum := by
        simpa only [smul_eq_mul, mul_one] using
          Multiset.card_nsmul_le_sum (a := 1) fun _ hx ↦ p.parts_pos hx
      rw [p.parts_sum] at hp1
      exact (Multiset.card_le_card (Multiset.filter_le _ _)).trans hp1
    exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩
  have hfiber : ∀ (n : ℕ) (mk : ℕ × ℕ), mk ∈ Finset.range n ×ˢ Finset.range n →
      ((unboundedGapPartitions n r).filter fun p ↦
        (maexChain p r - r, (p.parts.filter (fun x ↦ maexChain p r < x)).card - 1) = mk) =
        S n mk.1 mk.2 := fun n ⟨m₀, k⟩ _ ↦ by
    ext p; simp only [S, Finset.mem_filter, mem_maexChainEqPartitions, Prod.mk.injEq]
    refine ⟨fun ⟨hp, hm, hc⟩ ↦ ⟨⟨hp, ?_⟩, ?_⟩, fun ⟨⟨hp, hm⟩, hc⟩ ↦ ⟨hp, by omega, ?_⟩⟩
    · have := le_maexChain_of_pos ((mem_unboundedGapPartitions_iff_maexChain_pos hr).mp hp); omega
    · have hmpos := (mem_unboundedGapPartitions_iff_maexChain_pos hr).mp hp
      have hrle := le_maexChain_of_pos hmpos
      have hm_eq : maexChain p r = m₀ + r := by omega
      have hcpos : 1 ≤ (p.parts.filter (fun x ↦ maexChain p r < x)).card :=
        Multiset.card_pos_iff_exists_mem.mpr ⟨maexChain p r + 1,
          Multiset.mem_filter.mpr ⟨succ_maexChain_mem_parts_of_pos hmpos, by omega⟩⟩
      rw [← hm_eq]; omega
    · rw [hm]; omega
  have hrow_eq : ∀ n : ℕ, (∑ mk ∈ Finset.range n ×ˢ Finset.range n, F (n, mk)) =
      (∑ p ∈ unboundedGapPartitions n r, z ^ maexChain p r) * q ^ n := fun n ↦ by
    dsimp only [F]; simp_rw [← Finset.sum_mul]; congr 1
    rw [← Finset.sum_fiberwise_of_maps_to (hmaps n)]
    refine Finset.sum_congr rfl fun mk hmk ↦ ?_
    rw [← hfiber n mk hmk, ← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    have hp_ub := (Finset.mem_filter.mp hp).1
    have hm := (Prod.mk.inj (Finset.mem_filter.mp hp).2).1
    have := le_maexChain_of_pos ((mem_unboundedGapPartitions_iff_maexChain_pos hr).mp hp_ub)
    congr 1; omega
  have hrow_norm : ∀ n : ℕ, (∑ mk ∈ Finset.range n ×ˢ Finset.range n, ‖F (n, mk)‖) =
      (∑ p ∈ unboundedGapPartitions n r, ‖z‖ ^ maexChain p r) * ‖q‖ ^ n := fun n ↦ by
    dsimp only [F]; simp_rw [norm_mul, Complex.norm_natCast, norm_pow, ← Finset.sum_mul]; congr 1
    rw [← Finset.sum_fiberwise_of_maps_to (hmaps n)]
    refine Finset.sum_congr rfl fun mk hmk ↦ ?_
    rw [← hfiber n mk hmk, ← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    have hp_ub := (Finset.mem_filter.mp hp).1
    have hm := (Prod.mk.inj (Finset.mem_filter.mp hp).2).1
    have := le_maexChain_of_pos ((mem_unboundedGapPartitions_iff_maexChain_pos hr).mp hp_ub)
    congr 1; omega
  have hF_norm : Summable fun x : ℕ × (ℕ × ℕ) ↦ ‖F x‖ := by
    rw [summable_prod_of_nonneg fun _ ↦ norm_nonneg _]
    have h1 : ∀ n : ℕ, Summable fun mk : ℕ × ℕ ↦ ‖F (n, mk)‖ := fun n ↦
      summable_of_ne_finset_zero (s := Finset.range n ×ˢ Finset.range n) fun mk hmk ↦ by
        have hor : n ≤ mk.1 ∨ n ≤ mk.2 := by
          simp only [Finset.mem_product, Finset.mem_range, not_and_or, not_lt] at hmk; exact hmk
        dsimp only [F]; rw [hvanish n mk.1 mk.2 hor]; simp
    have hmaj := summable_norm_partition_pow_of_norm_mul_lt_one (q := (‖q‖ : ℂ)) (z := (‖z‖ : ℂ))
      (by rwa [Complex.norm_of_nonneg (norm_nonneg q)])
      (by rw [← Complex.ofReal_mul, Complex.norm_of_nonneg (by positivity), ← norm_mul]; exact hzq)
      (fun n ↦ unboundedGapPartitions n r) (fun p ↦ maexChain p r)
      (fun _ p _ ↦ (maexChain_le_largestPart p r).trans (largestPart_le p))
    refine ⟨h1, hmaj.congr fun n ↦ ?_⟩
    rw [tsum_eq_sum (s := Finset.range n ×ˢ Finset.range n) fun mk hmk ↦ by
      have hor : n ≤ mk.1 ∨ n ≤ mk.2 := by
        simp only [Finset.mem_product, Finset.mem_range, not_and_or, not_lt] at hmk; exact hmk
      dsimp only [F]; rw [hvanish n mk.1 mk.2 hor]; simp, hrow_norm n]
    simp only [← Complex.ofReal_pow, ← Complex.ofReal_sum, ← Complex.ofReal_mul]
    rw [Complex.norm_of_nonneg (mul_nonneg (Finset.sum_nonneg fun _ _ ↦ by positivity)
      (by positivity))]
  have hF_sum := hF_norm.of_norm
  have hrow : ∀ n : ℕ, (∑' mk : ℕ × ℕ, F (n, mk)) =
      (∑ p ∈ unboundedGapPartitions n r, z ^ maexChain p r) * q ^ n := fun n ↦ by
    rw [tsum_eq_sum (s := Finset.range n ×ˢ Finset.range n) fun mk hmk ↦ by
      have hor : n ≤ mk.1 ∨ n ≤ mk.2 := by
        simp only [Finset.mem_product, Finset.mem_range, not_and_or, not_lt] at hmk; exact hmk
      dsimp only [F]; rw [hvanish n mk.1 mk.2 hor]; simp, hrow_eq n]
  have hcol : ∀ mk : ℕ × ℕ, (∑' n : ℕ, F (n, mk)) =
      (z ^ r * (q ^ ((r + 1) * (mk.2 + 1)) *
        TauCeti.qPochhammer (q ^ (r + 1)) (q ^ (r + 1)) mk.2 / TauCeti.qPochhammer q q mk.2)) *
        ((z * q ^ (mk.2 + 1)) ^ mk.1 / TauCeti.qPochhammer q q mk.1) := fun ⟨m₀, k⟩ ↦ by
    dsimp only
    have heq : (fun n : ℕ ↦ F (n, (m₀, k))) = fun n : ℕ ↦ z ^ (m₀ + r) *
        (((S n m₀ k).card : ℂ) * q ^ n) := funext fun n ↦ by dsimp only [F]; ring
    rw [heq, ((hasSum_card_maexChainEq_partsGt hq hr m₀ k).mul_left (z ^ (m₀ + r))).tsum_eq]
    have hpow : z ^ (m₀ + r) * q ^ ((m₀ + r + 1) * (k + 1)) =
        z ^ r * q ^ ((r + 1) * (k + 1)) * (z * q ^ (k + 1)) ^ m₀ := by
      rw [pow_add z m₀ r, show (m₀ + r + 1) * (k + 1) = (r + 1) * (k + 1) + (k + 1) * m₀ by ring,
        pow_add q, mul_pow, ← pow_mul]; ring
    rw [← mul_div_assoc, ← mul_assoc, hpow]; ring
  rw [← tsum_congr hrow, ← Summable.tsum_comm' (f := fun n mk ↦ F (n, mk)) hF_sum
    (fun n ↦ (hF_norm.prod_factor n).of_norm)
    (fun mk ↦ (hF_norm.prod_symm.prod_factor mk).of_norm)]
  let G : ℕ × ℕ → ℂ := fun km ↦ ∑' n : ℕ, F (n, (km.2, km.1))
  have hG_norm : Summable fun km : ℕ × ℕ ↦ ‖G km‖ := by
    have hswap : Summable fun mk : ℕ × ℕ ↦ ‖∑' n : ℕ, F (n, mk)‖ :=
      Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
        (fun mk ↦ norm_tsum_le_tsum_norm (hF_norm.prod_symm.prod_factor mk))
        (hF_norm.prod_symm.prod)
    exact hswap.comp_injective (Equiv.prodComm ℕ ℕ).injective
  have hG_sum := hG_norm.of_norm
  have hswap_tsum : (∑' mk : ℕ × ℕ, ∑' n : ℕ, F (n, mk)) = ∑' km : ℕ × ℕ, G km :=
    (Equiv.prodComm ℕ ℕ).tsum_eq (fun mk ↦ ∑' n : ℕ, F (n, mk)) ▸ rfl
  rw [hswap_tsum, hG_sum.tsum_prod' (fun k ↦ (hG_norm.prod_factor k).of_norm), ← tsum_mul_left]
  refine tsum_congr fun k ↦ ?_
  have hk_norm : ‖z * q ^ (k + 1)‖ < 1 := by
    rw [pow_succ', ← mul_assoc, norm_mul, norm_pow]
    exact (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg q) hq.le)).trans_lt hzq
  have hinner : (∑' m₀ : ℕ, G (k, m₀)) =
      (z ^ r * (q ^ ((r + 1) * (k + 1)) * TauCeti.qPochhammer (q ^ (r + 1)) (q ^ (r + 1)) k /
        TauCeti.qPochhammer q q k)) * (1 / TauCeti.qPochhammerInf (z * q ^ (k + 1)) q) := by
    have hcol' : ∀ m₀ : ℕ, G (k, m₀) =
        (z ^ r * (q ^ ((r + 1) * (k + 1)) * TauCeti.qPochhammer (q ^ (r + 1)) (q ^ (r + 1)) k /
          TauCeti.qPochhammer q q k)) *
          ((z * q ^ (k + 1)) ^ m₀ / TauCeti.qPochhammer q q m₀) := fun m₀ ↦ hcol (m₀, k)
    rw [tsum_congr hcol', tsum_mul_left, QCalculus.tsum_inv_qPochhammer_mul_pow hq hk_norm]
  rw [hinner]; ring

end Papers.arxiv_2312_02620
