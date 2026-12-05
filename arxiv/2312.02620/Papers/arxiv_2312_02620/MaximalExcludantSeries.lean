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

public import Papers.arxiv_2312_02620.MaximalExcludantBijection
public import Papers.arxiv_2312_02620.GeneratingFunctions

import PaperLib.Analysis.QCalculus.QBinomial

/-!
# Combinatorial Generating Function for $r$-Chain Maximal Excludants and Chern's Identity

Combinatorial generating-function proof on the open unit disk $\lVert q \rVert < 1$ of the $r$-chain
maximal excludant identity together with Chern's maximal excludant specialization ($r = 1$) in
Sections 1 and 4 of `main.tex` (`arXiv:2312.02620`, *On the
combinatorics of $r$-chain minimal and maximal excludants*, Bhoria--Eyyunni--Li), verified under
standard Lean axioms.

## Main declarations

All declarations live in the `Papers.arxiv_2312_02620` namespace:
* Generating function for `minPartModPartitions` and combinatorial proof of the $r$-chain maximal
  excludant identity (`0 < r`, `‖q‖ < 1`):
  `summable_norm_card_minPartModPartitions_mul_pow`, `summable_card_minPartModPartitions_mul_pow`,
  `hasSum_card_minPartModPartitions_mul_pow`, `tsum_card_minPartModPartitions_mul_pow`,
  `hasSum_sum_largestPart_sub_maexChain_add_omegaCapWeight`,
  `tsum_sum_largestPart_sub_maexChain_add_omegaCapWeight`,
  `hasSum_complex_sum_largestPart_sub_maexChain_add_omegaCapWeight`,
  `tsum_complex_sum_largestPart_sub_maexChain_add_omegaCapWeight`.
* Chern's maximal excludant identity (`r = 1` specialization) and low-degree evaluations:
  `sigmaMaex_le_sigmaLargestPart`, `hasSum_sigmaLargestPart_sub_sigmaMaex`,
  `tsum_sigmaLargestPart_sub_sigmaMaex`, `hasSum_natCast_sigmaLargestPart_sub_sigmaMaex`,
  `tsum_natCast_sigmaLargestPart_sub_sigmaMaex`, `sigmaLargestPart_sub_sigmaMaex_small_values`.

## Source correspondence

* `main.tex` (`arXiv:2312.02620`):
  - Section 1 (Theorem , Theorem  / , lines
    209--211 and 237--243): `sigmaMaex_le_sigmaLargestPart`,
    `hasSum_sigmaLargestPart_sub_sigmaMaex`, `tsum_sigmaLargestPart_sub_sigmaMaex`,
    `hasSum_natCast_sigmaLargestPart_sub_sigmaMaex`, `tsum_natCast_sigmaLargestPart_sub_sigmaMaex`,
    `hasSum_sum_largestPart_sub_maexChain_add_omegaCapWeight`,
    `tsum_sum_largestPart_sub_maexChain_add_omegaCapWeight`,
    `hasSum_complex_sum_largestPart_sub_maexChain_add_omegaCapWeight`,
    `tsum_complex_sum_largestPart_sub_maexChain_add_omegaCapWeight`.
  - Section 4, combinatorial generating-function proof of Theorem
    (, , , lines 573--592):
    `hasSum_card_minPartModPartitions_mul_pow`, `tsum_card_minPartModPartitions_mul_pow`,
    `hasSum_sum_largestPart_sub_maexChain_add_omegaCapWeight`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2312_02620

open Filter Nat.Partition
open scoped BigOperators Topology

/-! ### Section 1: Combinatorial Generating-Function Proof for the $r$-Chain Maex Sum -/

private lemma norm_pow_lt_one_pos {q : ℂ} (hq : ‖q‖ < 1) {m : ℕ} (hm : 0 < m) : ‖q ^ m‖ < 1 := by
  rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq hm.ne'

private lemma one_sub_pow_ne_zero {q : ℂ} (hq : ‖q‖ < 1) {k : ℕ} (hk : 0 < k) :
    (1 : ℂ) - q ^ k ≠ 0 := by
  have h : ‖q ^ k‖ < 1 := norm_pow_lt_one_pos hq hk
  exact sub_ne_zero.mpr fun heq ↦ by rw [← heq, norm_one] at h; exact h.false

private lemma count_finset_sum_rep (s : Finset ℕ) (f : ℕ → ℕ) (x : ℕ) :
    (∑ t ∈ s, Multiset.replicate (f t) t).count x = if x ∈ s then f x else 0 := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Multiset.count_add, ih, Multiset.count_replicate]
    rcases eq_or_ne a x with rfl | hax <;> [simp [ha]; simp [hax, Ne.symm hax]]

private lemma card_minPartMod_smallestPart_eq {m : ℕ} (hm : 0 < m) (k n : ℕ) :
    ((minPartModPartitions n m).filter fun β ↦ β.smallestPart = k + 1).card =
      ∑ ab ∈ Finset.antidiagonal n,
        (if k + 1 ∣ ab.1 ∧ 0 < ab.1 then 1 else 0) *
          (if m ∣ ab.2 then
            (Finset.univ.filter fun μ : (ab.2 / m).Partition ↦ ∀ x ∈ μ.parts, k + 1 < x).card
          else 0) := by
  let T := (Finset.antidiagonal n).sigma fun ab ↦
    (if k + 1 ∣ ab.1 ∧ 0 < ab.1 then ({()} : Finset Unit) else ∅) ×ˢ
      (if m ∣ ab.2 then
        Finset.univ.filter fun μ : (ab.2 / m).Partition ↦ ∀ x ∈ μ.parts, k + 1 < x
      else ∅)
  have hTcard : T.card = ∑ ab ∈ Finset.antidiagonal n,
      (if k + 1 ∣ ab.1 ∧ 0 < ab.1 then 1 else 0) *
        (if m ∣ ab.2 then
          (Finset.univ.filter fun μ : (ab.2 / m).Partition ↦ ∀ x ∈ μ.parts, k + 1 < x).card
        else 0) := by
    rw [Finset.card_sigma]; refine Finset.sum_congr rfl fun ab _ ↦ ?_
    rw [Finset.card_product]; congr 1
    · split_ifs <;> simp
    · split_ifs <;> simp
  let mkPart : ∀ s ∈ T, n.Partition := fun s hs ↦
    ⟨Multiset.replicate (s.1.1 / (k + 1)) (k + 1) + m • s.2.2.parts,
      fun hx ↦ (Multiset.mem_add.mp hx).elim
        (fun h1 ↦ (Multiset.mem_replicate.mp h1).2 ▸ Nat.succ_pos k)
        (fun h2 ↦ s.2.2.parts_pos (Multiset.mem_of_mem_nsmul h2)),
      by
        have hpr := (Finset.mem_sigma.mp hs).2
        have h1 : k + 1 ∣ s.1.1 ∧ 0 < s.1.1 := by
          have := (Finset.mem_product.mp hpr).1
          split_ifs at this with h
          · exact h
          · simp at this
        have h2 : m ∣ s.1.2 := by
          have := (Finset.mem_product.mp hpr).2
          split_ifs at this with h
          · exact h
          · simp at this
        rw [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul,
          Nat.div_mul_cancel h1.1, Multiset.sum_nsmul, s.2.2.parts_sum, smul_eq_mul,
          Nat.mul_div_cancel' h2, Finset.mem_antidiagonal.mp (Finset.mem_sigma.mp hs).1]⟩
  rw [← hTcard]; symm
  refine Finset.card_bij mkPart (fun s hs ↦ ?_) (fun s₁ hs₁ s₂ hs₂ heq ↦ ?_) (fun β hβ ↦ ?_)
  · have hpr := (Finset.mem_sigma.mp hs).2
    have h1 : k + 1 ∣ s.1.1 ∧ 0 < s.1.1 := by
      have := (Finset.mem_product.mp hpr).1
      split_ifs at this with h
      · exact h
      · simp at this
    have hμ : ∀ x ∈ s.2.2.parts, k + 1 < x := by
      have h2 := (Finset.mem_product.mp hpr).2
      split_ifs at h2 with hdvd
      · exact (Finset.mem_filter.mp h2).2
      · simp at h2
    have hrep_pos : 0 < s.1.1 / (k + 1) :=
      Nat.div_pos (Nat.le_of_dvd h1.2 h1.1) (Nat.succ_pos k)
    have hsm : (mkPart s hs).smallestPart = k + 1 := by
      rw [smallestPart_eq_iff (Nat.succ_pos k)]
      refine ⟨Multiset.mem_add.mpr (Or.inl (Multiset.mem_replicate.mpr ⟨hrep_pos.ne', rfl⟩)),
        fun a ha ↦ (Multiset.mem_add.mp ha).elim
          (fun hr ↦ (Multiset.mem_replicate.mp hr).2.ge)
          (fun hn' ↦ (hμ a (Multiset.mem_of_mem_nsmul hn')).le)⟩
    refine Finset.mem_filter.mpr ⟨mem_minPartModPartitions.mpr fun t ht ↦ ?_, hsm⟩
    rw [hsm] at ht
    change m ∣ (Multiset.replicate (s.1.1 / (k + 1)) (k + 1) + m • s.2.2.parts).count t
    rw [Multiset.count_add, Multiset.count_replicate, ite_eq_right ht.ne, zero_add,
      Multiset.count_nsmul]
    exact dvd_mul_right m _
  · have hparts : Multiset.replicate (s₁.1.1 / (k + 1)) (k + 1) + m • s₁.2.2.parts =
        Multiset.replicate (s₂.1.1 / (k + 1)) (k + 1) + m • s₂.2.2.parts :=
      congrArg Nat.Partition.parts heq
    have hinfo : ∀ s ∈ T, (k + 1 ∣ s.1.1 ∧ 0 < s.1.1) ∧ m ∣ s.1.2 ∧
        ∀ x ∈ s.2.2.parts, k + 1 < x := fun s hs ↦ by
      have hpr := (Finset.mem_sigma.mp hs).2
      have h1 := (Finset.mem_product.mp hpr).1; have h2 := (Finset.mem_product.mp hpr).2
      refine ⟨?_, ?_, ?_⟩
      · split_ifs at h1 with h
        · exact h
        · simp at h1
      · split_ifs at h2 with h
        · exact h
        · simp at h2
      · split_ifs at h2 with h
        · exact (Finset.mem_filter.mp h2).2
        · simp at h2
    obtain ⟨h1₁, hm₁, hμ₁⟩ := hinfo s₁ hs₁; obtain ⟨h1₂, hm₂, hμ₂⟩ := hinfo s₂ hs₂
    have hcnt_k : s₁.1.1 / (k + 1) = s₂.1.1 / (k + 1) := by
      have hc := congrArg (Multiset.count (k + 1)) hparts
      have hz1 : (m • s₁.2.2.parts).count (k + 1) = 0 :=
        Multiset.count_eq_zero.mpr fun h ↦ (hμ₁ _ (Multiset.mem_of_mem_nsmul h)).ne rfl
      have hz2 : (m • s₂.2.2.parts).count (k + 1) = 0 :=
        Multiset.count_eq_zero.mpr fun h ↦ (hμ₂ _ (Multiset.mem_of_mem_nsmul h)).ne rfl
      simpa only [Multiset.count_add, Multiset.count_replicate_self, hz1, hz2, add_zero] using hc
    have ha_eq : s₁.1.1 = s₂.1.1 := by
      rw [← Nat.div_mul_cancel h1₁.1, hcnt_k, Nat.div_mul_cancel h1₂.1]
    have hb_eq : s₁.1.2 = s₂.1.2 := by
      have := Finset.mem_antidiagonal.mp (Finset.mem_sigma.mp hs₁).1
      have := Finset.mem_antidiagonal.mp (Finset.mem_sigma.mp hs₂).1; omega
    have hab_eq : s₁.1 = s₂.1 := Prod.ext ha_eq hb_eq
    have hnsmul : m • s₁.2.2.parts = m • s₂.2.2.parts := by
      rw [hcnt_k] at hparts; exact add_left_cancel hparts
    have hμ_eq : s₁.2.2.parts = s₂.2.2.parts := by
      ext x; have hx := congrArg (Multiset.count x) hnsmul
      rw [Multiset.count_nsmul, Multiset.count_nsmul] at hx
      exact Nat.eq_of_mul_eq_mul_left hm hx
    rcases s₁ with ⟨ab₁, u₁, μ₁⟩; rcases s₂ with ⟨ab₂, u₂, μ₂⟩; subst hab_eq
    exact Sigma.ext rfl (heq_of_eq (Prod.ext (Subsingleton.elim u₁ u₂) (Nat.Partition.ext hμ_eq)))
  · obtain ⟨hβm, hβs⟩ := Finset.mem_filter.mp hβ
    have hdvd := mem_minPartModPartitions.mp hβm
    have hn_pos : 0 < n := by
      by_contra h0
      have hn0 : n = 0 := by omega
      rw [smallestPart_eq_zero_iff.mpr hn0] at hβs; omega
    have hcnt_pos : 0 < β.parts.count (k + 1) :=
      Multiset.count_pos.mpr (hβs ▸ smallestPart_mem_parts hn_pos β)
    let μ_parts := ∑ t ∈ β.parts.toFinset.filter (k + 1 < ·),
      Multiset.replicate (β.parts.count t / m) t
    have hdec : Multiset.replicate (β.parts.count (k + 1)) (k + 1) + m • μ_parts = β.parts := by
      ext x
      rw [Multiset.count_add, Multiset.count_replicate, Multiset.count_nsmul,
        count_finset_sum_rep]
      rcases lt_trichotomy x (k + 1) with hlt | rfl | hgt
      · have hnot : x ∉ β.parts := fun hx ↦ (hβs ▸ smallestPart_le_of_mem hx).not_gt hlt
        simp [show k + 1 ≠ x by omega, show ¬ k + 1 < x by omega,
          Multiset.count_eq_zero.mpr hnot]
      · simp
      · simp only [hgt.ne, ↓reduceIte, zero_add]
        by_cases hmem : x ∈ β.parts
        · simp only [Finset.mem_filter, Multiset.mem_toFinset, hmem, hgt, and_self, ↓reduceIte]
          exact Nat.mul_div_cancel' (hdvd x (hβs.symm ▸ hgt))
        · simp [hmem]
    let a := (k + 1) * β.parts.count (k + 1)
    let b := m * μ_parts.sum
    have hab : a + b = n := by
      have hs := congrArg Multiset.sum hdec
      rwa [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, mul_comm _ (k + 1),
        Multiset.sum_nsmul, smul_eq_mul, β.parts_sum] at hs
    have hμ_gt : ∀ x ∈ μ_parts, k + 1 < x := fun x hx ↦ by
      have hc := Multiset.count_pos.mpr hx; rw [count_finset_sum_rep] at hc
      split_ifs at hc with h
      · exact (Finset.mem_filter.mp h).2
      · omega
    let μ : (b / m).Partition := ⟨μ_parts, fun hx ↦ lt_trans (Nat.succ_pos k) (hμ_gt _ hx),
      by dsimp only [b]; rw [Nat.mul_div_cancel_left _ hm]⟩
    have ha_div : a / (k + 1) = β.parts.count (k + 1) :=
      Nat.mul_div_cancel_left _ (Nat.succ_pos k)
    have ha_cond : k + 1 ∣ a ∧ 0 < a := ⟨dvd_mul_right _ _, Nat.mul_pos (Nat.succ_pos k) hcnt_pos⟩
    have hb_cond : m ∣ b := dvd_mul_right m _
    refine ⟨⟨(a, b), ((), μ)⟩, Finset.mem_sigma.mpr ⟨Finset.mem_antidiagonal.mpr hab,
      Finset.mem_product.mpr ⟨by simp [ha_cond], ?_⟩⟩,
      Nat.Partition.ext (by dsimp only [mkPart, μ]; rw [ha_div, hdec])⟩
    simp only [hb_cond, ↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and]
    exact fun x hx ↦ hμ_gt x hx

private lemma hasSum_card_minPartMod_smallestPart_eq {q : ℂ} (hq : ‖q‖ < 1) {m : ℕ} (hm : 0 < m)
    (k : ℕ) :
    HasSum (fun n : ℕ ↦
      (((minPartModPartitions n m).filter fun β ↦ β.smallestPart = k + 1).card : ℂ) * q ^ n)
      (q ^ (k + 1) * TauCeti.qPochhammer (q ^ m) (q ^ m) (k + 1) /
        ((1 - q ^ (k + 1)) * TauCeti.qPochhammerInf (q ^ m) (q ^ m))) := by
  let f : ℕ → ℕ := fun a ↦ if k + 1 ∣ a ∧ 0 < a then 1 else 0
  let g : ℕ → ℕ := fun b ↦ if m ∣ b then
    (Finset.univ.filter fun μ : (b / m).Partition ↦ ∀ x ∈ μ.parts, k + 1 < x).card else 0
  have hqk : ‖q ^ (k + 1)‖ < 1 := norm_pow_lt_one_pos hq (Nat.succ_pos k)
  have hqm : ‖q ^ m‖ < 1 := norm_pow_lt_one_pos hq hm
  have hf_norm : Summable fun a : ℕ ↦ ‖(f a : ℂ) * q ^ a‖ := by
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun a ↦ ?_)
      (summable_geometric_of_lt_one (norm_nonneg q) hq)
    dsimp only [f]; split_ifs <;> simp
  have hg_norm : Summable fun b : ℕ ↦ ‖(g b : ℂ) * q ^ b‖ := by
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun b ↦ ?_)
      (summable_norm_card_partition_mul_pow hq)
    dsimp only [g]; split_ifs with h
    · simp only [norm_mul, Complex.norm_natCast]
      have hle : (Finset.univ.filter fun μ : (b / m).Partition ↦ ∀ x ∈ μ.parts, k + 1 < x).card ≤
          Fintype.card b.Partition := by
        refine (Finset.card_le_univ _).trans ?_
        rw [← Finset.card_univ, ← Finset.card_univ]
        refine Finset.card_le_card_of_injOn
          (fun μ ↦ ⟨m • μ.parts, fun hx ↦ μ.parts_pos (Multiset.mem_of_mem_nsmul hx),
            by rw [Multiset.sum_nsmul, μ.parts_sum, smul_eq_mul, Nat.mul_div_cancel' h]⟩)
          (fun _ _ ↦ Finset.mem_univ _) fun μ₁ _ μ₂ _ heq ↦ Nat.Partition.ext ?_
        ext x; have hx := congrArg (fun p : b.Partition ↦ p.parts.count x) heq
        dsimp only at hx; rw [Multiset.count_nsmul, Multiset.count_nsmul] at hx
        exact Nat.eq_of_mul_eq_mul_left hm hx
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hle) (norm_nonneg _)
    · simp only [Nat.cast_zero, zero_mul, norm_zero, norm_mul, Complex.norm_natCast]
      positivity
  have hfS : HasSum (fun a : ℕ ↦ (f a : ℂ) * q ^ a) (q ^ (k + 1) / (1 - q ^ (k + 1))) := by
    have hinj : Function.Injective (fun j : ℕ ↦ (k + 1) * (j + 1)) :=
      (mul_right_injective₀ (Nat.succ_ne_zero k)).comp (add_left_injective 1)
    have hsup : ∀ a ∉ Set.range (fun j : ℕ ↦ (k + 1) * (j + 1)), (f a : ℂ) * q ^ a = 0 := by
      intro a ha; dsimp only [f]
      rw [ite_eq_right (fun ⟨⟨c, hc⟩, hpos⟩ ↦ ha ⟨c - 1, by
        have hc1 : 1 ≤ c := by
          rcases c with _ | c
          · rw [mul_zero] at hc; omega
          · omega
        dsimp only; rw [Nat.sub_add_cancel hc1, hc]⟩), Nat.cast_zero, zero_mul]
    rw [← hinj.hasSum_iff hsup, div_eq_mul_inv]
    have hgeom : HasSum (fun j : ℕ ↦ q ^ (k + 1) * (q ^ (k + 1)) ^ j)
        (q ^ (k + 1) * (1 - q ^ (k + 1))⁻¹) := by
      simpa only [Ring.inverse_eq_inv'] using (hasSum_geometric_of_norm_lt_one hqk).mul_left _
    refine hgeom.congr_fun fun j ↦ ?_
    have hcnd : k + 1 ∣ (k + 1) * (j + 1) ∧ 0 < (k + 1) * (j + 1) :=
      ⟨dvd_mul_right _ _, Nat.mul_pos (Nat.succ_pos k) (Nat.succ_pos j)⟩
    dsimp only [Function.comp_apply, f]
    rw [ite_eq_left hcnd, Nat.cast_one, one_mul, mul_add, mul_one, pow_add, pow_mul, mul_comm]
  have hgS : HasSum (fun b : ℕ ↦ (g b : ℂ) * q ^ b)
      (TauCeti.qPochhammer (q ^ m) (q ^ m) (k + 1) / TauCeti.qPochhammerInf (q ^ m) (q ^ m)) := by
    have hinj : Function.Injective (fun c : ℕ ↦ m * c) := mul_right_injective₀ hm.ne'
    have hsup : ∀ b ∉ Set.range (fun c : ℕ ↦ m * c), (g b : ℂ) * q ^ b = 0 := fun b hb ↦ by
      dsimp only [g]; rw [ite_eq_right (fun ⟨c, hc⟩ ↦ hb ⟨c, hc.symm⟩), Nat.cast_zero, zero_mul]
    rw [← hinj.hasSum_iff hsup]
    refine (hasSum_card_forall_gt_mul_pow hqm (k + 1)).congr_fun fun c ↦ ?_
    dsimp only [Function.comp_apply, g]
    rw [ite_eq_left (dvd_mul_right m c), Nat.mul_div_cancel_left c hm, pow_mul]
  have hcauchy := hasSum_natCast_cauchy_antidiagonal hf_norm hg_norm hfS hgS
  rw [div_mul_div_comm] at hcauchy
  exact hcauchy.congr_fun fun n ↦ by rw [card_minPartMod_smallestPart_eq hm k n]

/-- Absolute summability of $\sum_{n = 0}^\infty W_m(n) q^n$ on $\lVert q \rVert < 1$. -/
theorem summable_norm_card_minPartModPartitions_mul_pow {q : ℂ} (hq : ‖q‖ < 1) (m : ℕ) :
    Summable (fun n : ℕ ↦ ‖((minPartModPartitions n m).card : ℂ) * q ^ n‖) := by
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
    (summable_norm_card_partition_mul_pow hq)
  simp only [norm_mul, Complex.norm_natCast]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_univ _)) (norm_nonneg _)

/-- Summability of $\sum_{n = 0}^\infty W_m(n) q^n$ on $\lVert q \rVert < 1$. -/
theorem summable_card_minPartModPartitions_mul_pow {q : ℂ} (hq : ‖q‖ < 1) (m : ℕ) :
    Summable (fun n : ℕ ↦ ((minPartModPartitions n m).card : ℂ) * q ^ n) :=
  (summable_norm_card_minPartModPartitions_mul_pow hq m).of_norm

/-- Generating function (`HasSum` form) for `minPartModPartitions n (r + 1)` on
$\lVert q \rVert < 1$. -/
theorem hasSum_card_minPartModPartitions_mul_pow {q : ℂ} (hq : ‖q‖ < 1) (r : ℕ) :
    HasSum (fun n : ℕ ↦ ((minPartModPartitions n (r + 1)).card : ℂ) * q ^ n)
      (1 + (1 / TauCeti.qPochhammerInf (q ^ (r + 1)) (q ^ (r + 1))) *
        ∑' k : ℕ, q ^ (k + 1) * TauCeti.qPochhammer (q ^ (r + 1)) (q ^ (r + 1)) (k + 1) /
          (1 - q ^ (k + 1))) := by
  let F : ℕ × ℕ → ℂ := fun nk ↦
    (((minPartModPartitions nk.1 (r + 1)).filter fun β ↦ β.smallestPart = nk.2 + 1).card : ℂ) *
      q ^ nk.1
  have hvanish : ∀ n k : ℕ, n ≤ k → F (n, k) = 0 := fun n k hnk ↦ by
    dsimp only [F]
    suffices ((minPartModPartitions n (r + 1)).filter fun β ↦ β.smallestPart = k + 1) = ∅ by
      rw [this, Finset.card_empty, Nat.cast_zero, zero_mul]
    refine Finset.filter_eq_empty_iff.mpr fun β _ hsm ↦ ?_
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp at hsm
    · have := β.parts_sum ▸ Multiset.le_sum_of_mem (smallestPart_mem_parts hn β); omega
  have hrow_sum : ∀ n : ℕ, (∑ k ∈ Finset.range n,
      ((minPartModPartitions n (r + 1)).filter fun β ↦ β.smallestPart = k + 1).card) =
      if n = 0 then 0 else (minPartModPartitions n (r + 1)).card := fun n ↦ by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · simp only [hn.ne', ↓reduceIte]
      have hmaps : ∀ β ∈ minPartModPartitions n (r + 1), β.smallestPart - 1 ∈ Finset.range n := by
        intro β _
        have hpos := smallestPart_pos hn β
        have hle := β.parts_sum ▸ Multiset.le_sum_of_mem (smallestPart_mem_parts hn β)
        rw [Finset.mem_range]; omega
      refine (Finset.sum_congr rfl fun k _ ↦ congrArg Finset.card
        (Finset.filter_congr fun β _ ↦ ?_)).trans
        (Finset.card_eq_sum_card_fiberwise hmaps).symm
      have hpos := smallestPart_pos hn β; omega
  have hF_norm : Summable fun nk : ℕ × ℕ ↦ ‖F nk‖ := by
    rw [summable_prod_of_nonneg fun _ ↦ norm_nonneg _]
    have h1 : ∀ n : ℕ, Summable fun k : ℕ ↦ ‖F (n, k)‖ := fun n ↦
      summable_of_ne_finset_zero (s := Finset.range n) fun k hk ↦ by
        rw [hvanish n k (by rw [Finset.mem_range] at hk; omega), norm_zero]
    refine ⟨h1, Summable.of_nonneg_of_le (fun _ ↦ tsum_nonneg fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
      (summable_norm_card_minPartModPartitions_mul_pow hq (r + 1))⟩
    rw [tsum_eq_sum (s := Finset.range n) fun k hk ↦
      by rw [hvanish n k (by rw [Finset.mem_range] at hk; omega), norm_zero]]
    dsimp only [F]; simp_rw [norm_mul, Complex.norm_natCast, ← Finset.sum_mul]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    exact_mod_cast (hrow_sum n).le.trans (by split_ifs <;> simp)
  have hF_sum : Summable F := hF_norm.of_norm
  have htail_sum : Summable (fun n : ℕ ↦ (if n = 0 then (0 : ℂ) else
      ((minPartModPartitions n (r + 1)).card : ℂ)) * q ^ n) := by
    refine Summable.of_norm <| Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
      (summable_norm_card_minPartModPartitions_mul_pow hq (r + 1))
    split_ifs
    · simp only [zero_mul, norm_zero, norm_mul, Complex.norm_natCast]; positivity
    · exact le_rfl
  have htail : HasSum (fun n : ℕ ↦ (if n = 0 then (0 : ℂ) else
      ((minPartModPartitions n (r + 1)).card : ℂ)) * q ^ n)
      ((1 / TauCeti.qPochhammerInf (q ^ (r + 1)) (q ^ (r + 1))) *
        ∑' k : ℕ, q ^ (k + 1) * TauCeti.qPochhammer (q ^ (r + 1)) (q ^ (r + 1)) (k + 1) /
          (1 - q ^ (k + 1))) := by
    have hrow : ∀ n : ℕ, (∑' k : ℕ, F (n, k)) =
        (if n = 0 then (0 : ℂ) else ((minPartModPartitions n (r + 1)).card : ℂ)) * q ^ n := by
      intro n
      rw [tsum_eq_sum (s := Finset.range n) fun k hk ↦
        hvanish n k (by rw [Finset.mem_range] at hk; omega)]
      dsimp only [F]; rw [← Finset.sum_mul, ← Nat.cast_sum, hrow_sum n]; split_ifs <;> simp
    have hcol : ∀ k : ℕ, (∑' n : ℕ, F (n, k)) =
        (1 / TauCeti.qPochhammerInf (q ^ (r + 1)) (q ^ (r + 1))) *
          (q ^ (k + 1) * TauCeti.qPochhammer (q ^ (r + 1)) (q ^ (r + 1)) (k + 1) /
            (1 - q ^ (k + 1))) := fun k ↦ by
      rw [(hasSum_card_minPartMod_smallestPart_eq hq (show 0 < r + 1 by omega) k).tsum_eq,
        one_div_mul_eq_div, div_div]
    have heq_tsum : (∑' n : ℕ, (if n = 0 then (0 : ℂ) else
        ((minPartModPartitions n (r + 1)).card : ℂ)) * q ^ n) =
        (1 / TauCeti.qPochhammerInf (q ^ (r + 1)) (q ^ (r + 1))) *
          ∑' k : ℕ, q ^ (k + 1) * TauCeti.qPochhammer (q ^ (r + 1)) (q ^ (r + 1)) (k + 1) /
            (1 - q ^ (k + 1)) := by
      have hcomm := Summable.tsum_comm (f := fun n k ↦ F (n, k)) hF_sum
      rw [← tsum_congr hrow, ← hcomm, tsum_congr hcol, tsum_mul_left]
    exact heq_tsum ▸ htail_sum.hasSum
  have hzero : HasSum (fun n : ℕ ↦ if n = 0 then (1 : ℂ) else 0) 1 := hasSum_ite_eq 0 1
  refine (hzero.add htail).congr_fun fun n ↦ ?_
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hcard0 : (minPartModPartitions 0 (r + 1)).card = 1 := by
      have huniv : minPartModPartitions 0 (r + 1) = Finset.univ := by
        ext β; simp only [Finset.mem_univ, iff_true, mem_minPartModPartitions]
        intro t _; rw [Multiset.count_eq_zero.mpr (by simp)]; exact dvd_zero _
      rw [huniv, Finset.card_univ, Fintype.card_unique]
    simp only [↓reduceIte, hcard0, Nat.cast_one, pow_zero, mul_one, add_zero]
  · simp [hn.ne']

/-- Generating function (`tsum` form) for `minPartModPartitions n (r + 1)` on
$\lVert q \rVert < 1$. -/
theorem tsum_card_minPartModPartitions_mul_pow {q : ℂ} (hq : ‖q‖ < 1) (r : ℕ) :
    (∑' n : ℕ, ((minPartModPartitions n (r + 1)).card : ℂ) * q ^ n) =
      1 + (1 / TauCeti.qPochhammerInf (q ^ (r + 1)) (q ^ (r + 1))) *
        ∑' k : ℕ, q ^ (k + 1) * TauCeti.qPochhammer (q ^ (r + 1)) (q ^ (r + 1)) (k + 1) /
          (1 - q ^ (k + 1)) :=
  (hasSum_card_minPartModPartitions_mul_pow hq r).tsum_eq

/-- Generating function (`HasSum` form) for the $r$-chain maximal excludant weighted sum over all
partitions, proved combinatorially via the bijection `deltaEquiv` (`0 < r`, `‖q‖ < 1`). -/
theorem hasSum_sum_largestPart_sub_maexChain_add_omegaCapWeight {q : ℂ} (hq : ‖q‖ < 1) {r : ℕ}
    (hr : 0 < r) :
    HasSum (fun n : ℕ ↦
      (∑ p : n.Partition, ((p.largestPart - maexChain p r + omegaCapWeight r p : ℕ) : ℂ)) * q ^ n)
      (TauCeti.qPochhammerInf (q ^ (r + 1)) (q ^ (r + 1)) / TauCeti.qPochhammerInf q q +
        (1 / TauCeti.qPochhammerInf q q) *
          ∑' k : ℕ, q ^ (k + 1) * TauCeti.qPochhammer (q ^ (r + 1)) (q ^ (r + 1)) (k + 1) /
            (1 - q ^ (k + 1))) := by
  have hcauchy := hasSum_natCast_cauchy_antidiagonal
    (summable_norm_card_countRestricted_mul_pow hq (r + 1))
    (summable_norm_card_minPartModPartitions_mul_pow hq (r + 1))
    (hasSum_card_countRestricted_mul_pow hq (Nat.succ_pos r))
    (hasSum_card_minPartModPartitions_mul_pow hq r)
  have hne : TauCeti.qPochhammerInf (q ^ (r + 1)) (q ^ (r + 1)) ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one
      (norm_pow_lt_one_pos hq (Nat.succ_pos r)) (norm_pow_lt_one_pos hq (Nat.succ_pos r))
  have hq0 : TauCeti.qPochhammerInf q q ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hq
  have hrhs : (TauCeti.qPochhammerInf (q ^ (r + 1)) (q ^ (r + 1)) / TauCeti.qPochhammerInf q q) *
      (1 + (1 / TauCeti.qPochhammerInf (q ^ (r + 1)) (q ^ (r + 1))) *
        ∑' k : ℕ, q ^ (k + 1) * TauCeti.qPochhammer (q ^ (r + 1)) (q ^ (r + 1)) (k + 1) /
          (1 - q ^ (k + 1))) =
      TauCeti.qPochhammerInf (q ^ (r + 1)) (q ^ (r + 1)) / TauCeti.qPochhammerInf q q +
        (1 / TauCeti.qPochhammerInf q q) *
          ∑' k : ℕ, q ^ (k + 1) * TauCeti.qPochhammer (q ^ (r + 1)) (q ^ (r + 1)) (k + 1) /
            (1 - q ^ (k + 1)) := by
    field_simp [hne, hq0]
  rw [hrhs] at hcauchy
  refine hcauchy.congr_fun fun n ↦ ?_
  rw [← Nat.cast_sum, sum_largestPart_sub_maexChain_add_omegaCapWeight_eq n hr]

/-- Generating function (`tsum` form) for the $r$-chain maximal excludant weighted sum over all
partitions, proved combinatorially via `deltaEquiv` (`0 < r`, `‖q‖ < 1`). -/
theorem tsum_sum_largestPart_sub_maexChain_add_omegaCapWeight {q : ℂ} (hq : ‖q‖ < 1) {r : ℕ}
    (hr : 0 < r) :
    (∑' n : ℕ,
      (∑ p : n.Partition, ((p.largestPart - maexChain p r + omegaCapWeight r p : ℕ) : ℂ)) *
        q ^ n) =
      TauCeti.qPochhammerInf (q ^ (r + 1)) (q ^ (r + 1)) / TauCeti.qPochhammerInf q q +
        (1 / TauCeti.qPochhammerInf q q) *
          ∑' k : ℕ, q ^ (k + 1) * TauCeti.qPochhammer (q ^ (r + 1)) (q ^ (r + 1)) (k + 1) /
            (1 - q ^ (k + 1)) :=
  (hasSum_sum_largestPart_sub_maexChain_add_omegaCapWeight hq hr).tsum_eq

/-- Generating function (`HasSum` form) in exact complex arithmetic for
$\sum_{\lambda \vdash n} (\ell(\lambda) - \mathrm{maex}(\lambda; r) + \Omega_r(\lambda)) q^n$,
proved combinatorially via `deltaEquiv` (`0 < r`, `‖q‖ < 1`). -/
theorem hasSum_complex_sum_largestPart_sub_maexChain_add_omegaCapWeight {q : ℂ} (hq : ‖q‖ < 1)
    {r : ℕ} (hr : 0 < r) :
    HasSum (fun n : ℕ ↦
      (∑ p : n.Partition,
        ((p.largestPart : ℂ) - (maexChain p r : ℂ) + (omegaCapWeight r p : ℂ))) * q ^ n)
      (TauCeti.qPochhammerInf (q ^ (r + 1)) (q ^ (r + 1)) / TauCeti.qPochhammerInf q q +
        (1 / TauCeti.qPochhammerInf q q) *
          ∑' k : ℕ, q ^ (k + 1) * TauCeti.qPochhammer (q ^ (r + 1)) (q ^ (r + 1)) (k + 1) /
            (1 - q ^ (k + 1))) := by
  refine (hasSum_sum_largestPart_sub_maexChain_add_omegaCapWeight hq hr).congr_fun fun n ↦ ?_
  congr 1; refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [Nat.cast_add, Nat.cast_sub (maexChain_le_largestPart p r)]

/-- Generating function (`tsum` form) in exact complex arithmetic for
$\sum_{\lambda \vdash n} (\ell(\lambda) - \mathrm{maex}(\lambda; r) + \Omega_r(\lambda)) q^n$,
proved combinatorially via `deltaEquiv` (`0 < r`, `‖q‖ < 1`). -/
theorem tsum_complex_sum_largestPart_sub_maexChain_add_omegaCapWeight {q : ℂ} (hq : ‖q‖ < 1)
    {r : ℕ} (hr : 0 < r) :
    (∑' n : ℕ,
      (∑ p : n.Partition,
        ((p.largestPart : ℂ) - (maexChain p r : ℂ) + (omegaCapWeight r p : ℂ))) * q ^ n) =
      TauCeti.qPochhammerInf (q ^ (r + 1)) (q ^ (r + 1)) / TauCeti.qPochhammerInf q q +
        (1 / TauCeti.qPochhammerInf q q) *
          ∑' k : ℕ, q ^ (k + 1) * TauCeti.qPochhammer (q ^ (r + 1)) (q ^ (r + 1)) (k + 1) /
            (1 - q ^ (k + 1)) :=
  (hasSum_complex_sum_largestPart_sub_maexChain_add_omegaCapWeight hq hr).tsum_eq

/-! ### Section 2: Chern's Maximal Excludant Identity ($r = 1$ Specialization) -/

/-- For every $n \in \mathbb{N}$, $\sigma\mathrm{maex}(n) \le \sigma L(n)$. -/
theorem sigmaMaex_le_sigmaLargestPart (n : ℕ) : sigmaMaex n ≤ sigmaLargestPart n := by
  rw [sigmaMaex_def, sigmaLargestPart_def]
  exact Finset.sum_le_sum fun p _ ↦ maex_le_largestPart p

/-- Chern's maximal excludant identity (`HasSum` form in $\mathbb{C}$): for $\lVert q \rVert < 1$,
$\sum_{n = 0}^\infty (\sigma L(n) - \sigma\mathrm{maex}(n)) q^n =
\frac{1}{(q; q)_\infty} \sum_{k = 0}^\infty q^{k + 1} (q^2; q^2)_k$. -/
theorem hasSum_sigmaLargestPart_sub_sigmaMaex {q : ℂ} (hq : ‖q‖ < 1) :
    HasSum (fun n : ℕ ↦ ((sigmaLargestPart n : ℂ) - (sigmaMaex n : ℂ)) * q ^ n)
      ((1 / TauCeti.qPochhammerInf q q) *
        ∑' k : ℕ, q ^ (k + 1) * TauCeti.qPochhammer (q ^ 2) (q ^ 2) k) := by
  have hq2 : ‖q ^ 2‖ < 1 := norm_pow_lt_one_pos hq two_pos
  have hsub := (hasSum_complex_sum_largestPart_sub_maexChain_add_omegaCapWeight hq Nat.one_pos).sub
    (hasSum_card_partition_mul_pow hq)
  have hs1 : Summable fun k : ℕ ↦ q ^ (k + 1) * TauCeti.qPochhammer (q ^ 2) (q ^ 2) k := by
    refine Summable.of_norm <| Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
      ((summable_geometric_of_lt_one (norm_nonneg q) hq).mul_left
        (‖q‖ * Real.exp (‖q ^ 2‖ / (1 - ‖q ^ 2‖))))
    rw [norm_mul, norm_pow, pow_succ']
    calc ‖q‖ * ‖q‖ ^ k * ‖TauCeti.qPochhammer (q ^ 2) (q ^ 2) k‖
        ≤ ‖q‖ * ‖q‖ ^ k * Real.exp (‖q ^ 2‖ / (1 - ‖q ^ 2‖)) :=
          mul_le_mul_of_nonneg_left (QCalculus.norm_qPochhammer_le_exp (q ^ 2) hq2 k)
            (by positivity)
      _ = (‖q‖ * Real.exp (‖q ^ 2‖ / (1 - ‖q ^ 2‖))) * ‖q‖ ^ k := by ring
  have hs2 := summable_pow_succ_mul_qPochhammer hq2
  have htsum_split :
      (∑' k : ℕ, q ^ (k + 1) * TauCeti.qPochhammer (q ^ 2) (q ^ 2) (k + 1) / (1 - q ^ (k + 1))) =
        (∑' k : ℕ, q ^ (k + 1) * TauCeti.qPochhammer (q ^ 2) (q ^ 2) k) +
          (1 - TauCeti.qPochhammerInf (q ^ 2) (q ^ 2)) := by
    have hterm : ∀ k : ℕ,
        q ^ (k + 1) * TauCeti.qPochhammer (q ^ 2) (q ^ 2) (k + 1) / (1 - q ^ (k + 1)) =
          q ^ (k + 1) * TauCeti.qPochhammer (q ^ 2) (q ^ 2) k +
            (q ^ 2) ^ (k + 1) * TauCeti.qPochhammer (q ^ 2) (q ^ 2) k := fun k ↦ by
      have hne := one_sub_pow_ne_zero hq (Nat.succ_pos k)
      rw [TauCeti.qPochhammer_succ, show 1 - q ^ 2 * (q ^ 2) ^ k =
        (1 - q ^ (k + 1)) * (1 + q ^ (k + 1)) by ring]
      field_simp [hne]; ring
    rw [tsum_congr hterm, hs1.tsum_add hs2, tsum_pow_succ_mul_qPochhammer hq2]
  have hrhs : (TauCeti.qPochhammerInf (q ^ (1 + 1)) (q ^ (1 + 1)) / TauCeti.qPochhammerInf q q +
      (1 / TauCeti.qPochhammerInf q q) *
        ∑' k : ℕ, q ^ (k + 1) * TauCeti.qPochhammer (q ^ (1 + 1)) (q ^ (1 + 1)) (k + 1) /
          (1 - q ^ (k + 1))) - 1 / TauCeti.qPochhammerInf q q =
      (1 / TauCeti.qPochhammerInf q q) *
        ∑' k : ℕ, q ^ (k + 1) * TauCeti.qPochhammer (q ^ 2) (q ^ 2) k := by
    rw [show (1 : ℕ) + 1 = 2 by rfl, htsum_split]; ring
  rw [hrhs] at hsub
  refine hsub.congr_fun fun n ↦ ?_
  have hp_sum : (∑ p : n.Partition,
      ((p.largestPart : ℂ) - (maexChain p 1 : ℂ) + (omegaCapWeight 1 p : ℂ))) =
      ((sigmaLargestPart n : ℂ) - (sigmaMaex n : ℂ)) + (Fintype.card n.Partition : ℂ) := by
    simp only [maexChain_one, omegaCapWeight_one, Nat.cast_one]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, mul_one, sigmaLargestPart_def, sigmaMaex_def, Nat.cast_sum, Nat.cast_sum]
  rw [hp_sum]; ring

/-- Chern's maximal excludant identity (`tsum` form in $\mathbb{C}$): for $\lVert q \rVert < 1$,
$\sum_{n = 0}^\infty (\sigma L(n) - \sigma\mathrm{maex}(n)) q^n =
\frac{1}{(q; q)_\infty} \sum_{k = 0}^\infty q^{k + 1} (q^2; q^2)_k$. -/
theorem tsum_sigmaLargestPart_sub_sigmaMaex {q : ℂ} (hq : ‖q‖ < 1) :
    (∑' n : ℕ, ((sigmaLargestPart n : ℂ) - (sigmaMaex n : ℂ)) * q ^ n) =
      ((1 / TauCeti.qPochhammerInf q q) *
        ∑' k : ℕ, q ^ (k + 1) * TauCeti.qPochhammer (q ^ 2) (q ^ 2) k) :=
  (hasSum_sigmaLargestPart_sub_sigmaMaex hq).tsum_eq

/-- Natural-number cast `HasSum` form of Chern's maximal excludant identity on
$\lVert q \rVert < 1$. -/
theorem hasSum_natCast_sigmaLargestPart_sub_sigmaMaex {q : ℂ} (hq : ‖q‖ < 1) :
    HasSum (fun n : ℕ ↦ ((sigmaLargestPart n - sigmaMaex n : ℕ) : ℂ) * q ^ n)
      ((1 / TauCeti.qPochhammerInf q q) *
        ∑' k : ℕ, q ^ (k + 1) * TauCeti.qPochhammer (q ^ 2) (q ^ 2) k) :=
  (hasSum_sigmaLargestPart_sub_sigmaMaex hq).congr_fun fun n ↦ by
    rw [Nat.cast_sub (sigmaMaex_le_sigmaLargestPart n)]

/-- Natural-number cast `tsum` form of Chern's maximal excludant identity on
$\lVert q \rVert < 1$. -/
theorem tsum_natCast_sigmaLargestPart_sub_sigmaMaex {q : ℂ} (hq : ‖q‖ < 1) :
    (∑' n : ℕ, ((sigmaLargestPart n - sigmaMaex n : ℕ) : ℂ) * q ^ n) =
      ((1 / TauCeti.qPochhammerInf q q) *
        ∑' k : ℕ, q ^ (k + 1) * TauCeti.qPochhammer (q ^ 2) (q ^ 2) k) :=
  (hasSum_natCast_sigmaLargestPart_sub_sigmaMaex hq).tsum_eq

private lemma multiset_eq_replicate_one_of_le_one {s : Multiset ℕ} {k : ℕ}
    (hpos : ∀ x ∈ s, 0 < x) (hle : ∀ x ∈ s, x ≤ 1) (hsum : s.sum = k) :
    s = Multiset.replicate k 1 := by
  have hrep : s = Multiset.replicate s.card 1 :=
    Multiset.eq_replicate.mpr ⟨rfl, fun x hx ↦ le_antisymm (hle x hx) (hpos x hx)⟩
  have hc := congrArg Multiset.sum hrep
  rw [hsum, Multiset.sum_replicate, smul_eq_mul, mul_one] at hc
  rwa [← hc] at hrep

/-- Low-degree evaluations of $\sigma L(n) - \sigma\mathrm{maex}(n)$ for $n = 0, 1, 2, 3$,
matching the initial power-series coefficients $0, 1, 2, 4$ of
$\frac{1}{(q; q)_\infty} \sum_{k = 0}^\infty q^{k + 1} (q^2; q^2)_k$. -/
theorem sigmaLargestPart_sub_sigmaMaex_small_values :
    sigmaLargestPart 0 - sigmaMaex 0 = 0 ∧
    sigmaLargestPart 1 - sigmaMaex 1 = 1 ∧
    sigmaLargestPart 2 - sigmaMaex 2 = 2 ∧
    sigmaLargestPart 3 - sigmaMaex 3 = 4 := by
  have h0 : sigmaLargestPart 0 - sigmaMaex 0 = 0 := by
    rw [sigmaLargestPart_zero, sigmaMaex_zero]
  have h1 : sigmaLargestPart 1 - sigmaMaex 1 = 1 := by
    have hL : sigmaLargestPart 1 = 1 := by
      rw [sigmaLargestPart_def, Fintype.sum_unique, Subsingleton.elim default (indiscrete 1),
        largestPart_indiscrete]
    have hM : sigmaMaex 1 = 0 := by
      rw [sigmaMaex_def, Fintype.sum_unique, Subsingleton.elim default (indiscrete 1),
        maex_eq_zero_iff, largestPart_indiscrete]
      simp
    rw [hL, hM]
  have h2_ne : indiscrete 2 ≠ TauCeti.Nat.Partition.ones 2 := by
    intro heq
    have := congrArg Nat.Partition.largestPart heq
    rw [largestPart_indiscrete, largestPart_ones two_pos] at this
    omega
  have huniv2 : (Finset.univ : Finset (Nat.Partition 2)) =
      {indiscrete 2, TauCeti.Nat.Partition.ones 2} := by
    ext p
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    have hpos := largestPart_pos two_pos p
    have hle := largestPart_le p
    rcases (by omega : p.largestPart = 2 ∨ p.largestPart = 1) with hlp | hlp
    · left; refine Nat.Partition.ext ?_
      rw [indiscrete_parts (by omega)]
      obtain ⟨q, hq⟩ := Multiset.exists_cons_of_mem (hlp ▸ largestPart_mem_parts two_pos p)
      have hq_sum : q.sum = 0 := by
        have hs := congrArg Multiset.sum hq
        rw [p.parts_sum, Multiset.sum_cons] at hs; omega
      have hq0 : q = 0 := by
        simpa using multiset_eq_replicate_one_of_le_one
          (fun x hx ↦ p.parts_pos (hq ▸ Multiset.mem_cons_of_mem hx))
          (fun x hx ↦ by
            have := Multiset.le_sum_of_mem hx
            omega)
          hq_sum
      rw [hq, hq0, Multiset.cons_zero]
    · right; refine Nat.Partition.ext ?_
      rw [TauCeti.Nat.Partition.ones_parts]
      exact multiset_eq_replicate_one_of_le_one (fun _ hx ↦ p.parts_pos hx)
        (fun _ hx ↦ hlp ▸ le_largestPart_of_mem hx) p.parts_sum
  have hmaex2 : maex (indiscrete 2) = 1 := by
    rw [maex_eq_iff Nat.one_pos, largestPart_indiscrete, indiscrete_parts (by omega)]
    refine ⟨by omega, by simp, fun m hm1 hm2 ↦ by omega⟩
  have hmaex11 : maex (TauCeti.Nat.Partition.ones 2) = 0 := by
    rw [maex_eq_zero_iff, largestPart_ones two_pos]
    simp
  have h2 : sigmaLargestPart 2 - sigmaMaex 2 = 2 := by
    have hL : sigmaLargestPart 2 = 3 := by
      rw [sigmaLargestPart_def, huniv2, Finset.sum_pair h2_ne,
        largestPart_indiscrete, largestPart_ones two_pos]
    have hM : sigmaMaex 2 = 1 := by
      rw [sigmaMaex_def, huniv2, Finset.sum_pair h2_ne, hmaex2, hmaex11]
    rw [hL, hM]
  let p21 : Nat.Partition 3 :=
    ⟨2 ::ₘ {1}, fun {x} hx ↦ by
      simp only [Multiset.mem_cons, Multiset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> omega,
      by simp⟩
  have hlp21 : p21.largestPart = 2 := by
    rw [largestPart_eq_iff two_pos]
    refine ⟨by simp [p21], fun a ha ↦ ?_⟩
    simp only [p21, Multiset.mem_cons, Multiset.mem_singleton] at ha
    rcases ha with rfl | rfl <;> omega
  have h3_21 : indiscrete 3 ≠ p21 := by
    intro heq
    have := congrArg Nat.Partition.largestPart heq
    rw [largestPart_indiscrete, hlp21] at this
    omega
  have h3_111 : indiscrete 3 ≠ TauCeti.Nat.Partition.ones 3 := by
    intro heq
    have := congrArg Nat.Partition.largestPart heq
    rw [largestPart_indiscrete, largestPart_ones (by omega)] at this
    omega
  have h21_111 : p21 ≠ TauCeti.Nat.Partition.ones 3 := by
    intro heq
    have := congrArg Nat.Partition.largestPart heq
    rw [hlp21, largestPart_ones (by omega)] at this
    omega
  have hnot3 :
      indiscrete 3 ∉ ({p21, TauCeti.Nat.Partition.ones 3} : Finset (Nat.Partition 3)) := by
    simp [h3_21, h3_111]
  have huniv3 : (Finset.univ : Finset (Nat.Partition 3)) =
      {indiscrete 3, p21, TauCeti.Nat.Partition.ones 3} := by
    ext p
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    have hpos := largestPart_pos (by omega : 0 < 3) p
    have hle := largestPart_le p
    rcases (by omega : p.largestPart = 3 ∨ p.largestPart = 2 ∨ p.largestPart = 1) with
        hlp | hlp | hlp
    · left; refine Nat.Partition.ext ?_
      rw [indiscrete_parts (by omega)]
      obtain ⟨q, hq⟩ := Multiset.exists_cons_of_mem
        (hlp ▸ largestPart_mem_parts (by omega : 0 < 3) p)
      have hq_sum : q.sum = 0 := by
        have hs := congrArg Multiset.sum hq
        rw [p.parts_sum, Multiset.sum_cons] at hs; omega
      have hq0 : q = 0 := by
        simpa using multiset_eq_replicate_one_of_le_one
          (fun x hx ↦ p.parts_pos (hq ▸ Multiset.mem_cons_of_mem hx))
          (fun x hx ↦ by
            have := Multiset.le_sum_of_mem hx
            omega)
          hq_sum
      rw [hq, hq0, Multiset.cons_zero]
    · right; left; refine Nat.Partition.ext ?_
      obtain ⟨q, hq⟩ := Multiset.exists_cons_of_mem
        (hlp ▸ largestPart_mem_parts (by omega : 0 < 3) p)
      have hq_sum : q.sum = 1 := by
        have hs := congrArg Multiset.sum hq
        rw [p.parts_sum, Multiset.sum_cons] at hs; omega
      have hq1 : q = {1} := by
        simpa using multiset_eq_replicate_one_of_le_one
          (fun x hx ↦ p.parts_pos (hq ▸ Multiset.mem_cons_of_mem hx))
          (fun x hx ↦ by
            have := Multiset.le_sum_of_mem hx
            omega)
          hq_sum
      rw [hq, hq1]
    · right; right; refine Nat.Partition.ext ?_
      rw [TauCeti.Nat.Partition.ones_parts]
      exact multiset_eq_replicate_one_of_le_one (fun _ hx ↦ p.parts_pos hx)
        (fun _ hx ↦ hlp ▸ le_largestPart_of_mem hx) p.parts_sum
  have hmaex3 : maex (indiscrete 3) = 2 := by
    rw [maex_eq_iff two_pos, largestPart_indiscrete, indiscrete_parts (by omega)]
    refine ⟨by omega, by simp, fun m hm2 hm3 ↦ by omega⟩
  have hmaex21 : maex p21 = 0 := by
    rw [maex_eq_zero_iff, hlp21]
    intro k hk; rw [Finset.mem_Ico] at hk; obtain rfl : k = 1 := by omega
    simp [p21]
  have hmaex111 : maex (TauCeti.Nat.Partition.ones 3) = 0 := by
    rw [maex_eq_zero_iff, largestPart_ones (by omega)]
    simp
  have h3 : sigmaLargestPart 3 - sigmaMaex 3 = 4 := by
    have hL : sigmaLargestPart 3 = 6 := by
      rw [sigmaLargestPart_def, huniv3, Finset.sum_insert hnot3, Finset.sum_pair h21_111,
        largestPart_indiscrete, hlp21, largestPart_ones (by omega)]
      rfl
    have hM : sigmaMaex 3 = 2 := by
      rw [sigmaMaex_def, huniv3, Finset.sum_insert hnot3, Finset.sum_pair h21_111,
        hmaex3, hmaex21, hmaex111]
      rfl
    rw [hL, hM]
  exact ⟨h0, h1, h2, h3⟩

end Papers.arxiv_2312_02620
