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

public import Papers.arxiv_2312_02620.PartitionClasses
public import Papers.arxiv_2312_02620.GeneratingFunctions

import PaperLib.Analysis.QCalculus.QBinomial
import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Combinatorics.Enumerative.Partition.Glaisher

/-!
# Analytic $q$-Series Proof for Smallest $r$-Repeating Parts and $(r - 1)$-Chain Maximal Excludants

Complex-analytic $q$-series proof on $\lVert q \rVert < 1$ of the three-way partition identity in
Section 2 of `main.tex` (`arXiv:2312.02620`, Bhoria--Eyyunni--Li).

## Main declarations

* Finite geometric products and smallest-repeating-part generating-function equivalence:
  `prod_Icc_sum_range_pow_eq_qPochhammer_div`, `smallestRepeating_gf_eq_qPochhammer`.
* Part 1 generating functions (`‖q‖ < 1`, `2 ≤ r`, `1 ≤ j`):
  `summable_norm_card_smallestRepeatingPartitions_mul_pow`,
  `summable_card_smallestRepeatingPartitions_mul_pow`,
  `hasSum_card_smallestRepeatingPartitions_mul_pow`,
  `tsum_card_smallestRepeatingPartitions_mul_pow`,
  `tsum_card_smallestRepeatingPartitions_eq_qPochhammer`,
  `summable_norm_card_partsGtMaexChainPartitions_mul_pow`,
  `summable_card_partsGtMaexChainPartitions_mul_pow`,
  `hasSum_card_partsGtMaexChainPartitions_mul_pow`,
  `tsum_card_partsGtMaexChainPartitions_mul_pow`.
* Part 2 $q$-series transformation, `largestMultipleCountPartitions` generating function, and
  analytic equinumerosity: `qseries_smallestRepeating_eq_largestMultiple_rhs`,
  `summable_norm_card_largestMultipleCountPartitions_mul_pow`,
  `summable_card_largestMultipleCountPartitions_mul_pow`,
  `hasSum_card_largestMultipleCountPartitions_mul_pow`,
  `tsum_card_largestMultipleCountPartitions_mul_pow`, `tsum_bem2_eq`, `bem2_card_eq_via_qseries`.

## Source correspondence

* `main.tex` (`arXiv:2312.02620`), Section 2 (lines 273--314):
  , , , ,
  and Part 2 $q$-series proof of .

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2312_02620

open Filter Nat.Partition
open scoped BigOperators Finset Topology

/-! ### Section 1: $q$-Binomial Theorem and Finite Geometric-Product Identities -/

private lemma norm_pow_lt_one {q : ℂ} (hq : ‖q‖ < 1) {m : ℕ} (hm : 0 < m) : ‖q ^ m‖ < 1 := by
  rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq hm.ne'

private lemma qPochhammerInf_pow_ne_zero {q : ℂ} (hq : ‖q‖ < 1) {m s : ℕ} (hm : 0 < m)
    (hs : 0 < s) : TauCeti.qPochhammerInf (q ^ m) (q ^ s) ≠ 0 :=
  TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one
    (norm_pow_lt_one hq hs) (norm_pow_lt_one hq hm)

private lemma qPochhammer_self_ne_zero {q : ℂ} (hq : ‖q‖ < 1) (k : ℕ) :
    TauCeti.qPochhammer q q k ≠ 0 := by
  have h := TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hq
  rw [TauCeti.qPochhammerInf_eq_qPochhammer_mul hq q k] at h
  exact left_ne_zero_of_mul h

private lemma one_sub_pow_ne_zero {q : ℂ} (hq : ‖q‖ < 1) {k : ℕ} (hk : 0 < k) :
    (1 : ℂ) - q ^ k ≠ 0 := by
  have h : ‖q ^ k‖ < 1 := norm_pow_lt_one hq hk
  exact sub_ne_zero.mpr fun heq ↦ by rw [← heq, norm_one] at h; exact h.false

private lemma summable_norm_card_finset {q : ℂ} (hq : ‖q‖ < 1) (s : ∀ n : ℕ, Finset n.Partition) :
    Summable fun n : ℕ ↦ ‖((s n).card : ℂ) * q ^ n‖ :=
  Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
    (fun n ↦ by
      simp only [norm_mul, Complex.norm_natCast]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_univ (s n)))
        (norm_nonneg _))
    (summable_norm_card_partition_mul_pow hq)

private lemma geom_sum_mul_one_sub (x : ℂ) (r : ℕ) :
    (∑ c ∈ Finset.range r, x ^ c) * (1 - x) = 1 - x ^ r := by
  induction r with
  | zero => simp
  | succ r ih => rw [Finset.sum_range_succ, add_mul, ih, pow_succ]; ring

/-- Finite geometric-product identity on $\lVert q \rVert < 1$:
$\prod_{m = 1}^{K} \sum_{c = 0}^{r - 1} (q^m)^c = (q^r; q^r)_K / (q; q)_K$. -/
theorem prod_Icc_sum_range_pow_eq_qPochhammer_div {q : ℂ} (hq : ‖q‖ < 1) (r K : ℕ) :
    (∏ m ∈ Finset.Icc 1 K, ∑ c ∈ Finset.range r, (q ^ m) ^ c) =
      TauCeti.qPochhammer (q ^ r) (q ^ r) K / TauCeti.qPochhammer q q K := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Finset.prod_Icc_succ_top (by omega : 1 ≤ K + 1), ih]
    have hgeom : (∑ c ∈ Finset.range r, (q ^ (K + 1)) ^ c) =
        (1 - (q ^ r) ^ (K + 1)) / (1 - q ^ (K + 1)) :=
      eq_div_of_mul_eq (one_sub_pow_ne_zero hq (Nat.succ_pos K))
        ((geom_sum_mul_one_sub (q ^ (K + 1)) r).trans (by rw [← pow_mul, ← pow_mul, mul_comm]))
    rw [hgeom, div_mul_div_comm, TauCeti.qPochhammer_succ, TauCeti.qPochhammer_succ,
      ← pow_succ' (q ^ r) K, ← pow_succ' q K]

/-- Equivalence between expanded product and $q$-Pochhammer quotient forms (`‖q‖ < 1`, `1 ≤ j`). -/
theorem smallestRepeating_gf_eq_qPochhammer {q : ℂ} (hq : ‖q‖ < 1) (r : ℕ) {j : ℕ} (hj : 1 ≤ j) :
    q ^ (j * r) / (1 - q ^ j) * (1 / TauCeti.qPochhammerInf (q ^ (j + 1)) q) *
        (∏ m ∈ Finset.Icc 1 (j - 1), ∑ c ∈ Finset.range r, (q ^ m) ^ c) =
      q ^ (j * r) / TauCeti.qPochhammerInf (q ^ j) q *
        (TauCeti.qPochhammer (q ^ r) (q ^ r) (j - 1) / TauCeti.qPochhammer q q (j - 1)) := by
  have hfac := TauCeti.qPochhammerInf_eq_qPochhammer_mul hq (q ^ j) 1
  rw [TauCeti.qPochhammer_one, pow_one, ← pow_succ q j] at hfac
  rw [prod_Icc_sum_range_pow_eq_qPochhammer_div hq r (j - 1), hfac]
  have h1 : (1 : ℂ) - q ^ j ≠ 0 := one_sub_pow_ne_zero hq hj
  have h2 : TauCeti.qPochhammerInf (q ^ (j + 1)) q ≠ 0 := by
    simpa only [pow_one] using qPochhammerInf_pow_ne_zero hq (Nat.succ_pos j) Nat.one_pos
  have h3 : TauCeti.qPochhammer q q (j - 1) ≠ 0 := qPochhammer_self_ne_zero hq (j - 1)
  field_simp [h1, h2, h3]

/-! ### Section 2: Partition Cut Convolution, Fiber Summation, and Bounded-Part Series -/

private lemma count_filter_pos (p : ℕ → Prop) [DecidablePred p] (M : Multiset ℕ) {a : ℕ}
    (ha : p a) : (M.filter p).count a = M.count a := Multiset.count_filter_of_pos ha

private lemma replicate_le_of_le_count {M : Multiset ℕ} {c a : ℕ} (h : c ≤ M.count a) :
    Multiset.replicate c a ≤ M :=
  Multiset.le_iff_count.mpr fun x ↦ by
    rw [Multiset.count_replicate]; split_ifs with hax <;> [exact hax ▸ h; exact Nat.zero_le _]

private lemma hasSum_of_affine_support {q S : ℂ} (A : ℕ) {B : ℕ} (hB : 0 < B) {c : ℕ → ℕ}
    (hc0 : ∀ b, (∀ k, b ≠ A + B * k) → c b = 0)
    (hcS : HasSum (fun k : ℕ ↦ (c (A + B * k) : ℂ) * (q ^ B) ^ k) S) :
    HasSum (fun b : ℕ ↦ (c b : ℂ) * q ^ b) (q ^ A * S) := by
  have hinj : Function.Injective fun k : ℕ ↦ A + B * k :=
    fun _ _ h ↦ mul_right_injective₀ hB.ne' (add_left_cancel h)
  have hsup : ∀ b ∉ Set.range (fun k : ℕ ↦ A + B * k), (c b : ℂ) * q ^ b = 0 := fun b hb ↦ by
    rw [hc0 b fun k hk ↦ hb ⟨k, hk.symm⟩, Nat.cast_zero, zero_mul]
  rw [← hinj.hasSum_iff hsup]
  refine (hcS.mul_left (q ^ A)).congr_fun fun k ↦ ?_
  rw [Function.comp_apply, pow_add, pow_mul]; ring

private lemma card_split_by_pred (D : ℕ → Prop) [DecidablePred D] {n : ℕ}
    (S : Finset n.Partition) (S₁ : ∀ a : ℕ, Finset a.Partition)
    (S₂ : ∀ b : ℕ, Finset b.Partition)
    (hD₁ : ∀ {a : ℕ} {p₁ : a.Partition}, p₁ ∈ S₁ a → ∀ x ∈ p₁.parts, D x)
    (hD₂ : ∀ {b : ℕ} {p₂ : b.Partition}, p₂ ∈ S₂ b → ∀ x ∈ p₂.parts, ¬ D x)
    (hadd : ∀ {a b : ℕ} (p₁ : a.Partition) (p₂ : b.Partition) (hab : a + b = n),
      p₁ ∈ S₁ a → p₂ ∈ S₂ b →
      (⟨p₁.parts + p₂.parts, fun hx ↦ (Multiset.mem_add.mp hx).elim p₁.parts_pos p₂.parts_pos,
        by rw [Multiset.sum_add, p₁.parts_sum, p₂.parts_sum, hab]⟩ : n.Partition) ∈ S)
    (hsplit : ∀ (p : n.Partition), p ∈ S →
      (⟨p.parts.filter D, fun hx ↦ p.parts_pos (Multiset.mem_of_mem_filter hx), rfl⟩ :
        (p.parts.filter D).sum.Partition) ∈ S₁ _ ∧
      (⟨p.parts.filter (fun x ↦ ¬ D x),
        fun hx ↦ p.parts_pos (Multiset.mem_of_mem_filter hx), rfl⟩ :
        (p.parts.filter (fun x ↦ ¬ D x)).sum.Partition) ∈ S₂ _) :
    S.card = ∑ ab ∈ Finset.antidiagonal n, (S₁ ab.1).card * (S₂ ab.2).card := by
  let T := (Finset.antidiagonal n).sigma fun ab ↦ S₁ ab.1 ×ˢ S₂ ab.2
  have hcard : T.card = ∑ ab ∈ Finset.antidiagonal n, (S₁ ab.1).card * (S₂ ab.2).card := by
    rw [Finset.card_sigma]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.card_product _ _
  rw [← hcard]; symm
  have hrec : ∀ s ∈ T, (s.2.1.parts + s.2.2.parts).filter D = s.2.1.parts ∧
      (s.2.1.parts + s.2.2.parts).filter (fun x ↦ ¬ D x) = s.2.2.parts := fun s hs ↦ by
    obtain ⟨hs₁, hs₂⟩ := Finset.mem_product.mp (Finset.mem_sigma.mp hs).2
    refine ⟨by rw [Multiset.filter_add, Multiset.filter_eq_self.mpr (hD₁ hs₁),
      Multiset.filter_eq_nil.mpr (fun x hx hD ↦ hD₂ hs₂ x hx hD), add_zero],
      by rw [Multiset.filter_add, Multiset.filter_eq_nil.mpr (fun x hx hnD ↦ hnD (hD₁ hs₁ x hx)),
        Multiset.filter_eq_self.mpr (hD₂ hs₂), zero_add]⟩
  refine Finset.card_bij
    (fun s hs ↦ ⟨s.2.1.parts + s.2.2.parts,
      fun hx ↦ (Multiset.mem_add.mp hx).elim s.2.1.parts_pos s.2.2.parts_pos,
      by rw [Multiset.sum_add, s.2.1.parts_sum, s.2.2.parts_sum,
           Finset.mem_antidiagonal.mp (Finset.mem_sigma.mp hs).1]⟩)
    (fun s hs ↦ hadd s.2.1 s.2.2 (Finset.mem_antidiagonal.mp (Finset.mem_sigma.mp hs).1)
      (Finset.mem_product.mp (Finset.mem_sigma.mp hs).2).1
      (Finset.mem_product.mp (Finset.mem_sigma.mp hs).2).2)
    (fun s₁ hs₁ s₂ hs₂ heq ↦ ?_) (fun p hp ↦ ?_)
  · have hparts : s₁.2.1.parts + s₁.2.2.parts = s₂.2.1.parts + s₂.2.2.parts :=
      congrArg Nat.Partition.parts heq
    have hp₁_eq : s₁.2.1.parts = s₂.2.1.parts := by rw [← (hrec s₁ hs₁).1, hparts, (hrec s₂ hs₂).1]
    have hp₂_eq : s₁.2.2.parts = s₂.2.2.parts := by rw [← (hrec s₁ hs₁).2, hparts, (hrec s₂ hs₂).2]
    have hab_eq : s₁.1 = s₂.1 := Prod.ext (by rw [← s₁.2.1.parts_sum, hp₁_eq, s₂.2.1.parts_sum])
      (by rw [← s₁.2.2.parts_sum, hp₂_eq, s₂.2.2.parts_sum])
    rcases s₁ with ⟨ab₁, p₁₁, p₁₂⟩; rcases s₂ with ⟨ab₂, p₂₁, p₂₂⟩; subst hab_eq
    simp only [Sigma.mk.injEq, heq_eq_eq, Prod.mk.injEq, true_and]
    exact ⟨Nat.Partition.ext hp₁_eq, Nat.Partition.ext hp₂_eq⟩
  · obtain ⟨hm₁, hm₂⟩ := hsplit p hp
    let m₁ := p.parts.filter D; let m₂ := p.parts.filter (fun x ↦ ¬ D x)
    have hsum_parts : m₁ + m₂ = p.parts := Multiset.filter_add_not D p.parts
    exact ⟨⟨(m₁.sum, m₂.sum),
      (⟨m₁, fun hx ↦ p.parts_pos (Multiset.mem_of_mem_filter hx), rfl⟩,
       ⟨m₂, fun hx ↦ p.parts_pos (Multiset.mem_of_mem_filter hx), rfl⟩)⟩,
      Finset.mem_sigma.mpr ⟨by rw [Finset.mem_antidiagonal, ← Multiset.sum_add, hsum_parts,
        p.parts_sum], Finset.mem_product.mpr ⟨hm₁, hm₂⟩⟩, Nat.Partition.ext hsum_parts⟩

private lemma hasSum_card_fibers {q : ℂ} (hq : ‖q‖ < 1)
    (tot : ∀ n : ℕ, Finset n.Partition) (slice : ∀ n : ℕ, ℕ → Finset n.Partition)
    (stat : ∀ {n : ℕ}, n.Partition → ℕ)
    (hfib : ∀ {n m : ℕ} {p : n.Partition}, p ∈ slice n m ↔ p ∈ tot n ∧ stat p = m)
    (hle : ∀ {n : ℕ} {p : n.Partition}, p ∈ tot n → stat p ≤ n)
    {g : ℕ → ℂ} (hg : ∀ m : ℕ, HasSum (fun n : ℕ ↦ ((slice n m).card : ℂ) * q ^ n) (g m)) :
    HasSum (fun n : ℕ ↦ ((tot n).card : ℂ) * q ^ n) (∑' m : ℕ, g m) := by
  have hpart : ∀ n : ℕ, (∑ m ∈ Finset.range (n + 1), (slice n m).card) = (tot n).card ∧
      ∀ m ∉ Finset.range (n + 1), slice n m = ∅ := fun n ↦ by
    refine ⟨?_, fun m hm ↦ Finset.eq_empty_iff_forall_notMem.mpr fun p hp ↦
      hm (Finset.mem_range.mpr (Nat.lt_succ_of_le ((hfib.mp hp).2 ▸ hle (hfib.mp hp).1)))⟩
    rw [← Finset.card_biUnion (fun m₁ _ m₂ _ hne ↦ Finset.disjoint_left.mpr fun p hp₁ hp₂ ↦
      hne ((hfib.mp hp₁).2.symm.trans (hfib.mp hp₂).2))]
    congr 1; ext p; simp only [Finset.mem_biUnion, Finset.mem_range, hfib]
    exact ⟨fun ⟨_, _, hp, _⟩ ↦ hp, fun hp ↦ ⟨stat p, Nat.lt_succ_of_le (hle hp), hp, rfl⟩⟩
  let f : ℕ → ℕ → ℂ := fun n m ↦ ((slice n m).card : ℂ) * q ^ n
  have hrow : ∀ n : ℕ, HasSum (f n) (((tot n).card : ℂ) * q ^ n) := fun n ↦ by
    have hsumC : (∑ m ∈ Finset.range (n + 1), f n m) = ((tot n).card : ℂ) * q ^ n := by
      simp only [f, ← Finset.sum_mul, ← Nat.cast_sum, (hpart n).1]
    exact hsumC ▸ hasSum_sum_of_ne_finset_zero fun m hm ↦ by
      simp only [f, (hpart n).2 m hm, Finset.card_empty, Nat.cast_zero, zero_mul]
  have hrowR : ∀ n : ℕ, HasSum (fun m : ℕ ↦ ‖f n m‖) ‖((tot n).card : ℂ) * q ^ n‖ := fun n ↦ by
    have hsumR : (∑ m ∈ Finset.range (n + 1), ‖f n m‖) = ‖((tot n).card : ℂ) * q ^ n‖ := by
      simp only [f, norm_mul, Complex.norm_natCast, ← Finset.sum_mul, ← Nat.cast_sum, (hpart n).1]
    exact hsumR ▸ hasSum_sum_of_ne_finset_zero fun m hm ↦ by
      simp only [f, (hpart n).2 m hm, Finset.card_empty, Nat.cast_zero, zero_mul, norm_zero]
  have hprod : Summable (Function.uncurry f) :=
    ((summable_prod_of_nonneg (f := fun nm : ℕ × ℕ ↦ ‖Function.uncurry f nm‖)
      (fun _ ↦ norm_nonneg _)).mpr ⟨fun n ↦ (hrowR n).summable,
        (summable_norm_card_finset hq tot).congr fun n ↦ (hrowR n).tsum_eq.symm⟩).of_norm
  have hcomm := hprod.tsum_comm
  rw [tsum_congr fun n ↦ (hrow n).tsum_eq, tsum_congr fun m ↦ (hg m).tsum_eq] at hcomm
  exact hcomm ▸ (summable_norm_card_finset hq tot).of_norm.hasSum

private def smallCountRestricted (n r K : ℕ) : Finset n.Partition :=
  Finset.univ.filter fun p ↦ (∀ x ∈ p.parts, p.parts.count x < r) ∧ ∀ x ∈ p.parts, x ≤ K

private lemma hasSum_card_smallCountRestricted_mul_pow {q : ℂ} (hq : ‖q‖ < 1) {r : ℕ}
    (hr : 0 < r) (K : ℕ) :
    HasSum (fun n : ℕ ↦ ((smallCountRestricted n r K).card : ℂ) * q ^ n)
      (∏ m ∈ Finset.Icc 1 K, ∑ c ∈ Finset.range r, (q ^ m) ^ c) := by
  induction K with
  | zero =>
    simp only [Finset.Icc_eq_empty (by omega : ¬ 1 ≤ 0), Finset.prod_empty]
    refine (hasSum_ite_eq 0 (1 : ℂ)).congr_fun fun n ↦ ?_
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp only [↓reduceIte, pow_zero, mul_one]
      have : smallCountRestricted 0 r 0 = Finset.univ := by
        ext p; simp [smallCountRestricted, partition_zero_parts]
      rw [this, Finset.card_univ, Fintype.card_unique, Nat.cast_one]
    · rw [ite_eq_right hn.ne', smallCountRestricted, Finset.card_eq_zero.mpr
        (Finset.filter_eq_empty_iff.mpr fun p _ ⟨_, hle⟩ ↦
          (p.parts_pos (largestPart_mem_parts hn p)).not_ge
            (hle _ (largestPart_mem_parts hn p))), Nat.cast_zero, zero_mul]
  | succ K ih =>
    set m := K + 1; have hm : 0 < m := Nat.succ_pos K
    let topSet (b : ℕ) := Finset.univ.filter fun p : b.Partition ↦
      p.parts.count m < r ∧ ∀ x ∈ p.parts, x = m
    have hsingle : HasSum (fun b : ℕ ↦ ((topSet b).card : ℂ) * q ^ b)
        (∑ c ∈ Finset.range r, (q ^ m) ^ c) := by
      let T := (Finset.range r).image (· * m)
      have hsumT : (∑ b ∈ T, ((topSet b).card : ℂ) * q ^ b) =
          ∑ c ∈ Finset.range r, (q ^ m) ^ c := by
        rw [Finset.sum_image (fun c₁ _ c₂ _ h ↦ Nat.eq_of_mul_eq_mul_right hm h)]
        refine Finset.sum_congr rfl fun c hc ↦ ?_
        let p₀ : (c * m).Partition := ⟨Multiset.replicate c m,
          fun hx ↦ (Multiset.mem_replicate.mp hx).2 ▸ hm,
          by rw [Multiset.sum_replicate, smul_eq_mul]⟩
        have h1 : topSet (c * m) = {p₀} := Finset.eq_singleton_iff_unique_mem.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            by simpa [p₀, Multiset.count_replicate_self] using Finset.mem_range.mp hc,
            fun _ hx ↦ (Multiset.mem_replicate.mp hx).2⟩, fun p hp ↦ by
            have hrep := Multiset.eq_replicate_card.mpr (Finset.mem_filter.mp hp).2.2
            have hs := congrArg Multiset.sum hrep
            rw [p.parts_sum, Multiset.sum_replicate, smul_eq_mul] at hs
            exact Nat.Partition.ext (by rw [hrep, Nat.eq_of_mul_eq_mul_right hm hs.symm])⟩
        rw [h1, Finset.card_singleton, Nat.cast_one, one_mul, mul_comm c m, pow_mul]
      exact hsumT ▸ hasSum_sum_of_ne_finset_zero fun b hb ↦ by
        have h0 : (topSet b).card = 0 := Finset.card_eq_zero.mpr <|
          Finset.filter_eq_empty_iff.mpr fun p _ ⟨hlt, hall⟩ ↦ by
            have hrep := Multiset.eq_replicate_card.mpr hall
            have hcnt : p.parts.count m = p.parts.card := by
              conv_lhs => rw [hrep, Multiset.count_replicate_self]
            have hs := congrArg Multiset.sum hrep
            rw [p.parts_sum, Multiset.sum_replicate, smul_eq_mul, ← hcnt] at hs
            exact hb (Finset.mem_image.mpr ⟨p.parts.count m, Finset.mem_range.mpr hlt, hs.symm⟩)
        rw [h0, Nat.cast_zero, zero_mul]
    have hcauchy := hasSum_natCast_cauchy_antidiagonal
      (summable_norm_card_finset hq fun n ↦ smallCountRestricted n r K)
      (summable_norm_card_finset hq topSet) ih hsingle
    rw [Finset.prod_Icc_succ_top (by omega : 1 ≤ K + 1)]
    refine hcauchy.congr_fun fun n ↦ ?_; congr 2
    refine card_split_by_pred (· ≤ K) (smallCountRestricted n r m)
      (fun a ↦ smallCountRestricted a r K) topSet
      (fun hp₁ ↦ (Finset.mem_filter.mp hp₁).2.2)
      (fun hp₂ x hx ↦ by rw [(Finset.mem_filter.mp hp₂).2.2 x hx]; omega)
      (fun p₁ p₂ _ hp₁ hp₂ ↦ ?_) (fun p hp ↦ ?_)
    · obtain ⟨hc₁, hle₁⟩ := (Finset.mem_filter.mp hp₁).2
      obtain ⟨hc₂, heq₂⟩ := (Finset.mem_filter.mp hp₂).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun x hx ↦ ?_,
        fun x hx ↦ (Multiset.mem_add.mp hx).elim (fun hx₁ ↦ by have := hle₁ x hx₁; omega)
          fun hx₂ ↦ (heq₂ x hx₂).le⟩
      rcases Multiset.mem_add.mp hx with hx₁ | hx₂
      · have h0 : p₂.parts.count x = 0 := Multiset.count_eq_zero.mpr fun h ↦ by
          have := heq₂ x h; have := hle₁ x hx₁; omega
        change (p₁.parts + p₂.parts).count x < r
        rw [Multiset.count_add, h0, add_zero]; exact hc₁ x hx₁
      · obtain rfl := heq₂ x hx₂
        have h0 : p₁.parts.count m = 0 := Multiset.count_eq_zero.mpr fun h ↦ by
          have := hle₁ m h; omega
        change (p₁.parts + p₂.parts).count m < r
        rw [Multiset.count_add, h0, zero_add]; exact hc₂
    · obtain ⟨hc, hle⟩ := (Finset.mem_filter.mp hp).2
      refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun x hx ↦ ?_,
          fun _ hx ↦ (Multiset.mem_filter.mp hx).2⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, fun x hx ↦ ?_⟩⟩
      · obtain ⟨hxM, hxK⟩ := Multiset.mem_filter.mp hx
        change (p.parts.filter (· ≤ K)).count x < r
        rw [count_filter_pos (· ≤ K) p.parts hxK]; exact hc x hxM
      · change (p.parts.filter fun x ↦ ¬ x ≤ K).count m < r
        rw [count_filter_pos (fun x ↦ ¬ x ≤ K) p.parts (by omega : ¬ m ≤ K)]
        by_cases hmM : m ∈ p.parts
        · exact hc m hmM
        · rw [Multiset.count_eq_zero.mpr hmM]; exact hr
      · obtain ⟨hxM, hxK⟩ := Multiset.mem_filter.mp hx; have := hle x hxM; omega

/-! ### Section 3: Analytic Proof Part 1 (`smallestRepeatingPartitions` & Maex Threshold) -/

/-- Absolute summability of the series for `smallestRepeatingPartitions n r j` on `‖q‖ < 1`. -/
theorem summable_norm_card_smallestRepeatingPartitions_mul_pow {q : ℂ} (hq : ‖q‖ < 1) (r j : ℕ) :
    Summable fun n : ℕ ↦ ‖((smallestRepeatingPartitions n r j).card : ℂ) * q ^ n‖ :=
  summable_norm_card_finset hq fun n ↦ smallestRepeatingPartitions n r j

/-- Summability of the series for `smallestRepeatingPartitions n r j` on `‖q‖ < 1`. -/
theorem summable_card_smallestRepeatingPartitions_mul_pow {q : ℂ} (hq : ‖q‖ < 1) (r j : ℕ) :
    Summable fun n : ℕ ↦ ((smallestRepeatingPartitions n r j).card : ℂ) * q ^ n :=
  (summable_norm_card_smallestRepeatingPartitions_mul_pow hq r j).of_norm

/-- Generating function (`HasSum` form) for `smallestRepeatingPartitions n r j` (`‖q‖ < 1`,
`2 ≤ r`, `1 ≤ j`). -/
theorem hasSum_card_smallestRepeatingPartitions_mul_pow {q : ℂ} (hq : ‖q‖ < 1) {r j : ℕ}
    (hr : 2 ≤ r) (hj : 1 ≤ j) :
    HasSum (fun n : ℕ ↦ ((smallestRepeatingPartitions n r j).card : ℂ) * q ^ n)
      (q ^ (j * r) / (1 - q ^ j) * (1 / TauCeti.qPochhammerInf (q ^ (j + 1)) q) *
        ∏ m ∈ Finset.Icc 1 (j - 1), ∑ c ∈ Finset.range r, (q ^ m) ^ c) := by
  let midHigh (m : ℕ) := Finset.univ.filter fun p : m.Partition ↦
    r ≤ p.parts.count j ∧ ∀ x ∈ p.parts, j ≤ x
  have hMidHigh : HasSum (fun m : ℕ ↦ ((midHigh m).card : ℂ) * q ^ m)
      (q ^ (j * r) / (1 - q ^ j) * (1 / TauCeti.qPochhammerInf (q ^ (j + 1)) q)) := by
    have hshift : HasSum (fun k : ℕ ↦ ((midHigh (j * r + 1 * k)).card : ℂ) * (q ^ 1) ^ k)
        (TauCeti.qPochhammer q q (j - 1) / TauCeti.qPochhammerInf q q) := by
      refine (hasSum_card_forall_gt_mul_pow hq (j - 1)).congr_fun fun k ↦ ?_
      rw [pow_one, one_mul]; congr 2; symm
      refine Finset.card_bij
        (fun μ _ ↦ ⟨μ.parts + Multiset.replicate r j,
          fun hx ↦ (Multiset.mem_add.mp hx).elim μ.parts_pos
            fun hrp ↦ (Multiset.mem_replicate.mp hrp).2 ▸ hj,
          by rw [Multiset.sum_add, μ.parts_sum, Multiset.sum_replicate, smul_eq_mul,
               mul_comm r j, add_comm]⟩)
        (fun μ hμ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          by change r ≤ (μ.parts + Multiset.replicate r j).count j
             rw [Multiset.count_add, Multiset.count_replicate_self]; omega,
          fun x hx ↦ (Multiset.mem_add.mp hx).elim
            (fun h1 ↦ by have := (Finset.mem_filter.mp hμ).2 x h1; omega)
            fun h2 ↦ (Multiset.mem_replicate.mp h2).2.ge⟩)
        (fun _ _ _ _ heq ↦ Nat.Partition.ext (add_right_cancel (congrArg Nat.Partition.parts heq)))
        (fun p hp ↦ ?_)
      obtain ⟨hcj, hge⟩ := (Finset.mem_filter.mp hp).2
      have hsub := Multiset.sub_add_cancel (replicate_le_of_le_count hcj)
      have hsum_s : (p.parts - Multiset.replicate r j).sum = k := by
        have hs := congrArg Multiset.sum hsub
        rw [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, mul_comm r j, p.parts_sum] at hs
        omega
      exact ⟨⟨p.parts - Multiset.replicate r j,
          fun hx ↦ p.parts_pos (Multiset.mem_of_le (Multiset.sub_le_self _ _) hx), hsum_s⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun x hx ↦ by
          have := hge x (Multiset.mem_of_le (Multiset.sub_le_self _ _) hx); omega⟩,
        Nat.Partition.ext hsub⟩
    have h0 : ∀ b, (∀ k, b ≠ j * r + 1 * k) → (midHigh b).card = 0 := fun b hb ↦ by
      refine Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun p _ ⟨hcj, _⟩ ↦ ?_)
      have hs := congrArg Multiset.sum (Multiset.sub_add_cancel (replicate_le_of_le_count hcj))
      rw [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, mul_comm r j, p.parts_sum] at hs
      have hge : j * r ≤ b := by omega
      exact hb (b - j * r) (by omega)
    have htot := hasSum_of_affine_support (j * r) Nat.one_pos h0 hshift
    have hfac1 := TauCeti.qPochhammerInf_eq_qPochhammer_mul hq q (j - 1)
    rw [← pow_succ' q (j - 1), show j - 1 + 1 = j by omega] at hfac1
    have hfac2 := TauCeti.qPochhammerInf_eq_qPochhammer_mul hq (q ^ j) 1
    rw [TauCeti.qPochhammer_one, pow_one, ← pow_succ q j] at hfac2
    have hne1 : TauCeti.qPochhammer q q (j - 1) ≠ 0 := qPochhammer_self_ne_zero hq (j - 1)
    have hne2 : (1 : ℂ) - q ^ j ≠ 0 := one_sub_pow_ne_zero hq hj
    have hne3 : TauCeti.qPochhammerInf (q ^ (j + 1)) q ≠ 0 := by
      simpa only [pow_one] using qPochhammerInf_pow_ne_zero hq (Nat.succ_pos j) Nat.one_pos
    have hrhs : q ^ (j * r) * (TauCeti.qPochhammer q q (j - 1) / TauCeti.qPochhammerInf q q) =
        q ^ (j * r) / (1 - q ^ j) * (1 / TauCeti.qPochhammerInf (q ^ (j + 1)) q) := by
      rw [hfac1, hfac2]; field_simp [hne1, hne2, hne3]
    exact hrhs ▸ htot
  have hcauchy := hasSum_natCast_cauchy_antidiagonal (summable_norm_card_finset hq midHigh)
    (summable_norm_card_finset hq fun a ↦ smallCountRestricted a r (j - 1))
    hMidHigh (hasSum_card_smallCountRestricted_mul_pow hq (by omega) (j - 1))
  refine hcauchy.congr_fun fun n ↦ ?_; congr 2
  refine card_split_by_pred (j ≤ ·) (smallestRepeatingPartitions n r j) midHigh
    (fun b ↦ smallCountRestricted b r (j - 1))
    (fun hp₁ ↦ (Finset.mem_filter.mp hp₁).2.2)
    (fun hp₂ x hx ↦ by have := (Finset.mem_filter.mp hp₂).2.2 x hx; omega)
    (fun p₁ p₂ _ hp₁ hp₂ ↦ ?_) (fun p hp ↦ ?_)
  · obtain ⟨hc₁, hge₁⟩ := (Finset.mem_filter.mp hp₁).2
    obtain ⟨hc₂, _⟩ := (Finset.mem_filter.mp hp₂).2
    rw [mem_smallestRepeatingPartitions, smallestRepeatingPart_eq_iff_of_pos (by omega) hj]
    refine ⟨?_, fun t htj ↦ ?_⟩
    · change r ≤ (p₁.parts + p₂.parts).count j
      rw [Multiset.count_add]; exact hc₁.trans (Nat.le_add_right _ _)
    · have h0 : p₁.parts.count t = 0 := Multiset.count_eq_zero.mpr fun h ↦ by
        have := hge₁ t h; omega
      change (p₁.parts + p₂.parts).count t < r; rw [Multiset.count_add, h0, zero_add]
      by_cases ht₂ : t ∈ p₂.parts
      · exact hc₂ t ht₂
      · rw [Multiset.count_eq_zero.mpr ht₂]; omega
  · obtain ⟨hcj, hlt⟩ := (smallestRepeatingPart_eq_iff_of_pos (by omega) hj).mp
      (mem_smallestRepeatingPartitions.mp hp)
    refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, fun _ hx ↦ (Multiset.mem_filter.mp hx).2⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun x hx ↦ ?_, fun x hx ↦ ?_⟩⟩
    · change r ≤ (p.parts.filter (j ≤ ·)).count j; rwa [count_filter_pos (j ≤ ·) p.parts le_rfl]
    · obtain ⟨_, hnj⟩ := Multiset.mem_filter.mp hx
      change (p.parts.filter fun x ↦ ¬ j ≤ x).count x < r
      rw [count_filter_pos (fun x ↦ ¬ j ≤ x) p.parts hnj]; exact hlt x (not_le.mp hnj)
    · have := (Multiset.mem_filter.mp hx).2; omega

/-- Generating function (`tsum` form) for `smallestRepeatingPartitions n r j` (`‖q‖ < 1`,
`2 ≤ r`, `1 ≤ j`). -/
theorem tsum_card_smallestRepeatingPartitions_mul_pow {q : ℂ} (hq : ‖q‖ < 1) {r j : ℕ}
    (hr : 2 ≤ r) (hj : 1 ≤ j) :
    (∑' n : ℕ, ((smallestRepeatingPartitions n r j).card : ℂ) * q ^ n) =
      q ^ (j * r) / (1 - q ^ j) * (1 / TauCeti.qPochhammerInf (q ^ (j + 1)) q) *
        ∏ m ∈ Finset.Icc 1 (j - 1), ∑ c ∈ Finset.range r, (q ^ m) ^ c :=
  (hasSum_card_smallestRepeatingPartitions_mul_pow hq hr hj).tsum_eq

/-- $q$-Pochhammer quotient form of `tsum_card_smallestRepeatingPartitions_mul_pow`. -/
theorem tsum_card_smallestRepeatingPartitions_eq_qPochhammer {q : ℂ} (hq : ‖q‖ < 1) {r j : ℕ}
    (hr : 2 ≤ r) (hj : 1 ≤ j) :
    (∑' n : ℕ, ((smallestRepeatingPartitions n r j).card : ℂ) * q ^ n) =
      q ^ (j * r) / TauCeti.qPochhammerInf (q ^ j) q *
        (TauCeti.qPochhammer (q ^ r) (q ^ r) (j - 1) / TauCeti.qPochhammer q q (j - 1)) :=
  (tsum_card_smallestRepeatingPartitions_mul_pow hq hr hj).trans
    (smallestRepeating_gf_eq_qPochhammer hq r hj)

private def maexUpperPiecePartitions (b r j k : ℕ) : Finset b.Partition :=
  Finset.univ.filter fun p ↦ p.parts.card = j ∧ p.smallestPart = k + 1 ∧
    ∀ t ∈ Finset.range j, p.conjugate.parts.count t < r

private lemma maexUpperPiece_window_iff_conjugate {b r j k : ℕ} (hb : 0 < b) (hr : 2 ≤ r)
    (hj : 1 ≤ j) {p : b.Partition} (hcard : p.parts.card = j) (hsmall : p.smallestPart = k + 1) :
    (∀ u ∈ Finset.Ioo k p.largestPart, ∃ x ∈ Finset.Icc (u + 1 - (r - 1)) u, x ∈ p.parts) ↔
      ∀ t ∈ Finset.range j, p.conjugate.parts.count t < r := by
  set s := p.parts.sort (· ≥ ·)
  have hlen : (p.parts.sort (· ≥ ·)).length = j := by rw [Multiset.length_sort, hcard]
  have hs_len : s.length = j := hlen
  have hs0 : s[0]'(by omega) = p.largestPart := getElem_zero_parts_sort hb p
  have hslast : s[j - 1]'(by omega) = k + 1 := by
    have h := getElem_pred_length_parts_sort hb p; simpa only [s, hlen, hsmall] using h
  have hsorted : s.SortedGE := (Multiset.pairwise_sort p.parts (· ≥ ·)).sortedGE
  refine ⟨fun hwin t ht_mem ↦ ?_, fun hcnt u huI ↦ ?_⟩
  · have htj := Finset.mem_range.mp ht_mem
    rcases Nat.eq_zero_or_pos t with rfl | ht1
    · rw [Multiset.count_eq_zero.mpr fun h0 ↦ (p.conjugate.parts_pos h0).ne' rfl]; omega
    · rw [count_conjugate_parts_of_lt_length p ht1 (by omega)]; by_contra! hge
      change r ≤ s[t - 1]'(by omega) - s[t]'(by omega) at hge
      have hst_ge : k + 1 ≤ s[t]'(by omega) := hslast ▸ hsorted.getElem_ge_getElem_of_le (by omega)
      have hst1_le : s[t - 1]'(by omega) ≤ p.largestPart :=
        hs0 ▸ hsorted.getElem_ge_getElem_of_le (Nat.zero_le _)
      obtain ⟨x, hxI, hxp⟩ := hwin (s[t - 1]'(by omega) - 1)
        (Finset.mem_Ioo.mpr ⟨by omega, by omega⟩)
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem
        (show x ∈ s from (Multiset.mem_sort (· ≥ ·)).mpr hxp)
      rw [Finset.mem_Icc] at hxI
      by_cases hit : i ≤ t - 1
      · have h1 : s[t - 1]'(by omega) ≤ s[i]'hi := hsorted.getElem_ge_getElem_of_le hit; omega
      · have h2 : s[i]'hi ≤ s[t]'(by omega) := hsorted.getElem_ge_getElem_of_le (by omega); omega
  · obtain ⟨hku, hul⟩ := Finset.mem_Ioo.mp huI; by_contra! hdisj
    have hk1_lt : k + 1 < u + 1 - (r - 1) := by
      by_contra! hle
      exact hdisj (k + 1) (Finset.mem_Icc.mpr ⟨hle, by omega⟩)
        (hsmall ▸ smallestPart_mem_parts hb p)
    have hu_sub : u + 1 - (r - 1) + (r - 1) = u + 1 := by omega
    let T := (Finset.range j).filter fun i ↦ u < s.getD i 0
    have h0T : 0 ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj,
      by rw [List.getD_eq_getElem s 0 (by omega), hs0]; exact hul⟩
    have hlast_not : j - 1 ∉ T := fun hm ↦ by
      have := (Finset.mem_filter.mp hm).2
      rw [List.getD_eq_getElem s 0 (by omega), hslast] at this; omega
    set i₀ := T.max' ⟨0, h0T⟩; have hi₀T := T.max'_mem ⟨0, h0T⟩
    have hi₀_lt : i₀ < j := Finset.mem_range.mp (Finset.mem_filter.mp hi₀T).1
    have hi1_lt : i₀ + 1 < j := by have : i₀ ≠ j - 1 := fun h ↦ hlast_not (h ▸ hi₀T); omega
    have hi0_val : u < s[i₀]'(by omega) := by
      have := (Finset.mem_filter.mp hi₀T).2; rwa [List.getD_eq_getElem s 0 (by omega)] at this
    have hi1_le : s[i₀ + 1]'(by omega) ≤ u := by
      by_contra! hgt
      exact (T.le_max' (i₀ + 1) (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi1_lt,
        by rwa [List.getD_eq_getElem s 0 (by omega)]⟩)).not_gt (Nat.lt_succ_self i₀)
    have hi1_lt_win : s[i₀ + 1]'(by omega) < u + 1 - (r - 1) := by
      by_contra! hle
      exact hdisj (s[i₀ + 1]'(by omega)) (Finset.mem_Icc.mpr ⟨hle, hi1_le⟩)
        ((Multiset.mem_sort (· ≥ ·)).mp (List.getElem_mem _))
    have hlt_r := hcnt (i₀ + 1) (Finset.mem_range.mpr hi1_lt)
    rw [count_conjugate_parts_of_lt_length p (by omega) (by omega)] at hlt_r
    have hlt_s : s[i₀]'(by omega) - s[i₀ + 1]'(by omega) < r := by
      simpa only [Nat.add_sub_cancel] using hlt_r
    omega

private lemma card_maexUpperPiece_add {r j k : ℕ} (hr : 2 ≤ r) (hj : 1 ≤ j) (c : ℕ) :
    (maexUpperPiecePartitions (j * (k + 1) + c) r j k).card =
      (smallCountRestricted c r (j - 1)).card := by
  set b := j * (k + 1) + c
  have hb : 0 < b := by have : 1 * 1 ≤ j * (k + 1) := Nat.mul_le_mul hj (Nat.succ_pos k); omega
  let mkConj (μ : c.Partition) : b.Partition :=
    ⟨μ.parts + Multiset.replicate (k + 1) j,
      fun hx ↦ (Multiset.mem_add.mp hx).elim μ.parts_pos
        fun hrp ↦ (Multiset.mem_replicate.mp hrp).2 ▸ hj,
      by rw [Multiset.sum_add, μ.parts_sum, Multiset.sum_replicate, smul_eq_mul,
           mul_comm (k + 1) j, add_comm]⟩
  symm; refine Finset.card_bij (fun μ _ ↦ (mkConj μ).conjugate) (fun μ hμ ↦ ?_)
    (fun μ₁ _ μ₂ _ heq ↦ ?_) (fun p hp ↦ ?_)
  · obtain ⟨hcnt, hle⟩ := (Finset.mem_filter.mp hμ).2; set ν := mkConj μ
    have hμj : μ.parts.count j = 0 := Multiset.count_eq_zero.mpr fun hjm ↦ by
      have := hle j hjm; omega
    have hν_lp : ν.largestPart = j := (largestPart_eq_iff (by omega : 0 < j)).mpr
      ⟨Multiset.mem_add.mpr (Or.inr (Multiset.mem_replicate.mpr ⟨by omega, rfl⟩)),
        fun x hx ↦ (Multiset.mem_add.mp hx).elim (fun h1 ↦ by have := hle x h1; omega)
          fun h2 ↦ (Multiset.mem_replicate.mp h2).2.le⟩
    have hcard_c : ν.conjugate.parts.card = j := by rw [card_conjugate_parts, hν_lp]
    have hsmall_c : ν.conjugate.smallestPart = k + 1 := by
      have hcc := count_conjugate_parts_card hb ν.conjugate
      rw [conjugate_conjugate, hcard_c] at hcc; rw [← hcc]
      change (μ.parts + Multiset.replicate (k + 1) j).count j = k + 1
      rw [Multiset.count_add, hμj, zero_add, Multiset.count_replicate_self]
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcard_c, hsmall_c, fun t ht ↦ ?_⟩
    have htj := Finset.mem_range.mp ht; rw [conjugate_conjugate]
    change (μ.parts + Multiset.replicate (k + 1) j).count t < r
    rw [Multiset.count_add, Multiset.count_replicate, ite_eq_right (by omega : j ≠ t), add_zero]
    by_cases htμ : t ∈ μ.parts
    · exact hcnt t htμ
    · rw [Multiset.count_eq_zero.mpr htμ]; omega
  · have hν : mkConj μ₁ = mkConj μ₂ := by
      simpa only [conjugate_conjugate] using congrArg conjugate heq
    exact Nat.Partition.ext (add_right_cancel (congrArg Nat.Partition.parts hν))
  · obtain ⟨hcard, hsmall, hcnt_c⟩ := (Finset.mem_filter.mp hp).2; set ν := p.conjugate
    have hν_lp : ν.largestPart = j := by rw [largestPart_conjugate, hcard]
    have hν_cj : ν.parts.count j = k + 1 := by
      simpa only [hcard, hsmall] using count_conjugate_parts_card hb p
    let m := ν.parts - Multiset.replicate (k + 1) j
    have hdecomp : m + Multiset.replicate (k + 1) j = ν.parts :=
      Multiset.sub_add_cancel (replicate_le_of_le_count hν_cj.ge)
    have hmj : m.count j = 0 := by
      rw [Multiset.count_sub, hν_cj, Multiset.count_replicate_self, Nat.sub_self]
    have hmsum : m.sum = c := by
      have hs := congrArg Multiset.sum hdecomp
      rw [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, mul_comm (k + 1) j,
        ν.parts_sum] at hs
      dsimp only [b] at hs; omega
    let μ : c.Partition :=
      ⟨m, fun hx ↦ ν.parts_pos (Multiset.mem_of_le (Multiset.sub_le_self _ _) hx), hmsum⟩
    have hlt_j : ∀ x ∈ m, x < j := fun x hx ↦ by
      have hle := hν_lp ▸ le_largestPart_of_mem (Multiset.mem_of_le (Multiset.sub_le_self _ _) hx)
      have hne : x ≠ j := fun h ↦ (Multiset.count_pos.mpr (h ▸ hx)).ne' hmj
      omega
    refine ⟨μ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun x hx ↦ ?_, fun x hx ↦ ?_⟩, ?_⟩
    · have hxj := hlt_j x hx
      exact (Multiset.count_le_of_le x (Multiset.sub_le_self _ _)).trans_lt
        (hcnt_c x (Finset.mem_range.mpr hxj))
    · have := hlt_j x hx; omega
    · rw [show mkConj μ = ν from Nat.Partition.ext hdecomp, conjugate_conjugate]

private lemma hasSum_card_maexUpperPiecePartitions_mul_pow {q : ℂ} (hq : ‖q‖ < 1) {r j : ℕ}
    (hr : 2 ≤ r) (hj : 1 ≤ j) (k : ℕ) :
    HasSum (fun b : ℕ ↦ ((maexUpperPiecePartitions b r j k).card : ℂ) * q ^ b)
      (q ^ (j * (k + 1)) * ∏ m ∈ Finset.Icc 1 (j - 1), ∑ c ∈ Finset.range r, (q ^ m) ^ c) := by
  refine hasSum_of_affine_support (j * (k + 1)) Nat.one_pos (fun b hb ↦ ?_) ?_
  · rw [maexUpperPiecePartitions]
    refine Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun p _ ⟨hcard, hsmall, _⟩ ↦ ?_)
    have hle : j • (k + 1) ≤ p.parts.sum :=
      hcard ▸ Multiset.card_nsmul_le_sum fun x hx ↦ hsmall ▸ smallestPart_le_of_mem hx
    rw [smul_eq_mul, p.parts_sum] at hle; exact hb (b - j * (k + 1)) (by omega)
  · refine (hasSum_card_smallCountRestricted_mul_pow hq (by omega) (j - 1)).congr_fun fun c ↦ ?_
    rw [one_mul, pow_one, card_maexUpperPiece_add hr hj c]

private def maexSlice (n r j m : ℕ) : Finset n.Partition :=
  (partsGtMaexChainPartitions n r j).filter fun p ↦ maexChain p (r - 1) = (r - 1) + m

private lemma hasSum_card_maexSlice_mul_pow {q : ℂ} (hq : ‖q‖ < 1) {r j : ℕ}
    (hr : 2 ≤ r) (hj : 1 ≤ j) (m : ℕ) :
    HasSum (fun n : ℕ ↦ ((maexSlice n r j m).card : ℂ) * q ^ n)
      (1 / TauCeti.qPochhammer q q m *
        (q ^ (j * ((r - 1) + m + 1)) *
          ∏ i ∈ Finset.Icc 1 (j - 1), ∑ c ∈ Finset.range r, (q ^ i) ^ c)) := by
  set k := (r - 1) + m; have hk_pos : 0 < k := by omega
  refine (hasSum_natCast_cauchy_antidiagonal (summable_norm_card_largestPart_le_mul_pow hq m)
    (summable_norm_card_finset hq _) (hasSum_card_largestPart_le_mul_pow hq m)
    (hasSum_card_maexUpperPiecePartitions_mul_pow hq hr hj k)).congr_fun fun n ↦ ?_; congr 2
  refine card_split_by_pred (· ≤ m) (maexSlice n r j m)
    (fun a ↦ Finset.univ.filter fun p₁ : a.Partition ↦ p₁.largestPart ≤ m)
    (fun b ↦ maexUpperPiecePartitions b r j k)
    (fun hp₁ x hx ↦ (le_largestPart_of_mem hx).trans (Finset.mem_filter.mp hp₁).2)
    (fun hp₂ x hx ↦ by
      have hs := (Finset.mem_filter.mp hp₂).2.2.1
      have := hs ▸ smallestPart_le_of_mem hx; omega)
    (fun {a b} p₁ p₂ hab hp₁ hp₂ ↦ ?_) (fun p hp ↦ ?_)
  · have hle₁ := (Finset.mem_filter.mp hp₁).2
    obtain ⟨hcard₂, hsmall₂, hcnt₂⟩ := (Finset.mem_filter.mp hp₂).2
    have hb_pos : 0 < b := by
      by_contra h0; obtain rfl : b = 0 := by omega
      rw [smallestPart_zero] at hsmall₂; omega
    have hwin₂ := (maexUpperPiece_window_iff_conjugate hb_pos hr hj hcard₂ hsmall₂).mpr hcnt₂
    have hk1_2 : k + 1 ∈ p₂.parts := hsmall₂ ▸ smallestPart_mem_parts hb_pos p₂
    let pTot : n.Partition := ⟨p₁.parts + p₂.parts,
      fun hx ↦ (Multiset.mem_add.mp hx).elim p₁.parts_pos p₂.parts_pos,
      by rw [Multiset.sum_add, p₁.parts_sum, p₂.parts_sum, hab]⟩
    have hlp_eq : pTot.largestPart = p₂.largestPart := (largestPart_eq_iff
      (largestPart_pos hb_pos p₂)).mpr ⟨Multiset.mem_add.mpr (Or.inr
        (largestPart_mem_parts hb_pos p₂)), fun x hx ↦ (Multiset.mem_add.mp hx).elim
          (fun hx₁ ↦ ((le_largestPart_of_mem hx₁).trans hle₁).trans
            ((by omega : m < k + 1).le.trans (le_largestPart_of_mem hk1_2)))
          le_largestPart_of_mem⟩
    have hmaex : maexChain pTot (r - 1) = k := (maexChain_eq_iff hk_pos).mpr
      ⟨by omega, hlp_eq ▸ (Nat.lt_succ_self k).trans_le (le_largestPart_of_mem hk1_2),
        fun x hx hxp ↦ by
          rw [Finset.mem_Icc] at hx
          rcases Multiset.mem_add.mp hxp with hx₁ | hx₂
          · have := (le_largestPart_of_mem hx₁).trans hle₁; omega
          · have := hsmall₂ ▸ smallestPart_le_of_mem hx₂; omega,
        fun u hku hul ↦ by
          obtain ⟨x, hxI, hx₂⟩ := hwin₂ u (Finset.mem_Ioo.mpr ⟨hku, hlp_eq ▸ hul⟩)
          exact ⟨x, hxI, Multiset.mem_add.mpr (Or.inr hx₂)⟩⟩
    have hfilt_k : pTot.parts.filter (k < ·) = p₂.parts := by
      change (p₁.parts + p₂.parts).filter (k < ·) = p₂.parts
      rw [Multiset.filter_add, Multiset.filter_eq_nil.mpr fun x hx ↦ by
        have := (le_largestPart_of_mem hx).trans hle₁; omega,
        Multiset.filter_eq_self.mpr fun x hx ↦ by
          have := hsmall₂ ▸ smallestPart_le_of_mem hx; omega, zero_add]
    refine Finset.mem_filter.mpr ⟨mem_partsGtMaexChainPartitions.mpr
      ⟨(mem_unboundedGapPartitions_iff_maexChain_pos (by omega)).mpr (hmaex ▸ hk_pos), ?_⟩, hmaex⟩
    rw [hmaex]; change (pTot.parts.filter (k < ·)).card = j; rw [hfilt_k, hcard₂]
  · obtain ⟨hp_mem, hmk⟩ := Finset.mem_filter.mp hp
    change maexChain p (r - 1) = k at hmk
    have hcj : (p.parts.filter (k < ·)).card = j :=
      hmk ▸ (mem_partsGtMaexChainPartitions.mp hp_mem).2
    have hpos : 0 < maexChain p (r - 1) := hmk ▸ hk_pos
    have hk1 : k + 1 ∈ p.parts := hmk ▸ succ_maexChain_mem_parts_of_pos hpos
    obtain ⟨_, _, hnot, hall⟩ := (maexChain_eq_iff hk_pos).mp hmk
    have hor : ∀ x ∈ p.parts, x ≤ m ∨ k < x := fun x hx ↦ by
      by_contra! hmid; exact hnot x (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) hx
    have hfeq : p.parts.filter (fun x ↦ ¬ x ≤ m) = p.parts.filter (k < ·) :=
      Multiset.filter_congr fun x hx ↦ by rcases hor x hx with hle | hgt <;> omega
    let p₁ : (p.parts.filter (· ≤ m)).sum.Partition :=
      ⟨_, fun hx ↦ p.parts_pos (Multiset.mem_of_mem_filter hx), rfl⟩
    let p₂ : (p.parts.filter (fun x ↦ ¬ x ≤ m)).sum.Partition :=
      ⟨_, fun hx ↦ p.parts_pos (Multiset.mem_of_mem_filter hx), rfl⟩
    have hcard₂ : p₂.parts.card = j := by
      change (p.parts.filter fun x ↦ ¬ x ≤ m).card = j; rw [hfeq, hcj]
    have hk1_2 : k + 1 ∈ p₂.parts := Multiset.mem_filter.mpr ⟨hk1, by omega⟩
    have hb_pos : 0 < (p.parts.filter (fun x ↦ ¬ x ≤ m)).sum :=
      (Nat.succ_pos k).trans_le (Multiset.le_sum_of_mem hk1_2)
    have hsmall₂ : p₂.smallestPart = k + 1 := (smallestPart_eq_iff (Nat.succ_pos k)).mpr
      ⟨hk1_2, fun x hx ↦ by
        obtain ⟨hxM, _⟩ := Multiset.mem_filter.mp hx
        rcases hor x hxM with hle | hgt <;> omega⟩
    refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcard₂, hsmall₂,
        (maexUpperPiece_window_iff_conjugate hb_pos hr hj hcard₂ hsmall₂).mp fun u huI ↦ ?_⟩⟩
    · rcases Nat.eq_zero_or_pos (p.parts.filter (· ≤ m)).sum with h0 | hpos₁
      · rw [largestPart_eq_zero_iff.mpr h0]; exact Nat.zero_le m
      · exact (Multiset.mem_filter.mp (largestPart_mem_parts hpos₁ p₁)).2
    · obtain ⟨hku, hul⟩ := Finset.mem_Ioo.mp huI
      have hlp_le : p₂.largestPart ≤ p.largestPart :=
        le_largestPart_of_mem (Multiset.mem_of_mem_filter (largestPart_mem_parts hb_pos p₂))
      obtain ⟨x, hxI, hxM⟩ := hall u hku (hul.trans_le hlp_le)
      by_cases hku_r : u < k + (r - 1)
      · exact ⟨k + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hk1_2⟩
      · rw [Finset.mem_Icc] at hxI
        exact ⟨x, Finset.mem_Icc.mpr hxI, Multiset.mem_filter.mpr ⟨hxM, by omega⟩⟩

/-- Absolute summability of the series for `partsGtMaexChainPartitions n r j` on `‖q‖ < 1`. -/
theorem summable_norm_card_partsGtMaexChainPartitions_mul_pow {q : ℂ} (hq : ‖q‖ < 1) (r j : ℕ) :
    Summable fun n : ℕ ↦ ‖((partsGtMaexChainPartitions n r j).card : ℂ) * q ^ n‖ :=
  summable_norm_card_finset hq fun n ↦ partsGtMaexChainPartitions n r j

/-- Summability of the series for `partsGtMaexChainPartitions n r j` on `‖q‖ < 1`. -/
theorem summable_card_partsGtMaexChainPartitions_mul_pow {q : ℂ} (hq : ‖q‖ < 1) (r j : ℕ) :
    Summable fun n : ℕ ↦ ((partsGtMaexChainPartitions n r j).card : ℂ) * q ^ n :=
  (summable_norm_card_partsGtMaexChainPartitions_mul_pow hq r j).of_norm

/-- Generating function (`HasSum` form) for `partsGtMaexChainPartitions n r j` (`‖q‖ < 1`, `2 ≤ r`,
`1 ≤ j`). -/
theorem hasSum_card_partsGtMaexChainPartitions_mul_pow {q : ℂ} (hq : ‖q‖ < 1) {r j : ℕ}
    (hr : 2 ≤ r) (hj : 1 ≤ j) :
    HasSum (fun n : ℕ ↦ ((partsGtMaexChainPartitions n r j).card : ℂ) * q ^ n)
      (q ^ (j * r) / (1 - q ^ j) * (1 / TauCeti.qPochhammerInf (q ^ (j + 1)) q) *
        ∏ m ∈ Finset.Icc 1 (j - 1), ∑ c ∈ Finset.range r, (q ^ m) ^ c) := by
  have hsum := hasSum_card_fibers hq (fun n ↦ partsGtMaexChainPartitions n r j)
    (fun n m ↦ maexSlice n r j m) (fun p ↦ maexChain p (r - 1) - (r - 1))
    (fun {n m p} ↦ by
      simp only [maexSlice, Finset.mem_filter, and_congr_right_iff]; intro hp
      have hrle := le_maexChain_of_pos ((mem_unboundedGapPartitions_iff_maexChain_pos
        (by omega : 0 < r - 1)).mp (mem_partsGtMaexChainPartitions.mp hp).1); omega)
    (fun {n p} hp ↦ by
      have hpos := (mem_unboundedGapPartitions_iff_maexChain_pos (by omega : 0 < r - 1)).mp
        (mem_partsGtMaexChainPartitions.mp hp).1
      have := (maexChain_lt_largestPart_of_pos hpos).trans_le p.largestPart_le; omega)
    (fun m ↦ hasSum_card_maexSlice_mul_pow hq hr hj m)
  set P := ∏ i ∈ Finset.Icc 1 (j - 1), ∑ c ∈ Finset.range r, (q ^ i) ^ c
  have hrhs : (∑' m : ℕ, 1 / TauCeti.qPochhammer q q m * (q ^ (j * ((r - 1) + m + 1)) * P)) =
      q ^ (j * r) / (1 - q ^ j) * (1 / TauCeti.qPochhammerInf (q ^ (j + 1)) q) * P := by
    have hterm : ∀ m : ℕ, 1 / TauCeti.qPochhammer q q m * (q ^ (j * ((r - 1) + m + 1)) * P) =
        (q ^ (j * r) * P) * ((q ^ j) ^ m / TauCeti.qPochhammer q q m) := fun m ↦ by
      rw [show (r - 1) + m + 1 = r + m by omega, mul_add, pow_add, pow_mul]; ring
    simp_rw [hterm, tsum_mul_left,
      QCalculus.tsum_inv_qPochhammer_mul_pow hq (norm_pow_lt_one hq hj)]
    have hfac := TauCeti.qPochhammerInf_eq_qPochhammer_mul hq (q ^ j) 1
    rw [TauCeti.qPochhammer_one, pow_one, ← pow_succ q j] at hfac
    have h1 : (1 : ℂ) - q ^ j ≠ 0 := one_sub_pow_ne_zero hq hj
    have h2 : TauCeti.qPochhammerInf (q ^ (j + 1)) q ≠ 0 := by
      simpa only [pow_one] using qPochhammerInf_pow_ne_zero hq (Nat.succ_pos j) Nat.one_pos
    rw [hfac]; field_simp [h1, h2]
  exact hrhs ▸ hsum

/-- Generating function (`tsum` form) for `partsGtMaexChainPartitions n r j` (`‖q‖ < 1`, `2 ≤ r`,
`1 ≤ j`). -/
theorem tsum_card_partsGtMaexChainPartitions_mul_pow {q : ℂ} (hq : ‖q‖ < 1) {r j : ℕ}
    (hr : 2 ≤ r) (hj : 1 ≤ j) :
    (∑' n : ℕ, ((partsGtMaexChainPartitions n r j).card : ℂ) * q ^ n) =
      q ^ (j * r) / (1 - q ^ j) * (1 / TauCeti.qPochhammerInf (q ^ (j + 1)) q) *
        ∏ m ∈ Finset.Icc 1 (j - 1), ∑ c ∈ Finset.range r, (q ^ m) ^ c :=
  (hasSum_card_partsGtMaexChainPartitions_mul_pow hq hr hj).tsum_eq

/-! ### Section 4: Analytic Proof Part 2 (`largestMultipleCountPartitions`, $q$-Series Identity) -/

/-- Analytic $q$-series transformation rewriting the smallest-$r$-repeating-part generating
function as the series for `largestMultipleCountPartitions` (`‖q‖ < 1`, `2 ≤ r`, `1 ≤ j`). -/
theorem qseries_smallestRepeating_eq_largestMultiple_rhs {q : ℂ} (hq : ‖q‖ < 1) {r j : ℕ}
    (hr : 2 ≤ r) (hj : 1 ≤ j) :
    q ^ (j * r) / TauCeti.qPochhammerInf (q ^ j) q *
        (TauCeti.qPochhammer (q ^ r) (q ^ r) (j - 1) / TauCeti.qPochhammer q q (j - 1)) =
      (TauCeti.qPochhammerInf (q ^ r) (q ^ r) / TauCeti.qPochhammerInf q q) *
        ∑' k : ℕ, (q ^ ((k + 1) * r)) ^ j / TauCeti.qPochhammer (q ^ r) (q ^ r) k := by
  have hr_pos : 0 < r := by omega
  have hjr_pos : 0 < j * r := Nat.mul_pos hj hr_pos
  have hpow : ∀ k : ℕ, (q ^ ((k + 1) * r)) ^ j / TauCeti.qPochhammer (q ^ r) (q ^ r) k =
      q ^ (j * r) * ((q ^ (j * r)) ^ k / TauCeti.qPochhammer (q ^ r) (q ^ r) k) := fun k ↦ by
    rw [← pow_mul q ((k + 1) * r) j, show (k + 1) * r * j = j * r + (j * r) * k by ring, pow_add,
      pow_mul q (j * r) k, mul_div_assoc]
  simp_rw [hpow, tsum_mul_left, QCalculus.tsum_inv_qPochhammer_mul_pow
    (norm_pow_lt_one hq hr_pos) (norm_pow_lt_one hq hjr_pos)]
  have hfac1 := TauCeti.qPochhammerInf_eq_qPochhammer_mul hq q (j - 1)
  rw [← pow_succ' q (j - 1), show j - 1 + 1 = j by omega] at hfac1
  have hfac2 := TauCeti.qPochhammerInf_eq_qPochhammer_mul (norm_pow_lt_one hq hr_pos) (q ^ r)
    (j - 1)
  rw [← pow_succ' (q ^ r) (j - 1), show j - 1 + 1 = j by omega, ← pow_mul, mul_comm r j] at hfac2
  have hne_qj : TauCeti.qPochhammerInf (q ^ j) q ≠ 0 := by
    simpa only [pow_one] using qPochhammerInf_pow_ne_zero hq hj Nat.one_pos
  have hne_qq : TauCeti.qPochhammer q q (j - 1) ≠ 0 := qPochhammer_self_ne_zero hq (j - 1)
  have hne_qjr : TauCeti.qPochhammerInf (q ^ (j * r)) (q ^ r) ≠ 0 :=
    qPochhammerInf_pow_ne_zero hq hjr_pos hr_pos
  rw [hfac1, hfac2]; field_simp [hne_qj, hne_qq, hne_qjr]

private def multSlice (b r j k : ℕ) : Finset b.Partition :=
  Finset.univ.filter fun p ↦ (∀ x ∈ p.parts, r ∣ x) ∧
    largestMultiple r p = (k + 1) * r ∧ p.parts.count ((k + 1) * r) = j

private lemma hasSum_card_multSlice_mul_pow {q : ℂ} (hq : ‖q‖ < 1) {r j : ℕ}
    (hr : 2 ≤ r) (hj : 1 ≤ j) (k : ℕ) :
    HasSum (fun b : ℕ ↦ ((multSlice b r j k).card : ℂ) * q ^ b)
      ((q ^ ((k + 1) * r)) ^ j / TauCeti.qPochhammer (q ^ r) (q ^ r) k) := by
  have hr_pos : 0 < r := by omega
  set M := (k + 1) * r; have hM_pos : 0 < M := Nat.mul_pos (Nat.succ_pos k) hr_pos
  have htot := hasSum_of_affine_support (j * M) hr_pos (c := fun b ↦ (multSlice b r j k).card)
    (fun b hb ↦ Finset.card_eq_zero.mpr <| Finset.filter_eq_empty_iff.mpr
      fun p _ ⟨hdvd, _, hcnt⟩ ↦ by
        let rem := p.parts - Multiset.replicate j M
        have hsub : rem + Multiset.replicate j M = p.parts :=
          Multiset.sub_add_cancel (replicate_le_of_le_count hcnt.ge)
        have hd_rem : r ∣ rem.sum := Multiset.dvd_sum fun x hx ↦
          hdvd x (Multiset.mem_of_le (Multiset.sub_le_self _ _) hx)
        have hs := congrArg Multiset.sum hsub
        rw [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, p.parts_sum,
          ← Nat.mul_div_cancel' hd_rem] at hs
        exact hb (rem.sum / r) (by omega))
    ((hasSum_card_largestPart_le_mul_pow (norm_pow_lt_one hq hr_pos) k).congr_fun fun c ↦ by
      congr 2; symm; refine Finset.card_bij
        (fun μ _ ↦ ⟨μ.parts.map (r * ·) + Multiset.replicate j M,
          fun hx ↦ (Multiset.mem_add.mp hx).elim
            (fun h1 ↦ by
              obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.mp h1
              exact Nat.mul_pos hr_pos (μ.parts_pos hy))
            (fun h2 ↦ (Multiset.mem_replicate.mp h2).2 ▸ hM_pos),
          by rw [Multiset.sum_add, Multiset.sum_map_mul_left, Multiset.map_id', μ.parts_sum,
               Multiset.sum_replicate, smul_eq_mul, add_comm]⟩)
        (fun μ hμ ↦ ?_)
        (fun _ _ _ _ heq ↦ Nat.Partition.ext <|
          Multiset.map_injective (mul_right_injective₀ hr_pos.ne')
            (add_right_cancel (congrArg Nat.Partition.parts heq)))
        (fun p hp ↦ ?_)
      · have hle := (Finset.mem_filter.mp hμ).2
        have h0 : (μ.parts.map (r * ·)).count M = 0 := Multiset.count_eq_zero.mpr fun hm ↦ by
          obtain ⟨y, hy, hy_eq⟩ := Multiset.mem_map.mp hm
          have := le_largestPart_of_mem hy
          have : y = k + 1 := mul_right_injective₀ hr_pos.ne' (hy_eq.trans (mul_comm (k + 1) r))
          omega
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          fun x hx ↦ (Multiset.mem_add.mp hx).elim
            (fun h1 ↦ by obtain ⟨y, _, rfl⟩ := Multiset.mem_map.mp h1; exact dvd_mul_right r y)
            (fun h2 ↦ (Multiset.mem_replicate.mp h2).2 ▸ dvd_mul_left r (k + 1)),
          (largestMultiple_eq_iff_of_pos hM_pos).mpr
            ⟨Multiset.mem_add.mpr (Or.inr (Multiset.mem_replicate.mpr ⟨by omega, rfl⟩)),
             dvd_mul_left r (k + 1), fun x hx _ ↦ (Multiset.mem_add.mp hx).elim
              (fun h1 ↦ by
                obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.mp h1
                rw [show M = r * (k + 1) from mul_comm (k + 1) r]
                exact Nat.mul_le_mul_left r
                  ((le_largestPart_of_mem hy).trans (hle.trans (Nat.le_succ k))))
              fun h2 ↦ (Multiset.mem_replicate.mp h2).2.le⟩,
          by change (μ.parts.map (r * ·) + Multiset.replicate j M).count M = j
             rw [Multiset.count_add, h0, zero_add, Multiset.count_replicate_self]⟩
      · obtain ⟨hdvd, hlm, hcnt⟩ := (Finset.mem_filter.mp hp).2
        let rem := p.parts - Multiset.replicate j M
        have hsub : rem + Multiset.replicate j M = p.parts :=
          Multiset.sub_add_cancel (replicate_le_of_le_count hcnt.ge)
        have hrem_M : rem.count M = 0 := by
          rw [Multiset.count_sub, hcnt, Multiset.count_replicate_self, Nat.sub_self]
        have hrem_dvd : ∀ x ∈ rem, r ∣ x :=
          fun x hx ↦ hdvd x (Multiset.mem_of_le (Multiset.sub_le_self _ _) hx)
        let s := rem.map (· / r)
        have hmap : s.map (r * ·) = rem := by
          rw [Multiset.map_map]; conv_rhs => rw [← Multiset.map_id' rem]
          exact Multiset.map_congr rfl fun y hy ↦ Nat.mul_div_cancel' (hrem_dvd y hy)
        have hs_pos : ∀ {x}, x ∈ s → 0 < x := fun hx ↦ by
          obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.mp hx
          exact Nat.div_pos (Nat.le_of_dvd
            (p.parts_pos (Multiset.mem_of_le (Multiset.sub_le_self _ _) hy)) (hrem_dvd y hy)) hr_pos
        have hs_sum : s.sum = c := by
          have hs := congrArg Multiset.sum hsub
          have hm := congrArg Multiset.sum hmap
          rw [Multiset.sum_map_mul_left, Multiset.map_id'] at hm
          rw [Multiset.sum_add, ← hm, Multiset.sum_replicate, smul_eq_mul, p.parts_sum] at hs
          exact mul_right_injective₀ hr_pos.ne' (show r * s.sum = r * c by omega)
        let μ : c.Partition := ⟨s, hs_pos, hs_sum⟩
        obtain ⟨_, _, hm_le⟩ := (largestMultiple_eq_iff_of_pos hM_pos).mp hlm
        have hs_le : ∀ y ∈ s, y ≤ k := fun y hy ↦ by
          obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.mp hy
          have hx_le := hm_le x (Multiset.mem_of_le (Multiset.sub_le_self _ _) hx) (hrem_dvd x hx)
          have hx_ne : x ≠ M := fun h ↦ (Multiset.count_pos.mpr (h ▸ hx)).ne' hrem_M
          have hx_lt : r * (x / r) < r * (k + 1) := by
            rw [Nat.mul_div_cancel' (hrem_dvd x hx), mul_comm r (k + 1)]; omega
          exact Nat.lt_succ_iff.mp (lt_of_mul_lt_mul_left hx_lt (Nat.zero_le r))
        refine ⟨μ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
          Nat.Partition.ext (by change s.map (r * ·) + _ = p.parts; rw [hmap, hsub])⟩
        rcases Nat.eq_zero_or_pos c with rfl | hc_pos
        · rw [largestPart_zero]; exact Nat.zero_le k
        · exact hs_le _ (largestPart_mem_parts hc_pos μ))
  rw [mul_comm j M, pow_mul, mul_one_div] at htot; exact htot

/-- Absolute summability of the series for `largestMultipleCountPartitions n r j` on `‖q‖ < 1`. -/
theorem summable_norm_card_largestMultipleCountPartitions_mul_pow {q : ℂ} (hq : ‖q‖ < 1)
    (r j : ℕ) :
    Summable fun n : ℕ ↦ ‖((largestMultipleCountPartitions n r j).card : ℂ) * q ^ n‖ :=
  summable_norm_card_finset hq fun n ↦ largestMultipleCountPartitions n r j

/-- Summability of the series for `largestMultipleCountPartitions n r j` on `‖q‖ < 1`. -/
theorem summable_card_largestMultipleCountPartitions_mul_pow {q : ℂ} (hq : ‖q‖ < 1) (r j : ℕ) :
    Summable fun n : ℕ ↦ ((largestMultipleCountPartitions n r j).card : ℂ) * q ^ n :=
  (summable_norm_card_largestMultipleCountPartitions_mul_pow hq r j).of_norm

/-- Generating function (`HasSum` form) for `largestMultipleCountPartitions n r j` (`‖q‖ < 1`,
`2 ≤ r`, `1 ≤ j`). -/
theorem hasSum_card_largestMultipleCountPartitions_mul_pow {q : ℂ} (hq : ‖q‖ < 1) {r j : ℕ}
    (hr : 2 ≤ r) (hj : 1 ≤ j) :
    HasSum (fun n : ℕ ↦ ((largestMultipleCountPartitions n r j).card : ℂ) * q ^ n)
      ((TauCeti.qPochhammerInf (q ^ r) (q ^ r) / TauCeti.qPochhammerInf q q) *
        ∑' k : ℕ, (q ^ ((k + 1) * r)) ^ j / TauCeti.qPochhammer (q ^ r) (q ^ r) k) := by
  let allMult (b : ℕ) := Finset.univ.filter fun p : b.Partition ↦
    (∀ x ∈ p.parts, r ∣ x) ∧ 0 < largestMultiple r p ∧ p.parts.count (largestMultiple r p) = j
  have hall_hasSum : HasSum (fun b : ℕ ↦ ((allMult b).card : ℂ) * q ^ b)
      (∑' k : ℕ, (q ^ ((k + 1) * r)) ^ j / TauCeti.qPochhammer (q ^ r) (q ^ r) k) :=
    hasSum_card_fibers hq allMult (fun b k ↦ multSlice b r j k)
      (fun p ↦ largestMultiple r p / r - 1)
      (fun {b k p} ↦ by
        simp only [multSlice, allMult, Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨fun ⟨hd, hlm, hc⟩ ↦ ⟨⟨hd, hlm ▸ Nat.mul_pos (Nat.succ_pos k) (by omega),
            hlm.symm ▸ hc⟩, by rw [hlm, Nat.mul_div_cancel _ (by omega : 0 < r)]; omega⟩,
          fun ⟨⟨hd, hpos, hc⟩, hk⟩ ↦ ⟨hd, ?_, ?_⟩⟩
        · obtain ⟨_, ⟨m, hm⟩, _⟩ := (largestMultiple_eq_iff_of_pos hpos).mp rfl
          have hm_pos : 0 < m := by
            rcases m with _ | m <;> [simp [hm] at hpos; exact Nat.succ_pos m]
          rw [hm, Nat.mul_div_cancel_left m (by omega : 0 < r)] at hk
          rw [hm, show m = k + 1 by omega, mul_comm]
        · obtain ⟨_, ⟨m, hm⟩, _⟩ := (largestMultiple_eq_iff_of_pos hpos).mp rfl
          have hm_pos : 0 < m := by
            rcases m with _ | m <;> [simp [hm] at hpos; exact Nat.succ_pos m]
          rw [hm, Nat.mul_div_cancel_left m (by omega : 0 < r)] at hk
          rwa [show (k + 1) * r = largestMultiple r p by
            rw [hm, show k + 1 = m by omega, mul_comm]])
      (fun {b p} hp ↦ by
        obtain ⟨hmem, _, _⟩ :=
          (largestMultiple_eq_iff_of_pos (Finset.mem_filter.mp hp).2.2.1).mp rfl
        exact (Nat.sub_le _ 1).trans ((Nat.div_le_self _ r).trans (p.le_of_mem_parts hmem)))
      (fun k ↦ hasSum_card_multSlice_mul_pow hq hr hj k)
  have hcauchy := hasSum_natCast_cauchy_antidiagonal
    (summable_norm_card_countRestricted_mul_pow hq r) (summable_norm_card_finset hq allMult)
    (hasSum_card_countRestricted_mul_pow hq (by omega : 0 < r)) hall_hasSum
  refine hcauchy.congr_fun fun n ↦ ?_; congr 2
  have hsplit := card_split_by_pred (¬ r ∣ ·) (largestMultipleCountPartitions n r j)
    (fun a ↦ restricted a (¬ r ∣ ·)) allMult
    (fun hp₁ ↦ (Finset.mem_filter.mp hp₁).2)
    (fun hp₂ x hx hnd ↦ hnd ((Finset.mem_filter.mp hp₂).2.1 x hx))
    (fun p₁ p₂ hab hp₁ hp₂ ↦ ?_) (fun p hp ↦ ?_)
  · rw [hsplit]; exact Finset.sum_congr rfl fun ab _ ↦ by
      rw [card_restricted_eq_card_countRestricted ab.1 (by omega : 0 < r)]
  · have hnd₁ := (Finset.mem_filter.mp hp₁).2
    obtain ⟨_, hpos₂, hc₂⟩ := (Finset.mem_filter.mp hp₂).2
    have hlm_eq : largestMultiple r ⟨p₁.parts + p₂.parts,
        fun hx ↦ (Multiset.mem_add.mp hx).elim p₁.parts_pos p₂.parts_pos,
        by rw [Multiset.sum_add, p₁.parts_sum, p₂.parts_sum, hab]⟩ = largestMultiple r p₂ := by
      rw [largestMultiple_def, largestMultiple_def]; congr 2; ext x
      simp only [Finset.mem_filter, Multiset.mem_toFinset, Multiset.mem_add]
      exact ⟨fun ⟨hor, hd⟩ ↦ ⟨hor.resolve_left fun h1 ↦ hnd₁ x h1 hd, hd⟩,
        fun ⟨h2, hd⟩ ↦ ⟨Or.inr h2, hd⟩⟩
    obtain ⟨_, hlm_dvd, _⟩ := (largestMultiple_eq_iff_of_pos hpos₂).mp rfl
    have h0 : p₁.parts.count (largestMultiple r p₂) = 0 :=
      Multiset.count_eq_zero.mpr fun h1 ↦ hnd₁ _ h1 hlm_dvd
    rw [mem_largestMultipleCountPartitions, hlm_eq]; refine ⟨hpos₂, ?_⟩
    change (p₁.parts + p₂.parts).count _ = j; rw [Multiset.count_add, h0, zero_add, hc₂]
  · obtain ⟨hpos, hc⟩ := mem_largestMultipleCountPartitions.mp hp
    obtain ⟨_, hlm_dvd, _⟩ := (largestMultiple_eq_iff_of_pos hpos).mp rfl
    have hlm_eq : largestMultiple r ⟨p.parts.filter (fun x ↦ ¬ ¬ r ∣ x),
        fun hx ↦ p.parts_pos (Multiset.mem_of_mem_filter hx), rfl⟩ = largestMultiple r p := by
      rw [largestMultiple_def, largestMultiple_def]; congr 2; ext x
      simp only [Finset.mem_filter, Multiset.mem_toFinset, Multiset.mem_filter, not_not,
        and_assoc, and_self]
    refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun _ hx ↦ (Multiset.mem_filter.mp hx).2⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        fun _ hx ↦ not_not.mp (Multiset.mem_filter.mp hx).2, hlm_eq ▸ hpos, ?_⟩⟩
    rw [hlm_eq]; change (p.parts.filter fun x ↦ ¬ ¬ r ∣ x).count (largestMultiple r p) = j
    rwa [count_filter_pos (fun x ↦ ¬ ¬ r ∣ x) p.parts (not_not.mpr hlm_dvd)]

/-- Generating function (`tsum` form) for `largestMultipleCountPartitions n r j` (`‖q‖ < 1`,
`2 ≤ r`, `1 ≤ j`). -/
theorem tsum_card_largestMultipleCountPartitions_mul_pow {q : ℂ} (hq : ‖q‖ < 1) {r j : ℕ}
    (hr : 2 ≤ r) (hj : 1 ≤ j) :
    (∑' n : ℕ, ((largestMultipleCountPartitions n r j).card : ℂ) * q ^ n) =
      (TauCeti.qPochhammerInf (q ^ r) (q ^ r) / TauCeti.qPochhammerInf q q) *
        ∑' k : ℕ, (q ^ ((k + 1) * r)) ^ j / TauCeti.qPochhammer (q ^ r) (q ^ r) k :=
  (hasSum_card_largestMultipleCountPartitions_mul_pow hq hr hj).tsum_eq

/-- Three-way generating-function identity on $\lVert q \rVert < 1$ (`2 ≤ r`, `1 ≤ j`). -/
theorem tsum_bem2_eq {q : ℂ} (hq : ‖q‖ < 1) {r j : ℕ} (hr : 2 ≤ r) (hj : 1 ≤ j) :
    (∑' n : ℕ, ((largestMultipleCountPartitions n r j).card : ℂ) * q ^ n) =
        (∑' n : ℕ, ((smallestRepeatingPartitions n r j).card : ℂ) * q ^ n) ∧
      (∑' n : ℕ, ((smallestRepeatingPartitions n r j).card : ℂ) * q ^ n) =
        (∑' n : ℕ, ((partsGtMaexChainPartitions n r j).card : ℂ) * q ^ n) :=
  ⟨(tsum_card_largestMultipleCountPartitions_mul_pow hq hr hj).trans
      ((qseries_smallestRepeating_eq_largestMultiple_rhs hq hr hj).symm.trans
        (tsum_card_smallestRepeatingPartitions_eq_qPochhammer hq hr hj).symm),
   (tsum_card_smallestRepeatingPartitions_mul_pow hq hr hj).trans
      (tsum_card_partsGtMaexChainPartitions_mul_pow hq hr hj).symm⟩

private lemma hasFPowerSeriesAt_of_summable {c : ℕ → ℕ}
    (hc : ∀ {q : ℂ}, ‖q‖ < 1 → Summable fun n : ℕ ↦ ‖(c n : ℂ) * q ^ n‖) :
    HasFPowerSeriesAt (fun q : ℂ ↦ ∑' n : ℕ, (c n : ℂ) * q ^ n)
      (FormalMultilinearSeries.ofScalars ℂ fun n : ℕ ↦ (c n : ℂ)) 0 := by
  rw [hasFPowerSeriesAt_iff]
  filter_upwards [Metric.ball_mem_nhds (0 : ℂ) zero_lt_one] with q hq
  rw [zero_add]
  refine (hc (by simpa using hq)).of_norm.hasSum.congr_fun fun n ↦ ?_
  rw [FormalMultilinearSeries.coeff_ofScalars, smul_eq_mul, mul_comm]

private lemma eq_of_tsum_pow_eq {a b : ℕ → ℕ}
    (ha : ∀ {q : ℂ}, ‖q‖ < 1 → Summable fun n : ℕ ↦ ‖(a n : ℂ) * q ^ n‖)
    (hb : ∀ {q : ℂ}, ‖q‖ < 1 → Summable fun n : ℕ ↦ ‖(b n : ℂ) * q ^ n‖)
    (heq : ∀ {q : ℂ}, ‖q‖ < 1 →
      (∑' n : ℕ, (a n : ℂ) * q ^ n) = ∑' n : ℕ, (b n : ℂ) * q ^ n) : a = b := by
  have hev : (fun q : ℂ ↦ ∑' n : ℕ, (a n : ℂ) * q ^ n) =ᶠ[nhds 0]
      (fun q : ℂ ↦ ∑' n : ℕ, (b n : ℂ) * q ^ n) :=
    Filter.eventually_of_mem (Metric.ball_mem_nhds (0 : ℂ) zero_lt_one) fun q hq ↦
      heq (by simpa using hq)
  have hp := ((hasFPowerSeriesAt_of_summable ha).congr hev).eq_formalMultilinearSeries
    (hasFPowerSeriesAt_of_summable hb)
  ext n
  have hcoeff := congrArg (fun p ↦ p.coeff n) hp
  simp only [FormalMultilinearSeries.coeff_ofScalars] at hcoeff
  exact Nat.cast_injective (R := ℂ) hcoeff

/-- Analytic proof of the three-way equinumerosity (`2 ≤ r`, `1 ≤ j`) via `tsum_bem2_eq`. -/
theorem bem2_card_eq_via_qseries (n : ℕ) {r j : ℕ} (hr : 2 ≤ r) (hj : 1 ≤ j) :
    (largestMultipleCountPartitions n r j).card = (smallestRepeatingPartitions n r j).card ∧
      (smallestRepeatingPartitions n r j).card = (partsGtMaexChainPartitions n r j).card :=
  ⟨congrFun (eq_of_tsum_pow_eq
      (fun hq ↦ summable_norm_card_largestMultipleCountPartitions_mul_pow hq r j)
      (fun hq ↦ summable_norm_card_smallestRepeatingPartitions_mul_pow hq r j)
      (fun hq ↦ (tsum_bem2_eq hq hr hj).1)) n,
   congrFun (eq_of_tsum_pow_eq
      (fun hq ↦ summable_norm_card_smallestRepeatingPartitions_mul_pow hq r j)
      (fun hq ↦ summable_norm_card_partsGtMaexChainPartitions_mul_pow hq r j)
      (fun hq ↦ (tsum_bem2_eq hq hr hj).2)) n⟩

end Papers.arxiv_2312_02620
