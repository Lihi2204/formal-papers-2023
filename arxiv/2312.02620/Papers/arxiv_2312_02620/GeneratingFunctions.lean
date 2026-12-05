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

public import PaperLib.Analysis.MacdonaldPolynomialsAt.QPochhammer
public import PaperLib.Analysis.QCalculus.QBinomial
public import PaperLib.Combinatorics.Enumerative.PartitionStats

import PaperLib.Combinatorics.Enumerative.WeightedPartitionAnalytic
import Mathlib.Combinatorics.Enumerative.Partition.Glaisher

/-!
# Analytic $q$-Pochhammer Identities and Partition Generating Functions

Complex-analytic $q$-Pochhammer product identities, Cauchy power-series convolution lemmas, and
core partition generating functions on the open unit disk $\lVert q \rVert < 1$ supporting
`main.tex` (`arXiv:2312.02620`, *On the combinatorics of $r$-chain
minimal and maximal excludants*, Bhoria--Eyyunni--Li).

## Main declarations

All declarations live in the `Papers.arxiv_2312_02620` namespace:

* Telescoping $q$-Pochhammer identities and $q$-binomial theorem (`‖q‖ < 1`):
  `sum_range_pow_succ_mul_qPochhammer`, `summable_norm_pow_succ_mul_qPochhammer`,
  `summable_pow_succ_mul_qPochhammer`, `hasSum_pow_succ_mul_qPochhammer`,
  `tsum_pow_succ_mul_qPochhammer`, `hasSum_qBinomial`, `tsum_qBinomial`.
* Cauchy product of absolutely convergent power series:
  `hasSum_cauchy_antidiagonal`, `hasSum_natCast_cauchy_antidiagonal`.
* Core partition generating functions (`‖q‖ < 1`):
  `summable_norm_card_partition_mul_pow`, `summable_card_partition_mul_pow`,
  `hasSum_card_partition_mul_pow`, `tsum_card_partition_mul_pow`,
  `summable_norm_card_largestPart_le_mul_pow`, `summable_card_largestPart_le_mul_pow`,
  `hasSum_card_largestPart_le_mul_pow`, `tsum_card_largestPart_le_mul_pow`,
  `summable_norm_card_forall_gt_mul_pow`, `summable_card_forall_gt_mul_pow`,
  `hasSum_card_forall_gt_mul_pow`, `tsum_card_forall_gt_mul_pow`,
  `summable_norm_card_countRestricted_mul_pow`, `summable_card_countRestricted_mul_pow`,
  `hasSum_card_countRestricted_mul_pow`, `tsum_card_countRestricted_mul_pow`.

## Source correspondence

* `main.tex` (`arXiv:2312.02620`):
  - Section 1 (, $q$-Pochhammer generating functions):
    `tsum_card_partition_mul_pow`, `tsum_card_countRestricted_mul_pow`.
  - Section 2 (, , ,
    lines 274--276):
    `hasSum_qBinomial`, `tsum_qBinomial`, `hasSum_cauchy_antidiagonal`,
    `hasSum_natCast_cauchy_antidiagonal`, `hasSum_card_largestPart_le_mul_pow`,
    `hasSum_card_forall_gt_mul_pow`.
  - Section 4:
    `sum_range_pow_succ_mul_qPochhammer`, `hasSum_pow_succ_mul_qPochhammer`,
    `tsum_pow_succ_mul_qPochhammer`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2312_02620

open Filter Nat.Partition
open scoped BigOperators Topology

/-! ### Nonvanishing Helpers and $q$-Pochhammer Telescoping Identities (`‖q‖ < 1`) -/

private lemma norm_pow_lt_one_of_pos {q : ℂ} (hq : ‖q‖ < 1) {m : ℕ} (hm : 0 < m) : ‖q ^ m‖ < 1 := by
  rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq hm.ne'

private lemma qPochhammerInf_pow_ne_zero {q : ℂ} (hq : ‖q‖ < 1) {m s : ℕ} (hm : 0 < m)
    (hs : 0 < s) : TauCeti.qPochhammerInf (q ^ m) (q ^ s) ≠ 0 :=
  TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one
    (norm_pow_lt_one_of_pos hq hs) (norm_pow_lt_one_of_pos hq hm)

private lemma qPochhammer_self_ne_zero {q : ℂ} (hq : ‖q‖ < 1) (k : ℕ) :
    TauCeti.qPochhammer q q k ≠ 0 := by
  have h := TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hq
  rw [TauCeti.qPochhammerInf_eq_qPochhammer_mul hq q k] at h
  exact left_ne_zero_of_mul h

private lemma one_sub_pow_ne_zero {q : ℂ} (hq : ‖q‖ < 1) {k : ℕ} (hk : 0 < k) :
    (1 : ℂ) - q ^ k ≠ 0 := by
  have h : ‖q ^ k‖ < 1 := norm_pow_lt_one_of_pos hq hk
  exact sub_ne_zero.mpr fun heq ↦ by rw [← heq, norm_one] at h; exact h.false

/-- Finite telescoping identity $\sum_{n = 0}^{N - 1} x^{n + 1} (x; x)_n = 1 - (x; x)_N$. -/
theorem sum_range_pow_succ_mul_qPochhammer (x : ℂ) (N : ℕ) :
    (∑ n ∈ Finset.range N, x ^ (n + 1) * TauCeti.qPochhammer x x n) =
      1 - TauCeti.qPochhammer x x N := by
  induction N with
  | zero => simp
  | succ N ih => rw [Finset.sum_range_succ, ih, TauCeti.qPochhammer_succ]; ring

/-- Absolute summability of $\sum_{n = 0}^\infty x^{n + 1} (x; x)_n$ on $\lVert x \rVert < 1$. -/
theorem summable_norm_pow_succ_mul_qPochhammer {x : ℂ} (hx : ‖x‖ < 1) :
    Summable (fun n : ℕ ↦ ‖x ^ (n + 1) * TauCeti.qPochhammer x x n‖) := by
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
    ((summable_geometric_of_lt_one (norm_nonneg x) hx).mul_left (‖x‖ * Real.exp (‖x‖ / (1 - ‖x‖))))
  rw [norm_mul, norm_pow, pow_succ']
  calc ‖x‖ * ‖x‖ ^ n * ‖TauCeti.qPochhammer x x n‖
      ≤ ‖x‖ * ‖x‖ ^ n * Real.exp (‖x‖ / (1 - ‖x‖)) :=
        mul_le_mul_of_nonneg_left (QCalculus.norm_qPochhammer_le_exp x hx n) (by positivity)
    _ = (‖x‖ * Real.exp (‖x‖ / (1 - ‖x‖))) * ‖x‖ ^ n := by ring

/-- Summability of $\sum_{n = 0}^\infty x^{n + 1} (x; x)_n$ on $\lVert x \rVert < 1$. -/
theorem summable_pow_succ_mul_qPochhammer {x : ℂ} (hx : ‖x‖ < 1) :
    Summable (fun n : ℕ ↦ x ^ (n + 1) * TauCeti.qPochhammer x x n) :=
  (summable_norm_pow_succ_mul_qPochhammer hx).of_norm

/-- Telescoping series $\sum_{n = 0}^\infty x^{n + 1} (x; x)_n = 1 - (x; x)_\infty$ (`HasSum`). -/
theorem hasSum_pow_succ_mul_qPochhammer {x : ℂ} (hx : ‖x‖ < 1) :
    HasSum (fun n : ℕ ↦ x ^ (n + 1) * TauCeti.qPochhammer x x n)
      (1 - TauCeti.qPochhammerInf x x) := by
  rw [hasSum_iff_tendsto_nat_of_summable_norm (summable_norm_pow_succ_mul_qPochhammer hx)]
  simp_rw [sum_range_pow_succ_mul_qPochhammer]
  exact tendsto_const_nhds.sub (TauCeti.tendsto_qPochhammer hx x)

/-- Telescoping series $\sum_{n = 0}^\infty x^{n + 1} (x; x)_n = 1 - (x; x)_\infty$ (`tsum`). -/
theorem tsum_pow_succ_mul_qPochhammer {x : ℂ} (hx : ‖x‖ < 1) :
    (∑' n : ℕ, x ^ (n + 1) * TauCeti.qPochhammer x x n) = 1 - TauCeti.qPochhammerInf x x :=
  (hasSum_pow_succ_mul_qPochhammer hx).tsum_eq

/-- The $q$-binomial theorem (, `HasSum` form): for $\lVert q \rVert < 1$,
$\lVert z \rVert < 1$, and any $a \in \mathbb{C}$,
$\sum_{n = 0}^\infty \frac{(a; q)_n}{(q; q)_n} z^n = \frac{(a z; q)_\infty}{(z; q)_\infty}$. -/
theorem hasSum_qBinomial (a : ℂ) {q z : ℂ} (hq : ‖q‖ < 1) (hz : ‖z‖ < 1) :
    HasSum (fun n : ℕ ↦ TauCeti.qPochhammer a q n / TauCeti.qPochhammer q q n * z ^ n)
      (TauCeti.qPochhammerInf (a * z) q / TauCeti.qPochhammerInf z q) :=
  QCalculus.hasSum_qBinomial a hq hz

/-- The $q$-binomial theorem (, `tsum` form): for $\lVert q \rVert < 1$,
$\lVert z \rVert < 1$, and any $a \in \mathbb{C}$,
$\sum_{n = 0}^\infty \frac{(a; q)_n}{(q; q)_n} z^n = \frac{(a z; q)_\infty}{(z; q)_\infty}$. -/
theorem tsum_qBinomial (a : ℂ) {q z : ℂ} (hq : ‖q‖ < 1) (hz : ‖z‖ < 1) :
    (∑' n : ℕ, TauCeti.qPochhammer a q n / TauCeti.qPochhammer q q n * z ^ n) =
      TauCeti.qPochhammerInf (a * z) q / TauCeti.qPochhammerInf z q :=
  QCalculus.tsum_qBinomial a hq hz

/-! ### Cauchy Product of Absolutely Convergent Power Series -/

/-- Cauchy product (`HasSum` form) over `Finset.antidiagonal` for two absolutely convergent complex
power series $\sum_{n = 0}^\infty f(n) q^n = S_f$ and $\sum_{n = 0}^\infty g(n) q^n = S_g$. -/
theorem hasSum_cauchy_antidiagonal {f g : ℕ → ℂ} {Sf Sg q : ℂ}
    (hf : Summable fun n : ℕ ↦ ‖f n * q ^ n‖) (hg : Summable fun n : ℕ ↦ ‖g n * q ^ n‖)
    (hfS : HasSum (fun n : ℕ ↦ f n * q ^ n) Sf) (hgS : HasSum (fun n : ℕ ↦ g n * q ^ n) Sg) :
    HasSum (fun n : ℕ ↦ (∑ ab ∈ Finset.antidiagonal n, f ab.1 * g ab.2) * q ^ n) (Sf * Sg) := by
  have hsum := summable_sum_mul_antidiagonal_of_summable_mul (summable_mul_of_summable_norm hf hg)
  have heq : Sf * Sg =
      ∑' n : ℕ, ∑ ab ∈ Finset.antidiagonal n, (f ab.1 * q ^ ab.1) * (g ab.2 * q ^ ab.2) := by
    rw [← hfS.tsum_eq, ← hgS.tsum_eq]
    exact tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hf hg
  rw [heq]; refine hsum.hasSum.congr_fun fun n ↦ ?_
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun ab hab ↦ by rw [← Finset.mem_antidiagonal.mp hab, pow_add]; ring

/-- Natural-number-valued Cauchy product (`HasSum` form) over `Finset.antidiagonal` for two
absolutely convergent generating series with coefficients $f, g : \mathbb{N} \to \mathbb{N}$. -/
theorem hasSum_natCast_cauchy_antidiagonal {f g : ℕ → ℕ} {Sf Sg q : ℂ}
    (hf : Summable fun n : ℕ ↦ ‖(f n : ℂ) * q ^ n‖)
    (hg : Summable fun n : ℕ ↦ ‖(g n : ℂ) * q ^ n‖)
    (hfS : HasSum (fun n : ℕ ↦ (f n : ℂ) * q ^ n) Sf)
    (hgS : HasSum (fun n : ℕ ↦ (g n : ℂ) * q ^ n) Sg) :
    HasSum (fun n : ℕ ↦ ((∑ ab ∈ Finset.antidiagonal n, f ab.1 * g ab.2 : ℕ) : ℂ) * q ^ n)
      (Sf * Sg) :=
  (hasSum_cauchy_antidiagonal hf hg hfS hgS).congr_fun fun _ ↦ by push_cast; rfl

/-! ### Core Partition Generating Functions (`‖q‖ < 1`) -/

/-- Absolute summability of $\sum_{n = 0}^\infty p(n) q^n$ on $\lVert q \rVert < 1$. -/
theorem summable_norm_card_partition_mul_pow {q : ℂ} (hq : ‖q‖ < 1) :
    Summable (fun n : ℕ ↦ ‖(Fintype.card n.Partition : ℂ) * q ^ n‖) := by
  simpa only [Combinatorics.weightedPartitionCount_const_one] using
    Combinatorics.summable_norm_complex_weightedPartitionCount_mul_pow
      Combinatorics.hasPolyWeightGrowth_const_one hq

/-- Summability of $\sum_{n = 0}^\infty p(n) q^n$ on $\lVert q \rVert < 1$. -/
theorem summable_card_partition_mul_pow {q : ℂ} (hq : ‖q‖ < 1) :
    Summable (fun n : ℕ ↦ (Fintype.card n.Partition : ℂ) * q ^ n) :=
  (summable_norm_card_partition_mul_pow hq).of_norm

/-- Euler's partition generating function (`tsum` form): for $\lVert q \rVert < 1$,
$\sum_{n = 0}^\infty p(n) q^n = 1 / (q; q)_\infty$. -/
theorem tsum_card_partition_mul_pow {q : ℂ} (hq : ‖q‖ < 1) :
    (∑' n : ℕ, (Fintype.card n.Partition : ℂ) * q ^ n) = 1 / TauCeti.qPochhammerInf q q := by
  rw [Combinatorics.tsum_complex_card_partition_eq_tprod hq]
  have hm_inv : Multipliable (fun k : ℕ ↦ (1 - q ^ (k + 1))⁻¹) := by
    simpa only [pow_one] using Combinatorics.multipliable_complex_inv_one_sub_pow
      Combinatorics.hasPolyWeightGrowth_const_one hq
  have hm_pos : Multipliable (fun k : ℕ ↦ 1 - q ^ (k + 1)) := by
    simpa only [mul_one] using TauCeti.multipliable_one_sub_pow_mul hq (1 : ℂ)
  have htprod_eq : (∏' k : ℕ, (1 - q ^ (k + 1))) = TauCeti.qPochhammerInf q q := by
    simpa only [mul_one, TauCeti.qPochhammerInf_def] using
      TauCeti.tprod_one_sub_pow_mul_eq hq (1 : ℂ)
  refine eq_div_of_mul_eq (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hq) ?_
  rw [← htprod_eq, ← hm_inv.tprod_mul hm_pos]
  simp_rw [inv_mul_cancel₀ (one_sub_pow_ne_zero hq (Nat.succ_pos _)), tprod_one]

/-- Euler's partition generating function (`HasSum` form): for $\lVert q \rVert < 1$,
$\sum_{n = 0}^\infty p(n) q^n = 1 / (q; q)_\infty$. -/
theorem hasSum_card_partition_mul_pow {q : ℂ} (hq : ‖q‖ < 1) :
    HasSum (fun n : ℕ ↦ (Fintype.card n.Partition : ℂ) * q ^ n)
      (1 / TauCeti.qPochhammerInf q q) :=
  tsum_card_partition_mul_pow hq ▸ (summable_card_partition_mul_pow hq).hasSum

private lemma summable_norm_card_finset_partition_mul_pow {q : ℂ} (hq : ‖q‖ < 1)
    (s : ∀ n : ℕ, Finset n.Partition) : Summable (fun n : ℕ ↦ ‖((s n).card : ℂ) * q ^ n‖) := by
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
    (summable_norm_card_partition_mul_pow hq)
  simp only [norm_mul, Complex.norm_natCast]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_univ (s n))) (norm_nonneg _)

private lemma largestPart_le_iff_forall_le {n k : ℕ} (p : n.Partition) :
    p.largestPart ≤ k ↔ ∀ x ∈ p.parts, x ≤ k :=
  ⟨fun hk _ hx ↦ (le_largestPart_of_mem hx).trans hk, fun h ↦ by
    rcases Nat.eq_zero_or_pos n with rfl | hn <;> [simp; exact h _ (largestPart_mem_parts hn p)]⟩

private lemma card_filter_partition_eq_sum_antidiagonal {R P Q : ℕ → Prop}
    [DecidablePred R] [DecidablePred P] [DecidablePred Q]
    (hR : ∀ x : ℕ, 0 < x → (R x ↔ P x ∨ Q x)) (hdisj : ∀ x : ℕ, 0 < x → ¬ (P x ∧ Q x)) (n : ℕ) :
    (Finset.univ.filter fun p : n.Partition ↦ ∀ x ∈ p.parts, R x).card =
      ∑ ab ∈ Finset.antidiagonal n,
        (Finset.univ.filter fun p₁ : ab.1.Partition ↦ ∀ x ∈ p₁.parts, P x).card *
          (Finset.univ.filter fun p₂ : ab.2.Partition ↦ ∀ x ∈ p₂.parts, Q x).card := by
  let S := (Finset.antidiagonal n).sigma fun ab ↦
    (Finset.univ.filter fun p₁ : ab.1.Partition ↦ ∀ x ∈ p₁.parts, P x) ×ˢ
      (Finset.univ.filter fun p₂ : ab.2.Partition ↦ ∀ x ∈ p₂.parts, Q x)
  have hcard : S.card = ∑ ab ∈ Finset.antidiagonal n,
      (Finset.univ.filter fun p₁ : ab.1.Partition ↦ ∀ x ∈ p₁.parts, P x).card *
        (Finset.univ.filter fun p₂ : ab.2.Partition ↦ ∀ x ∈ p₂.parts, Q x).card := by
    rw [Finset.card_sigma]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.card_product _ _
  rw [← hcard]; symm
  refine Finset.card_bij
    (fun s hs ↦ ⟨s.2.1.parts + s.2.2.parts,
      fun hx ↦ (Multiset.mem_add.mp hx).elim s.2.1.parts_pos s.2.2.parts_pos,
      by rw [Multiset.sum_add, s.2.1.parts_sum, s.2.2.parts_sum,
           Finset.mem_antidiagonal.mp (Finset.mem_sigma.mp hs).1]⟩)
    (fun s hs ↦ ?_) (fun s₁ hs₁ s₂ hs₂ heq ↦ ?_) (fun p hp ↦ ?_)
  · have hprod := (Finset.mem_sigma.mp hs).2
    have hp₁ := (Finset.mem_filter.mp (Finset.mem_product.mp hprod).1).2
    have hp₂ := (Finset.mem_filter.mp (Finset.mem_product.mp hprod).2).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun x hx ↦ (Multiset.mem_add.mp hx).elim
      (fun hx₁ ↦ (hR x (s.2.1.parts_pos hx₁)).mpr (Or.inl (hp₁ x hx₁)))
      (fun hx₂ ↦ (hR x (s.2.2.parts_pos hx₂)).mpr (Or.inr (hp₂ x hx₂)))⟩
  · have hparts : s₁.2.1.parts + s₁.2.2.parts = s₂.2.1.parts + s₂.2.2.parts :=
      congrArg Nat.Partition.parts heq
    have hrec : ∀ s ∈ S, (s.2.1.parts + s.2.2.parts).filter P = s.2.1.parts ∧
        (s.2.1.parts + s.2.2.parts).filter Q = s.2.2.parts := fun s hs ↦ by
      have hprod := (Finset.mem_sigma.mp hs).2
      have hp₁ := (Finset.mem_filter.mp (Finset.mem_product.mp hprod).1).2
      have hp₂ := (Finset.mem_filter.mp (Finset.mem_product.mp hprod).2).2
      refine ⟨by rw [Multiset.filter_add, Multiset.filter_eq_self.mpr hp₁,
        Multiset.filter_eq_nil.mpr (fun x hx hP ↦ hdisj x (s.2.2.parts_pos hx) ⟨hP, hp₂ x hx⟩),
        add_zero], by rw [Multiset.filter_add,
          Multiset.filter_eq_nil.mpr (fun x hx hQ ↦ hdisj x (s.2.1.parts_pos hx) ⟨hp₁ x hx, hQ⟩),
          Multiset.filter_eq_self.mpr hp₂, zero_add]⟩
    have hp₁_eq : s₁.2.1.parts = s₂.2.1.parts := by rw [← (hrec s₁ hs₁).1, hparts, (hrec s₂ hs₂).1]
    have hp₂_eq : s₁.2.2.parts = s₂.2.2.parts := by rw [← (hrec s₁ hs₁).2, hparts, (hrec s₂ hs₂).2]
    have hab_eq : s₁.1 = s₂.1 := Prod.ext (by rw [← s₁.2.1.parts_sum, hp₁_eq, s₂.2.1.parts_sum])
      (by rw [← s₁.2.2.parts_sum, hp₂_eq, s₂.2.2.parts_sum])
    rcases s₁ with ⟨ab₁, p₁₁, p₁₂⟩; rcases s₂ with ⟨ab₂, p₂₁, p₂₂⟩; subst hab_eq
    simp only [Sigma.mk.injEq, heq_eq_eq, Prod.mk.injEq, true_and]
    exact ⟨Nat.Partition.ext hp₁_eq, Nat.Partition.ext hp₂_eq⟩
  · have hpR := (Finset.mem_filter.mp hp).2
    let m₁ := p.parts.filter P; let m₂ := p.parts.filter Q
    have hsum_parts : m₁ + m₂ = p.parts := by
      have hm₂ : m₂ = p.parts.filter (fun x ↦ ¬ P x) := Multiset.filter_congr fun x hx ↦ by
        have := (hR x (p.parts_pos hx)).mp (hpR x hx); have := hdisj x (p.parts_pos hx); tauto
      rw [hm₂]; exact Multiset.filter_add_not P p.parts
    refine ⟨⟨(m₁.sum, m₂.sum),
      (⟨m₁, fun hx ↦ p.parts_pos (Multiset.mem_of_mem_filter hx), rfl⟩,
       ⟨m₂, fun hx ↦ p.parts_pos (Multiset.mem_of_mem_filter hx), rfl⟩)⟩,
      Finset.mem_sigma.mpr ⟨by rw [Finset.mem_antidiagonal, ← Multiset.sum_add, hsum_parts,
        p.parts_sum], Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          fun _ hx ↦ (Multiset.mem_filter.mp hx).2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            fun _ hx ↦ (Multiset.mem_filter.mp hx).2⟩⟩⟩,
      Nat.Partition.ext hsum_parts⟩

private lemma hasSum_of_dvd_support {q S : ℂ} {m : ℕ} (hm : 0 < m) {c : ℕ → ℕ}
    (hc0 : ∀ b : ℕ, ¬ m ∣ b → c b = 0)
    (hcS : HasSum (fun j : ℕ ↦ (c (m * j) : ℂ) * (q ^ m) ^ j) S) :
    HasSum (fun b : ℕ ↦ (c b : ℂ) * q ^ b) S := by
  have hinj : Function.Injective (fun j : ℕ ↦ m * j) := mul_right_injective₀ hm.ne'
  have hsup : ∀ b : ℕ, b ∉ Set.range (fun j : ℕ ↦ m * j) → (c b : ℂ) * q ^ b = 0 := fun b hb ↦ by
    rw [hc0 b (fun ⟨j, hj⟩ ↦ hb ⟨j, hj.symm⟩), Nat.cast_zero, zero_mul]
  rw [← hinj.hasSum_iff hsup]; exact hcS.congr_fun fun _ ↦ by rw [Function.comp_apply, pow_mul]

private lemma card_filter_parts_dvd_of_not_dvd {m b : ℕ} (hndvd : ¬ m ∣ b) :
    (Finset.univ.filter fun p : b.Partition ↦ ∀ x ∈ p.parts, m ∣ x).card = 0 :=
  Finset.card_eq_zero.mpr <| Finset.filter_eq_empty_iff.mpr fun p _ hp ↦
    hndvd (p.parts_sum ▸ Multiset.dvd_sum hp)

private lemma card_filter_parts_eq_of_not_dvd {m b : ℕ} (hndvd : ¬ m ∣ b) :
    (Finset.univ.filter fun p : b.Partition ↦ ∀ x ∈ p.parts, x = m).card = 0 :=
  Finset.card_eq_zero.mpr <| Finset.filter_eq_empty_iff.mpr fun p _ hp ↦
    hndvd (p.parts_sum ▸ Multiset.dvd_sum fun x hx ↦ by rw [hp x hx])

private lemma card_filter_parts_eq_mul {m : ℕ} (hm : 0 < m) (j : ℕ) :
    (Finset.univ.filter fun p : (m * j).Partition ↦ ∀ x ∈ p.parts, x = m).card = 1 := by
  let p₀ : (m * j).Partition :=
    ⟨Multiset.replicate j m, fun hx ↦ (Multiset.mem_replicate.mp hx).2 ▸ hm,
      by rw [Multiset.sum_replicate, smul_eq_mul, mul_comm]⟩
  suffices (Finset.univ.filter fun p : (m * j).Partition ↦ ∀ x ∈ p.parts, x = m) = {p₀} by
    rw [this, Finset.card_singleton]
  refine Finset.eq_singleton_iff_unique_mem.mpr
    ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun _ hx ↦ (Multiset.mem_replicate.mp hx).2⟩,
      fun p hp ↦ ?_⟩
  have hrep := Multiset.eq_replicate_card.mpr (Finset.mem_filter.mp hp).2
  have hs := congrArg Multiset.sum hrep
  rw [p.parts_sum, Multiset.sum_replicate, smul_eq_mul, mul_comm p.parts.card m] at hs
  have hc : p.parts.card = j := Nat.eq_of_mul_eq_mul_left hm hs.symm
  exact Nat.Partition.ext (by rw [hrep, hc])

/-- Absolute summability of the series for partitions with largest part $\le k$ on
$\lVert q \rVert < 1$. -/
theorem summable_norm_card_largestPart_le_mul_pow {q : ℂ} (hq : ‖q‖ < 1) (k : ℕ) :
    Summable (fun n : ℕ ↦
      ‖((Finset.univ.filter fun p : n.Partition ↦ p.largestPart ≤ k).card : ℂ) * q ^ n‖) :=
  summable_norm_card_finset_partition_mul_pow hq _

/-- Summability of the series for partitions with largest part $\le k$ on $\lVert q \rVert < 1$. -/
theorem summable_card_largestPart_le_mul_pow {q : ℂ} (hq : ‖q‖ < 1) (k : ℕ) :
    Summable (fun n : ℕ ↦
      ((Finset.univ.filter fun p : n.Partition ↦ p.largestPart ≤ k).card : ℂ) * q ^ n) :=
  (summable_norm_card_largestPart_le_mul_pow hq k).of_norm

/-- Generating function (`HasSum` form) for partitions with largest part $\le k$ on
$\lVert q \rVert < 1$: $\sum_{n = 0}^\infty |\{\lambda \vdash n : \ell(\lambda) \le k\}| q^n =
1 / (q; q)_k$. -/
theorem hasSum_card_largestPart_le_mul_pow {q : ℂ} (hq : ‖q‖ < 1) (k : ℕ) :
    HasSum (fun n : ℕ ↦
      ((Finset.univ.filter fun p : n.Partition ↦ p.largestPart ≤ k).card : ℂ) * q ^ n)
      (1 / TauCeti.qPochhammer q q k) := by
  induction k with
  | zero =>
    rw [TauCeti.qPochhammer_zero, div_one]
    refine (hasSum_ite_eq 0 (1 : ℂ)).congr_fun fun n ↦ ?_
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · rw [ite_eq_right hn.ne', Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr
        fun _ _ hp ↦ hn.ne' (largestPart_eq_zero_iff.mp (Nat.le_zero.mp hp))), Nat.cast_zero,
        zero_mul]
  | succ k ih =>
    have hsingle : HasSum (fun b : ℕ ↦
        ((Finset.univ.filter fun p : b.Partition ↦ ∀ x ∈ p.parts, x = k + 1).card : ℂ) * q ^ b)
        (1 - q ^ (k + 1))⁻¹ := by
      refine hasSum_of_dvd_support (Nat.succ_pos k)
        (fun _ hb ↦ card_filter_parts_eq_of_not_dvd hb) ?_
      have hgeom : HasSum (fun j : ℕ ↦ (q ^ (k + 1)) ^ j) (1 - q ^ (k + 1))⁻¹ := by
        simpa only [Ring.inverse_eq_inv'] using
          hasSum_geometric_of_norm_lt_one (norm_pow_lt_one_of_pos hq (Nat.succ_pos k))
      exact hgeom.congr_fun fun j ↦ by rw [card_filter_parts_eq_mul (Nat.succ_pos k) j]; simp
    have hcauchy := hasSum_natCast_cauchy_antidiagonal
      (summable_norm_card_largestPart_le_mul_pow hq k)
      (summable_norm_card_finset_partition_mul_pow hq _) ih hsingle
    rw [show 1 / TauCeti.qPochhammer q q k * (1 - q ^ (k + 1))⁻¹ =
        1 / TauCeti.qPochhammer q q (k + 1) by
      rw [TauCeti.qPochhammer_succ, ← pow_succ' q k, one_div, one_div, ← mul_inv]] at hcauchy
    refine hcauchy.congr_fun fun n ↦ ?_
    congr 2; simp_rw [largestPart_le_iff_forall_le]
    exact card_filter_partition_eq_sum_antidiagonal
      (R := fun x ↦ x ≤ k + 1) (P := fun x ↦ x ≤ k) (Q := fun x ↦ x = k + 1)
      (fun _ _ ↦ by omega) (fun _ _ ↦ by omega) n

/-- Generating function (`tsum` form) for partitions with largest part $\le k$ on
$\lVert q \rVert < 1$. -/
theorem tsum_card_largestPart_le_mul_pow {q : ℂ} (hq : ‖q‖ < 1) (k : ℕ) :
    (∑' n : ℕ, ((Finset.univ.filter fun p : n.Partition ↦ p.largestPart ≤ k).card : ℂ) * q ^ n) =
      1 / TauCeti.qPochhammer q q k :=
  (hasSum_card_largestPart_le_mul_pow hq k).tsum_eq

/-- Absolute summability of the series for partitions into parts $> k$ on $\lVert q \rVert < 1$. -/
theorem summable_norm_card_forall_gt_mul_pow {q : ℂ} (hq : ‖q‖ < 1) (k : ℕ) :
    Summable (fun n : ℕ ↦
      ‖((Finset.univ.filter fun p : n.Partition ↦ ∀ x ∈ p.parts, k < x).card : ℂ) * q ^ n‖) :=
  summable_norm_card_finset_partition_mul_pow hq _

/-- Summability of the series for partitions into parts $> k$ on $\lVert q \rVert < 1$. -/
theorem summable_card_forall_gt_mul_pow {q : ℂ} (hq : ‖q‖ < 1) (k : ℕ) :
    Summable (fun n : ℕ ↦
      ((Finset.univ.filter fun p : n.Partition ↦ ∀ x ∈ p.parts, k < x).card : ℂ) * q ^ n) :=
  (summable_norm_card_forall_gt_mul_pow hq k).of_norm

/-- Generating function (`HasSum` form) for partitions into parts $> k$ on $\lVert q \rVert < 1$:
$\sum_{n = 0}^\infty |\{\lambda \vdash n : \forall x \in \lambda,\, x > k\}| q^n =
(q; q)_k / (q; q)_\infty$. -/
theorem hasSum_card_forall_gt_mul_pow {q : ℂ} (hq : ‖q‖ < 1) (k : ℕ) :
    HasSum (fun n : ℕ ↦
      ((Finset.univ.filter fun p : n.Partition ↦ ∀ x ∈ p.parts, k < x).card : ℂ) * q ^ n)
      (TauCeti.qPochhammer q q k / TauCeti.qPochhammerInf q q) := by
  have hs := summable_card_forall_gt_mul_pow hq k
  set S := ∑' n : ℕ,
    ((Finset.univ.filter fun p : n.Partition ↦ ∀ x ∈ p.parts, k < x).card : ℂ) * q ^ n
  have hcauchy := hasSum_natCast_cauchy_antidiagonal
    (summable_norm_card_largestPart_le_mul_pow hq k) (summable_norm_card_forall_gt_mul_pow hq k)
    (hasSum_card_largestPart_le_mul_pow hq k) hs.hasSum
  have htot : HasSum (fun n : ℕ ↦ (Fintype.card n.Partition : ℂ) * q ^ n)
      (1 / TauCeti.qPochhammer q q k * S) := by
    refine hcauchy.congr_fun fun n ↦ ?_
    congr 2; simp_rw [largestPart_le_iff_forall_le]
    have hsplit := card_filter_partition_eq_sum_antidiagonal (R := fun _ ↦ True)
      (P := fun x ↦ x ≤ k) (Q := fun x ↦ k < x)
      (fun x _ ↦ ⟨fun _ ↦ le_or_gt x k, fun _ ↦ trivial⟩) (fun _ _ ↦ by omega) n
    simpa only [implies_true, Finset.filter_true_of_mem, Finset.card_univ] using hsplit
  have heq := htot.unique (hasSum_card_partition_mul_pow hq)
  rw [one_div_mul_eq_div, div_eq_iff (qPochhammer_self_ne_zero hq k), one_div_mul_eq_div] at heq
  exact heq ▸ hs.hasSum

/-- Generating function (`tsum` form) for partitions into parts $> k$ on $\lVert q \rVert < 1$. -/
theorem tsum_card_forall_gt_mul_pow {q : ℂ} (hq : ‖q‖ < 1) (k : ℕ) :
    (∑' n : ℕ, ((Finset.univ.filter fun p : n.Partition ↦ ∀ x ∈ p.parts, k < x).card : ℂ) * q ^ n) =
      TauCeti.qPochhammer q q k / TauCeti.qPochhammerInf q q :=
  (hasSum_card_forall_gt_mul_pow hq k).tsum_eq

private lemma card_filter_parts_dvd_mul {m : ℕ} (hm : 0 < m) (c : ℕ) :
    (Finset.univ.filter fun p : (m * c).Partition ↦ ∀ x ∈ p.parts, m ∣ x).card =
      Fintype.card c.Partition := by
  rw [← Finset.card_univ]; symm
  refine Finset.card_bij
    (fun p _ ↦ ⟨p.parts.map (m * ·), fun hy ↦ by
        obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.mp hy; exact Nat.mul_pos hm (p.parts_pos hx),
      by rw [Multiset.sum_map_mul_left, Multiset.map_id', p.parts_sum]⟩)
    (fun _ _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun _ hy ↦ by
      obtain ⟨x, _, rfl⟩ := Multiset.mem_map.mp hy; exact dvd_mul_right m x⟩)
    (fun _ _ _ _ heq ↦ Nat.Partition.ext <|
      Multiset.map_injective (mul_right_injective₀ hm.ne') (congrArg Nat.Partition.parts heq))
    (fun q hq ↦ ?_)
  have hqdvd := (Finset.mem_filter.mp hq).2; let s := q.parts.map (· / m)
  have hmap : s.map (m * ·) = q.parts := by
    rw [Multiset.map_map]; conv_rhs => rw [← Multiset.map_id' q.parts]
    exact Multiset.map_congr rfl fun y hy ↦ Nat.mul_div_cancel' (hqdvd y hy)
  have hs_pos : ∀ {x}, x ∈ s → 0 < x := fun hx ↦ by
    obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.mp hx
    exact Nat.div_pos (Nat.le_of_dvd (q.parts_pos hy) (hqdvd y hy)) hm
  have hsum := congrArg Multiset.sum hmap
  rw [Multiset.sum_map_mul_left, Multiset.map_id', q.parts_sum] at hsum
  exact ⟨⟨s, hs_pos, Nat.eq_of_mul_eq_mul_left hm hsum⟩, Finset.mem_univ _,
    Nat.Partition.ext hmap⟩

/-- Absolute summability of the series for `countRestricted n m` on $\lVert q \rVert < 1$. -/
theorem summable_norm_card_countRestricted_mul_pow {q : ℂ} (hq : ‖q‖ < 1) (m : ℕ) :
    Summable (fun n : ℕ ↦ ‖((countRestricted n m).card : ℂ) * q ^ n‖) :=
  summable_norm_card_finset_partition_mul_pow hq fun n ↦ countRestricted n m

/-- Summability of the series for `countRestricted n m` on $\lVert q \rVert < 1$. -/
theorem summable_card_countRestricted_mul_pow {q : ℂ} (hq : ‖q‖ < 1) (m : ℕ) :
    Summable (fun n : ℕ ↦ ((countRestricted n m).card : ℂ) * q ^ n) :=
  (summable_norm_card_countRestricted_mul_pow hq m).of_norm

/-- Generating function (`HasSum` form) for $m$-strict partitions `countRestricted n m` ($m > 0$) on
$\lVert q \rVert < 1$: $\sum_{n = 0}^\infty |\mathcal{D}_m(n)| q^n =
(q^m; q^m)_\infty / (q; q)_\infty$. -/
theorem hasSum_card_countRestricted_mul_pow {q : ℂ} (hq : ‖q‖ < 1) {m : ℕ} (hm : 0 < m) :
    HasSum (fun n : ℕ ↦ ((countRestricted n m).card : ℂ) * q ^ n)
      (TauCeti.qPochhammerInf (q ^ m) (q ^ m) / TauCeti.qPochhammerInf q q) := by
  have hs := summable_card_countRestricted_mul_pow hq m
  set S := ∑' n : ℕ, ((countRestricted n m).card : ℂ) * q ^ n
  have hdvd : HasSum (fun b : ℕ ↦
      ((Finset.univ.filter fun p : b.Partition ↦ ∀ x ∈ p.parts, m ∣ x).card : ℂ) * q ^ b)
      (1 / TauCeti.qPochhammerInf (q ^ m) (q ^ m)) :=
    hasSum_of_dvd_support hm (fun _ hb ↦ card_filter_parts_dvd_of_not_dvd hb) <|
      (hasSum_card_partition_mul_pow (norm_pow_lt_one_of_pos hq hm)).congr_fun fun c ↦ by
        rw [card_filter_parts_dvd_mul hm c]
  have hcauchy := hasSum_natCast_cauchy_antidiagonal
    (summable_norm_card_countRestricted_mul_pow hq m)
    (summable_norm_card_finset_partition_mul_pow hq _) hs.hasSum hdvd
  have htot : HasSum (fun n : ℕ ↦ (Fintype.card n.Partition : ℂ) * q ^ n)
      (S * (1 / TauCeti.qPochhammerInf (q ^ m) (q ^ m))) := by
    refine hcauchy.congr_fun fun n ↦ ?_
    congr 2
    have hsplit := card_filter_partition_eq_sum_antidiagonal (R := fun _ ↦ True)
      (P := (¬ m ∣ ·)) (Q := (m ∣ ·))
      (fun x _ ↦ ⟨fun _ ↦ (em (m ∣ x)).symm, fun _ ↦ trivial⟩) (fun _ _ h ↦ h.1 h.2) n
    simp only [implies_true, Finset.filter_true_of_mem, Finset.card_univ] at hsplit; rw [hsplit]
    exact Finset.sum_congr rfl fun ab _ ↦ by
      rw [← restricted, card_restricted_eq_card_countRestricted ab.1 hm]
  have heq := htot.unique (hasSum_card_partition_mul_pow hq)
  rw [mul_one_div, div_eq_iff (qPochhammerInf_pow_ne_zero hq hm hm), one_div_mul_eq_div] at heq
  exact heq ▸ hs.hasSum

/-- Generating function (`tsum` form) for $m$-strict partitions `countRestricted n m` ($m > 0$) on
$\lVert q \rVert < 1$. -/
theorem tsum_card_countRestricted_mul_pow {q : ℂ} (hq : ‖q‖ < 1) {m : ℕ} (hm : 0 < m) :
    (∑' n : ℕ, ((countRestricted n m).card : ℂ) * q ^ n) =
      TauCeti.qPochhammerInf (q ^ m) (q ^ m) / TauCeti.qPochhammerInf q q :=
  (hasSum_card_countRestricted_mul_pow hq hm).tsum_eq

end Papers.arxiv_2312_02620
