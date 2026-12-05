module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Helen W.J. Zhang, Ying Zhong, "Asymptotics
   for k-crank of k-colored partitions", arXiv:2304.06316, https://arxiv.org/abs/2304.06316,
   DOI: https://doi.org/10.1016/j.jmaa.2025.129447. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2304_06316.GeneratingSeries
public import PaperLib.Combinatorics.Enumerative.WeightedPartitionAnalytic
public import PaperLib.NumberTheory.QSeries.ThetaAsymptotics
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Analytic Generating Series, Cauchy Integrals, and Orthogonality for $k$-Cranks

This module develops the analytic unit-disk generating series, Cauchy circle integral formulas,
root-of-unity orthogonality relations, cosine-difference decomposition, and the exact $k = c = 3$
evaluation for $M_k(a, c; n)$ (`main.tex`, `arXiv:2304.06316v1`)
under standard Lean axioms:

1. **Analytic Generating Series and Cauchy Circle Integrals**:
   - `Papers.«arxiv-2304.06316».summable_norm_coloredPartitionCount_mul_pow`,
     `Papers.«arxiv-2304.06316».hasSum_coloredPartitionCount_mul_pow`,
     `Papers.«arxiv-2304.06316».hasSum_kCrankGenSeries`,
     `Papers.«arxiv-2304.06316».hasSum_kCrankRootCoeff_mul_pow`,
     `Papers.«arxiv-2304.06316».norm_qPochhammerInf_inv_pow_sub_one_le`,
     `Papers.«arxiv-2304.06316».coloredPartitionCount_eq_integral`,
     `Papers.«arxiv-2304.06316».kCrankRootCoeff_eq_integral_of_pos`, and
     `Papers.«arxiv-2304.06316».kCrankRootCoeff_eq_integral`.
2. **Root-of-Unity Orthogonality, Cosine Differences, and $k = c = 3$ Exact Formula**:
   - `Papers.«arxiv-2304.06316».kCrankModCount_eq_sum_kCrankRootCoeff`,
     `Papers.«arxiv-2304.06316».hasSum_kCrankModCount_mul_pow`,
     `Papers.«arxiv-2304.06316».rhoCoeff`, `Papers.«arxiv-2304.06316».rhoCoeff_def`,
     `Papers.«arxiv-2304.06316».abs_rhoCoeff_le_two`,
     `Papers.«arxiv-2304.06316».rhoCoeff_one_pos`,
     `Papers.«arxiv-2304.06316».kCrankModCount_sub_eq_sum_cos`,
     `Papers.«arxiv-2304.06316».hasSum_kCrankModCount_sub_mul_pow`,
     `Papers.«arxiv-2304.06316».kCrankRootCoeff_three_one_third`,
     `Papers.«arxiv-2304.06316».kCrankRootCoeff_three_two_third`, and
     `Papers.«arxiv-2304.06316».kCrankModCount_three_three`.

## Main declarations

- `Papers.«arxiv-2304.06316».summable_norm_coloredPartitionCount_mul_pow`
- `Papers.«arxiv-2304.06316».hasSum_coloredPartitionCount_mul_pow`
- `Papers.«arxiv-2304.06316».norm_qPochhammerInf_inv_pow_sub_one_le`
- `Papers.«arxiv-2304.06316».hasSum_kCrankGenSeries`
- `Papers.«arxiv-2304.06316».hasSum_kCrankRootCoeff_mul_pow`
- `Papers.«arxiv-2304.06316».coloredPartitionCount_eq_integral`
- `Papers.«arxiv-2304.06316».kCrankRootCoeff_eq_integral_of_pos`
- `Papers.«arxiv-2304.06316».kCrankRootCoeff_eq_integral`
- `Papers.«arxiv-2304.06316».kCrankModCount_eq_sum_kCrankRootCoeff`
- `Papers.«arxiv-2304.06316».hasSum_kCrankModCount_mul_pow`
- `Papers.«arxiv-2304.06316».rhoCoeff`, `Papers.«arxiv-2304.06316».rhoCoeff_def`
- `Papers.«arxiv-2304.06316».abs_rhoCoeff_le_two`, `Papers.«arxiv-2304.06316».rhoCoeff_one_pos`
- `Papers.«arxiv-2304.06316».kCrankModCount_sub_eq_sum_cos`
- `Papers.«arxiv-2304.06316».hasSum_kCrankModCount_sub_mul_pow`
- `Papers.«arxiv-2304.06316».kCrankRootCoeff_three_one_third`
- `Papers.«arxiv-2304.06316».kCrankRootCoeff_three_two_third`
- `Papers.«arxiv-2304.06316».kCrankModCount_three_three`

## Source correspondence

- `main.tex` (`arXiv:2304.06316v1`):
  - `\eqref{eq-ck}` (`L169–171`): `hasSum_kCrankGenSeries`, `hasSum_coloredPartitionCount_mul_pow`.
  - Cauchy circle integral (`L513`, `L531`): `hasSum_kCrankRootCoeff_mul_pow`,
    `kCrankRootCoeff_eq_integral`.
  - `\eqref{M}` (`L772`): `kCrankModCount_eq_sum_kCrankRootCoeff`,
    `hasSum_kCrankModCount_mul_pow`.
  - Cosine difference (`L813–816`, `L857`, `L881`): `rhoCoeff`, `abs_rhoCoeff_le_two`,
    `rhoCoeff_one_pos`, `kCrankModCount_sub_eq_sum_cos`, `hasSum_kCrankModCount_sub_mul_pow`.
  - Cube-root specialization (`k = c = 3`): `kCrankRootCoeff_three_one_third`,
    `kCrankRootCoeff_three_two_third`, `kCrankModCount_three_three`.

-/

public section

namespace Papers.arxiv_2304_06316

open Combinatorics Complex Filter Finset
open scoped BigOperators LaurentPolynomial PowerSeries PowerSeries.WithPiTopology Real Topology

/-! ### 1. Analytic Generating Series and Cauchy Circle Integral -/

/-- Absolute summability of $\sum_{n = 0}^\infty p_k(n) q^n$ on $\|q\| < 1$. -/
theorem summable_norm_coloredPartitionCount_mul_pow (k : ℕ) {q : ℂ} (hq : ‖q‖ < 1) :
    Summable (fun n : ℕ ↦ ‖(coloredPartitionCount k n : ℂ) * q ^ n‖) := by
  simp_rw [coloredPartitionCount_eq_weightedPartitionCount]
  exact summable_norm_complex_weightedPartitionCount_mul_pow (hasPolyWeightGrowth_const k) hq

/-- Analytic Euler product identity $\sum_{n = 0}^\infty p_k(n) q^n = (q; q)_\infty^{-k}$ on
$\|q\| < 1$. -/
theorem hasSum_coloredPartitionCount_mul_pow (k : ℕ) {q : ℂ} (hq : ‖q‖ < 1) :
    HasSum (fun n : ℕ ↦ (coloredPartitionCount k n : ℂ) * q ^ n)
      ((TauCeti.qPochhammerInf q q)⁻¹ ^ k) := by
  induction k with
  | zero =>
    simp only [coloredPartitionCount_zero_left, pow_zero]
    refine (hasSum_ite_eq 0 (1 : ℂ)).congr_fun fun n ↦ ?_
    split_ifs with hn <;> simp [hn]
  | succ k ih =>
    have h1 : HasSum (fun n : ℕ ↦ (coloredPartitionCount 1 n : ℂ) * q ^ n)
        (TauCeti.qPochhammerInf q q)⁻¹ := by
      simp_rw [coloredPartitionCount_eq_weightedPartitionCount]
      have hs := hasSum_complex_weightedPartitionCount_mul_pow_tprod
        (hasPolyWeightGrowth_const 1) hq
      have hprod : (∏' m : ℕ, ((1 - q ^ (m + 1)) ^ 1)⁻¹) = (TauCeti.qPochhammerInf q q)⁻¹ := by
        have hp1 := hasProd_complex_weightedPartitionCount (hasPolyWeightGrowth_const 1) hq
        have hp2 : HasProd (fun m : ℕ ↦ 1 - q ^ (m + 1)) (TauCeti.qPochhammerInf q q) := by
          rw [QSeries.qPochhammerInf_self_eq_tprod hq]
          have hm : Multipliable (fun m : ℕ ↦ 1 - q ^ (m + 1)) := by
            simpa only [mul_one] using TauCeti.multipliable_one_sub_pow_mul hq (1 : ℂ)
          exact hm.hasProd
        have hmul := hp1.tprod_eq ▸ hp1.mul hp2
        have h1_fn : (fun m : ℕ ↦ ((1 - q ^ (m + 1)) ^ 1)⁻¹ * (1 - q ^ (m + 1))) =
            fun _ ↦ (1 : ℂ) := by
          ext m
          have hlt : ‖q ^ (m + 1)‖ < 1 := by
            rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (Nat.succ_ne_zero m)
          have hne : 1 - q ^ (m + 1) ≠ 0 := fun h0 ↦ by
            have := sub_eq_zero.mp h0; rw [← this, norm_one] at hlt; exact lt_irrefl 1 hlt
          rw [pow_one, inv_mul_cancel₀ hne]
        rw [h1_fn] at hmul
        exact eq_inv_of_mul_eq_one_left (hmul.unique hasProd_one)
      rwa [hprod] at hs
    have hsum_add : Summable (fun n : ℕ ↦ (coloredPartitionCount (k + 1) n : ℂ) * q ^ n) :=
      (summable_norm_coloredPartitionCount_mul_pow (k + 1) hq).of_norm
    rw [pow_succ, ← ih.tsum_eq, ← h1.tsum_eq,
      tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm
        (summable_norm_coloredPartitionCount_mul_pow k hq)
        (summable_norm_coloredPartitionCount_mul_pow 1 hq)]
    have hcongr : ∀ n : ℕ,
        (∑ kl ∈ Finset.antidiagonal n,
          ((coloredPartitionCount k kl.1 : ℂ) * q ^ kl.1) *
            ((coloredPartitionCount 1 kl.2 : ℂ) * q ^ kl.2)) =
          (coloredPartitionCount (k + 1) n : ℂ) * q ^ n := fun n ↦ by
      have hadd := weightedPartitionCount_add (fun _ ↦ k) (fun _ ↦ 1) n
      simp only [← coloredPartitionCount_eq_weightedPartitionCount] at hadd
      rw [hadd, Nat.cast_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun kl hkl ↦ ?_
      rw [← Finset.mem_antidiagonal.mp hkl, pow_add, Nat.cast_mul]; ring
    simp_rw [hcongr]
    exact hsum_add.hasSum

/-- Norm bound on the $(q; q)_\infty^{-k} - 1$ remainder (`L982`): for $\|q\| < 1$,
$\|(q; q)_\infty^{-k} - 1\| \le \sum_{n = 0}^\infty p_k(n + 1) \|q\|^{n + 1}$. -/
theorem norm_qPochhammerInf_inv_pow_sub_one_le (k : ℕ) {q : ℂ} (hq : ‖q‖ < 1) :
    ‖(TauCeti.qPochhammerInf q q)⁻¹ ^ k - 1‖ ≤
      ∑' n : ℕ, (coloredPartitionCount k (n + 1) : ℝ) * ‖q‖ ^ (n + 1) := by
  have hs := hasSum_coloredPartitionCount_mul_pow k hq
  have hs_shift : HasSum (fun n : ℕ ↦ (coloredPartitionCount k (n + 1) : ℂ) * q ^ (n + 1))
      ((TauCeti.qPochhammerInf q q)⁻¹ ^ k - 1) := by
    have h0 := (hasSum_nat_add_iff' (f := fun n : ℕ ↦ (coloredPartitionCount k n : ℂ) * q ^ n)
      1).mpr hs
    simpa [Finset.sum_range_one] using h0
  have hnorm_sum :
      Summable (fun n : ℕ ↦ ‖(coloredPartitionCount k (n + 1) : ℂ) * q ^ (n + 1)‖) :=
    (summable_nat_add_iff 1).mpr (summable_norm_coloredPartitionCount_mul_pow k hq)
  rw [← hs_shift.tsum_eq]
  refine (norm_tsum_le_tsum_norm hnorm_sum).trans ?_
  exact le_of_eq (tsum_congr fun n ↦ by rw [norm_mul, norm_pow, Complex.norm_natCast])

private lemma hasSum_pentagonalSeries_complex {q : ℂ} (hq : ‖q‖ < 1) :
    HasSum (fun n : ℕ ↦ ((PowerSeries.pentagonalSeries ℤ).coeff n : ℂ) * q ^ n)
      (TauCeti.qPochhammerInf q q) ∧
    Summable (fun n : ℕ ↦ ‖((PowerSeries.pentagonalSeries ℤ).coeff n : ℂ) * q ^ n‖) := by
  have hnorm :
      Summable (fun n : ℕ ↦ ‖((PowerSeries.pentagonalSeries ℤ).coeff n : ℂ) * q ^ n‖) := by
    refine (summable_norm_coloredPartitionCount_mul_pow 1 hq).of_nonneg_of_le
      (fun _ ↦ norm_nonneg _) fun n ↦ ?_
    rw [norm_mul, norm_mul, Complex.norm_intCast, Complex.norm_natCast]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    exact_mod_cast abs_coeff_pentagonalSeries_le n
  refine ⟨?_, hnorm⟩
  have h1 := hasSum_coloredPartitionCount_mul_pow 1 hq
  rw [pow_one] at h1
  have hq0 : TauCeti.qPochhammerInf q q ≠ 0 := TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hq
  have hmul := tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hnorm
    (summable_norm_coloredPartitionCount_mul_pow 1 hq)
  rw [h1.tsum_eq] at hmul
  have hcauchy : ∀ n : ℕ,
      (∑ kl ∈ Finset.antidiagonal n,
        (((PowerSeries.pentagonalSeries ℤ).coeff kl.1 : ℂ) * q ^ kl.1) *
          ((coloredPartitionCount 1 kl.2 : ℂ) * q ^ kl.2)) =
        if n = 0 then 1 else 0 := fun n ↦ by
    have hp := congrArg (PowerSeries.coeff n)
      (Nat.Partition.pentagonalSeries_mul_partitionSeries ℤ)
    rw [PowerSeries.coeff_mul, PowerSeries.coeff_one] at hp
    have hsum_cast :
        (∑ kl ∈ Finset.antidiagonal n,
          (((PowerSeries.pentagonalSeries ℤ).coeff kl.1 : ℂ) * q ^ kl.1) *
            ((coloredPartitionCount 1 kl.2 : ℂ) * q ^ kl.2)) =
        ((∑ kl ∈ Finset.antidiagonal n,
          (PowerSeries.pentagonalSeries ℤ).coeff kl.1 *
            (Nat.Partition.partitionSeries ℤ).coeff kl.2 : ℤ) : ℂ) * q ^ n := by
      rw [Int.cast_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun kl hkl ↦ ?_
      rw [← Finset.mem_antidiagonal.mp hkl, pow_add, Nat.Partition.coeff_partitionSeries,
        coloredPartitionCount_one_left]
      push_cast; ring
    rw [hsum_cast, hp]
    split_ifs with hn <;> simp [hn]
  simp_rw [hcauchy] at hmul
  rw [tsum_ite_eq] at hmul
  have heq : (∑' n : ℕ, ((PowerSeries.pentagonalSeries ℤ).coeff n : ℂ) * q ^ n) =
      TauCeti.qPochhammerInf q q := by
    calc (∑' n : ℕ, ((PowerSeries.pentagonalSeries ℤ).coeff n : ℂ) * q ^ n)
        = ((∑' n : ℕ, ((PowerSeries.pentagonalSeries ℤ).coeff n : ℂ) * q ^ n) *
            (TauCeti.qPochhammerInf q q)⁻¹) * TauCeti.qPochhammerInf q q := by
              field_simp [hq0]
      _ = TauCeti.qPochhammerInf q q := by rw [hmul, one_mul]
  rw [← heq]
  exact hnorm.of_norm.hasSum

private noncomputable def truncPartLengthSum (w : ℂ) (N n : ℕ) : ℂ :=
  ∑ p ∈ (Finset.univ : Finset n.Partition).filter (fun p ↦ ∀ m ∈ p.parts, m ≤ N),
    w ^ p.parts.card

private lemma norm_partLength_term_le {w q : ℂ} (n : ℕ) (p : n.Partition) :
    ‖w ^ p.parts.card * q ^ n‖ ≤ (max ‖w * q‖ ‖q‖) ^ n := by
  set r := max ‖w * q‖ ‖q‖
  have hr0 : 0 ≤ r := le_trans (norm_nonneg _) (le_max_right _ _)
  have hcard : p.parts.card ≤ n := card_parts_le_of_partition p
  have hsplit : w ^ p.parts.card * q ^ n = (w * q) ^ p.parts.card * q ^ (n - p.parts.card) := by
    rw [mul_pow, mul_assoc, ← pow_add, Nat.add_sub_of_le hcard]
  rw [hsplit, norm_mul, norm_pow, norm_pow]
  calc ‖w * q‖ ^ p.parts.card * ‖q‖ ^ (n - p.parts.card)
      ≤ r ^ p.parts.card * r ^ (n - p.parts.card) :=
        mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (le_max_left _ _) _)
          (pow_le_pow_left₀ (norm_nonneg _) (le_max_right _ _) _)
          (pow_nonneg (norm_nonneg _) _) (pow_nonneg hr0 _)
    _ = r ^ n := by rw [← pow_add, Nat.add_sub_of_le hcard]

private lemma norm_truncPartLengthSum_le (w q : ℂ) (N n : ℕ) :
    ‖truncPartLengthSum w N n * q ^ n‖ ≤
      (coloredPartitionCount 1 n : ℝ) * (max ‖w * q‖ ‖q‖) ^ n := by
  rw [truncPartLengthSum, Finset.sum_mul]
  refine (norm_sum_le _ _).trans ?_
  calc ∑ p ∈ (Finset.univ : Finset n.Partition).filter (fun p ↦ ∀ m ∈ p.parts, m ≤ N),
        ‖w ^ p.parts.card * q ^ n‖
      ≤ ∑ _p ∈ (Finset.univ : Finset n.Partition), (max ‖w * q‖ ‖q‖) ^ n :=
        (Finset.sum_le_sum fun p _ ↦ norm_partLength_term_le n p).trans
          (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            fun _ _ _ ↦ pow_nonneg (le_trans (norm_nonneg _) (le_max_right _ _)) _)
    _ = (coloredPartitionCount 1 n : ℝ) * (max ‖w * q‖ ‖q‖) ^ n := by
        rw [Finset.sum_const, Finset.card_univ, ← coloredPartitionCount_one_left, nsmul_eq_mul]

private lemma truncPartLengthSum_eq_of_le (w : ℂ) {n N : ℕ} (hN : n ≤ N) :
    truncPartLengthSum w N n = ∑ p : n.Partition, w ^ p.parts.card := by
  rw [truncPartLengthSum]
  refine Finset.sum_congr (Finset.filter_eq_self.mpr fun p _ m hm ↦ ?_) fun _ _ ↦ rfl
  have hle : m ≤ p.parts.sum := Multiset.le_sum_of_mem hm
  rw [p.parts_sum] at hle
  exact hle.trans hN

private lemma multiset_split_succ {M : Multiset ℕ} {N : ℕ} (hM : ∀ m ∈ M, m ≤ N + 1) :
    M = M.filter (· ≤ N) + Multiset.replicate (M.count (N + 1)) (N + 1) := by
  ext x
  rw [Multiset.count_add, Multiset.count_filter, Multiset.count_replicate]
  by_cases hxN : x ≤ N
  · have hne : N + 1 ≠ x := by omega
    simp [hxN, hne]
  · by_cases hxeq : N + 1 = x
    · subst hxeq; simp
    · have hnot : x ∉ M := fun hm ↦ by have := hM x hm; omega
      simp [hxN, hxeq, Multiset.count_eq_zero.mpr hnot]

private lemma truncPartLengthSum_succ (w : ℂ) (N n : ℕ) :
    truncPartLengthSum w (N + 1) n =
      ∑ ab ∈ Finset.antidiagonal n,
        truncPartLengthSum w N ab.1 *
          (if (N + 1) ∣ ab.2 then w ^ (ab.2 / (N + 1)) else 0) := by
  rw [truncPartLengthSum]
  let S := (Finset.univ : Finset n.Partition).filter (fun p ↦ ∀ m ∈ p.parts, m ≤ N + 1)
  let g : n.Partition → ℕ × ℕ := fun p ↦
    let j := p.parts.count (N + 1)
    (n - (N + 1) * j, (N + 1) * j)
  have hg : ∀ p ∈ S, g p ∈ Finset.antidiagonal n := fun p hp ↦ by
    have hsplit := multiset_split_succ ((Finset.mem_filter.mp hp).2)
    have hsum := p.parts_sum
    rw [hsplit, Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul] at hsum
    rw [Finset.mem_antidiagonal]
    dsimp only [g]
    have hmul_comm : p.parts.count (N + 1) * (N + 1) = (N + 1) * p.parts.count (N + 1) :=
      Nat.mul_comm _ _
    omega
  rw [← Finset.sum_fiberwise_of_maps_to hg]
  refine Finset.sum_congr rfl fun ab hab ↦ ?_
  have hab_eq : ab.1 + ab.2 = n := Finset.mem_antidiagonal.mp hab
  by_cases hdvd : (N + 1) ∣ ab.2
  · rw [ite_eq_left hdvd, truncPartLengthSum, Finset.sum_mul]
    set j := ab.2 / (N + 1)
    have hb_eq : ab.2 = (N + 1) * j := (Nat.mul_div_cancel' hdvd).symm
    let mkP : (p' : ab.1.Partition) → (∀ m ∈ p'.parts, m ≤ N) → n.Partition := fun p' _ ↦
      { parts := p'.parts + Multiset.replicate j (N + 1)
        parts_pos := fun {x} hx ↦ by
          rcases Multiset.mem_add.mp hx with hx' | hx'
          · exact p'.parts_pos hx'
          · rw [Multiset.eq_of_mem_replicate hx']; omega
        parts_sum := by
          rw [Multiset.sum_add, p'.parts_sum, Multiset.sum_replicate, smul_eq_mul,
            Nat.mul_comm j (N + 1)]
          omega }
    have hcount : ∀ (p' : ab.1.Partition) (hp' : ∀ m ∈ p'.parts, m ≤ N),
        (mkP p' hp').parts.count (N + 1) = j := fun p' hp' ↦ by
      dsimp only [mkP]
      rw [Multiset.count_add, Multiset.count_replicate_self,
        Multiset.count_eq_zero.mpr (fun hm ↦ by have := hp' _ hm; omega), zero_add]
    symm
    refine Finset.sum_bij (fun p' hp' ↦ mkP p' (Finset.mem_filter.mp hp').2)
      (fun p' hp' ↦ ?_)
      (fun p₁ hp₁ p₂ hp₂ heq ↦ ?_)
      (fun p hp ↦ ?_)
      (fun p' hp' ↦ ?_)
    · have hp'_le := (Finset.mem_filter.mp hp').2
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun m hm ↦ ?_⟩, ?_⟩
      · rcases Multiset.mem_add.mp hm with hm' | hm'
        · exact (hp'_le m hm').trans (Nat.le_succ N)
        · rw [Multiset.eq_of_mem_replicate hm']
      · dsimp only [g]
        rw [hcount p' hp'_le, ← hb_eq]
        exact Prod.ext (by omega) rfl
    · have h := congrArg Nat.Partition.parts heq
      dsimp only [mkP] at h
      exact Nat.Partition.ext (add_right_cancel h)
    · obtain ⟨hpS, hpg⟩ := Finset.mem_filter.mp hp
      have hp_le := (Finset.mem_filter.mp hpS).2
      have hsplit := multiset_split_succ hp_le
      have hj_eq : p.parts.count (N + 1) = j := by
        have h2 : (N + 1) * p.parts.count (N + 1) = (N + 1) * j := by
          have := congrArg Prod.snd hpg
          dsimp only [g] at this
          exact this.trans hb_eq
        exact Nat.eq_of_mul_eq_mul_left (Nat.succ_pos N) h2
      let p' : ab.1.Partition :=
        { parts := p.parts.filter (· ≤ N)
          parts_pos := fun {x} hx ↦ p.parts_pos (Multiset.mem_of_mem_filter hx)
          parts_sum := by
            have hs := p.parts_sum
            rw [hsplit, hj_eq, Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul,
              Nat.mul_comm j (N + 1)] at hs
            omega }
      have hp'_mem : p' ∈ (Finset.univ : Finset ab.1.Partition).filter
          (fun q ↦ ∀ m ∈ q.parts, m ≤ N) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun m hm ↦ (Multiset.mem_filter.mp hm).2⟩
      refine ⟨p', hp'_mem, Nat.Partition.ext ?_⟩
      dsimp only [mkP, p']
      rw [← hj_eq, ← hsplit]
    · dsimp only [mkP]
      rw [Multiset.card_add, Multiset.card_replicate, pow_add]
  · rw [ite_eq_right hdvd, mul_zero]
    refine Finset.sum_eq_zero fun p hp ↦ ?_
    exfalso
    have h2 := congrArg Prod.snd (Finset.mem_filter.mp hp).2
    dsimp only [g] at h2
    exact hdvd ⟨p.parts.count (N + 1), h2.symm⟩

private lemma hasSum_partLengthGenSeries_complex (w : ℂ) {q : ℂ} (hwq : ‖w * q‖ < 1)
    (hq : ‖q‖ < 1) :
    HasSum (fun n : ℕ ↦ (∑ p : n.Partition, w ^ p.parts.card) * q ^ n)
      (TauCeti.qPochhammerInf (w * q) q)⁻¹ ∧
    Summable (fun n : ℕ ↦ ‖(∑ p : n.Partition, w ^ p.parts.card) * q ^ n‖) := by
  set r := max ‖w * q‖ ‖q‖
  have hr0 : 0 ≤ r := le_trans (norm_nonneg _) (le_max_right _ _)
  have hr1 : r < 1 := max_lt hwq hq
  have hdom : Summable (fun n : ℕ ↦ (coloredPartitionCount 1 n : ℝ) * r ^ n) := by
    simp_rw [coloredPartitionCount_eq_weightedPartitionCount]
    exact summable_real_weightedPartitionCount_mul_pow hasPolyWeightGrowth_const_one
      (by rwa [abs_of_nonneg hr0])
  have hnorm_trunc : ∀ N : ℕ, Summable (fun n : ℕ ↦ ‖truncPartLengthSum w N n * q ^ n‖) :=
    fun N ↦ hdom.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (norm_truncPartLengthSum_le w q N)
  have hnorm_full : Summable (fun n : ℕ ↦ ‖(∑ p : n.Partition, w ^ p.parts.card) * q ^ n‖) := by
    refine hdom.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun n ↦ ?_
    rw [← truncPartLengthSum_eq_of_le w le_rfl]
    exact norm_truncPartLengthSum_le w q n n
  refine ⟨?_, hnorm_full⟩
  have htrunc_sum : ∀ N : ℕ,
      (∑' n : ℕ, truncPartLengthSum w N n * q ^ n) = (TauCeti.qPochhammer (w * q) q N)⁻¹ := by
    intro N
    induction N with
    | zero =>
      rw [TauCeti.qPochhammer_zero, inv_one]
      have h0 : ∀ n : ℕ, truncPartLengthSum w 0 n * q ^ n = if n = 0 then 1 else 0 := fun n ↦ by
        rcases eq_or_ne n 0 with rfl | hn
        · rw [truncPartLengthSum_eq_of_le w le_rfl, Fintype.sum_unique]
          have hcard : (default : (0 : ℕ).Partition).parts.card = 0 := by
            rw [Subsingleton.elim (default : (0 : ℕ).Partition) (Nat.Partition.indiscrete 0)]
            simp
          simp only [↓reduceIte, hcard, pow_zero, one_mul]
        · rw [ite_eq_right hn, truncPartLengthSum]
          have hemp : ((Finset.univ : Finset n.Partition).filter
              fun p ↦ ∀ m ∈ p.parts, m ≤ 0) = ∅ := by
            refine Finset.filter_eq_empty_iff.mpr fun p _ hp0 ↦ ?_
            rcases Multiset.empty_or_exists_mem p.parts with he | ⟨m, hm⟩
            · have hs := p.parts_sum; rw [he] at hs; exact hn hs.symm
            · exact absurd (hp0 m hm) (Nat.not_le_of_gt (p.parts_pos hm))
          rw [hemp, Finset.sum_empty, zero_mul]
      simp_rw [h0, tsum_ite_eq]
    | succ N ih =>
      let g : ℕ → ℂ := fun b ↦ (if (N + 1) ∣ b then w ^ (b / (N + 1)) else 0) * q ^ b
      have hlt_geom : ‖w * q ^ (N + 1)‖ < 1 := by
        calc ‖w * q ^ (N + 1)‖ = ‖w * q‖ * ‖q‖ ^ N := by
              rw [pow_succ', ← mul_assoc, norm_mul, norm_pow]
          _ ≤ ‖w * q‖ * 1 := mul_le_mul_of_nonneg_left
              (pow_le_one₀ (norm_nonneg q) hq.le) (norm_nonneg _)
          _ < 1 := by linarith
      have hg_hasSum : HasSum g (1 - w * q ^ (N + 1))⁻¹ ∧ Summable (fun b ↦ ‖g b‖) := by
        let emb : ℕ → ℕ := fun j ↦ (N + 1) * j
        have hemb : Function.Injective emb := fun a b h ↦
          Nat.eq_of_mul_eq_mul_left (Nat.succ_pos N) h
        have hsupp : ∀ b : ℕ, b ∉ Set.range emb → g b = 0 := fun b hb ↦ by
          have hndvd : ¬ (N + 1) ∣ b := fun ⟨j, hj⟩ ↦ hb ⟨j, hj.symm⟩
          simp [g, hndvd]
        have hcomp : ∀ j : ℕ, g (emb j) = (w * q ^ (N + 1)) ^ j := fun j ↦ by
          dsimp only [g, emb]
          rw [ite_eq_left (dvd_mul_right (N + 1) j),
            Nat.mul_div_cancel_left _ (Nat.succ_pos N), mul_pow, ← pow_mul]
        have hs1 : HasSum (fun j : ℕ ↦ g (emb j)) (1 - w * q ^ (N + 1))⁻¹ := by
          simp_rw [hcomp]; exact hasSum_geometric_of_norm_lt_one hlt_geom
        have hs2 : Summable (fun j : ℕ ↦ ‖g (emb j)‖) := by
          simp_rw [hcomp, norm_pow]
          exact summable_geometric_of_lt_one (norm_nonneg _) hlt_geom
        refine ⟨(hemb.hasSum_iff hsupp).mp hs1, (hemb.summable_iff ?_).mp hs2⟩
        intro b hb; rw [hsupp b hb, norm_zero]
      have hmul := tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm (hnorm_trunc N)
        hg_hasSum.2
      rw [ih, hg_hasSum.1.tsum_eq] at hmul
      have hstep : ∀ n : ℕ,
          (∑ kl ∈ Finset.antidiagonal n, (truncPartLengthSum w N kl.1 * q ^ kl.1) * g kl.2) =
            truncPartLengthSum w (N + 1) n * q ^ n := fun n ↦ by
        rw [truncPartLengthSum_succ, Finset.sum_mul]
        refine Finset.sum_congr rfl fun kl hkl ↦ ?_
        dsimp only [g]
        rw [← Finset.mem_antidiagonal.mp hkl, pow_add]; ring
      simp_rw [hstep] at hmul
      rw [← hmul, TauCeti.qPochhammer_succ, mul_inv]
      congr 2; ring
  have htend_lhs : Tendsto (fun N : ℕ ↦ ∑' n : ℕ, truncPartLengthSum w N n * q ^ n) atTop
      (𝓝 (∑' n : ℕ, (∑ p : n.Partition, w ^ p.parts.card) * q ^ n)) := by
    refine tendsto_tsum_of_dominated_convergence hdom (fun n ↦ ?_)
      (Eventually.of_forall fun N n ↦ norm_truncPartLengthSum_le w q N n)
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop n] with N hN
    rw [truncPartLengthSum_eq_of_le w hN]
  have htend_rhs : Tendsto (fun N : ℕ ↦ (TauCeti.qPochhammer (w * q) q N)⁻¹) atTop
      (𝓝 (TauCeti.qPochhammerInf (w * q) q)⁻¹) :=
    (TauCeti.tendsto_qPochhammer hq (w * q)).inv₀
      (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hwq)
  have heq := tendsto_nhds_unique htend_lhs (htend_rhs.congr fun N ↦ (htrunc_sum N).symm)
  rw [← heq]
  exact hnorm_full.of_norm.hasSum

private lemma hasSum_powerSeries_mul_complex {F G : PowerSeries ℂ} {q A B : ℂ}
    (hF : HasSum (fun n : ℕ ↦ F.coeff n * q ^ n) A)
    (hFn : Summable (fun n : ℕ ↦ ‖F.coeff n * q ^ n‖))
    (hG : HasSum (fun n : ℕ ↦ G.coeff n * q ^ n) B)
    (hGn : Summable (fun n : ℕ ↦ ‖G.coeff n * q ^ n‖)) :
    HasSum (fun n : ℕ ↦ (F * G).coeff n * q ^ n) (A * B) ∧
    Summable (fun n : ℕ ↦ ‖(F * G).coeff n * q ^ n‖) := by
  have hnorm_prod : Summable (fun n : ℕ ↦ ‖(F * G).coeff n * q ^ n‖) := by
    let f : ℕ → ℝ := fun n ↦ ‖F.coeff n * q ^ n‖
    let g : ℕ → ℝ := fun n ↦ ‖G.coeff n * q ^ n‖
    have hf_nn : ∀ n, 0 ≤ f n := fun _ ↦ norm_nonneg _
    have hg_nn : ∀ n, 0 ≤ g n := fun _ ↦ norm_nonneg _
    have hdom : Summable (fun n : ℕ ↦ ∑ kl ∈ Finset.antidiagonal n, f kl.1 * g kl.2) := by
      refine summable_of_sum_le (fun _ ↦ Finset.sum_nonneg fun _ _ ↦ mul_nonneg (hf_nn _) (hg_nn _))
        (c := (∑' i, f i) * (∑' j, g j)) fun s ↦ ?_
      let N : ℕ := s.sup id + 1
      have hsum_le :
          (∑ n ∈ s, ∑ kl ∈ Finset.antidiagonal n, f kl.1 * g kl.2) ≤
            ∑ kl ∈ Finset.range N ×ˢ Finset.range N, f kl.1 * g kl.2 := by
        calc ∑ n ∈ s, ∑ kl ∈ Finset.antidiagonal n, f kl.1 * g kl.2
            = ∑ n ∈ s, ∑ kl ∈ (Finset.range N ×ˢ Finset.range N).filter
                (fun kl : ℕ × ℕ ↦ kl.1 + kl.2 = n), f kl.1 * g kl.2 := by
              refine Finset.sum_congr rfl fun n hn ↦ Finset.sum_congr ?_ fun _ _ ↦ rfl
              ext kl
              simp only [Finset.mem_antidiagonal, Finset.mem_filter, Finset.mem_product,
                Finset.mem_range]
              constructor
              · intro hkl
                have hnN : n < N := Nat.lt_succ_of_le (Finset.le_sup (f := id) hn)
                exact ⟨⟨by omega, by omega⟩, hkl⟩
              · exact fun h ↦ h.2
          _ = ∑ kl ∈ (Finset.range N ×ˢ Finset.range N).filter
                (fun kl : ℕ × ℕ ↦ kl.1 + kl.2 ∈ s), f kl.1 * g kl.2 := by
              rw [← Finset.sum_fiberwise_of_maps_to (g := fun kl : ℕ × ℕ ↦ kl.1 + kl.2)
                (fun kl hkl ↦ (Finset.mem_filter.mp hkl).2)]
              refine Finset.sum_congr rfl fun n hn ↦ Finset.sum_congr ?_ fun _ _ ↦ rfl
              ext kl
              simp only [Finset.mem_filter]
              exact ⟨fun ⟨h1, h2⟩ ↦ ⟨⟨h1, h2 ▸ hn⟩, h2⟩, fun ⟨⟨h1, _⟩, h2⟩ ↦ ⟨h1, h2⟩⟩
          _ ≤ ∑ kl ∈ Finset.range N ×ˢ Finset.range N, f kl.1 * g kl.2 :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
                fun _ _ _ ↦ mul_nonneg (hf_nn _) (hg_nn _)
      calc ∑ n ∈ s, ∑ kl ∈ Finset.antidiagonal n, f kl.1 * g kl.2
          ≤ ∑ kl ∈ Finset.range N ×ˢ Finset.range N, f kl.1 * g kl.2 := hsum_le
        _ = (∑ i ∈ Finset.range N, f i) * (∑ j ∈ Finset.range N, g j) := by
            rw [Finset.sum_product, Finset.sum_mul]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [Finset.mul_sum]
        _ ≤ (∑' i, f i) * (∑' j, g j) :=
            mul_le_mul (hFn.sum_le_tsum (Finset.range N) fun _ _ ↦ hf_nn _)
              (hGn.sum_le_tsum (Finset.range N) fun _ _ ↦ hg_nn _)
              (Finset.sum_nonneg fun _ _ ↦ hg_nn _) (tsum_nonneg hf_nn)
    refine hdom.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun n ↦ ?_
    rw [PowerSeries.coeff_mul, Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun kl hkl ↦ ?_)
    have heq : F.coeff kl.1 * G.coeff kl.2 * q ^ n =
        (F.coeff kl.1 * q ^ kl.1) * (G.coeff kl.2 * q ^ kl.2) := by
      rw [← Finset.mem_antidiagonal.mp hkl, pow_add]; ring
    rw [heq, norm_mul]
  refine ⟨?_, hnorm_prod⟩
  have hmul := tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hFn hGn
  rw [hF.tsum_eq, hG.tsum_eq] at hmul
  have hcongr : ∀ n : ℕ,
      (∑ kl ∈ Finset.antidiagonal n, (F.coeff kl.1 * q ^ kl.1) * (G.coeff kl.2 * q ^ kl.2)) =
        (F * G).coeff n * q ^ n := fun n ↦ by
    rw [PowerSeries.coeff_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun kl hkl ↦ ?_
    rw [← Finset.mem_antidiagonal.mp hkl, pow_add]; ring
  simp_rw [hcongr] at hmul
  rw [hmul]
  exact hnorm_prod.of_norm.hasSum

/-- Analytic two-variable expansion (`\eqref{eq-ck}`): for $x \ne 0$, $\|x q\| < 1$,
$\|x^{-1} q\| < 1$, and $\|q\| < 1$,
$\sum_{n = 0}^\infty (\sum_{m = -n}^n M_k(m, n) x^m) q^n = C_k(x; q)$. -/
theorem hasSum_kCrankGenSeries (k : ℕ) {x q : ℂ} (hx : x ≠ 0) (hxq : ‖x * q‖ < 1)
    (hxiq : ‖x⁻¹ * q‖ < 1) (hq : ‖q‖ < 1) :
    HasSum (fun n : ℕ ↦
      (∑ m ∈ Finset.Icc (-(n : ℤ)) (n : ℤ), (kCrankCount k m n : ℂ) * x ^ m) * q ^ n)
      (kCrankGenSeries k x q) := by
  let u : ℂˣ := Units.mk0 x hx
  have hu_zpow : ∀ m : ℤ, ((u ^ m : ℂˣ) : ℂ) = x ^ m := fun m ↦ Units.val_zpow_eq_zpow_val u m
  have heval :
      PowerSeries.map (evalLaurent u) (kCrankFormalSeries k) =
        (PowerSeries.map (Int.castRingHom ℂ) (PowerSeries.pentagonalSeries ℤ) *
          PowerSeries.map (Int.castRingHom ℂ) (PowerSeries.pentagonalSeries ℤ) *
          PowerSeries.map (Int.castRingHom ℂ)
            (PowerSeries.weightedPartitionSeries ℤ (fun _ ↦ k))) *
        partLengthGenSeries x * partLengthGenSeries x⁻¹ := by
    have hunit :
        ((pentagonalSeriesUnit ^ (2 - (k : ℤ)) : (PowerSeries ℤ)ˣ) : PowerSeries ℤ) =
          PowerSeries.pentagonalSeries ℤ * PowerSeries.pentagonalSeries ℤ *
            PowerSeries.weightedPartitionSeries ℤ (fun _ ↦ k) := by
      rw [← partitionSeries_pow_eq_weightedPartitionSeries ℤ k,
        ← val_inv_pentagonalSeriesUnit, ← val_pentagonalSeriesUnit,
        ← Units.val_pow_eq_pow_val, ← Units.val_mul, ← Units.val_mul]
      congr 1
      calc pentagonalSeriesUnit ^ (2 - (k : ℤ))
          = pentagonalSeriesUnit ^ ((1 : ℤ) + 1 + -(k : ℤ)) := by
              rw [show (2 : ℤ) - (k : ℤ) = (1 : ℤ) + 1 + -(k : ℤ) by omega]
        _ = pentagonalSeriesUnit * pentagonalSeriesUnit * (pentagonalSeriesUnit⁻¹) ^ k := by
            rw [zpow_add, zpow_add, zpow_one, zpow_neg, ← inv_zpow, zpow_natCast]
    have hmap_C :
        ∀ F : PowerSeries ℤ,
          PowerSeries.map (evalLaurent u)
            (PowerSeries.map (LaurentPolynomial.C : ℤ →+* LaurentPolynomial ℤ) F) =
          PowerSeries.map (Int.castRingHom ℂ) F := fun F ↦ by
      ext i
      rw [PowerSeries.coeff_map, PowerSeries.coeff_map, PowerSeries.coeff_map, evalLaurent_C]
      rfl
    rw [kCrankFormalSeries_def, hunit]
    simp only [map_mul, hmap_C, map_partLengthGenSeries, evalLaurent_T, zpow_one, zpow_neg_one,
      Units.val_inv_eq_inv_val]
    rfl
  obtain ⟨hP, hPn⟩ := hasSum_pentagonalSeries_complex hq
  have hP' : HasSum (fun n : ℕ ↦
      (PowerSeries.map (Int.castRingHom ℂ) (PowerSeries.pentagonalSeries ℤ)).coeff n * q ^ n)
      (TauCeti.qPochhammerInf q q) := by simpa using hP
  have hPn' : Summable (fun n : ℕ ↦
      ‖(PowerSeries.map (Int.castRingHom ℂ) (PowerSeries.pentagonalSeries ℤ)).coeff n * q ^ n‖) :=
    by simpa using hPn
  have hW : HasSum (fun n : ℕ ↦
      (PowerSeries.map (Int.castRingHom ℂ)
        (PowerSeries.weightedPartitionSeries ℤ (fun _ ↦ k))).coeff n * q ^ n)
      ((TauCeti.qPochhammerInf q q)⁻¹ ^ k) := by
    simpa [coloredPartitionCount_eq_weightedPartitionCount] using
      hasSum_coloredPartitionCount_mul_pow k hq
  have hWn : Summable (fun n : ℕ ↦
      ‖(PowerSeries.map (Int.castRingHom ℂ)
        (PowerSeries.weightedPartitionSeries ℤ (fun _ ↦ k))).coeff n * q ^ n‖) := by
    simpa [coloredPartitionCount_eq_weightedPartitionCount] using
      summable_norm_coloredPartitionCount_mul_pow k hq
  obtain ⟨hL1, hL1n⟩ := hasSum_partLengthGenSeries_complex x hxq hq
  obtain ⟨hL2, hL2n⟩ := hasSum_partLengthGenSeries_complex x⁻¹ hxiq hq
  have hL1' : HasSum (fun n : ℕ ↦ (partLengthGenSeries x).coeff n * q ^ n)
      (TauCeti.qPochhammerInf (x * q) q)⁻¹ := by simpa [coeff_partLengthGenSeries] using hL1
  have hL1n' : Summable (fun n : ℕ ↦ ‖(partLengthGenSeries x).coeff n * q ^ n‖) := by
    simpa [coeff_partLengthGenSeries] using hL1n
  have hL2' : HasSum (fun n : ℕ ↦ (partLengthGenSeries x⁻¹).coeff n * q ^ n)
      (TauCeti.qPochhammerInf (x⁻¹ * q) q)⁻¹ := by simpa [coeff_partLengthGenSeries] using hL2
  have hL2n' : Summable (fun n : ℕ ↦ ‖(partLengthGenSeries x⁻¹).coeff n * q ^ n‖) := by
    simpa [coeff_partLengthGenSeries] using hL2n
  obtain ⟨hA1, hA1n⟩ := hasSum_powerSeries_mul_complex hP' hPn' hP' hPn'
  obtain ⟨hA2, hA2n⟩ := hasSum_powerSeries_mul_complex hA1 hA1n hW hWn
  obtain ⟨hA3, hA3n⟩ := hasSum_powerSeries_mul_complex hA2 hA2n hL1' hL1n'
  obtain ⟨hA4, _⟩ := hasSum_powerSeries_mul_complex hA3 hA3n hL2' hL2n'
  rw [← heval] at hA4
  have hq0 : TauCeti.qPochhammerInf q q ≠ 0 := TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hq
  have hval_eq :
      TauCeti.qPochhammerInf q q * TauCeti.qPochhammerInf q q *
          (TauCeti.qPochhammerInf q q)⁻¹ ^ k *
          (TauCeti.qPochhammerInf (x * q) q)⁻¹ *
          (TauCeti.qPochhammerInf (x⁻¹ * q) q)⁻¹ =
        kCrankGenSeries k x q := by
    rw [kCrankGenSeries_def, zpow_sub₀ hq0, zpow_two, zpow_natCast, inv_pow, div_eq_mul_inv,
      div_eq_mul_inv, mul_inv]
    ring
  rw [hval_eq] at hA4
  refine hA4.congr_fun fun n ↦ ?_
  rw [PowerSeries.coeff_map, evalLaurent_eq_sum_Icc u (fun m hm ↦ by
    simpa [kCrankCount_def] using kCrankCount_eq_zero_of_lt_natAbs (k := k) hm)]
  congr 1
  exact Finset.sum_congr rfl fun m _ ↦ by rw [hu_zpow, ← kCrankCount_def]

/-- Analytic generating series for root-of-unity coefficients (`L513`): for $r \in \mathbb{R}$ and
$\|q\| < 1$, $\sum_{n = 0}^\infty A_k(r; n) q^n = C_k(e^{2\pi i r}; q)$. -/
theorem hasSum_kCrankRootCoeff_mul_pow (k : ℕ) (r : ℝ) {q : ℂ} (hq : ‖q‖ < 1) :
    HasSum (fun n : ℕ ↦ kCrankRootCoeff k r n * q ^ n)
      (kCrankGenSeries k (Complex.exp (2 * Real.pi * Complex.I * (r : ℂ))) q) := by
  set x : ℂ := Complex.exp (2 * Real.pi * Complex.I * (r : ℂ))
  have hx0 : x ≠ 0 := Complex.exp_ne_zero _
  have hnorm_x : ‖x‖ = 1 := by
    have hre : (2 * (Real.pi : ℂ) * Complex.I * (r : ℂ)).re = 0 := by
      have : 2 * (Real.pi : ℂ) * Complex.I * (r : ℂ) =
          (((2 * Real.pi * r) : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [this]; simp
    rw [Complex.norm_exp, hre, Real.exp_zero]
  have hxq : ‖x * q‖ < 1 := by rwa [norm_mul, hnorm_x, one_mul]
  have hxiq : ‖x⁻¹ * q‖ < 1 := by rwa [norm_mul, norm_inv, hnorm_x, inv_one, one_mul]
  refine (hasSum_kCrankGenSeries k hx0 hxq hxiq hq).congr_fun fun n ↦ ?_
  congr 1
  rw [kCrankRootCoeff_def]
  refine Finset.sum_congr rfl fun m _ ↦ congrArg _ ?_
  rw [← Complex.exp_int_mul]
  congr 1; ring

private lemma intervalIntegral_exp_two_pi_I_int (d : ℤ) :
    (∫ t in (0 : ℝ)..1,
      Complex.exp (2 * Real.pi * Complex.I * (d : ℂ) * (t : ℂ))) =
      if d = 0 then 1 else 0 := by
  by_cases hd : d = 0
  · subst hd; simp
  · rw [ite_eq_right hd]
    set α : ℂ := 2 * Real.pi * Complex.I * (d : ℂ)
    have hα : α ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero
      (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero)
      (Int.cast_ne_zero.mpr hd)
    have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun s : ℝ ↦ Complex.exp (α * (s : ℂ)) / α)
          (Complex.exp (α * (t : ℂ))) t := fun t _ ↦ by
      have h1 : HasDerivAt (fun s : ℝ ↦ α * (s : ℂ)) α t := by
        simpa [mul_one] using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul α
      simpa [mul_div_cancel_right₀ _ hα] using (h1.cexp).div_const α
    have hint : IntervalIntegrable (fun t : ℝ ↦ Complex.exp (α * (t : ℂ)))
        MeasureTheory.volume 0 1 :=
      (Complex.continuous_exp.comp
        (continuous_const.mul Complex.continuous_ofReal)).intervalIntegrable 0 1
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    have hexp1 : Complex.exp α = 1 := by
      have : α = (d : ℂ) * (2 * Real.pi * Complex.I) := by
        dsimp only [α]; ring
      rw [this, Complex.exp_int_mul_two_pi_mul_I]
    simp [hexp1]

private lemma coeff_eq_intervalIntegral_of_hasSum {c : ℕ → ℂ} {F : ℂ → ℂ} {y : ℝ} (hy : 0 < y)
    (hsum : ∀ q : ℂ, ‖q‖ < 1 → HasSum (fun m : ℕ ↦ c m * q ^ m) (F q))
    (hnorm : Summable (fun m : ℕ ↦ ‖c m‖ * Real.exp (-2 * Real.pi * y) ^ m))
    (n : ℕ) :
    c n = ∫ t in (0 : ℝ)..1,
      F (Complex.exp (-2 * Real.pi * (y : ℂ) + 2 * Real.pi * Complex.I * (t : ℂ))) *
        Complex.exp (2 * Real.pi * (n : ℂ) * (y : ℂ) -
          2 * Real.pi * Complex.I * (n : ℂ) * (t : ℂ)) := by
  let q_fn : ℝ → ℂ := fun t ↦
    Complex.exp (-2 * Real.pi * (y : ℂ) + 2 * Real.pi * Complex.I * (t : ℂ))
  let w_fn : ℝ → ℂ := fun t ↦
    Complex.exp (2 * Real.pi * (n : ℂ) * (y : ℂ) - 2 * Real.pi * Complex.I * (n : ℂ) * (t : ℂ))
  have hq_norm : ∀ t : ℝ, ‖q_fn t‖ = Real.exp (-2 * Real.pi * y) := fun t ↦ by
    have hre : (-2 * (Real.pi : ℂ) * (y : ℂ) + 2 * Real.pi * Complex.I * (t : ℂ)).re =
        -2 * Real.pi * y := by
      have : -2 * (Real.pi : ℂ) * (y : ℂ) + 2 * Real.pi * Complex.I * (t : ℂ) =
          (((-2 * Real.pi * y) : ℝ) : ℂ) + (((2 * Real.pi * t) : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [this]; simp
    rw [Complex.norm_exp, hre]
  have hw_norm : ∀ t : ℝ, ‖w_fn t‖ = Real.exp (2 * Real.pi * (n : ℝ) * y) := fun t ↦ by
    have hre : (2 * (Real.pi : ℂ) * (n : ℂ) * (y : ℂ) -
        2 * Real.pi * Complex.I * (n : ℂ) * (t : ℂ)).re = 2 * Real.pi * (n : ℝ) * y := by
      have : 2 * (Real.pi : ℂ) * (n : ℂ) * (y : ℂ) -
          2 * Real.pi * Complex.I * (n : ℂ) * (t : ℂ) =
          (((2 * Real.pi * (n : ℝ) * y) : ℝ) : ℂ) +
            (((-2 * Real.pi * (n : ℝ) * t) : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [this]; simp
    rw [Complex.norm_exp, hre]
  have hq_lt : ∀ t : ℝ, ‖q_fn t‖ < 1 := fun t ↦ by
    rw [hq_norm t, Real.exp_lt_one_iff]
    nlinarith [Real.pi_pos]
  let f : ℕ → C(ℝ, ℂ) := fun m ↦
    ⟨fun t ↦ c m * q_fn t ^ m * w_fn t, by
      refine Continuous.mul (Continuous.mul continuous_const ?_) ?_
      · exact (Complex.continuous_exp.comp
          (continuous_const.add (continuous_const.mul Complex.continuous_ofReal))).pow m
      · exact Complex.continuous_exp.comp
          (continuous_const.sub (continuous_const.mul Complex.continuous_ofReal))⟩
  let K : TopologicalSpace.Compacts ℝ := ⟨Set.uIcc 0 1, isCompact_uIcc⟩
  have hf_sum : Summable (fun m : ℕ ↦ ‖(f m).restrict K‖) := by
    refine (hnorm.mul_right (Real.exp (2 * Real.pi * (n : ℝ) * y))).of_nonneg_of_le
      (fun _ ↦ norm_nonneg _) fun m ↦ ?_
    refine (ContinuousMap.norm_le _ (by positivity)).mpr fun x ↦ ?_
    change ‖c m * q_fn x.1 ^ m * w_fn x.1‖ ≤ _
    rw [norm_mul, norm_mul, norm_pow, hq_norm, hw_norm]
  have hswap := (intervalIntegral.tsum_intervalIntegral_eq_of_summable_norm
    (a := (0 : ℝ)) (b := 1) hf_sum).symm
  have hpt : ∀ t : ℝ, (∑' m : ℕ, (f m) t) = F (q_fn t) * w_fn t := fun t ↦
    ((hsum (q_fn t) (hq_lt t)).mul_right (w_fn t)).tsum_eq
  simp_rw [hpt] at hswap
  change c n = ∫ t in (0 : ℝ)..1, F (q_fn t) * w_fn t
  rw [hswap]
  have hterm : ∀ m : ℕ, (∫ t in (0 : ℝ)..1, (f m) t) = if m = n then c n else 0 := fun m ↦ by
    have hfun : ∀ t : ℝ, (f m) t =
        (c m * Complex.exp (2 * Real.pi * (((n : ℂ) - (m : ℂ)) * (y : ℂ)))) *
          Complex.exp (2 * Real.pi * Complex.I * (((m : ℤ) - (n : ℤ) : ℤ) : ℂ) * (t : ℂ)) := by
      intro t
      change c m * q_fn t ^ m * w_fn t = _
      dsimp only [q_fn, w_fn]
      rw [← Complex.exp_nat_mul]
      simp only [mul_assoc, ← Complex.exp_add]
      congr 2; push_cast; ring
    simp_rw [hfun]
    rw [intervalIntegral.integral_const_mul, intervalIntegral_exp_two_pi_I_int]
    by_cases hmn : m = n
    · subst hmn; simp
    · have hne : (m : ℤ) - (n : ℤ) ≠ 0 := by omega
      rw [ite_eq_right hne, ite_eq_right hmn, mul_zero]
  simp_rw [hterm]
  rw [tsum_ite_eq]

/-- Cauchy circle integral formula for $p_k(n)$ on the circle $|q| = e^{-2\pi y}$ ($y > 0$). -/
theorem coloredPartitionCount_eq_integral (k n : ℕ) {y : ℝ} (hy : 0 < y) :
    (coloredPartitionCount k n : ℂ) =
      ∫ t in (0 : ℝ)..1,
        (TauCeti.qPochhammerInf
          (Complex.exp (-2 * Real.pi * (y : ℂ) + 2 * Real.pi * Complex.I * (t : ℂ)))
          (Complex.exp (-2 * Real.pi * (y : ℂ) + 2 * Real.pi * Complex.I * (t : ℂ))))⁻¹ ^ k *
          Complex.exp (2 * Real.pi * (n : ℂ) * (y : ℂ) -
            2 * Real.pi * Complex.I * (n : ℂ) * (t : ℂ)) := by
  refine coeff_eq_intervalIntegral_of_hasSum hy
    (fun q hq ↦ hasSum_coloredPartitionCount_mul_pow k hq) ?_ n
  have hlt : ‖(Real.exp (-2 * Real.pi * y) : ℂ)‖ < 1 := by
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_lt_one_iff]
    nlinarith [Real.pi_pos]
  refine (summable_norm_coloredPartitionCount_mul_pow k hlt).congr fun m ↦ ?_
  rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]

/-- Cauchy circle integral formula for $A_k(r; n)$ on the circle $|q| = e^{-2\pi y}$ ($y > 0$). -/
theorem kCrankRootCoeff_eq_integral_of_pos (k : ℕ) (r : ℝ) (n : ℕ) {y : ℝ} (hy : 0 < y) :
    kCrankRootCoeff k r n =
      ∫ t in (0 : ℝ)..1,
        kCrankGenSeries k (Complex.exp (2 * Real.pi * Complex.I * (r : ℂ)))
          (Complex.exp (-2 * Real.pi * (y : ℂ) + 2 * Real.pi * Complex.I * (t : ℂ))) *
          Complex.exp (2 * Real.pi * (n : ℂ) * (y : ℂ) -
            2 * Real.pi * Complex.I * (n : ℂ) * (t : ℂ)) := by
  refine coeff_eq_intervalIntegral_of_hasSum hy
    (fun q hq ↦ hasSum_kCrankRootCoeff_mul_pow k r hq) ?_ n
  have hlt : |Real.exp (-2 * Real.pi * y)| < 1 := by
    rw [abs_of_nonneg (Real.exp_pos _).le, Real.exp_lt_one_iff]
    nlinarith [Real.pi_pos]
  have hdom : Summable (fun m : ℕ ↦
      (coloredPartitionCount (k + 4) m : ℝ) * Real.exp (-2 * Real.pi * y) ^ m) := by
    simp_rw [coloredPartitionCount_eq_weightedPartitionCount]
    exact summable_real_weightedPartitionCount_mul_pow (hasPolyWeightGrowth_const (k + 4)) hlt
  exact hdom.of_nonneg_of_le (fun _ ↦ by positivity) fun m ↦
    mul_le_mul_of_nonneg_right (norm_kCrankRootCoeff_le k r m) (by positivity)

/-- Cauchy circle integral formula (`L531`) at radius $e^{-2\pi / n}$ for $n \ge 1$. -/
theorem kCrankRootCoeff_eq_integral (k : ℕ) (r : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    kCrankRootCoeff k r n =
      ∫ t in (0 : ℝ)..1,
        kCrankGenSeries k (Complex.exp (2 * Real.pi * Complex.I * (r : ℂ)))
          (Complex.exp (-2 * Real.pi / (n : ℂ) + 2 * Real.pi * Complex.I * (t : ℂ))) *
          Complex.exp (2 * Real.pi - 2 * Real.pi * Complex.I * (n : ℂ) * (t : ℂ)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := mod_cast (Nat.lt_of_lt_of_le zero_lt_one hn)
  have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [kCrankRootCoeff_eq_integral_of_pos k r n (one_div_pos.mpr hn_pos)]
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  have h1 : -2 * (Real.pi : ℂ) * (((1 / (n : ℝ) : ℝ) : ℂ)) = -2 * Real.pi / (n : ℂ) := by
    push_cast; field_simp [hnC]
  have h2 : 2 * (Real.pi : ℂ) * (n : ℂ) * (((1 / (n : ℝ) : ℝ) : ℂ)) = 2 * Real.pi := by
    push_cast; field_simp [hnC]
  rw [h1, h2]

/-! ### 2. Root-of-Unity Orthogonality, Cosine Difference, and $k = c = 3$ Formula -/

private lemma sum_range_exp_two_pi_I_div (d : ℤ) {c : ℕ} (hc : 0 < c) :
    ∑ β ∈ Finset.range c,
      Complex.exp (2 * Real.pi * Complex.I * (d : ℂ) * (β : ℂ) / (c : ℂ)) =
      if (c : ℤ) ∣ d then (c : ℂ) else 0 := by
  have hcC : (c : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hc.ne'
  set ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I * (d : ℂ) / (c : ℂ))
  have hterm : ∀ β : ℕ,
      Complex.exp (2 * Real.pi * Complex.I * (d : ℂ) * (β : ℂ) / (c : ℂ)) = ζ ^ β := fun β ↦ by
    dsimp only [ζ]
    rw [← Complex.exp_nat_mul]
    congr 1; ring
  simp_rw [hterm]
  by_cases hdvd : (c : ℤ) ∣ d
  · rcases hdvd with ⟨q, rfl⟩
    have hζ1 : ζ = 1 := by
      dsimp only [ζ]
      have : 2 * (Real.pi : ℂ) * Complex.I * (((c : ℤ) * q : ℤ) : ℂ) / (c : ℂ) =
          (q : ℂ) * (2 * Real.pi * Complex.I) := by
        push_cast; field_simp [hcC]
      rw [this, Complex.exp_int_mul_two_pi_mul_I]
    simp [hζ1]
  · rw [ite_eq_right hdvd]
    have hζ_ne : ζ ≠ 1 := fun h1 ↦ by
      rcases Complex.exp_eq_one_iff.mp h1 with ⟨q, hq⟩
      have hpi : 2 * (Real.pi : ℂ) * Complex.I ≠ 0 :=
        mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
          Complex.I_ne_zero
      have hmul : (2 * (Real.pi : ℂ) * Complex.I) * (d : ℂ) =
          (2 * (Real.pi : ℂ) * Complex.I) * ((q : ℂ) * (c : ℂ)) := by
        have := (div_eq_iff hcC).mp hq
        linear_combination this
      have hdq : d = q * (c : ℤ) := by exact_mod_cast mul_left_cancel₀ hpi hmul
      exact hdvd ⟨q, by linarith⟩
    have hζc : ζ ^ c = 1 := by
      dsimp only [ζ]
      rw [← Complex.exp_nat_mul]
      have : (c : ℂ) * (2 * Real.pi * Complex.I * (d : ℂ) / (c : ℂ)) =
          (d : ℂ) * (2 * Real.pi * Complex.I) := by field_simp [hcC]
      rw [this, Complex.exp_int_mul_two_pi_mul_I]
    rw [geom_sum_eq hζ_ne, hζc, sub_self, zero_div]

/-- Root-of-unity orthogonality identity (`\eqref{M}`, coefficient form): for $c > 0$,
$M_k(a, c; n) = \frac{1}{c}(p_k(n) + \sum_{\beta = 1}^{c - 1} \zeta_c^{-a \beta} A_k(\beta/c; n))$.
-/
theorem kCrankModCount_eq_sum_kCrankRootCoeff (k : ℕ) (a : ℤ) {c : ℕ} (hc : 0 < c) (n : ℕ) :
    (kCrankModCount k a c n : ℂ) =
      ((coloredPartitionCount k n : ℂ) +
        ∑ β ∈ Finset.Ico 1 c,
          Complex.exp (-2 * Real.pi * Complex.I * (a : ℂ) * (β : ℂ) / (c : ℂ)) *
            kCrankRootCoeff k ((β : ℝ) / (c : ℝ)) n) / (c : ℂ) := by
  have hcC : (c : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hc.ne'
  have hrhs :
      (coloredPartitionCount k n : ℂ) +
          ∑ β ∈ Finset.Ico 1 c,
            Complex.exp (-2 * Real.pi * Complex.I * (a : ℂ) * (β : ℂ) / (c : ℂ)) *
              kCrankRootCoeff k ((β : ℝ) / (c : ℝ)) n =
        ∑ β ∈ Finset.range c,
          Complex.exp (-2 * Real.pi * Complex.I * (a : ℂ) * (β : ℂ) / (c : ℂ)) *
            kCrankRootCoeff k ((β : ℝ) / (c : ℝ)) n := by
    have hsplit : Finset.range c = insert 0 (Finset.Ico 1 c) := by
      ext β; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
    rw [hsplit, Finset.sum_insert (by simp)]
    simp [kCrankRootCoeff_zero_left_angle]
  rw [hrhs, eq_div_iff hcC]
  simp_rw [kCrankRootCoeff_def, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hinner : ∀ m ∈ Finset.Icc (-(n : ℤ)) (n : ℤ),
      (∑ β ∈ Finset.range c,
        Complex.exp (-2 * Real.pi * Complex.I * (a : ℂ) * (β : ℂ) / (c : ℂ)) *
          ((kCrankCount k m n : ℂ) *
            Complex.exp (2 * Real.pi * Complex.I * (((β : ℝ) / (c : ℝ) : ℝ) : ℂ) * (m : ℂ)))) =
        if m ≡ a [ZMOD (c : ℤ)] then (kCrankCount k m n : ℂ) * (c : ℂ) else 0 := by
    intro m _
    have hexp : ∀ β : ℕ,
        Complex.exp (-2 * Real.pi * Complex.I * (a : ℂ) * (β : ℂ) / (c : ℂ)) *
          ((kCrankCount k m n : ℂ) *
            Complex.exp (2 * Real.pi * Complex.I * (((β : ℝ) / (c : ℝ) : ℝ) : ℂ) * (m : ℂ))) =
          (kCrankCount k m n : ℂ) *
            Complex.exp (2 * Real.pi * Complex.I * (((m - a : ℤ) : ℂ)) * (β : ℂ) / (c : ℂ)) := by
      intro β
      rw [mul_left_comm, ← Complex.exp_add]
      congr 2; push_cast; ring
    simp_rw [hexp]
    rw [← Finset.mul_sum, sum_range_exp_two_pi_I_div (m - a) hc]
    have hdvd_iff : (c : ℤ) ∣ (m - a) ↔ m ≡ a [ZMOD (c : ℤ)] := by
      rw [Int.modEq_iff_dvd, ← dvd_neg, neg_sub]
    by_cases hmod : m ≡ a [ZMOD (c : ℤ)]
    · rw [ite_eq_left (hdvd_iff.mpr hmod), ite_eq_left hmod]
    · rw [ite_eq_right (mt hdvd_iff.mp hmod), ite_eq_right hmod, mul_zero]
  rw [Finset.sum_congr rfl hinner, kCrankModCount_def, Int.cast_sum, Finset.sum_mul,
    Finset.sum_filter]

/-- Analytic generating series version of `\eqref{M}` (`L772`) on $\|q\| < 1$. -/
theorem hasSum_kCrankModCount_mul_pow (k : ℕ) (a : ℤ) {c : ℕ} (hc : 0 < c) {q : ℂ}
    (hq : ‖q‖ < 1) :
    HasSum (fun n : ℕ ↦ (kCrankModCount k a c n : ℂ) * q ^ n)
      (((TauCeti.qPochhammerInf q q)⁻¹ ^ k +
        ∑ β ∈ Finset.Ico 1 c,
          Complex.exp (-2 * Real.pi * Complex.I * (a : ℂ) * (β : ℂ) / (c : ℂ)) *
            kCrankGenSeries k
              (Complex.exp (2 * Real.pi * Complex.I * (((β : ℝ) / (c : ℝ) : ℝ) : ℂ))) q) /
        (c : ℂ)) := by
  have hsum_beta : HasSum (fun n : ℕ ↦
      ∑ β ∈ Finset.Ico 1 c,
        Complex.exp (-2 * Real.pi * Complex.I * (a : ℂ) * (β : ℂ) / (c : ℂ)) *
          (kCrankRootCoeff k ((β : ℝ) / (c : ℝ)) n * q ^ n))
      (∑ β ∈ Finset.Ico 1 c,
        Complex.exp (-2 * Real.pi * Complex.I * (a : ℂ) * (β : ℂ) / (c : ℂ)) *
          kCrankGenSeries k
            (Complex.exp (2 * Real.pi * Complex.I * (((β : ℝ) / (c : ℝ) : ℝ) : ℂ))) q) :=
    hasSum_sum fun β _ ↦ (hasSum_kCrankRootCoeff_mul_pow k ((β : ℝ) / (c : ℝ)) hq).mul_left _
  have htot := ((hasSum_coloredPartitionCount_mul_pow k hq).add hsum_beta).div_const (c : ℂ)
  refine htot.congr_fun fun n ↦ ?_
  rw [kCrankModCount_eq_sum_kCrankRootCoeff k a hc n, div_mul_eq_mul_div, add_mul, Finset.sum_mul]
  congr 2
  exact Finset.sum_congr rfl fun _ _ ↦ mul_assoc _ _ _

/-- Cosine-difference coefficient
$\rho_\beta(a, b, c) := \cos(\frac{2\pi a \beta}{c}) - \cos(\frac{2\pi b \beta}{c})$
(`L816`). -/
noncomputable def rhoCoeff (a b : ℤ) (c β : ℕ) : ℝ :=
  Real.cos (2 * Real.pi * (a : ℝ) * (β : ℝ) / (c : ℝ)) -
    Real.cos (2 * Real.pi * (b : ℝ) * (β : ℝ) / (c : ℝ))

/-- Definitional unfolding of `rhoCoeff`. -/
theorem rhoCoeff_def (a b : ℤ) (c β : ℕ) :
    rhoCoeff a b c β =
      Real.cos (2 * Real.pi * (a : ℝ) * (β : ℝ) / (c : ℝ)) -
        Real.cos (2 * Real.pi * (b : ℝ) * (β : ℝ) / (c : ℝ)) := by rfl

/-- Uniform bound $|\rho_\beta(a, b, c)| \le 2$ (`L881`). -/
theorem abs_rhoCoeff_le_two (a b : ℤ) (c β : ℕ) : |rhoCoeff a b c β| ≤ 2 := by
  rw [rhoCoeff_def]
  calc |Real.cos (2 * Real.pi * (a : ℝ) * (β : ℝ) / (c : ℝ)) -
        Real.cos (2 * Real.pi * (b : ℝ) * (β : ℝ) / (c : ℝ))|
      ≤ |Real.cos (2 * Real.pi * (a : ℝ) * (β : ℝ) / (c : ℝ))| +
          |Real.cos (2 * Real.pi * (b : ℝ) * (β : ℝ) / (c : ℝ))| := abs_sub _ _
    _ ≤ 1 + 1 := add_le_add (Real.abs_cos_le_one _) (Real.abs_cos_le_one _)
    _ = 2 := by norm_num

/-- Strict positivity $\rho_1(a, b, c) > 0$ (`L857`) whenever $0 \le a < b \le (c - 1)/2$ and
$c \ge 3$ is odd (in fact whenever $c \ge 3$ and $0 \le a < b \le c / 2$). -/
theorem rhoCoeff_one_pos {a b : ℤ} {c : ℕ} (hc : 3 ≤ c) (ha : 0 ≤ a) (hab : a < b)
    (hbc : b ≤ ((c - 1 : ℕ) : ℤ) / 2) : 0 < rhoCoeff a b c 1 := by
  have hc_pos : (0 : ℝ) < (c : ℝ) := mod_cast (by omega : 0 < c)
  have haR : (0 : ℝ) ≤ (a : ℝ) := mod_cast ha
  have habR : (a : ℝ) < (b : ℝ) := mod_cast hab
  have hb_le : (b : ℝ) ≤ ((c - 1 : ℕ) : ℝ) / 2 := by
    have hc1Z : ((c - 1 : ℕ) : ℤ) = (c : ℤ) - 1 := by omega
    have hbZ : b * 2 ≤ (c : ℤ) - 1 := by omega
    have hbR : (b : ℝ) * 2 ≤ (c : ℝ) - 1 := by exact_mod_cast hbZ
    have hc1R : ((c - 1 : ℕ) : ℝ) = (c : ℝ) - 1 := by exact_mod_cast hc1Z
    linarith
  have hpi := Real.pi_pos
  have hA0 : 0 ≤ 2 * Real.pi * (a : ℝ) * (1 : ℝ) / (c : ℝ) := by positivity
  have hBpi : 2 * Real.pi * (b : ℝ) * (1 : ℝ) / (c : ℝ) ≤ Real.pi := by
    have hc1 : ((c - 1 : ℕ) : ℝ) = (c : ℝ) - 1 := by
      have hc1Z : ((c - 1 : ℕ) : ℤ) = (c : ℤ) - 1 := by omega
      exact_mod_cast hc1Z
    have h1 : 2 * (b : ℝ) ≤ (c : ℝ) - 1 := by linarith
    have h2 : 2 * (b : ℝ) ≤ (c : ℝ) := by linarith
    rw [mul_one, div_le_iff₀ hc_pos]
    nlinarith
  have hAB : 2 * Real.pi * (a : ℝ) * (1 : ℝ) / (c : ℝ) <
      2 * Real.pi * (b : ℝ) * (1 : ℝ) / (c : ℝ) := by
    gcongr
  rw [rhoCoeff_def, Nat.cast_one, sub_pos]
  exact Real.strictAntiOn_cos ⟨hA0, hAB.le.trans hBpi⟩ ⟨hA0.trans hAB.le, hBpi⟩ hAB

/-- Real cosine-difference decomposition (`L813–816`) for odd $c \ge 3$:
$M_k(a, c; n) - M_k(b, c; n) = \frac{2}{c} \sum_{\beta = 1}^{(c - 1)/2}
\rho_\beta(a, b, c) \mathrm{Re} A_k(\beta/c; n)$. -/
theorem kCrankModCount_sub_eq_sum_cos (k : ℕ) (a b : ℤ) {c : ℕ} (hodd : Odd c) (hc : 3 ≤ c)
    (n : ℕ) :
    ((kCrankModCount k a c n - kCrankModCount k b c n : ℤ) : ℝ) =
      (2 / (c : ℝ)) *
        ∑ β ∈ Finset.Icc 1 ((c - 1) / 2),
          rhoCoeff a b c β * (kCrankRootCoeff k ((β : ℝ) / (c : ℝ)) n).re := by
  simp_rw [rhoCoeff_def]
  have hc0 : 0 < c := by omega
  have hcR : (c : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hc0.ne'
  have hcC : (c : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hc0.ne'
  obtain ⟨m, rfl⟩ := hodd
  have hm1 : 1 ≤ m := by omega
  have hhalf : (2 * m + 1 - 1) / 2 = m := by omega
  rw [hhalf]
  have hpart : Finset.Ico 1 (2 * m + 1) =
      Finset.Icc 1 m ∪ (Finset.Icc 1 m).image (fun β ↦ 2 * m + 1 - β) := by
    ext x
    simp only [Finset.mem_Ico, Finset.mem_union, Finset.mem_Icc, Finset.mem_image]
    constructor
    · intro hx
      by_cases hle : x ≤ m
      · exact Or.inl ⟨hx.1, hle⟩
      · exact Or.inr ⟨2 * m + 1 - x, ⟨by omega, by omega⟩, by omega⟩
    · rintro (hx | ⟨β, hβ, rfl⟩) <;> omega
  have hdisj : Disjoint (Finset.Icc 1 m)
      ((Finset.Icc 1 m).image (fun β ↦ 2 * m + 1 - β)) := by
    rw [Finset.disjoint_left]
    intro x hx himg
    rcases Finset.mem_image.mp himg with ⟨β, hβ, rfl⟩
    rw [Finset.mem_Icc] at hx hβ
    omega
  have hinj : Set.InjOn (fun β : ℕ ↦ 2 * m + 1 - β) (Finset.Icc 1 m) := fun x hx y hy hxy ↦ by
    dsimp only at hxy
    rw [Finset.mem_coe, Finset.mem_Icc] at hx hy
    omega
  have hsym_A : ∀ β ∈ Finset.Icc 1 m,
      kCrankRootCoeff k (((2 * m + 1 - β : ℕ) : ℝ) / ((2 * m + 1 : ℕ) : ℝ)) n =
        kCrankRootCoeff k ((β : ℝ) / ((2 * m + 1 : ℕ) : ℝ)) n := by
    intro β hβ
    rw [Finset.mem_Icc] at hβ
    have hsub : ((2 * m + 1 - β : ℕ) : ℝ) / ((2 * m + 1 : ℕ) : ℝ) =
        -((β : ℝ) / ((2 * m + 1 : ℕ) : ℝ)) + ((1 : ℤ) : ℝ) := by
      rw [Nat.cast_sub (by omega)]
      push_cast; field_simp [hcR]; ring
    rw [hsub, kCrankRootCoeff_add_intCast, kCrankRootCoeff_neg]
  have hexp_pair : ∀ (z : ℤ) (β : ℕ), β ∈ Finset.Icc 1 m →
      Complex.exp (-2 * Real.pi * Complex.I * (z : ℂ) * (β : ℂ) / ((2 * m + 1 : ℕ) : ℂ)) +
        Complex.exp (-2 * Real.pi * Complex.I * (z : ℂ) *
          ((2 * m + 1 - β : ℕ) : ℂ) / ((2 * m + 1 : ℕ) : ℂ)) =
        2 * (Real.cos (2 * Real.pi * (z : ℝ) * (β : ℝ) / ((2 * m + 1 : ℕ) : ℝ)) : ℂ) := by
    intro z β hβ
    rw [Finset.mem_Icc] at hβ
    have hmC : (2 * (m : ℂ) + 1) ≠ 0 := by exact_mod_cast hc0.ne'
    have harg : -2 * (Real.pi : ℂ) * Complex.I * (z : ℂ) *
        ((2 * m + 1 - β : ℕ) : ℂ) / ((2 * m + 1 : ℕ) : ℂ) =
        2 * Real.pi * Complex.I * (z : ℂ) * (β : ℂ) / ((2 * m + 1 : ℕ) : ℂ) +
          (-(z : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
      rw [Nat.cast_sub (by omega)]
      push_cast
      field_simp [hmC]
      ring
    have hexp1 : Complex.exp (-(z : ℂ) * (2 * Real.pi * Complex.I)) = 1 := by
      simpa only [Int.cast_neg] using Complex.exp_int_mul_two_pi_mul_I (-z)
    have hθ : (((2 * Real.pi * (z : ℝ) * (β : ℝ) / ((2 * m + 1 : ℕ) : ℝ)) : ℝ) : ℂ) *
        Complex.I =
        2 * Real.pi * Complex.I * (z : ℂ) * (β : ℂ) / ((2 * m + 1 : ℕ) : ℂ) := by
      push_cast; ring
    have hθn : -((((2 * Real.pi * (z : ℝ) * (β : ℝ) / ((2 * m + 1 : ℕ) : ℝ)) : ℝ) : ℂ)) *
        Complex.I =
        -2 * Real.pi * Complex.I * (z : ℂ) * (β : ℂ) / ((2 * m + 1 : ℕ) : ℂ) := by
      push_cast; ring
    rw [harg, Complex.exp_add, hexp1, mul_one, Complex.ofReal_cos, Complex.cos, hθ, hθn]
    ring
  have hC_eq : (((kCrankModCount k a (2 * m + 1) n - kCrankModCount k b (2 * m + 1) n : ℤ) : ℝ) :
      ℂ) =
      ((2 / ((2 * m + 1 : ℕ) : ℝ) *
        ∑ β ∈ Finset.Icc 1 m,
          (Real.cos (2 * Real.pi * (a : ℝ) * (β : ℝ) / ((2 * m + 1 : ℕ) : ℝ)) -
            Real.cos (2 * Real.pi * (b : ℝ) * (β : ℝ) / ((2 * m + 1 : ℕ) : ℝ))) *
            (kCrankRootCoeff k ((β : ℝ) / ((2 * m + 1 : ℕ) : ℝ)) n).re : ℝ) : ℂ) := by
    rw [Complex.ofReal_intCast, Int.cast_sub,
      kCrankModCount_eq_sum_kCrankRootCoeff k a hc0 n,
      kCrankModCount_eq_sum_kCrankRootCoeff k b hc0 n,
      ← sub_div, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib, hpart,
      Finset.sum_union hdisj, Finset.sum_image hinj, ← Finset.sum_add_distrib]
    have hre_coe : ∀ β : ℕ,
        ((kCrankRootCoeff k ((β : ℝ) / ((2 * m + 1 : ℕ) : ℝ)) n).re : ℂ) =
          kCrankRootCoeff k ((β : ℝ) / ((2 * m + 1 : ℕ) : ℝ)) n := fun β ↦ by
      refine Complex.ext ?_ ?_
      · simp
      · simp [im_kCrankRootCoeff]
    rw [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_ofNat, Complex.ofReal_natCast,
      Complex.ofReal_sum, div_eq_mul_inv (2 : ℂ), mul_comm (2 : ℂ) ((2 * m + 1 : ℕ) : ℂ)⁻¹,
      mul_assoc ((2 * m + 1 : ℕ) : ℂ)⁻¹ (2 : ℂ) _,
      div_eq_mul_inv _ ((2 * m + 1 : ℕ) : ℂ),
      mul_comm _ ((2 * m + 1 : ℕ) : ℂ)⁻¹]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun β hβ ↦ ?_
    rw [hsym_A β hβ, Complex.ofReal_mul, Complex.ofReal_sub, hre_coe β]
    have hpair_a := hexp_pair a β hβ
    have hpair_b := hexp_pair b β hβ
    linear_combination (hpair_a - hpair_b) * kCrankRootCoeff k ((β : ℝ) / ((2 * m + 1 : ℕ) : ℝ)) n
  exact Complex.ofReal_injective hC_eq

/-- Analytic generating series cosine-difference identity (`L814`) for odd $c \ge 3$ and
$\|q\| < 1$. -/
theorem hasSum_kCrankModCount_sub_mul_pow (k : ℕ) (a b : ℤ) {c : ℕ} (hodd : Odd c) (hc : 3 ≤ c)
    {q : ℂ} (hq : ‖q‖ < 1) :
    HasSum (fun n : ℕ ↦ ((kCrankModCount k a c n - kCrankModCount k b c n : ℤ) : ℂ) * q ^ n)
      ((2 / (c : ℂ)) *
        ∑ β ∈ Finset.Icc 1 ((c - 1) / 2),
          (rhoCoeff a b c β : ℂ) *
            kCrankGenSeries k
              (Complex.exp (2 * Real.pi * Complex.I * (((β : ℝ) / (c : ℝ) : ℝ) : ℂ))) q) := by
  have hsum_cos : HasSum (fun n : ℕ ↦
      (2 / (c : ℂ)) *
        ∑ β ∈ Finset.Icc 1 ((c - 1) / 2),
          (rhoCoeff a b c β : ℂ) *
            (kCrankRootCoeff k ((β : ℝ) / (c : ℝ)) n * q ^ n))
      ((2 / (c : ℂ)) *
        ∑ β ∈ Finset.Icc 1 ((c - 1) / 2),
          (rhoCoeff a b c β : ℂ) *
            kCrankGenSeries k
              (Complex.exp (2 * Real.pi * Complex.I * (((β : ℝ) / (c : ℝ) : ℝ) : ℂ))) q) :=
    (hasSum_sum (s := Finset.Icc 1 ((c - 1) / 2)) fun β _ ↦
      (hasSum_kCrankRootCoeff_mul_pow k ((β : ℝ) / (c : ℝ)) hq).mul_left
        (rhoCoeff a b c β : ℂ)).mul_left (2 / (c : ℂ))
  refine hsum_cos.congr_fun fun n ↦ ?_
  have hre_coe : ∀ β : ℕ,
      ((kCrankRootCoeff k ((β : ℝ) / (c : ℝ)) n).re : ℂ) =
        kCrankRootCoeff k ((β : ℝ) / (c : ℝ)) n := fun β ↦ by
    refine Complex.ext ?_ ?_
    · simp
    · simp [im_kCrankRootCoeff]
  have hsub := congrArg (Complex.ofReal : ℝ → ℂ) (kCrankModCount_sub_eq_sum_cos k a b hodd hc n)
  rw [Complex.ofReal_intCast] at hsub
  rw [hsub]
  rw [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_ofNat, Complex.ofReal_natCast,
    Complex.ofReal_sum, mul_assoc, Finset.sum_mul]
  congr 1
  refine Finset.sum_congr rfl fun β _ ↦ ?_
  rw [Complex.ofReal_mul, hre_coe, mul_assoc]

/-- Exact cube-root Fourier coefficient evaluation (`k = 3, r = 1/3`):
$A_3(1/3; n) = p(n / 3)$ if $3 \mid n$ and $0$ otherwise. -/
theorem kCrankRootCoeff_three_one_third (n : ℕ) :
    kCrankRootCoeff 3 (1 / 3) n =
      if 3 ∣ n then (coloredPartitionCount 1 (n / 3) : ℂ) else 0 := by
  let ω : ℂ := Complex.exp (2 * Real.pi * Complex.I * (((1 / 3 : ℝ) : ℂ)))
  have hω3 : ω ^ 3 = 1 := by
    dsimp only [ω]
    rw [← Complex.exp_nat_mul]
    have : ((3 : ℕ) : ℂ) * (2 * Real.pi * Complex.I * (((1 / 3 : ℝ) : ℂ))) =
        ((1 : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by push_cast; ring
    rw [this, Complex.exp_int_mul_two_pi_mul_I]
  have hω1 : ω ≠ 1 := fun h1 ↦ by
    rcases Complex.exp_eq_one_iff.mp h1 with ⟨m, hm⟩
    have hpi : 2 * (Real.pi : ℂ) * Complex.I ≠ 0 :=
      mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
        Complex.I_ne_zero
    have hmul : (2 * (Real.pi : ℂ) * Complex.I) * (((1 / 3 : ℝ) : ℂ)) =
        (2 * (Real.pi : ℂ) * Complex.I) * (m : ℂ) := by linear_combination hm
    have heq : (1 : ℝ) = 3 * (m : ℝ) := by
      have : ((1 / 3 : ℝ) : ℂ) = (m : ℂ) := mul_left_cancel₀ hpi hmul
      have hr : (1 / 3 : ℝ) = (m : ℝ) := by exact_mod_cast this
      linarith
    have hZ : (1 : ℤ) = 3 * m := by exact_mod_cast heq
    omega
  have hω_quad : ω ^ 2 + ω + 1 = 0 := by
    have hfac : (ω - 1) * (ω ^ 2 + ω + 1) = 0 := by linear_combination hω3
    exact (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hω1)
  let c_seq : ℕ → ℂ := fun m ↦ if 3 ∣ m then (coloredPartitionCount 1 (m / 3) : ℂ) else 0
  have hc_hasSum : ∀ q : ℂ, ‖q‖ < 1 →
      HasSum (fun m : ℕ ↦ c_seq m * q ^ m) (kCrankGenSeries 3 ω q) := by
    intro q hq
    rw [kCrankGenSeries_three_cubeRoot hq hω_quad]
    have hq3 : ‖q ^ 3‖ < 1 := by
      rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (by decide)
    have h1 := hasSum_coloredPartitionCount_mul_pow 1 hq3
    rw [pow_one] at h1
    let emb : ℕ → ℕ := fun j ↦ 3 * j
    have hemb : Function.Injective emb := fun a b h ↦ by dsimp only [emb] at h; omega
    have hsupp : ∀ m : ℕ, m ∉ Set.range emb → c_seq m * q ^ m = 0 := fun m hm ↦ by
      have hndvd : ¬ 3 ∣ m := fun ⟨j, hj⟩ ↦ hm ⟨j, hj.symm⟩
      simp [c_seq, hndvd]
    refine (hemb.hasSum_iff hsupp).mp (h1.congr_fun fun j ↦ ?_)
    dsimp only [Function.comp_apply, c_seq, emb]
    rw [ite_eq_left (dvd_mul_right 3 j),
      Nat.mul_div_cancel_left _ (by decide : 0 < 3), pow_mul]
  have hc_norm : Summable (fun m : ℕ ↦ ‖c_seq m‖ * Real.exp (-2 * Real.pi * 1) ^ m) := by
    have hlt : |Real.exp (-2 * Real.pi * 1)| < 1 := by
      rw [abs_of_nonneg (Real.exp_pos _).le, Real.exp_lt_one_iff]
      nlinarith [Real.pi_pos]
    have hdom : Summable (fun m : ℕ ↦
        (coloredPartitionCount 1 m : ℝ) * Real.exp (-2 * Real.pi * 1) ^ m) := by
      simp_rw [coloredPartitionCount_eq_weightedPartitionCount]
      exact summable_real_weightedPartitionCount_mul_pow hasPolyWeightGrowth_const_one hlt
    refine hdom.of_nonneg_of_le (fun _ ↦ by positivity) fun m ↦ ?_
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    dsimp only [c_seq]
    split_ifs with hdvd
    · rw [Complex.norm_natCast]
      have hmono : coloredPartitionCount 1 (m / 3) ≤ coloredPartitionCount 1 m := by
        simp only [coloredPartitionCount_eq_weightedPartitionCount]
        exact monotone_weightedPartitionCount_of_one_le (α := fun _ ↦ 1) le_rfl
          (Nat.div_le_self m 3)
      exact_mod_cast hmono
    · rw [norm_zero]; positivity
  have hint1 := kCrankRootCoeff_eq_integral_of_pos 3 (1 / 3) n zero_lt_one
  have hint2 := coeff_eq_intervalIntegral_of_hasSum zero_lt_one hc_hasSum hc_norm n
  exact hint1.trans hint2.symm

/-- Exact cube-root Fourier coefficient evaluation at $r = 2/3$:
$A_3(2/3; n) = p(n / 3)$ if $3 \mid n$ and $0$ otherwise. -/
theorem kCrankRootCoeff_three_two_third (n : ℕ) :
    kCrankRootCoeff 3 (2 / 3) n =
      if 3 ∣ n then (coloredPartitionCount 1 (n / 3) : ℂ) else 0 := by
  have heq : (2 / 3 : ℝ) = -(1 / 3 : ℝ) + ((1 : ℤ) : ℝ) := by norm_num
  rw [heq, kCrankRootCoeff_add_intCast, kCrankRootCoeff_neg, kCrankRootCoeff_three_one_third]

/-- Exact formula for $3 M_3(a, 3; n)$ in terms of $p_3(n)$ and $p(n/3)$ (`k = 3, c = 3`). -/
theorem kCrankModCount_three_three (a : ℤ) (n : ℕ) :
    3 * kCrankModCount 3 a 3 n =
      (coloredPartitionCount 3 n : ℤ) +
        if 3 ∣ n then (if (3 : ℤ) ∣ a then 2 else -1) * (coloredPartitionCount 1 (n / 3) : ℤ)
        else 0 := by
  have horth := kCrankModCount_eq_sum_kCrankRootCoeff 3 a (by decide : 0 < 3) n
  have hIco : Finset.Ico 1 3 = {1, 2} := by decide
  rw [hIco, Finset.sum_pair (by decide)] at horth
  have hr1 : ((1 : ℕ) : ℝ) / ((3 : ℕ) : ℝ) = 1 / 3 := by norm_num
  have hr2 : ((2 : ℕ) : ℝ) / ((3 : ℕ) : ℝ) = 2 / 3 := by norm_num
  rw [hr1, hr2, kCrankRootCoeff_three_one_third, kCrankRootCoeff_three_two_third] at horth
  have hsum_root :
      Complex.exp (-2 * Real.pi * Complex.I * (a : ℂ) * ((1 : ℕ) : ℂ) / ((3 : ℕ) : ℂ)) +
        Complex.exp (-2 * Real.pi * Complex.I * (a : ℂ) * ((2 : ℕ) : ℂ) / ((3 : ℕ) : ℂ)) =
      if (3 : ℤ) ∣ a then 2 else -1 := by
    have hfull := sum_range_exp_two_pi_I_div (-a) (by decide : 0 < 3)
    have hrange : Finset.range 3 = {0, 1, 2} := by decide
    rw [hrange, Finset.sum_insert (by decide), Finset.sum_pair (by decide)] at hfull
    simp only [Nat.cast_zero, mul_zero, zero_div, Complex.exp_zero, dvd_neg] at hfull
    have he1 : 2 * (Real.pi : ℂ) * Complex.I * ((-a : ℤ) : ℂ) * ((1 : ℕ) : ℂ) / ((3 : ℕ) : ℂ) =
        -2 * Real.pi * Complex.I * (a : ℂ) * ((1 : ℕ) : ℂ) / ((3 : ℕ) : ℂ) := by
      push_cast; ring
    have he2 : 2 * (Real.pi : ℂ) * Complex.I * ((-a : ℤ) : ℂ) * ((2 : ℕ) : ℂ) / ((3 : ℕ) : ℂ) =
        -2 * Real.pi * Complex.I * (a : ℂ) * ((2 : ℕ) : ℂ) / ((3 : ℕ) : ℂ) := by
      push_cast; ring
    rw [he1, he2] at hfull
    by_cases hdvd : (3 : ℤ) ∣ a
    · have hdvd' : ((3 : ℕ) : ℤ) ∣ a := hdvd
      simp only [hdvd', hdvd, ↓reduceIte] at hfull ⊢; linear_combination hfull
    · have hdvd' : ¬ ((3 : ℕ) : ℤ) ∣ a := hdvd
      simp only [hdvd', hdvd, ↓reduceIte] at hfull ⊢; linear_combination hfull
  have h3C : (((3 : ℕ) : ℂ)) ≠ 0 := by norm_num
  have hmul3 := (eq_div_iff h3C).mp horth
  have hC : ((3 * kCrankModCount 3 a 3 n : ℤ) : ℂ) =
      (((coloredPartitionCount 3 n : ℤ) +
        if 3 ∣ n then (if (3 : ℤ) ∣ a then 2 else -1) * (coloredPartitionCount 1 (n / 3) : ℤ)
        else 0 : ℤ) : ℂ) := by
    push_cast
    have hlhs : 3 * (kCrankModCount 3 a 3 n : ℂ) =
        (kCrankModCount 3 a 3 n : ℂ) * ((3 : ℕ) : ℂ) := by push_cast; ring
    rw [hlhs, hmul3, ← add_mul, hsum_root]
    by_cases hn3 : 3 ∣ n <;> by_cases ha3 : (3 : ℤ) ∣ a <;> simp [hn3, ha3]
  exact_mod_cast hC

end Papers.arxiv_2304_06316
