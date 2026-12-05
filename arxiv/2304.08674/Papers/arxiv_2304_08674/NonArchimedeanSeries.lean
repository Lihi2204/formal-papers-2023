module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Victor Y. Wang, "Prime Hasse principles via
   Diophantine second moments", arXiv:2304.08674, https://arxiv.org/abs/2304.08674, DOI:
   https://doi.org/10.56994/JAMR.003.001.001. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2304_08674.NonArchimedean

import PaperLib.NumberTheory.SmoothNumbers.DivisorTotient
import Mathlib.Analysis.PSeries
import Mathlib.Data.Finset.NatDivisors
import Mathlib.NumberTheory.EulerProduct.Basic
import TauCeti.NumberTheory.ArithmeticFunction.DivisorBounds

/-!
# Non-Archimedean Dyadic Bounds and Singular Series Convergence (§2.1, Part II)

This module continues `Papers.arxiv_2304_08674.NonArchimedean` and completes Subsection 2.1
("Non-archimedean work") of Victor Y. Wang, *Prime Hasse principles via Diophantine second moments*
(`arXiv:2304.08674v1`, `main.tex`, lines 500--841), under standard
Lean axioms.

## Main declarations

- `Papers.arxiv_2304_08674.exists_sum_Ico_sixCubesLocalSum_one_le`,
  `Papers.arxiv_2304_08674.exists_sum_Ico_sixCubesLocalSum_divisor_le`,
  `Papers.arxiv_2304_08674.exists_sum_Ico_sixCubesLocalSum_le`: Lemma 2.4.
- `Papers.arxiv_2304_08674.summable_abs_sixCubesLocalSum`,
  `Papers.arxiv_2304_08674.summable_sixCubesLocalSum`,
  `Papers.arxiv_2304_08674.tendsto_sixCubesPadicDensity`,
  `Papers.arxiv_2304_08674.sixCubesPadicDensity_eq_tsum`,
  `Papers.arxiv_2304_08674.sixCubesSingularSeries_eq_tsum`,
  `Papers.arxiv_2304_08674.sixCubesSingularSeries_eq_tsum_dvd`,
  `Papers.arxiv_2304_08674.sixCubesSingularSeries_nonneg`: eqs. `(2.6)` and `(2.8)`.

## Source correspondence

* `arXiv:2304.08674v1` (`main.tex`):
  `\label{EQN:define-F;d-p-adic-density}`, `\label{LEM:sum-S^+_0(n)-trivially}`.

## Formalization Notes

None.
-/

public section

open Diophantine Filter Finset Function PaperLib
open scoped Topology

namespace Papers.arxiv_2304_08674

/-! ### 1. Cubefull Splitting and Dyadic Bounds (Lemma 2.4) -/

private def coprimeUnits (n : ℕ) : Finset ℕ := (Finset.Icc 1 n).filter (Nat.Coprime · n)

private lemma sixCubesLocalSum_one_one : sixCubesLocalSum 1 1 = 1 := by
  rw [sixCubesLocalSum_one_eq_sum_cubicExpSum le_rfl,
    show (Finset.Icc 1 1).filter (Nat.Coprime · 1) = {1} by decide,
    Finset.sum_singleton, Nat.cast_one, GaussSum.cubicExpSum_one, norm_one, one_pow]

private noncomputable def invSixCubesLocalSumOne (n : ℕ) : ℝ :=
  if n = 0 then 0 else ((n : ℝ) ^ 6)⁻¹ * sixCubesLocalSum n 1

private lemma invSixCubesLocalSumOne_one : invSixCubesLocalSumOne 1 = 1 := by
  simp [invSixCubesLocalSumOne, sixCubesLocalSum_one_one]

private lemma invSixCubesLocalSumOne_mul {a b : ℕ} (hcop : Nat.Coprime a b) :
    invSixCubesLocalSumOne (a * b) = invSixCubesLocalSumOne a * invSixCubesLocalSumOne b := by
  rcases eq_or_ne a 0 with rfl | ha; · simp [invSixCubesLocalSumOne]
  rcases eq_or_ne b 0 with rfl | hb; · simp [invSixCubesLocalSumOne]
  have hab : a * b ≠ 0 := mul_ne_zero ha hb
  simp only [invSixCubesLocalSumOne, ite_eq_right hab, ite_eq_right ha, ite_eq_right hb]
  have hmul := sixCubesLocalSum_mul_of_coprime (Nat.one_le_iff_ne_zero.mpr ha)
    (Nat.one_le_iff_ne_zero.mpr hb) le_rfl le_rfl (by simpa using hcop)
  rw [one_mul] at hmul; rw [hmul]; push_cast; rw [mul_pow, mul_inv]; ring

private lemma sixCubesLocalSum_one_prime_pow_le {p : ℕ} (hp : p.Prime) (l : ℕ) :
    ((p ^ l : ℕ) : ℝ) ^ (-6 : ℤ) * sixCubesLocalSum (p ^ l) 1 ≤
      if l = 0 then 1
      else if l ≤ 2 then 729 * ((p ^ l : ℕ) : ℝ)⁻¹ ^ 2
      else 729 * ((p ^ l : ℕ) : ℝ)⁻¹ := by
  rcases eq_or_ne l 0 with rfl | hl0
  · simp [sixCubesLocalSum_one_one]
  have hpl_pos : 1 ≤ p ^ l := Nat.one_le_pow l p hp.pos
  have hpl_rpos : (0 : ℝ) < (p ^ l : ℕ) := by exact_mod_cast hpl_pos
  have hp_rpos : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hcop_ndvd : ∀ u ∈ coprimeUnits (p ^ l), ¬ (p : ℤ) ∣ (u : ℤ) := fun u hu h ↦
    hp.not_dvd_one ((Finset.mem_filter.mp hu).2.gcd_eq_one ▸
      Nat.dvd_gcd (Int.natCast_dvd_natCast.mp h) (dvd_pow_self p hl0))
  have hcard_le : ((coprimeUnits (p ^ l)).card : ℝ) ≤ (p ^ l : ℝ) := by
    exact_mod_cast (Finset.card_le_card (Finset.filter_subset _ _)).trans_eq (by simp)
  rw [ite_eq_right hl0]
  split_ifs with hl2
  · have hbound : sixCubesLocalSum (p ^ l) 1 ≤ (p ^ l : ℝ) * (3 * (p : ℝ) ^ ((l : ℝ) / 2)) ^ 6 := by
      rw [sixCubesLocalSum_one_eq_sum_cubicExpSum hpl_pos]
      change ∑ u ∈ coprimeUnits (p ^ l), ‖GaussSum.cubicExpSum (u : ℤ) (p ^ l)‖ ^ 6 ≤ _
      calc ∑ u ∈ coprimeUnits (p ^ l), ‖GaussSum.cubicExpSum (u : ℤ) (p ^ l)‖ ^ 6
          ≤ ∑ _u ∈ coprimeUnits (p ^ l), (3 * (p : ℝ) ^ ((l : ℝ) / 2)) ^ 6 :=
            Finset.sum_le_sum fun u hu ↦ pow_le_pow_left₀ (norm_nonneg _) (by
              rcases (show l = 1 ∨ l = 2 by omega) with rfl | rfl
              · rw [pow_one]
                calc ‖GaussSum.cubicExpSum (u : ℤ) p‖
                    ≤ 2 * Real.sqrt (p : ℝ) :=
                      GaussSum.norm_cubicExpSum_prime_le hp (hcop_ndvd u hu)
                  _ ≤ 3 * (p : ℝ) ^ (((1 : ℕ) : ℝ) / 2) := by
                      rw [Real.sqrt_eq_rpow]; norm_num; gcongr; norm_num
              · calc ‖GaussSum.cubicExpSum (u : ℤ) (p ^ 2)‖
                    ≤ 3 * (p : ℝ) := GaussSum.norm_cubicExpSum_prime_sq_le hp (hcop_ndvd u hu)
                  _ = 3 * (p : ℝ) ^ (((2 : ℕ) : ℝ) / 2) := by norm_num) 6
        _ ≤ (p ^ l : ℝ) * (3 * (p : ℝ) ^ ((l : ℝ) / 2)) ^ 6 := by
            rw [Finset.sum_const, nsmul_eq_mul]; gcongr
    have hpow6 : (3 * (p : ℝ) ^ ((l : ℝ) / 2)) ^ 6 = 729 * ((p : ℝ) ^ (3 * l)) := by
      rw [mul_pow, show (3 : ℝ) ^ 6 = 729 by norm_num, ← Real.rpow_natCast,
        ← Real.rpow_mul hp_rpos.le,
        show (l : ℝ) / 2 * (6 : ℕ) = ((3 * l : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]
    calc ((p ^ l : ℕ) : ℝ) ^ (-6 : ℤ) * sixCubesLocalSum (p ^ l) 1
        ≤ ((p ^ l : ℕ) : ℝ) ^ (-6 : ℤ) * ((p ^ l : ℝ) * (3 * (p : ℝ) ^ ((l : ℝ) / 2)) ^ 6) := by
          gcongr
      _ = 729 * ((p ^ l : ℕ) : ℝ)⁻¹ ^ 2 := by
          rw [hpow6, show (-6 : ℤ) = -((6 : ℕ) : ℤ) from rfl, zpow_neg, zpow_natCast]
          push_cast; field_simp; ring
  · have hbound : sixCubesLocalSum (p ^ l) 1 ≤
        (p ^ l : ℝ) * (3 * (p : ℝ) ^ ((2 : ℝ) * (l : ℝ) / 3)) ^ 6 := by
      rw [sixCubesLocalSum_one_eq_sum_cubicExpSum hpl_pos]
      change ∑ u ∈ coprimeUnits (p ^ l), ‖GaussSum.cubicExpSum (u : ℤ) (p ^ l)‖ ^ 6 ≤ _
      calc ∑ u ∈ coprimeUnits (p ^ l), ‖GaussSum.cubicExpSum (u : ℤ) (p ^ l)‖ ^ 6
          ≤ ∑ _u ∈ coprimeUnits (p ^ l), (3 * (p : ℝ) ^ ((2 : ℝ) * (l : ℝ) / 3)) ^ 6 :=
            Finset.sum_le_sum fun u hu ↦ pow_le_pow_left₀ (norm_nonneg _)
              (GaussSum.norm_cubicExpSum_prime_pow_le hp l (hcop_ndvd u hu)) 6
        _ ≤ (p ^ l : ℝ) * (3 * (p : ℝ) ^ ((2 : ℝ) * (l : ℝ) / 3)) ^ 6 := by
            rw [Finset.sum_const, nsmul_eq_mul]; gcongr
    have hpow6 : (3 * (p : ℝ) ^ ((2 : ℝ) * (l : ℝ) / 3)) ^ 6 = 729 * ((p : ℝ) ^ (4 * l)) := by
      rw [mul_pow, show (3 : ℝ) ^ 6 = 729 by norm_num, ← Real.rpow_natCast,
        ← Real.rpow_mul hp_rpos.le,
        show (2 : ℝ) * (l : ℝ) / 3 * (6 : ℕ) = ((4 * l : ℕ) : ℝ) by push_cast; ring,
        Real.rpow_natCast]
    calc ((p ^ l : ℕ) : ℝ) ^ (-6 : ℤ) * sixCubesLocalSum (p ^ l) 1
        ≤ ((p ^ l : ℕ) : ℝ) ^ (-6 : ℤ) *
            ((p ^ l : ℝ) * (3 * (p : ℝ) ^ ((2 : ℝ) * (l : ℝ) / 3)) ^ 6) := by gcongr
      _ = 729 * ((p ^ l : ℕ) : ℝ)⁻¹ := by
          rw [hpow6, show (-6 : ℤ) = -((6 : ℕ) : ℤ) from rfl, zpow_neg, zpow_natCast]
          push_cast; field_simp; ring

private lemma cubefull_split_bound (b : ℕ) (hb : 1 ≤ b) :
    let b₃ := cubefullPart b
    let b₁ := b / b₃
    invSixCubesLocalSumOne b ≤
      729 ^ b.primeFactors.card * ((b₁ : ℝ)⁻¹ ^ 2 * (b₃ : ℝ)⁻¹) := by
  intro b₃ b₁
  have hb0 : b ≠ 0 := by omega
  have hb₃_pos : 1 ≤ b₃ := cubefullPart_pos b
  have hprod_b : invSixCubesLocalSumOne b =
      ∏ p ∈ b.primeFactors, invSixCubesLocalSumOne (p ^ b.factorization p) := by
    have hgen : ∀ S : Finset ℕ, (∀ p ∈ S, p.Prime) →
        invSixCubesLocalSumOne (∏ p ∈ S, p ^ b.factorization p) =
          ∏ p ∈ S, invSixCubesLocalSumOne (p ^ b.factorization p) := fun S hS ↦ by
      induction S using Finset.induction with
      | empty => simp [invSixCubesLocalSumOne_one]
      | @insert p S hpS ih =>
        rw [Finset.prod_insert hpS, Finset.prod_insert hpS, invSixCubesLocalSumOne_mul]
        · rw [ih fun q hq ↦ hS q (Finset.mem_insert_of_mem hq)]
        · exact Nat.Coprime.prod_right fun q hq ↦ Nat.Coprime.pow _ _
            ((hS p (Finset.mem_insert_self p S)).coprime_iff_not_dvd.mpr fun hd ↦
              hpS (((hS q (Finset.mem_insert_of_mem hq)).dvd_iff_eq
                (hS p (Finset.mem_insert_self p S)).ne_one).mp hd ▸ hq))
    nth_rw 1 [Nat.prod_primeFactors_pow_factorization hb0]
    exact hgen b.primeFactors fun p hp ↦ Nat.prime_of_mem_primeFactors hp
  have hb₃_prod : (b₃ : ℝ) = ∏ p ∈ b.primeFactors,
      if 3 ≤ b.factorization p then ((p ^ b.factorization p : ℕ) : ℝ) else 1 := by
    rw [show b₃ = cubefullPart b from rfl, cubefullPart_def, Nat.cast_prod,
      ← Finset.prod_filter (p := fun p ↦ 3 ≤ b.factorization p)
        (f := fun p ↦ ((p ^ b.factorization p : ℕ) : ℝ))]
  have hb₁_prod : (b₁ : ℝ) = ∏ p ∈ b.primeFactors,
      if 3 ≤ b.factorization p then 1 else ((p ^ b.factorization p : ℕ) : ℝ) := by
    have hmul : (∏ p ∈ b.primeFactors, if 3 ≤ b.factorization p then 1 else p ^ b.factorization p) *
        b₃ = b := by
      rw [show b₃ = cubefullPart b from rfl, cubefullPart_def,
        Finset.prod_filter (p := fun p ↦ 3 ≤ b.factorization p)
          (f := fun p ↦ p ^ b.factorization p), ← Finset.prod_mul_distrib]
      conv_rhs => rw [Nat.prod_primeFactors_pow_factorization hb0]
      exact Finset.prod_congr rfl fun p _ ↦ by split_ifs <;> ring
    change ((b / b₃ : ℕ) : ℝ) = _
    rw [Nat.div_eq_of_eq_mul_left (by omega) hmul.symm, Nat.cast_prod]
    exact Finset.prod_congr rfl fun p _ ↦ by split_ifs <;> simp
  rw [hprod_b, hb₁_prod, hb₃_prod]
  simp only [← Finset.prod_inv_distrib, ← Finset.prod_pow, ← Finset.prod_const (b := (729 : ℝ)),
    ← Finset.prod_mul_distrib]
  refine Finset.prod_le_prod₀ (fun p _ ↦ by
    dsimp only [invSixCubesLocalSumOne]; split_ifs
    · exact le_rfl
    · exact mul_nonneg (by positivity) (sixCubesLocalSum_nonneg _ _)) fun p hp ↦ ?_
  have hp_prime := Nat.prime_of_mem_primeFactors hp
  have hp_pos : 1 ≤ b.factorization p :=
    (hp_prime.dvd_iff_one_le_factorization hb0).mp (Nat.dvd_of_mem_primeFactors hp)
  have hinv_eq : invSixCubesLocalSumOne (p ^ b.factorization p) =
      ((p ^ b.factorization p : ℕ) : ℝ) ^ (-6 : ℤ) *
        sixCubesLocalSum (p ^ b.factorization p) 1 := by
    rw [invSixCubesLocalSumOne, ite_eq_right (pow_ne_zero _ hp_prime.ne_zero),
      show (-6 : ℤ) = -((6 : ℕ) : ℤ) from rfl, zpow_neg, zpow_natCast]
  rw [hinv_eq]
  refine (sixCubesLocalSum_one_prime_pow_le hp_prime (b.factorization p)).trans ?_
  rw [ite_eq_right (by omega : b.factorization p ≠ 0)]
  by_cases h3 : 3 ≤ b.factorization p
  · rw [ite_eq_right (by omega), ite_eq_left h3, ite_eq_left h3]; simp
  · rw [ite_eq_left (by omega), ite_eq_right h3, ite_eq_right h3]; simp

private lemma cubefullPart_idem (n : ℕ) : cubefullPart (cubefullPart n) = cubefullPart n := by
  set c := cubefullPart n
  have hc0 : c ≠ 0 := (cubefullPart_pos n).ne'
  have h3 : ∀ p ∈ c.primeFactors, 3 ≤ c.factorization p := fun p hp ↦ by
    have hp_prime := Nat.prime_of_mem_primeFactors hp
    have hnz : ∀ q ∈ n.primeFactors.filter (fun q ↦ 3 ≤ n.factorization q),
        q ^ n.factorization q ≠ 0 := fun q hq ↦
      pow_ne_zero _ (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1).ne_zero
    have hpc : c.factorization p = if 3 ≤ n.factorization p then n.factorization p else 0 := by
      rw [show c = cubefullPart n from rfl, cubefullPart_def, Nat.factorization_prod hnz]
      simp only [Finsupp.coe_finsetSum, Finset.sum_apply]
      by_cases hmem : p ∈ n.primeFactors.filter (fun q ↦ 3 ≤ n.factorization q)
      · rw [Finset.sum_eq_single p]
        · rw [Nat.factorization_pow_self hp_prime, ite_eq_left (Finset.mem_filter.mp hmem).2]
        · intro q hq hqp
          have hqp' := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1
          simp [Nat.Prime.factorization_pow hqp', hqp]
        · exact fun hnp ↦ (hnp hmem).elim
      · rw [Finset.sum_eq_zero, ite_eq_right fun h3 ↦ hmem <| Finset.mem_filter.mpr
            ⟨Nat.mem_primeFactors.mpr ⟨hp_prime, dvd_trans (Nat.dvd_of_mem_primeFactors hp)
              (cubefullPart_dvd n), fun hn0 ↦ by simp [hn0] at h3⟩,
              h3⟩]
        intro q hq
        have hqp' := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1
        simp [Nat.Prime.factorization_pow hqp', show q ≠ p from fun heq ↦ hmem (heq ▸ hq)]
    have h1 : 1 ≤ c.factorization p :=
      (hp_prime.dvd_iff_one_le_factorization hc0).mp (Nat.dvd_of_mem_primeFactors hp)
    split_ifs at hpc <;> omega
  rw [cubefullPart_def, Finset.filter_true_of_mem h3, ← Nat.prod_primeFactors_pow_factorization hc0]

private def cubefullRepr (u v w : ℕ) : ℕ := u ^ 3 * v ^ 4 * w ^ 5

private lemma exists_cubefull_decomp (n : ℕ) (hn : 1 ≤ n) (hcub : cubefullPart n = n) :
    ∃ u v w : ℕ, 1 ≤ u ∧ 1 ≤ v ∧ 1 ≤ w ∧ cubefullRepr u v w = n := by
  have hn0 : n ≠ 0 := by omega
  have h3 : ∀ p ∈ n.primeFactors, 3 ≤ n.factorization p := fun p hp ↦ by
    by_contra hlt
    have hp_prime := Nat.prime_of_mem_primeFactors hp
    have hnz : ∀ q ∈ n.primeFactors.filter (fun q ↦ 3 ≤ n.factorization q),
        q ^ n.factorization q ≠ 0 := fun q hq ↦
      pow_ne_zero _ (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1).ne_zero
    have hfac_cub : (cubefullPart n).factorization p = 0 := by
      rw [cubefullPart_def, Nat.factorization_prod hnz]
      simp only [Finsupp.coe_finsetSum, Finset.sum_apply]
      refine Finset.sum_eq_zero fun q hq ↦ ?_
      have hqp' := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1
      simp [Nat.Prime.factorization_pow hqp',
        show q ≠ p from fun heq ↦ hlt (heq ▸ (Finset.mem_filter.mp hq).2)]
    have h1 := (hp_prime.dvd_iff_one_le_factorization hn0).mp (Nat.dvd_of_mem_primeFactors hp)
    rw [hcub] at hfac_cub; omega
  have hsplit : ∀ e : ℕ, 3 ≤ e → ∃ a b c : ℕ, e = 3 * a + 4 * b + 5 * c := fun e he ↦ by
    rcases (by omega : e % 3 = 0 ∨ e % 3 = 1 ∨ e % 3 = 2) with h0 | h1 | h2
    · exact ⟨e / 3, 0, 0, by omega⟩
    · exact ⟨(e - 4) / 3, 1, 0, by omega⟩
    · exact ⟨(e - 5) / 3, 0, 1, by omega⟩
  choose fa fb fc hfabc using fun p : n.primeFactors ↦ hsplit (n.factorization p) (h3 p.1 p.2)
  refine ⟨∏ p : n.primeFactors, p.1 ^ fa p, ∏ p : n.primeFactors, p.1 ^ fb p,
    ∏ p : n.primeFactors, p.1 ^ fc p,
    Nat.one_le_iff_ne_zero.mpr (Nat.ne_of_gt <| Finset.prod_pos fun p _ ↦
      pow_pos (Nat.prime_of_mem_primeFactors p.2).pos _),
    Nat.one_le_iff_ne_zero.mpr (Nat.ne_of_gt <| Finset.prod_pos fun p _ ↦
      pow_pos (Nat.prime_of_mem_primeFactors p.2).pos _),
    Nat.one_le_iff_ne_zero.mpr (Nat.ne_of_gt <| Finset.prod_pos fun p _ ↦
      pow_pos (Nat.prime_of_mem_primeFactors p.2).pos _), ?_⟩
  rw [cubefullRepr]
  simp_rw [← Finset.prod_pow, ← pow_mul, ← Finset.prod_mul_distrib]
  conv_rhs => rw [Nat.prod_primeFactors_pow_factorization hn0]
  rw [← Finset.prod_coe_sort n.primeFactors (fun p ↦ p ^ n.factorization p)]
  refine Finset.prod_congr rfl fun p _ ↦ ?_
  rw [← pow_add, ← pow_add]
  congr 1; linarith [hfabc p]

private lemma summable_inv_cubefull_rpow {α : ℝ} (hα : 1 / 3 < α) :
    Summable fun b₃ : ℕ ↦
      if 1 ≤ b₃ ∧ cubefullPart b₃ = b₃ then ((b₃ : ℝ) ^ α)⁻¹ else 0 := by
  have hu : Summable fun u : ℕ ↦ if 1 ≤ u then ((u : ℝ) ^ (3 * α))⁻¹ else 0 :=
    (Real.summable_nat_rpow_inv (p := 3 * α) |>.mpr (by linarith)).of_nonneg_of_le
      (fun _ ↦ by positivity) fun u ↦ by split_ifs <;> first | exact le_rfl | positivity
  have hv : Summable fun v : ℕ ↦ if 1 ≤ v then ((v : ℝ) ^ (4 * α))⁻¹ else 0 :=
    (Real.summable_nat_rpow_inv (p := 4 * α) |>.mpr (by linarith)).of_nonneg_of_le
      (fun _ ↦ by positivity) fun v ↦ by split_ifs <;> first | exact le_rfl | positivity
  have hw : Summable fun w : ℕ ↦ if 1 ≤ w then ((w : ℝ) ^ (5 * α))⁻¹ else 0 :=
    (Real.summable_nat_rpow_inv (p := 5 * α) |>.mpr (by linarith)).of_nonneg_of_le
      (fun _ ↦ by positivity) fun w ↦ by split_ifs <;> first | exact le_rfl | positivity
  have htriple : Summable fun t : ℕ × ℕ × ℕ ↦
      if 1 ≤ t.1 ∧ 1 ≤ t.2.1 ∧ 1 ≤ t.2.2 then ((cubefullRepr t.1 t.2.1 t.2.2 : ℝ) ^ α)⁻¹
      else 0 := by
    have hprod := hu.mul_of_nonneg (hv.mul_of_nonneg hw (fun _ ↦ by positivity)
      (fun _ ↦ by positivity)) (fun _ ↦ by positivity) (fun _ ↦ by positivity)
    refine hprod.of_nonneg_of_le (fun _ ↦ by positivity) fun ⟨u, v, w⟩ ↦ ?_
    by_cases h : 1 ≤ u ∧ 1 ≤ v ∧ 1 ≤ w
    · rw [ite_eq_left h, ite_eq_left h.1, ite_eq_left h.2.1, ite_eq_left h.2.2]
      rw [cubefullRepr, Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Nat.cast_pow,
        Real.mul_rpow (by positivity) (by positivity),
        Real.mul_rpow (by positivity) (by positivity),
        ← Real.rpow_natCast (u : ℝ) 3, ← Real.rpow_natCast (v : ℝ) 4,
        ← Real.rpow_natCast (w : ℝ) 5,
        ← Real.rpow_mul (Nat.cast_nonneg _), ← Real.rpow_mul (Nat.cast_nonneg _),
        ← Real.rpow_mul (Nat.cast_nonneg _)]
      simp only [Nat.cast_ofNat, mul_inv_rev]; ring_nf; exact le_rfl
    · rw [ite_eq_right h]; positivity
  let f : {b₃ : ℕ // 1 ≤ b₃ ∧ cubefullPart b₃ = b₃} → ℕ × ℕ × ℕ := fun b₃ ↦
    let hEx := exists_cubefull_decomp b₃.1 b₃.2.1 b₃.2.2
    (Classical.choose hEx, Classical.choose (Classical.choose_spec hEx),
      Classical.choose (Classical.choose_spec (Classical.choose_spec hEx)))
  have hf_inj : Function.Injective f := fun b₁ b₂ heq ↦ by
    have h1 := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec
      (exists_cubefull_decomp b₁.1 b₁.2.1 b₁.2.2)))
    have h2 := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec
      (exists_cubefull_decomp b₂.1 b₂.2.1 b₂.2.2)))
    have hre := congrArg (fun t : ℕ × ℕ × ℕ ↦ cubefullRepr t.1 t.2.1 t.2.2) heq
    dsimp only [f] at hre
    exact Subtype.ext (h1.2.2.2.symm.trans (hre.trans h2.2.2.2))
  have hsub : Summable fun b₃ : {b₃ : ℕ // 1 ≤ b₃ ∧ cubefullPart b₃ = b₃} ↦
      ((b₃.1 : ℝ) ^ α)⁻¹ := by
    refine (htriple.comp_injective hf_inj).congr fun b₃ ↦ ?_
    have hsp := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec
      (exists_cubefull_decomp b₃.1 b₃.2.1 b₃.2.2)))
    dsimp only [Function.comp_def, f]
    rw [ite_eq_left ⟨hsp.1, hsp.2.1, hsp.2.2.1⟩, hsp.2.2.2]
  let S : Set ℕ := {b₃ : ℕ | 1 ≤ b₃ ∧ cubefullPart b₃ = b₃}
  have hsub' : Summable ((fun b₃ : ℕ ↦ ((b₃ : ℝ) ^ α)⁻¹) ∘ (Subtype.val : S → ℕ)) := hsub
  rw [summable_subtype_iff_indicator] at hsub'
  refine hsub'.congr fun b₃ ↦ ?_
  simp only [Set.indicator_apply, S, Set.mem_ofPred_eq]

/-- Dyadic bound for level $1$: for any $\varepsilon > 0$,
$\sum_{M \le b < 2M} b^{-6} |S^+_{\mathbf{0}}(b; 1)| \ll_\varepsilon M^{-2/3 + \varepsilon}$. -/
theorem exists_sum_Ico_sixCubesLocalSum_one_le {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ {M : ℕ}, 1 ≤ M →
      ∑ b ∈ Finset.Ico M (2 * M), ((b : ℝ) ^ 6)⁻¹ * |sixCubesLocalSum b 1| ≤
        C * (M : ℝ) ^ (-(2 : ℝ) / 3 + ε) := by
  set η : ℝ := min (ε / 2) (1 / 6)
  have hη : 0 < η := lt_min (by positivity) (by norm_num)
  have hη_le : η ≤ 1 / 6 := min_le_right _ _
  have hα : 0 < 2 / 3 - 2 * η := by linarith
  obtain ⟨C₀, hC₀, hdiv_bound⟩ :=
    TauCeti.exists_pos_card_divisors_le_rpow (by linarith : 0 < η / 10)
  have hsum_b₁ : Summable fun b₁ : ℕ ↦ ((b₁ : ℝ) ^ (4 / 3 + η))⁻¹ :=
    Real.summable_nat_rpow_inv.mpr (by linarith)
  have hsum_b₃ : Summable fun b₃ : ℕ ↦
      if 1 ≤ b₃ ∧ cubefullPart b₃ = b₃ then ((b₃ : ℝ) ^ (1 / 3 + η))⁻¹ else 0 :=
    summable_inv_cubefull_rpow (by linarith)
  set S₁ : ℝ := ∑' b₁ : ℕ, ((b₁ : ℝ) ^ (4 / 3 + η))⁻¹
  set S₃ : ℝ := ∑' b₃ : ℕ,
    if 1 ≤ b₃ ∧ cubefullPart b₃ = b₃ then ((b₃ : ℝ) ^ (1 / 3 + η))⁻¹ else 0
  have hS₁_pos : 0 < S₁ := lt_of_lt_of_le (by norm_num : (0 : ℝ) < (((1 : ℕ) : ℝ) ^ (4 / 3 + η))⁻¹)
    (hsum_b₁.le_tsum 1 fun _ _ ↦ by positivity)
  have hS₃_pos : 0 < S₃ := lt_of_lt_of_le (by
      rw [ite_eq_left ⟨le_rfl, cubefullPart_one⟩]; norm_num :
      (0 : ℝ) < if 1 ≤ (1 : ℕ) ∧ cubefullPart 1 = 1 then
        (((1 : ℕ) : ℝ) ^ (1 / 3 + η))⁻¹ else 0)
    (hsum_b₃.le_tsum 1 fun _ _ ↦ by positivity)
  refine ⟨C₀ ^ 10 * S₁ * S₃, by positivity, fun {M} hM ↦ ?_⟩
  have hM_pos : (0 : ℝ) < M := by exact_mod_cast hM
  have hterm : ∀ b ∈ Finset.Ico M (2 * M),
      ((b : ℝ) ^ 6)⁻¹ * |sixCubesLocalSum b 1| ≤
      C₀ ^ 10 * (M : ℝ) ^ (-(2 : ℝ) / 3 + 2 * η) *
        ((((b / cubefullPart b : ℕ) : ℝ) ^ (4 / 3 + η))⁻¹ *
          (if 1 ≤ cubefullPart b ∧ cubefullPart (cubefullPart b) = cubefullPart b then
            ((cubefullPart b : ℝ) ^ (1 / 3 + η))⁻¹ else 0)) := fun b hb ↦ by
    have hb1 : 1 ≤ b := hM.trans (Finset.mem_Ico.mp hb).1
    have hMb : (M : ℝ) ≤ (b : ℝ) := by exact_mod_cast (Finset.mem_Ico.mp hb).1
    set b₃ := cubefullPart b; set b₁ := b / b₃
    have hb₃_pos : 1 ≤ b₃ := cubefullPart_pos b
    have hb₃_dvd : b₃ ∣ b := cubefullPart_dvd b
    have hb₁_pos : 1 ≤ b₁ := Nat.div_pos (Nat.le_of_dvd hb1 hb₃_dvd) hb₃_pos
    have hb_eq : (b : ℝ) = (b₁ : ℝ) * (b₃ : ℝ) := by
      exact_mod_cast (Nat.div_mul_cancel hb₃_dvd).symm
    have hb_pos : (0 : ℝ) < b := by exact_mod_cast hb1
    have hb₁_rpos : (0 : ℝ) < b₁ := by exact_mod_cast hb₁_pos
    have hb₃_rpos : (0 : ℝ) < b₃ := by exact_mod_cast hb₃_pos
    have hcard_rpow : (729 : ℝ) ^ b.primeFactors.card ≤ C₀ ^ 10 * (b : ℝ) ^ η := by
      have h2 : (2 : ℕ) ^ b.primeFactors.card ≤ b.divisors.card :=
        Nat.two_pow_card_primeFactors_le_card_divisors (by omega)
      calc (729 : ℝ) ^ b.primeFactors.card
          ≤ (1024 : ℝ) ^ b.primeFactors.card := pow_le_pow_left₀ (by norm_num) (by norm_num) _
        _ = ((2 : ℝ) ^ b.primeFactors.card) ^ 10 := by
            rw [show (1024 : ℝ) = (2 : ℝ) ^ 10 by norm_num, ← pow_mul, mul_comm, pow_mul]
        _ ≤ (b.divisors.card : ℝ) ^ 10 := pow_le_pow_left₀ (by positivity) (by exact_mod_cast h2) 10
        _ ≤ (C₀ * (b : ℝ) ^ (η / 10)) ^ 10 := pow_le_pow_left₀ (by positivity) (hdiv_bound b) 10
        _ = C₀ ^ 10 * (b : ℝ) ^ η := by
            rw [mul_pow, ← Real.rpow_natCast ((b : ℝ) ^ (η / 10)) 10, ← Real.rpow_mul hb_pos.le]
            congr 2; push_cast; ring
    have hb_rpow_le : (b : ℝ) ^ η * ((b₁ : ℝ)⁻¹ ^ 2 * (b₃ : ℝ)⁻¹) =
        (b : ℝ) ^ (-(2 : ℝ) / 3 + 2 * η) *
          (((b₁ : ℝ) ^ (4 / 3 + η))⁻¹ * ((b₃ : ℝ) ^ (1 / 3 + η))⁻¹) := by
      have hlhs : (b : ℝ) ^ η * ((b₁ : ℝ)⁻¹ ^ 2 * (b₃ : ℝ)⁻¹) =
          (b₁ : ℝ) ^ (-(2 : ℝ) + η) * (b₃ : ℝ) ^ (-(1 : ℝ) + η) := by
        rw [hb_eq, Real.mul_rpow hb₁_rpos.le hb₃_rpos.le,
          show ((b₁ : ℝ)⁻¹ ^ 2) = (b₁ : ℝ) ^ (-2 : ℝ) by
            rw [Real.rpow_neg hb₁_rpos.le, Real.rpow_two, inv_pow],
          show ((b₃ : ℝ)⁻¹) = (b₃ : ℝ) ^ (-1 : ℝ) by rw [Real.rpow_neg_one],
          show (b₁ : ℝ) ^ η * (b₃ : ℝ) ^ η * ((b₁ : ℝ) ^ (-2 : ℝ) * (b₃ : ℝ) ^ (-1 : ℝ)) =
            ((b₁ : ℝ) ^ η * (b₁ : ℝ) ^ (-2 : ℝ)) * ((b₃ : ℝ) ^ η * (b₃ : ℝ) ^ (-1 : ℝ)) by ring,
          ← Real.rpow_add hb₁_rpos, ← Real.rpow_add hb₃_rpos]
        congr 2 <;> ring
      have hrhs : (b : ℝ) ^ (-(2 : ℝ) / 3 + 2 * η) *
          (((b₁ : ℝ) ^ (4 / 3 + η))⁻¹ * ((b₃ : ℝ) ^ (1 / 3 + η))⁻¹) =
          (b₁ : ℝ) ^ (-(2 : ℝ) + η) * (b₃ : ℝ) ^ (-(1 : ℝ) + η) := by
        rw [hb_eq, Real.mul_rpow hb₁_rpos.le hb₃_rpos.le, ← Real.rpow_neg hb₁_rpos.le,
          ← Real.rpow_neg hb₃_rpos.le,
          show (b₁ : ℝ) ^ (-(2 : ℝ) / 3 + 2 * η) * (b₃ : ℝ) ^ (-(2 : ℝ) / 3 + 2 * η) *
              ((b₁ : ℝ) ^ (-(4 / 3 + η)) * (b₃ : ℝ) ^ (-(1 / 3 + η))) =
            ((b₁ : ℝ) ^ (-(2 : ℝ) / 3 + 2 * η) * (b₁ : ℝ) ^ (-(4 / 3 + η))) *
              ((b₃ : ℝ) ^ (-(2 : ℝ) / 3 + 2 * η) * (b₃ : ℝ) ^ (-(1 / 3 + η))) by ring,
          ← Real.rpow_add hb₁_rpos, ← Real.rpow_add hb₃_rpos]
        congr 2 <;> ring
      exact hlhs.trans hrhs.symm
    have hpow_le : (b : ℝ) ^ (-(2 : ℝ) / 3 + 2 * η) ≤ (M : ℝ) ^ (-(2 : ℝ) / 3 + 2 * η) :=
      Real.rpow_le_rpow_of_nonpos hM_pos hMb (by linarith)
    have hinv_eq : ((b : ℝ) ^ 6)⁻¹ * |sixCubesLocalSum b 1| = invSixCubesLocalSumOne b := by
      rw [abs_of_nonneg (sixCubesLocalSum_nonneg b 1)]
      simp [invSixCubesLocalSumOne, show b ≠ 0 by omega]
    have hsplit := cubefull_split_bound b hb1
    dsimp only at hsplit
    rw [hinv_eq, ite_eq_left ⟨hb₃_pos, cubefullPart_idem b⟩]
    calc invSixCubesLocalSumOne b
        ≤ 729 ^ b.primeFactors.card * ((b₁ : ℝ)⁻¹ ^ 2 * (b₃ : ℝ)⁻¹) := hsplit
      _ ≤ (C₀ ^ 10 * (b : ℝ) ^ η) * ((b₁ : ℝ)⁻¹ ^ 2 * (b₃ : ℝ)⁻¹) := by gcongr
      _ = C₀ ^ 10 * ((b : ℝ) ^ η * ((b₁ : ℝ)⁻¹ ^ 2 * (b₃ : ℝ)⁻¹)) := by ring
      _ = C₀ ^ 10 * ((b : ℝ) ^ (-(2 : ℝ) / 3 + 2 * η) *
            (((b₁ : ℝ) ^ (4 / 3 + η))⁻¹ * ((b₃ : ℝ) ^ (1 / 3 + η))⁻¹)) := by rw [hb_rpow_le]
      _ ≤ C₀ ^ 10 * ((M : ℝ) ^ (-(2 : ℝ) / 3 + 2 * η) *
            (((b₁ : ℝ) ^ (4 / 3 + η))⁻¹ * ((b₃ : ℝ) ^ (1 / 3 + η))⁻¹)) := by gcongr
      _ = C₀ ^ 10 * (M : ℝ) ^ (-(2 : ℝ) / 3 + 2 * η) *
            (((b₁ : ℝ) ^ (4 / 3 + η))⁻¹ * ((b₃ : ℝ) ^ (1 / 3 + η))⁻¹) := by ring
  let φ : ℕ → ℕ × ℕ := fun b ↦ (b / cubefullPart b, cubefullPart b)
  have hφ_inj : Set.InjOn φ (Finset.Ico M (2 * M) : Set ℕ) := fun a _ b _ heq ↦ by
    rw [← Nat.div_mul_cancel (cubefullPart_dvd a), ← Nat.div_mul_cancel (cubefullPart_dvd b)]
    exact congrArg (fun p : ℕ × ℕ ↦ p.1 * p.2) heq
  have hsum_prod : Summable fun p : ℕ × ℕ ↦ ((p.1 : ℝ) ^ (4 / 3 + η))⁻¹ *
      (if 1 ≤ p.2 ∧ cubefullPart p.2 = p.2 then ((p.2 : ℝ) ^ (1 / 3 + η))⁻¹ else 0) :=
    hsum_b₁.mul_of_nonneg hsum_b₃ (fun _ ↦ by positivity) (fun _ ↦ by positivity)
  have hsum_bound : ∑ b ∈ Finset.Ico M (2 * M),
        (((b / cubefullPart b : ℕ) : ℝ) ^ (4 / 3 + η))⁻¹ *
          (if 1 ≤ cubefullPart b ∧ cubefullPart (cubefullPart b) = cubefullPart b then
            ((cubefullPart b : ℝ) ^ (1 / 3 + η))⁻¹ else 0) ≤ S₁ * S₃ := by
    let G : ℕ × ℕ → ℝ := fun p ↦ ((p.1 : ℝ) ^ (4 / 3 + η))⁻¹ *
      (if 1 ≤ p.2 ∧ cubefullPart p.2 = p.2 then ((p.2 : ℝ) ^ (1 / 3 + η))⁻¹ else 0)
    have hG_nn : ∀ p : ℕ × ℕ, 0 ≤ G p := fun _ ↦ by dsimp [G]; positivity
    calc ∑ b ∈ Finset.Ico M (2 * M), G (φ b)
        = ∑ p ∈ (Finset.Ico M (2 * M)).image φ, G p :=
          (Finset.sum_image (fun a ha b hb heq ↦ hφ_inj ha hb heq)).symm
      _ ≤ ∑' p : ℕ × ℕ, G p := hsum_prod.sum_le_tsum _ fun p _ ↦ hG_nn p
      _ = S₁ * S₃ := (hsum_b₁.tsum_mul_tsum hsum_b₃ hsum_prod).symm
  calc ∑ b ∈ Finset.Ico M (2 * M), ((b : ℝ) ^ 6)⁻¹ * |sixCubesLocalSum b 1|
      ≤ C₀ ^ 10 * (M : ℝ) ^ (-(2 : ℝ) / 3 + 2 * η) * (S₁ * S₃) :=
        (Finset.sum_le_sum hterm).trans (by rw [← Finset.mul_sum]; gcongr)
    _ = C₀ ^ 10 * S₁ * S₃ * (M : ℝ) ^ (-(2 : ℝ) / 3 + 2 * η) := by ring
    _ ≤ C₀ ^ 10 * S₁ * S₃ * (M : ℝ) ^ (-(2 : ℝ) / 3 + ε) := by
        gcongr
        · exact_mod_cast hM
        · linarith [min_le_left (ε / 2) (1 / 6)]

private lemma sum_biUnion_le_of_nonneg {α β : Type*} [DecidableEq β]
    (s : Finset α) (t : α → Finset β) (f : β → ℝ) (hf : ∀ x, 0 ≤ f x) :
    ∑ x ∈ s.biUnion t, f x ≤ ∑ a ∈ s, ∑ x ∈ t a, f x := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    have hunion : ∑ x ∈ t a ∪ s.biUnion t, f x ≤
        ∑ x ∈ t a, f x + ∑ x ∈ s.biUnion t, f x := by
      have h := Finset.sum_union_inter (s₁ := t a) (s₂ := s.biUnion t) (f := f)
      have hinter : 0 ≤ ∑ x ∈ t a ∩ s.biUnion t, f x := Finset.sum_nonneg fun x _ ↦ hf x
      linarith
    exact hunion.trans (add_le_add le_rfl ih)

private lemma sum_Ico_sixCubesLocalSum_one_sub_interval_le {C η : ℝ} (_hη : 0 < η)
    (hη_lt : η < 2 / 3) (hbound : ∀ {M : ℕ}, 1 ≤ M →
      ∑ b ∈ Finset.Ico M (2 * M), ((b : ℝ) ^ 6)⁻¹ * |sixCubesLocalSum b 1| ≤
        C * (M : ℝ) ^ (-(2 : ℝ) / 3 + η))
    {A B : ℕ} (hA : 1 ≤ A) :
    ∑ b ∈ Finset.Ico A B, ((b : ℝ) ^ 6)⁻¹ * |sixCubesLocalSum b 1| ≤
      (C / (1 - (2 : ℝ) ^ (-(2 : ℝ) / 3 + η))) * (A : ℝ) ^ (-(2 : ℝ) / 3 + η) := by
  have hr : (2 : ℝ) ^ (-(2 : ℝ) / 3 + η) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hden : 0 < 1 - (2 : ℝ) ^ (-(2 : ℝ) / 3 + η) := sub_pos.mpr hr
  have hC0 : 0 ≤ C := by
    have hs : (0 : ℝ) ≤ ∑ b ∈ Finset.Ico (1 : ℕ) 2, ((b : ℝ) ^ 6)⁻¹ * |sixCubesLocalSum b 1| :=
      Finset.sum_nonneg fun _ _ ↦ by positivity
    simpa using hs.trans (hbound (M := 1) le_rfl)
  obtain ⟨K, hK⟩ : ∃ K : ℕ, B ≤ 2 ^ K * A :=
    ⟨B, (Nat.le_mul_of_pos_right B hA).trans (Nat.mul_le_mul_right A Nat.lt_two_pow_self.le)⟩
  have hsub : Finset.Ico A B ⊆
      (Finset.range K).biUnion (fun k ↦ Finset.Ico (2 ^ k * A) (2 * (2 ^ k * A))) := by
    intro b hb
    obtain ⟨hbA, hbB⟩ := Finset.mem_Ico.mp hb
    have hb_lt : b < 2 ^ K * A := hbB.trans_le hK
    have hpow : ∃ k < K, 2 ^ k * A ≤ b ∧ b < 2 ^ (k + 1) * A := by
      clear hbB hK
      induction K with
      | zero => simp at hb_lt; omega
      | succ K ih =>
        by_cases hlt : b < 2 ^ K * A
        · obtain ⟨k, hk, h1, h2⟩ := ih hlt; exact ⟨k, Nat.lt_succ_of_lt hk, h1, h2⟩
        · exact ⟨K, Nat.lt_succ_self K, not_lt.mp hlt, hb_lt⟩
    obtain ⟨k, hkK, hk1, hk2⟩ := hpow
    exact Finset.mem_biUnion.mpr ⟨k, Finset.mem_range.mpr hkK,
      Finset.mem_Ico.mpr ⟨hk1, by simpa [pow_succ', mul_assoc] using hk2⟩⟩
  calc ∑ b ∈ Finset.Ico A B, ((b : ℝ) ^ 6)⁻¹ * |sixCubesLocalSum b 1|
      ≤ ∑ b ∈ (Finset.range K).biUnion (fun k ↦ Finset.Ico (2 ^ k * A) (2 * (2 ^ k * A))),
          ((b : ℝ) ^ 6)⁻¹ * |sixCubesLocalSum b 1| :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity
    _ ≤ ∑ k ∈ Finset.range K,
          ∑ b ∈ Finset.Ico (2 ^ k * A) (2 * (2 ^ k * A)),
            ((b : ℝ) ^ 6)⁻¹ * |sixCubesLocalSum b 1| :=
        sum_biUnion_le_of_nonneg _ _ _ fun _ ↦ by positivity
    _ ≤ ∑ k ∈ Finset.range K, C * ((2 ^ k * A : ℕ) : ℝ) ^ (-(2 : ℝ) / 3 + η) :=
        Finset.sum_le_sum fun k _ ↦ hbound (Nat.mul_pos Nat.one_le_two_pow hA)
    _ = (C * (A : ℝ) ^ (-(2 : ℝ) / 3 + η)) *
          ∑ k ∈ Finset.range K, ((2 : ℝ) ^ (-(2 : ℝ) / 3 + η)) ^ k := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat,
          Real.mul_rpow (by positivity) (by positivity),
          ← Real.rpow_natCast (2 : ℝ) k, ← Real.rpow_mul (by positivity),
          ← Real.rpow_natCast ((2 : ℝ) ^ (-(2 : ℝ) / 3 + η)) k,
          ← Real.rpow_mul (by positivity)]
        ring_nf
    _ ≤ (C * (A : ℝ) ^ (-(2 : ℝ) / 3 + η)) * (1 - (2 : ℝ) ^ (-(2 : ℝ) / 3 + η))⁻¹ := by
        gcongr
        rw [geom_sum_eq hr.ne, ← neg_div_neg_eq, neg_sub, neg_sub, div_eq_mul_inv]
        exact mul_le_of_le_one_left (inv_nonneg.mpr hden.le)
          (sub_le_self 1 (pow_nonneg (by positivity) K))
    _ = (C / (1 - (2 : ℝ) ^ (-(2 : ℝ) / 3 + η))) * (A : ℝ) ^ (-(2 : ℝ) / 3 + η) := by
        rw [div_eq_mul_inv]; ring

/-- Divisor-weighted dyadic bound in Lemma 2.4:
$d \sum_{a \mid d,\, N \le a b < 2N} b^{-6} |S^+_{\mathbf{0}}(b; 1)| \ll_\varepsilon
d^{5/3} N^{-2/3 + \varepsilon}$. -/
theorem exists_sum_Ico_sixCubesLocalSum_divisor_le {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ {N d : ℕ}, 1 ≤ N → 1 ≤ d →
      (d : ℝ) * ∑ p ∈ (d.divisors ×ˢ Finset.Ico 1 (2 * N)).filter
          (fun p ↦ N ≤ p.1 * p.2 ∧ p.1 * p.2 < 2 * N),
        ((p.2 : ℝ) ^ 6)⁻¹ * |sixCubesLocalSum p.2 1| ≤
        C * (d : ℝ) ^ ((5 : ℝ) / 3) * (N : ℝ) ^ (-(2 : ℝ) / 3 + ε) := by
  set η : ℝ := min (ε / 2) (1 / 12)
  have hη : 0 < η := lt_min (by positivity) (by norm_num)
  have hη_lt : η < 2 / 3 := (min_le_right _ _).trans_lt (by norm_num)
  obtain ⟨C₁, hC₁, h1⟩ := exists_sum_Ico_sixCubesLocalSum_one_le hη
  obtain ⟨C₂, hC₂, hdiv⟩ := TauCeti.exists_pos_card_divisors_le_rpow hη
  have hr : (2 : ℝ) ^ (-(2 : ℝ) / 3 + η) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hden : 0 < 1 - (2 : ℝ) ^ (-(2 : ℝ) / 3 + η) := sub_pos.mpr hr
  set C₁' : ℝ := C₁ / (1 - (2 : ℝ) ^ (-(2 : ℝ) / 3 + η))
  refine ⟨C₁' * C₂, mul_pos (div_pos hC₁ hden) hC₂, fun {N d} hN hd ↦ ?_⟩
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast hN
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast hd
  let S := (d.divisors ×ˢ Finset.Ico 1 (2 * N)).filter
    (fun p ↦ N ≤ p.1 * p.2 ∧ p.1 * p.2 < 2 * N)
  have hfiber : ∑ p ∈ S, ((p.2 : ℝ) ^ 6)⁻¹ * |sixCubesLocalSum p.2 1| =
      ∑ a ∈ d.divisors, ∑ p ∈ S.filter (fun p ↦ p.1 = a),
        ((p.2 : ℝ) ^ 6)⁻¹ * |sixCubesLocalSum p.2 1| :=
    (Finset.sum_fiberwise_of_maps_to (g := Prod.fst) (t := d.divisors)
      (fun p hp ↦ (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1) _).symm
  have ha_bound : ∀ a ∈ d.divisors,
      ∑ p ∈ S.filter (fun p ↦ p.1 = a), ((p.2 : ℝ) ^ 6)⁻¹ * |sixCubesLocalSum p.2 1| ≤
        C₁' * (d : ℝ) ^ ((2 : ℝ) / 3 - η) * (N : ℝ) ^ (-(2 : ℝ) / 3 + η) := fun a ha ↦ by
    have ha1 : 1 ≤ a := Nat.pos_of_mem_divisors ha
    have ha_le_d : a ≤ d := Nat.divisor_le ha
    have ha_rpos : (0 : ℝ) < a := by exact_mod_cast ha1
    let A : ℕ := max 1 ((N + a - 1) / a)
    have hA1 : 1 ≤ A := le_max_left _ _
    have hAN : (N : ℝ) / (a : ℝ) ≤ (A : ℝ) := by
      have hceil_le : N ≤ a * ((N + a - 1) / a) := by
        have h := Nat.lt_div_mul_add (a := N + a - 1) (b := a) ha1
        rw [mul_comm] at h; omega
      calc (N : ℝ) / (a : ℝ)
          ≤ ((a * ((N + a - 1) / a) : ℕ) : ℝ) / (a : ℝ) := by gcongr
        _ = (((N + a - 1) / a : ℕ) : ℝ) := by rw [Nat.cast_mul]; field_simp
        _ ≤ (A : ℝ) := by exact_mod_cast le_max_right 1 _
    have hmap : ∑ p ∈ S.filter (fun p ↦ p.1 = a), ((p.2 : ℝ) ^ 6)⁻¹ * |sixCubesLocalSum p.2 1| ≤
        ∑ b ∈ Finset.Ico A (2 * N), ((b : ℝ) ^ 6)⁻¹ * |sixCubesLocalSum b 1| := by
      refine Finset.sum_le_sum_of_injOn Prod.snd ?_ ?_ (fun _ _ ↦ le_rfl)
        (fun _ _ _ ↦ by positivity)
      · intro p₁ hp₁ p₂ hp₂ h
        simp only [Finset.mem_coe, Finset.mem_filter] at hp₁ hp₂
        exact Prod.ext (hp₁.2.trans hp₂.2.symm) h
      · intro b hb
        obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hb
        simp only [Finset.mem_filter, S, Finset.mem_product, Finset.mem_Ico] at hp ⊢
        refine ⟨max_le hp.1.1.2.1 ?_, hp.1.1.2.2⟩
        rw [Nat.div_le_iff_le_mul_add_pred ha1]
        have hN_le : N ≤ a * p.2 := hp.2 ▸ hp.1.2.1
        omega
    have hmul_div : ((N : ℝ) / (a : ℝ)) ^ (-(2 : ℝ) / 3 + η) =
        (a : ℝ) ^ ((2 : ℝ) / 3 - η) * (N : ℝ) ^ (-(2 : ℝ) / 3 + η) := by
      rw [Real.div_rpow hN_pos.le ha_rpos.le, div_eq_mul_inv, ← Real.rpow_neg ha_rpos.le,
        mul_comm, show -(-(2 : ℝ) / 3 + η) = (2 : ℝ) / 3 - η by ring]
    refine hmap.trans ((sum_Ico_sixCubesLocalSum_one_sub_interval_le hη hη_lt h1 hA1).trans ?_)
    calc C₁' * (A : ℝ) ^ (-(2 : ℝ) / 3 + η)
        ≤ C₁' * ((N : ℝ) / (a : ℝ)) ^ (-(2 : ℝ) / 3 + η) :=
          mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_nonpos (div_pos hN_pos ha_rpos) hAN (by linarith))
            (div_pos hC₁ hden).le
      _ = C₁' * (a : ℝ) ^ ((2 : ℝ) / 3 - η) * (N : ℝ) ^ (-(2 : ℝ) / 3 + η) := by
          rw [hmul_div]; ring
      _ ≤ C₁' * (d : ℝ) ^ ((2 : ℝ) / 3 - η) * (N : ℝ) ^ (-(2 : ℝ) / 3 + η) := by
          gcongr
  calc (d : ℝ) * ∑ p ∈ S, ((p.2 : ℝ) ^ 6)⁻¹ * |sixCubesLocalSum p.2 1|
      = (d : ℝ) * ∑ a ∈ d.divisors, ∑ p ∈ S.filter (fun p ↦ p.1 = a),
          ((p.2 : ℝ) ^ 6)⁻¹ * |sixCubesLocalSum p.2 1| := by rw [hfiber]
    _ ≤ (d : ℝ) * ∑ _a ∈ d.divisors,
          C₁' * (d : ℝ) ^ ((2 : ℝ) / 3 - η) * (N : ℝ) ^ (-(2 : ℝ) / 3 + η) := by
        gcongr with a ha; exact ha_bound a ha
    _ = (d : ℝ) * (d.divisors.card : ℝ) * C₁' * (d : ℝ) ^ ((2 : ℝ) / 3 - η) *
          (N : ℝ) ^ (-(2 : ℝ) / 3 + η) := by simp [Finset.sum_const, nsmul_eq_mul]; ring
    _ ≤ (d : ℝ) * (C₂ * (d : ℝ) ^ η) * C₁' * (d : ℝ) ^ ((2 : ℝ) / 3 - η) *
          (N : ℝ) ^ (-(2 : ℝ) / 3 + η) := by gcongr; exact hdiv d
    _ = C₁' * C₂ * ((d : ℝ) * ((d : ℝ) ^ η * (d : ℝ) ^ ((2 : ℝ) / 3 - η))) *
          (N : ℝ) ^ (-(2 : ℝ) / 3 + η) := by ring
    _ = C₁' * C₂ * (d : ℝ) ^ ((5 : ℝ) / 3) * (N : ℝ) ^ (-(2 : ℝ) / 3 + η) := by
        rw [← Real.rpow_add hd_pos, show η + ((2 : ℝ) / 3 - η) = (2 : ℝ) / 3 by ring,
          ← Real.rpow_one_add' hd_pos.le (by norm_num : (1 : ℝ) + (2 : ℝ) / 3 ≠ 0),
          show (1 : ℝ) + (2 : ℝ) / 3 = (5 : ℝ) / 3 by norm_num]
    _ ≤ C₁' * C₂ * (d : ℝ) ^ ((5 : ℝ) / 3) * (N : ℝ) ^ (-(2 : ℝ) / 3 + ε) := by
        gcongr
        · exact_mod_cast hN
        · linarith [min_le_left (ε / 2) (1 / 12)]

/-- Dyadic bound for `sixCubesLocalSum`: for every $\varepsilon > 0$, there exists $C > 0$ such
that for all integers $N, d \ge 1$,
$\sum_{N \le n < 2N} n^{-6} |S^+_{\mathbf{0}}(n; d)| \le C d^{5/3} N^{-2/3 + \varepsilon}$. -/
theorem exists_sum_Ico_sixCubesLocalSum_le {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ {N d : ℕ}, 1 ≤ N → 1 ≤ d →
      ∑ n ∈ Finset.Ico N (2 * N), ((n : ℝ) ^ 6)⁻¹ * |sixCubesLocalSum n d| ≤
        C * (d : ℝ) ^ ((5 : ℝ) / 3) * (N : ℝ) ^ (-(2 : ℝ) / 3 + ε) := by
  obtain ⟨C, hC, hbound⟩ := exists_sum_Ico_sixCubesLocalSum_divisor_le hε
  exact ⟨C, hC, fun hN hd ↦ (sum_Ico_sixCubesLocalSum_le_divisor_sum hN hd).trans (hbound hN hd)⟩

/-! ### 2. Convergence of $p$-adic Densities and the Singular Series (Eqs. (2.6), (2.8)) -/

/-- Absolute convergence of $\sum_{n \ge 1} n^{-6} |S^+_{\mathbf{0}}(n; d)|$ for every $d \ge 1$.
-/
theorem summable_abs_sixCubesLocalSum {d : ℕ} (hd : 1 ≤ d) :
    Summable fun n : ℕ ↦ ((n : ℝ) ^ 6)⁻¹ * |sixCubesLocalSum n d| := by
  let f : ℕ → ℝ := fun n ↦ ((n : ℝ) ^ 6)⁻¹ * |sixCubesLocalSum n d|
  have hf_nn : ∀ n, 0 ≤ f n := fun _ ↦ by positivity
  obtain ⟨C, _, hdyad⟩ := exists_sum_Ico_sixCubesLocalSum_le (ε := (1 : ℝ) / 6) (by norm_num)
  have hgeom : Summable fun k : ℕ ↦ C * (d : ℝ) ^ ((5 : ℝ) / 3) * ((2 : ℝ) ^ (-(1 : ℝ) / 2)) ^ k :=
    (summable_geometric_of_lt_one (by positivity)
      (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num))).mul_left _
  refine summable_of_sum_range_le
      (c := ∑' k : ℕ, C * (d : ℝ) ^ ((5 : ℝ) / 3) * ((2 : ℝ) ^ (-(1 : ℝ) / 2)) ^ k) hf_nn
      fun N ↦ ?_
  have hsub : Finset.range N ⊆
      insert 0 ((Finset.range N).biUnion (fun k ↦ Finset.Ico (2 ^ k) (2 ^ (k + 1)))) := by
    intro n hn
    rcases eq_or_ne n 0 with rfl | hn0
    · exact Finset.mem_insert_self 0 _
    · apply Finset.mem_insert_of_mem
      have hltN : n < 2 ^ N := (Finset.mem_range.mp hn).trans Nat.lt_two_pow_self
      have hex : ∃ k < N, 2 ^ k ≤ n ∧ n < 2 ^ (k + 1) := by
        clear hn
        induction N with
        | zero => simp at hltN; omega
        | succ N ih =>
          by_cases hlt : n < 2 ^ N
          · obtain ⟨k, hk, h1, h2⟩ := ih hlt; exact ⟨k, Nat.lt_succ_of_lt hk, h1, h2⟩
          · exact ⟨N, Nat.lt_succ_self N, not_lt.mp hlt, hltN⟩
      obtain ⟨k, hk, hk1, hk2⟩ := hex
      exact Finset.mem_biUnion.mpr ⟨k, Finset.mem_range.mpr hk, Finset.mem_Ico.mpr ⟨hk1, hk2⟩⟩
  have hnot0 : 0 ∉ (Finset.range N).biUnion (fun k ↦ Finset.Ico (2 ^ k) (2 ^ (k + 1))) := by
    simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_Ico, not_exists, not_and]
    intro k _ hk
    have hpow : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    omega
  calc ∑ n ∈ Finset.range N, f n
      ≤ ∑ n ∈ insert 0 ((Finset.range N).biUnion (fun k ↦ Finset.Ico (2 ^ k) (2 ^ (k + 1)))),
          f n := Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ hf_nn _
    _ = f 0 + ∑ n ∈ (Finset.range N).biUnion (fun k ↦ Finset.Ico (2 ^ k) (2 ^ (k + 1))), f n :=
        Finset.sum_insert hnot0
    _ ≤ f 0 + ∑ k ∈ Finset.range N, ∑ n ∈ Finset.Ico (2 ^ k) (2 ^ (k + 1)), f n :=
        add_le_add le_rfl (sum_biUnion_le_of_nonneg _ _ _ hf_nn)
    _ = ∑ k ∈ Finset.range N, ∑ n ∈ Finset.Ico (2 ^ k) (2 ^ (k + 1)), f n := by simp [f]
    _ ≤ ∑ k ∈ Finset.range N, C * (d : ℝ) ^ ((5 : ℝ) / 3) * ((2 : ℝ) ^ (-(1 : ℝ) / 2)) ^ k := by
        refine Finset.sum_le_sum fun k _ ↦ ?_
        rw [show 2 ^ (k + 1) = 2 * 2 ^ k by ring]
        have hle := hdyad (N := 2 ^ k) (d := d) Nat.one_le_two_pow hd
        rw [show -(2 : ℝ) / 3 + (1 : ℝ) / 6 = -(1 : ℝ) / 2 by norm_num] at hle
        refine hle.trans_eq ?_
        rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast (2 : ℝ) k,
          ← Real.rpow_mul (by positivity), ← Real.rpow_natCast ((2 : ℝ) ^ (-(1 : ℝ) / 2)) k,
          ← Real.rpow_mul (by positivity)]
        ring_nf
    _ ≤ ∑' k : ℕ, C * (d : ℝ) ^ ((5 : ℝ) / 3) * ((2 : ℝ) ^ (-(1 : ℝ) / 2)) ^ k :=
        hgeom.sum_le_tsum _ fun _ _ ↦ by positivity

/-- Summability of $\sum_{n \ge 1} n^{-6} S^+_{\mathbf{0}}(n; d)$ for every $d \ge 1$. -/
theorem summable_sixCubesLocalSum {d : ℕ} (hd : 1 ≤ d) :
    Summable fun n : ℕ ↦ ((n : ℝ) ^ 6)⁻¹ * sixCubesLocalSum n d :=
  (summable_abs_sixCubesLocalSum hd).of_nonneg_of_le
    (fun n ↦ mul_nonneg (by positivity) (sixCubesLocalSum_nonneg n d))
    fun n ↦ by rw [abs_of_nonneg (sixCubesLocalSum_nonneg n d)]

private lemma summable_sixCubesLocalSum_primePow {p d : ℕ} (hp : p.Prime) :
    Summable fun j : ℕ ↦
      (((p ^ j : ℕ) : ℝ) ^ 6)⁻¹ * sixCubesLocalSum (p ^ j) (p ^ d.factorization p) :=
  (summable_sixCubesLocalSum (Nat.one_le_pow (d.factorization p) p hp.pos)).comp_injective
    (Nat.pow_right_injective hp.one_lt)

private lemma sixCubesPadicDensity_partial_eq_sum {p d l : ℕ} (hp : p.Prime) (hd : 1 ≤ d)
    (hl : d.factorization p ≤ l) :
    let _ : NeZero p := ⟨hp.ne_zero⟩
    ((p : ℝ) ^ (5 * l))⁻¹ *
        ((Finset.univ.filter fun x : Fin 6 → ZMod (p ^ l) ↦ sixCubesForm x = 0 ∧
          ZMod.castHom (Nat.gcd_dvd_left (p ^ l) d) (ZMod (Nat.gcd (p ^ l) d))
            (sumThreeCubes (firstThree x)) = 0 ∧
          ZMod.castHom (Nat.gcd_dvd_left (p ^ l) d) (ZMod (Nat.gcd (p ^ l) d))
            (sumThreeCubes (lastThree x)) = 0).card : ℝ) =
      ∑ j ∈ Finset.range (l + 1),
        (((p ^ j : ℕ) : ℝ) ^ 6)⁻¹ * sixCubesLocalSum (p ^ j) (p ^ d.factorization p) := by
  intro _
  classical
  have hgcd : Nat.gcd (p ^ l) d = p ^ d.factorization p := by
    refine Nat.eq_of_factorization_eq (Nat.gcd_ne_zero_left (pow_ne_zero l hp.ne_zero))
      (pow_ne_zero _ hp.ne_zero) fun q ↦ ?_
    rw [Nat.factorization_gcd (pow_ne_zero l hp.ne_zero) (by omega), Finsupp.inf_apply]
    by_cases hqp : q = p
    · subst hqp; simp [hp.factorization_pow, min_eq_right hl]
    · simp [hp.factorization_pow, hqp]
  have hdvd : p ^ d.factorization p ∣ p ^ l := Nat.pow_dvd_pow p hl
  have hcard_eq := sum_divisors_sixCubesLocalSum_eq_card (q := p ^ l) hdvd
  have hpow5 : ((p ^ l : ℕ) : ℝ) ^ 5 = (p : ℝ) ^ (5 * l) := by
    rw [Nat.cast_pow, ← pow_mul, mul_comm l 5]
  have hcast_eq : ∀ z : ZMod (p ^ l),
      (ZMod.castHom (Nat.gcd_dvd_left (p ^ l) d) (ZMod (Nat.gcd (p ^ l) d)) z = 0) ↔
      (ZMod.castHom hdvd (ZMod (p ^ d.factorization p)) z = 0) := fun z ↦ by
    conv_lhs => rw [← ZMod.natCast_zmod_val z]
    conv_rhs => rw [← ZMod.natCast_zmod_val z]
    simp only [map_natCast, ZMod.natCast_eq_zero_iff, hgcd]
  have hfilt_eq :
      (Finset.univ.filter fun x : Fin 6 → ZMod (p ^ l) ↦ sixCubesForm x = 0 ∧
          ZMod.castHom (Nat.gcd_dvd_left (p ^ l) d) (ZMod (Nat.gcd (p ^ l) d))
            (sumThreeCubes (firstThree x)) = 0 ∧
          ZMod.castHom (Nat.gcd_dvd_left (p ^ l) d) (ZMod (Nat.gcd (p ^ l) d))
            (sumThreeCubes (lastThree x)) = 0).card =
      (Finset.univ.filter fun x : Fin 6 → ZMod (p ^ l) ↦ sixCubesForm x = 0 ∧
          ZMod.castHom hdvd (ZMod (p ^ d.factorization p))
            (sumThreeCubes (firstThree x)) = 0 ∧
          ZMod.castHom hdvd (ZMod (p ^ d.factorization p))
            (sumThreeCubes (lastThree x)) = 0).card := by
    congr 1; ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hcast_eq]
  rw [hfilt_eq, ← hpow5, hcard_eq, Nat.divisors_prime_pow hp, Finset.sum_map]
  rfl

/-- Convergence of the $p$-adic density sequence (eq. `(2.6)`): for every prime $p$ and $d \ge 1$,
the normalized modular point count $p^{-5l} \#\{x \in (\mathbb{Z}/p^l\mathbb{Z})^6 \mid
F(x) = 0,\, \gcd(p^l, d) \mid F_0(y), F_0(z)\}$ tends to
$\sum_{j=0}^\infty p^{-6j} S^+_{\mathbf{0}}(p^j; p^{v_p(d)})$ as $l \to \infty$. -/
theorem tendsto_sixCubesPadicDensity {p d : ℕ} (hp : p.Prime) (hd : 1 ≤ d) :
    let _ : NeZero p := ⟨hp.ne_zero⟩
    Tendsto (fun l : ℕ ↦ ((p : ℝ) ^ (5 * l))⁻¹ *
        ((Finset.univ.filter fun x : Fin 6 → ZMod (p ^ l) ↦ sixCubesForm x = 0 ∧
          ZMod.castHom (Nat.gcd_dvd_left (p ^ l) d) (ZMod (Nat.gcd (p ^ l) d))
            (sumThreeCubes (firstThree x)) = 0 ∧
          ZMod.castHom (Nat.gcd_dvd_left (p ^ l) d) (ZMod (Nat.gcd (p ^ l) d))
            (sumThreeCubes (lastThree x)) = 0).card : ℝ)) atTop
      (𝓝 (∑' j : ℕ, (((p ^ j : ℕ) : ℝ) ^ 6)⁻¹ *
        sixCubesLocalSum (p ^ j) (p ^ d.factorization p))) := by
  intro _
  have hlim : Tendsto (fun l : ℕ ↦ ∑ j ∈ Finset.range (l + 1),
      (((p ^ j : ℕ) : ℝ) ^ 6)⁻¹ * sixCubesLocalSum (p ^ j) (p ^ d.factorization p)) atTop
      (𝓝 (∑' j : ℕ, (((p ^ j : ℕ) : ℝ) ^ 6)⁻¹ *
        sixCubesLocalSum (p ^ j) (p ^ d.factorization p))) :=
    (summable_sixCubesLocalSum_primePow hp).hasSum.tendsto_sum_nat.comp
      (tendsto_add_atTop_nat 1)
  refine hlim.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop (d.factorization p)] with l hl
  exact (sixCubesPadicDensity_partial_eq_sum hp hd hl).symm

/-- Series evaluation of the $p$-adic density $\sigma_p(d)$ for prime $p$ and $d \ge 1$:
$\sigma_p(d) = \sum_{j=0}^\infty p^{-6j} S^+_{\mathbf{0}}(p^j; p^{v_p(d)})$. -/
theorem sixCubesPadicDensity_eq_tsum {p d : ℕ} (hp : p.Prime) (hd : 1 ≤ d) :
    sixCubesPadicDensity p d =
      ∑' j : ℕ, (((p ^ j : ℕ) : ℝ) ^ 6)⁻¹ *
        sixCubesLocalSum (p ^ j) (p ^ d.factorization p) := by
  let _ : NeZero p := ⟨hp.ne_zero⟩
  rw [sixCubesPadicDensity_eq_limUnder_finset_card]
  exact (tendsto_sixCubesPadicDensity hp hd).limUnder_eq

private noncomputable def coprimePartSum (d n : ℕ) : ℝ :=
  if n ≠ 0 ∧ Nat.Coprime n d then ((n : ℝ) ^ 6)⁻¹ * sixCubesLocalSum n 1 else 0

private lemma coprimePartSum_mul (d : ℕ) {a b : ℕ} (hcop : Nat.Coprime a b) :
    coprimePartSum d (a * b) = coprimePartSum d a * coprimePartSum d b := by
  by_cases ha : a ≠ 0 ∧ Nat.Coprime a d <;> by_cases hb : b ≠ 0 ∧ Nat.Coprime b d
  · have hab : a * b ≠ 0 ∧ Nat.Coprime (a * b) d := ⟨mul_ne_zero ha.1 hb.1, ha.2.mul_left hb.2⟩
    simp only [coprimePartSum, ite_eq_left hab, ite_eq_left ha, ite_eq_left hb]
    have hmul := sixCubesLocalSum_mul_of_coprime (Nat.one_le_iff_ne_zero.mpr ha.1)
      (Nat.one_le_iff_ne_zero.mpr hb.1) le_rfl le_rfl (by simpa using hcop)
    rw [one_mul] at hmul; rw [hmul]; push_cast; ring
  · have hnab : ¬ (a * b ≠ 0 ∧ Nat.Coprime (a * b) d) := fun h ↦
      hb ⟨right_ne_zero_of_mul h.1, h.2.coprime_dvd_left (dvd_mul_left b a)⟩
    simp only [coprimePartSum, ite_eq_right hnab, ite_eq_right hb, mul_zero]
  · have hnab : ¬ (a * b ≠ 0 ∧ Nat.Coprime (a * b) d) := fun h ↦
      ha ⟨left_ne_zero_of_mul h.1, h.2.coprime_dvd_left (dvd_mul_right a b)⟩
    simp only [coprimePartSum, ite_eq_right hnab, ite_eq_right ha, zero_mul]
  · have hnab : ¬ (a * b ≠ 0 ∧ Nat.Coprime (a * b) d) := fun h ↦
      ha ⟨left_ne_zero_of_mul h.1, h.2.coprime_dvd_left (dvd_mul_right a b)⟩
    simp only [coprimePartSum, ite_eq_right hnab, ite_eq_right ha, zero_mul]

private lemma hasSum_fin_prod_of_nonneg :
    ∀ (n : ℕ) (g : Fin n → ℕ → ℝ), (∀ i j, 0 ≤ g i j) → (∀ i, Summable (g i)) →
      Summable (fun e : Fin n → ℕ ↦ ∏ i, g i (e i)) ∧
        HasSum (fun e : Fin n → ℕ ↦ ∏ i, g i (e i)) (∏ i, ∑' j : ℕ, g i j)
  | 0, g, _, _ => by
    refine ⟨Summable.of_finite, ?_⟩
    simp [hasSum_unique]
  | n + 1, g, hg_nn, hg_sum => by
    have ih := hasSum_fin_prod_of_nonneg n (fun i ↦ g i.succ)
      (fun i j ↦ hg_nn i.succ j) (fun i ↦ hg_sum i.succ)
    let eSplit : (Fin (n + 1) → ℕ) ≃ ℕ × (Fin n → ℕ) :=
      { toFun := fun f ↦ (f 0, Fin.tail f)
        invFun := fun p ↦ Fin.cons p.1 p.2
        left_inv := fun f ↦ Fin.cons_self_tail f
        right_inv := fun ⟨a, f⟩ ↦
          Prod.ext rfl (by dsimp; exact @Fin.tail_cons n (fun _ ↦ ℕ) a f) }
    have hprod_sum : Summable fun z : ℕ × (Fin n → ℕ) ↦
        g 0 z.1 * ∏ i : Fin n, g i.succ (z.2 i) :=
      (hg_sum 0).mul_of_nonneg ih.1 (hg_nn 0)
        fun _ ↦ Finset.prod_nonneg fun _ _ ↦ hg_nn _ _
    have hhas : HasSum (fun f : Fin (n + 1) → ℕ ↦ ∏ i, g i (f i))
        ((∑' j, g 0 j) * ∏ i : Fin n, ∑' j, g i.succ j) := by
      rw [← eSplit.symm.hasSum_iff]
      have hcomp : ((fun f : Fin (n + 1) → ℕ ↦ ∏ i, g i (f i)) ∘ eSplit.symm) =
          fun z : ℕ × (Fin n → ℕ) ↦ g 0 z.1 * ∏ i : Fin n, g i.succ (z.2 i) := by
        ext ⟨a, f⟩
        simp only [Function.comp_def, eSplit, Equiv.coe_fn_symm_mk, Fin.prod_univ_succ,
          Fin.cons_zero, Fin.cons_succ]
      rw [hcomp]
      exact (hg_sum 0).hasSum.mul ih.2 hprod_sum
    rw [Fin.prod_univ_succ]
    exact ⟨hhas.summable, hhas⟩

private lemma hasSum_prod_prime_pow {d : ℕ} :
    (Summable fun e : d.primeFactors → ℕ ↦
        ∏ p : d.primeFactors, (((p.1 ^ e p : ℕ) : ℝ) ^ 6)⁻¹ *
          sixCubesLocalSum (p.1 ^ e p) (p.1 ^ d.factorization p.1)) ∧
      HasSum (fun e : d.primeFactors → ℕ ↦
          ∏ p : d.primeFactors, (((p.1 ^ e p : ℕ) : ℝ) ^ 6)⁻¹ *
            sixCubesLocalSum (p.1 ^ e p) (p.1 ^ d.factorization p.1))
        (∏ p : d.primeFactors, ∑' j : ℕ,
          (((p.1 ^ j : ℕ) : ℝ) ^ 6)⁻¹ *
            sixCubesLocalSum (p.1 ^ j) (p.1 ^ d.factorization p.1)) := by
  classical
  let g : d.primeFactors → ℕ → ℝ := fun p j ↦
    (((p.1 ^ j : ℕ) : ℝ) ^ 6)⁻¹ * sixCubesLocalSum (p.1 ^ j) (p.1 ^ d.factorization p.1)
  have hg_nn : ∀ p j, 0 ≤ g p j := fun p j ↦
    mul_nonneg (by positivity) (sixCubesLocalSum_nonneg _ _)
  have hg_sum : ∀ p : d.primeFactors, Summable (g p) := fun p ↦
    summable_sixCubesLocalSum_primePow (Nat.prime_of_mem_primeFactors p.2)
  let σ := Fintype.equivFin d.primeFactors
  have hfin := hasSum_fin_prod_of_nonneg (Fintype.card d.primeFactors) (fun i ↦ g (σ.symm i))
    (fun i _ ↦ hg_nn _ _) (fun i ↦ hg_sum _)
  let ePi : (d.primeFactors → ℕ) ≃ (Fin (Fintype.card d.primeFactors) → ℕ) :=
    Equiv.piCongrLeft' (fun _ ↦ ℕ) σ
  have hcomp : (fun f : Fin (Fintype.card d.primeFactors) → ℕ ↦ ∏ i, g (σ.symm i) (f i)) ∘
      ePi = fun e : d.primeFactors → ℕ ↦ ∏ p : d.primeFactors, g p (e p) := by
    ext e
    simp only [Function.comp_def, ePi, Equiv.piCongrLeft'_apply]
    exact Fintype.prod_equiv σ.symm _ (fun p ↦ g p (e p)) fun _ ↦ rfl
  have hprod : (∏ i : Fin (Fintype.card d.primeFactors), ∑' j, g (σ.symm i) j) =
      ∏ p : d.primeFactors, ∑' j, g p j :=
    Fintype.prod_equiv σ.symm _ (fun p ↦ ∑' j, g p j) fun _ ↦ rfl
  have hhas : HasSum (fun e : d.primeFactors → ℕ ↦ ∏ p : d.primeFactors, g p (e p))
      (∏ p : d.primeFactors, ∑' j : ℕ, g p j) := by
    rw [← hcomp, ← hprod]
    exact ePi.hasSum_iff.mpr hfin.2
  exact ⟨hhas.summable, hhas⟩

/-- Euler-product identity for the singular series (eq. `(2.8)`):
$\mathfrak{S}(d) = \sum_{n=1}^\infty n^{-6} S^+_{\mathbf{0}}(n; d)$ for every $d \ge 1$. -/
theorem sixCubesSingularSeries_eq_tsum {d : ℕ} (hd : 1 ≤ d) :
    sixCubesSingularSeries d = ∑' n : ℕ, ((n : ℝ) ^ 6)⁻¹ * sixCubesLocalSum n d := by
  classical
  have hd0 : d ≠ 0 := by omega
  let Sfin : Finset Nat.Primes :=
    d.primeFactors.attach.map
      ⟨fun p : {x // x ∈ d.primeFactors} ↦
          (⟨p.1, Nat.prime_of_mem_primeFactors p.2⟩ : Nat.Primes),
        fun _ _ h ↦ Subtype.ext (congrArg (fun q : Nat.Primes ↦ q.1) h)⟩
  have hmem_S : ∀ p : Nat.Primes, p ∈ Sfin ↔ p.1 ∣ d := fun p ↦ by
    simp only [Sfin, Finset.mem_map, Finset.mem_attach, true_and, Subtype.exists]
    exact ⟨fun ⟨q, hq, hqp⟩ ↦ hqp ▸ Nat.dvd_of_mem_primeFactors hq,
      fun hpd ↦ ⟨p.1, Nat.mem_primeFactors.mpr ⟨p.2, hpd, hd0⟩, Subtype.ext rfl⟩⟩
  have hf_nn : ∀ n : ℕ, 0 ≤ coprimePartSum d n := fun n ↦ by
    dsimp only [coprimePartSum]; split_ifs
    · exact mul_nonneg (by positivity) (sixCubesLocalSum_nonneg _ _)
    · exact le_rfl
  have hf_sum : Summable (coprimePartSum d) :=
    (summable_sixCubesLocalSum le_rfl).of_nonneg_of_le hf_nn fun n ↦ by
      dsimp only [coprimePartSum]; split_ifs
      · exact le_rfl
      · exact mul_nonneg (by positivity) (sixCubesLocalSum_nonneg _ _)
  have hf_norm : Summable (fun n ↦ ‖coprimePartSum d n‖) :=
    hf_sum.congr fun n ↦ (Real.norm_of_nonneg (hf_nn n)).symm
  have heuler := EulerProduct.eulerProduct_hasProd
    (by simp [coprimePartSum, sixCubesLocalSum_one_one]) (coprimePartSum_mul d) hf_norm
    (by simp [coprimePartSum])
  have hp_compl : HasProd (fun p : ((Sfin : Set Nat.Primes)ᶜ : Set Nat.Primes) ↦
      sixCubesPadicDensity p.1.1 d) (∑' n, coprimePartSum d n) := by
    let f : Nat.Primes → ℝ := fun p ↦ ∑' e : ℕ, coprimePartSum d (p.1 ^ e)
    have hS_ind : ((Sfin : Set Nat.Primes)ᶜ).mulIndicator f = f := by
      ext p
      by_cases hp : p ∈ Sfin
      · have hp_not : p ∉ ((Sfin : Set Nat.Primes)ᶜ) := by simpa using hp
        rw [Set.mulIndicator_of_notMem hp_not]
        have hpd : p.1 ∣ d := (hmem_S p).mp hp
        symm; dsimp only [f]; rw [tsum_eq_single 0]
        · simp [coprimePartSum, sixCubesLocalSum_one_one]
        · intro e he0
          have hncop : ¬ Nat.Coprime (p.1 ^ e) d := fun hcop ↦
            p.2.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd (dvd_pow_self p.1 he0) hpd)
          simp [coprimePartSum, hncop]
      · have hp_mem : p ∈ ((Sfin : Set Nat.Primes)ᶜ) := by simpa using hp
        exact Set.mulIndicator_of_mem hp_mem f
    have heuler_f : HasProd f (∑' n, coprimePartSum d n) := heuler
    have hcompl : HasProd (fun p : ((Sfin : Set Nat.Primes)ᶜ : Set Nat.Primes) ↦ f p.1)
        (∑' n, coprimePartSum d n) :=
      hasProd_subtype_iff_mulIndicator.mpr (hS_ind.symm ▸ heuler_f)
    refine hcompl.congr fun s ↦ Finset.prod_congr rfl fun p _ ↦ ?_
    have hp_not : p.1 ∉ Sfin := p.2
    have hndvd : ¬ p.1.1 ∣ d := mt (hmem_S p.1).mpr hp_not
    have hfac0 : d.factorization p.1.1 = 0 := Nat.factorization_eq_zero_of_not_dvd hndvd
    dsimp only [f]
    rw [sixCubesPadicDensity_eq_tsum p.1.2 hd, hfac0, pow_zero]
    refine tsum_congr fun e ↦ ?_
    have hcop_pe : Nat.Coprime (p.1.1 ^ e) d :=
      (p.1.2.coprime_iff_not_dvd.mpr hndvd).pow_left e
    simp [coprimePartSum, p.1.2.ne_zero, hcop_pe]
  let heS_equiv : d.primeFactors ≃ Sfin :=
    { toFun := fun p ↦ ⟨⟨p.1, Nat.prime_of_mem_primeFactors p.2⟩,
        (hmem_S _).mpr (Nat.dvd_of_mem_primeFactors p.2)⟩
      invFun := fun p ↦ ⟨p.1.1,
        Nat.mem_primeFactors.mpr ⟨p.1.2, (hmem_S p.1).mp p.2, hd0⟩⟩
      left_inv := fun p ↦ Subtype.ext rfl
      right_inv := fun p ↦ Subtype.ext (Subtype.ext rfl) }
  have hp_fin : HasProd (fun p : (Sfin : Set Nat.Primes) ↦ sixCubesPadicDensity p.1.1 d)
      (∏ p : d.primeFactors, ∑' j : ℕ, (((p.1 ^ j : ℕ) : ℝ) ^ 6)⁻¹ *
        sixCubesLocalSum (p.1 ^ j) (p.1 ^ d.factorization p.1)) := by
    have hprod_fin : (∏ p : Sfin, sixCubesPadicDensity p.1.1 d) =
        ∏ p : d.primeFactors, ∑' j : ℕ, (((p.1 ^ j : ℕ) : ℝ) ^ 6)⁻¹ *
          sixCubesLocalSum (p.1 ^ j) (p.1 ^ d.factorization p.1) := by
      rw [← Equiv.prod_comp heS_equiv (fun p : Sfin ↦ sixCubesPadicDensity p.1.1 d)]
      exact Finset.prod_congr rfl fun p _ ↦
        sixCubesPadicDensity_eq_tsum (Nat.prime_of_mem_primeFactors p.2) hd
    exact hprod_fin ▸ hasProd_fintype (fun p : Sfin ↦ sixCubesPadicDensity p.1.1 d)
  have hhas_all : HasProd (fun p : Nat.Primes ↦ sixCubesPadicDensity p.1 d)
      ((∏ p : d.primeFactors, ∑' j : ℕ, (((p.1 ^ j : ℕ) : ℝ) ^ 6)⁻¹ *
          sixCubesLocalSum (p.1 ^ j) (p.1 ^ d.factorization p.1)) *
        (∑' n, coprimePartSum d n)) :=
    hp_fin.mul_compl hp_compl
  let ePrimes : {p : ℕ // p.Prime} ≃ Nat.Primes :=
    { toFun := fun p ↦ ⟨p.1, p.2⟩
      invFun := fun p ↦ ⟨p.1, p.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [sixCubesSingularSeries_def]
  rw [show (∏' p : {p : ℕ // p.Prime}, sixCubesPadicDensity p.1 d) =
      ∏' p : Nat.Primes, sixCubesPadicDensity p.1 d from
    ePrimes.tprod_eq (fun p : Nat.Primes ↦ sixCubesPadicDensity p.1 d)]
  rw [hhas_all.tprod_eq]
  obtain ⟨hE_sum, hE_has⟩ := hasSum_prod_prime_pow (d := d)
  rw [← hE_has.tsum_eq]
  let gE : (d.primeFactors → ℕ) → ℝ := fun e ↦
    ∏ p : d.primeFactors, (((p.1 ^ e p : ℕ) : ℝ) ^ 6)⁻¹ *
      sixCubesLocalSum (p.1 ^ e p) (p.1 ^ d.factorization p.1)
  have hgE_nn : ∀ e, 0 ≤ gE e := fun e ↦ Finset.prod_nonneg fun p _ ↦
    mul_nonneg (by positivity) (sixCubesLocalSum_nonneg _ _)
  have hprod_sum : Summable fun z : (d.primeFactors → ℕ) × ℕ ↦ gE z.1 * coprimePartSum d z.2 :=
    hE_sum.mul_of_nonneg hf_sum hgE_nn hf_nn
  rw [hE_sum.tsum_mul_tsum hf_sum hprod_sum]
  let dPow : (d.primeFactors → ℕ) → ℕ := fun e ↦ ∏ p : d.primeFactors, p.1 ^ e p
  have hdPow_pos : ∀ e, 1 ≤ dPow e := fun e ↦
    Nat.one_le_iff_ne_zero.mpr <| Nat.ne_of_gt <| Finset.prod_pos fun p _ ↦
      pow_pos (Nat.prime_of_mem_primeFactors p.2).pos _
  have hdPow_ne : ∀ e, dPow e ≠ 0 := fun e ↦ Nat.ne_of_gt (hdPow_pos e)
  have hdPow_fac : ∀ (e : d.primeFactors → ℕ) (p : ℕ),
      (dPow e).factorization p = if hp : p ∈ d.primeFactors then e ⟨p, hp⟩ else 0 := by
    intro e p
    have hnz : ∀ q : d.primeFactors, q.1 ^ e q ≠ 0 := fun q ↦
      pow_ne_zero _ (Nat.prime_of_mem_primeFactors q.2).ne_zero
    dsimp only [dPow]
    rw [Nat.factorization_prod (fun q _ ↦ hnz q)]
    simp only [Finsupp.coe_finsetSum, Finset.sum_apply]
    by_cases hp : p ∈ d.primeFactors
    · rw [Finset.sum_eq_single ⟨p, hp⟩]
      · rw [Nat.factorization_pow_self (Nat.prime_of_mem_primeFactors hp)]; split_ifs; rfl
      · intro q _ hqp
        have hqp_ne : q.1 ≠ p := fun h ↦ hqp (Subtype.ext h)
        simp [(Nat.prime_of_mem_primeFactors q.2).factorization_pow, hqp_ne]
      · exact fun h ↦ (h (Finset.mem_univ _)).elim
    · rw [Finset.sum_eq_zero]
      · split_ifs; rfl
      · intro q _
        have hqp_ne : q.1 ≠ p := fun h ↦ hp (h ▸ q.2)
        simp [(Nat.prime_of_mem_primeFactors q.2).factorization_pow, hqp_ne]
  have hdPow_eq : ∀ e : d.primeFactors → ℕ,
      gE e = ((dPow e : ℝ) ^ 6)⁻¹ * sixCubesLocalSum (dPow e) d := by
    intro e
    have hgen : ∀ S : Finset d.primeFactors,
        (∏ p ∈ S, (((p.1 ^ e p : ℕ) : ℝ) ^ 6)⁻¹ *
            sixCubesLocalSum (p.1 ^ e p) (p.1 ^ d.factorization p.1)) =
          (((∏ p ∈ S, p.1 ^ e p : ℕ) : ℝ) ^ 6)⁻¹ *
            sixCubesLocalSum (∏ p ∈ S, p.1 ^ e p) (∏ p ∈ S, p.1 ^ d.factorization p.1) := by
      intro S
      induction S using Finset.induction with
      | empty =>
        simp only [Finset.prod_empty, Nat.cast_one, one_pow, inv_one, one_mul]
        exact sixCubesLocalSum_one_one.symm
      | @insert p S hpS ih =>
        rw [Finset.prod_insert hpS, Finset.prod_insert hpS, Finset.prod_insert hpS, ih]
        have hp_pr := Nat.prime_of_mem_primeFactors p.2
        have hp_pos : 1 ≤ p.1 ^ e p := Nat.one_le_pow _ _ hp_pr.pos
        have hp_d_pos : 1 ≤ p.1 ^ d.factorization p.1 := Nat.one_le_pow _ _ hp_pr.pos
        have hS_pos : 1 ≤ ∏ q ∈ S, q.1 ^ e q :=
          Nat.one_le_iff_ne_zero.mpr <| Nat.ne_of_gt <| Finset.prod_pos fun q _ ↦
            pow_pos (Nat.prime_of_mem_primeFactors q.2).pos _
        have hSd_pos : 1 ≤ ∏ q ∈ S, q.1 ^ d.factorization q.1 :=
          Nat.one_le_iff_ne_zero.mpr <| Nat.ne_of_gt <| Finset.prod_pos fun q _ ↦
            pow_pos (Nat.prime_of_mem_primeFactors q.2).pos _
        have hp_cop_prod : ∀ (f : d.primeFactors → ℕ),
            Nat.Coprime p.1 (∏ q ∈ S, q.1 ^ f q) := fun f ↦
          Nat.Coprime.prod_right fun q hq ↦ Nat.Coprime.pow_right _ <|
            (hp_pr.coprime_iff_not_dvd).mpr fun hdvd ↦
              hpS ((Subtype.ext
                (((Nat.prime_of_mem_primeFactors q.2).dvd_iff_eq hp_pr.ne_one).mp hdvd)) ▸ hq)
        have hcop_pS : Nat.Coprime (p.1 ^ e p * p.1 ^ d.factorization p.1)
            ((∏ q ∈ S, q.1 ^ e q) * (∏ q ∈ S, q.1 ^ d.factorization q.1)) :=
          (((hp_cop_prod e).pow_left _).mul_left
            ((hp_cop_prod e).pow_left _)).mul_right
            (((hp_cop_prod fun q ↦ d.factorization q.1).pow_left _).mul_left
              ((hp_cop_prod fun q ↦ d.factorization q.1).pow_left _))
        rw [sixCubesLocalSum_mul_of_coprime hp_pos hS_pos hp_d_pos hSd_pos hcop_pS]
        push_cast; rw [mul_pow, mul_inv]; ring
    have hS_eq := hgen Finset.univ
    have hd_eq : (∏ p ∈ (Finset.univ : Finset d.primeFactors), p.1 ^ d.factorization p.1) = d := by
      rw [Finset.prod_coe_sort d.primeFactors (fun p ↦ p ^ d.factorization p)]
      exact (Nat.prod_primeFactors_pow_factorization hd0).symm
    have he_eq : (∏ p ∈ (Finset.univ : Finset d.primeFactors), p.1 ^ e p) = dPow e := rfl
    rwa [he_eq, hd_eq] at hS_eq
  have hterm_eq : ∀ z : (d.primeFactors → ℕ) × ℕ,
      gE z.1 * coprimePartSum d z.2 =
        if z.2 ≠ 0 ∧ Nat.Coprime z.2 d then
          (((dPow z.1 * z.2 : ℕ) : ℝ) ^ 6)⁻¹ * sixCubesLocalSum (dPow z.1 * z.2) d
        else 0 := fun ⟨e, m⟩ ↦ by
    dsimp only [coprimePartSum]
    split_ifs with hm
    · rw [hdPow_eq e]
      have hcop_em : Nat.Coprime (dPow e * d) (m * 1) := by
        rw [mul_one]
        refine Nat.Coprime.mul_left ?_ hm.2.symm
        exact Nat.Coprime.prod_left fun p _ ↦ Nat.Coprime.pow_left _ <|
          hm.2.symm.coprime_dvd_left (Nat.dvd_of_mem_primeFactors p.2)
      have hmul := sixCubesLocalSum_mul_of_coprime (hdPow_pos e)
        (Nat.one_le_iff_ne_zero.mpr hm.1) hd le_rfl hcop_em
      rw [mul_one] at hmul
      calc ((dPow e : ℝ) ^ 6)⁻¹ * sixCubesLocalSum (dPow e) d *
              (((m : ℝ) ^ 6)⁻¹ * sixCubesLocalSum m 1)
          = ((dPow e : ℝ) ^ 6)⁻¹ * ((m : ℝ) ^ 6)⁻¹ *
              (sixCubesLocalSum (dPow e) d * sixCubesLocalSum m 1) := by ring
        _ = (((dPow e * m : ℕ) : ℝ) ^ 6)⁻¹ * sixCubesLocalSum (dPow e * m) d := by
              rw [hmul]; push_cast; rw [mul_pow, mul_inv]
    · simp
  change (∑' z : (d.primeFactors → ℕ) × ℕ, gE z.1 * coprimePartSum d z.2) =
    ∑' n : ℕ, ((n : ℝ) ^ 6)⁻¹ * sixCubesLocalSum n d
  simp_rw [hterm_eq]
  let splitN :
      {n : ℕ // 1 ≤ n} ≃ {z : (d.primeFactors → ℕ) × ℕ // z.2 ≠ 0 ∧ Nat.Coprime z.2 d} :=
    { toFun := fun n ↦
        let e : d.primeFactors → ℕ := fun p ↦ n.1.factorization p.1
        ⟨(e, n.1 / dPow e), by
          have hn0 : n.1 ≠ 0 := by omega
          have hdPow_dvd : dPow e ∣ n.1 := by
            rw [← Nat.factorization_prime_le_iff_dvd (hdPow_ne e) hn0]
            intro p _; rw [hdPow_fac e p]; split_ifs <;> simp [e]
          have hm1 : 1 ≤ n.1 / dPow e := Nat.div_pos (Nat.le_of_dvd n.2 hdPow_dvd) (hdPow_pos e)
          have hcop : Nat.Coprime (n.1 / dPow e) d := by
            refine Nat.coprime_of_dvd' fun p hp hpm hpd ↦ ?_
            have hp_mem : p ∈ d.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpd, hd0⟩
            have hfac_m : (n.1 / dPow e).factorization p = 0 := by
              rw [Nat.factorization_div hdPow_dvd, Finsupp.tsub_apply, hdPow_fac e p]
              split_ifs; exact Nat.sub_self _
            have hpos := (hp.dvd_iff_one_le_factorization (by omega)).mp hpm
            omega
          exact ⟨by omega, hcop⟩⟩
      invFun := fun z ↦ ⟨dPow z.1.1 * z.1.2,
        Nat.mul_pos (hdPow_pos z.1.1) (Nat.one_le_iff_ne_zero.mpr z.2.1)⟩
      left_inv := fun n ↦ Subtype.ext <| by
        have hn0 : n.1 ≠ 0 := by omega
        let e : d.primeFactors → ℕ := fun p ↦ n.1.factorization p.1
        have hdPow_dvd : dPow e ∣ n.1 := by
          rw [← Nat.factorization_prime_le_iff_dvd (hdPow_ne e) hn0]
          intro p _; rw [hdPow_fac e p]; split_ifs <;> simp [e]
        exact Nat.mul_div_cancel' hdPow_dvd
      right_inv := fun ⟨⟨e, m⟩, hm⟩ ↦ Subtype.ext <| by
        have hm0 : m ≠ 0 := hm.1
        have hmul0 : dPow e * m ≠ 0 := mul_ne_zero (hdPow_ne e) hm0
        have he' : (fun p : d.primeFactors ↦ (dPow e * m).factorization p.1) = e := by
          ext p
          have hmp0 : m.factorization p.1 = 0 := Nat.factorization_eq_zero_of_not_dvd fun hpm ↦
            (Nat.prime_of_mem_primeFactors p.2).not_dvd_one
              (hm.2.gcd_eq_one ▸ Nat.dvd_gcd hpm (Nat.dvd_of_mem_primeFactors p.2))
          rw [Nat.factorization_mul (hdPow_ne e) hm0, Finsupp.add_apply, hdPow_fac e p.1]
          simp [p.2, hmp0]
        ext1
        · exact he'
        · dsimp only; rw [he']; exact Nat.mul_div_cancel_left m (hdPow_pos e) }
  have hsum_nz : (∑' z : (d.primeFactors → ℕ) × ℕ,
      if z.2 ≠ 0 ∧ Nat.Coprime z.2 d then
        (((dPow z.1 * z.2 : ℕ) : ℝ) ^ 6)⁻¹ * sixCubesLocalSum (dPow z.1 * z.2) d
      else 0) =
      ∑' z : {z : (d.primeFactors → ℕ) × ℕ // z.2 ≠ 0 ∧ Nat.Coprime z.2 d},
        (((dPow z.1.1 * z.1.2 : ℕ) : ℝ) ^ 6)⁻¹ * sixCubesLocalSum (dPow z.1.1 * z.1.2) d := by
    refine (tsum_subtype_eq_of_support_subset (s := {z | z.2 ≠ 0 ∧ Nat.Coprime z.2 d})
      (f := fun z : (d.primeFactors → ℕ) × ℕ ↦
        if z.2 ≠ 0 ∧ Nat.Coprime z.2 d then
          (((dPow z.1 * z.2 : ℕ) : ℝ) ^ 6)⁻¹ * sixCubesLocalSum (dPow z.1 * z.2) d
        else 0) ?_).symm.trans (tsum_congr fun z ↦ ite_eq_left z.2)
    intro z hz
    rw [Function.mem_support] at hz
    by_contra hnot
    exact hz (ite_eq_right hnot)
  have hsum_pos : (∑' n : ℕ, ((n : ℝ) ^ 6)⁻¹ * sixCubesLocalSum n d) =
      ∑' n : {n : ℕ // 1 ≤ n}, ((n.1 : ℝ) ^ 6)⁻¹ * sixCubesLocalSum n.1 d := by
    refine (tsum_subtype_eq_of_support_subset (s := {n : ℕ | 1 ≤ n})
      (f := fun n : ℕ ↦ ((n : ℝ) ^ 6)⁻¹ * sixCubesLocalSum n d) ?_).symm
    intro n hn; by_contra hle
    have hlt : ¬ (1 ≤ n) := hle
    have hn0 : n = 0 := by omega
    subst hn0; simp at hn
  rw [hsum_nz, hsum_pos, ← Equiv.tsum_eq splitN]
  refine tsum_congr fun c ↦ ?_
  have hsplit_eq : dPow (splitN c).1.1 * (splitN c).1.2 = c.1 :=
    congrArg Subtype.val (splitN.left_inv c)
  rw [hsplit_eq]

/-- Divisibility-filtered singular series identity (eq. `(2.8)`):
$\mathfrak{S}(d) = \sum_{m=0}^\infty ((m + 1) d)^{-6} S^+_{\mathbf{0}}((m + 1) d; d)$. -/
theorem sixCubesSingularSeries_eq_tsum_dvd {d : ℕ} (hd : 1 ≤ d) :
    sixCubesSingularSeries d =
      ∑' m : ℕ, ((((m + 1) * d : ℕ) : ℝ) ^ 6)⁻¹ * sixCubesLocalSum ((m + 1) * d) d := by
  rw [sixCubesSingularSeries_eq_tsum hd]
  let φ : ℕ → ℕ := fun m ↦ (m + 1) * d
  have hφ_inj : Function.Injective φ := fun m₁ m₂ h ↦ by
    have := mul_right_cancel₀ (by omega : d ≠ 0) h; omega
  refine (hφ_inj.tsum_eq fun n hn ↦ ?_).symm
  rcases eq_or_ne n 0 with rfl | hn0
  · simp at hn
  · by_cases hdn : d ∣ n
    · obtain ⟨k, rfl⟩ := hdn
      have hk0 : k ≠ 0 := fun hk ↦ hn0 (by simp [hk])
      refine ⟨k - 1, ?_⟩
      dsimp only [φ]
      rw [Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hk0), mul_comm]
    · simp [sixCubesLocalSum_eq_zero_of_not_dvd hdn] at hn

/-- Nonnegativity $\mathfrak{S}(d) \ge 0$ for every $d \ge 1$. -/
theorem sixCubesSingularSeries_nonneg {d : ℕ} (hd : 1 ≤ d) : 0 ≤ sixCubesSingularSeries d := by
  rw [sixCubesSingularSeries_eq_tsum hd]
  exact tsum_nonneg fun n ↦ mul_nonneg (by positivity) (sixCubesLocalSum_nonneg n d)

end Papers.arxiv_2304_08674
