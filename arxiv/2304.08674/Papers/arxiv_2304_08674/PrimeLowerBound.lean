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

public import Papers.arxiv_2304_08674.MollifiedSeries
public import Papers.arxiv_2304_08674.PrimeMoments

import Mathlib.Analysis.MeanInequalities
import Mathlib.Data.Nat.Log

/-!
# Typical Lower Bound for the Truncated Singular Series over Primes

Prime-indexed analogue of Theorem 3.9 (`TypicalLowerBound.lean`), establishing the upper bound on
the proportion of primes $p \le A$ falling in $\mathscr{E}(K; \eta)$ whenever $A \ge K^{8j}$
(Remark 1.3, H3 in `main.tex:377`), proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2304_08674.exists_pos_card_primes_smallSingularSeriesSet_le`:
  prime density bound on $\mathscr{E}(K; \eta) \cap [1, A]$ relative to $A / \log A$ when
  $A \ge K^{8j}$.

## Source correspondence

* `arXiv:2304.08674v1` (`main.tex`, lines 377, 1728--1787):
  prime analogue of `\label{THM:s_a(K)-is-typically-sizable}` for Remark 1.3 (H3).

## Formalization Notes

None.
-/

public section

open Finset

namespace Papers.arxiv_2304_08674

attribute [local instance] Classical.propDecidable

/-! ### 1. Elementary Dyadic, Geometric, and Minkowski Helpers -/

private lemma abs_moebius_le_one (n : ℕ) : |(ArithmeticFunction.moebius n : ℝ)| ≤ 1 := by
  by_cases hsq : Squarefree n
  · rw [ArithmeticFunction.moebius_apply_of_squarefree hsq]
    push_cast; rw [abs_pow, abs_neg, abs_one, one_pow]
  · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsq]; simp

private lemma sum_Icc_dyadic_decomp (K : ℕ) (f : ℕ → ℝ) :
    ∑ n ∈ Icc 1 K, f n =
      ∑ v ∈ range (Nat.log 2 K + 1),
        ∑ n ∈ Ico (2 ^ v) (2 * 2 ^ v), if n ≤ K then f n else 0 := by
  have hdisj : Set.PairwiseDisjoint (↑(range (Nat.log 2 K + 1)) : Set ℕ)
      (fun v ↦ Ico (2 ^ v) (2 * 2 ^ v)) := by
    intro v₁ _ v₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro n hn₁ hn₂
    rcases mem_Ico.mp hn₁ with ⟨h1l, h1r⟩
    rcases mem_Ico.mp hn₂ with ⟨h2l, h2r⟩
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : 2 * 2 ^ v₁ ≤ 2 ^ v₂ :=
        (show 2 * 2 ^ v₁ = 2 ^ (v₁ + 1) by ring) ▸ Nat.pow_le_pow_right (by decide) hlt
      omega
    · have : 2 * 2 ^ v₂ ≤ 2 ^ v₁ :=
        (show 2 * 2 ^ v₂ = 2 ^ (v₂ + 1) by ring) ▸ Nat.pow_le_pow_right (by decide) hgt
      omega
  rw [← sum_biUnion hdisj, ← sum_filter]
  refine sum_congr ?_ fun _ _ ↦ rfl
  ext n
  simp only [mem_Icc, mem_filter, mem_biUnion, mem_range, mem_Ico]
  refine ⟨fun ⟨hn1, hnK⟩ ↦ ⟨⟨Nat.log 2 n, Nat.lt_succ_of_le (Nat.log_mono_right hnK),
      Nat.pow_log_le_self 2 (by omega), ?_⟩, hnK⟩,
    fun ⟨⟨v, _, hv1, _⟩, hnK⟩ ↦ ⟨(Nat.one_le_pow v 2 (by decide)).trans hv1, hnK⟩⟩
  have hlt := Nat.lt_pow_succ_log_self (by decide : 1 < 2) n
  rwa [pow_succ'] at hlt

private lemma geom_sum_le_inv_one_sub {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (N : ℕ) :
    ∑ v ∈ range N, r ^ v ≤ (1 - r)⁻¹ := by
  have h1 : 0 < 1 - r := by linarith
  have h2 : (∑ v ∈ range N, r ^ v) * (1 - r) = 1 - r ^ N := by linarith [geom_sum_mul r N]
  have hrN : 0 ≤ r ^ N := pow_nonneg hr0 N
  rw [inv_eq_one_div, le_div_iff₀ h1]; linarith

private lemma natLog_add_one_le_const_mul_rpow {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ K : ℕ, 1 ≤ K → ((Nat.log 2 K + 1 : ℕ) : ℝ) ≤ C * (K : ℝ) ^ δ := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨(δ * Real.log 2)⁻¹ + 1, by positivity, fun K hK ↦ ?_⟩
  have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
  have hpow_le : ((2 : ℕ) ^ Nat.log 2 K : ℝ) ≤ (K : ℝ) := by
    exact_mod_cast Nat.pow_log_le_self 2 (by omega)
  have hlog_le : (Nat.log 2 K : ℝ) * Real.log 2 ≤ Real.log (K : ℝ) := by
    simpa [Real.log_pow] using Real.log_le_log (by positivity) hpow_le
  have hexp : 1 + δ * Real.log (K : ℝ) ≤ (K : ℝ) ^ δ := by
    rw [Real.rpow_def_of_pos hK_pos, mul_comm (Real.log (K : ℝ)) δ]
    linarith [Real.add_one_le_exp (δ * Real.log (K : ℝ))]
  have hlog_div : (Nat.log 2 K : ℝ) ≤ (Real.log 2)⁻¹ * Real.log (K : ℝ) := by
    rwa [inv_mul_eq_div, le_div_iff₀ hlog2]
  push_cast
  calc (Nat.log 2 K : ℝ) + 1
      ≤ (Real.log 2)⁻¹ * Real.log (K : ℝ) + 1 := by linarith
    _ = (δ * Real.log 2)⁻¹ * (δ * Real.log (K : ℝ)) + 1 := by field_simp [hδ.ne', hlog2.ne']
    _ ≤ ((δ * Real.log 2)⁻¹ + 1) * (1 + δ * Real.log (K : ℝ)) := by
        have : 0 ≤ (δ * Real.log 2)⁻¹ := by positivity
        have : 0 ≤ δ * Real.log (K : ℝ) := by positivity
        nlinarith
    _ ≤ ((δ * Real.log 2)⁻¹ + 1) * (K : ℝ) ^ δ :=
        mul_le_mul_of_nonneg_left hexp (by positivity)

private lemma rpow_add_le_two_rpow {x y s : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hs : 0 ≤ s) :
    (x + y) ^ s ≤ (2 : ℝ) ^ s * (x ^ s + y ^ s) := by
  have hle : x + y ≤ 2 * max x y := by linarith [le_max_left x y, le_max_right x y]
  calc (x + y) ^ s
      ≤ (2 * max x y) ^ s := Real.rpow_le_rpow (by positivity) hle hs
    _ = (2 : ℝ) ^ s * (max x y) ^ s := Real.mul_rpow (by norm_num) (le_max_of_le_left hx)
    _ ≤ (2 : ℝ) ^ s * (x ^ s + y ^ s) := by
        refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg (by norm_num) _)
        rcases le_total x y with hxy | hyx
        · rw [max_eq_right hxy]; linarith [Real.rpow_nonneg hx s]
        · rw [max_eq_left hyx]; linarith [Real.rpow_nonneg hy s]

/-! ### 2. Dyadic Prime Moment Bounds for $M_p(K)$ and the Hyperbolic Tail -/

private lemma exists_pos_prime_mollifierSum_moment_le (j : ℕ) (hj : 1 ≤ j) :
    ∃ C : ℝ, 0 < C ∧ ∀ {A K : ℕ}, 2 ≤ A → 1 ≤ K → K ^ (8 * j) ≤ A →
      ∑ p ∈ (Icc 1 A).filter Nat.Prime, |mollifierSum (p : ℤ) K| ^ (2 * j) ≤
        C * ((A : ℝ) / Real.log (A : ℝ)) := by
  classical
  obtain ⟨C₀, hC₀, hconv⟩ :=
    restricted_prime_moment_general_convolution j hj (by norm_num : (0 : ℝ) < 1 / 2)
  set r : ℝ := (2 : ℝ) ^ (-(1 : ℝ) / (4 * (j : ℝ)))
  have hj_pos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast hj
  have hr_pos : 0 < r := by positivity
  have hr_lt1 : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num)
    (div_neg_of_neg_of_pos (by norm_num) (by positivity))
  have h1r_pos : 0 < 1 - r := by linarith
  refine ⟨C₀ * ((1 - r)⁻¹) ^ (2 * j), by positivity, fun {A K} hA hK hAK ↦ ?_⟩
  have hA1 : (1 : ℝ) < (A : ℝ) := by exact_mod_cast (by omega : 1 < A)
  have hlogA_pos : 0 < Real.log (A : ℝ) := Real.log_pos hA1
  have hAL_nn : 0 ≤ (A : ℝ) / Real.log (A : ℝ) := by positivity
  set S_P := (Icc 1 A).filter Nat.Prime
  set L : ℕ := Nat.log 2 K + 1
  set block : ℕ → ℕ → ℝ := fun v p ↦
    ∑ n ∈ (Ico (2 ^ v) (2 * 2 ^ v)).filter Squarefree,
      (if n ≤ K ∧ Nat.Coprime n 30 then
        (ArithmeticFunction.moebius n : ℝ) * (n : ℝ)⁻¹ * normedLocalExpSum (p : ℤ) n else 0)
  have hmoll_eq : ∀ p : ℕ, mollifierSum (p : ℤ) K = ∑ v ∈ range L, block v p := fun p ↦ by
    rw [mollifierSum_def, sum_filter, sum_Icc_dyadic_decomp K]
    refine sum_congr rfl fun v _ ↦ ?_
    simp only [block]; rw [sum_filter]
    refine sum_congr rfl fun n hn ↦ ?_
    have hn_pos : 1 ≤ n := (Nat.one_le_pow v 2 (by decide)).trans (mem_Ico.mp hn).1
    have hnorm : ((n : ℝ) ^ 3)⁻¹ * localExpSum (p : ℤ) n =
        (n : ℝ)⁻¹ * normedLocalExpSum (p : ℤ) n := by
      rw [normedLocalExpSum_def]
      have hn0 : (n : ℝ) ≠ 0 := by positivity
      field_simp
    by_cases hsq : Squarefree n
    · simp only [hsq, ↓reduceIte]
      split_ifs
      · rw [mul_assoc, hnorm, mul_assoc]
      all_goals first | rfl | (exfalso; tauto)
    · simp [hsq, ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsq]
  set B : ℕ → ℝ := fun v ↦ (C₀ * ((A : ℝ) / Real.log (A : ℝ))) ^ (1 / (2 * (j : ℝ))) * r ^ v
  have hB_bound : ∀ v ∈ range L, ∑ p ∈ S_P, |block v p| ^ (2 * j) ≤ (B v) ^ (2 * j) := by
    intro v hv
    set K₂ : ℕ := 2 ^ v
    have hK₂_pos : 1 ≤ K₂ := Nat.one_le_pow v 2 (by decide)
    have hK₂_le : K₂ ≤ K :=
      (Nat.pow_le_pow_right (by decide) (Nat.lt_succ_iff.mp (mem_range.mp hv))).trans
        (Nat.pow_log_le_self 2 (by omega))
    have hAK₂ : (1 * K₂) ^ (4 * j) ≤ A := by
      rw [one_mul]
      exact (Nat.pow_le_pow_left hK₂_le _).trans
        ((Nat.pow_le_pow_right hK (by omega : 4 * j ≤ 8 * j)).trans hAK)
    set β : ℕ → ℕ → ℝ := fun m n ↦
      if m = 1 ∧ n ∈ Ico K₂ (2 * K₂) ∧ n ≤ K ∧ Nat.Coprime n 30 then
        (ArithmeticFunction.moebius n : ℝ) * (n : ℝ)⁻¹ else 0
    have hβ_supp : ∀ m n, (m ∉ Ico 1 (2 * 1) ∨ n ∉ Ico K₂ (2 * K₂)) → β m n = 0 := by
      intro m n hmn; simp only [β]; rw [ite_eq_right_iff]; rintro ⟨rfl, hn, _, _⟩
      exact hmn.elim (fun hm ↦ absurd (by simp) hm) (fun hn' ↦ absurd hn hn')
    have hβ_bd : ∀ m n, |β m n| ≤ (K₂ : ℝ)⁻¹ := by
      intro m n; simp only [β]
      split_ifs with h
      · rcases h with ⟨_, hn, _, _⟩
        have hKn : (K₂ : ℝ) ≤ (n : ℝ) := by exact_mod_cast (mem_Ico.mp hn).1
        rw [abs_mul, abs_of_nonneg (a := (n : ℝ)⁻¹) (by positivity)]
        calc |(ArithmeticFunction.moebius n : ℝ)| * (n : ℝ)⁻¹
            ≤ 1 * (n : ℝ)⁻¹ := mul_le_mul_of_nonneg_right (abs_moebius_le_one n) (by positivity)
          _ = (n : ℝ)⁻¹ := one_mul _
          _ ≤ (K₂ : ℝ)⁻¹ := inv_anti₀ (by positivity) hKn
      · rw [abs_zero]; positivity
    have hblock_eq : ∀ p : ℕ, block v p =
        ∑ m ∈ Ico 1 (2 * 1), ∑ n ∈ (Ico K₂ (2 * K₂)).filter Squarefree,
          β m n * normedLocalExpSum (p : ℤ) m * normedLocalExpSum (p : ℤ) n := fun p ↦ by
      rw [show Ico 1 (2 * 1) = {1} by decide, sum_singleton]
      refine sum_congr rfl fun n hn ↦ ?_
      have hnIco : n ∈ Ico K₂ (2 * K₂) := (mem_filter.mp hn).1
      simp only [β, hnIco, true_and, normedLocalExpSum_one, mul_one]
      split_ifs <;> simp
    have hmom := hconv hA (le_refl 1) hK₂_pos hAK₂ β ((K₂ : ℝ)⁻¹) hβ_supp hβ_bd
    simp_rw [← hblock_eq] at hmom
    have hK₂_rpos : (0 : ℝ) < (K₂ : ℝ) := by exact_mod_cast hK₂_pos
    have hexp_simp : ((1 * K₂ : ℕ) : ℝ) ^ ((j : ℝ) + 1 / 2) * ((K₂ : ℝ)⁻¹) ^ (2 * j) ≤
        ((2 : ℝ) ^ (-(1 : ℝ) / 2)) ^ v := by
      rw [one_mul, inv_pow, ← Real.rpow_natCast (K₂ : ℝ) (2 * j),
        ← Real.rpow_neg hK₂_rpos.le, ← Real.rpow_add hK₂_rpos]
      have h1 : (K₂ : ℝ) ^ ((j : ℝ) + 1 / 2 + -((2 * j : ℕ) : ℝ)) ≤
          (K₂ : ℝ) ^ (-(1 : ℝ) / 2) := by
        refine Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hK₂_pos) ?_
        push_cast; linarith [show (1 : ℝ) ≤ (j : ℝ) by exact_mod_cast hj]
      refine h1.trans (le_of_eq ?_)
      simp only [K₂, Nat.cast_pow, Nat.cast_ofNat]
      rw [← Real.rpow_natCast (2 : ℝ) v, ← Real.rpow_mul (by norm_num),
        ← Real.rpow_natCast ((2 : ℝ) ^ (-(1 : ℝ) / 2)) v, ← Real.rpow_mul (by norm_num)]
      congr 1; ring
    have hB_pow : (B v) ^ (2 * j) =
        C₀ * ((A : ℝ) / Real.log (A : ℝ)) * ((2 : ℝ) ^ (-(1 : ℝ) / 2)) ^ v := by
      simp only [B, mul_pow]
      congr 1
      · rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
        push_cast; rw [one_div_mul_cancel (by positivity), Real.rpow_one]
      · simp only [r]
        rw [← pow_mul, ← Real.rpow_natCast ((2 : ℝ) ^ _) (v * (2 * j)),
          ← Real.rpow_mul (by norm_num),
          ← Real.rpow_natCast ((2 : ℝ) ^ _) v, ← Real.rpow_mul (by norm_num)]
        congr 1; push_cast; field_simp [hj_pos.ne']; ring
    calc ∑ p ∈ S_P, |block v p| ^ (2 * j)
        ≤ C₀ * ((A : ℝ) / Real.log (A : ℝ)) *
            (((1 * K₂ : ℕ) : ℝ) ^ ((j : ℝ) + 1 / 2) * ((K₂ : ℝ)⁻¹) ^ (2 * j)) := by
          linarith [hmom]
      _ ≤ C₀ * ((A : ℝ) / Real.log (A : ℝ)) * ((2 : ℝ) ^ (-(1 : ℝ) / 2)) ^ v :=
          mul_le_mul_of_nonneg_left hexp_simp (by positivity)
      _ = (B v) ^ (2 * j) := hB_pow.symm
  simp_rw [hmoll_eq]
  calc ∑ p ∈ S_P, |∑ v ∈ range L, block v p| ^ (2 * j)
      ≤ (∑ v ∈ range L, B v) ^ (2 * j) :=
        sum_abs_sum_pow_le (range L) S_P block (by omega) (fun _ _ ↦ by positivity) hB_bound
    _ = ((C₀ * ((A : ℝ) / Real.log (A : ℝ))) ^ (1 / (2 * (j : ℝ))) *
          ∑ v ∈ range L, r ^ v) ^ (2 * j) := by
        simp only [B, ← mul_sum]
    _ = C₀ * ((A : ℝ) / Real.log (A : ℝ)) * (∑ v ∈ range L, r ^ v) ^ (2 * j) := by
        rw [mul_pow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
        push_cast; rw [one_div_mul_cancel (by positivity), Real.rpow_one]
    _ ≤ C₀ * ((A : ℝ) / Real.log (A : ℝ)) * ((1 - r)⁻¹) ^ (2 * j) :=
        mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (sum_nonneg fun _ _ ↦ by positivity)
            (geom_sum_le_inv_one_sub hr_pos.le hr_lt1 L) _) (by positivity)
    _ = C₀ * ((1 - r)⁻¹) ^ (2 * j) * ((A : ℝ) / Real.log (A : ℝ)) := by ring

private lemma exists_pos_prime_hyperbolic_tail_moment_le (j : ℕ) (hj : 1 ≤ j) :
    ∃ C : ℝ, 0 < C ∧ ∀ {A K : ℕ}, 2 ≤ A → 1 ≤ K → K ^ (8 * j) ≤ A →
      ∑ p ∈ (Icc 1 A).filter Nat.Prime,
        |truncatedSingularSeries (p : ℤ) K * mollifierSum (p : ℤ) K -
          ∑ n ∈ Icc 1 K, mollifiedCoeff (p : ℤ) n| ^ (2 * j) ≤
        C * ((A : ℝ) / Real.log (A : ℝ)) * (K : ℝ) ^ (-(0.8 : ℝ) * (j : ℝ)) := by
  classical
  obtain ⟨C₀, hC₀, hconv⟩ :=
    restricted_prime_moment_general_convolution j hj (by norm_num : (0 : ℝ) < 1 / 40)
  have hj_pos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast hj
  obtain ⟨C_log, hC_log, hlog_bd⟩ :=
    natLog_add_one_le_const_mul_rpow (show (0 : ℝ) < 1 / (160 * (j : ℝ)) by positivity)
  refine ⟨C_log ^ (4 * j) * C₀ * (4 : ℝ) ^ j, by positivity, fun {A K} hA hK hAK ↦ ?_⟩
  have hA1 : (1 : ℝ) < (A : ℝ) := by exact_mod_cast (by omega : 1 < A)
  have hlogA_pos : 0 < Real.log (A : ℝ) := Real.log_pos hA1
  have hAL_nn : 0 ≤ (A : ℝ) / Real.log (A : ℝ) := by positivity
  set S_P := (Icc 1 A).filter Nat.Prime
  set L : ℕ := Nat.log 2 K + 1
  set T : Finset (ℕ × ℕ) :=
    (range L ×ˢ range L).filter (fun uv ↦ K < 4 * 2 ^ uv.1 * 2 ^ uv.2)
  set block : ℕ × ℕ → ℕ → ℝ := fun uv p ↦
    ∑ m ∈ Ico (2 ^ uv.1) (2 * 2 ^ uv.1),
      ∑ n ∈ (Ico (2 ^ uv.2) (2 * 2 ^ uv.2)).filter Squarefree,
        (if m ≤ K ∧ n ≤ K ∧ Nat.Coprime n 30 ∧ K < m * n then
          (ArithmeticFunction.moebius n : ℝ) * ((m : ℝ) * (n : ℝ))⁻¹ else 0) *
          normedLocalExpSum (p : ℤ) m * normedLocalExpSum (p : ℤ) n
  have htail_eq : ∀ p : ℕ,
      truncatedSingularSeries (p : ℤ) K * mollifierSum (p : ℤ) K -
          ∑ n ∈ Icc 1 K, mollifiedCoeff (p : ℤ) n =
        ∑ uv ∈ T, block uv p := fun p ↦ by
    rw [truncatedSingularSeries_mul_mollifierSum (p : ℤ) K, add_sub_cancel_left]
    have hprod_eq :
        ∑ uv ∈ ((Icc 1 K) ×ˢ ((Icc 1 K).filter (Nat.Coprime · 30))).filter
            (fun uv ↦ K < uv.1 * uv.2),
          (((uv.1 : ℝ) ^ 3)⁻¹ * localExpSum (p : ℤ) uv.1) *
            ((ArithmeticFunction.moebius uv.2 : ℝ) * ((uv.2 : ℝ) ^ 3)⁻¹ *
              localExpSum (p : ℤ) uv.2) =
        ∑ m ∈ Icc 1 K, ∑ n ∈ Icc 1 K,
          if Nat.Coprime n 30 ∧ K < m * n then
            (ArithmeticFunction.moebius n : ℝ) * ((m : ℝ) * (n : ℝ))⁻¹ *
              normedLocalExpSum (p : ℤ) m * normedLocalExpSum (p : ℤ) n else 0 := by
      rw [sum_filter, sum_product]
      refine sum_congr rfl fun m hm ↦ ?_
      rw [sum_filter]
      refine sum_congr rfl fun n hn ↦ ?_
      have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (mem_Icc.mp hm).1
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (mem_Icc.mp hn).1
      split_ifs
      · rw [normedLocalExpSum_def, normedLocalExpSum_def]
        field_simp [hm_pos.ne', hn_pos.ne']
      all_goals first | rfl | (exfalso; tauto)
    rw [hprod_eq, sum_Icc_dyadic_decomp K]
    have hstep2 :
        ∑ u ∈ range L, ∑ m ∈ Ico (2 ^ u) (2 * 2 ^ u),
          (if m ≤ K then ∑ n ∈ Icc 1 K,
            if Nat.Coprime n 30 ∧ K < m * n then
              (ArithmeticFunction.moebius n : ℝ) * ((m : ℝ) * (n : ℝ))⁻¹ *
                normedLocalExpSum (p : ℤ) m * normedLocalExpSum (p : ℤ) n else 0 else 0) =
        ∑ uv ∈ range L ×ˢ range L, block uv p := by
      rw [sum_product]
      refine sum_congr rfl fun u _ ↦ ?_
      have hinner : ∀ m ∈ Ico (2 ^ u) (2 * 2 ^ u),
          (if m ≤ K then ∑ n ∈ Icc 1 K,
            if Nat.Coprime n 30 ∧ K < m * n then
              (ArithmeticFunction.moebius n : ℝ) * ((m : ℝ) * (n : ℝ))⁻¹ *
                normedLocalExpSum (p : ℤ) m * normedLocalExpSum (p : ℤ) n else 0 else 0) =
          ∑ v ∈ range L, ∑ n ∈ (Ico (2 ^ v) (2 * 2 ^ v)).filter Squarefree,
            (if m ≤ K ∧ n ≤ K ∧ Nat.Coprime n 30 ∧ K < m * n then
              (ArithmeticFunction.moebius n : ℝ) * ((m : ℝ) * (n : ℝ))⁻¹ else 0) *
              normedLocalExpSum (p : ℤ) m * normedLocalExpSum (p : ℤ) n := by
        intro m _
        by_cases hmK : m ≤ K
        · simp only [hmK, ↓reduceIte, true_and]
          rw [sum_Icc_dyadic_decomp K]
          refine sum_congr rfl fun v _ ↦ ?_
          rw [sum_filter]
          refine sum_congr rfl fun n _ ↦ ?_
          by_cases hsq : Squarefree n
          · by_cases hnK : n ≤ K
            · by_cases hcond : Nat.Coprime n 30 ∧ K < m * n <;> simp [hsq, hnK, hcond]
            · simp [hsq, hnK]
          · simp [hsq, ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsq]
        · simp [hmK]
      rw [sum_congr rfl hinner, sum_comm]
    rw [hstep2]
    refine (sum_subset (filter_subset _ _) fun uv huv huvNot ↦ ?_).symm
    have hle4 : 4 * 2 ^ uv.1 * 2 ^ uv.2 ≤ K := by
      simp only [mem_filter, huv, true_and, not_lt] at huvNot; exact huvNot
    refine sum_eq_zero fun m hm ↦ sum_eq_zero fun n hn ↦ ?_
    have h1 : m * n < (2 * 2 ^ uv.1) * (2 * 2 ^ uv.2) :=
      Nat.mul_lt_mul'' (mem_Ico.mp hm).2 (mem_Ico.mp (mem_filter.mp hn).1).2
    have h2 : (2 * 2 ^ uv.1) * (2 * 2 ^ uv.2) = 4 * 2 ^ uv.1 * 2 ^ uv.2 := by ring
    have hnot : ¬ (K < m * n) := by omega
    simp [hnot]
  have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
  set M₀ : ℝ := C₀ * ((A : ℝ) / Real.log (A : ℝ)) * (4 : ℝ) ^ j * (K : ℝ) ^ (-(j : ℝ) + 1 / 40)
  have hM₀_nn : 0 ≤ M₀ := by positivity
  set B_const : ℝ := M₀ ^ (1 / (2 * (j : ℝ)))
  have hB_pow : B_const ^ (2 * j) = M₀ := by
    simp only [B_const]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hM₀_nn]
    push_cast; rw [one_div_mul_cancel (by positivity), Real.rpow_one]
  have hB_bound : ∀ uv ∈ T, ∑ p ∈ S_P, |block uv p| ^ (2 * j) ≤ B_const ^ (2 * j) := by
    intro uv huv
    rcases mem_filter.mp huv with ⟨huv_mem, huv_gt⟩
    rcases mem_product.mp huv_mem with ⟨hu_mem, hv_mem⟩
    set K₁ : ℕ := 2 ^ uv.1
    set K₂ : ℕ := 2 ^ uv.2
    have hK₁_pos : 1 ≤ K₁ := Nat.one_le_pow _ 2 (by decide)
    have hK₂_pos : 1 ≤ K₂ := Nat.one_le_pow _ 2 (by decide)
    have hK₁_le : K₁ ≤ K :=
      (Nat.pow_le_pow_right (by decide) (Nat.lt_succ_iff.mp (mem_range.mp hu_mem))).trans
        (Nat.pow_log_le_self 2 (by omega))
    have hK₂_le : K₂ ≤ K :=
      (Nat.pow_le_pow_right (by decide) (Nat.lt_succ_iff.mp (mem_range.mp hv_mem))).trans
        (Nat.pow_log_le_self 2 (by omega))
    have hAK₁₂ : (K₁ * K₂) ^ (4 * j) ≤ A := by
      have h1 : K₁ * K₂ ≤ K ^ 2 := by rw [pow_two]; exact Nat.mul_le_mul hK₁_le hK₂_le
      calc (K₁ * K₂) ^ (4 * j) ≤ (K ^ 2) ^ (4 * j) := Nat.pow_le_pow_left h1 _
        _ = K ^ (8 * j) := by rw [← pow_mul]; congr 1; ring
        _ ≤ A := hAK
    set β : ℕ → ℕ → ℝ := fun m n ↦
      if m ∈ Ico K₁ (2 * K₁) ∧ n ∈ Ico K₂ (2 * K₂) ∧
          m ≤ K ∧ n ≤ K ∧ Nat.Coprime n 30 ∧ K < m * n then
        (ArithmeticFunction.moebius n : ℝ) * ((m : ℝ) * (n : ℝ))⁻¹ else 0
    have hβ_supp : ∀ m n, (m ∉ Ico K₁ (2 * K₁) ∨ n ∉ Ico K₂ (2 * K₂)) → β m n = 0 := by
      intro m n hmn; simp only [β]; rw [ite_eq_right_iff]; rintro ⟨hm, hn, _⟩
      exact hmn.elim (fun h ↦ absurd hm h) (fun h ↦ absurd hn h)
    have hβ_bd : ∀ m n, |β m n| ≤ ((K₁ * K₂ : ℕ) : ℝ)⁻¹ := by
      intro m n; simp only [β]
      split_ifs with h
      · rcases h with ⟨hm, hn, _⟩
        have hmul_ge : ((K₁ * K₂ : ℕ) : ℝ) ≤ (m : ℝ) * (n : ℝ) := by
          push_cast
          exact mul_le_mul (by exact_mod_cast (mem_Ico.mp hm).1)
            (by exact_mod_cast (mem_Ico.mp hn).1) (by positivity) (by positivity)
        rw [abs_mul, abs_of_nonneg (a := ((m : ℝ) * (n : ℝ))⁻¹) (by positivity)]
        calc |(ArithmeticFunction.moebius n : ℝ)| * ((m : ℝ) * (n : ℝ))⁻¹
            ≤ 1 * ((m : ℝ) * (n : ℝ))⁻¹ :=
              mul_le_mul_of_nonneg_right (abs_moebius_le_one n) (by positivity)
          _ = ((m : ℝ) * (n : ℝ))⁻¹ := one_mul _
          _ ≤ ((K₁ * K₂ : ℕ) : ℝ)⁻¹ := inv_anti₀ (by positivity) hmul_ge
      · rw [abs_zero]; positivity
    have hblock_eq : ∀ p : ℕ, block uv p =
        ∑ m ∈ Ico K₁ (2 * K₁), ∑ n ∈ (Ico K₂ (2 * K₂)).filter Squarefree,
          β m n * normedLocalExpSum (p : ℤ) m * normedLocalExpSum (p : ℤ) n := fun p ↦ by
      refine sum_congr rfl fun m hm ↦ sum_congr rfl fun n hn ↦ ?_
      have hnIco : n ∈ Ico K₂ (2 * K₂) := (mem_filter.mp hn).1
      simp only [β, hm, hnIco, true_and]
    have hmom := hconv hA hK₁_pos hK₂_pos hAK₁₂ β (((K₁ * K₂ : ℕ) : ℝ)⁻¹) hβ_supp hβ_bd
    simp_rw [← hblock_eq] at hmom
    have hK₁₂_rpos : (0 : ℝ) < ((K₁ * K₂ : ℕ) : ℝ) := by positivity
    have hK₁₂_gt : (K : ℝ) / 4 ≤ ((K₁ * K₂ : ℕ) : ℝ) := by
      rw [div_le_iff₀ (by norm_num)]
      have : K < 4 * K₁ * K₂ := huv_gt
      exact_mod_cast (by linarith : K ≤ (K₁ * K₂) * 4)
    have hK₁₂_pow : ((K₁ * K₂ : ℕ) : ℝ) ^ ((j : ℝ) + 1 / 40) *
        (((K₁ * K₂ : ℕ) : ℝ)⁻¹) ^ (2 * j) ≤
        (4 : ℝ) ^ j * (K : ℝ) ^ (-(j : ℝ) + 1 / 40) := by
      rw [inv_pow, ← Real.rpow_natCast ((K₁ * K₂ : ℕ) : ℝ) (2 * j),
        ← Real.rpow_neg hK₁₂_rpos.le, ← Real.rpow_add hK₁₂_rpos,
        show (j : ℝ) + 1 / 40 + -((2 * j : ℕ) : ℝ) = -(j : ℝ) + 1 / 40 by push_cast; ring]
      have hexp_neg : -(j : ℝ) + 1 / 40 ≤ 0 := by
        linarith [show (1 : ℝ) ≤ (j : ℝ) by exact_mod_cast hj]
      calc ((K₁ * K₂ : ℕ) : ℝ) ^ (-(j : ℝ) + 1 / 40)
          ≤ ((K : ℝ) / 4) ^ (-(j : ℝ) + 1 / 40) :=
            Real.rpow_le_rpow_of_nonpos (by positivity) hK₁₂_gt hexp_neg
        _ = (K : ℝ) ^ (-(j : ℝ) + 1 / 40) / (4 : ℝ) ^ (-(j : ℝ) + 1 / 40) :=
            Real.div_rpow hK_pos.le (by norm_num) _
        _ = (4 : ℝ) ^ ((j : ℝ) - 1 / 40) * (K : ℝ) ^ (-(j : ℝ) + 1 / 40) := by
            rw [div_eq_mul_inv, ← Real.rpow_neg (by norm_num),
              show -(-(j : ℝ) + 1 / 40) = (j : ℝ) - 1 / 40 by ring, mul_comm]
        _ ≤ (4 : ℝ) ^ j * (K : ℝ) ^ (-(j : ℝ) + 1 / 40) := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            rw [← Real.rpow_natCast (4 : ℝ) j]
            exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    rw [hB_pow]
    calc ∑ p ∈ S_P, |block uv p| ^ (2 * j)
        ≤ C₀ * ((A : ℝ) / Real.log (A : ℝ)) *
            (((K₁ * K₂ : ℕ) : ℝ) ^ ((j : ℝ) + 1 / 40) *
              (((K₁ * K₂ : ℕ) : ℝ)⁻¹) ^ (2 * j)) := by linarith [hmom]
      _ ≤ C₀ * ((A : ℝ) / Real.log (A : ℝ)) * ((4 : ℝ) ^ j * (K : ℝ) ^ (-(j : ℝ) + 1 / 40)) :=
          mul_le_mul_of_nonneg_left hK₁₂_pow (by positivity)
      _ = M₀ := by dsimp only [M₀]; ring
  have hT_card : (T.card : ℝ) ≤ (L : ℝ) ^ 2 := by
    have h1 : T.card ≤ L * L := (card_filter_le _ _).trans (by simp)
    calc (T.card : ℝ) ≤ ((L * L : ℕ) : ℝ) := by exact_mod_cast h1
      _ = (L : ℝ) ^ 2 := by push_cast; ring
  have hT_pow : (T.card : ℝ) ^ (2 * j) ≤ C_log ^ (4 * j) * (K : ℝ) ^ ((1 : ℝ) / 40) := by
    calc (T.card : ℝ) ^ (2 * j)
        ≤ ((L : ℝ) ^ 2) ^ (2 * j) := pow_le_pow_left₀ (Nat.cast_nonneg _) hT_card _
      _ = (L : ℝ) ^ (4 * j) := by rw [← pow_mul]; congr 1; ring
      _ ≤ (C_log * (K : ℝ) ^ (1 / (160 * (j : ℝ)))) ^ (4 * j) :=
          pow_le_pow_left₀ (Nat.cast_nonneg _) (hlog_bd K hK) _
      _ = C_log ^ (4 * j) * ((K : ℝ) ^ (1 / (160 * (j : ℝ)))) ^ (4 * j) := mul_pow _ _ _
      _ = C_log ^ (4 * j) * (K : ℝ) ^ ((1 : ℝ) / 40) := by
          rw [← Real.rpow_natCast ((K : ℝ) ^ _) (4 * j), ← Real.rpow_mul hK_pos.le]
          congr 2; push_cast; field_simp [hj_pos.ne']; norm_num
  simp_rw [htail_eq]
  calc ∑ p ∈ S_P, |∑ uv ∈ T, block uv p| ^ (2 * j)
      ≤ (∑ _uv ∈ T, B_const) ^ (2 * j) :=
        sum_abs_sum_pow_le T S_P block (by omega) (fun _ _ ↦ by positivity) hB_bound
    _ = (T.card : ℝ) ^ (2 * j) * M₀ := by rw [sum_const, nsmul_eq_mul, mul_pow, hB_pow]
    _ ≤ (C_log ^ (4 * j) * (K : ℝ) ^ ((1 : ℝ) / 40)) * M₀ :=
        mul_le_mul_of_nonneg_right hT_pow hM₀_nn
    _ = C_log ^ (4 * j) * C₀ * (4 : ℝ) ^ j * ((A : ℝ) / Real.log (A : ℝ)) *
          ((K : ℝ) ^ ((1 : ℝ) / 40) * (K : ℝ) ^ (-(j : ℝ) + 1 / 40)) := by
        simp only [M₀]; ring
    _ ≤ C_log ^ (4 * j) * C₀ * (4 : ℝ) ^ j * ((A : ℝ) / Real.log (A : ℝ)) *
          (K : ℝ) ^ (-(0.8 : ℝ) * (j : ℝ)) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [← Real.rpow_add hK_pos]
        exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hK)
          (by linarith [show (1 : ℝ) ≤ (j : ℝ) by exact_mod_cast hj])

/-! ### 3. Bound for the Small-Euler-Product Primes $\mathscr{E}_2 \cap \mathbb{P}$ -/

private lemma exists_pos_card_primes_small_mollified_sum_le (j : ℕ) (hj : 1 ≤ j)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ {A K : ℕ}, 2 ≤ A → 1 ≤ K → K ^ (8 * j) ≤ A → ∀ {η : ℝ}, 0 < η →
      ((((Icc 1 A).filter Nat.Prime).filter
        (fun p : ℕ ↦ ¬ ((p : ℤ) ≡ 4 [ZMOD 9] ∨ (p : ℤ) ≡ -4 [ZMOD 9]) ∧
          |∑ n ∈ Icc 1 K, mollifiedCoeff (p : ℤ) n| ≤ 2 * η ^ ((1 : ℝ) / 10))).card : ℝ) ≤
        C * ((A : ℝ) / Real.log (A : ℝ)) * (η ^ ((1.8 : ℝ) * (j : ℝ)) +
          (A : ℝ) ^ ε * (K : ℝ) ^ (-(1.5 : ℝ) * (j : ℝ))) := by
  have hj_pos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast hj
  set ε' : ℝ := ε / (18 * (j : ℝ) + 3)
  have hε' : 0 < ε' := div_pos hε (by positivity)
  obtain ⟨_, _, ⟨c₀, C₀, hc₀, hC₀, hprod⟩, htail_all⟩ := mollifiedCoeff_series_to_eulerProduct
  obtain ⟨C₄, hC₄, htail⟩ := htail_all hε'
  obtain ⟨C_pi, hC_pi, hpi⟩ := exists_pos_card_primes_le
  set c_prime : ℝ := c₀ * (1 / 2 : ℝ) ^ C₀
  have hc_prime : 0 < c_prime := by positivity
  set C_const : ℝ := C_pi * c_prime ^ (-(18 * (j : ℝ))) * (2 : ℝ) ^ (18 * (j : ℝ)) *
    max ((2 : ℝ) ^ (18 * (j : ℝ))) (C₄ ^ (18 * (j : ℝ)))
  refine ⟨C_const, by positivity, fun {A K} hA hK hAK {η} hη ↦ ?_⟩
  set E₂ := ((Icc 1 A).filter Nat.Prime).filter (fun p : ℕ ↦
    ¬ ((p : ℤ) ≡ 4 [ZMOD 9] ∨ (p : ℤ) ≡ -4 [ZMOD 9]) ∧
      |∑ n ∈ Icc 1 K, mollifiedCoeff (p : ℤ) n| ≤ 2 * η ^ ((1 : ℝ) / 10))
  have hA_pos : (0 : ℝ) < (A : ℝ) := by positivity
  have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
  have hlogA_pos : 0 < Real.log (A : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < A))
  by_cases hE₂ : E₂.Nonempty
  · obtain ⟨p₀, hp₀⟩ := hE₂
    rcases mem_filter.mp hp₀ with ⟨hp₀P, hmod, hsum_le⟩
    rcases mem_filter.mp hp₀P with ⟨hp₀Icc, hp₀_pr⟩
    have hp₀_ne : (p₀ : ℤ) ≠ 0 := by exact_mod_cast hp₀_pr.ne_zero
    have hp₀_le : p₀ ≤ A := (mem_Icc.mp hp₀Icc).2
    have hp₀_S1 : (p₀ : ℤ) ∈ nearlySquarefreeSet ((1 : ℕ) : ℝ) := by
      rw [Nat.cast_one]
      exact natCast_mem_nearlySquarefreeSet_one_iff.mpr ⟨hp₀_pr.pos, hp₀_pr.squarefree⟩
    have hγ_ge : c_prime ≤ eulerProductGamma (p₀ : ℤ) := by
      have h1 := (hprod hp₀_ne hmod).2.2
      rw [Int.natAbs_natCast, hp₀_pr.primeFactors, prod_singleton] at h1
      have hp2 : (2 : ℝ) ≤ (p₀ : ℝ) := by exact_mod_cast hp₀_pr.two_le
      have hsub_ge : (1 / 2 : ℝ) ≤ 1 - (p₀ : ℝ)⁻¹ := by
        have : (p₀ : ℝ)⁻¹ ≤ 1 / 2 := (inv_anti₀ (by norm_num) hp2).trans_eq (by norm_num)
        linarith
      exact (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (by norm_num) hsub_ge hC₀.le) hc₀.le).trans h1
    have hγ_diff := (htail le_rfl hK hmod hp₀_S1).2
    rw [Int.natAbs_natCast, Nat.cast_one, mul_one] at hγ_diff
    set X : ℝ := 2 * η ^ ((1 : ℝ) / 10)
    set Y : ℝ := C₄ * (A : ℝ) ^ ε' * (K : ℝ) ^ (ε' - (1 : ℝ) / 12)
    set R : ℝ := X + Y
    have hX_pos : 0 < X := by positivity
    have hY_pos : 0 < Y := by positivity
    have hR_pos : 0 < R := by positivity
    have hγ_le_R : eulerProductGamma (p₀ : ℤ) ≤ R := by
      have h1 : eulerProductGamma (p₀ : ℤ) ≤ |∑ n ∈ Icc 1 K, mollifiedCoeff (p₀ : ℤ) n| +
          |(∑ n ∈ Icc 1 K, mollifiedCoeff (p₀ : ℤ) n) - eulerProductGamma (p₀ : ℤ)| := by
        linarith [neg_abs_le ((∑ n ∈ Icc 1 K, mollifiedCoeff (p₀ : ℤ) n) -
            eulerProductGamma (p₀ : ℤ)),
          le_abs_self (∑ n ∈ Icc 1 K, mollifiedCoeff (p₀ : ℤ) n)]
      have hK_pow : (K : ℝ) ^ (ε' - (1 : ℝ) / 6) ≤ (K : ℝ) ^ (ε' - (1 : ℝ) / 12) :=
        Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hK) (by linarith)
      have h2 : C₄ * (p₀ : ℝ) ^ ε' * (K : ℝ) ^ (ε' - (1 : ℝ) / 6) ≤ Y := by
        calc C₄ * (p₀ : ℝ) ^ ε' * (K : ℝ) ^ (ε' - (1 : ℝ) / 6)
            ≤ C₄ * (A : ℝ) ^ ε' * (K : ℝ) ^ (ε' - (1 : ℝ) / 12) :=
              mul_le_mul (mul_le_mul_of_nonneg_left
                (Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hp₀_le) hε'.le)
                hC₄.le) hK_pow (by positivity) (by positivity)
          _ = Y := rfl
      linarith
    have h1_le_R : 1 ≤ c_prime ^ (-(18 * (j : ℝ))) * R ^ (18 * (j : ℝ)) := by
      have hratio : 1 ≤ R / c_prime := (one_le_div hc_prime).mpr (hγ_ge.trans hγ_le_R)
      calc (1 : ℝ) ≤ (R / c_prime) ^ (18 * (j : ℝ)) :=
            Real.one_le_rpow hratio (by positivity)
        _ = c_prime ^ (-(18 * (j : ℝ))) * R ^ (18 * (j : ℝ)) := by
            rw [Real.div_rpow hR_pos.le hc_prime.le, div_eq_mul_inv,
              ← Real.rpow_neg hc_prime.le, mul_comm]
    have hX_pow : X ^ (18 * (j : ℝ)) = (2 : ℝ) ^ (18 * (j : ℝ)) * η ^ ((1.8 : ℝ) * (j : ℝ)) := by
      simp only [X]; rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul hη.le]
      congr 2; ring
    have hY_pow : Y ^ (18 * (j : ℝ)) ≤
        C₄ ^ (18 * (j : ℝ)) * ((A : ℝ) ^ ε * (K : ℝ) ^ (-(1.5 : ℝ) * (j : ℝ))) := by
      simp only [Y]
      rw [Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow hC₄.le (by positivity),
        ← Real.rpow_mul hA_pos.le, ← Real.rpow_mul hK_pos.le]
      have hK_split : (K : ℝ) ^ ((ε' - 1 / 12) * (18 * (j : ℝ))) =
          (K : ℝ) ^ (18 * (j : ℝ) * ε') * (K : ℝ) ^ (-(1.5 : ℝ) * (j : ℝ)) := by
        rw [← Real.rpow_add hK_pos]; congr 1; ring
      rw [hK_split]
      have hK_to_A : (K : ℝ) ^ (18 * (j : ℝ) * ε') ≤ (A : ℝ) ^ (3 * ε') := by
        calc (K : ℝ) ^ (18 * (j : ℝ) * ε')
            ≤ (K : ℝ) ^ (24 * (j : ℝ) * ε') :=
              Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hK) (by nlinarith)
          _ = ((K : ℝ) ^ (8 * j)) ^ (3 * ε') := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul hK_pos.le]; congr 1; push_cast; ring
          _ ≤ (A : ℝ) ^ (3 * ε') :=
              Real.rpow_le_rpow (by positivity) (by exact_mod_cast hAK) (by positivity)
      calc C₄ ^ (18 * (j : ℝ)) * (A : ℝ) ^ (ε' * (18 * (j : ℝ))) *
            ((K : ℝ) ^ (18 * (j : ℝ) * ε') * (K : ℝ) ^ (-(1.5 : ℝ) * (j : ℝ)))
          ≤ C₄ ^ (18 * (j : ℝ)) * (A : ℝ) ^ (ε' * (18 * (j : ℝ))) *
              ((A : ℝ) ^ (3 * ε') * (K : ℝ) ^ (-(1.5 : ℝ) * (j : ℝ))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hK_to_A (by positivity))
              (by positivity)
        _ = C₄ ^ (18 * (j : ℝ)) * (((A : ℝ) ^ (ε' * (18 * (j : ℝ))) * (A : ℝ) ^ (3 * ε')) *
              (K : ℝ) ^ (-(1.5 : ℝ) * (j : ℝ))) := by ring
        _ = C₄ ^ (18 * (j : ℝ)) * ((A : ℝ) ^ ε * (K : ℝ) ^ (-(1.5 : ℝ) * (j : ℝ))) := by
            rw [← Real.rpow_add hA_pos]; congr 3; simp only [ε']
            have hne : (18 * (j : ℝ) + 3) ≠ 0 := by positivity
            field_simp [hne]
    have hR_pow : R ^ (18 * (j : ℝ)) ≤
        (2 : ℝ) ^ (18 * (j : ℝ)) * max ((2 : ℝ) ^ (18 * (j : ℝ))) (C₄ ^ (18 * (j : ℝ))) *
          (η ^ ((1.8 : ℝ) * (j : ℝ)) + (A : ℝ) ^ ε * (K : ℝ) ^ (-(1.5 : ℝ) * (j : ℝ))) := by
      calc R ^ (18 * (j : ℝ))
          ≤ (2 : ℝ) ^ (18 * (j : ℝ)) * (X ^ (18 * (j : ℝ)) + Y ^ (18 * (j : ℝ))) :=
            rpow_add_le_two_rpow hX_pos.le hY_pos.le (by positivity)
        _ ≤ (2 : ℝ) ^ (18 * (j : ℝ)) *
              ((2 : ℝ) ^ (18 * (j : ℝ)) * η ^ ((1.8 : ℝ) * (j : ℝ)) +
                C₄ ^ (18 * (j : ℝ)) * ((A : ℝ) ^ ε * (K : ℝ) ^ (-(1.5 : ℝ) * (j : ℝ)))) :=
            mul_le_mul_of_nonneg_left (by linarith [hX_pow, hY_pow]) (by positivity)
        _ ≤ (2 : ℝ) ^ (18 * (j : ℝ)) *
              (max ((2 : ℝ) ^ (18 * (j : ℝ))) (C₄ ^ (18 * (j : ℝ))) *
                (η ^ ((1.8 : ℝ) * (j : ℝ)) +
                  (A : ℝ) ^ ε * (K : ℝ) ^ (-(1.5 : ℝ) * (j : ℝ)))) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            have h1 := mul_le_mul_of_nonneg_right
              (le_max_left ((2 : ℝ) ^ (18 * (j : ℝ))) (C₄ ^ (18 * (j : ℝ))))
              (Real.rpow_nonneg hη.le ((1.8 : ℝ) * (j : ℝ)))
            have h2 := mul_le_mul_of_nonneg_right
              (le_max_right ((2 : ℝ) ^ (18 * (j : ℝ))) (C₄ ^ (18 * (j : ℝ))))
              (show 0 ≤ (A : ℝ) ^ ε * (K : ℝ) ^ (-(1.5 : ℝ) * (j : ℝ)) by positivity)
            linarith
        _ = (2 : ℝ) ^ (18 * (j : ℝ)) * max ((2 : ℝ) ^ (18 * (j : ℝ))) (C₄ ^ (18 * (j : ℝ))) *
              (η ^ ((1.8 : ℝ) * (j : ℝ)) + (A : ℝ) ^ ε * (K : ℝ) ^ (-(1.5 : ℝ) * (j : ℝ))) := by
            ring
    have hcard_E₂ : (E₂.card : ℝ) ≤ C_pi * ((A : ℝ) / Real.log (A : ℝ)) := by
      have h1 : (E₂.card : ℝ) ≤ (((Icc 1 A).filter Nat.Prime).card : ℝ) := by
        exact_mod_cast card_filter_le _ _
      exact h1.trans ((hpi hA).trans_eq (by ring))
    calc (E₂.card : ℝ)
        ≤ C_pi * ((A : ℝ) / Real.log (A : ℝ)) * 1 := by linarith
      _ ≤ C_pi * ((A : ℝ) / Real.log (A : ℝ)) *
            (c_prime ^ (-(18 * (j : ℝ))) * R ^ (18 * (j : ℝ))) :=
          mul_le_mul_of_nonneg_left h1_le_R (by positivity)
      _ ≤ C_pi * ((A : ℝ) / Real.log (A : ℝ)) * (c_prime ^ (-(18 * (j : ℝ))) *
            ((2 : ℝ) ^ (18 * (j : ℝ)) * max ((2 : ℝ) ^ (18 * (j : ℝ))) (C₄ ^ (18 * (j : ℝ))) *
              (η ^ ((1.8 : ℝ) * (j : ℝ)) + (A : ℝ) ^ ε * (K : ℝ) ^ (-(1.5 : ℝ) * (j : ℝ))))) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hR_pow (by positivity)) (by positivity)
      _ = C_const * ((A : ℝ) / Real.log (A : ℝ)) *
            (η ^ ((1.8 : ℝ) * (j : ℝ)) + (A : ℝ) ^ ε * (K : ℝ) ^ (-(1.5 : ℝ) * (j : ℝ))) := by
          simp only [C_const]; ring
  · rw [Finset.not_nonempty_iff_eq_empty.mp hE₂, Finset.card_empty, Nat.cast_zero]
    positivity

/-! ### 4. Typical Lower Bound for $s_p(K)$ over Primes (Remark 1.3, H3) -/

/-- Upper bound on the density of primes $p \le A$ in the small-singular-series set
$\mathscr{E}(K; \eta)$ relative to $A / \log A$ whenever $A \ge K^{8j}$. -/
theorem exists_pos_card_primes_smallSingularSeriesSet_le (j : ℕ) (hj : 1 ≤ j) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ {A K : ℕ}, 2 ≤ A → 1 ≤ K → K ^ (8 * j) ≤ A → ∀ {η : ℝ}, 0 < η →
      ((((Finset.Icc 1 A).filter Nat.Prime).filter
          (fun p : ℕ ↦ (p : ℤ) ∈ smallSingularSeriesSet K η)).card : ℝ) /
          ((A : ℝ) / Real.log (A : ℝ)) ≤
        C * (η ^ ((1.8 : ℝ) * j) + (A : ℝ) ^ ε * (K : ℝ) ^ (-(1.5 : ℝ) * j) +
          η ^ (-(0.2 : ℝ) * j) * (K : ℝ) ^ (-(0.8 : ℝ) * j) + (K : ℝ) ^ (-(1 : ℝ) / 24)) := by
  obtain ⟨C_pi, hC_pi, hpi⟩ := exists_pos_card_primes_le
  obtain ⟨C₁, hC₁, hmoll⟩ := exists_pos_prime_mollifierSum_moment_le j hj
  obtain ⟨C₂, hC₂, hE₂_bd⟩ := exists_pos_card_primes_small_mollified_sum_le j hj hε
  obtain ⟨C₃, hC₃, htail⟩ := exists_pos_prime_hyperbolic_tail_moment_le j hj
  set C_small : ℝ := C_pi * (4096 : ℝ) ^ ((1 : ℝ) / 24)
  set C_big : ℝ := C₁ + C₂ + C₃
  refine ⟨max C_small C_big, lt_of_lt_of_le (by positivity) (le_max_left _ _),
    fun {A K} hA hK hAK {η} hη ↦ ?_⟩
  have hA1 : (1 : ℝ) < (A : ℝ) := by exact_mod_cast (by omega : 1 < A)
  have hlogA_pos : 0 < Real.log (A : ℝ) := Real.log_pos hA1
  have hAL_pos : 0 < (A : ℝ) / Real.log (A : ℝ) := div_pos (by positivity) hlogA_pos
  have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
  set t1 : ℝ := η ^ ((1.8 : ℝ) * j)
  set t2 : ℝ := (A : ℝ) ^ ε * (K : ℝ) ^ (-(1.5 : ℝ) * j)
  set t3 : ℝ := η ^ (-(0.2 : ℝ) * j) * (K : ℝ) ^ (-(0.8 : ℝ) * j)
  set t4 : ℝ := (K : ℝ) ^ (-(1 : ℝ) / 24)
  set RHS : ℝ := t1 + t2 + t3 + t4
  have ht1 : 0 ≤ t1 := by positivity
  have ht2 : 0 ≤ t2 := by positivity
  have ht3 : 0 ≤ t3 := by positivity
  have ht4 : 0 ≤ t4 := by positivity
  have hRHS_nn : 0 ≤ RHS := by positivity
  by_cases hK_small : K < 4096
  · have hcard_le :
        ((((Icc 1 A).filter Nat.Prime).filter
            (fun p : ℕ ↦ (p : ℤ) ∈ smallSingularSeriesSet K η)).card : ℝ) ≤
          C_pi * ((A : ℝ) / Real.log (A : ℝ)) := by
      have h1 : (((Icc 1 A).filter Nat.Prime).filter
            (fun p : ℕ ↦ (p : ℤ) ∈ smallSingularSeriesSet K η)).card ≤
          ((Icc 1 A).filter Nat.Prime).card := card_filter_le _ _
      exact (by exact_mod_cast h1 : _ ≤ (((Icc 1 A).filter Nat.Prime).card : ℝ)).trans
        ((hpi hA).trans_eq (by ring))
    have hdiv_le :
        ((((Icc 1 A).filter Nat.Prime).filter
            (fun p : ℕ ↦ (p : ℤ) ∈ smallSingularSeriesSet K η)).card : ℝ) /
          ((A : ℝ) / Real.log (A : ℝ)) ≤ C_pi := (div_le_iff₀ hAL_pos).mpr hcard_le
    have hK_inv : (4096 : ℝ) ^ (-(1 : ℝ) / 24) ≤ t4 :=
      Real.rpow_le_rpow_of_nonpos hK_pos (by exact_mod_cast hK_small.le) (by norm_num)
    have hpi_le : C_pi ≤ C_small * t4 := by
      calc C_pi = C_small * (4096 : ℝ) ^ (-(1 : ℝ) / 24) := by
            simp only [C_small]; rw [mul_assoc, ← Real.rpow_add (by norm_num)]; norm_num
        _ ≤ C_small * t4 := mul_le_mul_of_nonneg_left hK_inv (by positivity)
    exact hdiv_le.trans (hpi_le.trans ((mul_le_mul_of_nonneg_right (le_max_left _ _) ht4).trans
      (mul_le_mul_of_nonneg_left (by dsimp only [RHS]; linarith)
        (le_trans (by positivity) (le_max_left _ _)))))
  · set S_P := (Icc 1 A).filter Nat.Prime
    set E₁ := S_P.filter (fun p : ℕ ↦ η ^ (-(9 : ℝ) / 10) ≤ |mollifierSum (p : ℤ) K|)
    set E₂ := S_P.filter (fun p : ℕ ↦
      ¬ ((p : ℤ) ≡ 4 [ZMOD 9] ∨ (p : ℤ) ≡ -4 [ZMOD 9]) ∧
        |∑ n ∈ Icc 1 K, mollifiedCoeff (p : ℤ) n| ≤ 2 * η ^ ((1 : ℝ) / 10))
    set E₃ := S_P.filter (fun p : ℕ ↦ η ^ ((1 : ℝ) / 10) ≤
      |truncatedSingularSeries (p : ℤ) K * mollifierSum (p : ℤ) K -
        ∑ n ∈ Icc 1 K, mollifiedCoeff (p : ℤ) n|)
    have hcover : S_P.filter (fun p : ℕ ↦ (p : ℤ) ∈ smallSingularSeriesSet K η) ⊆
        E₁ ∪ E₂ ∪ E₃ := by
      intro p hp
      rcases mem_filter.mp hp with ⟨hpSP, hpSmall⟩
      by_cases h1 : p ∈ E₁
      · exact mem_union_left _ (mem_union_left _ h1)
      · by_cases h3 : p ∈ E₃
        · exact mem_union_right _ h3
        · refine mem_union_left _ (mem_union_right _ ?_)
          rcases mem_smallSingularSeriesSet_iff.mp hpSmall with ⟨hmod, hs_le⟩
          have hM_lt : |mollifierSum (p : ℤ) K| < η ^ (-(9 : ℝ) / 10) := by
            simp only [E₁, mem_filter, hpSP, true_and, not_le] at h1; exact h1
          have hT_lt : |truncatedSingularSeries (p : ℤ) K * mollifierSum (p : ℤ) K -
              ∑ n ∈ Icc 1 K, mollifiedCoeff (p : ℤ) n| < η ^ ((1 : ℝ) / 10) := by
            simp only [E₃, mem_filter, hpSP, true_and, not_le] at h3; exact h3
          have hprod_le : |truncatedSingularSeries (p : ℤ) K * mollifierSum (p : ℤ) K| ≤
              η ^ ((1 : ℝ) / 10) := by
            rw [abs_mul]
            calc |truncatedSingularSeries (p : ℤ) K| * |mollifierSum (p : ℤ) K|
                ≤ η * η ^ (-(9 : ℝ) / 10) := mul_le_mul hs_le hM_lt.le (abs_nonneg _) hη.le
              _ = η ^ (1 : ℝ) * η ^ (-(9 : ℝ) / 10) := by rw [Real.rpow_one]
              _ = η ^ ((1 : ℝ) / 10) := by rw [← Real.rpow_add hη]; congr 1; norm_num
          have hsum_le : |∑ n ∈ Icc 1 K, mollifiedCoeff (p : ℤ) n| ≤ 2 * η ^ ((1 : ℝ) / 10) := by
            have htri := abs_sub_abs_le_abs_sub
              (∑ n ∈ Icc 1 K, mollifiedCoeff (p : ℤ) n)
              (truncatedSingularSeries (p : ℤ) K * mollifierSum (p : ℤ) K)
            rw [abs_sub_comm] at htri; linarith
          exact mem_filter.mpr ⟨hpSP, hmod, hsum_le⟩
    have hcard_union :
        ((S_P.filter (fun p : ℕ ↦ (p : ℤ) ∈ smallSingularSeriesSet K η)).card : ℝ) ≤
          (E₁.card : ℝ) + (E₂.card : ℝ) + (E₃.card : ℝ) := by
      have hnat : (S_P.filter (fun p : ℕ ↦ (p : ℤ) ∈ smallSingularSeriesSet K η)).card ≤
          E₁.card + E₂.card + E₃.card := calc
        _ ≤ (E₁ ∪ E₂ ∪ E₃).card := card_le_card hcover
        _ ≤ (E₁ ∪ E₂).card + E₃.card := card_union_le _ _
        _ ≤ E₁.card + E₂.card + E₃.card := by linarith [card_union_le E₁ E₂]
      exact_mod_cast hnat
    have hE₁_le : (E₁.card : ℝ) ≤ C₁ * ((A : ℝ) / Real.log (A : ℝ)) * t1 := by
      have hmark : (E₁.card : ℝ) * η ^ (-(1.8 : ℝ) * j) ≤ C₁ * ((A : ℝ) / Real.log (A : ℝ)) := by
        have hpow_eq : (η ^ (-(9 : ℝ) / 10)) ^ (2 * j) = η ^ (-(1.8 : ℝ) * j) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hη.le]; congr 1; push_cast; ring
        calc (E₁.card : ℝ) * η ^ (-(1.8 : ℝ) * j)
            = ∑ _p ∈ E₁, (η ^ (-(9 : ℝ) / 10)) ^ (2 * j) := by
              rw [sum_const, nsmul_eq_mul, hpow_eq]
          _ ≤ ∑ p ∈ E₁, |mollifierSum (p : ℤ) K| ^ (2 * j) :=
              sum_le_sum fun p hp ↦ pow_le_pow_left₀ (by positivity) (mem_filter.mp hp).2 _
          _ ≤ ∑ p ∈ S_P, |mollifierSum (p : ℤ) K| ^ (2 * j) :=
              sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ ↦ by positivity
          _ ≤ C₁ * ((A : ℝ) / Real.log (A : ℝ)) := hmoll hA hK hAK
      have hmul := mul_le_mul_of_nonneg_right hmark (Real.rpow_nonneg hη.le ((1.8 : ℝ) * j))
      rw [mul_assoc, ← Real.rpow_add hη,
        show -(1.8 : ℝ) * (j : ℝ) + (1.8 : ℝ) * (j : ℝ) = 0 by ring,
        Real.rpow_zero, mul_one] at hmul
      exact hmul
    have hE₂_le : (E₂.card : ℝ) ≤ C₂ * ((A : ℝ) / Real.log (A : ℝ)) * (t1 + t2) :=
      hE₂_bd hA hK hAK hη
    have hE₃_le : (E₃.card : ℝ) ≤ C₃ * ((A : ℝ) / Real.log (A : ℝ)) * t3 := by
      have hmark : (E₃.card : ℝ) * η ^ ((0.2 : ℝ) * j) ≤
          C₃ * ((A : ℝ) / Real.log (A : ℝ)) * (K : ℝ) ^ (-(0.8 : ℝ) * j) := by
        have hpow_eq : (η ^ ((1 : ℝ) / 10)) ^ (2 * j) = η ^ ((0.2 : ℝ) * j) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hη.le]; congr 1; push_cast; ring
        calc (E₃.card : ℝ) * η ^ ((0.2 : ℝ) * j)
            = ∑ _p ∈ E₃, (η ^ ((1 : ℝ) / 10)) ^ (2 * j) := by
              rw [sum_const, nsmul_eq_mul, hpow_eq]
          _ ≤ ∑ p ∈ E₃, |truncatedSingularSeries (p : ℤ) K * mollifierSum (p : ℤ) K -
                ∑ n ∈ Icc 1 K, mollifiedCoeff (p : ℤ) n| ^ (2 * j) :=
              sum_le_sum fun p hp ↦ pow_le_pow_left₀ (by positivity) (mem_filter.mp hp).2 _
          _ ≤ ∑ p ∈ S_P, |truncatedSingularSeries (p : ℤ) K * mollifierSum (p : ℤ) K -
                ∑ n ∈ Icc 1 K, mollifiedCoeff (p : ℤ) n| ^ (2 * j) :=
              sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ ↦ by positivity
          _ ≤ C₃ * ((A : ℝ) / Real.log (A : ℝ)) * (K : ℝ) ^ (-(0.8 : ℝ) * j) := htail hA hK hAK
      have hmul := mul_le_mul_of_nonneg_right hmark (Real.rpow_nonneg hη.le (-(0.2 : ℝ) * j))
      rw [mul_assoc, ← Real.rpow_add hη,
        show (0.2 : ℝ) * (j : ℝ) + -(0.2 : ℝ) * (j : ℝ) = 0 by ring,
        Real.rpow_zero, mul_one] at hmul
      dsimp only [t3]; linarith
    have htotal :
        ((S_P.filter (fun p : ℕ ↦ (p : ℤ) ∈ smallSingularSeriesSet K η)).card : ℝ) ≤
          C_big * ((A : ℝ) / Real.log (A : ℝ)) * RHS := by
      have hb1 : (C₁ + C₂) * (((A : ℝ) / Real.log (A : ℝ)) * t1) ≤
          C_big * (((A : ℝ) / Real.log (A : ℝ)) * t1) :=
        mul_le_mul_of_nonneg_right (by dsimp only [C_big]; linarith) (by positivity)
      have hb2 : C₂ * (((A : ℝ) / Real.log (A : ℝ)) * t2) ≤
          C_big * (((A : ℝ) / Real.log (A : ℝ)) * t2) :=
        mul_le_mul_of_nonneg_right (by dsimp only [C_big]; linarith) (by positivity)
      have hb3 : C₃ * (((A : ℝ) / Real.log (A : ℝ)) * t3) ≤
          C_big * (((A : ℝ) / Real.log (A : ℝ)) * t3) :=
        mul_le_mul_of_nonneg_right (by dsimp only [C_big]; linarith) (by positivity)
      have hb4 : 0 ≤ C_big * (((A : ℝ) / Real.log (A : ℝ)) * t4) := by positivity
      dsimp only [RHS]
      linarith [hcard_union, hE₁_le, hE₂_le, hE₃_le]
    rw [div_le_iff₀ hAL_pos]
    calc ((S_P.filter (fun p : ℕ ↦ (p : ℤ) ∈ smallSingularSeriesSet K η)).card : ℝ)
        ≤ C_big * ((A : ℝ) / Real.log (A : ℝ)) * RHS := htotal
      _ ≤ max C_small C_big * ((A : ℝ) / Real.log (A : ℝ)) * RHS :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (le_max_right _ _) hAL_pos.le) hRHS_nn
      _ = max C_small C_big * RHS * ((A : ℝ) / Real.log (A : ℝ)) := by ring

end Papers.arxiv_2304_08674
