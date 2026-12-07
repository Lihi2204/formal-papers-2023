module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haitong Liu, Qiang Li, Hoi-To Wai,
   "Two-timescale Derivative Free Optimization for Performative Prediction with Markovian Data",
   arXiv:2310.05792, https://arxiv.org/abs/2310.05792. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Order.Interval.Finset.Nat

import Mathlib.Algebra.Field.GeomSum
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Quantitative Rate Bounds, Geometric Sums, and Forgetting Factor Trade-Off

This module proves the elementary real-analytic and finite-sum estimates used in the convergence
rate and sample complexity proofs of `arXiv:2310.05792v4`: weighted geometric sums for the
forgetting factor `λ ∈ [0, 1)`, epoch-length logarithmic threshold bounds, integral-test bounds
for finite sums of `(1 + k) ^ p` and `log (1 + k) ^ 2 * (1 + k) ^ q`, asymptotic threshold
comparisons, the quadratic inequality solver behind Lemma 4.3 (`lem:major_bound`), and the
exact global minimizers of the forgetting-factor trade-off objective.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* **Weighted geometric sums & mixing-time thresholds**:
  `Papers.arxiv_2310_05792.sum_range_lam_pow_eq`,
  `Papers.arxiv_2310_05792.sum_Icc_lam_pow_eq`,
  `Papers.arxiv_2310_05792.sum_Icc_lam_pow_le`,
  `Papers.arxiv_2310_05792.sum_Icc_lam_pow_two_mul_le`,
  `Papers.arxiv_2310_05792.sum_Icc_lam_pow_three_mul_le`,
  `Papers.arxiv_2310_05792.sum_double_lam_pow_le`,
  `Papers.arxiv_2310_05792.sum_range_double_lam_pow_le`,
  `Papers.arxiv_2310_05792.sum_Icc_lam_mul_rho_le`,
  `Papers.arxiv_2310_05792.max_pow_tau_le_inv`,
  `Papers.arxiv_2310_05792.max_pow_tau_le_div`,
  `Papers.arxiv_2310_05792.tau_mul_max_pow_tau_le_of_imp`.
* **Integral-test & finite-sum bounds**:
  `Papers.arxiv_2310_05792.sum_nat_add_one_rpow_le_of_neg`,
  `Papers.arxiv_2310_05792.sum_nat_add_one_rpow_le_two_div`,
  `Papers.arxiv_2310_05792.sum_nat_add_one_rpow_tail_le`,
  `Papers.arxiv_2310_05792.exists_const_sum_log_sq_mul_rpow_le`,
  `Papers.arxiv_2310_05792.exists_threshold_rpow_le_rpow`,
  `Papers.arxiv_2310_05792.exists_threshold_log_sq_mul_rpow_le`,
  `Papers.arxiv_2310_05792.sum_tau_sample_complexity_le`.
* **Quadratic bounds & optimal forgetting factor**:
  `Papers.arxiv_2310_05792.sq_le_two_mul_sq_add`,
  `Papers.arxiv_2310_05792.sq_le_twelve_of_quadratic`,
  `Papers.arxiv_2310_05792.forgetObj`,
  `Papers.arxiv_2310_05792.forgetObj_minimizer_of_le`,
  `Papers.arxiv_2310_05792.forgetObj_minimizer_of_gt`,
  `Papers.arxiv_2310_05792.forgetObj_minimizer_of_le_max`.

## Source correspondence

Read against `arXiv:2310.05792v4`:

* `main_results.tex`, Theorem 3.1, Corollary 3.1 (lines 68–77),
  and discussion of optimal `λ` (line 82): `sum_tau_sample_complexity_le`, `forgetObj`,
  `forgetObj_minimizer_of_le`, `forgetObj_minimizer_of_gt`, `forgetObj_minimizer_of_le_max`.
* `proof_outline.tex`, Lemmas C.2–C.4 and Lemma 4.3: geometric sum
  bounds, `max_pow_tau_le_inv`, `max_pow_tau_le_div`, `sum_nat_add_one_rpow_le_of_neg`,
  `sum_nat_add_one_rpow_le_two_div`, `sum_nat_add_one_rpow_tail_le`,
  `exists_const_sum_log_sq_mul_rpow_le`, `exists_threshold_rpow_le_rpow`,
  `sq_le_two_mul_sq_add`, `sq_le_twelve_of_quadratic`.
-/

public section

noncomputable section

namespace Papers.arxiv_2310_05792

open Filter Finset Real Set
open scoped Topology

/-! ### 1. Weighted Geometric Sums and Mixing-Time Thresholds -/

section GeometricSums

/-- Exact closed form for the `0`-based geometric partial sum `∑ j ∈ range τ, lam ^ j`
when `lam ≠ 1`. -/
theorem sum_range_lam_pow_eq {lam : ℝ} (hlam : lam ≠ 1) (τ : ℕ) :
    ∑ j ∈ Finset.range τ, lam ^ j = (1 - lam ^ τ) / (1 - lam) := by
  rw [geom_sum_eq hlam, ← neg_div_neg_eq, neg_sub, neg_sub]

/-- Exact closed form for the `1`-based reversed-weight geometric sum
`∑ m ∈ Finset.Icc 1 τ, lam ^ (τ - m)` when `lam ≠ 1`. -/
theorem sum_Icc_lam_pow_eq {lam : ℝ} (hlam : lam ≠ 1) (τ : ℕ) :
    ∑ m ∈ Finset.Icc 1 τ, lam ^ (τ - m) = (1 - lam ^ τ) / (1 - lam) := by
  have hsub : 1 - lam ≠ 0 := sub_ne_zero.mpr hlam.symm
  induction τ with
  | zero => simp
  | succ τ ih =>
    have hIcc : Finset.Icc 1 (τ + 1) = insert (τ + 1) (Finset.Icc 1 τ) := by
      ext m
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    rw [hIcc, Finset.sum_insert (by simp), Nat.sub_self, pow_zero]
    have hcongr : ∑ m ∈ Finset.Icc 1 τ, lam ^ (τ + 1 - m) =
        lam * ∑ m ∈ Finset.Icc 1 τ, lam ^ (τ - m) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      rw [Finset.mem_Icc] at hm
      have hexp : τ + 1 - m = (τ - m) + 1 := by omega
      rw [hexp, pow_succ']
    rw [hcongr, ih]
    field_simp [hsub]
    ring

/-- Upper bound `∑ j ∈ range τ, lam ^ j ≤ 1 / (1 - lam)` for `0 ≤ lam < 1`. -/
theorem sum_range_lam_pow_le {lam : ℝ} (hlam₀ : 0 ≤ lam) (hlam₁ : lam < 1) (τ : ℕ) :
    ∑ j ∈ Finset.range τ, lam ^ j ≤ 1 / (1 - lam) := by
  rw [sum_range_lam_pow_eq hlam₁.ne]
  exact div_le_div_of_nonneg_right (sub_le_self _ (pow_nonneg hlam₀ τ)) (sub_pos.mpr hlam₁).le

/-- Upper bound `∑ m ∈ Finset.Icc 1 τ, lam ^ (τ - m) ≤ 1 / (1 - lam)` for `0 ≤ lam < 1`. -/
theorem sum_Icc_lam_pow_le {lam : ℝ} (hlam₀ : 0 ≤ lam) (hlam₁ : lam < 1) (τ : ℕ) :
    ∑ m ∈ Finset.Icc 1 τ, lam ^ (τ - m) ≤ 1 / (1 - lam) := by
  rw [sum_Icc_lam_pow_eq hlam₁.ne]
  exact div_le_div_of_nonneg_right (sub_le_self _ (pow_nonneg hlam₀ τ)) (sub_pos.mpr hlam₁).le

/-- General power-scaled forgetting-factor geometric sum bound for exponent multiplier `c ≥ 1`. -/
theorem sum_Icc_lam_pow_mul_le {lam : ℝ} (hlam₀ : 0 ≤ lam) (hlam₁ : lam < 1)
    {c : ℕ} (hc : 1 ≤ c) (τ : ℕ) :
    ∑ m ∈ Finset.Icc 1 τ, lam ^ (c * (τ - m)) ≤ 1 / (1 - lam) := by
  refine le_trans (Finset.sum_le_sum fun m _ ↦ ?_) (sum_Icc_lam_pow_le hlam₀ hlam₁ τ)
  exact pow_le_pow_of_le_one hlam₀ hlam₁.le (Nat.le_mul_of_pos_left (τ - m) hc)

/-- Doubly discounted geometric sum bound `∑ m ∈ Icc 1 τ, lam ^ (2 * (τ - m)) ≤ 1 / (1 - lam)`. -/
theorem sum_Icc_lam_pow_two_mul_le {lam : ℝ} (hlam₀ : 0 ≤ lam) (hlam₁ : lam < 1) (τ : ℕ) :
    ∑ m ∈ Finset.Icc 1 τ, lam ^ (2 * (τ - m)) ≤ 1 / (1 - lam) :=
  sum_Icc_lam_pow_mul_le hlam₀ hlam₁ (by omega) τ

/-- Triply discounted geometric sum bound `∑ m ∈ Icc 1 τ, lam ^ (3 * (τ - m)) ≤ 1 / (1 - lam)`. -/
theorem sum_Icc_lam_pow_three_mul_le {lam : ℝ} (hlam₀ : 0 ≤ lam) (hlam₁ : lam < 1) (τ : ℕ) :
    ∑ m ∈ Finset.Icc 1 τ, lam ^ (3 * (τ - m)) ≤ 1 / (1 - lam) :=
  sum_Icc_lam_pow_mul_le hlam₀ hlam₁ (by omega) τ

/-- Single tail sum bound `∑ j ∈ Icc 1 (m - 1), lam ^ (τ - j) ≤ lam ^ (τ - m + 1) / (1 - lam)`
for `m ≤ τ`. -/
theorem sum_Icc_lam_pow_sub_le {lam : ℝ} (hlam₀ : 0 ≤ lam) (hlam₁ : lam < 1)
    {m τ : ℕ} (hmτ : m ≤ τ) :
    ∑ j ∈ Finset.Icc 1 (m - 1), lam ^ (τ - j) ≤ lam ^ (τ - m + 1) / (1 - lam) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · rw [Nat.zero_sub, Finset.Icc_eq_empty (by omega), Finset.sum_empty]
    exact div_nonneg (pow_nonneg hlam₀ _) (sub_pos.mpr hlam₁).le
  · have hcongr : ∑ j ∈ Finset.Icc 1 (m - 1), lam ^ (τ - j) =
        lam ^ (τ - m + 1) * ∑ j ∈ Finset.Icc 1 (m - 1), lam ^ (m - 1 - j) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [Finset.mem_Icc] at hj
      have hexp : τ - j = (τ - m + 1) + (m - 1 - j) := by omega
      rw [hexp, pow_add]
    rw [hcongr]
    calc
      lam ^ (τ - m + 1) * ∑ j ∈ Finset.Icc 1 (m - 1), lam ^ (m - 1 - j)
          ≤ lam ^ (τ - m + 1) * (1 / (1 - lam)) :=
            mul_le_mul_of_nonneg_left (sum_Icc_lam_pow_le hlam₀ hlam₁ (m - 1))
              (pow_nonneg hlam₀ _)
      _ = lam ^ (τ - m + 1) / (1 - lam) := mul_one_div _ _

/-- Double discounted geometric sum bound for `m ≤ τ`:
`∑ ℓ ∈ Icc 1 m, ∑ j ∈ Icc 1 (ℓ - 1), lam ^ (τ - j) ≤ lam ^ (τ - m + 1) / (1 - lam) ^ 2`. -/
theorem sum_double_lam_pow_le {lam : ℝ} (hlam₀ : 0 ≤ lam) (hlam₁ : lam < 1)
    {m τ : ℕ} (hmτ : m ≤ τ) :
    ∑ ℓ ∈ Finset.Icc 1 m, ∑ j ∈ Finset.Icc 1 (ℓ - 1), lam ^ (τ - j) ≤
      lam ^ (τ - m + 1) / (1 - lam) ^ 2 := by
  have h1 : ∑ ℓ ∈ Finset.Icc 1 m, ∑ j ∈ Finset.Icc 1 (ℓ - 1), lam ^ (τ - j) ≤
      ∑ ℓ ∈ Finset.Icc 1 m, lam ^ (τ - ℓ + 1) / (1 - lam) := by
    refine Finset.sum_le_sum fun ℓ hℓ ↦ ?_
    rw [Finset.mem_Icc] at hℓ
    exact sum_Icc_lam_pow_sub_le hlam₀ hlam₁ (hℓ.2.trans hmτ)
  refine h1.trans ?_
  have hfac : ∑ ℓ ∈ Finset.Icc 1 m, lam ^ (τ - ℓ + 1) / (1 - lam) =
      (lam ^ (τ - m + 1) / (1 - lam)) * ∑ ℓ ∈ Finset.Icc 1 m, lam ^ (m - ℓ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun ℓ hℓ ↦ ?_
    rw [Finset.mem_Icc] at hℓ
    have hexp : τ - ℓ + 1 = (τ - m + 1) + (m - ℓ) := by omega
    rw [hexp, pow_add, div_mul_eq_mul_div]
  rw [hfac]
  calc
    (lam ^ (τ - m + 1) / (1 - lam)) * ∑ ℓ ∈ Finset.Icc 1 m, lam ^ (m - ℓ)
        ≤ (lam ^ (τ - m + 1) / (1 - lam)) * (1 / (1 - lam)) := by
          refine mul_le_mul_of_nonneg_left (sum_Icc_lam_pow_le hlam₀ hlam₁ m) ?_
          exact div_nonneg (pow_nonneg hlam₀ _) (sub_pos.mpr hlam₁).le
    _ = lam ^ (τ - m + 1) / (1 - lam) ^ 2 := by rw [div_mul_div_comm, mul_one, sq]

/-- Zero-based tail sum bound `∑ j ∈ range ℓ, lam ^ (τ - 1 - j) ≤ lam ^ (τ - ℓ) / (1 - lam)`
for `ℓ ≤ τ`. -/
theorem sum_range_lam_pow_sub_le {lam : ℝ} (hlam₀ : 0 ≤ lam) (hlam₁ : lam < 1)
    {ℓ τ : ℕ} (hℓτ : ℓ ≤ τ) :
    ∑ j ∈ Finset.range ℓ, lam ^ (τ - 1 - j) ≤ lam ^ (τ - ℓ) / (1 - lam) := by
  have hfac : ∑ j ∈ Finset.range ℓ, lam ^ (τ - 1 - j) =
      lam ^ (τ - ℓ) * ∑ j ∈ Finset.range ℓ, lam ^ (ℓ - 1 - j) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Finset.mem_range] at hj
    have hexp : τ - 1 - j = (τ - ℓ) + (ℓ - 1 - j) := by omega
    rw [hexp, pow_add]
  have href : ∑ j ∈ Finset.range ℓ, lam ^ (ℓ - 1 - j) = ∑ j ∈ Finset.range ℓ, lam ^ j :=
    Finset.sum_range_reflect (fun j ↦ lam ^ j) ℓ
  rw [hfac, href]
  calc
    lam ^ (τ - ℓ) * ∑ j ∈ Finset.range ℓ, lam ^ j
        ≤ lam ^ (τ - ℓ) * (1 / (1 - lam)) :=
          mul_le_mul_of_nonneg_left (sum_range_lam_pow_le hlam₀ hlam₁ ℓ) (pow_nonneg hlam₀ _)
    _ = lam ^ (τ - ℓ) / (1 - lam) := mul_one_div _ _

/-- Zero-based double discounted geometric sum bound for `m < τ` over `range (m + 1)`. -/
theorem sum_range_double_lam_pow_le {lam : ℝ} (hlam₀ : 0 ≤ lam) (hlam₁ : lam < 1)
    {m τ : ℕ} (hmτ : m < τ) :
    ∑ ℓ ∈ Finset.range (m + 1), ∑ j ∈ Finset.range ℓ, lam ^ (τ - 1 - j) ≤
      lam ^ (τ - m) / (1 - lam) ^ 2 := by
  have h1 : ∑ ℓ ∈ Finset.range (m + 1), ∑ j ∈ Finset.range ℓ, lam ^ (τ - 1 - j) ≤
      ∑ ℓ ∈ Finset.range (m + 1), lam ^ (τ - ℓ) / (1 - lam) := by
    refine Finset.sum_le_sum fun ℓ hℓ ↦ ?_
    rw [Finset.mem_range] at hℓ
    exact sum_range_lam_pow_sub_le hlam₀ hlam₁ (by omega)
  refine h1.trans ?_
  have hfac : ∑ ℓ ∈ Finset.range (m + 1), lam ^ (τ - ℓ) / (1 - lam) =
      (lam ^ (τ - m) / (1 - lam)) * ∑ ℓ ∈ Finset.range (m + 1), lam ^ (m - ℓ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun ℓ hℓ ↦ ?_
    rw [Finset.mem_range] at hℓ
    have hexp : τ - ℓ = (τ - m) + (m - ℓ) := by omega
    rw [hexp, pow_add, div_mul_eq_mul_div]
  have href : ∑ ℓ ∈ Finset.range (m + 1), lam ^ (m - ℓ) =
      ∑ ℓ ∈ Finset.range (m + 1), lam ^ ℓ :=
    Finset.sum_range_reflect (fun ℓ ↦ lam ^ ℓ) (m + 1)
  rw [hfac, href]
  calc
    (lam ^ (τ - m) / (1 - lam)) * ∑ ℓ ∈ Finset.range (m + 1), lam ^ ℓ
        ≤ (lam ^ (τ - m) / (1 - lam)) * (1 / (1 - lam)) := by
          refine mul_le_mul_of_nonneg_left (sum_range_lam_pow_le hlam₀ hlam₁ (m + 1)) ?_
          exact div_nonneg (pow_nonneg hlam₀ _) (sub_pos.mpr hlam₁).le
    _ = lam ^ (τ - m) / (1 - lam) ^ 2 := by rw [div_mul_div_comm, mul_one, sq]

/-- Zero-based double discounted geometric sum bound for `m ≤ τ` over `range m`. -/
theorem sum_range_double_lam_pow_lt_le {lam : ℝ} (hlam₀ : 0 ≤ lam) (hlam₁ : lam < 1)
    {m τ : ℕ} (hmτ : m ≤ τ) :
    ∑ ℓ ∈ Finset.range m, ∑ j ∈ Finset.range ℓ, lam ^ (τ - 1 - j) ≤
      lam ^ (τ - m + 1) / (1 - lam) ^ 2 := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp only [Finset.range_zero, Finset.sum_empty]
    exact div_nonneg (pow_nonneg hlam₀ _) (sq_nonneg _)
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
    have hle := sum_range_double_lam_pow_le hlam₀ hlam₁ (by omega : k < τ)
    have hexp : τ - k = τ - (k + 1) + 1 := by omega
    rwa [hexp] at hle

/-- Convolution bound `∑ m ∈ Icc 1 τ, lam ^ (τ - m) * ρ ^ m ≤ (τ : ℝ) * (max ρ lam) ^ τ`. -/
theorem sum_Icc_lam_mul_rho_le {ρ lam : ℝ} (hρ₀ : 0 ≤ ρ) (hlam₀ : 0 ≤ lam) (τ : ℕ) :
    ∑ m ∈ Finset.Icc 1 τ, lam ^ (τ - m) * ρ ^ m ≤ (τ : ℝ) * (max ρ lam) ^ τ := by
  calc
    ∑ m ∈ Finset.Icc 1 τ, lam ^ (τ - m) * ρ ^ m
        ≤ ∑ _m ∈ Finset.Icc 1 τ, (max ρ lam) ^ τ := by
          refine Finset.sum_le_sum fun m hm ↦ ?_
          rw [Finset.mem_Icc] at hm
          have h1 : lam ^ (τ - m) ≤ (max ρ lam) ^ (τ - m) :=
            pow_le_pow_left₀ hlam₀ (le_max_right ρ lam) (τ - m)
          have h2 : ρ ^ m ≤ (max ρ lam) ^ m :=
            pow_le_pow_left₀ hρ₀ (le_max_left ρ lam) m
          calc
            lam ^ (τ - m) * ρ ^ m ≤ (max ρ lam) ^ (τ - m) * (max ρ lam) ^ m :=
              mul_le_mul h1 h2 (pow_nonneg hρ₀ m) (pow_nonneg (le_trans hρ₀ (le_max_left ρ lam)) _)
            _ = (max ρ lam) ^ ((τ - m) + m) := (pow_add _ _ _).symm
            _ = (max ρ lam) ^ τ := by rw [Nat.sub_add_cancel hm.2]
    _ = (τ : ℝ) * (max ρ lam) ^ τ := by
          rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]

/-- Zero-based convolution bound `∑ j ∈ range τ, lam ^ (τ - 1 - j) * ρ ^ (j + 1) ≤
(τ : ℝ) * (max ρ lam) ^ τ`. -/
theorem sum_range_lam_mul_rho_le {ρ lam : ℝ} (hρ₀ : 0 ≤ ρ) (hlam₀ : 0 ≤ lam) (τ : ℕ) :
    ∑ j ∈ Finset.range τ, lam ^ (τ - 1 - j) * ρ ^ (j + 1) ≤ (τ : ℝ) * (max ρ lam) ^ τ := by
  calc
    ∑ j ∈ Finset.range τ, lam ^ (τ - 1 - j) * ρ ^ (j + 1)
        ≤ ∑ _j ∈ Finset.range τ, (max ρ lam) ^ τ := by
          refine Finset.sum_le_sum fun j hj ↦ ?_
          rw [Finset.mem_range] at hj
          have h1 : lam ^ (τ - 1 - j) ≤ (max ρ lam) ^ (τ - 1 - j) :=
            pow_le_pow_left₀ hlam₀ (le_max_right ρ lam) (τ - 1 - j)
          have h2 : ρ ^ (j + 1) ≤ (max ρ lam) ^ (j + 1) :=
            pow_le_pow_left₀ hρ₀ (le_max_left ρ lam) (j + 1)
          have hexp : τ - 1 - j + (j + 1) = τ := by omega
          calc
            lam ^ (τ - 1 - j) * ρ ^ (j + 1)
                ≤ (max ρ lam) ^ (τ - 1 - j) * (max ρ lam) ^ (j + 1) :=
                  mul_le_mul h1 h2 (pow_nonneg hρ₀ _)
                    (pow_nonneg (le_trans hρ₀ (le_max_left ρ lam)) _)
            _ = (max ρ lam) ^ (τ - 1 - j + (j + 1)) := (pow_add _ _ _).symm
            _ = (max ρ lam) ^ τ := by rw [hexp]
    _ = (τ : ℝ) * (max ρ lam) ^ τ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

/-- Real power decay `r ^ t ≤ A⁻¹` from a logarithmic threshold when `0 < r < 1` and `0 < A`. -/
theorem rpow_le_inv_of_log_div_le {r A t : ℝ} (hr₀ : 0 < r) (hr₁ : r < 1) (hA : 0 < A)
    (ht : Real.log A / Real.log (1 / r) ≤ t) :
    r ^ t ≤ A⁻¹ := by
  have hinv_gt : 1 < 1 / r := one_lt_one_div hr₀ hr₁
  have hlog_pos : 0 < Real.log (1 / r) := Real.log_pos hinv_gt
  have hmul : Real.log A ≤ t * Real.log (1 / r) := (div_le_iff₀ hlog_pos).mp ht
  have hlog_inv : Real.log (1 / r) = -Real.log r := by rw [one_div, Real.log_inv]
  have hle : Real.log r * t ≤ Real.log A⁻¹ := by
    rw [hlog_inv] at hmul
    rw [Real.log_inv]
    linarith
  calc
    r ^ t = Real.exp (Real.log r * t) := Real.rpow_def_of_pos hr₀ t
    _ ≤ Real.exp (Real.log A⁻¹) := Real.exp_le_exp.mpr hle
    _ = A⁻¹ := Real.exp_log (inv_pos.mpr hA)

/-- Integer power decay `r ^ τ ≤ A⁻¹` for `0 ≤ r < 1`, `0 < A`, and `1 ≤ τ` (covering `r = 0`). -/
theorem pow_le_inv_of_log_div_le {r A : ℝ} {τ : ℕ} (hr₀ : 0 ≤ r) (hr₁ : r < 1) (hA : 0 < A)
    (hτ₁ : 1 ≤ τ) (hτ : Real.log A / Real.log (1 / r) ≤ (τ : ℝ)) :
    r ^ τ ≤ A⁻¹ := by
  rcases eq_or_lt_of_le hr₀ with rfl | hrpos
  · rw [zero_pow (by omega)]
    exact (inv_pos.mpr hA).le
  · rw [← Real.rpow_natCast]
    exact rpow_le_inv_of_log_div_le hrpos hr₁ hA hτ

/-- Real exponent mixing-threshold bound `(max ρ lam) ^ t ≤ 1 / (1 + k)` when `max ρ lam > 0`. -/
theorem max_rpow_tau_le_inv {ρ lam t : ℝ} {k : ℕ} (hρ₁ : ρ < 1) (hlam₁ : lam < 1)
    (hpos : 0 < max ρ lam)
    (ht : Real.log (1 + (k : ℝ)) / Real.log (1 / max ρ lam) ≤ t) :
    (max ρ lam) ^ t ≤ 1 / (1 + (k : ℝ)) := by
  rw [one_div]
  exact rpow_le_inv_of_log_div_le hpos (max_lt hρ₁ hlam₁) (by positivity) ht

/-- Integer epoch-length mixing-threshold bound `(max ρ lam) ^ τ ≤ 1 / (1 + k)` for `τ ≥ 1`,
handling both `max ρ lam > 0` and `max ρ lam = 0`. -/
theorem max_pow_tau_le_inv {ρ lam : ℝ} {k τ : ℕ} (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1) (hlam₁ : lam < 1)
    (hτ₁ : 1 ≤ τ) (hτ : Real.log (1 + (k : ℝ)) / Real.log (1 / max ρ lam) ≤ (τ : ℝ)) :
    (max ρ lam) ^ τ ≤ 1 / (1 + (k : ℝ)) := by
  rw [one_div]
  exact pow_le_inv_of_log_div_le (le_trans hρ₀ (le_max_left ρ lam))
    (max_lt hρ₁ hlam₁) (by positivity) hτ₁ hτ

/-- Bound on `(τ : ℝ) * (max ρ lam) ^ τ` assuming only the logarithmic lower bound on `τ`
(no upper bound on `τ` is needed because `x ↦ x * r ^ x` is antitone on `[1 / log (1 / r), ∞)`
and globally bounded by `1 / (log (1 / r) * exp 1)`). -/
theorem tau_mul_max_pow_tau_le_of_imp {ρ lam : ℝ} {k τ : ℕ}
    (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1) (hlam₁ : lam < 1) (hτ₁ : 1 ≤ τ)
    (hτ : 0 < max ρ lam → Real.log (1 + (k : ℝ)) / Real.log (1 / max ρ lam) ≤ (τ : ℝ)) :
    (τ : ℝ) * (max ρ lam) ^ τ ≤
      ((if 0 < max ρ lam then 1 / Real.log (1 / max ρ lam) else 0) * Real.log (1 + (k : ℝ)) +
        (if 0 < max ρ lam then 4 / (Real.log (1 / max ρ lam) * Real.exp 1) else 0)) *
        (1 / (1 + (k : ℝ))) := by
  rcases eq_or_lt_of_le (le_trans hρ₀ (le_max_left ρ lam)) with hzero | hpos
  · rw [← hzero, zero_pow (by omega)]
    simp
  · set r : ℝ := max ρ lam
    have hr₁ : r < 1 := max_lt hρ₁ hlam₁
    have ha : 0 < Real.log (1 / r) := Real.log_pos (one_lt_one_div hpos hr₁)
    set a : ℝ := Real.log (1 / r)
    have hr_eq : r = Real.exp (-a) := by
      have hlog : Real.log r = -a := by simp [a, one_div]
      rw [← Real.exp_log hpos, hlog]
    have hpow_eq : (τ : ℝ) * r ^ τ = (τ : ℝ) * Real.exp (-a * (τ : ℝ)) := by
      rw [hr_eq, ← Real.rpow_natCast, ← Real.exp_mul]
    have hk_pos : (0 : ℝ) < 1 + (k : ℝ) := by positivity
    have hlog_k_nn : 0 ≤ Real.log (1 + (k : ℝ)) :=
      Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) k])
    have hRHS_eq :
        ((if 0 < r then 1 / a else 0) * Real.log (1 + (k : ℝ)) +
            (if 0 < r then 4 / (a * Real.exp 1) else 0)) * (1 / (1 + (k : ℝ))) =
          ((1 / a) * Real.log (1 + (k : ℝ)) + 4 / (a * Real.exp 1)) * (1 / (1 + (k : ℝ))) := by
      simp [hpos]
    rw [hRHS_eq, hpow_eq]
    by_cases hk4 : k < 4
    · have hexp_ub : (τ : ℝ) * Real.exp (-a * (τ : ℝ)) ≤ 1 / (a * Real.exp 1) := by
        have hlin : a * (τ : ℝ) ≤ Real.exp (a * (τ : ℝ) - 1) := by
          linarith [Real.add_one_le_exp (a * (τ : ℝ) - 1)]
        have hlin2 : a * (τ : ℝ) ≤ Real.exp (a * (τ : ℝ)) / Real.exp 1 := by
          rwa [Real.exp_sub] at hlin
        have hmul := mul_le_mul_of_nonneg_right hlin2 (Real.exp_pos (-a * (τ : ℝ))).le
        have hcancel1 : Real.exp (a * (τ : ℝ)) / Real.exp 1 * Real.exp (-a * (τ : ℝ)) =
            1 / Real.exp 1 := by
          rw [div_mul_eq_mul_div, ← Real.exp_add]
          simp
        rw [hcancel1] at hmul
        calc
          (τ : ℝ) * Real.exp (-a * (τ : ℝ))
              = (a * (τ : ℝ) * Real.exp (-a * (τ : ℝ))) / a := by field_simp [ha.ne']
          _ ≤ (1 / Real.exp 1) / a := div_le_div_of_nonneg_right hmul ha.le
          _ = 1 / (a * Real.exp 1) := by ring
      have hk_le4 : 1 + (k : ℝ) ≤ 4 := by
        have : (k : ℝ) ≤ 3 := by exact_mod_cast (by omega : k ≤ 3)
        linarith
      have h1_le : 1 ≤ 4 * (1 / (1 + (k : ℝ))) := by
        rw [mul_one_div, one_le_div hk_pos]
        exact hk_le4
      calc
        (τ : ℝ) * Real.exp (-a * (τ : ℝ))
            ≤ 1 / (a * Real.exp 1) := hexp_ub
        _ = (1 / (a * Real.exp 1)) * 1 := (mul_one _).symm
        _ ≤ (1 / (a * Real.exp 1)) * (4 * (1 / (1 + (k : ℝ)))) :=
              mul_le_mul_of_nonneg_left h1_le (by positivity)
        _ = (4 / (a * Real.exp 1)) * (1 / (1 + (k : ℝ))) := by ring
        _ ≤ ((1 / a) * Real.log (1 + (k : ℝ)) + 4 / (a * Real.exp 1)) * (1 / (1 + (k : ℝ))) := by
              refine mul_le_mul_of_nonneg_right ?_ (by positivity)
              linarith [mul_nonneg (one_div_nonneg.mpr ha.le) hlog_k_nn]
    · have hexp1_le4 : Real.exp 1 ≤ 4 := by
        have hhalf : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 2 : ℝ)) := by
          linarith [Real.add_one_le_exp (-(1 / 2 : ℝ))]
        have hrec : Real.exp (1 / 2 : ℝ) ≤ 2 := by
          rw [Real.exp_neg, inv_eq_one_div, le_div_iff₀ (Real.exp_pos (1 / 2 : ℝ))] at hhalf
          linarith
        calc
          Real.exp 1 = Real.exp (1 / 2 : ℝ) * Real.exp (1 / 2 : ℝ) := by
            rw [← Real.exp_add]; norm_num
          _ ≤ 2 * 2 := mul_le_mul hrec hrec (Real.exp_pos _).le (by norm_num)
          _ = 4 := by norm_num
      have hk_ge4 : (5 : ℝ) ≤ 1 + (k : ℝ) := by
        have : (4 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 4 ≤ k)
        linarith
      have hlog_ge1 : 1 ≤ Real.log (1 + (k : ℝ)) := by
        have h4 : Real.exp 1 ≤ 1 + (k : ℝ) := hexp1_le4.trans (by linarith)
        exact (Real.log_exp 1).symm.trans_le (Real.log_le_log (Real.exp_pos 1) h4)
      set x₀ : ℝ := Real.log (1 + (k : ℝ)) / a
      have hx₀_pos : 0 < x₀ := div_pos (by linarith) ha
      have h1_le_ax₀ : 1 ≤ a * x₀ := by
        dsimp [x₀]
        rwa [mul_div_cancel₀ _ ha.ne']
      have hx₀_le_τ : x₀ ≤ (τ : ℝ) := hτ hpos
      set h : ℝ := (τ : ℝ) - x₀
      have hh_nn : 0 ≤ h := sub_nonneg.mpr hx₀_le_τ
      have hmono : (τ : ℝ) * Real.exp (-a * (τ : ℝ)) ≤ x₀ * Real.exp (-a * x₀) := by
        have h1 : 1 + h / x₀ ≤ 1 + a * h := by
          have hinv : 1 / x₀ ≤ a := (div_le_iff₀ hx₀_pos).mpr (by linarith)
          calc
            1 + h / x₀ = 1 + (1 / x₀) * h := by ring
            _ ≤ 1 + a * h := by gcongr
        have h2 : 1 + h / x₀ ≤ Real.exp (a * h) := by
          have hexp_ah := Real.add_one_le_exp (a * h)
          linarith
        have h3 : (1 + h / x₀) * Real.exp (-a * h) ≤ 1 := by
          calc
            (1 + h / x₀) * Real.exp (-a * h) ≤ Real.exp (a * h) * Real.exp (-a * h) :=
              mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
            _ = 1 := by rw [← Real.exp_add]; simp
        have h4 : (x₀ + h) / x₀ = 1 + h / x₀ := by field_simp [hx₀_pos.ne']
        have h5 : ((x₀ + h) * Real.exp (-a * (x₀ + h))) =
            (x₀ * Real.exp (-a * x₀)) * ((1 + h / x₀) * Real.exp (-a * h)) := by
          rw [← h4, show -a * (x₀ + h) = -a * x₀ + -a * h by ring, Real.exp_add]
          field_simp [hx₀_pos.ne']
        have hτ_eq : (τ : ℝ) = x₀ + h := by dsimp [h]; ring
        rw [hτ_eq, h5]
        exact mul_le_of_le_one_right (mul_nonneg hx₀_pos.le (Real.exp_pos _).le) h3
      have hexp_x₀ : Real.exp (-a * x₀) = 1 / (1 + (k : ℝ)) := by
        have hax : -a * x₀ = -Real.log (1 + (k : ℝ)) := by
          dsimp [x₀]; field_simp [ha.ne']
        rw [hax, Real.exp_neg, Real.exp_log hk_pos, one_div]
      rw [hexp_x₀] at hmono
      calc
        (τ : ℝ) * Real.exp (-a * (τ : ℝ))
            ≤ x₀ * (1 / (1 + (k : ℝ))) := hmono
        _ = ((1 / a) * Real.log (1 + (k : ℝ))) * (1 / (1 + (k : ℝ))) := by
              dsimp [x₀]; ring
        _ ≤ ((1 / a) * Real.log (1 + (k : ℝ)) + 4 / (a * Real.exp 1)) * (1 / (1 + (k : ℝ))) := by
              refine mul_le_mul_of_nonneg_right ?_ (by positivity)
              linarith [show (0 : ℝ) ≤ 4 / (a * Real.exp 1) by positivity]


/-- Real exponent mixing-threshold bound with `(d / δ₀)` scaling when `max ρ lam > 0`. -/
theorem max_rpow_tau_le_div {ρ lam δ₀ t : ℝ} {d k : ℕ} (hρ₁ : ρ < 1) (hlam₁ : lam < 1)
    (hpos : 0 < max ρ lam) (hd : 0 < d) (hδ : 0 < δ₀)
    (ht : (Real.log (1 + (k : ℝ)) + Real.log ((d : ℝ) / δ₀)) /
      Real.log (1 / max ρ lam) ≤ t) :
    (max ρ lam) ^ t ≤ δ₀ / ((d : ℝ) * (1 + (k : ℝ))) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hk_pos : (0 : ℝ) < 1 + (k : ℝ) := by positivity
  have hlog : Real.log (1 + (k : ℝ)) + Real.log ((d : ℝ) / δ₀) =
      Real.log ((1 + (k : ℝ)) * ((d : ℝ) / δ₀)) :=
    (Real.log_mul hk_pos.ne' (div_pos hd_pos hδ).ne').symm
  rw [hlog] at ht
  have hinv := rpow_le_inv_of_log_div_le hpos (max_lt hρ₁ hlam₁)
    (mul_pos hk_pos (div_pos hd_pos hδ)) ht
  refine hinv.trans_eq ?_
  field_simp [hd_pos.ne', hk_pos.ne', hδ.ne']

/-- Integer epoch-length mixing-threshold bound with `(d / δ₀)` scaling for `τ ≥ 1`, handling
both `max ρ lam > 0` and `max ρ lam = 0`. -/
theorem max_pow_tau_le_div {ρ lam δ₀ : ℝ} {d k τ : ℕ} (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1)
    (hlam₁ : lam < 1) (hd : 0 < d) (hδ : 0 < δ₀) (hτ₁ : 1 ≤ τ)
    (hτ : (Real.log (1 + (k : ℝ)) + Real.log ((d : ℝ) / δ₀)) /
      Real.log (1 / max ρ lam) ≤ (τ : ℝ)) :
    (max ρ lam) ^ τ ≤ δ₀ / ((d : ℝ) * (1 + (k : ℝ))) := by
  rcases eq_or_lt_of_le (le_trans hρ₀ (le_max_left ρ lam)) with hzero | hpos
  · rw [← hzero, zero_pow (by omega)]
    have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
    positivity
  · rw [← Real.rpow_natCast]
    exact max_rpow_tau_le_div hρ₁ hlam₁ hpos hd hδ hτ

end GeometricSums

/-! ### 2. Integral-Test and Finite-Sum Bounds for `(1 + k) ^ p` -/

section IntegralTestAndAsymptotics

private lemma sum_nat_add_one_rpow_le_one_add_integral {p : ℝ} (hp : p ≤ 0) (t : ℕ) :
    ∑ k ∈ Finset.range (t + 1), (1 + (k : ℝ)) ^ p ≤
      1 + ∫ x in (0 : ℝ)..(t : ℝ), (1 + x) ^ p := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Finset.sum_range_succ]
    have hcont1 : ContinuousOn (fun x : ℝ ↦ (1 + x) ^ p) (Set.Icc (0 : ℝ) (t : ℝ)) := by
      refine ContinuousOn.rpow_const (continuous_const.add continuous_id).continuousOn ?_
      intro x hx
      left
      linarith [hx.1]
    have hcont2 : ContinuousOn (fun x : ℝ ↦ (1 + x) ^ p)
        (Set.Icc (t : ℝ) ((t : ℝ) + 1)) := by
      refine ContinuousOn.rpow_const (continuous_const.add continuous_id).continuousOn ?_
      intro x hx
      left
      have ht0 : (0 : ℝ) ≤ (t : ℝ) := Nat.cast_nonneg t
      linarith [hx.1]
    have hint1 : IntervalIntegrable (fun x : ℝ ↦ (1 + x) ^ p) MeasureTheory.volume
        (0 : ℝ) (t : ℝ) :=
      hcont1.intervalIntegrable_of_Icc (Nat.cast_nonneg t)
    have hint2 : IntervalIntegrable (fun x : ℝ ↦ (1 + x) ^ p) MeasureTheory.volume
        (t : ℝ) ((t : ℝ) + 1) :=
      hcont2.intervalIntegrable_of_Icc (le_add_of_nonneg_right zero_le_one)
    have hterm : (1 + ((t + 1 : ℕ) : ℝ)) ^ p ≤
        ∫ x in (t : ℝ)..((t : ℝ) + 1), (1 + x) ^ p := by
      have hcast : (1 + ((t + 1 : ℕ) : ℝ)) ^ p =
          ∫ _x in (t : ℝ)..((t : ℝ) + 1), (1 + ((t + 1 : ℕ) : ℝ)) ^ p := by
        simp [intervalIntegral.integral_const]
      rw [hcast]
      refine intervalIntegral.integral_mono_on (le_add_of_nonneg_right zero_le_one)
        intervalIntegrable_const hint2 fun x hx ↦ ?_
      have hx_pos : 0 < 1 + x := by
        have ht0 : (0 : ℝ) ≤ (t : ℝ) := Nat.cast_nonneg t
        linarith [hx.1]
      have hx_le : 1 + x ≤ 1 + ((t + 1 : ℕ) : ℝ) := by
        push_cast
        linarith [hx.2]
      exact Real.rpow_le_rpow_of_nonpos hx_pos hx_le hp
    have hsplit : (∫ x in (0 : ℝ)..(t : ℝ), (1 + x) ^ p) +
        (∫ x in (t : ℝ)..((t : ℝ) + 1), (1 + x) ^ p) =
        ∫ x in (0 : ℝ)..((t + 1 : ℕ) : ℝ), (1 + x) ^ p := by
      push_cast
      exact intervalIntegral.integral_add_adjacent_intervals hint1 hint2
    linarith

private lemma integral_one_add_rpow {p : ℝ} (hp_ne : p ≠ -1) (t : ℕ) :
    ∫ x in (0 : ℝ)..(t : ℝ), (1 + x) ^ p =
      ((1 + (t : ℝ)) ^ (p + 1) - 1) / (p + 1) := by
  have hcomp : ∫ x in (0 : ℝ)..(t : ℝ), (1 + x) ^ p =
      ∫ x in (1 : ℝ)..(1 + (t : ℝ)), x ^ p := by
    simpa [add_comm] using intervalIntegral.integral_comp_add_left (fun x : ℝ ↦ x ^ p) (1 : ℝ)
      (a := (0 : ℝ)) (b := (t : ℝ))
  have h0_notin : (0 : ℝ) ∉ Set.uIcc (1 : ℝ) (1 + (t : ℝ)) := by
    rw [Set.uIcc_of_le (by linarith [Nat.cast_nonneg (α := ℝ) t])]
    intro hmem
    linarith [hmem.1]
  rw [hcomp, integral_rpow (Or.inr ⟨hp_ne, h0_notin⟩), Real.one_rpow]

/-- Integral-test bound for `-1 < p ≤ 0`:
`∑ k ∈ range (t + 1), (1 + (k : ℝ)) ^ p ≤ (1 + (t : ℝ)) ^ (p + 1) / (p + 1)`. -/
theorem sum_nat_add_one_rpow_le_of_neg {p : ℝ} (hp₁ : -1 < p) (hp₀ : p ≤ 0) (t : ℕ) :
    ∑ k ∈ Finset.range (t + 1), (1 + (k : ℝ)) ^ p ≤
      (1 + (t : ℝ)) ^ (p + 1) / (p + 1) := by
  have hp_pos : 0 < p + 1 := by linarith
  have h := sum_nat_add_one_rpow_le_one_add_integral hp₀ t
  rw [integral_one_add_rpow hp₁.ne'] at h
  refine h.trans ?_
  have heq : 1 + ((1 + (t : ℝ)) ^ (p + 1) - 1) / (p + 1) =
      ((1 + (t : ℝ)) ^ (p + 1) + p) / (p + 1) := by
    field_simp [hp_pos.ne']
    ring
  rw [heq]
  exact div_le_div_of_nonneg_right (by linarith) hp_pos.le

/-- Unified bound for `-1 < p ≤ 1`:
`∑ k ∈ range (t + 1), (1 + (k : ℝ)) ^ p ≤ (2 / (p + 1)) * (1 + (t : ℝ)) ^ (p + 1)`. -/
theorem sum_nat_add_one_rpow_le_two_div {p : ℝ} (hp₁ : -1 < p) (hp₂ : p ≤ 1) (t : ℕ) :
    ∑ k ∈ Finset.range (t + 1), (1 + (k : ℝ)) ^ p ≤
      (2 / (p + 1)) * (1 + (t : ℝ)) ^ (p + 1) := by
  have hp_pos : 0 < p + 1 := by linarith
  have hpow_nonneg : 0 ≤ (1 + (t : ℝ)) ^ (p + 1) := by positivity
  rcases le_or_gt p 0 with hp₀ | hp₀
  · refine (sum_nat_add_one_rpow_le_of_neg hp₁ hp₀ t).trans ?_
    rw [div_eq_inv_mul, mul_comm (p + 1)⁻¹, ← div_eq_mul_inv, div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (le_mul_of_one_le_left hpow_nonneg one_le_two) hp_pos.le
  · have hsum : ∑ k ∈ Finset.range (t + 1), (1 + (k : ℝ)) ^ p ≤
        (1 + (t : ℝ)) ^ (p + 1) := by
      calc
        ∑ k ∈ Finset.range (t + 1), (1 + (k : ℝ)) ^ p
            ≤ ∑ _k ∈ Finset.range (t + 1), (1 + (t : ℝ)) ^ p := by
              refine Finset.sum_le_sum fun k hk ↦ ?_
              rw [Finset.mem_range] at hk
              refine Real.rpow_le_rpow (by positivity) ?_ hp₀.le
              have hk' : (k : ℝ) ≤ (t : ℝ) := Nat.cast_le.mpr (by omega)
              linarith
        _ = (1 + (t : ℝ)) * (1 + (t : ℝ)) ^ p := by
              rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
              push_cast
              ring
        _ = (1 + (t : ℝ)) ^ (1 : ℝ) * (1 + (t : ℝ)) ^ p := by rw [Real.rpow_one]
        _ = (1 + (t : ℝ)) ^ (p + 1) := by
              rw [← Real.rpow_add (by positivity), add_comm (1 : ℝ) p]
    refine hsum.trans ?_
    have hcoeff : 1 ≤ 2 / (p + 1) := (one_le_div hp_pos).mpr (by linarith)
    exact le_mul_of_one_le_left hpow_nonneg hcoeff

/-- Convergent tail integral bound for `p < -1`:
`∑ k ∈ range (t + 1), (1 + (k : ℝ)) ^ p ≤ 1 + 1 / (-(p + 1))`. -/
theorem sum_nat_add_one_rpow_le_of_lt_neg_one {p : ℝ} (hp : p < -1) (t : ℕ) :
    ∑ k ∈ Finset.range (t + 1), (1 + (k : ℝ)) ^ p ≤ 1 + 1 / (-(p + 1)) := by
  have h := sum_nat_add_one_rpow_le_one_add_integral (by linarith : p ≤ 0) t
  rw [integral_one_add_rpow hp.ne] at h
  refine h.trans ?_
  have hpos : 0 < -(p + 1) := by linarith
  have heq : ((1 + (t : ℝ)) ^ (p + 1) - 1) / (p + 1) =
      (1 - (1 + (t : ℝ)) ^ (p + 1)) / (-(p + 1)) := by
    rw [← neg_div_neg_eq, neg_sub]
  rw [heq]
  have hrpow_nonneg : 0 ≤ (1 + (t : ℝ)) ^ (p + 1) := by positivity
  linarith [div_le_div_of_nonneg_right (sub_le_self (1 : ℝ) hrpow_nonneg) hpos.le]

/-- Convergent tail sum bound for `β < 1 / 2`:
`∑ k ∈ range (t + 1), (1 + (k : ℝ)) ^ (2 * (β - 1)) ≤ 2 * (1 - β) / (1 - 2 * β)`. -/
theorem sum_nat_add_one_rpow_tail_le {β : ℝ} (hβ₁ : β < 1 / 2) (t : ℕ) :
    ∑ k ∈ Finset.range (t + 1), (1 + (k : ℝ)) ^ (2 * (β - 1)) ≤
      2 * (1 - β) / (1 - 2 * β) := by
  have hp : 2 * (β - 1) < -1 := by linarith
  refine (sum_nat_add_one_rpow_le_of_lt_neg_one hp t).trans_eq ?_
  have hne : 1 - 2 * β ≠ 0 := by linarith
  have heq : -(2 * (β - 1) + 1) = 1 - 2 * β := by ring
  rw [heq]
  field_simp [hne]
  ring

/-- Uniform bound on `∑ k ∈ range (t + 1), (Real.log (1 + k)) ^ 2 * (1 + k) ^ q` for `q < -1`. -/
theorem exists_const_sum_log_sq_mul_rpow_le {q : ℝ} (hq : q < -1) :
    ∃ C > 0, ∀ t : ℕ,
      ∑ k ∈ Finset.range (t + 1), (Real.log (1 + (k : ℝ))) ^ 2 * (1 + (k : ℝ)) ^ q ≤ C := by
  let f : ℕ → ℝ := fun k ↦ (Real.log (1 + (k : ℝ))) ^ 2 * (1 + (k : ℝ)) ^ q
  have hf_nonneg : ∀ k : ℕ, 0 ≤ f k := fun k ↦ by positivity
  let s : ℝ := (-q - 1) / 2
  have hs : 0 < s := by simp [s]; linarith
  have hqs : q + s < -1 := by simp [s]; linarith
  have hlo := (isLittleO_log_rpow_rpow_atTop (2 : ℝ) hs).bound zero_lt_one
  have hnat : ∀ᶠ k : ℕ in atTop,
      ‖Real.log (1 + (k : ℝ)) ^ (2 : ℝ)‖ ≤ 1 * ‖(1 + (k : ℝ)) ^ s‖ := by
    refine (tendsto_atTop_add_const_left atTop (1 : ℝ) tendsto_natCast_atTop_atTop).eventually
      hlo
  rw [eventually_atTop] at hnat
  obtain ⟨K, hK⟩ := hnat
  have hbase : Summable (fun k : ℕ ↦ (1 + (k : ℝ)) ^ (q + s)) := by
    have hsum_nat : Summable (fun n : ℕ ↦ (n : ℝ) ^ (q + s)) :=
      Real.summable_nat_rpow.mpr hqs
    exact ((summable_nat_add_iff 1).mpr hsum_nat).congr fun k ↦ by
      push_cast; rw [add_comm]
  have hshift_le : ∀ k : ℕ, f (k + K) ≤ (1 + ((k + K : ℕ) : ℝ)) ^ (q + s) := by
    intro k
    have hk := hK (k + K) (Nat.le_add_left K k)
    have hbase_pos : (0 : ℝ) < 1 + ((k + K : ℕ) : ℝ) := by positivity
    have hrpow2 : Real.log (1 + ((k + K : ℕ) : ℝ)) ^ (2 : ℝ) =
        (Real.log (1 + ((k + K : ℕ) : ℝ))) ^ 2 := Real.rpow_two _
    rw [hrpow2, one_mul, Real.norm_of_nonneg (sq_nonneg _),
      Real.norm_of_nonneg (Real.rpow_nonneg hbase_pos.le s)] at hk
    calc
      f (k + K) = (Real.log (1 + ((k + K : ℕ) : ℝ))) ^ 2 *
          (1 + ((k + K : ℕ) : ℝ)) ^ q := rfl
      _ ≤ (1 + ((k + K : ℕ) : ℝ)) ^ s * (1 + ((k + K : ℕ) : ℝ)) ^ q :=
          mul_le_mul_of_nonneg_right hk (Real.rpow_nonneg hbase_pos.le q)
      _ = (1 + ((k + K : ℕ) : ℝ)) ^ (s + q) := (Real.rpow_add hbase_pos s q).symm
      _ = (1 + ((k + K : ℕ) : ℝ)) ^ (q + s) := by rw [add_comm s q]
  have hsum_shift : Summable (fun k : ℕ ↦ f (k + K)) :=
    Summable.of_nonneg_of_le (fun k ↦ hf_nonneg (k + K)) hshift_le
      ((summable_nat_add_iff K).mpr hbase)
  have hf_sum : Summable f := (summable_nat_add_iff K).mp hsum_shift
  refine ⟨max 1 (∑' k, f k), lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun t ↦ ?_⟩
  exact (hf_sum.sum_le_tsum (Finset.range (t + 1)) fun k _ ↦ hf_nonneg k).trans
    (le_max_right _ _)

/-- Polynomial threshold domination: for `p₁ < p₂` and `C : ℝ`,
`C * (1 + t) ^ (-p₂) ≤ (1 + t) ^ (-p₁)` for all sufficiently large `t : ℕ`. -/
theorem exists_threshold_rpow_le_rpow {p₁ p₂ : ℝ} (hp : p₁ < p₂) (C : ℝ) :
    ∃ t₀ : ℕ, ∀ t ≥ t₀, C * (1 + (t : ℝ)) ^ (-p₂) ≤ (1 + (t : ℝ)) ^ (-p₁) := by
  have hs : 0 < p₂ - p₁ := sub_pos.mpr hp
  have htend : Tendsto (fun t : ℕ ↦ (1 + (t : ℝ)) ^ (p₂ - p₁)) atTop atTop :=
    (tendsto_rpow_atTop hs).comp
      (tendsto_atTop_add_const_left atTop (1 : ℝ) tendsto_natCast_atTop_atTop)
  obtain ⟨t₀, ht₀⟩ := eventually_atTop.mp (htend.eventually_ge_atTop C)
  refine ⟨t₀, fun t ht ↦ ?_⟩
  have hpos : (0 : ℝ) < 1 + (t : ℝ) := by positivity
  have hC_le := ht₀ t ht
  calc
    C * (1 + (t : ℝ)) ^ (-p₂) ≤ (1 + (t : ℝ)) ^ (p₂ - p₁) * (1 + (t : ℝ)) ^ (-p₂) :=
      mul_le_mul_of_nonneg_right hC_le (Real.rpow_nonneg hpos.le (-p₂))
    _ = (1 + (t : ℝ)) ^ (-p₁) := by
      rw [← Real.rpow_add hpos]
      ring_nf

/-- Logarithmic-polynomial threshold domination: for `p₁ < p₂` and `C ≥ 0`,
`C * Real.log (1 + t) * (1 + t) ^ (-p₂) ≤ (1 + t) ^ (-p₁)` for all sufficiently large `t`. -/
theorem exists_threshold_log_mul_rpow_le {p₁ p₂ C : ℝ} (hp : p₁ < p₂) (hC : 0 ≤ C) :
    ∃ t₀ : ℕ, ∀ t ≥ t₀,
      C * Real.log (1 + (t : ℝ)) * (1 + (t : ℝ)) ^ (-p₂) ≤ (1 + (t : ℝ)) ^ (-p₁) := by
  have hs : 0 < p₂ - p₁ := sub_pos.mpr hp
  have hlo : (fun x : ℝ ↦ C * Real.log x) =o[atTop] fun x ↦ x ^ (p₂ - p₁) :=
    (isLittleO_log_rpow_atTop hs).const_mul_left C
  have hnat : ∀ᶠ t : ℕ in atTop,
      ‖C * Real.log (1 + (t : ℝ))‖ ≤ 1 * ‖(1 + (t : ℝ)) ^ (p₂ - p₁)‖ :=
    (tendsto_atTop_add_const_left atTop (1 : ℝ) tendsto_natCast_atTop_atTop).eventually
      (hlo.bound zero_lt_one)
  obtain ⟨t₀, ht₀⟩ := eventually_atTop.mp hnat
  refine ⟨t₀, fun t ht ↦ ?_⟩
  have hpos : (0 : ℝ) < 1 + (t : ℝ) := by positivity
  have hge : (1 : ℝ) ≤ 1 + (t : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) t]
  have hlog : 0 ≤ Real.log (1 + (t : ℝ)) := Real.log_nonneg hge
  have hbd := ht₀ t ht
  rw [one_mul, Real.norm_of_nonneg (mul_nonneg hC hlog),
    Real.norm_of_nonneg (Real.rpow_nonneg hpos.le (p₂ - p₁))] at hbd
  calc
    C * Real.log (1 + (t : ℝ)) * (1 + (t : ℝ)) ^ (-p₂)
        ≤ (1 + (t : ℝ)) ^ (p₂ - p₁) * (1 + (t : ℝ)) ^ (-p₂) :=
          mul_le_mul_of_nonneg_right hbd (Real.rpow_nonneg hpos.le (-p₂))
    _ = (1 + (t : ℝ)) ^ (-p₁) := by
      rw [← Real.rpow_add hpos]
      ring_nf

/-- Squared-logarithmic threshold domination: for `p₁ < p₂` and `C ≥ 0`,
`C * (Real.log (1 + t)) ^ 2 * (1 + t) ^ (-p₂) ≤ (1 + t) ^ (-p₁)` for large `t`. -/
theorem exists_threshold_log_sq_mul_rpow_le {p₁ p₂ C : ℝ} (hp : p₁ < p₂) (hC : 0 ≤ C) :
    ∃ t₀ : ℕ, ∀ t ≥ t₀,
      C * (Real.log (1 + (t : ℝ))) ^ 2 * (1 + (t : ℝ)) ^ (-p₂) ≤ (1 + (t : ℝ)) ^ (-p₁) := by
  have hs : 0 < p₂ - p₁ := sub_pos.mpr hp
  have hlo : (fun x : ℝ ↦ C * Real.log x ^ (2 : ℝ)) =o[atTop] fun x ↦ x ^ (p₂ - p₁) :=
    (isLittleO_log_rpow_rpow_atTop (2 : ℝ) hs).const_mul_left C
  have hnat : ∀ᶠ t : ℕ in atTop,
      ‖C * Real.log (1 + (t : ℝ)) ^ (2 : ℝ)‖ ≤ 1 * ‖(1 + (t : ℝ)) ^ (p₂ - p₁)‖ :=
    (tendsto_atTop_add_const_left atTop (1 : ℝ) tendsto_natCast_atTop_atTop).eventually
      (hlo.bound zero_lt_one)
  obtain ⟨t₀, ht₀⟩ := eventually_atTop.mp hnat
  refine ⟨t₀, fun t ht ↦ ?_⟩
  have hpos : (0 : ℝ) < 1 + (t : ℝ) := by positivity
  have hge : (1 : ℝ) ≤ 1 + (t : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) t]
  have hlog : 0 ≤ Real.log (1 + (t : ℝ)) := Real.log_nonneg hge
  have hbd := ht₀ t ht
  have hrpow2 : Real.log (1 + (t : ℝ)) ^ (2 : ℝ) = (Real.log (1 + (t : ℝ))) ^ 2 :=
    Real.rpow_two _
  rw [hrpow2, one_mul, Real.norm_of_nonneg (mul_nonneg hC (sq_nonneg _)),
    Real.norm_of_nonneg (Real.rpow_nonneg hpos.le (p₂ - p₁))] at hbd
  calc
    C * (Real.log (1 + (t : ℝ))) ^ 2 * (1 + (t : ℝ)) ^ (-p₂)
        ≤ (1 + (t : ℝ)) ^ (p₂ - p₁) * (1 + (t : ℝ)) ^ (-p₂) :=
          mul_le_mul_of_nonneg_right hbd (Real.rpow_nonneg hpos.le (-p₂))
    _ = (1 + (t : ℝ)) ^ (-p₁) := by
      rw [← Real.rpow_add hpos]
      ring_nf

/-- Total sample complexity bound across `T` epochs when `τ k ≤ max 1 (C * log (1 + k))`. -/
theorem sum_tau_sample_complexity_le {C : ℝ} (hC : 0 ≤ C) {τ : ℕ → ℕ}
    (hτ : ∀ k : ℕ, (τ k : ℝ) ≤ max 1 (C * Real.log (1 + (k : ℝ)))) (T : ℕ) :
    ∑ k ∈ Finset.Icc 1 T, (τ k : ℝ) ≤ (T : ℝ) * (1 + C * Real.log (1 + (T : ℝ))) := by
  calc
    ∑ k ∈ Finset.Icc 1 T, (τ k : ℝ)
        ≤ ∑ _k ∈ Finset.Icc 1 T, (1 + C * Real.log (1 + (T : ℝ))) := by
          refine Finset.sum_le_sum fun k hk ↦ ?_
          rw [Finset.mem_Icc] at hk
          have hk_pos : (0 : ℝ) < 1 + (k : ℝ) := by positivity
          have hT_ge : (1 : ℝ) ≤ 1 + (T : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) T]
          have hk_le_T : 1 + (k : ℝ) ≤ 1 + (T : ℝ) := by
            gcongr
            exact hk.2
          have hlog_le : Real.log (1 + (k : ℝ)) ≤ Real.log (1 + (T : ℝ)) :=
            Real.log_le_log hk_pos hk_le_T
          have hlog_T : 0 ≤ Real.log (1 + (T : ℝ)) := Real.log_nonneg hT_ge
          refine (hτ k).trans (max_le ?_ ?_)
          · linarith [mul_nonneg hC hlog_T]
          · linarith [mul_le_mul_of_nonneg_left hlog_le hC]
    _ = (T : ℝ) * (1 + C * Real.log (1 + (T : ℝ))) := by
          rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]

end IntegralTestAndAsymptotics

/-! ### 3. Quadratic Inequality Solver and Optimal Forgetting Factor -/

section QuadraticAndForgettingFactor

private lemma sq_le_sq_add_two_mul {x a b : ℝ} (h : x ^ 2 ≤ a * x + b) :
    x ^ 2 ≤ a ^ 2 + 2 * b := by
  nlinarith [sq_nonneg (x - a)]

/-- Coarse symmetric quadratic upper bound: `x ^ 2 ≤ a * x + b → x ^ 2 ≤ 2 * (a ^ 2 + b)`. -/
theorem sq_le_two_mul_sq_add {x a b : ℝ} (h : x ^ 2 ≤ a * x + b) :
    x ^ 2 ≤ 2 * (a ^ 2 + b) := by
  nlinarith [sq_nonneg (x - a), sq_nonneg a]

/-- Root upper bound for a quadratic inequality: `0 ≤ a → 0 ≤ b → x ^ 2 ≤ a * x + b →
x ≤ a + √b`. -/
theorem le_add_sqrt_of_sq_le {x a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : x ^ 2 ≤ a * x + b) :
    x ≤ a + Real.sqrt b := by
  by_contra hlt
  push Not at hlt
  have hpos : 0 < x - a := by linarith [Real.sqrt_nonneg b]
  have hx : 0 ≤ x := by linarith
  have hsq : b < (x - a) ^ 2 := by
    calc
      b = (Real.sqrt b) ^ 2 := (Real.sq_sqrt hb).symm
      _ < (x - a) ^ 2 := by nlinarith [Real.sqrt_nonneg b]
  nlinarith [mul_nonneg ha hx]

/-- Key quadratic reduction (`lem:major_bound` core): if `0 ≤ a₁, a₂`, `0 < M`,
`a₂ ≤ (1 + √2) * √M`, `b ≤ 2 * M`, `a₁ ≤ (1 / 100) * √M`, and `x ^ 2 ≤ (a₁ + a₂) * x + b`,
then `x ^ 2 ≤ 12 * M`. -/
theorem sq_le_twelve_of_quadratic {x a₁ a₂ b M : ℝ}
    (ha₁ : 0 ≤ a₁) (ha₂ : 0 ≤ a₂) (hM : 0 < M)
    (ha₂_le : a₂ ≤ (1 + Real.sqrt 2) * Real.sqrt M) (hb_le : b ≤ 2 * M)
    (ha₁_le : a₁ ≤ (1 / 100 : ℝ) * Real.sqrt M)
    (hquad : x ^ 2 ≤ (a₁ + a₂) * x + b) :
    x ^ 2 ≤ 12 * M := by
  have hsqrt2 : Real.sqrt 2 ≤ (3 / 2 : ℝ) := by
    rw [Real.sqrt_le_left (by norm_num)]
    norm_num
  have hsum : a₁ + a₂ ≤ (251 / 100 : ℝ) * Real.sqrt M := by
    have hsqrtM : 0 ≤ Real.sqrt M := Real.sqrt_nonneg M
    nlinarith
  have hquad' : x ^ 2 ≤ (a₁ + a₂) ^ 2 + 2 * b := sq_le_sq_add_two_mul hquad
  have hsq : (a₁ + a₂) ^ 2 ≤ ((251 / 100 : ℝ) * Real.sqrt M) ^ 2 := by
    have hnonneg : 0 ≤ a₁ + a₂ := add_nonneg ha₁ ha₂
    nlinarith
  have hMsq : (Real.sqrt M) ^ 2 = M := Real.sq_sqrt hM.le
  nlinarith [hMsq]

/-- Forgetting-factor trade-off objective `max (c₅ * (1 - lam)) (max c₆ (c₇ / (1 - lam)))`
governing the convergence rate prefactor in Theorem 3.1. -/
def forgetObj (c₅ c₆ c₇ lam : ℝ) : ℝ :=
  max (c₅ * (1 - lam)) (max c₆ (c₇ / (1 - lam)))

/-- Definitional unfolding of `forgetObj`. -/
theorem forgetObj_def :
    forgetObj = fun c₅ c₆ c₇ lam ↦ max (c₅ * (1 - lam)) (max c₆ (c₇ / (1 - lam))) := by
  rfl

/-- Evaluation of `forgetObj` at `(c₅, c₆, c₇, lam)`. -/
theorem forgetObj_apply (c₅ c₆ c₇ lam : ℝ) :
    forgetObj c₅ c₆ c₇ lam = max (c₅ * (1 - lam)) (max c₆ (c₇ / (1 - lam))) := by
  rfl

/-- When `c₅ ≤ c₇` (with `0 < c₇`), the boundary choice `lam = 0` minimizes `forgetObj` on
`[0, 1)`. -/
theorem forgetObj_minimizer_of_le {c₅ c₆ c₇ : ℝ} (hc₇ : 0 < c₇) (h57 : c₅ ≤ c₇) :
    (0 : ℝ) ∈ Set.Ico 0 1 ∧
      ∀ lam ∈ Set.Ico (0 : ℝ) 1, forgetObj c₅ c₆ c₇ 0 ≤ forgetObj c₅ c₆ c₇ lam := by
  refine ⟨⟨le_rfl, zero_lt_one⟩, fun lam hlam ↦ ?_⟩
  have hu_pos : 0 < 1 - lam := sub_pos.mpr hlam.2
  have hu_le : 1 - lam ≤ 1 := sub_le_self 1 hlam.1
  have h0 : forgetObj c₅ c₆ c₇ 0 = max c₆ c₇ := by
    simp only [forgetObj_apply, sub_zero, mul_one, div_one]
    exact max_eq_right (h57.trans (le_max_right c₆ c₇))
  rw [h0]
  refine max_le (le_trans (le_max_left _ _) (le_max_right _ _)) ?_
  have hc7_le : c₇ ≤ c₇ / (1 - lam) :=
    (le_div_iff₀ hu_pos).mpr (mul_le_of_le_one_right hc₇.le hu_le)
  exact hc7_le.trans ((le_max_right _ _).trans (le_max_right _ _))

/-- Whenever `0 < c₇ < c₅`, the interior choice `lam* = 1 - √(c₇ / c₅)` lies in `[0, 1)` and
globally minimizes `forgetObj` on `[0, 1)`. -/
theorem forgetObj_minimizer_of_gt {c₅ c₆ c₇ : ℝ} (hc₅ : 0 < c₅) (hc₇ : 0 < c₇) (h75 : c₇ < c₅) :
    1 - Real.sqrt (c₇ / c₅) ∈ Set.Ico (0 : ℝ) 1 ∧
      ∀ lam ∈ Set.Ico (0 : ℝ) 1,
        forgetObj c₅ c₆ c₇ (1 - Real.sqrt (c₇ / c₅)) ≤ forgetObj c₅ c₆ c₇ lam := by
  have hratio_pos : 0 < c₇ / c₅ := div_pos hc₇ hc₅
  have hratio_lt : c₇ / c₅ < 1 := (div_lt_one hc₅).mpr h75
  have hs_pos : 0 < Real.sqrt (c₇ / c₅) := Real.sqrt_pos.mpr hratio_pos
  have hs_lt : Real.sqrt (c₇ / c₅) < 1 := Real.sqrt_lt' (by linarith) |>.mpr (by simpa)
  refine ⟨⟨by linarith, by linarith⟩, fun lam hlam ↦ ?_⟩
  have hu_pos : 0 < 1 - lam := sub_pos.mpr hlam.2
  have hsub : 1 - (1 - Real.sqrt (c₇ / c₅)) = Real.sqrt (c₇ / c₅) := by ring
  have hc5_eq : c₅ * Real.sqrt (c₇ / c₅) = Real.sqrt (c₅ * c₇) := by
    calc
      c₅ * Real.sqrt (c₇ / c₅) = Real.sqrt (c₅ ^ 2) * Real.sqrt (c₇ / c₅) := by
        rw [Real.sqrt_sq hc₅.le]
      _ = Real.sqrt (c₅ ^ 2 * (c₇ / c₅)) := (Real.sqrt_mul (sq_nonneg c₅) _).symm
      _ = Real.sqrt (c₅ * c₇) := by congr 1; field_simp [hc₅.ne']
  have hc7_eq : c₇ / Real.sqrt (c₇ / c₅) = Real.sqrt (c₅ * c₇) := by
    have hprod : Real.sqrt (c₅ * c₇) * Real.sqrt (c₇ / c₅) = c₇ := by
      rw [← Real.sqrt_mul (mul_nonneg hc₅.le hc₇.le)]
      have hsq : c₅ * c₇ * (c₇ / c₅) = c₇ ^ 2 := by field_simp [hc₅.ne']
      rw [hsq, Real.sqrt_sq hc₇.le]
    exact (div_eq_iff hs_pos.ne').mpr hprod.symm
  rw [forgetObj_apply, hsub, hc5_eq, hc7_eq]
  have hgm : Real.sqrt (c₅ * c₇) ≤ max (c₅ * (1 - lam)) (c₇ / (1 - lam)) := by
    by_contra hlt
    rw [not_le, max_lt_iff] at hlt
    have hprod : (c₅ * (1 - lam)) * (c₇ / (1 - lam)) <
        Real.sqrt (c₅ * c₇) * Real.sqrt (c₅ * c₇) :=
      mul_lt_mul' hlt.1.le hlt.2 (div_nonneg hc₇.le hu_pos.le) (Real.sqrt_pos.mpr (mul_pos hc₅ hc₇))
    have hLHS : (c₅ * (1 - lam)) * (c₇ / (1 - lam)) = c₅ * c₇ := by field_simp [hu_pos.ne']
    have hRHS : Real.sqrt (c₅ * c₇) * Real.sqrt (c₅ * c₇) = c₅ * c₇ :=
      Real.mul_self_sqrt (mul_nonneg hc₅.le hc₇.le)
    linarith
  refine max_le ?_ (max_le ((le_max_left _ _).trans (le_max_right _ _)) ?_)
  · rcases le_max_iff.mp hgm with h | h
    · exact h.trans (le_max_left _ _)
    · exact h.trans ((le_max_right _ _).trans (le_max_right _ _))
  · rcases le_max_iff.mp hgm with h | h
    · exact h.trans (le_max_left _ _)
    · exact h.trans ((le_max_right _ _).trans (le_max_right _ _))

/-- When `c₇ ≤ c₆` and `¬(c₅ > c₇ ∧ c₅ ≥ c₆)`, every `lam ∈ [0, 1 - c₇ / c₆]` lies in `[0, 1)`
and minimizes `forgetObj` on `[0, 1)`. -/
theorem forgetObj_minimizer_of_le_max {c₅ c₆ c₇ : ℝ} (hc₆ : 0 < c₆) (hc₇ : 0 < c₇)
    (h76 : c₇ ≤ c₆) (hnot : ¬(c₅ > c₇ ∧ c₅ ≥ c₆)) :
    ∀ lam ∈ Set.Icc (0 : ℝ) (1 - c₇ / c₆),
      lam ∈ Set.Ico (0 : ℝ) 1 ∧
        ∀ lam' ∈ Set.Ico (0 : ℝ) 1, forgetObj c₅ c₆ c₇ lam ≤ forgetObj c₅ c₆ c₇ lam' := by
  have hc56 : c₅ ≤ c₆ := by
    by_contra hlt
    push Not at hlt
    exact hnot ⟨h76.trans_lt hlt, hlt.le⟩
  intro lam hlam
  have hratio_pos : 0 < c₇ / c₆ := div_pos hc₇ hc₆
  have hlam_lt : lam < 1 := by linarith [hlam.2]
  refine ⟨⟨hlam.1, hlam_lt⟩, fun lam' _ ↦ ?_⟩
  have hu_pos : 0 < 1 - lam := sub_pos.mpr hlam_lt
  have hu_le : 1 - lam ≤ 1 := sub_le_self 1 hlam.1
  have hc5_le : c₅ * (1 - lam) ≤ c₆ := by nlinarith
  have hc7_le : c₇ / (1 - lam) ≤ c₆ := (div_le_iff₀ hu_pos).mpr (by
    have : c₇ / c₆ ≤ 1 - lam := by linarith [hlam.2]
    nlinarith [mul_div_cancel₀ c₇ hc₆.ne'])
  have hval : forgetObj c₅ c₆ c₇ lam = c₆ := by
    rw [forgetObj_apply, max_eq_left hc7_le, max_eq_right hc5_le]
  rw [hval]
  exact (le_max_left _ _).trans (le_max_right _ _)

end QuadraticAndForgettingFactor

end Papers.arxiv_2310_05792
