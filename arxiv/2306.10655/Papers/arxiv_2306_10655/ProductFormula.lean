module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
N. S. Witte, "An Infinite Product of the Incomplete Beta Function-type Hypergeometric Function and
its Probabilistic Origins", arXiv:2306.10655v4, https://arxiv.org/abs/2306.10655. Original
paper copyright (c) 2023 N. S. Witte, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Algebra.MvPolynomial.Degrees
public import Papers.arxiv_2306_10655.Basic

import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Topology.Algebra.Polynomial
import TauCeti.RingTheory.Polynomial.Pochhammer

/-!
# Padé-Type Product Formula and Recursive `fCoeff` (`arXiv:2306.10655v4`)

Formalization of the recursive Padé product coefficients $f_m(\alpha, \gamma)$, Propositions
`\label{ProductFormula}` and `\label{f_recur}` (uniqueness and exact bivariate
polynomiality/degrees), explicit low-order formulas `f1`–`f6`, and an intended-domain witness
from N. S. Witte (`2f1_products_v-4.tex`, `arXiv:2306.10655v4`).

## Main declarations

- `fCoeff`, `fCoeff_zero`, `fCoeff_succ_eq_tCoeff`,
  `fCoeff_succ`, `fCoeff_alpha_zero_succ`,
  `sum_tCoeff_mul_strictPartSum_eq_zero`,
  `isBigO_prod_one_add_fCoeff_mul_hypergeomFactor_sub_one`,
  `exists_seq_isBigO_prod_mul_hypergeomFactor`,
  `eq_fCoeff_of_isBigO_prod_mul_hypergeomFactor`,
  `fCoeff_one_eq_mvPolynomial`, `exists_mvPolynomial_fCoeff_succ`,
  `fCoeff_one`--`fCoeff_six`, `alphaSun_witness_half_half`.

## Source correspondence

Source file: `2f1_products_v-4.tex` (`arXiv:2306.10655v4`):
- `\label{ProductFormula}`, `\label{large-j_Fj}`:
  `isBigO_prod_one_add_fCoeff_mul_hypergeomFactor_sub_one`,
  `exists_seq_isBigO_prod_mul_hypergeomFactor`,
  `eq_fCoeff_of_isBigO_prod_mul_hypergeomFactor`.
- `\label{f_recur}`, `\label{t-f_relation}`:
  `fCoeff`, `fCoeff_succ`, `fCoeff_succ_eq_tCoeff`,
  `sum_tCoeff_mul_strictPartSum_eq_zero`, `fCoeff_one_eq_mvPolynomial`,
  `exists_mvPolynomial_fCoeff_succ`.
- `\label{f1}`--`\label{f6}`: `fCoeff_one`--`fCoeff_six`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2306_10655

open Filter Asymptotics
open scoped Topology

/-! ### Recursive `fCoeff`, Padé product formula, and uniqueness -/

/-- The Padé-type product coefficients $f_m(\alpha, \gamma)$ defined recursively from
`tCoeff α γ` and `strictPartSum`. -/
noncomputable def fCoeff (α γ : ℝ) : ℕ → ℝ
  | 0 => 1
  | m + 1 => -tCoeff α γ (m + 1) - ∑ n ∈ Finset.range (m + 1),
      tCoeff α γ n * strictPartSum (fun k ↦ if k ≤ m then fCoeff α γ k else 0) m (m + 1 - n)
termination_by k => k

@[simp, grind =]
theorem fCoeff_zero (α γ : ℝ) : fCoeff α γ 0 = 1 := by rw [fCoeff]

/-- Recursive formula (`f_RECUR`) expressing `fCoeff α γ (m + 1)` in terms of `tCoeff α γ` and
`strictPartSum`. -/
theorem fCoeff_succ_eq_tCoeff (α γ : ℝ) (m : ℕ) :
    fCoeff α γ (m + 1) = -tCoeff α γ (m + 1) - ∑ n ∈ Finset.range (m + 1),
      tCoeff α γ n * strictPartSum (fCoeff α γ) m (m + 1 - n) := by
  conv_lhs => rw [fCoeff]
  congr 1
  exact Finset.sum_congr rfl fun n _ ↦ congrArg (tCoeff α γ n * ·)
    (strictPartSum_congr fun k hk ↦ by simp [(Finset.mem_Icc.mp hk).2])

/-- Explicit recursive formula (`f_recur`) for `fCoeff α γ (m + 1)` in terms of Stirling numbers
of the second kind and `strictPartSum`. -/
theorem fCoeff_succ (α γ : ℝ) (m : ℕ) :
    fCoeff α γ (m + 1) =
      (-1 : ℝ) ^ m * (γ ^ (m + 1))⁻¹ * ∑ i ∈ Finset.range (m + 2),
          (Nat.stirlingSecond (m + 1) i : ℝ) * (ascPochhammer ℝ i).eval γ * (α / (1 - α)) ^ i +
        ∑ n ∈ Finset.range (m + 1), (-1 : ℝ) ^ (n + 1) * (γ ^ n)⁻¹ *
          (∑ i ∈ Finset.range (n + 1),
            (Nat.stirlingSecond n i : ℝ) * (ascPochhammer ℝ i).eval γ * (α / (1 - α)) ^ i) *
          strictPartSum (fCoeff α γ) m (m + 1 - n) := by
  rw [fCoeff_succ_eq_tCoeff, sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1
  · rw [tCoeff_def]
    have hneg : -((-1 : ℝ) ^ (m + 1)) = (-1 : ℝ) ^ m := by rw [pow_succ]; ring
    calc
      _ = (-((-1 : ℝ) ^ (m + 1))) * (γ ^ (m + 1))⁻¹ * ∑ i ∈ Finset.range (m + 2),
            (Nat.stirlingSecond (m + 1) i : ℝ) * (ascPochhammer ℝ i).eval γ *
              (α / (1 - α)) ^ i := by ring
      _ = _ := by rw [hneg]
  · refine Finset.sum_congr rfl fun n _ ↦ ?_; rw [tCoeff_def, pow_succ (-1 : ℝ) n]; ring

@[simp, grind =]
theorem fCoeff_alpha_zero_succ (γ : ℝ) (m : ℕ) : fCoeff 0 γ (m + 1) = 0 := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    rw [fCoeff_succ_eq_tCoeff, tCoeff_alpha_zero_succ, neg_zero, zero_sub]
    refine neg_eq_zero.mpr (Finset.sum_eq_zero fun n _ ↦ ?_)
    cases n with
    | zero =>
      rw [Nat.sub_zero, strictPartSum_def]
      refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun S hS ↦ ?_)
      obtain ⟨hsub, hsum⟩ := Finset.mem_filter.mp hS
      have hne : S.Nonempty := Finset.nonempty_iff_ne_empty.mpr fun he ↦ by subst he; simp at hsum
      obtain ⟨l, hl⟩ := hne
      have hl_mem := Finset.mem_Icc.mp (Finset.mem_powerset.mp hsub hl)
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : l ≠ 0)
      exact Finset.prod_eq_zero hl (ih k (by omega))
    | succ n => rw [tCoeff_alpha_zero_succ, zero_mul]

/-- Unified convolution relation (`t-f_relation`) between `tCoeff` and `strictPartSum` of
`fCoeff`. -/
theorem sum_tCoeff_mul_strictPartSum_eq_zero (α γ : ℝ) (m : ℕ) :
    ∑ n ∈ Finset.range (m + 2),
        tCoeff α γ n * strictPartSum (fCoeff α γ) (m + 1) (m + 1 - n) = 0 := by
  rw [Finset.sum_range_succ, Nat.sub_self, strictPartSum_zero_right, mul_one,
    Finset.sum_range_succ']
  simp only [Nat.sub_zero, tCoeff_zero, one_mul, strictPartSum_succ_self]
  have hmid : ∑ k ∈ Finset.range m,
        tCoeff α γ (k + 1) * strictPartSum (fCoeff α γ) (m + 1) (m + 1 - (k + 1)) =
      ∑ k ∈ Finset.range m, tCoeff α γ (k + 1) * strictPartSum (fCoeff α γ) m (m + 1 - (k + 1)) :=
    Finset.sum_congr rfl fun k _ ↦
      congrArg (tCoeff α γ (k + 1) * ·) (strictPartSum_succ_of_le (fCoeff α γ) (by omega))
  rw [hmid]
  have hf := fCoeff_succ_eq_tCoeff α γ m
  rw [Finset.sum_range_succ', tCoeff_zero, one_mul, Nat.sub_zero] at hf
  linarith

private lemma sum_tCoeff_mul_strictPartSum_eq_zero_of_le (α γ : ℝ) {s m : ℕ}
    (hs1 : 1 ≤ s) (hsm : s ≤ m) :
    ∑ n ∈ Finset.range (s + 1), tCoeff α γ n * strictPartSum (fCoeff α γ) m (s - n) = 0 := by
  obtain ⟨s', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : s ≠ 0)
  have hcongr :
      ∑ n ∈ Finset.range (s' + 2), tCoeff α γ n * strictPartSum (fCoeff α γ) m (s' + 1 - n) =
        ∑ n ∈ Finset.range (s' + 2),
          tCoeff α γ n * strictPartSum (fCoeff α γ) (s' + 1) (s' + 1 - n) :=
    Finset.sum_congr rfl fun n _ ↦ congrArg (tCoeff α γ n * ·) (by
      rw [strictPartSum_eq_of_le (fCoeff α γ) (by omega : s' + 1 - n ≤ m),
        strictPartSum_eq_of_le (fCoeff α γ) (by omega : s' + 1 - n ≤ s' + 1)])
  rw [hcongr]; exact sum_tCoeff_mul_strictPartSum_eq_zero α γ s'

private lemma isBigO_inv_pow_le (a b : ℕ) (h : a ≤ b) :
    (fun j : ℕ ↦ (j : ℝ)⁻¹ ^ b) =O[atTop] (fun j : ℕ ↦ (j : ℝ)⁻¹ ^ a) := by
  refine IsBigO.of_bound 1 ?_
  filter_upwards [eventually_ge_atTop 1] with j hj
  have hj1 : (1 : ℝ) ≤ j := by exact_mod_cast hj
  rw [one_mul, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (pow_nonneg (inv_nonneg.mpr (Nat.cast_nonneg j)) b),
    abs_of_nonneg (pow_nonneg (inv_nonneg.mpr (Nat.cast_nonneg j)) a)]
  exact pow_le_pow_of_le_one (inv_nonneg.mpr (Nat.cast_nonneg j)) (inv_le_one_of_one_le₀ hj1) h

/-- Large-$j$ Padé-type product approximation (`ProductFormula`): for `0 ≤ α < 1`, `0 < γ`, and
`m : ℕ`, `(1 - α) ^ γ * ∏_{k=1}^m (1 + fCoeff α γ k / j ^ k) * hypergeomFactor α γ j - 1`
is `O(j ^ (-m - 1))` as `j → ∞`. -/
theorem isBigO_prod_one_add_fCoeff_mul_hypergeomFactor_sub_one {α γ : ℝ} (hα0 : 0 ≤ α)
    (hα1 : α < 1) (hγ : 0 < γ) (m : ℕ) :
    (fun j : ℕ ↦ (1 - α) ^ γ * (∏ k ∈ Finset.Icc 1 m, (1 + fCoeff α γ k / (j : ℝ) ^ k)) *
          hypergeomFactor α γ j - 1) =O[atTop] (fun j : ℕ ↦ (j : ℝ)⁻¹ ^ (m + 1)) := by
  let N : ℕ := m * (m + 1) / 2
  let p : Polynomial ℝ :=
    ∑ r ∈ Finset.range (N + 1), Polynomial.C (strictPartSum (fCoeff α γ) m r) * Polynomial.X ^ r
  let q : Polynomial ℝ :=
    ∑ n ∈ Finset.range (m + 1), Polynomial.C (tCoeff α γ n) * Polynomial.X ^ n
  have hp_eval : ∀ j : ℕ,
      p.eval (j : ℝ)⁻¹ = ∏ k ∈ Finset.Icc 1 m, (1 + fCoeff α γ k / (j : ℝ) ^ k) := fun j ↦ by
    have hprod : ∏ k ∈ Finset.Icc 1 m, (1 + fCoeff α γ k / (j : ℝ) ^ k) =
        ∏ k ∈ Finset.Icc 1 m, (1 + fCoeff α γ k * (j : ℝ)⁻¹ ^ k) :=
      Finset.prod_congr rfl fun k _ ↦ by rw [div_eq_mul_inv, inv_pow]
    rw [hprod, prod_one_add_mul_pow_eq_sum_strictPartSum, Polynomial.eval_finsetSum]
    exact Finset.sum_congr rfl fun r _ ↦ by simp
  have hq_eval : ∀ j : ℕ,
      q.eval (j : ℝ)⁻¹ = ∑ n ∈ Finset.range (m + 1), tCoeff α γ n * (j : ℝ)⁻¹ ^ n := fun j ↦ by
    rw [Polynomial.eval_finsetSum]; exact Finset.sum_congr rfl fun n _ ↦ by simp
  have hp_coeff : ∀ r : ℕ, p.coeff r = if r ≤ N then strictPartSum (fCoeff α γ) m r else 0 :=
    fun r ↦ by
      simp only [p, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow, Finset.sum_ite_eq,
        Finset.mem_range, Nat.lt_succ_iff]
  have hq_coeff : ∀ n : ℕ, q.coeff n = if n ≤ m then tCoeff α γ n else 0 := fun n ↦ by
    simp only [q, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow, Finset.sum_ite_eq,
      Finset.mem_range, Nat.lt_succ_iff]
  have hmN : m ≤ N := by
    dsimp [N]; rcases m with _ | m
    · simp
    · exact (Nat.le_div_iff_mul_le (by decide)).mpr (by nlinarith)
  have hdvd : Polynomial.X ^ (m + 1) ∣ (q * p - 1) := by
    rw [Polynomial.X_pow_dvd_iff]; intro s hs
    rw [Polynomial.coeff_sub, Polynomial.coeff_one, Polynomial.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    have hterm : ∑ n ∈ Finset.range (s + 1), q.coeff n * p.coeff (s - n) =
        ∑ n ∈ Finset.range (s + 1), tCoeff α γ n * strictPartSum (fCoeff α γ) m (s - n) :=
      Finset.sum_congr rfl fun n hn ↦ by
        have hns := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
        have hsm : s ≤ m := by omega
        rw [hq_coeff, hp_coeff, ite_eq_left_iff.mpr (fun h ↦ absurd (by omega : n ≤ m) h),
          ite_eq_left_iff.mpr (fun h ↦ absurd (by omega : s - n ≤ N) h)]
    rw [hterm]
    rcases eq_or_ne s 0 with rfl | hs0
    · simp
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hs0), sub_zero]
      exact sum_tCoeff_mul_strictPartSum_eq_zero_of_le α γ (Nat.pos_of_ne_zero hs0) (by omega)
  obtain ⟨Q, hQ⟩ := hdvd
  have hinv_lim : Tendsto (fun j : ℕ ↦ (j : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hqp_bigO : (fun j : ℕ ↦ q.eval (j : ℝ)⁻¹ * p.eval (j : ℝ)⁻¹ - 1) =O[atTop]
      (fun j : ℕ ↦ (j : ℝ)⁻¹ ^ (m + 1)) := by
    have h1 := (isBigO_refl (fun j : ℕ ↦ (j : ℝ)⁻¹ ^ (m + 1)) atTop).mul
      (((Q.continuous.tendsto 0).comp hinv_lim).isBigO_one ℝ)
    refine h1.congr (fun j ↦ ?_) (fun _ ↦ by simp)
    simpa [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_one] using (congrArg (Polynomial.eval (j : ℝ)⁻¹) hQ).symm
  have hpR_bigO : (fun j : ℕ ↦ p.eval (j : ℝ)⁻¹ *
        ((1 - α) ^ γ * hypergeomFactor α γ j - q.eval (j : ℝ)⁻¹)) =O[atTop]
      (fun j : ℕ ↦ (j : ℝ)⁻¹ ^ (m + 1)) := by
    have hR : (fun j : ℕ ↦ (1 - α) ^ γ * hypergeomFactor α γ j - q.eval (j : ℝ)⁻¹) =O[atTop]
        (fun j : ℕ ↦ (j : ℝ)⁻¹ ^ (m + 1)) :=
      (isBigO_one_sub_rpow_mul_hypergeomFactor_sub_sum_tCoeff hα0 hα1 hγ m).congr_left
        fun j ↦ by rw [hq_eval j]
    exact ((((p.continuous.tendsto 0).comp hinv_lim).isBigO_one ℝ).mul hR).congr_right
      fun _ ↦ one_mul _
  refine (hqp_bigO.add hpR_bigO).congr_left fun j ↦ ?_
  rw [hp_eval]; ring

/-- Existence of a sequence `{f_m(α, γ)}_{m≥1}` realizing the large-$j$ product expansion
of `hypergeomFactor α γ j` for `0 ≤ α < 1` and `0 < γ`. -/
theorem exists_seq_isBigO_prod_mul_hypergeomFactor {α γ : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    (hγ : 0 < γ) :
    ∃ f : ℕ → ℝ, ∀ m : ℕ, (fun j : ℕ ↦ (1 - α) ^ γ *
        (∏ k ∈ Finset.Icc 1 m, (1 + f k / (j : ℝ) ^ k)) * hypergeomFactor α γ j - 1) =O[atTop]
      (fun j : ℕ ↦ (j : ℝ)⁻¹ ^ (m + 1)) :=
  ⟨fCoeff α γ, isBigO_prod_one_add_fCoeff_mul_hypergeomFactor_sub_one hα0 hα1 hγ⟩

/-- Uniqueness of the coefficients `fCoeff α γ k` (`1 ≤ k ≤ m`) in the Padé-type product
expansion at any truncation order `m`. -/
theorem eq_fCoeff_of_isBigO_prod_mul_hypergeomFactor {α γ : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    (hγ : 0 < γ) {f : ℕ → ℝ} {m : ℕ}
    (hf : (fun j : ℕ ↦ (1 - α) ^ γ * (∏ k ∈ Finset.Icc 1 m, (1 + f k / (j : ℝ) ^ k)) *
        hypergeomFactor α γ j - 1) =O[atTop] (fun j : ℕ ↦ (j : ℝ)⁻¹ ^ (m + 1))) :
    ∀ k ∈ Finset.Icc 1 m, f k = fCoeff α γ k := by
  have hinv_lim : Tendsto (fun j : ℕ ↦ (j : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hF_lim : Tendsto (fun j : ℕ ↦ (1 - α) ^ γ * hypergeomFactor α γ j) atTop (𝓝 1) := by
    have h0 : (fun j : ℕ ↦ (1 - α) ^ γ * hypergeomFactor α γ j - 1) =O[atTop]
        (fun j : ℕ ↦ (j : ℝ)⁻¹) :=
      (isBigO_one_sub_rpow_mul_hypergeomFactor_sub_sum_tCoeff hα0 hα1 hγ 0).congr
        (fun j ↦ by simp) (fun j ↦ pow_one _)
    have hsub := (h0.trans_tendsto hinv_lim).add_const 1
    rw [zero_add] at hsub
    exact hsub.congr fun j ↦ sub_add_cancel _ 1
  have hdiff_bigO : (fun j : ℕ ↦ (∏ k ∈ Finset.Icc 1 m, (1 + f k / (j : ℝ) ^ k)) -
        (∏ k ∈ Finset.Icc 1 m, (1 + fCoeff α γ k / (j : ℝ) ^ k))) =O[atTop]
      (fun j : ℕ ↦ (j : ℝ)⁻¹ ^ (m + 1)) := by
    have hFinv : (fun j : ℕ ↦ ((1 - α) ^ γ * hypergeomFactor α γ j)⁻¹) =O[atTop]
        (fun _ : ℕ ↦ (1 : ℝ)) := by
      have h1 : Tendsto (fun j : ℕ ↦ ((1 - α) ^ γ * hypergeomFactor α γ j)⁻¹) atTop (𝓝 1) := by
        simpa only [inv_one] using hF_lim.inv₀ one_ne_zero
      exact h1.isBigO_one ℝ
    have hsub := (hf.sub (isBigO_prod_one_add_fCoeff_mul_hypergeomFactor_sub_one hα0 hα1 hγ m)).mul
      hFinv
    refine (hsub.congr_right fun _ ↦ mul_one _).congr' ?_ EventuallyEq.rfl
    filter_upwards [eventually_ne_atTop 0] with j _
    have hF_ne : (1 - α) ^ γ * hypergeomFactor α γ j ≠ 0 :=
      (mul_pos (Real.rpow_pos_of_pos (sub_pos.mpr hα1) γ) (hypergeomFactor_pos hα0 hα1 hγ j)).ne'
    calc
      (((1 - α) ^ γ * (∏ k ∈ Finset.Icc 1 m, (1 + f k / (j : ℝ) ^ k)) * hypergeomFactor α γ j - 1) -
          ((1 - α) ^ γ * (∏ k ∈ Finset.Icc 1 m, (1 + fCoeff α γ k / (j : ℝ) ^ k)) *
            hypergeomFactor α γ j - 1)) * ((1 - α) ^ γ * hypergeomFactor α γ j)⁻¹
          = ((∏ k ∈ Finset.Icc 1 m, (1 + f k / (j : ℝ) ^ k) -
              ∏ k ∈ Finset.Icc 1 m, (1 + fCoeff α γ k / (j : ℝ) ^ k)) *
              ((1 - α) ^ γ * hypergeomFactor α γ j)) * ((1 - α) ^ γ * hypergeomFactor α γ j)⁻¹ := by
            ring
      _ = _ := by rw [mul_assoc, mul_inv_cancel₀ hF_ne, mul_one]
  let N : ℕ := m * (m + 1) / 2
  have hdiff_sum : (fun j : ℕ ↦ ∑ r ∈ Finset.range (N + 1),
        (strictPartSum f m r - strictPartSum (fCoeff α γ) m r) * (j : ℝ)⁻¹ ^ r) =O[atTop]
      (fun j : ℕ ↦ (j : ℝ)⁻¹ ^ (m + 1)) := by
    refine hdiff_bigO.congr_left fun j ↦ ?_
    have hp : ∀ g : ℕ → ℝ, ∏ k ∈ Finset.Icc 1 m, (1 + g k / (j : ℝ) ^ k) =
        ∑ r ∈ Finset.range (N + 1), strictPartSum g m r * (j : ℝ)⁻¹ ^ r := fun g ↦ by
      have heq : ∏ k ∈ Finset.Icc 1 m, (1 + g k / (j : ℝ) ^ k) =
          ∏ k ∈ Finset.Icc 1 m, (1 + g k * (j : ℝ)⁻¹ ^ k) :=
        Finset.prod_congr rfl fun k _ ↦ by rw [div_eq_mul_inv, inv_pow]
      rw [heq, prod_one_add_mul_pow_eq_sum_strictPartSum]
    rw [hp f, hp (fCoeff α γ), ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun r _ ↦ by ring
  intro k hk
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    obtain ⟨hk1, hkm⟩ := Finset.mem_Icc.mp hk
    have hprev : ∀ i ∈ Finset.Icc 1 (k - 1), f i = fCoeff α γ i := fun i hi ↦ by
      have hi1 := (Finset.mem_Icc.mp hi).1; have hi2 := (Finset.mem_Icc.mp hi).2
      exact ih i (by omega) (Finset.mem_Icc.mpr ⟨hi1, by omega⟩)
    have hlt_zero : ∀ r < k, strictPartSum f m r - strictPartSum (fCoeff α γ) m r = 0 :=
      fun r hr ↦ sub_eq_zero.mpr (by
        rw [strictPartSum_eq_of_le f (by omega : r ≤ m),
          strictPartSum_eq_of_le (fCoeff α γ) (by omega : r ≤ m)]
        exact strictPartSum_congr fun i hi ↦
          hprev i (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hi).1, by
            have := (Finset.mem_Icc.mp hi).2; omega⟩))
    have hk_coeff : strictPartSum f m k - strictPartSum (fCoeff α γ) m k = f k - fCoeff α γ k := by
      rw [strictPartSum_eq_of_le f hkm, strictPartSum_eq_of_le (fCoeff α γ) hkm]
      obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
      rw [strictPartSum_succ_self, strictPartSum_succ_self,
        strictPartSum_congr (f := f) (g := fCoeff α γ) (m := k') (r := k' + 1)
          (fun i hi ↦ hprev i (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hi).1, by
            have := (Finset.mem_Icc.mp hi).2; omega⟩))]
      ring
    have hmN : m ≤ N := by
      dsimp [N]; rcases m with _ | m'
      · omega
      · exact (Nat.le_div_iff_mul_le (by decide)).mpr (by nlinarith)
    have htail_bigO : (fun j : ℕ ↦ ∑ r ∈ Finset.Ico (k + 1) (N + 1),
          (strictPartSum f m r - strictPartSum (fCoeff α γ) m r) * (j : ℝ)⁻¹ ^ r) =O[atTop]
        (fun j : ℕ ↦ (j : ℝ)⁻¹ ^ (k + 1)) := by
      have hs := IsBigO.sum (s := Finset.Ico (k + 1) (N + 1))
        (A := fun r (j : ℕ) ↦
          (strictPartSum f m r - strictPartSum (fCoeff α γ) m r) * (j : ℝ)⁻¹ ^ r)
        (g := fun j : ℕ ↦ (j : ℝ)⁻¹ ^ (k + 1)) fun r hr ↦
          (isBigO_inv_pow_le (k + 1) r (Finset.mem_Ico.mp hr).1).const_mul_left _
      exact hs.congr_left fun j ↦ by simp only [Finset.sum_apply]
    have hlead_bigO : (fun j : ℕ ↦ (f k - fCoeff α γ k) * (j : ℝ)⁻¹ ^ k) =O[atTop]
        (fun j : ℕ ↦ (j : ℝ)⁻¹ ^ (k + 1)) := by
      refine ((hdiff_sum.trans (isBigO_inv_pow_le (k + 1) (m + 1) (by omega))).sub
        htail_bigO).congr_left fun j ↦ ?_
      rw [← Finset.sum_range_add_sum_Ico _ (by omega : k + 1 ≤ N + 1), Finset.sum_range_succ,
        Finset.sum_eq_zero (fun r hr ↦ by rw [hlt_zero r (Finset.mem_range.mp hr), zero_mul]),
        zero_add, hk_coeff]
      ring
    have hconst_bigO : (fun _ : ℕ ↦ f k - fCoeff α γ k) =O[atTop] (fun j : ℕ ↦ (j : ℝ)⁻¹) := by
      refine (hlead_bigO.mul (isBigO_refl (fun j : ℕ ↦ (j : ℝ) ^ k) atTop)).congr' ?_ ?_
      · filter_upwards [eventually_ne_atTop 0] with j hj
        have hj0 : (j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hj
        rw [mul_assoc, inv_pow, inv_mul_cancel₀ (pow_ne_zero k hj0), mul_one]
      · filter_upwards [eventually_ne_atTop 0] with j hj
        have hj0 : (j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hj
        rw [pow_succ, mul_comm ((j : ℝ)⁻¹ ^ k) _, mul_assoc, inv_pow,
          inv_mul_cancel₀ (pow_ne_zero k hj0), mul_one]
    exact sub_eq_zero.mp (tendsto_const_nhds_iff.mp (hconst_bigO.trans_tendsto hinv_lim))

/-! ### Polynomiality and exact degrees of `(1 - α)^(m+1) γ^m fCoeff α γ (m+1)` -/

private noncomputable abbrev X0 : MvPolynomial (Fin 2) ℤ := MvPolynomial.X 0
private noncomputable abbrev X1 : MvPolynomial (Fin 2) ℤ := MvPolynomial.X 1

private noncomputable def tPoly (n : ℕ) : MvPolynomial (Fin 2) ℤ :=
  (-1 : ℤ) ^ n • ∑ i ∈ Finset.range (n + 1),
    MvPolynomial.C (Nat.stirlingSecond n i : ℤ) * (X0 - 1) ^ i * X1 ^ (n - i) *
      ∏ a ∈ Finset.range i, (1 + MvPolynomial.C (a : ℤ) * X1)

private noncomputable def fPoly : ℕ → MvPolynomial (Fin 2) ℤ
  | 0 => 1
  | m + 1 => -tPoly (m + 1) - ∑ n ∈ Finset.range (m + 1),
      tPoly n * strictPartSum (fun k ↦ if k ≤ m then fPoly k else 0) m (m + 1 - n)
termination_by k => k

private lemma fPoly_zero : fPoly 0 = 1 := by rw [fPoly]

private lemma fPoly_succ (m : ℕ) :
    fPoly (m + 1) = -tPoly (m + 1) -
      ∑ n ∈ Finset.range (m + 1), tPoly n * strictPartSum fPoly m (m + 1 - n) := by
  conv_lhs => rw [fPoly]
  congr 1
  exact Finset.sum_congr rfl fun n _ ↦ congrArg (tPoly n * ·)
    (strictPartSum_congr fun k hk ↦ by simp [(Finset.mem_Icc.mp hk).2])

private lemma prod_one_add_nat_mul_inv {x : ℝ} (hx : x ≠ 0) (i : ℕ) :
    ∏ a ∈ Finset.range i, (1 + (a : ℝ) * x⁻¹) = x⁻¹ ^ i * (ascPochhammer ℝ i).eval x := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Finset.prod_range_succ, ascPochhammer_succ_eval, ih, pow_succ,
      show 1 + (i : ℝ) * x⁻¹ = x⁻¹ * (x + (i : ℝ)) by field_simp]
    ring

private lemma eval_tPoly {α γ : ℝ} (hα : α ≠ 1) (hγ : γ ≠ 0) (n : ℕ) :
    MvPolynomial.eval ![(1 - α)⁻¹, γ⁻¹] ((tPoly n).map (Int.castRingHom ℝ)) = tCoeff α γ n := by
  have h1α : 1 - α ≠ 0 := sub_ne_zero.mpr hα.symm
  rw [MvPolynomial.eval_map, ← MvPolynomial.coe_eval₂Hom, tPoly, MvPolynomial.smul_eq_C_mul,
    tCoeff_def, map_mul, MvPolynomial.eval₂Hom_C, eq_intCast, Int.cast_pow, Int.cast_neg,
    Int.cast_one, mul_assoc]
  refine congrArg ((-1 : ℝ) ^ n * ·) ?_
  rw [map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hi_le := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hu : (1 - α)⁻¹ - 1 = α / (1 - α) := by field_simp; ring
  have hpowγ : (γ⁻¹) ^ (n - i) * (γ⁻¹) ^ i = (γ ^ n)⁻¹ := by
    rw [← pow_add, Nat.sub_add_cancel hi_le, inv_pow]
  have hterm :
      (MvPolynomial.eval₂Hom (Int.castRingHom ℝ) ![(1 - α)⁻¹, γ⁻¹])
          (MvPolynomial.C (Nat.stirlingSecond n i : ℤ) * (X0 - 1) ^ i * X1 ^ (n - i) *
            ∏ a ∈ Finset.range i, (1 + MvPolynomial.C (a : ℤ) * X1)) =
        (Nat.stirlingSecond n i : ℝ) * (α / (1 - α)) ^ i * (γ⁻¹) ^ (n - i) *
          ((γ⁻¹) ^ i * (ascPochhammer ℝ i).eval γ) := by
    simp only [X0, X1, map_mul, map_pow, map_sub, map_one, map_prod, map_add, map_natCast,
      MvPolynomial.eval₂Hom_X', Matrix.cons_val_zero, Matrix.cons_val_one, hu,
      prod_one_add_nat_mul_inv hγ i]
  rw [hterm]
  calc
    (Nat.stirlingSecond n i : ℝ) * (α / (1 - α)) ^ i * (γ⁻¹) ^ (n - i) *
          ((γ⁻¹) ^ i * (ascPochhammer ℝ i).eval γ)
        = (Nat.stirlingSecond n i : ℝ) * (ascPochhammer ℝ i).eval γ * (α / (1 - α)) ^ i *
            ((γ⁻¹) ^ (n - i) * (γ⁻¹) ^ i) := by ring
    _ = _ := by rw [hpowγ]; ring

private lemma eval_fPoly {α γ : ℝ} (hα : α ≠ 1) (hγ : γ ≠ 0) (m : ℕ) :
    MvPolynomial.eval ![(1 - α)⁻¹, γ⁻¹] ((fPoly m).map (Int.castRingHom ℝ)) = fCoeff α γ m := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    cases m with
    | zero => simp [fPoly_zero]
    | succ m =>
      rw [fPoly_succ, fCoeff_succ_eq_tCoeff, map_sub, map_neg, map_sum, MvPolynomial.eval_sub,
        MvPolynomial.eval_neg, MvPolynomial.eval_sum, eval_tPoly hα hγ]
      congr 1
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [map_mul, MvPolynomial.eval_mul, eval_tPoly hα hγ]; congr 1
      rw [strictPartSum_def, strictPartSum_def, map_sum, MvPolynomial.eval_sum]
      refine Finset.sum_congr rfl fun S hS ↦ ?_
      rw [map_prod, MvPolynomial.eval_prod]
      refine Finset.prod_congr rfl fun l hl ↦ ih l ?_
      have hlm := (Finset.mem_Icc.mp (Finset.mem_powerset.mp (Finset.mem_filter.mp hS).1 hl)).2
      omega

private lemma degreeOf_zero_prod_asc (i : ℕ) :
    (∏ a ∈ Finset.range i, (1 + MvPolynomial.C (a : ℤ) * X1)).degreeOf 0 = 0 := by
  refine Nat.eq_zero_of_le_zero ((MvPolynomial.degreeOf_prod_le _ _ _).trans ?_)
  have h0 : ∀ a ∈ Finset.range i, (1 + MvPolynomial.C (a : ℤ) * X1).degreeOf 0 = 0 := fun a _ ↦
    Nat.eq_zero_of_le_zero ((MvPolynomial.degreeOf_add_le _ _ _).trans (by
      rw [MvPolynomial.degreeOf_one]
      have hX : (MvPolynomial.C (a : ℤ) * X1).degreeOf 0 = 0 :=
        Nat.eq_zero_of_le_zero ((MvPolynomial.degreeOf_C_mul_le X1 0 (a : ℤ)).trans
          (by rw [X1, MvPolynomial.degreeOf_X_of_ne (by decide)]))
      rw [hX]; exact (max_self 0).le))
  rw [Finset.sum_eq_zero h0]

private lemma degreeOf_zero_tPoly (n : ℕ) : (tPoly n).degreeOf 0 ≤ n := by
  rw [tPoly, MvPolynomial.smul_eq_C_mul]
  refine (MvPolynomial.degreeOf_C_mul_le _ _ _).trans
    ((MvPolynomial.degreeOf_sum_le _ _ _).trans (Finset.sup_le fun i hi ↦ ?_))
  have hi_le := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hprod0 := degreeOf_zero_prod_asc i
  have h10 : ((X0 - 1) ^ i).degreeOf 0 ≤ i :=
    (MvPolynomial.degreeOf_pow_le _ _ _).trans (by
      have h : (X0 - 1).degreeOf 0 ≤ 1 := (MvPolynomial.degreeOf_sub_le _ _ _).trans (by simp [X0])
      exact (Nat.mul_le_mul_left i h).trans_eq (mul_one i))
  have h0_left :
      (MvPolynomial.C (Nat.stirlingSecond n i : ℤ) * (X0 - 1) ^ i * X1 ^ (n - i)).degreeOf 0 ≤ i :=
    (MvPolynomial.degreeOf_mul_le _ _ _).trans (by
      rw [X1, MvPolynomial.degreeOf_X_pow_of_ne (n - i) (by decide), add_zero]
      exact (MvPolynomial.degreeOf_mul_le _ _ _).trans (by
        rw [MvPolynomial.degreeOf_C, zero_add]; exact h10))
  exact (MvPolynomial.degreeOf_mul_le _ _ _).trans (by omega)

private lemma degreeOf_one_prod_asc (i : ℕ) :
    (∏ a ∈ Finset.range i, (1 + MvPolynomial.C (a : ℤ) * X1)).degreeOf 1 ≤ i - 1 := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Finset.prod_range_succ]; refine (MvPolynomial.degreeOf_mul_le _ _ _).trans ?_
    rcases i with _ | i
    · simp
    · have hfac : (1 + MvPolynomial.C ((i + 1 : ℕ) : ℤ) * X1).degreeOf 1 ≤ 1 :=
        (MvPolynomial.degreeOf_add_le _ _ _).trans (by
          simpa using (MvPolynomial.degreeOf_C_mul_le X1 1 ((i + 1 : ℕ) : ℤ)).trans (by simp [X1]))
      omega

private lemma degreeOf_one_tPoly_le {n : ℕ} (hn : 1 ≤ n) : (tPoly n).degreeOf 1 ≤ n - 1 := by
  rw [tPoly, MvPolynomial.smul_eq_C_mul]
  refine (MvPolynomial.degreeOf_C_mul_le _ _ _).trans
    ((MvPolynomial.degreeOf_sum_le _ _ _).trans (Finset.sup_le fun i hi ↦ ?_))
  have hi_le := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rcases eq_or_ne i 0 with rfl | hi0
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0); simp
  · refine (MvPolynomial.degreeOf_mul_le _ _ _).trans ?_
    have hprod := degreeOf_one_prod_asc i
    have hX0 : (MvPolynomial.C (Nat.stirlingSecond n i : ℤ) * (X0 - 1) ^ i).degreeOf 1 = 0 :=
      Nat.eq_zero_of_le_zero ((MvPolynomial.degreeOf_C_mul_le _ _ _).trans
        ((MvPolynomial.degreeOf_pow_le _ _ _).trans (by
          have h1 : (X0 - 1).degreeOf 1 = 0 :=
            Nat.eq_zero_of_le_zero ((MvPolynomial.degreeOf_sub_le _ _ _).trans
              (by simp [X0, MvPolynomial.degreeOf_X_of_ne]))
          simp [h1])))
    have hleft :
        (MvPolynomial.C (Nat.stirlingSecond n i : ℤ) * (X0 - 1) ^ i *
          X1 ^ (n - i)).degreeOf 1 ≤ n - i :=
      (MvPolynomial.degreeOf_mul_le _ _ _).trans (by
        rw [hX0, zero_add]; exact (MvPolynomial.degreeOf_X_self_pow 1 (n - i)).le)
    omega

private lemma degreeOf_fPoly_le (m : ℕ) :
    (fPoly m).degreeOf 0 ≤ m ∧ (1 ≤ m → (fPoly m).degreeOf 1 ≤ m - 1) := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    cases m with
    | zero => simp [fPoly_zero]
    | succ m =>
      rw [fPoly_succ]
      have ht0 := degreeOf_zero_tPoly (m + 1)
      have ht1 := degreeOf_one_tPoly_le (n := m + 1) (by omega)
      have hsum0 : (∑ n ∈ Finset.range (m + 1),
          tPoly n * strictPartSum fPoly m (m + 1 - n)).degreeOf 0 ≤ m + 1 := by
        refine (MvPolynomial.degreeOf_sum_le _ _ _).trans (Finset.sup_le fun n hn ↦ ?_)
        have hnm := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
        refine (MvPolynomial.degreeOf_mul_le _ _ _).trans ?_
        have htn := degreeOf_zero_tPoly n
        have hs0 : (strictPartSum fPoly m (m + 1 - n)).degreeOf 0 ≤ m + 1 - n := by
          rw [strictPartSum_def]
          refine (MvPolynomial.degreeOf_sum_le _ _ _).trans (Finset.sup_le fun S hS ↦ ?_)
          obtain ⟨hsub, hsum⟩ := Finset.mem_filter.mp hS
          have hsum' : (∑ x ∈ S, x) = m + 1 - n := hsum
          exact (MvPolynomial.degreeOf_prod_le _ _ _).trans (calc
            ∑ l ∈ S, (fPoly l).degreeOf 0 ≤ ∑ l ∈ S, l := Finset.sum_le_sum fun l hl ↦
              (ih l (by have := (Finset.mem_Icc.mp (Finset.mem_powerset.mp hsub hl)).2; omega)).1
            _ = m + 1 - n := hsum')
        omega
      have hsum1 : (∑ n ∈ Finset.range (m + 1),
          tPoly n * strictPartSum fPoly m (m + 1 - n)).degreeOf 1 ≤ m := by
        refine (MvPolynomial.degreeOf_sum_le _ _ _).trans (Finset.sup_le fun n hn ↦ ?_)
        have hnm := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
        refine (MvPolynomial.degreeOf_mul_le _ _ _).trans ?_
        have hs1 : (strictPartSum fPoly m (m + 1 - n)).degreeOf 1 ≤ m - n := by
          rw [strictPartSum_def]
          refine (MvPolynomial.degreeOf_sum_le _ _ _).trans (Finset.sup_le fun S hS ↦ ?_)
          obtain ⟨hsub, hsum⟩ := Finset.mem_filter.mp hS
          have hsum' : (∑ x ∈ S, x) = m + 1 - n := hsum
          have hne : S.Nonempty := Finset.nonempty_iff_ne_empty.mpr fun he ↦ by
            subst he; simp at hsum'; omega
          have hcard : 1 ≤ S.card := Finset.card_pos.mpr hne
          refine (MvPolynomial.degreeOf_prod_le _ _ _).trans ?_
          have h1 : ∀ l ∈ S, l - 1 + 1 = l := fun l hl ↦
            Nat.sub_add_cancel (Finset.mem_Icc.mp (Finset.mem_powerset.mp hsub hl)).1
          have hsum'' := Finset.sum_congr rfl h1
          rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one] at hsum''
          calc
            ∑ l ∈ S, (fPoly l).degreeOf 1 ≤ ∑ l ∈ S, (l - 1) := Finset.sum_le_sum fun l hl ↦
              (ih l (by have := (Finset.mem_Icc.mp (Finset.mem_powerset.mp hsub hl)).2; omega)).2
                (Finset.mem_Icc.mp (Finset.mem_powerset.mp hsub hl)).1
            _ ≤ m - n := by omega
        rcases eq_or_ne n 0 with rfl | hn0
        · have ht01 : (tPoly 0).degreeOf 1 = 0 := by simp [tPoly]
          rw [ht01, zero_add]; exact hs1.trans (Nat.sub_le m 0)
        · have ht1n := degreeOf_one_tPoly_le (n := n) (Nat.pos_of_ne_zero hn0); omega
      constructor
      · exact (MvPolynomial.degreeOf_sub_le _ _ _).trans
          (by rw [MvPolynomial.degreeOf_neg]; exact max_le ht0 hsum0)
      · intro _; rw [Nat.add_sub_cancel]; exact (MvPolynomial.degreeOf_sub_le _ _ _).trans
          (by rw [MvPolynomial.degreeOf_neg]; exact max_le ht1 hsum1)

private lemma eval₂_tPoly_zero_X (n : ℕ) :
    MvPolynomial.eval₂Hom (Polynomial.C : ℤ →+* Polynomial ℤ) ![0, Polynomial.X] (tPoly n) = 1 := by
  have hreal :
      (MvPolynomial.eval₂Hom (Polynomial.C : ℤ →+* Polynomial ℤ) ![0, Polynomial.X] (tPoly n)).map
        (Int.castRingHom ℝ) = 1 := by
    refine Polynomial.eq_of_infinite_eval_eq _ _
      ((Set.infinite_range_of_injective (f := fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ)⁻¹) fun a b hab ↦
        Nat.succ.inj (Nat.cast_injective (inv_injective hab))).mono ?_)
    rintro _ ⟨k, rfl⟩
    have hkne : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    let ψ : Polynomial ℤ →+* ℝ :=
      (Polynomial.evalRingHom ((k + 1 : ℕ) : ℝ)⁻¹).comp (Polynomial.mapRingHom (Int.castRingHom ℝ))
    have hψC : ∀ c : ℤ, ψ (Polynomial.C c) = (c : ℝ) := fun c ↦ by simp [ψ]
    have hψX : ψ Polynomial.X = ((k + 1 : ℕ) : ℝ)⁻¹ := by simp [ψ]
    change ψ (MvPolynomial.eval₂Hom Polynomial.C ![0, Polynomial.X] (tPoly n)) =
      Polynomial.eval ((k + 1 : ℕ) : ℝ)⁻¹ (1 : Polynomial ℝ)
    rw [Polynomial.eval_one, MvPolynomial.map_eval₂Hom, tPoly, MvPolynomial.smul_eq_C_mul,
      map_mul, MvPolynomial.eval₂Hom_C, RingHom.comp_apply, hψC, Int.cast_pow, Int.cast_neg,
      Int.cast_one, map_sum]
    have hterm_eq : ∀ i ∈ Finset.range (n + 1),
        (MvPolynomial.eval₂Hom (ψ.comp Polynomial.C) (fun m ↦ ψ (![0, Polynomial.X] m)))
            (MvPolynomial.C (Nat.stirlingSecond n i : ℤ) * (X0 - 1) ^ i * X1 ^ (n - i) *
              ∏ a ∈ Finset.range i, (1 + MvPolynomial.C (a : ℤ) * X1)) =
          (Nat.stirlingSecond n i : ℝ) * (-1 : ℝ) ^ i * (((k + 1 : ℕ) : ℝ)⁻¹) ^ (n - i) *
            ∏ a ∈ Finset.range i, (1 + (a : ℝ) * ((k + 1 : ℕ) : ℝ)⁻¹) := fun i _ ↦ by
      simp only [X0, X1, map_mul, map_pow, map_sub, map_one, map_prod, map_add, map_natCast,
        MvPolynomial.eval₂Hom_X', Matrix.cons_val_zero, Matrix.cons_val_one, map_zero, hψX,
        zero_sub]
    rw [Finset.sum_congr rfl hterm_eq]
    have hdesc : ∀ i : ℕ, (-1 : ℝ) ^ i * (ascPochhammer ℝ i).eval ((k + 1 : ℕ) : ℝ) =
        (descPochhammer ℝ i).eval (-((k + 1 : ℕ) : ℝ)) := fun i ↦ by
      induction i with
      | zero => simp
      | succ i ih => rw [ascPochhammer_succ_eval, descPochhammer_succ_eval, pow_succ]; nlinarith
    have hsum : ∑ i ∈ Finset.range (n + 1),
          (Nat.stirlingSecond n i : ℝ) * (-1 : ℝ) ^ i * (((k + 1 : ℕ) : ℝ)⁻¹) ^ (n - i) *
            ∏ a ∈ Finset.range i, (1 + (a : ℝ) * ((k + 1 : ℕ) : ℝ)⁻¹) =
        (((k + 1 : ℕ) : ℝ)⁻¹) ^ n * (-((k + 1 : ℕ) : ℝ)) ^ n := by
      rw [TauCeti.pow_eq_sum_stirlingSecond_mul_descPochhammer_eval n (-((k + 1 : ℕ) : ℝ)),
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hi_le := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have hpow_i : (((k + 1 : ℕ) : ℝ)⁻¹) ^ (n - i) * (((k + 1 : ℕ) : ℝ)⁻¹) ^ i =
          (((k + 1 : ℕ) : ℝ)⁻¹) ^ n := by rw [← pow_add, Nat.sub_add_cancel hi_le]
      rw [mul_assoc _ _ (∏ a ∈ Finset.range i, _), prod_one_add_nat_mul_inv hkne i]
      calc
        _ = (Nat.stirlingSecond n i : ℝ) * ((-1 : ℝ) ^ i *
              (ascPochhammer ℝ i).eval ((k + 1 : ℕ) : ℝ)) *
              ((((k + 1 : ℕ) : ℝ)⁻¹) ^ (n - i) * (((k + 1 : ℕ) : ℝ)⁻¹) ^ i) := by ring
        _ = _ := by rw [hdesc i, hpow_i]; ring
    rw [hsum, ← mul_assoc, ← mul_pow, ← mul_pow,
      show (-1 : ℝ) * ((k + 1 : ℕ) : ℝ)⁻¹ * -((k + 1 : ℕ) : ℝ) = 1 by field_simp, one_pow]
  rw [← Polynomial.map_one (Int.castRingHom ℝ)] at hreal
  exact Polynomial.map_injective _ Int.cast_injective hreal

private lemma eval₂_tPoly_X_zero (n : ℕ) :
    MvPolynomial.eval₂Hom (Polynomial.C : ℤ →+* Polynomial ℤ) ![Polynomial.X, 0] (tPoly n) =
      (1 - Polynomial.X) ^ n := by
  rw [tPoly, MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.eval₂Hom_C, map_sum,
    Finset.sum_eq_single n]
  · simp only [X0, X1, Nat.stirlingSecond_self, Nat.cast_one, Nat.sub_self, pow_zero, mul_one,
      map_mul, map_one, map_pow, map_sub, MvPolynomial.eval₂Hom_X', Matrix.cons_val_zero,
      Matrix.cons_val_one, map_prod, map_add, mul_zero, add_zero, Finset.prod_const_one,
      map_neg, one_mul, ← mul_pow]
    congr 1; ring
  · intro i hi _; simp [X1, zero_pow (by have := Finset.mem_range.mp hi; omega : 0 < n - i).ne']
  · intro hn; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self n)) hn

private lemma eval_fPoly_of_tPoly_eq_pow {S : Type*} [CommRing S]
    (φ : MvPolynomial (Fin 2) ℤ →+* S) (c : S) (hc : ∀ n : ℕ, φ (tPoly n) = c ^ n) (m : ℕ) :
    φ (fPoly m) = if m = 0 then 1 else if m = 1 then -c else 0 := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    rcases m with _ | _ | m
    · simp [fPoly_zero]
    · rw [fPoly_succ]; simp [hc]
    · rw [fPoly_succ, map_sub, map_neg, map_sum, hc]
      simp_rw [map_mul]
      have hsum : ∑ n ∈ Finset.range (m + 2),
          φ (tPoly n) * φ (strictPartSum fPoly (m + 1) (m + 2 - n)) = c ^ (m + 1) * (-c) := by
        rw [Finset.sum_range_succ]
        have htail : ∑ n ∈ Finset.range (m + 1),
            φ (tPoly n) * φ (strictPartSum fPoly (m + 1) (m + 2 - n)) = 0 := by
          refine Finset.sum_eq_zero fun n hn ↦ mul_eq_zero_of_right _ ?_
          rw [strictPartSum_def, map_sum]
          refine Finset.sum_eq_zero fun T hT ↦ ?_
          obtain ⟨hsub, hsum⟩ := Finset.mem_filter.mp hT
          have hsum' : (∑ x ∈ T, x) = m + 2 - n := hsum
          have hge2 : 2 ≤ ∑ x ∈ T, x := by have := Finset.mem_range.mp hn; omega
          have hmem2 : ∃ l ∈ T, 2 ≤ l := by
            by_contra hnone; push Not at hnone
            have hTsub : T ⊆ {1} := fun l hl ↦ by
              have hl1 := (Finset.mem_Icc.mp (Finset.mem_powerset.mp hsub hl)).1
              have hl2 := hnone l hl; simp only [Finset.mem_singleton]; omega
            have hle : (∑ x ∈ T, x) ≤ ∑ x ∈ ({1} : Finset ℕ), x :=
              Finset.sum_le_sum_of_subset (f := fun x : ℕ ↦ x) hTsub
            simp at hle; omega
          obtain ⟨l, hlT, hl2⟩ := hmem2
          have hlm := (Finset.mem_Icc.mp (Finset.mem_powerset.mp hsub hlT)).2
          rw [map_prod]
          refine Finset.prod_eq_zero hlT ?_
          rw [ih l (by omega)]
          simp [show l ≠ 0 by omega, show l ≠ 1 by omega]
        rw [htail, zero_add, hc, show m + 2 - (m + 1) = 1 by omega,
          strictPartSum_eq_of_le fPoly (by omega : 1 ≤ m + 1)]
        have h1 : strictPartSum fPoly 1 1 = fPoly 1 := by
          rw [strictPartSum_succ_self, strictPartSum_zero_left, zero_add]
        rw [h1, ih 1 (by omega)]; simp
      rw [hsum, pow_succ, ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega)]; ring

private lemma coeff_eval₂_single (p : MvPolynomial (Fin 2) ℤ) (j : Fin 2) (k : ℕ) :
    (MvPolynomial.eval₂Hom (Polynomial.C : ℤ →+* Polynomial ℤ)
        (fun i ↦ if i = j then Polynomial.X else 0) p).coeff k =
      p.coeff (Finsupp.single j k) := by
  classical
  conv_lhs => rw [MvPolynomial.as_sum p]
  rw [map_sum, Polynomial.finsetSum_coeff]
  simp only [MvPolynomial.eval₂Hom_monomial, Finsupp.prod]
  have hterm : ∀ e ∈ p.support,
      (Polynomial.C (p.coeff e) *
          ∏ x ∈ e.support, (if x = j then Polynomial.X else (0 : Polynomial ℤ)) ^ e x).coeff k =
        if e = Finsupp.single j k then p.coeff e else 0 := by
    intro e _
    have hprod : ∏ x ∈ e.support, (if x = j then Polynomial.X else (0 : Polynomial ℤ)) ^ e x =
        Polynomial.X ^ e j * (0 : Polynomial ℤ) ^ e (1 - j) := by
      have hs := Finset.prod_subset (Finset.subset_univ e.support)
        (f := fun x : Fin 2 ↦ (if x = j then Polynomial.X else (0 : Polynomial ℤ)) ^ e x)
        fun x _ hx ↦ by rw [Finsupp.notMem_support_iff.mp hx, pow_zero]
      rw [hs, Fin.prod_univ_two]; fin_cases j <;> simp [mul_comm]
    rw [hprod]
    by_cases he : e (1 - j) = 0
    · simp only [he, pow_zero, mul_one, Polynomial.coeff_C_mul_X_pow]
      have hiff : e j = k ↔ e = Finsupp.single j k := by
        constructor
        · intro hk; ext i; fin_cases j <;> fin_cases i
          · exact hk.trans (by simp)
          · exact he.trans (by simp)
          · exact he.trans (by simp)
          · exact hk.trans (by simp)
        · rintro rfl; simp
      by_cases hk : e j = k
      · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hk.symm h),
          ite_eq_left_iff.mpr (fun h ↦ absurd (hiff.mp hk) h)]
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h.symm hk),
          ite_eq_right_iff.mpr (fun h ↦ absurd (hiff.mpr h) hk)]
    · simp only [zero_pow he, mul_zero, Polynomial.coeff_zero]
      have hne : e ≠ Finsupp.single j k := fun h ↦ by fin_cases j <;> simp [h] at he
      simp [hne]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
  split_ifs with hk
  · rfl
  · exact (MvPolynomial.notMem_support_iff.mp hk).symm

private lemma eval_vec_zero_X :
    (fun i : Fin 2 ↦ if i = 1 then Polynomial.X else (0 : Polynomial ℤ)) = ![0, Polynomial.X] := by
  ext i; fin_cases i <;> rfl

private lemma eval_vec_X_zero :
    (fun i : Fin 2 ↦ if i = 0 then Polynomial.X else (0 : Polynomial ℤ)) = ![Polynomial.X, 0] := by
  ext i; fin_cases i <;> rfl

private lemma fPoly_support_bounds {m : ℕ} (hm : 1 ≤ m) {e : Fin 2 →₀ ℕ}
    (he : e ∈ (fPoly (m + 1)).support) :
    1 ≤ e 0 ∧ e 0 ≤ m + 1 ∧ 1 ≤ e 1 ∧ e 1 ≤ m := by
  have hdeg := degreeOf_fPoly_le (m + 1)
  have h0ub : e 0 ≤ m + 1 := (MvPolynomial.le_degreeOf_of_mem_support 0 he).trans hdeg.1
  have h1ub : e 1 ≤ m := (MvPolynomial.le_degreeOf_of_mem_support 1 he).trans (hdeg.2 (by omega))
  have hc : (fPoly (m + 1)).coeff e ≠ 0 := MvPolynomial.mem_support_iff.mp he
  have h0lb : 1 ≤ e 0 := by
    by_contra hlt; have he0 : e 0 = 0 := by omega
    have hes : e = Finsupp.single 1 (e 1) := by ext i; fin_cases i <;> simp [he0]
    have hval := eval_fPoly_of_tPoly_eq_pow (MvPolynomial.eval₂Hom Polynomial.C
      (fun i : Fin 2 ↦ if i = 1 then Polynomial.X else 0)) 1
      (fun n ↦ by rw [one_pow, eval_vec_zero_X]; exact eval₂_tPoly_zero_X n) (m + 1)
    have hzero : (fPoly (m + 1)).coeff e = 0 := by
      rw [hes, ← coeff_eval₂_single _ 1, hval]; simp [show m ≠ 0 by omega]
    exact hc hzero
  have h1lb : 1 ≤ e 1 := by
    by_contra hlt; have he1 : e 1 = 0 := by omega
    have hes : e = Finsupp.single 0 (e 0) := by ext i; fin_cases i <;> simp [he1]
    have hval := eval_fPoly_of_tPoly_eq_pow (MvPolynomial.eval₂Hom Polynomial.C
      (fun i : Fin 2 ↦ if i = 0 then Polynomial.X else 0)) (1 - Polynomial.X)
      (fun n ↦ by rw [eval_vec_X_zero]; exact eval₂_tPoly_X_zero n) (m + 1)
    have hzero : (fPoly (m + 1)).coeff e = 0 := by
      rw [hes, ← coeff_eval₂_single _ 0, hval]; simp [show m ≠ 0 by omega]
    exact hc hzero
  exact ⟨h0lb, h0ub, h1lb, h1ub⟩

private noncomputable def e10 : Fin 2 →₀ ℕ := Finsupp.single 0 1
private noncomputable def e01 : Fin 2 →₀ ℕ := Finsupp.single 1 1
private noncomputable def e11 : Fin 2 →₀ ℕ := Finsupp.single 0 1 + Finsupp.single 1 1

private lemma e_ne_zero : e10 ≠ 0 ∧ e01 ≠ 0 ∧ e11 ≠ 0 ∧ e10 ≠ e01 ∧ e10 ≠ e11 ∧ e01 ≠ e11 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro h <;>
    [have := DFunLike.congr_fun h 0; have := DFunLike.congr_fun h 1;
     have := DFunLike.congr_fun h 0; have := DFunLike.congr_fun h 0;
     have := DFunLike.congr_fun h 1; have := DFunLike.congr_fun h 0] <;>
    simp [e10, e01, e11] at this

private lemma coeff_mul_e0 (p q : MvPolynomial (Fin 2) ℤ) :
    (p * q).coeff 0 = p.coeff 0 * q.coeff 0 := by
  classical rw [MvPolynomial.coeff_mul, Finsupp.antidiagonal_zero, Finset.sum_singleton]

private lemma coeff_mul_e10 (p q : MvPolynomial (Fin 2) ℤ) :
    (p * q).coeff e10 = p.coeff 0 * q.coeff e10 + p.coeff e10 * q.coeff 0 := by
  classical
  rw [MvPolynomial.coeff_mul, e10, Finsupp.antidiagonal_single, Finset.sum_map,
    show Finset.antidiagonal (1 : ℕ) = {(0, 1), (1, 0)} by decide, Finset.sum_pair (by decide)]
  simp [add_comm]

private lemma coeff_mul_e01 (p q : MvPolynomial (Fin 2) ℤ) :
    (p * q).coeff e01 = p.coeff 0 * q.coeff e01 + p.coeff e01 * q.coeff 0 := by
  classical
  rw [MvPolynomial.coeff_mul, e01, Finsupp.antidiagonal_single, Finset.sum_map,
    show Finset.antidiagonal (1 : ℕ) = {(0, 1), (1, 0)} by decide, Finset.sum_pair (by decide)]
  simp [add_comm]

private lemma coeff_mul_e11 (p q : MvPolynomial (Fin 2) ℤ) :
    (p * q).coeff e11 = p.coeff 0 * q.coeff e11 + p.coeff e10 * q.coeff e01 +
        p.coeff e01 * q.coeff e10 + p.coeff e11 * q.coeff 0 := by
  classical
  have hanti : Finset.antidiagonal e11 = {(0, e11), (e10, e01), (e01, e10), (e11, 0)} := by
    ext ⟨u, v⟩
    simp only [Finset.mem_antidiagonal, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
    constructor
    · intro huv
      have h0 : u 0 + v 0 = 1 := by simpa [e11] using DFunLike.congr_fun huv 0
      have h1 : u 1 + v 1 = 1 := by simpa [e11] using DFunLike.congr_fun huv 1
      rcases (by omega : u 0 = 0 ∨ u 0 = 1) with hu0 | hu0 <;>
        rcases (by omega : u 1 = 0 ∨ u 1 = 1) with hu1 | hu1
      · left; refine ⟨?_, ?_⟩ <;> ext i <;> fin_cases i <;> simp [e11] <;> omega
      · right; right; left; refine ⟨?_, ?_⟩ <;> ext i <;> fin_cases i <;> simp [e10, e01] <;> omega
      · right; left; refine ⟨?_, ?_⟩ <;> ext i <;> fin_cases i <;> simp [e10, e01] <;> omega
      · right; right; right; refine ⟨?_, ?_⟩ <;> ext i <;> fin_cases i <;> simp [e11] <;> omega
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> ext i <;> fin_cases i <;>
        simp [e11, e10, e01]
  have hne := e_ne_zero
  rw [MvPolynomial.coeff_mul, hanti,
    Finset.sum_insert (by simp [hne.1.symm, hne.2.1.symm, hne.2.2.1.symm]),
    Finset.sum_insert (by simp [hne.2.2.2.1, hne.2.2.2.2.1]),
    Finset.sum_insert (by simp [hne.2.2.2.2.2]), Finset.sum_singleton]
  ring

private lemma coeff_one_sub_X_pow (n : ℕ) :
    ((1 - Polynomial.X : Polynomial ℤ) ^ n).coeff 0 = 1 ∧
      ((1 - Polynomial.X : Polynomial ℤ) ^ n).coeff 1 = -(n : ℤ) ∧
      ((1 - Polynomial.X : Polynomial ℤ) ^ n).coeff n = (-1 : ℤ) ^ n := by
  induction n with
  | zero => simp [Polynomial.coeff_one]
  | succ n ih =>
    refine ⟨by rw [Polynomial.coeff_zero_eq_eval_zero]; simp, ?_, ?_⟩
    · rw [pow_succ, mul_sub, mul_one, Polynomial.coeff_sub, Polynomial.coeff_mul_X, ih.2.1, ih.1]
      push_cast; ring
    · have h1 : (1 - Polynomial.X : Polynomial ℤ).natDegree ≤ 1 :=
        (Polynomial.natDegree_sub_le 1 Polynomial.X).trans (by simp)
      have hdeg : ((1 - Polynomial.X : Polynomial ℤ) ^ n).natDegree ≤ n :=
        Polynomial.natDegree_pow_le.trans ((Nat.mul_le_mul_left n h1).trans_eq (mul_one n))
      rw [pow_succ, mul_sub, mul_one, Polynomial.coeff_sub, Polynomial.coeff_mul_X,
        Polynomial.coeff_eq_zero_of_natDegree_lt
          (by omega : ((1 - Polynomial.X : Polynomial ℤ) ^ n).natDegree < n + 1),
        ih.2.2, zero_sub]
      ring

private lemma coeff_X_zero_sub_one_pow (m : ℕ) :
    ((X0 - 1) ^ m).coeff 0 = (-1) ^ m ∧
      ((X0 - 1) ^ m).coeff e10 = (if m = 0 then 0 else (-1) ^ (m - 1) * (m : ℤ)) ∧
      ((X0 - 1) ^ m).coeff e01 = 0 ∧ ((X0 - 1) ^ m).coeff e11 = 0 := by
  have h01 : ∀ e ∈ ({e01, e11} : Finset (Fin 2 →₀ ℕ)), ((X0 - 1) ^ m).coeff e = 0 := fun e he ↦ by
    apply MvPolynomial.notMem_support_iff.mp; apply MvPolynomial.notMem_support_of_degreeOf_lt 1
    have h1 : (X0 - 1).degreeOf 1 = 0 := Nat.eq_zero_of_le_zero
      ((MvPolynomial.degreeOf_sub_le _ _ _).trans (by simp [X0, MvPolynomial.degreeOf_X_of_ne]))
    have hdeg : ((X0 - 1) ^ m).degreeOf 1 = 0 :=
      Nat.eq_zero_of_le_zero ((MvPolynomial.degreeOf_pow_le _ _ _).trans (by simp [h1]))
    rw [hdeg]; rcases Finset.mem_insert.mp he with rfl | he1
    · simp [e01]
    · rw [Finset.mem_singleton.mp he1]; simp [e11]
  have hev : MvPolynomial.eval₂Hom (Polynomial.C : ℤ →+* Polynomial ℤ)
      (fun i : Fin 2 ↦ if i = 0 then Polynomial.X else 0) ((X0 - 1) ^ m) =
      (-1 : Polynomial ℤ) ^ m * (1 - Polynomial.X) ^ m := by
    simp only [X0, map_pow, map_sub, MvPolynomial.eval₂Hom_X', ↓reduceIte, map_one, ← mul_pow]
    congr 1; ring
  have hc0 : ((X0 - 1) ^ m).coeff 0 = (-1) ^ m := by
    rw [show (0 : Fin 2 →₀ ℕ) = Finsupp.single 0 0 by simp, ← coeff_eval₂_single _ 0, hev,
      show (-1 : Polynomial ℤ) ^ m = Polynomial.C ((-1 : ℤ) ^ m) by simp, Polynomial.coeff_C_mul,
      (coeff_one_sub_X_pow m).1, mul_one]
  have hc10 : ((X0 - 1) ^ m).coeff e10 = if m = 0 then 0 else (-1) ^ (m - 1) * (m : ℤ) := by
    rw [e10, ← coeff_eval₂_single _ 0, hev,
      show (-1 : Polynomial ℤ) ^ m = Polynomial.C ((-1 : ℤ) ^ m) by simp, Polynomial.coeff_C_mul,
      (coeff_one_sub_X_pow m).2.1]
    cases m with
    | zero => simp
    | succ m => simp [pow_succ]; ring
  exact ⟨hc0, hc10, h01 e01 (by simp), h01 e11 (by simp)⟩

private lemma coeff_prod_one_add_X1 (m : ℕ) :
    (∏ a ∈ Finset.range m, (1 + MvPolynomial.C (a : ℤ) * X1)).coeff 0 = 1 ∧
      (∏ a ∈ Finset.range m, (1 + MvPolynomial.C (a : ℤ) * X1)).coeff e10 = 0 ∧
      (∏ a ∈ Finset.range m, (1 + MvPolynomial.C (a : ℤ) * X1)).coeff e01 =
        ((m * (m - 1) / 2 : ℕ) : ℤ) ∧
      (∏ a ∈ Finset.range m, (1 + MvPolynomial.C (a : ℤ) * X1)).coeff e11 = 0 := by
  have hzero0 : ∀ e ∈ ({e10, e11} : Finset (Fin 2 →₀ ℕ)),
      (∏ a ∈ Finset.range m, (1 + MvPolynomial.C (a : ℤ) * X1)).coeff e = 0 := fun e he ↦ by
    apply MvPolynomial.notMem_support_iff.mp; apply MvPolynomial.notMem_support_of_degreeOf_lt 0
    rw [degreeOf_zero_prod_asc]; rcases Finset.mem_insert.mp he with rfl | he1
    · simp [e10]
    · rw [Finset.mem_singleton.mp he1]; simp [e11]
  have hev : ∀ k, MvPolynomial.eval₂Hom (Polynomial.C : ℤ →+* Polynomial ℤ)
      (fun i : Fin 2 ↦ if i = 1 then Polynomial.X else 0)
      (∏ a ∈ Finset.range k, (1 + MvPolynomial.C (a : ℤ) * X1)) =
      ∏ a ∈ Finset.range k, (1 + Polynomial.C (a : ℤ) * Polynomial.X) := fun k ↦ by
    simp [X1, map_prod]
  have hpoly : ∀ k, (∏ a ∈ Finset.range k, (1 + Polynomial.C (a : ℤ) * Polynomial.X)).coeff 0 = 1 ∧
      (∏ a ∈ Finset.range k, (1 + Polynomial.C (a : ℤ) * Polynomial.X)).coeff 1 =
        ((k * (k - 1) / 2 : ℕ) : ℤ) := fun k ↦ by
    induction k with
    | zero => simp [Polynomial.coeff_one]
    | succ k ih =>
      rw [Finset.prod_range_succ]
      refine ⟨by rw [Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_mul,
          ← Polynomial.coeff_zero_eq_eval_zero, ih.1]; simp, ?_⟩
      rw [mul_add, mul_one, Polynomial.coeff_add, ← mul_assoc, mul_comm _ (Polynomial.C _),
        mul_assoc, Polynomial.coeff_C_mul, Polynomial.coeff_mul_X, ih.2, ih.1, Nat.add_sub_cancel]
      rcases k with _ | k
      · simp
      · rw [Nat.add_sub_cancel, Nat.mul_comm (k + 2) (k + 1),
          show (k + 1) * (k + 2) = (k + 1) * k + 2 * (k + 1) by ring,
          Nat.add_mul_div_left _ _ (by decide)]
        push_cast; ring
  refine ⟨?_, hzero0 e10 (by simp), ?_, hzero0 e11 (by simp)⟩
  · rw [show (0 : Fin 2 →₀ ℕ) = Finsupp.single 1 0 by simp, ← coeff_eval₂_single _ 1, hev,
      (hpoly m).1]
  · rw [e01, ← coeff_eval₂_single _ 1, hev, (hpoly m).2]

private lemma coeff_tPoly_low (n : ℕ) :
    (tPoly n).coeff 0 = 1 ∧ (tPoly n).coeff e10 = -(n : ℤ) ∧ (tPoly n).coeff e01 = 0 ∧
      (tPoly n).coeff e11 = -((n * (n - 1) / 2 : ℕ) : ℤ) := by
  have h0 : (tPoly n).coeff 0 = 1 := by
    rw [show (0 : Fin 2 →₀ ℕ) = Finsupp.single 1 0 by simp, ← coeff_eval₂_single _ 1,
      eval_vec_zero_X, eval₂_tPoly_zero_X]; simp
  have he01 : (tPoly n).coeff e01 = 0 := by
    rw [e01, ← coeff_eval₂_single _ 1, eval_vec_zero_X, eval₂_tPoly_zero_X]
    simp [Polynomial.coeff_one]
  have he10 : (tPoly n).coeff e10 = -(n : ℤ) := by
    rw [e10, ← coeff_eval₂_single _ 0, eval_vec_X_zero, eval₂_tPoly_X_zero,
      (coeff_one_sub_X_pow n).2.1]
  refine ⟨h0, he10, he01, ?_⟩
  rcases n with _ | _ | k
  · simp [tPoly, MvPolynomial.coeff_one, e_ne_zero.2.2.1.symm]
  · have hdeg : (tPoly 1).degreeOf 1 = 0 := Nat.eq_zero_of_le_zero (degreeOf_one_tPoly_le le_rfl)
    have hnot : e11 ∉ (tPoly 1).support :=
      MvPolynomial.notMem_support_of_degreeOf_lt 1 (by simp [hdeg, e11])
    simp [MvPolynomial.notMem_support_iff.mp hnot]
  · rw [tPoly, MvPolynomial.smul_eq_C_mul, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_sum,
      Finset.sum_range_succ, Finset.sum_range_succ]
    have hlow : ∀ i ∈ Finset.range (k + 1),
        (MvPolynomial.C (Nat.stirlingSecond (k + 2) i : ℤ) * (X0 - 1) ^ i * X1 ^ (k + 2 - i) *
          ∏ a ∈ Finset.range i, (1 + MvPolynomial.C (a : ℤ) * X1)).coeff e11 = 0 := by
      intro i hi
      have hge2 : 2 ≤ k + 2 - i := by have := Finset.mem_range.mp hi; omega
      have hre :
          MvPolynomial.C (Nat.stirlingSecond (k + 2) i : ℤ) * (X0 - 1) ^ i * X1 ^ (k + 2 - i) *
              ∏ a ∈ Finset.range i, (1 + MvPolynomial.C (a : ℤ) * X1) =
            MvPolynomial.monomial (Finsupp.single 1 (k + 2 - i)) 1 *
              (MvPolynomial.C (Nat.stirlingSecond (k + 2) i : ℤ) * (X0 - 1) ^ i *
                ∏ a ∈ Finset.range i, (1 + MvPolynomial.C (a : ℤ) * X1)) := by
        rw [X1, ← MvPolynomial.X_pow_eq_monomial]; ring
      rw [hre, MvPolynomial.coeff_monomial_mul', ite_eq_right_iff.mpr]
      intro hle; have := hle 1; simp [e11] at this; omega
    rw [Finset.sum_eq_zero hlow, zero_add]
    have hpow_k1 := coeff_X_zero_sub_one_pow (k + 1)
    have hpow_k2 := coeff_X_zero_sub_one_pow (k + 2)
    have hprod_k1 := coeff_prod_one_add_X1 (k + 1)
    have hprod_k2 := coeff_prod_one_add_X1 (k + 2)
    have ht1 : (MvPolynomial.C (Nat.stirlingSecond (k + 2) (k + 1) : ℤ) * (X0 - 1) ^ (k + 1) *
          X1 ^ (k + 2 - (k + 1)) *
          ∏ a ∈ Finset.range (k + 1), (1 + MvPolynomial.C (a : ℤ) * X1)).coeff e11 =
        (Nat.stirlingSecond (k + 2) (k + 1) : ℤ) * ((-1 : ℤ) ^ k * (k + 1 : ℤ)) := by
      have hre : MvPolynomial.C (Nat.stirlingSecond (k + 2) (k + 1) : ℤ) * (X0 - 1) ^ (k + 1) *
            X1 ^ (k + 2 - (k + 1)) *
            ∏ a ∈ Finset.range (k + 1), (1 + MvPolynomial.C (a : ℤ) * X1) =
          (MvPolynomial.C (Nat.stirlingSecond (k + 2) (k + 1) : ℤ) * ((X0 - 1) ^ (k + 1) *
            ∏ a ∈ Finset.range (k + 1), (1 + MvPolynomial.C (a : ℤ) * X1))) * X1 := by
        rw [show k + 2 - (k + 1) = 1 by omega, pow_one]; ring
      rw [hre, show e11 = e10 + Finsupp.single 1 1 by rfl, X1, MvPolynomial.coeff_mul_X,
        MvPolynomial.coeff_C_mul, coeff_mul_e10, hpow_k1.2.1, hprod_k1.1, hprod_k1.2.1]
      simp [mul_comm]
    have ht2 : (MvPolynomial.C (Nat.stirlingSecond (k + 2) (k + 2) : ℤ) * (X0 - 1) ^ (k + 2) *
          X1 ^ (k + 2 - (k + 2)) *
          ∏ a ∈ Finset.range (k + 2), (1 + MvPolynomial.C (a : ℤ) * X1)).coeff e11 =
        (-1 : ℤ) ^ (k + 1) * (k + 2 : ℤ) * (((k + 2) * (k + 1) / 2 : ℕ) : ℤ) := by
      rw [Nat.stirlingSecond_self, Nat.cast_one, map_one, one_mul, Nat.sub_self, pow_zero, mul_one,
        coeff_mul_e11, hpow_k2.1, hpow_k2.2.1, hpow_k2.2.2.1, hpow_k2.2.2.2,
        hprod_k2.1, hprod_k2.2.1, hprod_k2.2.2.1, hprod_k2.2.2.2]
      simp
    rw [ht1, ht2, Nat.stirlingSecond_succ_self_left, Nat.choose_two_right,
      show k + 2 - 1 = k + 1 by omega]
    have hsign1 : (-1 : ℤ) ^ (k + 2) * (-1 : ℤ) ^ k = 1 := by
      rw [← pow_add, show k + 2 + k = 2 * (k + 1) by omega, pow_mul]; simp
    have hsign2 : (-1 : ℤ) ^ (k + 2) * (-1 : ℤ) ^ (k + 1) = -1 := by
      rw [pow_succ (-1 : ℤ) (k + 1), mul_comm ((-1 : ℤ) ^ (k + 1)) (-1), mul_assoc, ← pow_add,
        show k + 1 + (k + 1) = 2 * (k + 1) by omega, pow_mul]; norm_num
    push_cast
    calc
      (-1 : ℤ) ^ (k + 2) * (↑((k + 2) * (k + 1) / 2) * ((-1) ^ k * (↑k + 1)) +
          (-1) ^ (k + 1) * (↑k + 2) * ↑((k + 2) * (k + 1) / 2))
          = ((-1 : ℤ) ^ (k + 2) * (-1 : ℤ) ^ k) * (↑((k + 2) * (k + 1) / 2) * (↑k + 1)) +
              ((-1 : ℤ) ^ (k + 2) * (-1 : ℤ) ^ (k + 1)) *
                ((↑k + 2) * ↑((k + 2) * (k + 1) / 2)) := by ring
      _ = -↑((k + 2) * (k + 1) / 2) := by rw [hsign1, hsign2]; ring

private lemma coeff_add_apply (p q : MvPolynomial (Fin 2) ℤ) (e : Fin 2 →₀ ℕ) :
    (p + q).coeff e = p.coeff e + q.coeff e := by simp [AddMonoidAlgebra.coeff_add]

private lemma strictPartSum_fPoly_low {m : ℕ} (hm : 1 ≤ m)
    (hf : ∀ l ≤ m, (fPoly l).coeff 0 = (if l = 0 then 1 else if l = 1 then -1 else 0) ∧
      (fPoly l).coeff e10 = (if l = 1 then 1 else 0) ∧ (fPoly l).coeff e01 = 0 ∧
      (fPoly l).coeff e11 = if l ≤ 1 then 0 else (l : ℤ) - 1) (r : ℕ) :
    (strictPartSum fPoly m r).coeff 0 = (if r = 0 then 1 else if r = 1 then -1 else 0) ∧
      (strictPartSum fPoly m r).coeff e10 = (if r = 1 then 1 else 0) ∧
      (strictPartSum fPoly m r).coeff e01 = 0 ∧
      (strictPartSum fPoly m r).coeff e11 =
        if 2 ≤ r ∧ r ≤ m then 1 else if r = m + 1 then -((m : ℤ) - 1) else 0 := by
  induction m generalizing r with
  | zero => omega
  | succ m ih =>
    rcases eq_or_lt_of_le hm with h1 | hm2
    · obtain rfl : m = 0 := by omega
      rcases r with _ | _ | r
      · simp [MvPolynomial.coeff_one, e_ne_zero.1.symm, e_ne_zero.2.1.symm, e_ne_zero.2.2.1.symm]
      · have h11 : strictPartSum fPoly 1 1 = fPoly 1 := by simp [strictPartSum_succ_self]
        simpa [h11] using hf 1 le_rfl
      · simp [strictPartSum_eq_zero_of_lt fPoly (by omega : 1 * 2 / 2 < r + 2)]
    · have ih_m := ih (by omega) (fun l hl ↦ hf l (by omega))
      have hfm := hf (m + 1) le_rfl
      simp only [show m + 1 ≠ 0 by omega, show m + 1 ≠ 1 by omega, ↓reduceIte,
        show ¬ m + 1 ≤ 1 by omega] at hfm
      rw [strictPartSum_succ]
      by_cases hr : m + 1 ≤ r
      · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hr h)]
        rcases eq_or_lt_of_le hr with rfl | hgt
        · obtain ⟨h0a, h10a, h01a, h11a⟩ := ih_m (m + 1)
          rw [Nat.sub_self, strictPartSum_zero_right, mul_one, coeff_add_apply, coeff_add_apply,
            coeff_add_apply, coeff_add_apply, h0a, h10a, h01a, h11a, hfm.1, hfm.2.1, hfm.2.2.1,
            hfm.2.2.2]
          refine ⟨by simp, by simp, by simp, ?_⟩
          rw [ite_eq_right_iff.mpr (by omega), ite_eq_left_iff.mpr (by omega),
            ite_eq_left_iff.mpr (by omega)]
          push_cast; ring
        · rcases eq_or_lt_of_le (by omega : m + 2 ≤ r) with rfl | hgt2
          · obtain ⟨h0a, h10a, h01a, h11a⟩ := ih_m (m + 2)
            obtain ⟨h0b, h10b, h01b, h11b⟩ := ih_m 1
            rw [show m + 2 - (m + 1) = 1 by omega, coeff_add_apply, coeff_add_apply,
              coeff_add_apply, coeff_add_apply, coeff_mul_e0, coeff_mul_e10, coeff_mul_e01,
              coeff_mul_e11, h0a, h10a, h01a, h11a, h0b, h10b, h01b, h11b, hfm.1, hfm.2.1,
              hfm.2.2.1, hfm.2.2.2]
            refine ⟨by simp, by simp, by simp, ?_⟩
            simp only [show ¬ (2 ≤ m + 2 ∧ m + 2 ≤ m) by omega, show m + 2 ≠ m + 1 by omega,
              show ¬ (2 ≤ m + 2 ∧ m + 2 ≤ m + 1) by omega, show m + 2 = m + 1 + 1 by omega,
              show (1 : ℕ) ≠ 0 by decide, ↓reduceIte]
            push_cast; ring
          · obtain ⟨h0a, h10a, h01a, h11a⟩ := ih_m r
            obtain ⟨h0b, h10b, h01b, h11b⟩ := ih_m (r - (m + 1))
            rw [coeff_add_apply, coeff_add_apply, coeff_add_apply, coeff_add_apply,
              coeff_mul_e0, coeff_mul_e10, coeff_mul_e01, coeff_mul_e11, h0a, h10a, h01a, h11a,
              h0b, h10b, h01b, h11b, hfm.1, hfm.2.1, hfm.2.2.1, hfm.2.2.2]
            simp [show r ≠ 0 by omega, show r ≠ 1 by omega, show r - (m + 1) ≠ 0 by omega,
              show r - (m + 1) ≠ 1 by omega, show ¬ (2 ≤ r ∧ r ≤ m) by omega,
              show r ≠ m + 1 by omega, show ¬ (2 ≤ r ∧ r ≤ m + 1) by omega,
              show r ≠ m + 2 by omega]
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hr), add_zero]
        obtain ⟨h0a, h10a, h01a, h11a⟩ := ih_m r
        refine ⟨h0a, h10a, h01a, ?_⟩
        rw [h11a]
        have hiff : (2 ≤ r ∧ r ≤ m + 1) ↔ (2 ≤ r ∧ r ≤ m) := by omega
        simp [hiff, show r ≠ m + 1 by omega, show r ≠ m + 2 by omega]

private lemma coeff_fPoly_low (m : ℕ) :
    (fPoly m).coeff 0 = (if m = 0 then 1 else if m = 1 then -1 else 0) ∧
      (fPoly m).coeff e10 = (if m = 1 then 1 else 0) ∧ (fPoly m).coeff e01 = 0 ∧
      (fPoly m).coeff e11 = if m ≤ 1 then 0 else (m : ℤ) - 1 := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    rcases m with _ | _ | k
    · simp [fPoly_zero, MvPolynomial.coeff_one, e_ne_zero.1.symm, e_ne_zero.2.1.symm,
        e_ne_zero.2.2.1.symm]
    · rw [fPoly_succ]
      have ht1 := coeff_tPoly_low 1
      simp [strictPartSum_zero_left, AddMonoidAlgebra.coeff_neg, ht1.1, ht1.2.1, ht1.2.2.1,
        ht1.2.2.2]
    · have h0 : (fPoly (k + 2)).coeff 0 = 0 := by
        rw [show (0 : Fin 2 →₀ ℕ) = Finsupp.single 1 0 by simp, ← coeff_eval₂_single _ 1,
          eval_vec_zero_X,
          eval_fPoly_of_tPoly_eq_pow _ 1 (fun n ↦ by simpa using eval₂_tPoly_zero_X n) (k + 2)]
        simp
      have he10 : (fPoly (k + 2)).coeff e10 = 0 := by
        rw [e10, ← coeff_eval₂_single _ 0, eval_vec_X_zero,
          eval_fPoly_of_tPoly_eq_pow _ (1 - Polynomial.X) eval₂_tPoly_X_zero (k + 2)]; simp
      have he01 : (fPoly (k + 2)).coeff e01 = 0 := by
        rw [e01, ← coeff_eval₂_single _ 1, eval_vec_zero_X,
          eval_fPoly_of_tPoly_eq_pow _ 1 (fun n ↦ by simpa using eval₂_tPoly_zero_X n) (k + 2)]
        simp
      refine ⟨by simp [h0], by simp [he10], he01, ?_⟩
      rw [fPoly_succ, MvPolynomial.coeff_sub, MvPolynomial.coeff_neg, MvPolynomial.coeff_sum,
        (coeff_tPoly_low (k + 2)).2.2.2, ite_eq_right_iff.mpr (by omega)]
      rcases k with _ | k'
      · simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
        have hs12 : strictPartSum fPoly 1 2 = 0 :=
          strictPartSum_eq_zero_of_lt fPoly (by decide : 1 * 2 / 2 < 2)
        have hs11 : strictPartSum fPoly 1 1 = fPoly 1 := by simp [strictPartSum_succ_self]
        have hf1 := ih 1 (by omega); have ht1 := coeff_tPoly_low 1
        rw [show 1 + 1 - 0 = 2 by rfl, show 1 + 1 - 1 = 1 by rfl, hs12, hs11, mul_zero,
          AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply, zero_add, coeff_mul_e11, ht1.1,
          ht1.2.1, ht1.2.2.1, ht1.2.2.2, hf1.1, hf1.2.1, hf1.2.2.1, hf1.2.2.2]
        norm_num
      · have hs_low := strictPartSum_fPoly_low (m := k' + 2) (by omega) (fun l hl ↦ ih l (by omega))
        rw [Finset.sum_range_succ, Finset.sum_range_succ']
        have h_last :
            (tPoly (k' + 2) * strictPartSum fPoly (k' + 2) (k' + 3 - (k' + 2))).coeff e11 =
              (((k' + 2) * (k' + 1) / 2 : ℕ) : ℤ) := by
          have htk := coeff_tPoly_low (k' + 2); have hs1 := hs_low 1
          rw [show k' + 3 - (k' + 2) = 1 by omega, coeff_mul_e11, htk.1, htk.2.1, htk.2.2.1,
            htk.2.2.2, hs1.1, hs1.2.1, hs1.2.2.1, hs1.2.2.2]
          simp
        have h_zero : (tPoly 0 * strictPartSum fPoly (k' + 2) (k' + 3 - 0)).coeff e11 =
            -((k' : ℤ) + 1) := by
          have ht0 := coeff_tPoly_low 0; have hs0 := hs_low (k' + 3)
          rw [Nat.sub_zero, coeff_mul_e11, ht0.1, ht0.2.1, ht0.2.2.1, ht0.2.2.2,
            hs0.1, hs0.2.1, hs0.2.2.1, hs0.2.2.2]
          rw [ite_eq_right_iff.mpr (by omega), ite_eq_left_iff.mpr (by omega)]
          simp only [show k' + 3 ≠ 0 by omega, show k' + 3 ≠ 1 by omega, ↓reduceIte]
          push_cast; ring
        have h_mid : ∑ n ∈ Finset.range (k' + 1),
            (tPoly (n + 1) * strictPartSum fPoly (k' + 2) (k' + 3 - (n + 1))).coeff e11 =
            (k' : ℤ) + 1 := by
          have hterm : ∀ n ∈ Finset.range (k' + 1),
              (tPoly (n + 1) * strictPartSum fPoly (k' + 2) (k' + 3 - (n + 1))).coeff e11 = 1 := by
            intro n hn
            have hnk := Finset.mem_range.mp hn
            have htn := coeff_tPoly_low (n + 1); have hsn := hs_low (k' + 3 - (n + 1))
            rw [coeff_mul_e11, htn.1, htn.2.1, htn.2.2.1, htn.2.2.2, hsn.1, hsn.2.1, hsn.2.2.1,
              hsn.2.2.2]
            simp only [show k' + 3 - (n + 1) ≠ 0 by omega, show k' + 3 - (n + 1) ≠ 1 by omega,
              show 2 ≤ k' + 3 - (n + 1) ∧ k' + 3 - (n + 1) ≤ k' + 2 by omega, ↓reduceIte,
              and_self]
            ring
          rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
            mul_one]
          push_cast; ring
        rw [h_last, h_zero, h_mid]
        have hdiff : (((k' + 3) * (k' + 2) / 2 : ℕ) : ℤ) - (((k' + 2) * (k' + 1) / 2 : ℕ) : ℤ) =
            (k' : ℤ) + 2 := by
          rw [Nat.mul_comm (k' + 3) (k' + 2),
            show (k' + 2) * (k' + 3) = (k' + 2) * (k' + 1) + 2 * (k' + 2) by ring,
            Nat.add_mul_div_left _ _ (by decide), Nat.mul_comm (k' + 2) (k' + 1)]
          push_cast; ring
        have hnat_eq : (k' + 1 + 2) * (k' + 1 + 2 - 1) / 2 = (k' + 3) * (k' + 2) / 2 := by rfl
        have hcast : ((k' + 1 + 2 : ℕ) : ℤ) = (k' : ℤ) + 3 := by push_cast; ring
        rw [hnat_eq, hcast]
        linarith

/-- Bivariate polynomiality of `(1 - α) * fCoeff α γ 1` (`m = 0` case). -/
theorem fCoeff_one_eq_mvPolynomial {α γ : ℝ} (hα : α ≠ 1) (hγ : γ ≠ 0) :
    (1 - α) * fCoeff α γ 1 =
      MvPolynomial.eval ![α, γ] (MvPolynomial.map (Int.castRingHom ℝ) (MvPolynomial.X 0)) ∧
        (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℤ).degreeOf 0 = 1 ∧
        (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℤ).degreeOf 1 = 0 := by
  refine ⟨?_, MvPolynomial.degreeOf_X_self 0, MvPolynomial.degreeOf_X_of_ne (by decide)⟩
  rw [MvPolynomial.eval_map, fCoeff_succ_eq_tCoeff]
  simp [tCoeff_one hα hγ]

/-- Bivariate polynomiality and exact degrees (`degreeOf 0 = m`, `degreeOf 1 = m - 1`) of
`(1 - α) ^ (m + 1) * γ ^ m * fCoeff α γ (m + 1)` for every `m ≥ 1`. -/
theorem exists_mvPolynomial_fCoeff_succ {m : ℕ} (hm : 1 ≤ m) :
    ∃ P : MvPolynomial (Fin 2) ℤ,
      P.degreeOf 0 = m ∧
      P.degreeOf 1 = m - 1 ∧
      P.coeff (Finsupp.single 0 m + Finsupp.single 1 (m - 1)) = (-1 : ℤ) ^ m * (m : ℤ) ∧
      ∀ {α γ : ℝ}, α ≠ 1 → γ ≠ 0 →
        (1 - α) ^ (m + 1) * γ ^ m * fCoeff α γ (m + 1) =
          MvPolynomial.eval ![α, γ] (P.map (Int.castRingHom ℝ)) := by
  let P : MvPolynomial (Fin 2) ℤ :=
    ∑ e ∈ (fPoly (m + 1)).support,
      MvPolynomial.C ((fPoly (m + 1)).coeff e) * (1 - X0) ^ (m + 1 - e 0) * X1 ^ (m - e 1)
  let emax : Fin 2 →₀ ℕ := Finsupp.single 0 m + Finsupp.single 1 (m - 1)
  have h1mX0_deg0 : (1 - X0).degreeOf 0 ≤ 1 :=
    (MvPolynomial.degreeOf_sub_le _ _ _).trans (by simp [X0])
  have h1mX0_deg1 : (1 - X0).degreeOf 1 = 0 :=
    Nat.eq_zero_of_le_zero ((MvPolynomial.degreeOf_sub_le _ _ _).trans
      (by simp [X0, MvPolynomial.degreeOf_X_of_ne]))
  have hterm_deg0 : ∀ e ∈ (fPoly (m + 1)).support,
      (MvPolynomial.C ((fPoly (m + 1)).coeff e) * (1 - X0) ^ (m + 1 - e 0) *
        X1 ^ (m - e 1)).degreeOf 0 ≤ m + 1 - e 0 := fun e _ ↦
    (MvPolynomial.degreeOf_mul_le _ _ _).trans (by
      rw [X1, MvPolynomial.degreeOf_X_pow_of_ne (m - e 1) (by decide), add_zero]
      refine (MvPolynomial.degreeOf_mul_le _ _ _).trans ?_
      rw [MvPolynomial.degreeOf_C, zero_add]
      exact (MvPolynomial.degreeOf_pow_le _ _ _).trans
        ((Nat.mul_le_mul_left _ h1mX0_deg0).trans_eq (mul_one _)))
  have hterm_deg1 : ∀ e ∈ (fPoly (m + 1)).support,
      (MvPolynomial.C ((fPoly (m + 1)).coeff e) * (1 - X0) ^ (m + 1 - e 0) *
        X1 ^ (m - e 1)).degreeOf 1 ≤ m - e 1 := fun e _ ↦
    (MvPolynomial.degreeOf_mul_le _ _ _).trans (by
      rw [X1, MvPolynomial.degreeOf_X_self_pow]
      have hleft : (MvPolynomial.C ((fPoly (m + 1)).coeff e) *
          (1 - X0) ^ (m + 1 - e 0)).degreeOf 1 = 0 :=
        Nat.eq_zero_of_le_zero ((MvPolynomial.degreeOf_C_mul_le _ _ _).trans
          ((MvPolynomial.degreeOf_pow_le _ _ _).trans (by simp [h1mX0_deg1])))
      rw [hleft, zero_add])
  have hdeg0_le : P.degreeOf 0 ≤ m := (MvPolynomial.degreeOf_sum_le _ _ _).trans
    (Finset.sup_le fun e he ↦
      (hterm_deg0 e he).trans (by have := (fPoly_support_bounds hm he).1; omega))
  have hdeg1_le : P.degreeOf 1 ≤ m - 1 := (MvPolynomial.degreeOf_sum_le _ _ _).trans
    (Finset.sup_le fun e he ↦
      (hterm_deg1 e he).trans (by have := (fPoly_support_bounds hm he).2.2.1; omega))
  have hcoeff_max : P.coeff emax = (-1 : ℤ) ^ m * (m : ℤ) := by
    dsimp [P]; rw [MvPolynomial.coeff_sum]
    have he11_mem : e11 ∈ (fPoly (m + 1)).support := by
      rw [MvPolynomial.mem_support_iff, (coeff_fPoly_low (m + 1)).2.2.2,
        ite_eq_right_iff.mpr (by omega)]
      push_cast; omega
    rw [← Finset.add_sum_erase _ _ he11_mem]
    have hrest : ∑ e ∈ (fPoly (m + 1)).support.erase e11,
        (MvPolynomial.C ((fPoly (m + 1)).coeff e) * (1 - X0) ^ (m + 1 - e 0) *
          X1 ^ (m - e 1)).coeff emax = 0 := by
      refine Finset.sum_eq_zero fun e he ↦ MvPolynomial.notMem_support_iff.mp ?_
      have hne := Finset.ne_of_mem_erase he; have hmem := Finset.mem_of_mem_erase he
      obtain ⟨he01, _, he11, _⟩ := fPoly_support_bounds hm hmem
      by_cases he0_eq : e 0 = 1
      · have he1_ne : e 1 ≠ 1 := fun h1 ↦ hne (by ext i; fin_cases i <;> simp [e11, he0_eq, h1])
        exact MvPolynomial.notMem_support_of_degreeOf_lt 1
          ((hterm_deg1 e hmem).trans_lt (by simp [emax]; omega))
      · exact MvPolynomial.notMem_support_of_degreeOf_lt 0
          ((hterm_deg0 e hmem).trans_lt (by simp [emax]; omega))
    rw [hrest, add_zero]
    have he11_0 : e11 0 = 1 := by simp [e11]
    have he11_1 : e11 1 = 1 := by simp [e11]
    have hce11 : (fPoly (m + 1)).coeff e11 = (m : ℤ) := by
      rw [(coeff_fPoly_low (m + 1)).2.2.2, ite_eq_right_iff.mpr (by omega)]; push_cast; ring
    rw [he11_0, he11_1, Nat.add_sub_cancel, hce11, mul_assoc, MvPolynomial.coeff_C_mul]
    have hpow_coeff : ((1 - X0) ^ m * X1 ^ (m - 1)).coeff emax = (-1 : ℤ) ^ m := by
      have hle_sub : Finsupp.single 1 (m - 1) ≤ emax := fun i ↦ by fin_cases i <;> simp [emax]
      rw [mul_comm, X1, MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_monomial_mul',
        ite_eq_left_iff.mpr (fun h ↦ absurd hle_sub h)]
      have hsub : emax - Finsupp.single 1 (m - 1) = Finsupp.single 0 m := by
        ext i; fin_cases i <;> simp [emax]
      rw [one_mul, hsub, ← coeff_eval₂_single _ 0]
      have hev : MvPolynomial.eval₂Hom (Polynomial.C : ℤ →+* Polynomial ℤ)
          (fun i : Fin 2 ↦ if i = 0 then Polynomial.X else 0) ((1 - X0) ^ m) =
          (1 - Polynomial.X) ^ m := by simp [X0, map_pow, map_sub]
      rw [hev, (coeff_one_sub_X_pow m).2.2]
    rw [hpow_coeff]; ring
  have hne_max : emax ∈ P.support := by
    rw [MvPolynomial.mem_support_iff, hcoeff_max]
    exact mul_ne_zero (pow_ne_zero m (by decide)) (Nat.cast_ne_zero.mpr (by omega))
  refine ⟨P,
    le_antisymm hdeg0_le
      ((MvPolynomial.le_degreeOf_of_mem_support 0 hne_max).trans_eq' (by simp [emax])),
    le_antisymm hdeg1_le
      ((MvPolynomial.le_degreeOf_of_mem_support 1 hne_max).trans_eq' (by simp [emax])),
    hcoeff_max, fun {α γ} hα hγ ↦ ?_⟩
  have h1α : 1 - α ≠ 0 := sub_ne_zero.mpr hα.symm
  rw [← eval_fPoly hα hγ (m + 1), MvPolynomial.eval_map, MvPolynomial.eval_map,
    ← MvPolynomial.coe_eval₂Hom, ← MvPolynomial.coe_eval₂Hom]
  conv_lhs => rw [MvPolynomial.as_sum (fPoly (m + 1)), map_sum, Finset.mul_sum]
  dsimp only [P]; rw [map_sum]
  refine Finset.sum_congr rfl fun e he ↦ ?_
  obtain ⟨_, he0ub, _, he1ub⟩ := fPoly_support_bounds hm he
  simp only [X0, X1, MvPolynomial.eval₂Hom_monomial, map_mul, MvPolynomial.eval₂Hom_C, map_pow,
    map_sub, map_one, MvPolynomial.eval₂Hom_X', Matrix.cons_val_zero, Matrix.cons_val_one,
    Finsupp.prod]
  have hprod : ∏ x ∈ e.support, (![(1 - α)⁻¹, γ⁻¹] x) ^ e x = ((1 - α)⁻¹) ^ e 0 * (γ⁻¹) ^ e 1 := by
    have hs := Finset.prod_subset (Finset.subset_univ e.support)
      (f := fun x : Fin 2 ↦ (![(1 - α)⁻¹, γ⁻¹] x) ^ e x)
      fun x _ hx ↦ by rw [Finsupp.notMem_support_iff.mp hx, pow_zero]
    rw [hs, Fin.prod_univ_two]; simp
  rw [hprod]
  have hp0 : (1 - α) ^ (m + 1) * ((1 - α)⁻¹) ^ e 0 = (1 - α) ^ (m + 1 - e 0) := by
    rw [inv_pow, ← div_eq_mul_inv, pow_sub₀ _ h1α he0ub, div_eq_mul_inv]
  have hp1 : γ ^ m * (γ⁻¹) ^ e 1 = γ ^ (m - e 1) := by
    rw [inv_pow, ← div_eq_mul_inv, pow_sub₀ _ hγ he1ub, div_eq_mul_inv]
  calc
    (1 - α) ^ (m + 1) * γ ^ m *
          (((fPoly (m + 1)).coeff e : ℝ) * (((1 - α)⁻¹) ^ e 0 * (γ⁻¹) ^ e 1))
        = ((fPoly (m + 1)).coeff e : ℝ) * ((1 - α) ^ (m + 1) * ((1 - α)⁻¹) ^ e 0) *
            (γ ^ m * (γ⁻¹) ^ e 1) := by ring
    _ = ((fPoly (m + 1)).coeff e : ℝ) * (1 - α) ^ (m + 1 - e 0) * γ ^ (m - e 1) := by
        rw [hp0, hp1]

/-! ### Explicit low-order `fCoeff` formulas (`f1`–`f6`) and concrete witness -/

private lemma strictPartSum_eval_le_five (f : ℕ → ℝ) :
    strictPartSum f 1 1 = f 1 ∧
      strictPartSum f 2 1 = f 1 ∧ strictPartSum f 2 2 = f 2 ∧ strictPartSum f 2 3 = f 1 * f 2 ∧
      strictPartSum f 3 1 = f 1 ∧ strictPartSum f 3 2 = f 2 ∧
      strictPartSum f 3 3 = f 1 * f 2 + f 3 ∧ strictPartSum f 3 4 = f 3 * f 1 ∧
      strictPartSum f 4 1 = f 1 ∧ strictPartSum f 4 2 = f 2 ∧
      strictPartSum f 4 3 = f 1 * f 2 + f 3 ∧ strictPartSum f 4 4 = f 3 * f 1 + f 4 ∧
      strictPartSum f 4 5 = f 4 * f 1 + f 3 * f 2 ∧ strictPartSum f 5 1 = f 1 ∧
      strictPartSum f 5 2 = f 2 ∧ strictPartSum f 5 3 = f 1 * f 2 + f 3 ∧
      strictPartSum f 5 4 = f 3 * f 1 + f 4 ∧ strictPartSum f 5 5 = f 4 * f 1 + f 3 * f 2 + f 5 ∧
      strictPartSum f 5 6 = f 5 * f 1 + f 4 * f 2 + f 3 * f 1 * f 2 := by
  have h11 : strictPartSum f 1 1 = f 1 := by simp [strictPartSum_succ_self]
  have h21 : strictPartSum f 2 1 = f 1 := by rw [strictPartSum_succ_of_le f (by omega), h11]
  have h22 : strictPartSum f 2 2 = f 2 := by
    rw [strictPartSum_succ_self,
      strictPartSum_eq_zero_of_lt f (by decide : 1 * 2 / 2 < 2), zero_add]
  have h23 : strictPartSum f 2 3 = f 1 * f 2 := by
    rw [strictPartSum_succ_of_succ_le f (by omega),
      strictPartSum_eq_zero_of_lt f (by decide : 1 * 2 / 2 < 3), zero_add, h11]; ring
  have h31 : strictPartSum f 3 1 = f 1 := by rw [strictPartSum_succ_of_le f (by omega), h21]
  have h32 : strictPartSum f 3 2 = f 2 := by rw [strictPartSum_succ_of_le f (by omega), h22]
  have h33 : strictPartSum f 3 3 = f 1 * f 2 + f 3 := by rw [strictPartSum_succ_self, h23]
  have h34 : strictPartSum f 3 4 = f 3 * f 1 := by
    rw [strictPartSum_succ_of_succ_le f (by omega),
      strictPartSum_eq_zero_of_lt f (by decide : 2 * 3 / 2 < 4), zero_add, h21]
  have h41 : strictPartSum f 4 1 = f 1 := by rw [strictPartSum_succ_of_le f (by omega), h31]
  have h42 : strictPartSum f 4 2 = f 2 := by rw [strictPartSum_succ_of_le f (by omega), h32]
  have h43 : strictPartSum f 4 3 = f 1 * f 2 + f 3 := by
    rw [strictPartSum_succ_of_le f (by omega), h33]
  have h44 : strictPartSum f 4 4 = f 3 * f 1 + f 4 := by rw [strictPartSum_succ_self, h34]
  have h45 : strictPartSum f 4 5 = f 4 * f 1 + f 3 * f 2 := by
    rw [strictPartSum_succ_of_succ_le f (by omega), strictPartSum_succ_of_succ_le f (by omega),
      strictPartSum_eq_zero_of_lt f (by decide : 2 * 3 / 2 < 5), zero_add, h22, h31]; ring
  have h51 : strictPartSum f 5 1 = f 1 := by rw [strictPartSum_succ_of_le f (by omega), h41]
  have h52 : strictPartSum f 5 2 = f 2 := by rw [strictPartSum_succ_of_le f (by omega), h42]
  have h53 : strictPartSum f 5 3 = f 1 * f 2 + f 3 := by
    rw [strictPartSum_succ_of_le f (by omega), h43]
  have h54 : strictPartSum f 5 4 = f 3 * f 1 + f 4 := by
    rw [strictPartSum_succ_of_le f (by omega), h44]
  have h55 : strictPartSum f 5 5 = f 4 * f 1 + f 3 * f 2 + f 5 := by
    rw [strictPartSum_succ_self, h45]
  have h56 : strictPartSum f 5 6 = f 5 * f 1 + f 4 * f 2 + f 3 * f 1 * f 2 := by
    rw [strictPartSum_succ_of_succ_le f (by omega), strictPartSum_succ_of_succ_le f (by omega),
      strictPartSum_succ_of_succ_le f (by omega),
      strictPartSum_eq_zero_of_lt f (by decide : 2 * 3 / 2 < 6), zero_add, h23, h32, h41]; ring
  exact ⟨h11, h21, h22, h23, h31, h32, h33, h34, h41, h42, h43, h44, h45,
    h51, h52, h53, h54, h55, h56⟩

private lemma div_eq_of_mul_left_ne {a b c : ℝ} (ha : a ≠ 0) (h : a * b = c) : b = c / a :=
  (eq_div_iff_mul_eq ha).mpr (by rw [mul_comm, h])

/-- Explicit formula for `fCoeff α γ 1` when `α ≠ 1` and `γ ≠ 0`. -/
theorem fCoeff_one {α γ : ℝ} (hα : α ≠ 1) (hγ : γ ≠ 0) : (1 - α) * fCoeff α γ 1 = α := by
  rw [fCoeff_succ_eq_tCoeff]; simp; linarith [tCoeff_one hα hγ]

/-- Explicit formula for `fCoeff α γ 2` when `α ≠ 1` and `γ ≠ 0`. -/
theorem fCoeff_two {α γ : ℝ} (hα : α ≠ 1) (hγ : γ ≠ 0) : (1 - α) ^ 2 * γ * fCoeff α γ 2 = -α := by
  have h1α : 1 - α ≠ 0 := sub_ne_zero.mpr hα.symm
  have hf := fCoeff_succ_eq_tCoeff α γ 1
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, tCoeff_zero, Nat.sub_zero,
    strictPartSum_eq_zero_of_lt _ (by decide : 1 * 2 / 2 < 2), (strictPartSum_eval_le_five _).1,
    mul_zero] at hf
  rw [hf, div_eq_of_mul_left_ne h1α (fCoeff_one hα hγ),
    div_eq_of_mul_left_ne h1α (tCoeff_one hα hγ),
    div_eq_of_mul_left_ne (mul_ne_zero (pow_ne_zero 2 h1α) hγ) (tCoeff_two hα hγ)]
  field_simp; ring

/-- Explicit formula for `fCoeff α γ 3` when `α ≠ 1` and `γ ≠ 0`. -/
theorem fCoeff_three {α γ : ℝ} (hα : α ≠ 1) (hγ : γ ≠ 0) :
    (1 - α) ^ 3 * γ ^ 2 * fCoeff α γ 3 = α * (α * (2 * γ + 1) + 1) := by
  have h1α : 1 - α ≠ 0 := sub_ne_zero.mpr hα.symm
  have hs := strictPartSum_eval_le_five (fCoeff α γ)
  have hf := fCoeff_succ_eq_tCoeff α γ 2
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, tCoeff_zero, one_mul] at hf
  rw [show 2 + 1 - 0 = 3 by rfl, show 2 + 1 - 1 = 2 by rfl, show 2 + 1 - 2 = 1 by rfl,
    hs.2.2.2.1, hs.2.2.1, hs.2.1] at hf
  rw [hf, div_eq_of_mul_left_ne h1α (fCoeff_one hα hγ),
    div_eq_of_mul_left_ne (mul_ne_zero (pow_ne_zero 2 h1α) hγ) (fCoeff_two hα hγ),
    div_eq_of_mul_left_ne h1α (tCoeff_one hα hγ),
    div_eq_of_mul_left_ne (mul_ne_zero (pow_ne_zero 2 h1α) hγ) (tCoeff_two hα hγ),
    div_eq_of_mul_left_ne (mul_ne_zero (pow_ne_zero 3 h1α) (pow_ne_zero 2 hγ)) (tCoeff_three hα hγ)]
  field_simp; ring

/-- Explicit formula for `fCoeff α γ 4` when `α ≠ 1` and `γ ≠ 0`. -/
theorem fCoeff_four {α γ : ℝ} (hα : α ≠ 1) (hγ : γ ≠ 0) :
    (1 - α) ^ 4 * γ ^ 3 * fCoeff α γ 4 =
      -α * (α ^ 2 * (3 * γ ^ 2 + 3 * γ + 1) + α * (5 * γ + 4) + 1) := by
  have h1α : 1 - α ≠ 0 := sub_ne_zero.mpr hα.symm
  have hs := strictPartSum_eval_le_five (fCoeff α γ)
  have hf := fCoeff_succ_eq_tCoeff α γ 3
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, tCoeff_zero, one_mul] at hf
  rw [show 3 + 1 - 0 = 4 by rfl, show 3 + 1 - 1 = 3 by rfl, show 3 + 1 - 2 = 2 by rfl,
    show 3 + 1 - 3 = 1 by rfl, hs.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.1,
    hs.2.2.2.2.2.1, hs.2.2.2.2.1] at hf
  rw [hf, div_eq_of_mul_left_ne h1α (fCoeff_one hα hγ),
    div_eq_of_mul_left_ne (mul_ne_zero (pow_ne_zero 2 h1α) hγ) (fCoeff_two hα hγ),
    div_eq_of_mul_left_ne (mul_ne_zero (pow_ne_zero 3 h1α) (pow_ne_zero 2 hγ)) (fCoeff_three hα hγ),
    div_eq_of_mul_left_ne h1α (tCoeff_one hα hγ),
    div_eq_of_mul_left_ne (mul_ne_zero (pow_ne_zero 2 h1α) hγ) (tCoeff_two hα hγ),
    div_eq_of_mul_left_ne (mul_ne_zero (pow_ne_zero 3 h1α) (pow_ne_zero 2 hγ)) (tCoeff_three hα hγ),
    div_eq_of_mul_left_ne (mul_ne_zero (pow_ne_zero 4 h1α) (pow_ne_zero 3 hγ)) (tCoeff_four hα hγ)]
  field_simp; ring

/-- Explicit formula for `fCoeff α γ 5` when `α ≠ 1` and `γ ≠ 0`. -/
theorem fCoeff_five {α γ : ℝ} (hα : α ≠ 1) (hγ : γ ≠ 0) :
    (1 - α) ^ 5 * γ ^ 4 * fCoeff α γ 5 =
      α * (α ^ 3 * (4 * γ ^ 3 + 6 * γ ^ 2 + 4 * γ + 1) +
        α ^ 2 * (16 * γ ^ 2 + 25 * γ + 11) + α * (13 * γ + 11) + 1) := by
  have h1α : 1 - α ≠ 0 := sub_ne_zero.mpr hα.symm
  have hs := strictPartSum_eval_le_five (fCoeff α γ)
  have hf := fCoeff_succ_eq_tCoeff α γ 4
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, tCoeff_zero, one_mul] at hf
  rw [show 4 + 1 - 0 = 5 by rfl, show 4 + 1 - 1 = 4 by rfl, show 4 + 1 - 2 = 3 by rfl,
    show 4 + 1 - 3 = 2 by rfl, show 4 + 1 - 4 = 1 by rfl,
    hs.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.1,
    hs.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.1] at hf
  rw [hf, div_eq_of_mul_left_ne h1α (fCoeff_one hα hγ),
    div_eq_of_mul_left_ne (mul_ne_zero (pow_ne_zero 2 h1α) hγ) (fCoeff_two hα hγ),
    div_eq_of_mul_left_ne (mul_ne_zero (pow_ne_zero 3 h1α) (pow_ne_zero 2 hγ)) (fCoeff_three hα hγ),
    div_eq_of_mul_left_ne (mul_ne_zero (pow_ne_zero 4 h1α) (pow_ne_zero 3 hγ)) (fCoeff_four hα hγ),
    div_eq_of_mul_left_ne h1α (tCoeff_one hα hγ),
    div_eq_of_mul_left_ne (mul_ne_zero (pow_ne_zero 2 h1α) hγ) (tCoeff_two hα hγ),
    div_eq_of_mul_left_ne (mul_ne_zero (pow_ne_zero 3 h1α) (pow_ne_zero 2 hγ)) (tCoeff_three hα hγ),
    div_eq_of_mul_left_ne (mul_ne_zero (pow_ne_zero 4 h1α) (pow_ne_zero 3 hγ)) (tCoeff_four hα hγ),
    div_eq_of_mul_left_ne (mul_ne_zero (pow_ne_zero 5 h1α) (pow_ne_zero 4 hγ)) (tCoeff_five hα hγ)]
  field_simp; ring

/-- Explicit formula for `fCoeff α γ 6` when `α ≠ 1` and `γ ≠ 0`. -/
theorem fCoeff_six {α γ : ℝ} (hα : α ≠ 1) (hγ : γ ≠ 0) :
    (1 - α) ^ 6 * γ ^ 5 * fCoeff α γ 6 =
      -α * (α ^ 4 * (5 * γ ^ 4 + 10 * γ ^ 3 + 10 * γ ^ 2 + 5 * γ + 1) +
        α ^ 3 * (33 * γ ^ 3 + 83 * γ ^ 2 + 78 * γ + 26) +
        α ^ 2 * (65 * γ ^ 2 + 129 * γ + 66) + 2 * α * (14 * γ + 13) + 1) := by
  have h1α : 1 - α ≠ 0 := sub_ne_zero.mpr hα.symm
  have hs := strictPartSum_eval_le_five (fCoeff α γ)
  have hf := fCoeff_succ_eq_tCoeff α γ 5
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, tCoeff_zero, one_mul] at hf
  rw [show 5 + 1 - 0 = 6 by rfl, show 5 + 1 - 1 = 5 by rfl, show 5 + 1 - 2 = 4 by rfl,
    show 5 + 1 - 3 = 3 by rfl, show 5 + 1 - 4 = 2 by rfl, show 5 + 1 - 5 = 1 by rfl,
    hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.1] at hf
  rw [hf, div_eq_of_mul_left_ne h1α (fCoeff_one hα hγ),
    div_eq_of_mul_left_ne (mul_ne_zero (pow_ne_zero 2 h1α) hγ) (fCoeff_two hα hγ),
    div_eq_of_mul_left_ne (mul_ne_zero (pow_ne_zero 3 h1α) (pow_ne_zero 2 hγ)) (fCoeff_three hα hγ),
    div_eq_of_mul_left_ne (mul_ne_zero (pow_ne_zero 4 h1α) (pow_ne_zero 3 hγ)) (fCoeff_four hα hγ),
    div_eq_of_mul_left_ne (mul_ne_zero (pow_ne_zero 5 h1α) (pow_ne_zero 4 hγ)) (fCoeff_five hα hγ),
    div_eq_of_mul_left_ne h1α (tCoeff_one hα hγ),
    div_eq_of_mul_left_ne (mul_ne_zero (pow_ne_zero 2 h1α) hγ) (tCoeff_two hα hγ),
    div_eq_of_mul_left_ne (mul_ne_zero (pow_ne_zero 3 h1α) (pow_ne_zero 2 hγ)) (tCoeff_three hα hγ),
    div_eq_of_mul_left_ne (mul_ne_zero (pow_ne_zero 4 h1α) (pow_ne_zero 3 hγ)) (tCoeff_four hα hγ),
    div_eq_of_mul_left_ne (mul_ne_zero (pow_ne_zero 5 h1α) (pow_ne_zero 4 hγ)) (tCoeff_five hα hγ),
    div_eq_of_mul_left_ne (mul_ne_zero (pow_ne_zero 6 h1α) (pow_ne_zero 5 hγ)) (tCoeff_six hα hγ)]
  field_simp; ring

/-- Concrete intended-domain witness at `α = 1 / 2`, `γ = 1 / 2`: confirms positivity, strict
monotonicity, upper bound, sign-alternating `tCoeff`, non-trivial `fCoeff` values, and the large-$j$
Padé product expansion on a non-degenerate parameter pair in `(0, 1) × (0, ∞)`. -/
theorem alphaSun_witness_half_half :
    0 < (1 / 2 : ℝ) ∧ (1 / 2 : ℝ) < 1 ∧ 0 < (1 / 2 : ℝ) ∧
      1 < hypergeomFactor (1 / 2) (1 / 2) 1 ∧
      hypergeomFactor (1 / 2) (1 / 2) 1 < (1 - (1 / 2 : ℝ)) ^ (-(1 / 2 : ℝ)) ∧
      tCoeff (1 / 2) (1 / 2) 1 = -1 ∧ tCoeff (1 / 2) (1 / 2) 2 = 5 ∧
      fCoeff (1 / 2) (1 / 2) 1 = 1 ∧ fCoeff (1 / 2) (1 / 2) 2 = -4 ∧
      fCoeff (1 / 2) (1 / 2) 3 = 32 ∧
      ∀ m : ℕ, (fun j : ℕ ↦ (1 - (1 / 2 : ℝ)) ^ (1 / 2 : ℝ) *
          (∏ k ∈ Finset.Icc 1 m, (1 + fCoeff (1 / 2) (1 / 2) k / (j : ℝ) ^ k)) *
          hypergeomFactor (1 / 2) (1 / 2) j - 1) =O[atTop] (fun j : ℕ ↦ (j : ℝ)⁻¹ ^ (m + 1)) := by
  have hα0 : (0 : ℝ) < 1 / 2 := by norm_num
  have hα1 : (1 / 2 : ℝ) < 1 := by norm_num
  have hγ : (0 : ℝ) < 1 / 2 := by norm_num
  have hne1 : (1 / 2 : ℝ) ≠ 1 := by norm_num
  have hne0 : (1 / 2 : ℝ) ≠ 0 := by norm_num
  refine ⟨hα0, hα1, hγ, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    isBigO_prod_one_add_fCoeff_mul_hypergeomFactor_sub_one hα0.le hα1 hγ⟩
  · simpa using strictMono_hypergeomFactor hα0 hα1 hγ Nat.zero_lt_one
  · exact hypergeomFactor_lt_one_sub_rpow_neg hα0 hα1 hγ 1
  · linarith [tCoeff_one hne1 hne0]
  · linarith [tCoeff_two hne1 hne0]
  · linarith [fCoeff_one hne1 hne0]
  · linarith [fCoeff_two hne1 hne0]
  · linarith [fCoeff_three hne1 hne0]

end Papers.arxiv_2306_10655
