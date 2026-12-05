module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Caelan Atamanchuk, Luc Devroye, Massimo
   Vicenzo, "An Algorithm to Recover Shredded Random Matrices", arXiv:2310.16715,
   https://arxiv.org/abs/2310.16715, DOI: https://doi.org/10.1137/23m1615784. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Stirling
public import Mathlib.Probability.Distributions.Binomial
public import Papers.arxiv_2310_16715.RandomMatrixMeasure

import PaperLib.Probability.Concentration.MultiplicativeChernoff

/-!
# Binomial Point-Mass Bounds and Chernoff Bucket Lower-Tail Inequality

Quantitative non-asymptotic bounds for binomial distributions used in the analysis of the
shredded random matrix reconstruction algorithm of Atamanchuk, Devroye, and Vicenzo
(*"An Algorithm to Recover Shredded Random Matrices"*, `arXiv:2310.16715`):

* **Binomial point-mass helper and Stirling upper bound**: `binomialPMF n p k` agrees with
  `Bin(n, p).real {k}`, together with `n! ≤ exp 1 * √(2 * π * n) * (n / exp 1)^n` for `n ≥ 1`.
* **Central binomial PMF lower bound and multiplicative Chernoff tail**: for `p ≤ 1 / 2`,
  `16 ≤ n * p`, and `0 ≤ i ≤ ⌊√(n * p)⌋₊`,
  `binomialPMF n p (⌊n * p⌋₊ + i) ≥ 2 * chernoffGamma / √(n * p)`, yielding the Chernoff
  lower-tail bound for both abstract `Bin(n, Bin(n, p).real {⌊n * p⌋₊ + i})` laws and the
  random bucket cardinality `(colWeightBucket (colVec M) (⌊n * p⌋₊ + i)).card`.
* **Lower-side binomial PMF and lower-tail constant**: uniform lower bound `binomialLowerTailConst`
  on `Bin(n, p).real {k | k < ⌊n * p⌋₊}` whenever `p ≤ 1 / 2` and `16 ≤ n * p`.

## Main declarations

* `Papers.arxiv_2310_16715.binomialPMF`, `Papers.arxiv_2310_16715.binomialPMF_def`,
  `Papers.arxiv_2310_16715.binomial_real_singleton_eq_binomialPMF`,
  `Papers.arxiv_2310_16715.binomialPMF_nonneg`, `Papers.arxiv_2310_16715.binomialPMF_le_one`,
  `Papers.arxiv_2310_16715.binomial_real_finset_eq_sum`,
  `Papers.arxiv_2310_16715.factorial_le_stirling`.
* `Papers.arxiv_2310_16715.chernoffGamma`, `Papers.arxiv_2310_16715.chernoffGamma_def`,
  `Papers.arxiv_2310_16715.chernoffGamma_pos`,
  `Papers.arxiv_2310_16715.binomialPMF_ge_two_mul_chernoffGamma_div_sqrt`,
  `Papers.arxiv_2310_16715.measureReal_le_chernoffGamma_mul_sqrt_div_of_hasLaw_binomial`,
  `Papers.arxiv_2310_16715.bernoulliMatrixMeasure_real_card_colWeightBucket_le`.
* `Papers.arxiv_2310_16715.binomialLowerTailConst`,
  `Papers.arxiv_2310_16715.binomialLowerTailConst_def`,
  `Papers.arxiv_2310_16715.binomialLowerTailConst_pos`,
  `Papers.arxiv_2310_16715.binomialPMF_floor_sub_ge`,
  `Papers.arxiv_2310_16715.binomial_real_lt_floor_ge`.

## Source correspondence

* `main.tex` (`arXiv:2310.16715`):
  * Lemma `\label{chernoff}` (lines 537–540 and proof lines 675–702, under the standing assumption
    `p ≤ 1 / 2` from Section 1): `chernoffGamma`, `binomialPMF_ge_two_mul_chernoffGamma_div_sqrt`,
    `measureReal_le_chernoffGamma_mul_sqrt_div_of_hasLaw_binomial`,
    `bernoulliMatrixMeasure_real_card_colWeightBucket_le`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2310_16715

open MeasureTheory ProbabilityTheory
open scoped Nat ProbabilityTheory unitInterval

/-! ### Binomial point-mass helper and Stirling upper bound -/

section BinomialPMFAndStirling

/-- Point mass of the binomial distribution with parameters `n` and `p` at `k`:
`binomialPMF n p k = (n.choose k : ℝ) * p ^ k * (1 - p) ^ (n - k)`. -/
noncomputable def binomialPMF (n : ℕ) (p : ℝ) (k : ℕ) : ℝ :=
  (n.choose k : ℝ) * p ^ k * (1 - p) ^ (n - k)

/-- Definitional unfolding of `binomialPMF`. -/
theorem binomialPMF_def (n : ℕ) (p : ℝ) (k : ℕ) :
    binomialPMF n p k = (n.choose k : ℝ) * p ^ k * (1 - p) ^ (n - k) := by
  rfl

/-- The singleton real mass of `Bin(n, p)` at `k` equals `binomialPMF n p k`. -/
theorem binomial_real_singleton_eq_binomialPMF (n k : ℕ) (p : unitInterval) :
    Bin(n, p).real {k} = binomialPMF n p k := by
  rw [binomial_real_singleton, binomialPMF_def]

/-- For `p ∈ [0, 1]`, `binomialPMF n p k` is nonnegative. -/
theorem binomialPMF_nonneg {n k : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    0 ≤ binomialPMF n p k := by
  rw [binomialPMF_def]
  have h1p : 0 ≤ 1 - p := sub_nonneg.mpr hp1
  positivity

/-- For `p ∈ [0, 1]`, `binomialPMF n p k` is at most `1`. -/
theorem binomialPMF_le_one {n k : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    binomialPMF n p k ≤ 1 := by
  let q : unitInterval := ⟨p, hp0, hp1⟩
  rw [show binomialPMF n p k = Bin(n, q).real {k} from
    (binomial_real_singleton_eq_binomialPMF n k q).symm]
  exact measureReal_le_one

/-- Finite-set real mass of `Bin(n, p)` as a finite sum of `binomialPMF`. -/
lemma binomial_real_finset_eq_sum (n : ℕ) (p : unitInterval) (s : Finset ℕ) :
    Bin(n, p).real (↑s : Set ℕ) = ∑ k ∈ s, binomialPMF n p k := by
  have hdisj : (↑s : Set ℕ).PairwiseDisjoint (fun k : ℕ ↦ ({k} : Set ℕ)) :=
    fun _ _ _ _ hne ↦ Set.disjoint_singleton.mpr hne
  rw [show (↑s : Set ℕ) = ⋃ k ∈ s, ({k} : Set ℕ) by ext k; simp,
    measureReal_biUnion_finset hdisj (fun k _ ↦ measurableSet_singleton k)]
  simp_rw [binomial_real_singleton_eq_binomialPMF]

/-- Effective upper Stirling bound for every positive integer `n ≥ 1`:
`(n ! : ℝ) ≤ Real.exp 1 * Real.sqrt (2 * Real.pi * n) * (n / Real.exp 1) ^ n`. -/
theorem factorial_le_stirling (n : ℕ) (hn : 1 ≤ n) :
    (n ! : ℝ) ≤ Real.exp 1 * Real.sqrt (2 * Real.pi * n) * (n / Real.exp 1) ^ n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hanti : Stirling.stirlingSeq (m + 1) ≤ Stirling.stirlingSeq 1 :=
    Stirling.stirlingSeq'_antitone (Nat.zero_le m)
  rw [Stirling.stirlingSeq_one, Stirling.stirlingSeq] at hanti
  have hmul := (div_le_iff₀ (by positivity :
    0 < Real.sqrt (2 * ((m + 1 : ℕ) : ℝ)) *
      (((m + 1 : ℕ) : ℝ) / Real.exp 1) ^ (m + 1))).mp hanti
  have hsimp :
      Real.exp 1 / Real.sqrt 2 *
          (Real.sqrt (2 * ((m + 1 : ℕ) : ℝ)) * (((m + 1 : ℕ) : ℝ) / Real.exp 1) ^ (m + 1)) =
        Real.exp 1 * Real.sqrt ((m + 1 : ℕ) : ℝ) *
          (((m + 1 : ℕ) : ℝ) / Real.exp 1) ^ (m + 1) := by
    rw [Real.sqrt_mul (by norm_num)]
    have h2 : Real.sqrt 2 ≠ 0 := by positivity
    field_simp [h2]
  rw [hsimp] at hmul
  have hpi : (1 : ℝ) ≤ 2 * Real.pi := by linarith [Real.two_le_pi]
  have hsqrt_le : Real.sqrt ((m + 1 : ℕ) : ℝ) ≤ Real.sqrt (2 * Real.pi * ((m + 1 : ℕ) : ℝ)) :=
    Real.sqrt_le_sqrt (by nlinarith [Nat.cast_nonneg (α := ℝ) (m + 1)])
  exact hmul.trans (by gcongr)

end BinomialPMFAndStirling

/-! ### Central binomial PMF lower bound and Chernoff tail -/

section CentralBinomialAndChernoff

/-- For `16 ≤ x`, we have `4 ≤ √x` and `√x ≤ x / 4`. -/
lemma four_le_sqrt_and_sqrt_le_div_four {x : ℝ} (hx : 16 ≤ x) :
    4 ≤ Real.sqrt x ∧ Real.sqrt x ≤ x / 4 := by
  have h4 : (4 : ℝ) ≤ Real.sqrt x := Real.le_sqrt_of_sq_le (by linarith)
  have hsq : Real.sqrt x ^ 2 = x := Real.sq_sqrt (by linarith)
  exact ⟨h4, by nlinarith⟩

/-- Elementary parameter bounds deduced from `p ≤ 1 / 2` and `16 ≤ n * p`. -/
private lemma params_of_le_half_and_mul_ge {n : ℕ} {p : ℝ}
    (hp : p ≤ 1 / 2) (hnp : 16 ≤ (n : ℝ) * p) :
    0 < p ∧ p < 1 ∧ (0 : ℝ) < (n : ℝ) ∧ (n : ℝ) * p ≤ (n : ℝ) * (1 - p) := by
  have hp_pos : 0 < p := by
    by_contra h
    push Not at h
    have hle : (n : ℝ) * p ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg n) h
    linarith
  exact ⟨hp_pos, by linarith, by nlinarith, by nlinarith [Nat.cast_nonneg (α := ℝ) n]⟩

/-- Elementary bound `-log (1 - a) ≤ a / c` whenever `0 ≤ a`, `0 < c`, and `c ≤ 1 - a`. -/
private lemma neg_log_one_sub_le {a c : ℝ} (ha0 : 0 ≤ a) (hc : 0 < c) (h1a : c ≤ 1 - a) :
    -Real.log (1 - a) ≤ a / c := by
  have hpos : 0 < 1 - a := lt_of_lt_of_le hc h1a
  rw [← Real.log_inv]
  have h1 : Real.log (1 - a)⁻¹ ≤ (1 - a)⁻¹ - 1 := Real.log_le_sub_one_of_pos (inv_pos.mpr hpos)
  have h2 : (1 - a)⁻¹ - 1 = a / (1 - a) := by field_simp [hpos.ne']; ring
  have h3 : a / (1 - a) ≤ a / c := div_le_div_of_nonneg_left ha0 hc h1a
  linarith

/-- Square-root prefactor comparison for the Stirling lower bound: if `2 * k ≤ c * (n * p)` and
`1 ≤ k < n`, then `1 / √(c * π * n * p) ≤ 1 / √(2 * π * k * (n - k) / n)`. -/
private lemma inv_sqrt_stirling_ge {n k : ℕ} {p c : ℝ}
    (hk1 : 1 ≤ k) (hkn : k < n) (h : 2 * (k : ℝ) ≤ c * ((n : ℝ) * p)) :
    1 / Real.sqrt (c * Real.pi * ((n : ℝ) * p)) ≤
      1 / Real.sqrt (2 * Real.pi * (k : ℝ) * ((n - k : ℕ) : ℝ) / (n : ℝ)) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk1
  have hnk_pos : (0 : ℝ) < ((n - k : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.sub_pos_of_lt hkn)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hnk_cast : ((n - k : ℕ) : ℝ) = (n : ℝ) - (k : ℝ) := Nat.cast_sub hkn.le
  refine one_div_le_one_div_of_le (by positivity) (Real.sqrt_le_sqrt ?_)
  rw [div_le_iff₀ hn_pos]
  have hnk_le_n : ((n - k : ℕ) : ℝ) ≤ (n : ℝ) := by linarith only [hnk_cast, hk_pos]
  have hprod : 2 * (k : ℝ) * ((n - k : ℕ) : ℝ) ≤ c * ((n : ℝ) * p) * (n : ℝ) := by
    nlinarith only [h, hnk_le_n, hk_pos, hnk_pos]
  nlinarith only [hprod, Real.pi_pos]

/-- General Stirling lower-bound factorization for `binomialPMF n p k` valid for all `0 < p < 1`
and `1 ≤ k < n`. -/
private lemma binomialPMF_ge_stirling_factor {n k : ℕ} {p : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (hk1 : 1 ≤ k) (hkn : k < n) :
    Real.exp (-2) *
        Real.exp (-(((k : ℝ) - (n : ℝ) * p) *
          (Real.log (1 + ((k : ℝ) - (n : ℝ) * p) / ((n : ℝ) * p)) -
            Real.log (1 - ((k : ℝ) - (n : ℝ) * p) / ((n : ℝ) * (1 - p)))))) *
        (1 / Real.sqrt (2 * Real.pi * (k : ℝ) * ((n - k : ℕ) : ℝ) / (n : ℝ))) ≤
      binomialPMF n p k := by
  have hnk1 : 1 ≤ n - k := Nat.sub_pos_of_lt hkn
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk1
  have hnk_pos : (0 : ℝ) < ((n - k : ℕ) : ℝ) := Nat.cast_pos.mpr hnk1
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hnp_pos : 0 < (n : ℝ) * p := mul_pos hn_pos hp0
  have hnq_pos : 0 < (n : ℝ) * (1 - p) := mul_pos hn_pos (sub_pos.mpr hp1)
  have hnk_cast : ((n - k : ℕ) : ℝ) = (n : ℝ) - (k : ℝ) := Nat.cast_sub hkn.le
  set u : ℝ := (k : ℝ) / ((n : ℝ) * p)
  set v : ℝ := ((n - k : ℕ) : ℝ) / ((n : ℝ) * (1 - p))
  have hu_pos : 0 < u := div_pos hk_pos hnp_pos
  have hv_pos : 0 < v := div_pos hnk_pos hnq_pos
  have hu_eq : 1 + ((k : ℝ) - (n : ℝ) * p) / ((n : ℝ) * p) = u := by
    dsimp only [u]; field_simp [hnp_pos.ne']; ring
  have hv_eq : 1 - ((k : ℝ) - (n : ℝ) * p) / ((n : ℝ) * (1 - p)) = v := by
    dsimp only [v]; rw [hnk_cast]; field_simp [hnq_pos.ne']; ring
  rw [hu_eq, hv_eq]
  let s : ℕ → ℝ := fun m ↦ Real.sqrt (2 * Real.pi * (m : ℝ))
  let g : ℕ → ℝ := fun m ↦ ((m : ℝ) / Real.exp 1) ^ m
  have hchoose : (n.choose k : ℝ) = (n ! : ℝ) / ((k ! : ℝ) * ((n - k)! : ℝ)) := by
    have hnat : n.choose k * (k ! * (n - k)!) = n ! := by
      simpa only [mul_assoc] using Nat.choose_mul_factorial_mul_factorial hkn.le
    exact eq_div_of_mul_eq (by positivity) (by exact_mod_cast hnat)
  have hratio_ge :
      (s n * g n) / ((Real.exp 1 * s k * g k) * (Real.exp 1 * s (n - k) * g (n - k))) *
          p ^ k * (1 - p) ^ (n - k) ≤ binomialPMF n p k := by
    rw [binomialPMF_def, hchoose]
    have hst_den := mul_le_mul (factorial_le_stirling k hk1)
      (factorial_le_stirling (n - k) hnk1) (by positivity) (by positivity)
    have hdiv := div_le_div₀ (by positivity) (Stirling.le_factorial_stirling n)
      (by positivity) hst_den
    gcongr
  have hpow_uv : g n / (g k * g (n - k)) * p ^ k * (1 - p) ^ (n - k) = (u ^ k * v ^ (n - k))⁻¹ := by
    have hgn : g n = ((n : ℝ) / Real.exp 1) ^ k * ((n : ℝ) / Real.exp 1) ^ (n - k) := by
      dsimp only [g]; rw [← pow_add, Nat.add_sub_of_le hkn.le]
    have h1 : (((n : ℝ) / Real.exp 1) / ((k : ℝ) / Real.exp 1)) * p = u⁻¹ := by
      dsimp only [u]; field_simp
    have h2 : (((n : ℝ) / Real.exp 1) / (((n - k : ℕ) : ℝ) / Real.exp 1)) * (1 - p) = v⁻¹ := by
      dsimp only [v]; field_simp
    rw [hgn]; dsimp only [g]; rw [← div_mul_div_comm, ← div_pow, ← div_pow]
    calc
      ((n : ℝ) / Real.exp 1 / ((k : ℝ) / Real.exp 1)) ^ k *
            ((n : ℝ) / Real.exp 1 / (((n - k : ℕ) : ℝ) / Real.exp 1)) ^ (n - k) *
            p ^ k * (1 - p) ^ (n - k)
        = (((n : ℝ) / Real.exp 1 / ((k : ℝ) / Real.exp 1)) * p) ^ k *
            (((n : ℝ) / Real.exp 1 / (((n - k : ℕ) : ℝ) / Real.exp 1)) * (1 - p)) ^ (n - k) := by
          rw [mul_pow, mul_pow]; ring
      _ = (u ^ k * v ^ (n - k))⁻¹ := by rw [h1, h2, inv_pow, inv_pow, mul_inv]
  have hsqrt_simp :
      s n / (s k * s (n - k)) =
        1 / Real.sqrt (2 * Real.pi * (k : ℝ) * ((n - k : ℕ) : ℝ) / (n : ℝ)) := by
    have hprod : s k * s (n - k) =
        s n * Real.sqrt (2 * Real.pi * (k : ℝ) * ((n - k : ℕ) : ℝ) / (n : ℝ)) := by
      dsimp only [s]; rw [← Real.sqrt_mul (by positivity), ← Real.sqrt_mul (by positivity)]
      congr 1; field_simp
    rw [hprod]
    have hs1 : s n ≠ 0 := by dsimp only [s]; positivity
    have hs2 : Real.sqrt (2 * Real.pi * (k : ℝ) * ((n - k : ℕ) : ℝ) / (n : ℝ)) ≠ 0 := by positivity
    field_simp [hs1, hs2]
  have hratio_eq :
      (s n * g n) / ((Real.exp 1 * s k * g k) * (Real.exp 1 * s (n - k) * g (n - k))) *
          p ^ k * (1 - p) ^ (n - k) =
        Real.exp (-2) * (u ^ k * v ^ (n - k))⁻¹ *
          (1 / Real.sqrt (2 * Real.pi * (k : ℝ) * ((n - k : ℕ) : ℝ) / (n : ℝ))) := by
    have hexp2 : (Real.exp 1 * Real.exp 1)⁻¹ = Real.exp (-2) := by
      rw [← Real.exp_add, ← Real.exp_neg]; norm_num
    rw [← hpow_uv, ← hsqrt_simp, ← hexp2]
    dsimp only [s, g]; field_simp
  have hlin_u : (n : ℝ) * p * Real.log u ≤ (k : ℝ) - (n : ℝ) * p :=
    (mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hu_pos) hnp_pos.le).trans_eq
      (by dsimp only [u]; field_simp [hnp_pos.ne'])
  have hlin_v : (n : ℝ) * (1 - p) * Real.log v ≤ -((k : ℝ) - (n : ℝ) * p) :=
    (mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hv_pos) hnq_pos.le).trans_eq
      (by dsimp only [v]; rw [hnk_cast]; field_simp [hnq_pos.ne']; ring)
  have hinv_ge :
      Real.exp (-(((k : ℝ) - (n : ℝ) * p) * (Real.log u - Real.log v))) ≤
        (u ^ k * v ^ (n - k))⁻¹ := by
    rw [Real.exp_neg]; refine inv_anti₀ (by positivity) ?_
    have hexp_uv : u ^ k * v ^ (n - k) =
        Real.exp ((k : ℝ) * Real.log u + ((n - k : ℕ) : ℝ) * Real.log v) := by
      rw [Real.exp_add, Real.exp_nat_mul, Real.exp_nat_mul, Real.exp_log hu_pos,
        Real.exp_log hv_pos]
    have hdecomp : (k : ℝ) * Real.log u + ((n - k : ℕ) : ℝ) * Real.log v =
        ((n : ℝ) * p * Real.log u + (n : ℝ) * (1 - p) * Real.log v) +
          ((k : ℝ) - (n : ℝ) * p) * (Real.log u - Real.log v) := by rw [hnk_cast]; ring
    rw [hexp_uv, hdecomp]; exact Real.exp_le_exp.mpr (by linarith only [hlin_u, hlin_v])
  rw [hratio_eq] at hratio_ge
  exact le_trans (by gcongr) hratio_ge

/-- Explicit positive constant `γ = 1 / (32 * exp 2 * √(3 * π))` for the central binomial lower
bound and Chernoff tail inequality. -/
noncomputable def chernoffGamma : ℝ :=
  1 / (32 * Real.exp 2 * Real.sqrt (3 * Real.pi))

/-- Definitional unfolding of `chernoffGamma`. -/
theorem chernoffGamma_def :
    chernoffGamma = 1 / (32 * Real.exp 2 * Real.sqrt (3 * Real.pi)) := by
  rfl

/-- Positivity of `chernoffGamma`. -/
theorem chernoffGamma_pos : 0 < chernoffGamma := by
  rw [chernoffGamma_def]
  positivity

/-- Elementary numerical bound `1 / 16 ≤ exp (-(7 / 3))`, proved from `1 - 1 / 5 ≤ exp (-1 / 5)`. -/
private lemma inv_sixteen_le_exp_neg_seven_thirds :
    (1 / 16 : ℝ) ≤ Real.exp (-(7 / 3 : ℝ)) := by
  have h1 : (4 / 5 : ℝ) ≤ Real.exp (-(1 / 5 : ℝ)) := by
    linarith [Real.add_one_le_exp (-(1 / 5 : ℝ))]
  calc
    (1 / 16 : ℝ) ≤ (4 / 5 : ℝ) ^ 12 := by norm_num
    _ ≤ Real.exp (-(1 / 5 : ℝ)) ^ 12 := pow_le_pow_left₀ (by norm_num) h1 12
    _ = Real.exp ((12 : ℕ) * -(1 / 5 : ℝ)) := (Real.exp_nat_mul _ 12).symm
    _ ≤ Real.exp (-(7 / 3 : ℝ)) := Real.exp_le_exp.mpr (by norm_num)

/-- Upper-side Stirling exponent bound: for `16 ≤ M ≤ N` and `-1 < x ≤ √M`,
`x * (log (1 + x / M) - log (1 - x / N)) ≤ 7 / 3`. -/
private lemma stirling_exp_bound_upper {x M N : ℝ} (hM : 16 ≤ M) (hMN : M ≤ N)
    (hx_gt : -1 < x) (hx_le : x ≤ Real.sqrt M) :
    x * (Real.log (1 + x / M) - Real.log (1 - x / N)) ≤ 7 / 3 := by
  have hM_pos : 0 < M := by linarith
  have hN_pos : 0 < N := by linarith
  have hsq : Real.sqrt M ^ 2 = M := Real.sq_sqrt hM_pos.le
  have hsq_le : Real.sqrt M ≤ M / 4 := (four_le_sqrt_and_sqrt_le_div_four hM).2
  rcases le_or_gt 0 x with hx0 | hx_neg
  · set a : ℝ := x / M
    set b : ℝ := x / N
    have ha0 : 0 ≤ a := div_nonneg hx0 hM_pos.le
    have ha_le : a ≤ 1 / 4 := (div_le_iff₀ hM_pos).mpr (by linarith only [hx_le, hsq_le])
    have hb0 : 0 ≤ b := div_nonneg hx0 hN_pos.le
    have hb_le_a : b ≤ a := div_le_div_of_nonneg_left hx0 hM_pos hMN
    have hlog_u : Real.log (1 + a) ≤ a := by
      linarith [Real.log_le_sub_one_of_pos (show 0 < 1 + a by linarith)]
    have hneg_log_v : -Real.log (1 - b) ≤ b / (3 / 4 : ℝ) :=
      neg_log_one_sub_le hb0 (by norm_num) (by linarith only [ha_le, hb_le_a])
    have hdiff : Real.log (1 + a) - Real.log (1 - b) ≤ (7 / 3 : ℝ) * a := by
      linarith only [hlog_u, hneg_log_v, hb_le_a]
    have hxa : x * a ≤ 1 := by
      dsimp only [a]; rw [mul_div_assoc', div_le_one hM_pos]; nlinarith only [hx0, hx_le, hsq]
    calc
      x * (Real.log (1 + a) - Real.log (1 - b)) ≤ x * ((7 / 3 : ℝ) * a) :=
        mul_le_mul_of_nonneg_left hdiff hx0
      _ = (7 / 3 : ℝ) * (x * a) := by ring
      _ ≤ 7 / 3 := by linarith only [hxa]
  · set y : ℝ := -x
    have hy_pos : 0 < y := by linarith
    have hy_lt : y < 1 := by linarith
    set a : ℝ := y / M
    set b : ℝ := y / N
    have ha0 : 0 ≤ a := div_nonneg hy_pos.le hM_pos.le
    have ha_le : a ≤ 1 / 16 := (div_le_iff₀ hM_pos).mpr (by linarith only [hy_lt, hM])
    have hb_le_a : b ≤ a := div_le_div_of_nonneg_left hy_pos.le hM_pos hMN
    rw [show 1 + x / M = 1 - a by dsimp only [a, y]; ring,
      show 1 - x / N = 1 + b by dsimp only [b, y]; ring,
      show x * (Real.log (1 - a) - Real.log (1 + b)) =
        y * (Real.log (1 + b) - Real.log (1 - a)) by dsimp only [y]; ring]
    have hlog_v : Real.log (1 + b) ≤ b := by
      have hb0 : 0 ≤ b := div_nonneg hy_pos.le hN_pos.le
      linarith [Real.log_le_sub_one_of_pos (show 0 < 1 + b by linarith)]
    have hneg_log_u : -Real.log (1 - a) ≤ a / (15 / 16 : ℝ) :=
      neg_log_one_sub_le ha0 (by norm_num) (by linarith only [ha_le])
    have hdiff : Real.log (1 + b) - Real.log (1 - a) ≤ 1 := by
      linarith only [hlog_v, hneg_log_u, ha_le, hb_le_a]
    nlinarith only [hy_pos, hy_lt, hdiff]

/-- Central binomial point-mass lower bound: for `p ≤ 1 / 2`, `16 ≤ n * p`, and all
`i ≤ ⌊√(n * p)⌋₊` (including `i = 0` when `n * p` is non-integer),
`2 * chernoffGamma / √(n * p) ≤ binomialPMF n p (⌊n * p⌋₊ + i)`. -/
theorem binomialPMF_ge_two_mul_chernoffGamma_div_sqrt {n : ℕ} {p : ℝ} {i : ℕ}
    (hp : p ≤ 1 / 2) (hnp : 16 ≤ (n : ℝ) * p) (hi : i ≤ ⌊Real.sqrt ((n : ℝ) * p)⌋₊) :
    2 * chernoffGamma / Real.sqrt ((n : ℝ) * p) ≤ binomialPMF n p (⌊(n : ℝ) * p⌋₊ + i) := by
  have ⟨hp_pos, hp_lt_one, _, hnq_ge⟩ := params_of_le_half_and_mul_ge hp hnp
  have hnp_pos : 0 < (n : ℝ) * p := by linarith
  have ⟨hsqrt_ge, hsqrt_le⟩ := four_le_sqrt_and_sqrt_le_div_four hnp
  set k : ℕ := ⌊(n : ℝ) * p⌋₊ + i
  have hfl_ge : (16 : ℕ) ≤ ⌊(n : ℝ) * p⌋₊ := Nat.le_floor (by norm_num; exact hnp)
  have hk1 : 1 ≤ k := by omega
  have hi_le : (i : ℝ) ≤ Real.sqrt ((n : ℝ) * p) :=
    (Nat.cast_le.mpr hi).trans (Nat.floor_le (by linarith))
  have hfl_le : (⌊(n : ℝ) * p⌋₊ : ℝ) ≤ (n : ℝ) * p := Nat.floor_le hnp_pos.le
  have hfl_gt : (n : ℝ) * p - 1 < (⌊(n : ℝ) * p⌋₊ : ℝ) := by
    linarith [Nat.lt_floor_add_one ((n : ℝ) * p)]
  have hk_cast : (k : ℝ) = (⌊(n : ℝ) * p⌋₊ : ℝ) + (i : ℝ) := Nat.cast_add _ _
  have hk_le_54 : (k : ℝ) ≤ (5 / 4 : ℝ) * ((n : ℝ) * p) := by
    linarith only [hk_cast, hfl_le, hi_le, hsqrt_le]
  have hkn : k < n := Nat.cast_lt (α := ℝ).mp (by nlinarith only [hk_le_54, hp, hnp])
  have hexp_bound := stirling_exp_bound_upper hnp hnq_ge
    (x := (k : ℝ) - (n : ℝ) * p)
    (by linarith only [hk_cast, hfl_gt, Nat.cast_nonneg (α := ℝ) i])
    (by linarith only [hk_cast, hfl_le, hi_le])
  have hA2 :=
    inv_sixteen_le_exp_neg_seven_thirds.trans (Real.exp_le_exp.mpr (neg_le_neg hexp_bound))
  have hA3 := inv_sqrt_stirling_ge hk1 hkn (p := p) (c := 3) (by linarith only [hk_le_54, hnp_pos])
  have hcomb :
      2 * chernoffGamma / Real.sqrt ((n : ℝ) * p) =
        Real.exp (-2) * (1 / 16 : ℝ) * (1 / Real.sqrt (3 * Real.pi * ((n : ℝ) * p))) := by
    rw [chernoffGamma_def, Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 3 * Real.pi), Real.exp_neg]
    field_simp; ring
  rw [hcomb]
  exact le_trans (by gcongr) (binomialPMF_ge_stirling_factor hp_pos hp_lt_one hk1 hkn)

/-- Chernoff lower-tail inequality for the binomial column-weight bucket size: if `p ≤ 1 / 2`,
`16 ≤ n * p`, `i ≤ ⌊√(n * p)⌋₊`, and `X ~ Bin(n, Bin(n, p).real {⌊n * p⌋₊ + i})`, then
`P.real {ω | X ω ≤ chernoffGamma * √(n / p)} ≤ exp (-(1 / 6) * chernoffGamma * √(n / p))`. -/
theorem measureReal_le_chernoffGamma_mul_sqrt_div_of_hasLaw_binomial
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → ℕ} {n : ℕ} {p : unitInterval} {i : ℕ}
    (hp : (p : ℝ) ≤ 1 / 2) (hnp : 16 ≤ (n : ℝ) * p) (hi : i ≤ ⌊Real.sqrt ((n : ℝ) * p)⌋₊)
    (hX : HasLaw X
      Bin(n, ⟨Bin(n, p).real {⌊(n : ℝ) * p⌋₊ + i}, measureReal_nonneg, measureReal_le_one⟩) P) :
    P.real {ω | (X ω : ℝ) ≤ chernoffGamma * Real.sqrt ((n : ℝ) / p)} ≤
      Real.exp (-(1 / 6) * chernoffGamma * Real.sqrt ((n : ℝ) / p)) := by
  have : IsProbabilityMeasure P := hX.isProbabilityMeasure
  set q : unitInterval :=
    ⟨Bin(n, p).real {⌊(n : ℝ) * p⌋₊ + i}, measureReal_nonneg, measureReal_le_one⟩
  have ⟨hp_pos, _, hn_pos, _⟩ := params_of_le_half_and_mul_ge hp hnp
  have hq_ge : 2 * chernoffGamma / Real.sqrt ((n : ℝ) * p) ≤ (q : ℝ) := by
    simpa [q, binomial_real_singleton_eq_binomialPMF] using
      binomialPMF_ge_two_mul_chernoffGamma_div_sqrt hp hnp hi
  have hsqrt_id : (n : ℝ) / Real.sqrt ((n : ℝ) * p) = Real.sqrt ((n : ℝ) / p) := by
    rw [Real.sqrt_mul hn_pos.le, Real.sqrt_div hn_pos.le]; field_simp; rw [Real.sq_sqrt hn_pos.le]
  have hqn_ge : 2 * chernoffGamma * Real.sqrt ((n : ℝ) / p) ≤ (q : ℝ) * n :=
    (show 2 * chernoffGamma * Real.sqrt ((n : ℝ) / p) =
      2 * chernoffGamma / Real.sqrt ((n : ℝ) * p) * n by rw [← hsqrt_id]; ring).trans_le
      (mul_le_mul_of_nonneg_right hq_ge hn_pos.le)
  have hsub :
      {ω | (X ω : ℝ) ≤ chernoffGamma * Real.sqrt ((n : ℝ) / p)} ⊆
        {ω | (X ω : ℝ) ≤ (1 - (1 / 2 : ℝ)) * ((q : ℝ) * n)} := fun ω hω ↦ by
    simp only [Set.mem_ofPred_eq] at hω ⊢; linarith
  have hch := measureReal_le_one_sub_mul_le_exp_of_hasLaw_binomial hX (δ := 1 / 2) (by norm_num)
  refine (measureReal_mono hsub).trans (hch.trans (Real.exp_le_exp.mpr ?_))
  have hgam_pos : 0 ≤ chernoffGamma * Real.sqrt ((n : ℝ) / p) :=
    mul_nonneg chernoffGamma_pos.le (Real.sqrt_nonneg _)
  linarith

/-- Direct Chernoff bucket-size bound on `bernoulliMatrixMeasure n p`: for `p ≤ 1 / 2`,
`16 ≤ n * p`, and `i ≤ ⌊√(n * p)⌋₊`, the bucket `colWeightBucket (colVec M) (⌊n * p⌋₊ + i)`
has cardinality at most `chernoffGamma * √(n / p)` with probability at most
`exp (-(1 / 6) * chernoffGamma * √(n / p))`. -/
theorem bernoulliMatrixMeasure_real_card_colWeightBucket_le
    {n : ℕ} {p : unitInterval} {i : ℕ}
    (hp : (p : ℝ) ≤ 1 / 2) (hnp : 16 ≤ (n : ℝ) * p) (hi : i ≤ ⌊Real.sqrt ((n : ℝ) * p)⌋₊) :
    (bernoulliMatrixMeasure n p).real
        {M : Matrix (Fin n) (Fin n) (Fin 2) |
          ((colWeightBucket (colVec M) (⌊(n : ℝ) * p⌋₊ + i)).card : ℝ) ≤
            chernoffGamma * Real.sqrt ((n : ℝ) / p)} ≤
      Real.exp (-(1 / 6) * chernoffGamma * Real.sqrt ((n : ℝ) / p)) :=
  measureReal_le_chernoffGamma_mul_sqrt_div_of_hasLaw_binomial hp hnp hi
    (hasLaw_card_colWeightBucket_bernoulliMatrixMeasure n p (⌊(n : ℝ) * p⌋₊ + i))

end CentralBinomialAndChernoff

/-! ### Lower-side binomial PMF and lower-tail constant -/

section LowerTailBound

/-- Explicit positive constant `3 / (4 * exp 6 * √(2 * π))` lower-bounding
`Bin(n, p).real {k | k < ⌊n * p⌋₊}` whenever `p ≤ 1 / 2` and `16 ≤ n * p`. -/
noncomputable def binomialLowerTailConst : ℝ :=
  3 / (4 * Real.exp 6 * Real.sqrt (2 * Real.pi))

/-- Definitional unfolding of `binomialLowerTailConst`. -/
theorem binomialLowerTailConst_def :
    binomialLowerTailConst = 3 / (4 * Real.exp 6 * Real.sqrt (2 * Real.pi)) := by
  rfl

/-- Positivity of `binomialLowerTailConst`. -/
theorem binomialLowerTailConst_pos : 0 < binomialLowerTailConst := by
  rw [binomialLowerTailConst_def]
  positivity

/-- Lower-side Stirling exponent bound: for `16 ≤ M ≤ N` and `-(5 / 4) * √M ≤ x < 0`,
`x * (log (1 + x / M) - log (1 - x / N)) ≤ 4`. -/
private lemma stirling_exp_bound_lower {x M N : ℝ} (hM : 16 ≤ M) (hMN : M ≤ N)
    (hx_neg : x < 0) (hx_ge : -((5 / 4 : ℝ) * Real.sqrt M) ≤ x) :
    x * (Real.log (1 + x / M) - Real.log (1 - x / N)) ≤ 4 := by
  have hM_pos : 0 < M := by linarith
  have hN_pos : 0 < N := by linarith
  have hsq : Real.sqrt M ^ 2 = M := Real.sq_sqrt hM_pos.le
  have hsq_le : Real.sqrt M ≤ M / 4 := (four_le_sqrt_and_sqrt_le_div_four hM).2
  set y : ℝ := -x
  have hy0 : 0 < y := by linarith
  have hy_le : y ≤ (5 / 4 : ℝ) * Real.sqrt M := by linarith
  set a : ℝ := y / M
  set b : ℝ := y / N
  have ha0 : 0 ≤ a := div_nonneg hy0.le hM_pos.le
  have ha_le : a ≤ 5 / 16 := (div_le_iff₀ hM_pos).mpr (by linarith only [hy_le, hsq_le])
  have hb0 : 0 ≤ b := div_nonneg hy0.le hN_pos.le
  have hb_le_a : b ≤ a := div_le_div_of_nonneg_left hy0.le hM_pos hMN
  have hlog_v : Real.log (1 + b) ≤ b := by
    linarith [Real.log_le_sub_one_of_pos (show 0 < 1 + b by linarith)]
  have hneg_log_u : -Real.log (1 - a) ≤ a / (11 / 16 : ℝ) :=
    neg_log_one_sub_le ha0 (by norm_num) (by linarith only [ha_le])
  have hdiff : Real.log (1 + b) - Real.log (1 - a) ≤ (27 / 11 : ℝ) * a := by
    linarith only [hlog_v, hneg_log_u, hb_le_a]
  have hya : y * a ≤ 25 / 16 := by
    dsimp only [a]; rw [mul_div_assoc', div_le_iff₀ hM_pos]; nlinarith only [hy0, hy_le, hsq]
  rw [show 1 + x / M = 1 - a by dsimp only [a, y]; ring,
    show 1 - x / N = 1 + b by dsimp only [b, y]; ring,
    show x * (Real.log (1 - a) - Real.log (1 + b)) =
      y * (Real.log (1 + b) - Real.log (1 - a)) by dsimp only [y]; ring]
  calc
    y * (Real.log (1 + b) - Real.log (1 - a)) ≤ y * ((27 / 11 : ℝ) * a) :=
      mul_le_mul_of_nonneg_left hdiff hy0.le
    _ = (27 / 11 : ℝ) * (y * a) := by ring
    _ ≤ (27 / 11 : ℝ) * (25 / 16 : ℝ) := by linarith only [hya]
    _ ≤ 4 := by norm_num

/-- Lower-side binomial point-mass bound: for `p ≤ 1 / 2`, `16 ≤ n * p`, and
`1 ≤ i ≤ ⌊√(n * p)⌋₊`,
`1 / (exp 6 * √(2 * π)) / √(n * p) ≤ binomialPMF n p (⌊n * p⌋₊ - i)`. -/
theorem binomialPMF_floor_sub_ge {n : ℕ} {p : ℝ} {i : ℕ}
    (hp : p ≤ 1 / 2) (hnp : 16 ≤ (n : ℝ) * p) (hi1 : 1 ≤ i)
    (hi2 : i ≤ ⌊Real.sqrt ((n : ℝ) * p)⌋₊) :
    1 / (Real.exp 6 * Real.sqrt (2 * Real.pi)) / Real.sqrt ((n : ℝ) * p) ≤
      binomialPMF n p (⌊(n : ℝ) * p⌋₊ - i) := by
  have ⟨hp_pos, hp_lt_one, _, hnq_ge⟩ := params_of_le_half_and_mul_ge hp hnp
  have hnp_pos : 0 < (n : ℝ) * p := by linarith
  have ⟨hsqrt_ge, hsqrt_le⟩ := four_le_sqrt_and_sqrt_le_div_four hnp
  have hi_le : (i : ℝ) ≤ Real.sqrt ((n : ℝ) * p) :=
    (Nat.cast_le.mpr hi2).trans (Nat.floor_le (by linarith))
  have hfl_le : (⌊(n : ℝ) * p⌋₊ : ℝ) ≤ (n : ℝ) * p := Nat.floor_le hnp_pos.le
  have hfl_gt : (n : ℝ) * p - 1 < (⌊(n : ℝ) * p⌋₊ : ℝ) := by
    linarith [Nat.lt_floor_add_one ((n : ℝ) * p)]
  have hi_lt_fl : i < ⌊(n : ℝ) * p⌋₊ :=
    Nat.cast_lt (α := ℝ).mp (by linarith only [hnp, hsqrt_le, hi_le, hfl_gt])
  set k : ℕ := ⌊(n : ℝ) * p⌋₊ - i
  have hk1 : 1 ≤ k := Nat.sub_pos_of_lt hi_lt_fl
  have hk_cast : (k : ℝ) = (⌊(n : ℝ) * p⌋₊ : ℝ) - (i : ℝ) := Nat.cast_sub hi_lt_fl.le
  have hi_ge_one : (1 : ℝ) ≤ (i : ℝ) := by exact_mod_cast hi1
  have hk_lt_np : (k : ℝ) < (n : ℝ) * p := by linarith only [hk_cast, hfl_le, hi_ge_one]
  have hkn : k < n := Nat.cast_lt (α := ℝ).mp (by nlinarith only [hk_lt_np, hp, hnp])
  have hexp_bound := stirling_exp_bound_lower hnp hnq_ge (x := (k : ℝ) - (n : ℝ) * p)
    (by linarith only [hk_lt_np]) (by linarith only [hk_cast, hfl_gt, hi_le, hsqrt_ge])
  have hA2 := Real.exp_le_exp.mpr (neg_le_neg hexp_bound)
  have hA3 := inv_sqrt_stirling_ge hk1 hkn (p := p) (c := 2) (by linarith only [hk_lt_np])
  have hcomb :
      1 / (Real.exp 6 * Real.sqrt (2 * Real.pi)) / Real.sqrt ((n : ℝ) * p) =
        Real.exp (-2) * Real.exp (-4) * (1 / Real.sqrt (2 * Real.pi * ((n : ℝ) * p))) := by
    rw [← Real.exp_add, show (-2 : ℝ) + -4 = -6 by norm_num, Real.exp_neg,
      Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
    field_simp
  rw [hcomb]
  exact le_trans (by gcongr) (binomialPMF_ge_stirling_factor hp_pos hp_lt_one hk1 hkn)

/-- Uniform lower-tail bound for binomial distributions: for all `n : ℕ` and `p : unitInterval`
with `(p : ℝ) ≤ 1 / 2` and `16 ≤ n * p`,
`binomialLowerTailConst ≤ Bin(n, p).real {k : ℕ | k < ⌊(n : ℝ) * p⌋₊}`. -/
theorem binomial_real_lt_floor_ge {n : ℕ} {p : unitInterval}
    (hp : (p : ℝ) ≤ 1 / 2) (hnp : 16 ≤ (n : ℝ) * p) :
    binomialLowerTailConst ≤ Bin(n, p).real {k : ℕ | k < ⌊(n : ℝ) * p⌋₊} := by
  have ⟨hsqrt_ge, hsqrt_le⟩ := four_le_sqrt_and_sqrt_le_div_four hnp
  have hsqrt_pos : 0 < Real.sqrt ((n : ℝ) * p) := by linarith
  set m : ℕ := ⌊Real.sqrt ((n : ℝ) * p)⌋₊
  have hm_ge : (3 / 4 : ℝ) * Real.sqrt ((n : ℝ) * p) ≤ (m : ℝ) := by
    linarith [Nat.lt_floor_add_one (Real.sqrt ((n : ℝ) * p))]
  have hm_lt_fl : m < ⌊(n : ℝ) * p⌋₊ := by
    have hm_le : (m : ℝ) ≤ Real.sqrt ((n : ℝ) * p) := Nat.floor_le hsqrt_pos.le
    have hfl_gt : (n : ℝ) * p - 1 < (⌊(n : ℝ) * p⌋₊ : ℝ) := by
      linarith [Nat.lt_floor_add_one ((n : ℝ) * p)]
    exact Nat.cast_lt (α := ℝ).mp (by linarith only [hnp, hsqrt_le, hm_le, hfl_gt])
  set f : ℕ → ℕ := fun i ↦ ⌊(n : ℝ) * p⌋₊ - i
  set s : Finset ℕ := (Finset.Icc 1 m).image f
  have hsub : (↑s : Set ℕ) ⊆ {k : ℕ | k < ⌊(n : ℝ) * p⌋₊} := fun k hk ↦ by
    simp only [Finset.mem_coe, Finset.mem_image, Finset.mem_Icc, s, f] at hk
    rcases hk with ⟨i, ⟨hi1, him⟩, rfl⟩
    simp only [Set.mem_ofPred_eq]; omega
  have hsum_img : ∑ k ∈ s, binomialPMF n p k = ∑ i ∈ Finset.Icc 1 m, binomialPMF n p (f i) :=
    Finset.sum_image fun i hi j hj hij ↦ by
      simp only [Finset.mem_coe, Finset.mem_Icc] at hi hj; dsimp only [f] at hij; omega
  set c : ℝ := 1 / (Real.exp 6 * Real.sqrt (2 * Real.pi)) / Real.sqrt ((n : ℝ) * p)
  have hsum_ge : (m : ℝ) * c ≤ ∑ i ∈ Finset.Icc 1 m, binomialPMF n p (f i) :=
    (show (m : ℝ) * c = ∑ _i ∈ Finset.Icc 1 m, c by
      rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]).trans_le
      (Finset.sum_le_sum fun i hi ↦ by
        rw [Finset.mem_Icc] at hi; exact binomialPMF_floor_sub_ge hp hnp hi.1 hi.2)
  have hconst_eq : binomialLowerTailConst = (3 / 4 : ℝ) * Real.sqrt ((n : ℝ) * p) * c := by
    rw [binomialLowerTailConst_def]; dsimp only [c]; field_simp
  calc
    binomialLowerTailConst = (3 / 4 : ℝ) * Real.sqrt ((n : ℝ) * p) * c := hconst_eq
    _ ≤ (m : ℝ) * c := mul_le_mul_of_nonneg_right hm_ge (by dsimp only [c]; positivity)
    _ ≤ ∑ i ∈ Finset.Icc 1 m, binomialPMF n p (f i) := hsum_ge
    _ = Bin(n, p).real (↑s : Set ℕ) := by rw [← hsum_img, binomial_real_finset_eq_sum]
    _ ≤ Bin(n, p).real {k : ℕ | k < ⌊(n : ℝ) * p⌋₊} := measureReal_mono hsub

end LowerTailBound

end Papers.arxiv_2310_16715
