module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Piotr Błaszczyk, Anna Petiurenko, "Euler's
   Series for Sine and Cosine. An Interpretation in Nonstandard Analysis", arXiv:2304.01353
   (v1), https://arxiv.org/abs/2304.01353. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2304_01353.GeometryAndSeries
public import Papers.arxiv_2304_01353.HyperrealCalculus

import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Hyperfinite Binomials, Trigonometric Expansions, and Euler's Sine and Cosine Series

This module formalizes Section 1 (item (5)) and Section 4 (Sections 4.1, 4.3, and 4.5, eqs.
`E6`–`E14`, including McKinzie–Tuckey's hyperfinite sum closeness theorem and the counterexample
for hyperfinite sums of infinitesimals) of Piotr Błaszczyk and Anna Petiurenko, *"Euler's Series
for Sine and Cosine. An Interpretation in Nonstandard Analysis"* (`arXiv:2304.01353v1`),
establishing:

1. **Finite and hyperfinite binomial theorems** (Section 1, item (5) and Section 4.1):
   `binomSum`, `add_pow_eq_binomSum`, `hyperBinomSum`,
   `hyperNatPow_add_eq_hyperBinomSum : hyperNatPow (a + b) N = hyperBinomSum a b N`, and
   `hyperNatPow_one_add_eq_hyperBinomSum : hyperNatPow (1 + x) N = hyperBinomSum 1 x N`.
2. **Finite trigonometric binomial expansions and Taylor partial sums** (Section 4.1, eqs.
   `E6`–`E7`): `trigCosBinomSum`, `trigSinBinomSum`, `taylorCosPartialSum`,
   `taylorSinPartialSum`, de Moivre's binomial identities
   `Real.cos (n * x) = trigCosBinomSum n x` and `Real.sin (n * x) = trigSinBinomSum n x`, and
   uniform complex-exponential remainder bounds on `|v| ≤ (n + 1 : ℝ) / 2`.
3. **Hyperfinite trigonometric and Taylor sums** (Sections 4.3 and 4.5, eqs. `E10`–`E11`):
   `hyperTrigCosBinomSum`, `hyperTrigSinBinomSum`, `hyperTaylorCosSum`, `hyperTaylorSinSum`, and
   the transferred identities `starCos (hyperNatToHyperreal N * z) = hyperTrigCosBinomSum N z` and
   `starSin (hyperNatToHyperreal N * z) = hyperTrigSinBinomSum N z`.
4. **Euler's termwise asymptotic identity** (Section 4.5, eq. `E12`): for infinite `N : HyperNat`,
   finite `v : ℝ*`, and every `K : HyperNat` (both finite and infinite), with
   `z := v / hyperNatToHyperreal N`,
   `choose N K * (cos* z) ^ (N - K) * (sin* z) ^ K ≈ v ^ K / K!`.
5. **McKinzie–Tuckey hyperfinite sum closeness, Euler's series, and infinitesimal sum
   counterexample** (Section 4.5, eqs. `E13`–`E14`):
   `hyperTrigCosBinomSum N z ≈ hyperTaylorCosSum N v ≈ cos* v` and
   `hyperTrigSinBinomSum N z ≈ hyperTaylorSinSum N v ≈ sin* v`, standard-part identities
   `ArchimedeanClass.stdPart (hyperTaylorCosSum N v) = Real.cos v` and
   `ArchimedeanClass.stdPart (hyperTaylorSinSum N v) = Real.sin v` for real `v`, and the
   counterexample `hyperfinite_sum_of_infinitesimals_not_infinitesimal` showing that summing `N`
   copies of the infinitesimal `N⁻¹` yields `1`.

## Main declarations

### Finite and hyperfinite binomial theorems (Section 1, item (5) and Section 4.1)
* `binomSum`, `binomSum_def`, `binomSum_zero`, `add_pow_eq_binomSum`.
* `hyperBinomSum`, `hyperBinomSum_def`, `hyperBinomSum_ofSeq`, `hyperBinomSum_coe`,
  `hyperNatPow_add_eq_hyperBinomSum`, and `hyperNatPow_one_add_eq_hyperBinomSum`.

### Finite trigonometric binomial sums and Taylor partial sums (Section 4.1)
* `trigCosBinomSum`, `trigCosBinomSum_def`, `trigCosBinomSum_zero`, `trigSinBinomSum`,
  `trigSinBinomSum_def`, `trigSinBinomSum_zero`.
* `taylorCosPartialSum`, `taylorCosPartialSum_def`, `taylorCosPartialSum_zero`,
  `taylorCosPartialSum_apply_zero`, `taylorSinPartialSum`, `taylorSinPartialSum_def`,
  `taylorSinPartialSum_zero`, and `taylorSinPartialSum_apply_zero`.
* `cos_nat_mul_eq_trigCosBinomSum` (eq. `E6`) and `sin_nat_mul_eq_trigSinBinomSum` (eq. `E7`).
* `abs_cos_sub_taylorCosPartialSum_le` and `abs_sin_sub_taylorSinPartialSum_le`.

### Hyperfinite trigonometric and Taylor sums (Sections 4.3 and 4.5)
* `hyperTrigCosBinomSum`, `hyperTrigCosBinomSum_def`, `hyperTrigCosBinomSum_ofSeq`,
  `hyperTrigCosBinomSum_coe`, `hyperTrigSinBinomSum`, `hyperTrigSinBinomSum_def`,
  `hyperTrigSinBinomSum_ofSeq`, `hyperTrigSinBinomSum_coe`.
* `hyperTaylorCosSum`, `hyperTaylorCosSum_def`, `hyperTaylorCosSum_ofSeq`,
  `hyperTaylorCosSum_coe`, `hyperTaylorSinSum`, `hyperTaylorSinSum_def`,
  `hyperTaylorSinSum_ofSeq`, `hyperTaylorSinSum_coe`.
* `starCos_hyperNat_mul_eq` (eq. `E10`) and `starSin_hyperNat_mul_eq` (eq. `E11`).

### Euler's termwise asymptotic identity (Section 4.5, eq. `E12`)
* `hyperNatPow_starCos_sub_infinitelyClose_one`, `hyperNat_mul_starSin_pow_infinitelyClose`, and
  `euler_term_infinitelyClose` (eq. `E12`).

### McKinzie–Tuckey sum closeness, Euler's series, and infinitesimal sums (Section 4.5)
* `mckinzie_tuckey_cos_sum_infinitelyClose`, `mckinzie_tuckey_sin_sum_infinitelyClose`,
  `euler_cos_hyperfinite_series` (eq. `E13`), `euler_sin_hyperfinite_series` (eq. `E14`),
  `stdPart_hyperTaylorCosSum_eq_cos`, and `stdPart_hyperTaylorSinSum_eq_sin`.
* `hyperConstSum`, `hyperConstSum_def`, `hyperConstSum_ofSeq`, `hyperConstSum_eq_mul`, and
  `hyperfinite_sum_of_infinitesimals_not_infinitesimal`.

## Source correspondence

* Section 1, item (5) and Section 4.1 (`euler.tex:219, 430`): `binomSum`, `add_pow_eq_binomSum`,
  `hyperBinomSum`, `hyperNatPow_add_eq_hyperBinomSum`, and
  `hyperNatPow_one_add_eq_hyperBinomSum`.
* Section 4.1, eqs. `E6`–`E7` (`euler.tex:395-405`): `trigCosBinomSum`, `trigSinBinomSum`,
  `taylorCosPartialSum`, `taylorSinPartialSum`, `cos_nat_mul_eq_trigCosBinomSum`,
  `sin_nat_mul_eq_trigSinBinomSum`, `abs_cos_sub_taylorCosPartialSum_le`, and
  `abs_sin_sub_taylorSinPartialSum_le`.
* Sections 4.3 and 4.5, eqs. `E10`–`E11` (`euler.tex:518-525`): `hyperTrigCosBinomSum`,
  `hyperTrigSinBinomSum`, `hyperTaylorCosSum`, `hyperTaylorSinSum`, `starCos_hyperNat_mul_eq`,
  and `starSin_hyperNat_mul_eq`.
* Section 4.5, eq. `E12` (`euler.tex:528-531`): `hyperNatPow_starCos_sub_infinitelyClose_one`,
  `hyperNat_mul_starSin_pow_infinitelyClose`, and `euler_term_infinitelyClose`.
* Section 4.5, eqs. `E13`–`E14` (`euler.tex:532-548`): `mckinzie_tuckey_cos_sum_infinitelyClose`,
  `mckinzie_tuckey_sin_sum_infinitelyClose`, `euler_cos_hyperfinite_series`,
  `euler_sin_hyperfinite_series`, `stdPart_hyperTaylorCosSum_eq_cos`,
  `stdPart_hyperTaylorSinSum_eq_sin`, `hyperConstSum`, `hyperConstSum_eq_mul`, and
  `hyperfinite_sum_of_infinitesimals_not_infinitesimal`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2304_01353

open scoped Hyperreal Nat

noncomputable section

private theorem mem_infinitesimalSet_of_abs_le {x y : ℝ*}
    (hy : y ∈ infinitesimalSet ℝ*) (hxy : |x| ≤ |y|) : x ∈ infinitesimalSet ℝ* := by
  rw [mem_infinitesimalSet_iff] at hy ⊢
  exact fun n hn ↦ hxy.trans_lt (hy n hn)

private theorem coe_mem_finiteSet (c : ℝ) : (c : ℝ*) ∈ finiteSet ℝ* := by
  obtain ⟨n, hn⟩ := exists_nat_gt |c|
  rw [mem_finiteSet_iff]
  refine ⟨n, ?_⟩
  rw [← Hyperreal.coe_abs]
  exact Hyperreal.coe_lt_coe.2 hn

private theorem finiteSet_pow {x : ℝ*} (hx : x ∈ finiteSet ℝ*) :
    ∀ k : ℕ, x ^ k ∈ finiteSet ℝ*
  | 0 => by simpa using one_mem_finiteSet ℝ*
  | k + 1 => by rw [pow_succ]; exact finiteSet_mul_mem (finiteSet_pow hx k) hx

private theorem infinitelyClose_pow {a b : ℝ*} (hab : infinitelyClose a b)
    (ha : a ∈ finiteSet ℝ*) (hb : b ∈ finiteSet ℝ*) :
    ∀ k : ℕ, infinitelyClose (a ^ k) (b ^ k)
  | 0 => by simp only [pow_zero]; exact infinitelyClose_refl 1
  | k + 1 => by
      rw [pow_succ, pow_succ]
      exact infinitelyClose_mul_of_finite (infinitelyClose_pow hab ha hb k) hab
        (finiteSet_pow ha k) ha

private theorem ofSeq_abs_lt_of_lt_natCast {s : ℕ → ℝ} {M : ℕ}
    (h : |Hyperreal.ofSeq s| < (M : ℝ*)) :
    ∀ᶠ j in Filter.hyperfilter ℕ, |s j| < (M : ℝ) := by
  have habs : |Hyperreal.ofSeq s| = Hyperreal.ofSeq (fun j ↦ |s j|) := Filter.Germ.abs_def _
  have hM : (M : ℝ*) = Hyperreal.ofSeq (fun _ ↦ (M : ℝ)) := by
    rw [show (M : ℝ*) = ((M : ℝ) : ℝ*) by norm_cast]
    rfl
  rw [habs, hM, Hyperreal.ofSeq_lt_ofSeq] at h
  exact h

private theorem const_inv_hyperNat_mem_infinitesimalSet (C : ℝ) {n : ℕ → ℕ}
    (hN : hyperNatToHyperreal (HyperNat.ofSeq n) ∈ infiniteSet ℝ*) :
    Hyperreal.ofSeq (fun j ↦ (n j : ℝ)⁻¹ * C) ∈ infinitesimalSet ℝ* := by
  have heq :
      Hyperreal.ofSeq (fun j ↦ (n j : ℝ)⁻¹ * C) =
        (hyperNatToHyperreal (HyperNat.ofSeq n))⁻¹ * (C : ℝ*) := by
    rw [hyperNatToHyperreal_ofSeq]
    rfl
  rw [heq]
  exact infinitesimalSet_mul_finite_mem
    (inv_mem_nonzeroInfinitesimalSet_of_mem_infiniteSet hN).1 (coe_mem_finiteSet C)

private theorem infinitelyClose_of_ofSeq_abs_sub_le {f g b : ℕ → ℝ}
    (hb : Hyperreal.ofSeq b ∈ infinitesimalSet ℝ*)
    (hle : ∀ᶠ j in Filter.hyperfilter ℕ, |f j - g j| ≤ b j) :
    infinitelyClose (Hyperreal.ofSeq f) (Hyperreal.ofSeq g) := by
  rw [infinitelyClose_def]
  refine mem_infinitesimalSet_of_abs_le hb ?_
  have h1 : |Hyperreal.ofSeq f - Hyperreal.ofSeq g| =
      Hyperreal.ofSeq (fun j ↦ |f j - g j|) := rfl
  rw [h1]
  exact (Hyperreal.ofSeq_le_ofSeq.2 hle).trans (le_abs_self _)

private theorem exists_finiteSet_pos_nat_bound {v : ℝ*} (hv : v ∈ finiteSet ℝ*) :
    ∃ M : ℕ, 1 ≤ M ∧ |v| < (M : ℝ*) := by
  obtain ⟨M, hM⟩ := mem_finiteSet_iff.1 hv
  exact ⟨max M 1, le_max_right M 1, hM.trans_le (by exact_mod_cast le_max_left M 1)⟩

private theorem sum_range_even_odd {α : Type*} [AddCommMonoid α] (f : ℕ → α) :
    ∀ n : ℕ,
      ∑ k ∈ Finset.range (n + 1), f k =
        (∑ m ∈ Finset.range (n / 2 + 1), f (2 * m)) +
          (∑ m ∈ Finset.range ((n + 1) / 2), f (2 * m + 1))
  | 0 => by simp
  | n + 1 => by
      rw [Finset.sum_range_succ, sum_range_even_odd f n]
      rcases Nat.even_or_odd (n + 1) with ⟨m, hm⟩ | ⟨m, hm⟩
      · obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
        have h1 : (n + 1) / 2 + 1 = (n / 2 + 1) + 1 := by omega
        have h2 : (n + 1 + 1) / 2 = (n + 1) / 2 := by omega
        have h3 : 2 * (n / 2 + 1) = n + 1 := by omega
        rw [h1, h2]
        conv_rhs => arg 1; rw [Finset.sum_range_succ, h3]
        abel
      · have h1 : (n + 1) / 2 + 1 = n / 2 + 1 := by omega
        have h2 : (n + 1 + 1) / 2 = (n + 1) / 2 + 1 := by omega
        have h3 : 2 * ((n + 1) / 2) + 1 = n + 1 := by omega
        rw [h1, h2]
        conv_rhs => arg 2; rw [Finset.sum_range_succ, h3]
        abel

private theorem re_ofReal_add_I_mul_ofReal (a b : ℝ) :
    ((a : ℂ) + Complex.I * (b : ℂ)).re = a := by simp

private theorem im_ofReal_add_I_mul_ofReal (a b : ℝ) :
    ((a : ℂ) + Complex.I * (b : ℂ)).im = b := by simp

private theorem abs_re_le_norm (z : ℂ) : |z.re| ≤ ‖z‖ := by
  rw [← abs_of_nonneg (norm_nonneg z), ← sq_le_sq, Complex.sq_norm, Complex.normSq_apply]
  nlinarith [sq_nonneg z.im]

private theorem abs_im_le_norm (z : ℂ) : |z.im| ≤ ‖z‖ := by
  rw [← abs_of_nonneg (norm_nonneg z), ← sq_le_sq, Complex.sq_norm, Complex.normSq_apply]
  nlinarith [sq_nonneg z.re]

private theorem factorial_mul_pow_le_add (M : ℕ) :
    ∀ m : ℕ, (2 * M)! * (2 * M) ^ m ≤ (2 * M + m)!
  | 0 => by simp
  | m + 1 => by
      rw [← add_assoc, Nat.factorial_succ, pow_succ]
      calc
        (2 * M)! * ((2 * M) ^ m * (2 * M)) = (2 * M) * ((2 * M)! * (2 * M) ^ m) := by ring
        _ ≤ (2 * M + m + 1) * (2 * M + m)! :=
            Nat.mul_le_mul (by omega) (factorial_mul_pow_le_add M m)

private theorem pow_div_factorial_tail_le {M k : ℕ} (hM : 1 ≤ M) (hk : 2 * M ≤ k) :
    (M : ℝ) ^ k / (k ! : ℝ) ≤
      ((M : ℝ) ^ (2 * M) / ((2 * M)! : ℝ)) / ((k - 2 * M + 1 : ℕ) : ℝ) := by
  obtain ⟨m, rfl⟩ : ∃ m, k = 2 * M + m := ⟨k - 2 * M, by omega⟩
  have hsub : 2 * M + m - 2 * M + 1 = m + 1 := by omega
  rw [hsub]
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hfac_pos : (0 : ℝ) < ((2 * M)! : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
  have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
  have hfac_le : ((2 * M)! : ℝ) * (2 * (M : ℝ)) ^ m ≤ ((2 * M + m)! : ℝ) := by
    exact_mod_cast factorial_mul_pow_le_add M m
  have hbern : ((m + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ m := by
    have hb := one_add_mul_le_pow (by norm_num : (-2 : ℝ) ≤ 1) m
    have h12 : (1 + (1 : ℝ)) = 2 := by norm_num
    rw [h12] at hb
    push_cast
    linarith
  have hden2 : ((2 * M)! : ℝ) * ((m + 1 : ℕ) : ℝ) * (M : ℝ) ^ m ≤ ((2 * M + m)! : ℝ) := by
    calc
      ((2 * M)! : ℝ) * ((m + 1 : ℕ) : ℝ) * (M : ℝ) ^ m
          ≤ ((2 * M)! : ℝ) * (2 : ℝ) ^ m * (M : ℝ) ^ m := by gcongr
      _ = ((2 * M)! : ℝ) * (2 * (M : ℝ)) ^ m := by rw [mul_pow]; ring
      _ ≤ ((2 * M + m)! : ℝ) := hfac_le
  have hden2_pos : (0 : ℝ) < ((2 * M)! : ℝ) * ((m + 1 : ℕ) : ℝ) * (M : ℝ) ^ m := by positivity
  calc
    (M : ℝ) ^ (2 * M + m) / ((2 * M + m)! : ℝ)
        ≤ (M : ℝ) ^ (2 * M + m) / (((2 * M)! : ℝ) * ((m + 1 : ℕ) : ℝ) * (M : ℝ) ^ m) :=
          div_le_div_of_nonneg_left (by positivity) hden2_pos hden2
    _ = ((M : ℝ) ^ (2 * M) / ((2 * M)! : ℝ)) / ((m + 1 : ℕ) : ℝ) := by
          rw [pow_add]
          field_simp

section HyperfiniteBinomialTheorem

/-- Finite binomial expansion sum `∑ k ∈ Finset.range (n + 1), choose n k * a ^ (n - k) * b ^ k`
(`euler.tex:219, 430`). -/
def binomSum (a b : ℝ) (n : ℕ) : ℝ :=
  ∑ k ∈ Finset.range (n + 1), (Nat.choose n k : ℝ) * a ^ (n - k) * b ^ k

theorem binomSum_def (a b : ℝ) (n : ℕ) :
    binomSum a b n =
      ∑ k ∈ Finset.range (n + 1), (Nat.choose n k : ℝ) * a ^ (n - k) * b ^ k := rfl

@[simp, grind =]
theorem binomSum_zero (a b : ℝ) : binomSum a b 0 = 1 := by simp [binomSum_def]

/-- Finite binomial theorem `(a + b) ^ n = binomSum a b n` (`euler.tex:219, 430`). -/
theorem add_pow_eq_binomSum (a b : ℝ) (n : ℕ) : (a + b) ^ n = binomSum a b n := by
  rw [add_comm, add_pow, binomSum_def]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  ring

/-- Hyperfinite binomial sum for `(a + b) ^ N` (`euler.tex:219, 430`). -/
def hyperBinomSum (a b : ℝ*) (N : HyperNat) : ℝ* :=
  Filter.Germ.map₂ (fun (ab : ℝ × ℝ) (n : ℕ) ↦ binomSum ab.1 ab.2 n)
    (Filter.Germ.map₂ Prod.mk a b) N

theorem hyperBinomSum_def (a b : ℝ*) (N : HyperNat) :
    hyperBinomSum a b N =
      Filter.Germ.map₂ (fun (ab : ℝ × ℝ) (n : ℕ) ↦ binomSum ab.1 ab.2 n)
        (Filter.Germ.map₂ Prod.mk a b) N := rfl

@[simp, grind =]
theorem hyperBinomSum_ofSeq (r s : ℕ → ℝ) (n : ℕ → ℕ) :
    hyperBinomSum (Hyperreal.ofSeq r) (Hyperreal.ofSeq s) (HyperNat.ofSeq n) =
      Hyperreal.ofSeq (fun j ↦ binomSum (r j) (s j) (n j)) := rfl

theorem hyperBinomSum_coe (a b : ℝ) (n : ℕ) :
    hyperBinomSum (a : ℝ*) (b : ℝ*) (n : HyperNat) = (binomSum a b n : ℝ*) := rfl

/-- Hyperfinite binomial theorem `(a + b) ^ N = hyperBinomSum a b N` (`euler.tex:219, 430`). -/
theorem hyperNatPow_add_eq_hyperBinomSum (a b : ℝ*) (N : HyperNat) :
    hyperNatPow (a + b) N = hyperBinomSum a b N := by
  obtain ⟨r, rfl⟩ := Hyperreal.ofSeq_surjective a
  obtain ⟨s, rfl⟩ := Hyperreal.ofSeq_surjective b
  obtain ⟨n, rfl⟩ := HyperNat.ofSeq_surjective N
  rw [show Hyperreal.ofSeq r + Hyperreal.ofSeq s = Hyperreal.ofSeq (fun j ↦ r j + s j) from rfl,
    hyperNatPow_ofSeq, hyperBinomSum_ofSeq, hyperreal_ofSeq_eq_iff]
  exact Filter.Eventually.of_forall fun j ↦ add_pow_eq_binomSum (r j) (s j) (n j)

/-- Hyperfinite binomial expansion `(1 + x) ^ N = hyperBinomSum 1 x N` (`euler.tex:219`). -/
theorem hyperNatPow_one_add_eq_hyperBinomSum (x : ℝ*) (N : HyperNat) :
    hyperNatPow (1 + x) N = hyperBinomSum 1 x N :=
  hyperNatPow_add_eq_hyperBinomSum 1 x N

end HyperfiniteBinomialTheorem

section FiniteTrigAndTaylorSums

/-- Finite binomial sum for `cos (n * x)` (`euler.tex:397`, eq. `E6`). -/
def trigCosBinomSum (n : ℕ) (x : ℝ) : ℝ :=
  ∑ m ∈ Finset.range (n / 2 + 1),
    (-1 : ℝ) ^ m * (Nat.choose n (2 * m) : ℝ) * Real.cos x ^ (n - 2 * m) * Real.sin x ^ (2 * m)

theorem trigCosBinomSum_def (n : ℕ) (x : ℝ) :
    trigCosBinomSum n x =
      ∑ m ∈ Finset.range (n / 2 + 1),
        (-1 : ℝ) ^ m * (Nat.choose n (2 * m) : ℝ) *
          Real.cos x ^ (n - 2 * m) * Real.sin x ^ (2 * m) := rfl

@[simp, grind =]
theorem trigCosBinomSum_zero (x : ℝ) : trigCosBinomSum 0 x = 1 := by simp [trigCosBinomSum_def]

/-- Finite binomial sum for `sin (n * x)` (`euler.tex:403`, eq. `E7`). -/
def trigSinBinomSum (n : ℕ) (x : ℝ) : ℝ :=
  ∑ m ∈ Finset.range ((n + 1) / 2),
    (-1 : ℝ) ^ m * (Nat.choose n (2 * m + 1) : ℝ) *
      Real.cos x ^ (n - (2 * m + 1)) * Real.sin x ^ (2 * m + 1)

theorem trigSinBinomSum_def (n : ℕ) (x : ℝ) :
    trigSinBinomSum n x =
      ∑ m ∈ Finset.range ((n + 1) / 2),
        (-1 : ℝ) ^ m * (Nat.choose n (2 * m + 1) : ℝ) *
          Real.cos x ^ (n - (2 * m + 1)) * Real.sin x ^ (2 * m + 1) := rfl

@[simp, grind =]
theorem trigSinBinomSum_zero (x : ℝ) : trigSinBinomSum 0 x = 0 := by simp [trigSinBinomSum_def]

/-- Partial Taylor polynomial for `cos v` up to degree `n` (`euler.tex:413, 533`). -/
def taylorCosPartialSum (n : ℕ) (v : ℝ) : ℝ :=
  ∑ m ∈ Finset.range (n / 2 + 1), (-1 : ℝ) ^ m * v ^ (2 * m) / ((2 * m)! : ℝ)

theorem taylorCosPartialSum_def (n : ℕ) (v : ℝ) :
    taylorCosPartialSum n v =
      ∑ m ∈ Finset.range (n / 2 + 1), (-1 : ℝ) ^ m * v ^ (2 * m) / ((2 * m)! : ℝ) := rfl

@[simp, grind =]
theorem taylorCosPartialSum_zero (v : ℝ) : taylorCosPartialSum 0 v = 1 := by
  simp [taylorCosPartialSum_def]

@[simp, grind =]
theorem taylorCosPartialSum_apply_zero (n : ℕ) : taylorCosPartialSum n 0 = 1 := by
  rw [taylorCosPartialSum_def, Finset.sum_range_succ']
  simp

/-- Partial Taylor polynomial for `sin v` up to degree `n` (`euler.tex:414, 534`). -/
def taylorSinPartialSum (n : ℕ) (v : ℝ) : ℝ :=
  ∑ m ∈ Finset.range ((n + 1) / 2), (-1 : ℝ) ^ m * v ^ (2 * m + 1) / ((2 * m + 1)! : ℝ)

theorem taylorSinPartialSum_def (n : ℕ) (v : ℝ) :
    taylorSinPartialSum n v =
      ∑ m ∈ Finset.range ((n + 1) / 2), (-1 : ℝ) ^ m * v ^ (2 * m + 1) / ((2 * m + 1)! : ℝ) := rfl

@[simp, grind =]
theorem taylorSinPartialSum_zero (v : ℝ) : taylorSinPartialSum 0 v = 0 := by
  simp [taylorSinPartialSum_def]

@[simp, grind =]
theorem taylorSinPartialSum_apply_zero (n : ℕ) : taylorSinPartialSum n 0 = 0 := by
  simp [taylorSinPartialSum_def]

private theorem deMoivre_complex_eq_trigBinomSums (n : ℕ) (x : ℝ) :
    (Real.cos (n * x) : ℂ) + Complex.I * (Real.sin (n * x) : ℂ) =
      (trigCosBinomSum n x : ℂ) + Complex.I * (trigSinBinomSum n x : ℂ) := by
  have hdm := euler_deMoivre_plus n (x : ℂ)
  have hrhs :
      Complex.cos ((n : ℂ) * (x : ℂ)) + Complex.I * Complex.sin ((n : ℂ) * (x : ℂ)) =
        (Real.cos (n * x) : ℂ) + Complex.I * (Real.sin (n * x) : ℂ) := by
    have hmul : (n : ℂ) * (x : ℂ) = (((n : ℝ) * x : ℝ) : ℂ) := by push_cast; rfl
    rw [hmul, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  have hlhs :
      (Complex.cos (x : ℂ) + Complex.I * Complex.sin (x : ℂ)) ^ n =
        (trigCosBinomSum n x : ℂ) + Complex.I * (trigSinBinomSum n x : ℂ) := by
    rw [← Complex.ofReal_cos, ← Complex.ofReal_sin, add_comm]
    rw [(Commute.all (Complex.I * (Real.sin x : ℂ)) (Real.cos x : ℂ)).add_pow n]
    rw [sum_range_even_odd]
    congr 1
    · rw [trigCosBinomSum_def, Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      have hI : Complex.I ^ (2 * m) = (-1 : ℂ) ^ m := by rw [pow_mul, Complex.I_sq]
      rw [mul_pow, hI]; push_cast; ring
    · rw [trigSinBinomSum_def, Complex.ofReal_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      have hI : Complex.I ^ (2 * m + 1) = Complex.I * (-1 : ℂ) ^ m := by
        rw [pow_add, pow_one, pow_mul, Complex.I_sq, mul_comm]
      rw [mul_pow, hI]; push_cast; ring
  exact hrhs.symm.trans (hdm.symm.trans hlhs)

/-- Euler's finite binomial expansion for `cos (n * x)` (`euler.tex:397`, eq. `E6`). -/
theorem cos_nat_mul_eq_trigCosBinomSum (n : ℕ) (x : ℝ) :
    Real.cos (n * x) = trigCosBinomSum n x := by
  have h := congrArg Complex.re (deMoivre_complex_eq_trigBinomSums n x)
  rwa [re_ofReal_add_I_mul_ofReal, re_ofReal_add_I_mul_ofReal] at h

/-- Euler's finite binomial expansion for `sin (n * x)` (`euler.tex:403`, eq. `E7`). -/
theorem sin_nat_mul_eq_trigSinBinomSum (n : ℕ) (x : ℝ) :
    Real.sin (n * x) = trigSinBinomSum n x := by
  have h := congrArg Complex.im (deMoivre_complex_eq_trigBinomSums n x)
  rwa [im_ofReal_add_I_mul_ofReal, im_ofReal_add_I_mul_ofReal] at h

private theorem exp_I_mul_sub_taylor_bound {n : ℕ} {v : ℝ} (hv : |v| ≤ (n + 1 : ℝ) / 2) :
    ‖Complex.exp (Complex.I * (v : ℂ)) -
        ∑ k ∈ Finset.range (n + 1), (Complex.I * (v : ℂ)) ^ k / (k ! : ℂ)‖ ≤
      |v| ^ (n + 1) / ((n + 1)! : ℝ) * 2 := by
  have hnorm : ‖Complex.I * (v : ℂ)‖ = |v| := by
    rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
  have hdiv : ‖Complex.I * (v : ℂ)‖ / ((n + 1).succ : ℝ) ≤ 1 / 2 := by
    rw [hnorm]
    have hsucc : ((n + 1).succ : ℝ) = (n : ℝ) + 2 := by push_cast; ring
    rw [hsucc, div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 2)]
    linarith
  simpa [hnorm] using Complex.exp_bound' hdiv

private theorem exp_I_mul_sub_taylor_eq (n : ℕ) (v : ℝ) :
    Complex.exp (Complex.I * (v : ℂ)) -
        ∑ k ∈ Finset.range (n + 1), (Complex.I * (v : ℂ)) ^ k / (k ! : ℂ) =
      ((Real.cos v - taylorCosPartialSum n v : ℝ) : ℂ) +
        Complex.I * ((Real.sin v - taylorSinPartialSum n v : ℝ) : ℂ) := by
  rw [euler_exp_I_mul (v : ℂ), ← Complex.ofReal_cos, ← Complex.ofReal_sin, sum_range_even_odd]
  have heven :
      ∑ m ∈ Finset.range (n / 2 + 1), (Complex.I * (v : ℂ)) ^ (2 * m) / ((2 * m)! : ℂ) =
        (taylorCosPartialSum n v : ℂ) := by
    rw [taylorCosPartialSum_def, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    have hI : Complex.I ^ (2 * m) = (-1 : ℂ) ^ m := by rw [pow_mul, Complex.I_sq]
    rw [mul_pow, hI]; push_cast; ring
  have hodd :
      ∑ m ∈ Finset.range ((n + 1) / 2),
          (Complex.I * (v : ℂ)) ^ (2 * m + 1) / ((2 * m + 1)! : ℂ) =
        Complex.I * (taylorSinPartialSum n v : ℂ) := by
    rw [taylorSinPartialSum_def, Complex.ofReal_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    have hI : Complex.I ^ (2 * m + 1) = Complex.I * (-1 : ℂ) ^ m := by
      rw [pow_add, pow_one, pow_mul, Complex.I_sq, mul_comm]
    rw [mul_pow, hI]; push_cast; ring
  rw [heven, hodd]; push_cast; ring

/-- Uniform Taylor remainder bound for `Real.cos v` when `|v| ≤ (n + 1 : ℝ) / 2`. -/
theorem abs_cos_sub_taylorCosPartialSum_le {n : ℕ} {v : ℝ} (hv : |v| ≤ (n + 1 : ℝ) / 2) :
    |Real.cos v - taylorCosPartialSum n v| ≤ |v| ^ (n + 1) / ((n + 1)! : ℝ) * 2 := by
  have hb := exp_I_mul_sub_taylor_bound hv
  rw [exp_I_mul_sub_taylor_eq] at hb
  have hre := abs_re_le_norm
    (((Real.cos v - taylorCosPartialSum n v : ℝ) : ℂ) +
      Complex.I * ((Real.sin v - taylorSinPartialSum n v : ℝ) : ℂ))
  rw [re_ofReal_add_I_mul_ofReal] at hre
  exact hre.trans hb

/-- Uniform Taylor remainder bound for `Real.sin v` when `|v| ≤ (n + 1 : ℝ) / 2`. -/
theorem abs_sin_sub_taylorSinPartialSum_le {n : ℕ} {v : ℝ} (hv : |v| ≤ (n + 1 : ℝ) / 2) :
    |Real.sin v - taylorSinPartialSum n v| ≤ |v| ^ (n + 1) / ((n + 1)! : ℝ) * 2 := by
  have hb := exp_I_mul_sub_taylor_bound hv
  rw [exp_I_mul_sub_taylor_eq] at hb
  have him := abs_im_le_norm
    (((Real.cos v - taylorCosPartialSum n v : ℝ) : ℂ) +
      Complex.I * ((Real.sin v - taylorSinPartialSum n v : ℝ) : ℂ))
  rw [im_ofReal_add_I_mul_ofReal] at him
  exact him.trans hb

end FiniteTrigAndTaylorSums

section HyperfiniteTrigAndTaylorSums

/-- Hyperfinite binomial sum for `cos* (N * z)` (`euler.tex:523`, eq. `E10`). -/
def hyperTrigCosBinomSum (N : HyperNat) (z : ℝ*) : ℝ* := Filter.Germ.map₂ trigCosBinomSum N z
theorem hyperTrigCosBinomSum_def (N : HyperNat) (z : ℝ*) :
    hyperTrigCosBinomSum N z = Filter.Germ.map₂ trigCosBinomSum N z := rfl
@[simp, grind =] theorem hyperTrigCosBinomSum_ofSeq (n : ℕ → ℕ) (r : ℕ → ℝ) :
    hyperTrigCosBinomSum (HyperNat.ofSeq n) (Hyperreal.ofSeq r) =
      Hyperreal.ofSeq (fun j ↦ trigCosBinomSum (n j) (r j)) := rfl
theorem hyperTrigCosBinomSum_coe (n : ℕ) (r : ℝ) :
    hyperTrigCosBinomSum (n : HyperNat) (r : ℝ*) = (trigCosBinomSum n r : ℝ*) := rfl

/-- Hyperfinite binomial sum for `sin* (N * z)` (`euler.tex:524`, eq. `E11`). -/
def hyperTrigSinBinomSum (N : HyperNat) (z : ℝ*) : ℝ* := Filter.Germ.map₂ trigSinBinomSum N z
theorem hyperTrigSinBinomSum_def (N : HyperNat) (z : ℝ*) :
    hyperTrigSinBinomSum N z = Filter.Germ.map₂ trigSinBinomSum N z := rfl
@[simp, grind =] theorem hyperTrigSinBinomSum_ofSeq (n : ℕ → ℕ) (r : ℕ → ℝ) :
    hyperTrigSinBinomSum (HyperNat.ofSeq n) (Hyperreal.ofSeq r) =
      Hyperreal.ofSeq (fun j ↦ trigSinBinomSum (n j) (r j)) := rfl
theorem hyperTrigSinBinomSum_coe (n : ℕ) (r : ℝ) :
    hyperTrigSinBinomSum (n : HyperNat) (r : ℝ*) = (trigSinBinomSum n r : ℝ*) := rfl

/-- Hyperfinite Taylor sum for `cos* v` (`euler.tex:533`, eq. `E13`). -/
def hyperTaylorCosSum (N : HyperNat) (v : ℝ*) : ℝ* := Filter.Germ.map₂ taylorCosPartialSum N v
theorem hyperTaylorCosSum_def (N : HyperNat) (v : ℝ*) :
    hyperTaylorCosSum N v = Filter.Germ.map₂ taylorCosPartialSum N v := rfl
@[simp, grind =] theorem hyperTaylorCosSum_ofSeq (n : ℕ → ℕ) (r : ℕ → ℝ) :
    hyperTaylorCosSum (HyperNat.ofSeq n) (Hyperreal.ofSeq r) =
      Hyperreal.ofSeq (fun j ↦ taylorCosPartialSum (n j) (r j)) := rfl
theorem hyperTaylorCosSum_coe (n : ℕ) (r : ℝ) :
    hyperTaylorCosSum (n : HyperNat) (r : ℝ*) = (taylorCosPartialSum n r : ℝ*) := rfl

/-- Hyperfinite Taylor sum for `sin* v` (`euler.tex:534`, eq. `E14`). -/
def hyperTaylorSinSum (N : HyperNat) (v : ℝ*) : ℝ* := Filter.Germ.map₂ taylorSinPartialSum N v
theorem hyperTaylorSinSum_def (N : HyperNat) (v : ℝ*) :
    hyperTaylorSinSum N v = Filter.Germ.map₂ taylorSinPartialSum N v := rfl
@[simp, grind =] theorem hyperTaylorSinSum_ofSeq (n : ℕ → ℕ) (r : ℕ → ℝ) :
    hyperTaylorSinSum (HyperNat.ofSeq n) (Hyperreal.ofSeq r) =
      Hyperreal.ofSeq (fun j ↦ taylorSinPartialSum (n j) (r j)) := rfl
theorem hyperTaylorSinSum_coe (n : ℕ) (r : ℝ) :
    hyperTaylorSinSum (n : HyperNat) (r : ℝ*) = (taylorSinPartialSum n r : ℝ*) := rfl

/-- Hyperfinite cosine binomial identity (`euler.tex:523`, eq. `E10`). -/
theorem starCos_hyperNat_mul_eq (N : HyperNat) (z : ℝ*) :
    starCos (hyperNatToHyperreal N * z) = hyperTrigCosBinomSum N z := by
  obtain ⟨n, rfl⟩ := HyperNat.ofSeq_surjective N
  obtain ⟨r, rfl⟩ := Hyperreal.ofSeq_surjective z
  rw [hyperNatToHyperreal_ofSeq,
    show Hyperreal.ofSeq (fun j ↦ (n j : ℝ)) * Hyperreal.ofSeq r =
      Hyperreal.ofSeq (fun j ↦ (n j : ℝ) * r j) from rfl,
    starCos_ofSeq, hyperTrigCosBinomSum_ofSeq, hyperreal_ofSeq_eq_iff]
  exact Filter.Eventually.of_forall fun j ↦ cos_nat_mul_eq_trigCosBinomSum (n j) (r j)

/-- Hyperfinite sine binomial identity (`euler.tex:524`, eq. `E11`). -/
theorem starSin_hyperNat_mul_eq (N : HyperNat) (z : ℝ*) :
    starSin (hyperNatToHyperreal N * z) = hyperTrigSinBinomSum N z := by
  obtain ⟨n, rfl⟩ := HyperNat.ofSeq_surjective N
  obtain ⟨r, rfl⟩ := Hyperreal.ofSeq_surjective z
  rw [hyperNatToHyperreal_ofSeq,
    show Hyperreal.ofSeq (fun j ↦ (n j : ℝ)) * Hyperreal.ofSeq r =
      Hyperreal.ofSeq (fun j ↦ (n j : ℝ) * r j) from rfl,
    starSin_ofSeq, hyperTrigSinBinomSum_ofSeq, hyperreal_ofSeq_eq_iff]
  exact Filter.Eventually.of_forall fun j ↦ sin_nat_mul_eq_trigSinBinomSum (n j) (r j)

end HyperfiniteTrigAndTaylorSums

section EulerTermwiseAsymptotics

private theorem real_cos_sub_pow_bound {n k : ℕ} (hn : 1 ≤ n) {x : ℝ}
    (hx : x ^ 2 ≤ 2 * (n : ℝ) ^ 2) :
    |Real.cos (x / (n : ℝ)) ^ (n - k) - 1| ≤ x ^ 2 / (2 * (n : ℝ)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  let t : ℝ := (x / (n : ℝ)) ^ 2 / 2
  have ht_nonneg : 0 ≤ t := by positivity
  have ht_eq : t = x ^ 2 / (2 * (n : ℝ) ^ 2) := by dsimp [t]; ring
  have ht_le_one : t ≤ 1 := by rw [ht_eq, div_le_one (by positivity)]; exact hx
  have h1t_nonneg : 0 ≤ 1 - t := sub_nonneg.mpr ht_le_one
  have h1t_le_cos : 1 - t ≤ Real.cos (x / (n : ℝ)) := Real.one_sub_sq_div_two_le_cos
  have hcos_le_one : Real.cos (x / (n : ℝ)) ≤ 1 := Real.cos_le_one _
  have hpow_le_one : Real.cos (x / (n : ℝ)) ^ (n - k) ≤ 1 :=
    (pow_le_pow_left₀ (h1t_nonneg.trans h1t_le_cos) hcos_le_one (n - k)).trans_eq (one_pow _)
  have hpow_ge_bern : 1 - ((n - k : ℕ) : ℝ) * t ≤ Real.cos (x / (n : ℝ)) ^ (n - k) := by
    have hbern := one_add_mul_le_pow (by linarith : -2 ≤ -t) (n - k)
    rw [← sub_eq_add_neg] at hbern
    have hpow1 : (1 - t) ^ (n - k) ≤ Real.cos (x / (n : ℝ)) ^ (n - k) :=
      pow_le_pow_left₀ h1t_nonneg h1t_le_cos (n - k)
    linarith
  have hmul_le : ((n - k : ℕ) : ℝ) * t ≤ x ^ 2 / (2 * (n : ℝ)) := by
    have hnk : ((n - k : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n k
    calc
      ((n - k : ℕ) : ℝ) * t ≤ (n : ℝ) * t := by gcongr
      _ = (n : ℝ) * (x ^ 2 / (2 * (n : ℝ) ^ 2)) := by rw [ht_eq]
      _ = x ^ 2 / (2 * (n : ℝ)) := by field_simp
  rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hpow_le_one)]
  linarith

/-- For infinite `N : HyperNat`, finite `v : ℝ*`, and any `k : ℕ`,
`(cos* (v / N)) ^ (N - k) ≈ 1`. -/
theorem hyperNatPow_starCos_sub_infinitelyClose_one {N : HyperNat}
    (hN : hyperNatToHyperreal N ∈ infiniteSet ℝ*) {v : ℝ*} (hv : v ∈ finiteSet ℝ*) (k : ℕ) :
    infinitelyClose
      (hyperNatPow (starCos (v / hyperNatToHyperreal N)) (hyperNatSub N (k : HyperNat))) 1 := by
  obtain ⟨M₁, _, hv_lt⟩ := exists_finiteSet_pos_nat_bound hv
  have hM₁_lt_N : (M₁ : HyperNat) < N := (hyperNat_infinite_iff_forall_nat_lt N).1 hN M₁
  obtain ⟨n, rfl⟩ := HyperNat.ofSeq_surjective N
  obtain ⟨s, rfl⟩ := Hyperreal.ofSeq_surjective v
  have hs_ev := ofSeq_abs_lt_of_lt_natCast hv_lt
  have hn_ev : ∀ᶠ j in Filter.hyperfilter ℕ, M₁ < n j := by
    rw [HyperNat.ofSeq_natCast, HyperNat.ofSeq_lt_iff] at hM₁_lt_N
    exact hM₁_lt_N
  have hrhs_inf := const_inv_hyperNat_mem_infinitesimalSet ((M₁ : ℝ) ^ 2) hN
  rw [hyperNatToHyperreal_ofSeq]
  have hdiv : Hyperreal.ofSeq s / Hyperreal.ofSeq (fun j ↦ (n j : ℝ)) =
      Hyperreal.ofSeq (fun j ↦ s j / (n j : ℝ)) := rfl
  rw [hdiv, starCos_ofSeq, HyperNat.ofSeq_natCast k, hyperNatSub_ofSeq, hyperNatPow_ofSeq,
    show (1 : ℝ*) = Hyperreal.ofSeq (fun _ ↦ 1) from rfl]
  refine infinitelyClose_of_ofSeq_abs_sub_le hrhs_inf ?_
  exact (hs_ev.and hn_ev).mono fun j ⟨hsj, hnj⟩ ↦ by
    have hn_pos : (0 : ℝ) < (n j : ℝ) := Nat.cast_pos.mpr (by omega)
    have hsq : s j ^ 2 ≤ (M₁ : ℝ) ^ 2 := by nlinarith [sq_abs (s j), abs_nonneg (s j)]
    have hsq2 : s j ^ 2 ≤ 2 * (n j : ℝ) ^ 2 := by
      have hmn : (M₁ : ℝ) ≤ (n j : ℝ) := by exact_mod_cast hnj.le
      nlinarith [sq_nonneg (M₁ : ℝ), sq_nonneg (n j : ℝ)]
    calc
      |Real.cos (s j / (n j : ℝ)) ^ (n j - k) - 1|
          ≤ s j ^ 2 / (2 * (n j : ℝ)) := real_cos_sub_pow_bound (by omega) hsq2
      _ ≤ (M₁ : ℝ) ^ 2 / (n j : ℝ) := by
          rw [div_le_div_iff₀ (by positivity) hn_pos]
          nlinarith [sq_nonneg (M₁ : ℝ)]
      _ = (n j : ℝ)⁻¹ * (M₁ : ℝ) ^ 2 := div_eq_inv_mul _ _

/-- For infinite `N : HyperNat`, finite `v : ℝ*`, and any `k : ℕ`,
`(N * sin* (v / N)) ^ k ≈ v ^ k`. -/
theorem hyperNat_mul_starSin_pow_infinitelyClose {N : HyperNat}
    (hN : hyperNatToHyperreal N ∈ infiniteSet ℝ*) {v : ℝ*} (hv : v ∈ finiteSet ℝ*) (k : ℕ) :
    infinitelyClose
      ((hyperNatToHyperreal N * starSin (v / hyperNatToHyperreal N)) ^ k) (v ^ k) := by
  by_cases hv0 : v = 0
  · subst hv0
    have hsin0 : starSin (0 / hyperNatToHyperreal N) = 0 := by
      rw [zero_div, ← Hyperreal.coe_zero, starSin_coe, Real.sin_zero]
    rw [hsin0, mul_zero]
    exact infinitelyClose_refl (0 ^ k)
  · have hN0 : hyperNatToHyperreal N ≠ 0 := ne_zero_of_mem_infiniteSet hN
    let z : ℝ* := v / hyperNatToHyperreal N
    have hz_inf : z ∈ infinitesimalSet ℝ* := by
      rw [show z = (hyperNatToHyperreal N)⁻¹ * v by dsimp [z]; ring]
      exact infinitesimalSet_mul_finite_mem
        (inv_mem_nonzeroInfinitesimalSet_of_mem_infiniteSet hN).1 hv
    have hdiv := starSin_div_infinitelyClose_one ⟨hz_inf, div_ne_zero hv0 hN0⟩
    have hdiv_fin : starSin z / z ∈ finiteSet ℝ* := by
      rw [show starSin z / z = 1 + (starSin z / z - 1) by ring]
      exact finiteSet_add_mem (one_mem_finiteSet ℝ*) (infinitesimalSet_subset_finiteSet ℝ* hdiv)
    have heq : hyperNatToHyperreal N * starSin z = v * (starSin z / z) := by
      dsimp [z]; field_simp
    have hmul : infinitelyClose (hyperNatToHyperreal N * starSin z) v := by
      rw [heq]
      have h := infinitelyClose_mul_of_finite (infinitelyClose_refl v) hdiv hv hdiv_fin
      rwa [mul_one] at h
    have ha_fin : hyperNatToHyperreal N * starSin z ∈ finiteSet ℝ* := by
      rw [show hyperNatToHyperreal N * starSin z =
        v + (hyperNatToHyperreal N * starSin z - v) by ring]
      exact finiteSet_add_mem hv (infinitesimalSet_subset_finiteSet ℝ* hmul)
    exact infinitelyClose_pow hmul ha_fin hv k

private theorem nat_choose_div_pow_le_local {n k : ℕ} (hn : 1 ≤ n) :
    ((Nat.choose n k : ℕ) : ℝ) / (n : ℝ) ^ k ≤ (k ! : ℝ)⁻¹ := by
  rcases lt_or_ge n k with hnk | hkn
  · rw [Nat.choose_eq_zero_of_lt hnk, Nat.cast_zero, zero_div]; positivity
  · have hdesc : Nat.descFactorial n k ≤ n ^ k := by
      rw [Nat.descFactorial_eq_prod_range]
      calc
        ∏ i ∈ Finset.range k, (n - i) ≤ ∏ _ ∈ Finset.range k, n :=
          Finset.prod_le_prod fun i _ ↦ Nat.sub_le n i
        _ = n ^ k := by simp
    have hmul : (k ! : ℝ) * ((Nat.choose n k : ℕ) : ℝ) ≤ (n : ℝ) ^ k := by
      exact_mod_cast (Nat.descFactorial_eq_factorial_mul_choose n k ▸ hdesc)
    have hn_pos : (0 : ℝ) < (n : ℝ) ^ k := by positivity
    have hk_pos : (0 : ℝ) < (k ! : ℝ) := by positivity
    rw [div_le_iff₀ hn_pos]
    calc
      ((Nat.choose n k : ℕ) : ℝ) =
          (k ! : ℝ)⁻¹ * ((k ! : ℝ) * ((Nat.choose n k : ℕ) : ℝ)) := by field_simp
      _ ≤ (k ! : ℝ)⁻¹ * (n : ℝ) ^ k :=
          mul_le_mul_of_nonneg_left hmul (inv_nonneg.mpr hk_pos.le)

private theorem real_euler_term_abs_le {n k : ℕ} (hn : 1 ≤ n) (x : ℝ) :
    |(Nat.choose n k : ℝ) * Real.cos (x / (n : ℝ)) ^ (n - k) * Real.sin (x / (n : ℝ)) ^ k| ≤
      |x| ^ k / (k ! : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  rw [abs_mul, abs_mul, abs_pow, abs_pow, abs_of_nonneg (Nat.cast_nonneg (Nat.choose n k))]
  have hcos : |Real.cos (x / (n : ℝ))| ^ (n - k) ≤ 1 :=
    (pow_le_pow_left₀ (abs_nonneg _) (Real.abs_cos_le_one _) (n - k)).trans_eq (one_pow _)
  have hsin : |Real.sin (x / (n : ℝ))| ^ k ≤ |x| ^ k / (n : ℝ) ^ k := by
    calc
      |Real.sin (x / (n : ℝ))| ^ k ≤ |x / (n : ℝ)| ^ k :=
        pow_le_pow_left₀ (abs_nonneg _) Real.abs_sin_le_abs k
      _ = |x| ^ k / (n : ℝ) ^ k := by rw [abs_div, abs_of_pos hn_pos, div_pow]
  have hch : (Nat.choose n k : ℝ) / (n : ℝ) ^ k ≤ (k ! : ℝ)⁻¹ :=
    nat_choose_div_pow_le_local hn
  calc
    (Nat.choose n k : ℝ) * |Real.cos (x / (n : ℝ))| ^ (n - k) * |Real.sin (x / (n : ℝ))| ^ k
        ≤ (Nat.choose n k : ℝ) * 1 * (|x| ^ k / (n : ℝ) ^ k) := by gcongr
    _ = ((Nat.choose n k : ℝ) / (n : ℝ) ^ k) * |x| ^ k := by ring
    _ ≤ (k ! : ℝ)⁻¹ * |x| ^ k := by gcongr
    _ = |x| ^ k / (k ! : ℝ) := by ring

private theorem hyperNat_sub_add_infinite {k : ℕ → ℕ}
    (hk : hyperNatToHyperreal (HyperNat.ofSeq k) ∈ infiniteSet ℝ*) (M : ℕ) :
    hyperNatToHyperreal (HyperNat.ofSeq (fun j ↦ k j - M + 1)) ∈ infiniteSet ℝ* := by
  rw [hyperNat_infinite_iff_forall_nat_lt]
  intro m
  have hm_ev : ∀ᶠ j in Filter.hyperfilter ℕ, m + M < k j := by
    have hlt := (hyperNat_infinite_iff_forall_nat_lt (HyperNat.ofSeq k)).1 hk (m + M)
    rw [HyperNat.ofSeq_natCast, HyperNat.ofSeq_lt_iff] at hlt
    exact hlt
  rw [HyperNat.ofSeq_natCast, HyperNat.ofSeq_lt_iff]
  exact hm_ev.mono fun j hj ↦ Nat.lt_succ_of_lt (Nat.lt_sub_of_add_lt hj)

private theorem hyperNatPow_abs_div_factorial_infinitesimal {v : ℝ*} (hv : v ∈ finiteSet ℝ*)
    {K : HyperNat} (hK : hyperNatToHyperreal K ∈ infiniteSet ℝ*) :
    hyperNatPow |v| K / hyperNatToHyperreal (hyperFactorial K) ∈ infinitesimalSet ℝ* := by
  obtain ⟨M₁, hM₁_pos, hv_lt⟩ := exists_finiteSet_pos_nat_bound hv
  have h2M₁_lt_K : ((2 * M₁ : ℕ) : HyperNat) < K :=
    (hyperNat_infinite_iff_forall_nat_lt K).1 hK (2 * M₁)
  obtain ⟨s, rfl⟩ := Hyperreal.ofSeq_surjective v
  obtain ⟨k, rfl⟩ := HyperNat.ofSeq_surjective K
  have hs_ev := ofSeq_abs_lt_of_lt_natCast hv_lt
  have hk_ev : ∀ᶠ j in Filter.hyperfilter ℕ, 2 * M₁ < k j := by
    rw [HyperNat.ofSeq_natCast, HyperNat.ofSeq_lt_iff] at h2M₁_lt_K
    exact h2M₁_lt_K
  let C : ℝ := (M₁ : ℝ) ^ (2 * M₁) / ((2 * M₁)! : ℝ)
  have hrhs_inf := const_inv_hyperNat_mem_infinitesimalSet C (hyperNat_sub_add_infinite hK (2 * M₁))
  have habs_s : |Hyperreal.ofSeq s| = Hyperreal.ofSeq (fun j ↦ |s j|) := Filter.Germ.abs_def _
  rw [habs_s, hyperNatPow_ofSeq, hyperFactorial_ofSeq, hyperNatToHyperreal_ofSeq]
  have hdiv :
      Hyperreal.ofSeq (fun j ↦ |s j| ^ k j) / Hyperreal.ofSeq (fun j ↦ ((k j)! : ℝ)) =
        Hyperreal.ofSeq (fun j ↦ |s j| ^ k j / ((k j)! : ℝ)) := rfl
  rw [hdiv]
  refine mem_infinitesimalSet_of_abs_le hrhs_inf ?_
  have hlhs_abs :
      |Hyperreal.ofSeq (fun j ↦ |s j| ^ k j / ((k j)! : ℝ))| =
        Hyperreal.ofSeq (fun j ↦ |s j| ^ k j / ((k j)! : ℝ)) := by
    refine abs_of_nonneg (Hyperreal.ofSeq_le_ofSeq.2 ?_)
    exact Filter.Eventually.of_forall fun j ↦ by positivity
  rw [hlhs_abs]
  refine le_trans ?_ (le_abs_self _)
  rw [Hyperreal.ofSeq_le_ofSeq]
  exact (hs_ev.and hk_ev).mono fun j ⟨hsj, hkj⟩ ↦ by
    have hpow : |s j| ^ k j ≤ (M₁ : ℝ) ^ k j := pow_le_pow_left₀ (abs_nonneg _) hsj.le (k j)
    calc
      |s j| ^ k j / ((k j)! : ℝ) ≤ (M₁ : ℝ) ^ k j / ((k j)! : ℝ) := by gcongr
      _ ≤ C / ((k j - 2 * M₁ + 1 : ℕ) : ℝ) := pow_div_factorial_tail_le hM₁_pos (by omega)
      _ = ((k j - 2 * M₁ + 1 : ℕ) : ℝ)⁻¹ * C := div_eq_inv_mul _ _

private theorem hypernat_eq_natCast_of_lt_local :
    ∀ (m : ℕ) (K : HyperNat), K < (m : HyperNat) → ∃ k : ℕ, K = (k : HyperNat)
  | 0, K, hK => False.elim ((zero_le (a := K)).not_gt hK)
  | m + 1, K, hK => by
      obtain ⟨s, rfl⟩ := HyperNat.ofSeq_surjective K
      have hlt : ∀ᶠ j in Filter.hyperfilter ℕ, s j < m ∨ s j = m := by
        rw [HyperNat.ofSeq_natCast, HyperNat.ofSeq_lt_iff] at hK
        exact hK.mono fun _ hj ↦ Nat.lt_succ_iff_lt_or_eq.1 hj
      rcases (Filter.hyperfilter ℕ).eventually_or.1 hlt with hm | hm
      · exact hypernat_eq_natCast_of_lt_local m (HyperNat.ofSeq s)
          (by rw [HyperNat.ofSeq_natCast, HyperNat.ofSeq_lt_iff]; exact hm)
      · exact ⟨m, by rw [HyperNat.ofSeq_natCast, HyperNat.ofSeq_eq_iff]; exact hm⟩

private theorem hypernat_exists_natCast_of_not_infinite {K : HyperNat}
    (hK : hyperNatToHyperreal K ∉ infiniteSet ℝ*) : ∃ k : ℕ, K = (k : HyperNat) := by
  have hfin : hyperNatToHyperreal K ∈ finiteSet ℝ* := by
    rcases trichotomy_orderedField (hyperNatToHyperreal K) with h | h | h
    · exact infinitesimalSet_subset_finiteSet ℝ* h
    · exact assignableSet_subset_finiteSet ℝ* h
    · exact False.elim (hK h)
  obtain ⟨m, hm⟩ := mem_finiteSet_iff.1 hfin
  rw [abs_of_nonneg (hyperNatToHyperreal_nonneg K), ← hyperNatToHyperreal_natCast m,
    hyperNatToHyperreal_strictMono.lt_iff_lt] at hm
  exact hypernat_eq_natCast_of_lt_local m K hm

/-- Euler's termwise asymptotic identity (`euler.tex:528-531`, eq. `E12`): for all infinite
`N : HyperNat`, finite `v : ℝ*`, and all `K : HyperNat` (finite or infinite), with
`z := v / hyperNatToHyperreal N`,
`choose N K * (cos* z) ^ (N - K) * (sin* z) ^ K ≈ v ^ K / K!`. -/
theorem euler_term_infinitelyClose {N : HyperNat}
    (hN : hyperNatToHyperreal N ∈ infiniteSet ℝ*) {v : ℝ*} (hv : v ∈ finiteSet ℝ*)
    (K : HyperNat) :
    infinitelyClose
      (hyperNatToHyperreal (hyperChoose N K) *
        hyperNatPow (starCos (v / hyperNatToHyperreal N)) (hyperNatSub N K) *
        hyperNatPow (starSin (v / hyperNatToHyperreal N)) K)
      (hyperNatPow v K / hyperNatToHyperreal (hyperFactorial K)) := by
  by_cases hK_inf : hyperNatToHyperreal K ∈ infiniteSet ℝ*
  · have h1_lt_N : (1 : HyperNat) < N := (hyperNat_infinite_iff_forall_nat_lt N).1 hN 1
    have hrhs_inf :
        hyperNatPow v K / hyperNatToHyperreal (hyperFactorial K) ∈ infinitesimalSet ℝ* := by
      have hbound :
          |hyperNatPow v K / hyperNatToHyperreal (hyperFactorial K)| ≤
            |hyperNatPow |v| K / hyperNatToHyperreal (hyperFactorial K)| := by
        rw [abs_div, abs_hyperNatPow,
          abs_of_nonneg (hyperNatToHyperreal_nonneg (hyperFactorial K))]
        exact le_abs_self _
      exact mem_infinitesimalSet_of_abs_le
        (hyperNatPow_abs_div_factorial_infinitesimal hv hK_inf) hbound
    have hlhs_inf :
        hyperNatToHyperreal (hyperChoose N K) *
          hyperNatPow (starCos (v / hyperNatToHyperreal N)) (hyperNatSub N K) *
          hyperNatPow (starSin (v / hyperNatToHyperreal N)) K ∈ infinitesimalSet ℝ* := by
      have hmaj := hyperNatPow_abs_div_factorial_infinitesimal hv hK_inf
      obtain ⟨n, rfl⟩ := HyperNat.ofSeq_surjective N
      obtain ⟨k, rfl⟩ := HyperNat.ofSeq_surjective K
      obtain ⟨s, rfl⟩ := Hyperreal.ofSeq_surjective v
      have hn_ev : ∀ᶠ j in Filter.hyperfilter ℕ, 1 < n j := by
        rw [← HyperNat.ofSeq_one, HyperNat.ofSeq_lt_iff] at h1_lt_N
        exact h1_lt_N
      rw [hyperFactorial_ofSeq, hyperNatToHyperreal_ofSeq] at hmaj
      have habs_s : |Hyperreal.ofSeq s| = Hyperreal.ofSeq (fun j ↦ |s j|) := Filter.Germ.abs_def _
      rw [habs_s, hyperNatPow_ofSeq] at hmaj
      have hdiv : Hyperreal.ofSeq s / Hyperreal.ofSeq (fun j ↦ (n j : ℝ)) =
          Hyperreal.ofSeq (fun j ↦ s j / (n j : ℝ)) := rfl
      simp_rw [hyperChoose_ofSeq, hyperNatToHyperreal_ofSeq, hyperNatSub_ofSeq, hdiv,
        starCos_ofSeq, starSin_ofSeq, hyperNatPow_ofSeq]
      refine mem_infinitesimalSet_of_abs_le hmaj ?_
      have hlhs_abs :
          |Hyperreal.ofSeq (fun j ↦ (Nat.choose (n j) (k j) : ℝ)) *
              Hyperreal.ofSeq (fun j ↦ Real.cos (s j / (n j : ℝ)) ^ (n j - k j)) *
              Hyperreal.ofSeq (fun j ↦ Real.sin (s j / (n j : ℝ)) ^ k j)| =
            Hyperreal.ofSeq (fun j ↦
              |(Nat.choose (n j) (k j) : ℝ) *
                Real.cos (s j / (n j : ℝ)) ^ (n j - k j) *
                Real.sin (s j / (n j : ℝ)) ^ k j|) := rfl
      have hrhs_seq :
          Hyperreal.ofSeq (fun j ↦ |s j| ^ k j) / Hyperreal.ofSeq (fun j ↦ ((k j)! : ℝ)) =
            Hyperreal.ofSeq (fun j ↦ |s j| ^ k j / ((k j)! : ℝ)) := rfl
      rw [hlhs_abs]
      refine le_trans ?_ (le_abs_self _)
      rw [hrhs_seq, Hyperreal.ofSeq_le_ofSeq]
      exact hn_ev.mono fun j hj ↦ real_euler_term_abs_le (by omega) (s j)
    rw [infinitelyClose_def]
    exact infinitesimalSet_sub_mem hlhs_inf hrhs_inf
  · obtain ⟨k, rfl⟩ := hypernat_exists_natCast_of_not_infinite hK_inf
    have hN_ne : hyperNatToHyperreal N ≠ 0 := ne_zero_of_mem_infiniteSet hN
    let z : ℝ* := v / hyperNatToHyperreal N
    have hch := hyperChoose_div_pow_infinitelyClose hN (k : HyperNat)
    have hcos := hyperNatPow_starCos_sub_infinitelyClose_one hN hv k
    have hsin := hyperNat_mul_starSin_pow_infinitelyClose hN hv k
    have hch_fin :
        (hyperNatToHyperreal (hyperChoose N (k : HyperNat)) /
          hyperNatPow (hyperNatToHyperreal N) (k : HyperNat)) ∈ finiteSet ℝ* := by
      have hfac_ass :
          (1 / hyperNatToHyperreal (hyperFactorial (k : HyperNat))) ∈ finiteSet ℝ* := by
        rw [hyperFactorial_coe, hyperNatToHyperreal_natCast, one_div]
        exact assignableSet_subset_finiteSet ℝ*
          (assignableSet_inv_mem (pos_natCast_mem_assignableSet ℝ* (Nat.factorial_pos k)))
      rw [show hyperNatToHyperreal (hyperChoose N (k : HyperNat)) /
          hyperNatPow (hyperNatToHyperreal N) (k : HyperNat) =
        1 / hyperNatToHyperreal (hyperFactorial (k : HyperNat)) +
          (hyperNatToHyperreal (hyperChoose N (k : HyperNat)) /
            hyperNatPow (hyperNatToHyperreal N) (k : HyperNat) -
            1 / hyperNatToHyperreal (hyperFactorial (k : HyperNat))) by ring]
      exact finiteSet_add_mem hfac_ass (infinitesimalSet_subset_finiteSet ℝ* hch)
    have hcos_fin : hyperNatPow (starCos z) (hyperNatSub N (k : HyperNat)) ∈ finiteSet ℝ* := by
      rw [show hyperNatPow (starCos z) (hyperNatSub N (k : HyperNat)) =
        1 + (hyperNatPow (starCos z) (hyperNatSub N (k : HyperNat)) - 1) by ring]
      exact finiteSet_add_mem (one_mem_finiteSet ℝ*) (infinitesimalSet_subset_finiteSet ℝ* hcos)
    have hsin_pow_fin : (hyperNatToHyperreal N * starSin z) ^ k ∈ finiteSet ℝ* := by
      rw [show (hyperNatToHyperreal N * starSin z) ^ k =
        v ^ k + ((hyperNatToHyperreal N * starSin z) ^ k - v ^ k) by ring]
      exact finiteSet_add_mem (finiteSet_pow hv k) (infinitesimalSet_subset_finiteSet ℝ* hsin)
    have h12 := infinitelyClose_mul_of_finite hch hcos hch_fin hcos_fin
    have h123 := infinitelyClose_mul_of_finite h12 hsin
      (finiteSet_mul_mem hch_fin hcos_fin) hsin_pow_fin
    have hlhs_eq :
        hyperNatToHyperreal (hyperChoose N (k : HyperNat)) *
            hyperNatPow (starCos z) (hyperNatSub N (k : HyperNat)) *
            hyperNatPow (starSin z) (k : HyperNat) =
          (hyperNatToHyperreal (hyperChoose N (k : HyperNat)) /
              hyperNatPow (hyperNatToHyperreal N) (k : HyperNat)) *
            hyperNatPow (starCos z) (hyperNatSub N (k : HyperNat)) *
            (hyperNatToHyperreal N * starSin z) ^ k := by
      rw [hyperNatPow_natCast, hyperNatPow_natCast, mul_pow]
      have hpow_ne : hyperNatToHyperreal N ^ k ≠ 0 := pow_ne_zero k hN_ne
      field_simp
    have hrhs_eq :
        (1 / hyperNatToHyperreal (hyperFactorial (k : HyperNat))) * 1 * v ^ k =
          hyperNatPow v (k : HyperNat) / hyperNatToHyperreal (hyperFactorial (k : HyperNat)) := by
      rw [hyperNatPow_natCast]; ring
    dsimp only [z] at hlhs_eq
    rw [← hlhs_eq, hrhs_eq] at h123
    exact h123

end EulerTermwiseAsymptotics

section McKinzieTuckeyAndEulerSeries

private theorem starCosSin_infinitelyClose_taylor {N : HyperNat}
    (hN : hyperNatToHyperreal N ∈ infiniteSet ℝ*) {v : ℝ*} (hv : v ∈ finiteSet ℝ*) :
    infinitelyClose (starCos v) (hyperTaylorCosSum N v) ∧
      infinitelyClose (starSin v) (hyperTaylorSinSum N v) := by
  obtain ⟨M₁, hM₁_pos, hv_lt⟩ := exists_finiteSet_pos_nat_bound hv
  have h2M₁_lt_N : ((2 * M₁ : ℕ) : HyperNat) < N :=
    (hyperNat_infinite_iff_forall_nat_lt N).1 hN (2 * M₁)
  obtain ⟨n, rfl⟩ := HyperNat.ofSeq_surjective N
  obtain ⟨s, rfl⟩ := Hyperreal.ofSeq_surjective v
  have hs_ev := ofSeq_abs_lt_of_lt_natCast hv_lt
  have hn_ev : ∀ᶠ j in Filter.hyperfilter ℕ, 2 * M₁ < n j := by
    rw [HyperNat.ofSeq_natCast, HyperNat.ofSeq_lt_iff] at h2M₁_lt_N
    exact h2M₁_lt_N
  let C : ℝ := 2 * ((M₁ : ℝ) ^ (2 * M₁) / ((2 * M₁)! : ℝ))
  have hn1_inf : hyperNatToHyperreal (HyperNat.ofSeq (fun j ↦ n j + 1)) ∈ infiniteSet ℝ* := by
    rw [hyperNat_infinite_iff_forall_nat_lt]
    intro m
    have hm_ev : ∀ᶠ j in Filter.hyperfilter ℕ, m < n j := by
      have hlt := (hyperNat_infinite_iff_forall_nat_lt (HyperNat.ofSeq n)).1 hN m
      rw [HyperNat.ofSeq_natCast, HyperNat.ofSeq_lt_iff] at hlt
      exact hlt
    rw [HyperNat.ofSeq_natCast, HyperNat.ofSeq_lt_iff]
    exact hm_ev.mono fun j hj ↦ Nat.lt_succ_of_lt hj
  have herr_inf :=
    const_inv_hyperNat_mem_infinitesimalSet C (hyperNat_sub_add_infinite hn1_inf (2 * M₁))
  have htail_ev :
      ∀ᶠ j in Filter.hyperfilter ℕ,
        |s j| ^ (n j + 1) / ((n j + 1)! : ℝ) * 2 ≤
          ((n j + 1 - 2 * M₁ + 1 : ℕ) : ℝ)⁻¹ * C := by
    exact (hs_ev.and hn_ev).mono fun j ⟨hsj, hnj⟩ ↦ by
      have hpow : |s j| ^ (n j + 1) ≤ (M₁ : ℝ) ^ (n j + 1) :=
        pow_le_pow_left₀ (abs_nonneg _) hsj.le (n j + 1)
      have htail := pow_div_factorial_tail_le hM₁_pos (by omega : 2 * M₁ ≤ n j + 1)
      dsimp [C]
      calc
        |s j| ^ (n j + 1) / ((n j + 1)! : ℝ) * 2
            ≤ (M₁ : ℝ) ^ (n j + 1) / ((n j + 1)! : ℝ) * 2 := by gcongr
        _ ≤ ((M₁ : ℝ) ^ (2 * M₁) / ((2 * M₁)! : ℝ) /
              ((n j + 1 - 2 * M₁ + 1 : ℕ) : ℝ)) * 2 := by gcongr
        _ = ((n j + 1 - 2 * M₁ + 1 : ℕ) : ℝ)⁻¹ *
              (2 * ((M₁ : ℝ) ^ (2 * M₁) / ((2 * M₁)! : ℝ))) := by ring
  have hhv_ev : ∀ᶠ j in Filter.hyperfilter ℕ, |s j| ≤ (n j + 1 : ℝ) / 2 := by
    exact (hs_ev.and hn_ev).mono fun j ⟨hsj, hnj⟩ ↦ by
      have h1 : (M₁ : ℝ) ≤ (n j + 1 : ℝ) / 2 := by
        have h2 : (2 * M₁ : ℝ) < (n j : ℝ) := by exact_mod_cast hnj
        linarith
      linarith
  refine ⟨?_, ?_⟩
  · rw [starCos_ofSeq, hyperTaylorCosSum_ofSeq]
    exact infinitelyClose_of_ofSeq_abs_sub_le herr_inf
      ((hhv_ev.and htail_ev).mono fun j ⟨hvj, htj⟩ ↦
        (abs_cos_sub_taylorCosPartialSum_le hvj).trans htj)
  · rw [starSin_ofSeq, hyperTaylorSinSum_ofSeq]
    exact infinitelyClose_of_ofSeq_abs_sub_le herr_inf
      ((hhv_ev.and htail_ev).mono fun j ⟨hvj, htj⟩ ↦
        (abs_sin_sub_taylorSinPartialSum_le hvj).trans htj)

/-- Euler's hyperfinite series for `cos* v` (`euler.tex:533`, eq. `E13`): for infinite
`N : HyperNat` and finite `v : ℝ*`, `cos* v ≈ hyperTaylorCosSum N v`. -/
theorem euler_cos_hyperfinite_series {N : HyperNat}
    (hN : hyperNatToHyperreal N ∈ infiniteSet ℝ*) {v : ℝ*} (hv : v ∈ finiteSet ℝ*) :
    infinitelyClose (starCos v) (hyperTaylorCosSum N v) :=
  (starCosSin_infinitelyClose_taylor hN hv).1

/-- Euler's hyperfinite series for `sin* v` (`euler.tex:534`, eq. `E14`): for infinite
`N : HyperNat` and finite `v : ℝ*`, `sin* v ≈ hyperTaylorSinSum N v`. -/
theorem euler_sin_hyperfinite_series {N : HyperNat}
    (hN : hyperNatToHyperreal N ∈ infiniteSet ℝ*) {v : ℝ*} (hv : v ∈ finiteSet ℝ*) :
    infinitelyClose (starSin v) (hyperTaylorSinSum N v) :=
  (starCosSin_infinitelyClose_taylor hN hv).2

/-- McKinzie–Tuckey hyperfinite cosine sum closeness theorem (`euler.tex:545-547`): for infinite
`N : HyperNat` and finite `v : ℝ*`, with `z := v / hyperNatToHyperreal N`,
`hyperTrigCosBinomSum N z ≈ hyperTaylorCosSum N v`. -/
theorem mckinzie_tuckey_cos_sum_infinitelyClose {N : HyperNat}
    (hN : hyperNatToHyperreal N ∈ infiniteSet ℝ*) {v : ℝ*} (hv : v ∈ finiteSet ℝ*) :
    infinitelyClose
      (hyperTrigCosBinomSum N (v / hyperNatToHyperreal N)) (hyperTaylorCosSum N v) := by
  have hN0 : hyperNatToHyperreal N ≠ 0 := ne_zero_of_mem_infiniteSet hN
  rw [← starCos_hyperNat_mul_eq, mul_div_cancel₀ v hN0]
  exact euler_cos_hyperfinite_series hN hv

/-- McKinzie–Tuckey hyperfinite sine sum closeness theorem (`euler.tex:545-547`): for infinite
`N : HyperNat` and finite `v : ℝ*`, with `z := v / hyperNatToHyperreal N`,
`hyperTrigSinBinomSum N z ≈ hyperTaylorSinSum N v`. -/
theorem mckinzie_tuckey_sin_sum_infinitelyClose {N : HyperNat}
    (hN : hyperNatToHyperreal N ∈ infiniteSet ℝ*) {v : ℝ*} (hv : v ∈ finiteSet ℝ*) :
    infinitelyClose
      (hyperTrigSinBinomSum N (v / hyperNatToHyperreal N)) (hyperTaylorSinSum N v) := by
  have hN0 : hyperNatToHyperreal N ≠ 0 := ne_zero_of_mem_infiniteSet hN
  rw [← starSin_hyperNat_mul_eq, mul_div_cancel₀ v hN0]
  exact euler_sin_hyperfinite_series hN hv

/-- Standard part of Euler's hyperfinite cosine Taylor sum for real `v : ℝ` (`euler.tex:533`). -/
theorem stdPart_hyperTaylorCosSum_eq_cos {N : HyperNat}
    (hN : hyperNatToHyperreal N ∈ infiniteSet ℝ*) (v : ℝ) :
    ArchimedeanClass.stdPart (hyperTaylorCosSum N (v : ℝ*)) = Real.cos v := by
  have h := infinitelyClose_symm (euler_cos_hyperfinite_series hN (coe_mem_finiteSet v))
  rw [starCos_coe] at h
  exact stdPart_eq_of_infinitelyClose_real Hyperreal.coeRingHom (Real.cos v) h

/-- Standard part of Euler's hyperfinite sine Taylor sum for real `v : ℝ` (`euler.tex:534`). -/
theorem stdPart_hyperTaylorSinSum_eq_sin {N : HyperNat}
    (hN : hyperNatToHyperreal N ∈ infiniteSet ℝ*) (v : ℝ) :
    ArchimedeanClass.stdPart (hyperTaylorSinSum N (v : ℝ*)) = Real.sin v := by
  have h := infinitelyClose_symm (euler_sin_hyperfinite_series hN (coe_mem_finiteSet v))
  rw [starSin_coe] at h
  exact stdPart_eq_of_infinitelyClose_real Hyperreal.coeRingHom (Real.sin v) h

/-- Hyperfinite constant sum `∑_{i=0}^{N-1} c` for `c : ℝ*` and `N : HyperNat`
(`euler.tex:537-544`). -/
def hyperConstSum (c : ℝ*) (N : HyperNat) : ℝ* :=
  Filter.Germ.map₂ (fun (r : ℝ) (n : ℕ) ↦ ∑ _i ∈ Finset.range n, r) c N

theorem hyperConstSum_def (c : ℝ*) (N : HyperNat) :
    hyperConstSum c N =
      Filter.Germ.map₂ (fun (r : ℝ) (n : ℕ) ↦ ∑ _i ∈ Finset.range n, r) c N := rfl

@[simp, grind =]
theorem hyperConstSum_ofSeq (r : ℕ → ℝ) (n : ℕ → ℕ) :
    hyperConstSum (Hyperreal.ofSeq r) (HyperNat.ofSeq n) =
      Hyperreal.ofSeq (fun j ↦ ∑ _i ∈ Finset.range (n j), r j) := rfl

/-- A hyperfinite constant sum of `N` copies of `c` equals `N * c` (`euler.tex:537-544`). -/
theorem hyperConstSum_eq_mul (c : ℝ*) (N : HyperNat) :
    hyperConstSum c N = hyperNatToHyperreal N * c := by
  obtain ⟨r, rfl⟩ := Hyperreal.ofSeq_surjective c
  obtain ⟨n, rfl⟩ := HyperNat.ofSeq_surjective N
  rw [hyperConstSum_ofSeq, hyperNatToHyperreal_ofSeq,
    show Hyperreal.ofSeq (fun j ↦ (n j : ℝ)) * Hyperreal.ofSeq r =
      Hyperreal.ofSeq (fun j ↦ (n j : ℝ) * r j) from rfl,
    hyperreal_ofSeq_eq_iff]
  exact Filter.Eventually.of_forall fun j ↦ by simp [nsmul_eq_mul]

/-- Counterexample showing that a hyperfinite sum of `N` infinitesimals need not be infinitesimal:
for infinite `N : HyperNat`, `N⁻¹` is infinitesimal, yet summing `N` copies of `N⁻¹` gives `1`,
which is not infinitesimal (`euler.tex:537-544`). -/
theorem hyperfinite_sum_of_infinitesimals_not_infinitesimal {N : HyperNat}
    (hN : hyperNatToHyperreal N ∈ infiniteSet ℝ*) :
    (hyperNatToHyperreal N)⁻¹ ∈ infinitesimalSet ℝ* ∧
      hyperConstSum (hyperNatToHyperreal N)⁻¹ N = 1 ∧
      hyperConstSum (hyperNatToHyperreal N)⁻¹ N ∉ infinitesimalSet ℝ* := by
  have hsum : hyperConstSum (hyperNatToHyperreal N)⁻¹ N = 1 := by
    rw [hyperConstSum_eq_mul, mul_inv_cancel₀ (ne_zero_of_mem_infiniteSet hN)]
  refine ⟨(inv_mem_nonzeroInfinitesimalSet_of_mem_infiniteSet hN).1, hsum, ?_⟩
  rw [hsum]
  intro h1
  have hlt := mem_infinitesimalSet_iff.1 h1 1 Nat.one_pos
  norm_num at hlt

end McKinzieTuckeyAndEulerSeries

end

end Papers.arxiv_2304_01353
