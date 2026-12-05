module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
N. S. Witte, "An Infinite Product of the Incomplete Beta Function-type Hypergeometric Function and
its Probabilistic Origins", arXiv:2306.10655v4, https://arxiv.org/abs/2306.10655. Original
paper copyright (c) 2023 N. S. Witte, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Papers.arxiv_2306_10655.Basic
public import Papers.arxiv_2306_10655.ProductFormula
public import Papers.arxiv_2306_10655.PowerProduct

import PaperLib.Analysis.SpecialFunctions.ExpPolyBound
import PaperLib.Analysis.SpecialFunctions.ShiftedGammaRatio
import PaperLib.Analysis.SpecialFunctions.StirlingGamma
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.Bochner.Set
import TauCeti.MeasureTheory.Integral.RpowLaplace

/-!
# Generating-Function Bridge, Discrete Gronwall, and `tCoeff` Growth Bounds (`arXiv:2306.10655v4`)

Formalization of the generating-function bridge between Sections 2–3 (`tCoeff`, `fCoeff`,
`ppeSeries`, `logDerivX`), the discrete Gronwall-Bellman inequalities, and the two-sided
Gamma-comparison and root-growth bounds for `tCoeff` from N. S. Witte, *An Infinite Product of the
Incomplete Beta Function-type Hypergeometric Function and its Probabilistic Origins*
(`2f1_products_v-4.tex`, `arXiv:2306.10655v4`, lines 630–1046 and
1272–1313).

## Main declarations

- **Generating-function bridge**: `tPowerSeries`, `tPowerSeries_def`,
  `coeff_tPowerSeries`, `constantCoeff_tPowerSeries`,
  `isUnit_tPowerSeries`, `tPowerSeries_mul_ppeSeries_fCoeff`,
  `ppeSeries_fCoeff_eq_tPowerSeries_inv`, `tPowerSeries_inv_eq_ppeSeries_fCoeff`,
  `ppeCoeffOfSeries_tPowerSeries_inv`, `dCoeff`, `dCoeff_def`,
  `dCoeff_eq_coeff_logDerivX_ppeSeries`, `dCoeff_zero`,
  `neg_natCast_mul_tCoeff_eq_sum_dCoeff`, `dCoeff_recur`,
  `natCast_mul_fCoeff_eq_dCoeff_add_sum`, `natCast_mul_fCoeff_sub_dCoeff_eq`,
  `abs_natCast_mul_fCoeff_le`, `fCoeff_eq_dCoeff_div_add_sum_divisors`,
  `fCoeff_one_eq_tCoeff` through `fCoeff_six_eq_tCoeff`.
- **Discrete Gronwall-Bellman inequalities**: `abs_le_gronwall_prod`,
  `prod_one_add_eq_one_add_sum_prod`, `abs_le_gronwall_sum_prod`.
- **Two-sided `tCoeff` growth bounds**: `exists_mul_Gamma_div_le_abs_tCoeff`,
  `exists_abs_tCoeff_le_mul_Gamma_div`, `isBigO_abs_tCoeff_mul_div_abs_tCoeff`,
  `exists_sum_mul_tCoeff_ratio_le`, `tendsto_inv_mul_abs_tCoeff_rpow_inv`.

## Source correspondence

Source file: `2f1_products_v-4.tex` (`arXiv:2306.10655v4`):
- `\label{AGF<-tGF}`, `\label{f1<-t}`--`\label{f6<-t}`,
  `\label{fCoeff<-dCoeff}`: `tPowerSeries_inv_eq_ppeSeries_fCoeff`,
  `neg_natCast_mul_tCoeff_eq_sum_dCoeff`, `dCoeff_recur`,
  `fCoeff_one_eq_tCoeff`--`fCoeff_six_eq_tCoeff`,
  `fCoeff_eq_dCoeff_div_add_sum_divisors`.
- `\label{tRootGrowth}`: `tendsto_inv_mul_abs_tCoeff_rpow_inv`.
- `\label{divisorINEQ}`: `abs_natCast_mul_fCoeff_le`.

## Formalization Notes

None in the formalized bridge and `tCoeff` statements; two-sided comparability of `|tCoeff α γ n|`
with `Γ(n + γ) / (γ log α⁻¹)^n` is established unconditionally for all `0 < α < 1` and `0 < γ`
(removing the `γ < 1` restriction of `\label{tLUBounds}`).
-/

@[expose] public section

namespace Papers.arxiv_2306_10655

open Filter Asymptotics
open scoped Topology

/-! ### Generating-function bridge between Sections 2, 3, and 4 -/

section Bridge

/-- The formal power series `∑_{n ≥ 0} tCoeff α γ n X^n` in `PowerSeries ℝ`. -/
noncomputable def tPowerSeries (α γ : ℝ) : PowerSeries ℝ :=
  PowerSeries.mk (tCoeff α γ)

/-- Unfolding identity for `tPowerSeries`. -/
theorem tPowerSeries_def (α γ : ℝ) :
    tPowerSeries α γ = PowerSeries.mk (tCoeff α γ) :=
  rfl

/-- Coefficient extraction for `tPowerSeries`. -/
@[simp, grind =]
theorem coeff_tPowerSeries (α γ : ℝ) (n : ℕ) :
    PowerSeries.coeff n (tPowerSeries α γ) = tCoeff α γ n :=
  PowerSeries.coeff_mk n (tCoeff α γ)

/-- The constant coefficient of `tPowerSeries α γ` is `1`. -/
@[simp, grind =]
theorem constantCoeff_tPowerSeries (α γ : ℝ) :
    PowerSeries.constantCoeff (tPowerSeries α γ) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_tPowerSeries, tCoeff_zero]

/-- `tPowerSeries α γ` is a unit in `PowerSeries ℝ` for all `α, γ : ℝ`. -/
theorem isUnit_tPowerSeries (α γ : ℝ) : IsUnit (tPowerSeries α γ) :=
  PowerSeries.isUnit_iff_constantCoeff.mpr (by simp)

/-- Product identity `tPowerSeries α γ * ppeSeries (fCoeff α γ) = 1` in `PowerSeries ℝ`. -/
theorem tPowerSeries_mul_ppeSeries_fCoeff (α γ : ℝ) :
    tPowerSeries α γ * ppeSeries (fCoeff α γ) = 1 := by
  ext s
  cases s with
  | zero =>
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul, constantCoeff_tPowerSeries,
      constantCoeff_ppeSeries, mul_one, PowerSeries.coeff_zero_eq_constantCoeff_apply, map_one]
  | succ m =>
    rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      PowerSeries.coeff_one, ite_eq_right (Nat.succ_ne_zero m)]
    have hsum :
        ∑ n ∈ Finset.range (m + 2),
            PowerSeries.coeff n (tPowerSeries α γ) *
              PowerSeries.coeff (m + 1 - n) (ppeSeries (fCoeff α γ)) =
          ∑ n ∈ Finset.range (m + 2),
            tCoeff α γ n * strictPartSum (fCoeff α γ) (m + 1) (m + 1 - n) := by
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [coeff_tPowerSeries, coeff_ppeSeries_eq_sum_strictPartitions, ← strictPartSum_def,
        strictPartSum_eq_of_le (fCoeff α γ) (by omega : m + 1 - n ≤ m + 1)]
    rw [hsum]
    exact sum_tCoeff_mul_strictPartSum_eq_zero α γ m

/-- `ppeSeries (fCoeff α γ)` is the formal inverse `(tPowerSeries α γ)⁻¹`. -/
theorem ppeSeries_fCoeff_eq_tPowerSeries_inv (α γ : ℝ) :
    ppeSeries (fCoeff α γ) = (tPowerSeries α γ)⁻¹ := by
  have hne : PowerSeries.constantCoeff (tPowerSeries α γ) ≠ 0 := by simp
  refine ((PowerSeries.inv_eq_iff_mul_eq_one hne).mpr ?_).symm
  rw [mul_comm]
  exact tPowerSeries_mul_ppeSeries_fCoeff α γ

/-- Formal series inversion identity `(tPowerSeries α γ)⁻¹ = ppeSeries (fCoeff α γ)`. -/
theorem tPowerSeries_inv_eq_ppeSeries_fCoeff (α γ : ℝ) :
    (tPowerSeries α γ)⁻¹ = ppeSeries (fCoeff α γ) :=
  (ppeSeries_fCoeff_eq_tPowerSeries_inv α γ).symm

/-- `ppeCoeffOfSeries` recovers `fCoeff α γ` from `(tPowerSeries α γ)⁻¹` for every `n : ℕ`. -/
theorem ppeCoeffOfSeries_tPowerSeries_inv (α γ : ℝ) (n : ℕ) :
    ppeCoeffOfSeries (tPowerSeries α γ)⁻¹ n = fCoeff α γ n := by
  cases n with
  | zero => simp
  | succ m =>
    rw [tPowerSeries_inv_eq_ppeSeries_fCoeff]
    exact ppeCoeffOfSeries_ppeSeries (fCoeff α γ) (Nat.succ_pos m)

/-- The logarithmic-derivative coefficients `d_n(α, γ) = [X^n] logDerivX ((tPowerSeries α γ)⁻¹)`.
-/
noncomputable def dCoeff (α γ : ℝ) (n : ℕ) : ℝ :=
  PowerSeries.coeff n (logDerivX (tPowerSeries α γ)⁻¹)

/-- Unfolding identity for `dCoeff`. -/
theorem dCoeff_def (α γ : ℝ) (n : ℕ) :
    dCoeff α γ n = PowerSeries.coeff n (logDerivX (tPowerSeries α γ)⁻¹) :=
  rfl

/-- Agreement of `dCoeff α γ n` with `[X^n] logDerivX (ppeSeries (fCoeff α γ))`. -/
theorem dCoeff_eq_coeff_logDerivX_ppeSeries (α γ : ℝ) (n : ℕ) :
    dCoeff α γ n = PowerSeries.coeff n (logDerivX (ppeSeries (fCoeff α γ))) := by
  rw [dCoeff_def, tPowerSeries_inv_eq_ppeSeries_fCoeff]

/-- At `n = 0`, `dCoeff α γ 0 = 0`. -/
@[simp, grind =]
theorem dCoeff_zero (α γ : ℝ) : dCoeff α γ 0 = 0 := by
  rw [dCoeff_def, PowerSeries.coeff_zero_eq_constantCoeff_apply, constantCoeff_logDerivX]

/-- Convolution relation `-m t_m = ∑_{n=1}^m t_{m-n} d_n` for `1 ≤ m`. -/
theorem neg_natCast_mul_tCoeff_eq_sum_dCoeff (α γ : ℝ) {m : ℕ} (hm : 1 ≤ m) :
    -(m : ℝ) * tCoeff α γ m =
      ∑ n ∈ Finset.Icc 1 m, tCoeff α γ (m - n) * dCoeff α γ n := by
  have h := neg_natCast_mul_coeff_eq_sum_logDerivX_inv (constantCoeff_tPowerSeries α γ) hm
  simpa [dCoeff_def, ringInverse_eq_inv] using h

/-- Forward recurrence `d_m = -∑_{j=1}^{m-1} t_{m-j} d_j - m t_m` for `1 ≤ m`. -/
theorem dCoeff_recur (α γ : ℝ) {m : ℕ} (hm : 1 ≤ m) :
    dCoeff α γ m =
      -(∑ j ∈ Finset.Icc 1 (m - 1), tCoeff α γ (m - j) * dCoeff α γ j) -
        (m : ℝ) * tCoeff α γ m := by
  have h := coeff_logDerivX_inv_recur (constantCoeff_tPowerSeries α γ) hm
  simpa [dCoeff_def, ringInverse_eq_inv] using h

/-- Divisor recurrence in product form `n f_n = d_n + ∑_{d∣n, d>1} (n/d) (-f_{n/d})^d`. -/
theorem natCast_mul_fCoeff_eq_dCoeff_add_sum (α γ : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    (n : ℝ) * fCoeff α γ n =
      dCoeff α γ n +
        ∑ d ∈ n.divisors.erase 1, ((n / d : ℕ) : ℝ) * (-fCoeff α γ (n / d)) ^ d := by
  rw [dCoeff_eq_coeff_logDerivX_ppeSeries]
  exact mul_eq_coeff_logDerivX_ppeSeries_add (fCoeff α γ) hn

/-- Proper-divisor difference identity
`n f_n - d_n = ∑_{p∣n, 1≤p<n} p (-f_p)^{n/p}`. -/
theorem natCast_mul_fCoeff_sub_dCoeff_eq (α γ : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    (n : ℝ) * fCoeff α γ n - dCoeff α γ n =
      ∑ p ∈ n.divisors.erase n, (p : ℝ) * (-fCoeff α γ p) ^ (n / p) := by
  have hn0 : n ≠ 0 := Nat.ne_of_gt hn
  rw [natCast_mul_fCoeff_eq_dCoeff_add_sum α γ hn, add_sub_cancel_left]
  refine Finset.sum_bij' (fun d _ ↦ n / d) (fun p _ ↦ n / p)
    (fun d hd ↦ ?_) (fun p hp ↦ ?_)
    (fun d hd ↦ Nat.div_div_self (Nat.dvd_of_mem_divisors (Finset.mem_of_mem_erase hd)) hn0)
    (fun p hp ↦ Nat.div_div_self (Nat.dvd_of_mem_divisors (Finset.mem_of_mem_erase hp)) hn0)
    (fun d hd ↦ by
      rw [Nat.div_div_self (Nat.dvd_of_mem_divisors (Finset.mem_of_mem_erase hd)) hn0])
  · rw [Finset.mem_erase, Nat.mem_divisors] at hd ⊢
    refine ⟨fun hdivn ↦ hd.1 ?_, Nat.div_dvd_of_dvd hd.2.1, hn0⟩
    have hmul := Nat.mul_div_cancel' hd.2.1
    rw [hdivn] at hmul; exact mul_right_cancel₀ hn0 (by rw [hmul, one_mul])
  · rw [Finset.mem_erase, Nat.mem_divisors] at hp ⊢
    refine ⟨fun hdiv1 ↦ hp.1 ?_, Nat.div_dvd_of_dvd hp.2.1, hn0⟩
    have hmul := Nat.div_mul_cancel hp.2.1
    rwa [hdiv1, one_mul] at hmul

/-- Proper-divisor triangle inequality `n |f_n| ≤ |d_n| + ∑_{p∣n, 1≤p<n} p |f_p|^{n/p}`. -/
theorem abs_natCast_mul_fCoeff_le (α γ : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    (n : ℝ) * |fCoeff α γ n| ≤
      |dCoeff α γ n| +
        ∑ p ∈ n.divisors.erase n, (p : ℝ) * |fCoeff α γ p| ^ (n / p) := by
  have hsub : |(n : ℝ) * fCoeff α γ n - dCoeff α γ n| ≤
      ∑ p ∈ n.divisors.erase n, (p : ℝ) * |fCoeff α γ p| ^ (n / p) := by
    rw [natCast_mul_fCoeff_sub_dCoeff_eq α γ hn]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p _ ↦ ?_)
    rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg p : (0 : ℝ) ≤ p), abs_pow, abs_neg]
  calc
    (n : ℝ) * |fCoeff α γ n| = |((n : ℝ) * fCoeff α γ n - dCoeff α γ n) + dCoeff α γ n| := by
      rw [sub_add_cancel, abs_mul, abs_of_nonneg (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    _ ≤ |(n : ℝ) * fCoeff α γ n - dCoeff α γ n| + |dCoeff α γ n| := abs_add_le _ _
    _ ≤ _ := by linarith

/-- Arithmetic divisor identity `f_n = n⁻¹ d_n + ∑_{d∣n, d>1} d⁻¹ (-f_{n/d})^d` for `1 ≤ n`. -/
theorem fCoeff_eq_dCoeff_div_add_sum_divisors (α γ : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    fCoeff α γ n =
      (n : ℝ)⁻¹ * dCoeff α γ n +
        ∑ d ∈ n.divisors.erase 1, (d : ℝ)⁻¹ * (-fCoeff α γ (n / d)) ^ d := by
  rw [dCoeff_eq_coeff_logDerivX_ppeSeries]
  exact ppeCoeff_eq_logDeriv_div_add_sum_divisors (fCoeff α γ) hn

/-- Explicit expression `f_1 = -t_1`. -/
theorem fCoeff_one_eq_tCoeff (α γ : ℝ) :
    fCoeff α γ 1 = -tCoeff α γ 1 := by
  rw [← ppeCoeffOfSeries_tPowerSeries_inv α γ 1, ← ringInverse_eq_inv]
  simpa using ppeCoeffOfSeries_inv_one (constantCoeff_tPowerSeries α γ)

/-- Explicit expression `f_2 = t_1^2 - t_2`. -/
theorem fCoeff_two_eq_tCoeff (α γ : ℝ) :
    fCoeff α γ 2 = tCoeff α γ 1 ^ 2 - tCoeff α γ 2 := by
  rw [← ppeCoeffOfSeries_tPowerSeries_inv α γ 2, ← ringInverse_eq_inv]
  simpa using ppeCoeffOfSeries_inv_two (constantCoeff_tPowerSeries α γ)

/-- Explicit expression `f_3 = t_1 t_2 - t_3`. -/
theorem fCoeff_three_eq_tCoeff (α γ : ℝ) :
    fCoeff α γ 3 = tCoeff α γ 1 * tCoeff α γ 2 - tCoeff α γ 3 := by
  rw [← ppeCoeffOfSeries_tPowerSeries_inv α γ 3, ← ringInverse_eq_inv]
  simpa using ppeCoeffOfSeries_inv_three (constantCoeff_tPowerSeries α γ)

/-- Explicit expression `f_4 = t_1^4 - 2 t_2 t_1^2 + t_3 t_1 + t_2^2 - t_4`. -/
theorem fCoeff_four_eq_tCoeff (α γ : ℝ) :
    fCoeff α γ 4 =
      tCoeff α γ 1 ^ 4 - 2 * tCoeff α γ 2 * tCoeff α γ 1 ^ 2 +
        tCoeff α γ 3 * tCoeff α γ 1 + tCoeff α γ 2 ^ 2 - tCoeff α γ 4 := by
  rw [← ppeCoeffOfSeries_tPowerSeries_inv α γ 4, ← ringInverse_eq_inv]
  simpa using ppeCoeffOfSeries_inv_four (constantCoeff_tPowerSeries α γ)

/-- Explicit expression `f_5 = t_2 t_1^3 - t_3 t_1^2 - t_2^2 t_1 + t_4 t_1 + t_2 t_3 - t_5`. -/
theorem fCoeff_five_eq_tCoeff (α γ : ℝ) :
    fCoeff α γ 5 =
      tCoeff α γ 2 * tCoeff α γ 1 ^ 3 - tCoeff α γ 3 * tCoeff α γ 1 ^ 2 -
        tCoeff α γ 2 ^ 2 * tCoeff α γ 1 + tCoeff α γ 4 * tCoeff α γ 1 +
        tCoeff α γ 2 * tCoeff α γ 3 - tCoeff α γ 5 := by
  rw [← ppeCoeffOfSeries_tPowerSeries_inv α γ 5, ← ringInverse_eq_inv]
  simpa using ppeCoeffOfSeries_inv_five (constantCoeff_tPowerSeries α γ)

/-- Explicit expression
`f_6 = t_3 t_1^3 + t_2^2 t_1^2 - t_4 t_1^2 - 3 t_2 t_3 t_1 + t_5 t_1 + t_3^2 + t_2 t_4 - t_6`. -/
theorem fCoeff_six_eq_tCoeff (α γ : ℝ) :
    fCoeff α γ 6 =
      tCoeff α γ 3 * tCoeff α γ 1 ^ 3 + tCoeff α γ 2 ^ 2 * tCoeff α γ 1 ^ 2 -
        tCoeff α γ 4 * tCoeff α γ 1 ^ 2 -
        3 * tCoeff α γ 2 * tCoeff α γ 3 * tCoeff α γ 1 +
        tCoeff α γ 5 * tCoeff α γ 1 + tCoeff α γ 3 ^ 2 +
        tCoeff α γ 2 * tCoeff α γ 4 - tCoeff α γ 6 := by
  rw [← ppeCoeffOfSeries_tPowerSeries_inv α γ 6, ← ringInverse_eq_inv]
  simpa using ppeCoeffOfSeries_inv_six (constantCoeff_tPowerSeries α γ)

end Bridge

/-! ### Discrete Gronwall-Bellman inequalities -/

section DiscreteGronwall

/-- **Discrete Gronwall-Bellman inequality (product form)**: if `∀ j, 0 ≤ b j` and
`|u m| ≤ c + ∑ j ∈ Finset.Ico 1 m, b j * |u j|` for all `m ≥ 1`, then
`|u m| ≤ c * ∏ j ∈ Finset.Ico 1 m, (1 + b j)` for all `m ≥ 1`. -/
theorem abs_le_gronwall_prod {u b : ℕ → ℝ} {c : ℝ} (hb : ∀ j, 0 ≤ b j)
    (hu : ∀ m, 1 ≤ m → |u m| ≤ c + ∑ j ∈ Finset.Ico 1 m, b j * |u j|)
    {m : ℕ} (hm : 1 ≤ m) :
    |u m| ≤ c * ∏ j ∈ Finset.Ico 1 m, (1 + b j) := by
  have hmain : ∀ k, 1 ≤ k →
      c + ∑ j ∈ Finset.Ico 1 k, b j * |u j| ≤ c * ∏ j ∈ Finset.Ico 1 k, (1 + b j) := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => simp
    | succ k hk ih =>
      have hIco : Finset.Ico 1 (k + 1) = insert k (Finset.Ico 1 k) := by
        ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
      have hnot : k ∉ Finset.Ico 1 k := by simp
      rw [hIco, Finset.sum_insert hnot, Finset.prod_insert hnot]
      have huk : |u k| ≤ c * ∏ j ∈ Finset.Ico 1 k, (1 + b j) := (hu k hk).trans ih
      calc
        c + (b k * |u k| + ∑ j ∈ Finset.Ico 1 k, b j * |u j|)
            = (c + ∑ j ∈ Finset.Ico 1 k, b j * |u j|) + b k * |u k| := by ring
        _ ≤ c * ∏ j ∈ Finset.Ico 1 k, (1 + b j) +
              b k * (c * ∏ j ∈ Finset.Ico 1 k, (1 + b j)) :=
            add_le_add ih (mul_le_mul_of_nonneg_left huk (hb k))
        _ = c * ((1 + b k) * ∏ j ∈ Finset.Ico 1 k, (1 + b j)) := by ring
  exact (hu m hm).trans (hmain m hm)

/-- Telescoping product-to-sum expansion
`∏ j ∈ Ico 1 m, (1 + b j) = 1 + ∑ j ∈ Ico 1 m, b j * ∏ k ∈ Ico (j + 1) m, (1 + b k)`. -/
theorem prod_one_add_eq_one_add_sum_prod (b : ℕ → ℝ) {m : ℕ} (hm : 1 ≤ m) :
    ∏ j ∈ Finset.Ico 1 m, (1 + b j) =
      1 + ∑ j ∈ Finset.Ico 1 m, b j * ∏ k ∈ Finset.Ico (j + 1) m, (1 + b k) := by
  induction m, hm using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    have hIco : Finset.Ico 1 (m + 1) = insert m (Finset.Ico 1 m) := by
      ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    have hnot : m ∉ Finset.Ico 1 m := by simp
    rw [hIco, Finset.prod_insert hnot, Finset.sum_insert hnot, ih,
      show Finset.Ico (m + 1) (m + 1) = ∅ by simp, Finset.prod_empty, mul_one]
    have hcongr :
        ∑ j ∈ Finset.Ico 1 m, b j * ∏ k ∈ Finset.Ico (j + 1) (m + 1), (1 + b k) =
          (1 + b m) * ∑ j ∈ Finset.Ico 1 m, b j * ∏ k ∈ Finset.Ico (j + 1) m, (1 + b k) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj1 : j + 1 ≤ m := (Finset.mem_Ico.mp hj).2
      have hIco' : Finset.Ico (j + 1) (m + 1) = insert m (Finset.Ico (j + 1) m) := by
        ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
      rw [hIco', Finset.prod_insert (by simp)]; ring
    rw [hcongr]; ring

/-- **Discrete Gronwall-Bellman inequality (Pachpatte sum-product form)**:
`|u m| ≤ c * (1 + ∑ j ∈ Ico 1 m, b j * ∏ k ∈ Ico (j + 1) m, (1 + b k))` for all `m ≥ 1`. -/
theorem abs_le_gronwall_sum_prod {u b : ℕ → ℝ} {c : ℝ} (hb : ∀ j, 0 ≤ b j)
    (hu : ∀ m, 1 ≤ m → |u m| ≤ c + ∑ j ∈ Finset.Ico 1 m, b j * |u j|)
    {m : ℕ} (hm : 1 ≤ m) :
    |u m| ≤ c * (1 + ∑ j ∈ Finset.Ico 1 m, b j * ∏ k ∈ Finset.Ico (j + 1) m, (1 + b k)) := by
  rw [← prod_one_add_eq_one_add_sum_prod b hm]
  exact abs_le_gronwall_prod hb hu hm

end DiscreteGronwall

/-! ### Two-sided Gamma comparability of `tCoeff` for `0 < α < 1`, `0 < γ` -/

section TBounds

private lemma ascPochhammer_eval_mul_Gamma {γ : ℝ} (hγ : 0 < γ) (l : ℕ) :
    (ascPochhammer ℝ l).eval γ * Real.Gamma γ = Real.Gamma ((l : ℝ) + γ) := by
  induction l with
  | zero => simp
  | succ l ih =>
    have hpos : (l : ℝ) + γ ≠ 0 := by positivity
    rw [ascPochhammer_succ_eval, Nat.cast_succ,
      show (l : ℝ) + 1 + γ = ((l : ℝ) + γ) + 1 by ring, Real.Gamma_add_one hpos, ← ih]
    ring

private lemma ascPochhammer_div_factorial_eq_Gamma {γ : ℝ} (hγ : 0 < γ) (l : ℕ) :
    (ascPochhammer ℝ l).eval γ / (l.factorial : ℝ) =
      (Real.Gamma γ)⁻¹ * (Real.Gamma ((l : ℝ) + γ) / Real.Gamma ((l : ℝ) + 1)) := by
  have hGγ : Real.Gamma γ ≠ 0 := (Real.Gamma_pos_of_pos hγ).ne'
  rw [← Real.Gamma_nat_eq_factorial l, ← ascPochhammer_eval_mul_Gamma hγ l]
  field_simp

private lemma rpow_add_one_nat_two_sided (s : ℝ) :
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ ∀ {l : ℕ}, 1 ≤ l →
      a * (l : ℝ) ^ s ≤ ((l : ℝ) + 1) ^ s ∧ ((l : ℝ) + 1) ^ s ≤ b * (l : ℝ) ^ s := by
  by_cases hs : 0 ≤ s
  · refine ⟨1, (2 : ℝ) ^ s, one_pos, Real.rpow_pos_of_pos two_pos s, fun {l} hl ↦ ?_⟩
    have hl1 : (1 : ℝ) ≤ l := by exact_mod_cast hl
    have hl0 : (0 : ℝ) < l := by positivity
    refine ⟨by rw [one_mul]; exact Real.rpow_le_rpow hl0.le (by linarith) hs, ?_⟩
    rw [← Real.mul_rpow two_pos.le hl0.le]
    exact Real.rpow_le_rpow (by positivity) (by linarith) hs
  · push Not at hs
    refine ⟨(2 : ℝ) ^ s, 1, Real.rpow_pos_of_pos two_pos s, one_pos, fun {l} hl ↦ ?_⟩
    have hl1 : (1 : ℝ) ≤ l := by exact_mod_cast hl
    have hl0 : (0 : ℝ) < l := by positivity
    refine ⟨?_, by rw [one_mul]; exact Real.rpow_le_rpow_of_nonpos hl0 (by linarith) hs.le⟩
    rw [← Real.mul_rpow two_pos.le hl0.le]
    exact Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) hs.le

private lemma exists_ascPochhammer_div_factorial_two_sided {γ : ℝ} (hγ : 0 < γ) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ ∀ {l : ℕ}, 1 ≤ l →
      c₁ * (l : ℝ) ^ (γ - 1) ≤ (ascPochhammer ℝ l).eval γ / (l.factorial : ℝ) ∧
        (ascPochhammer ℝ l).eval γ / (l.factorial : ℝ) ≤ c₂ * (l : ℝ) ^ (γ - 1) := by
  obtain ⟨a, b, ha, hb, hpow⟩ := rpow_add_one_nat_two_sided (γ - 1)
  have hGinv : 0 < (Real.Gamma γ)⁻¹ := inv_pos.mpr (Real.Gamma_pos_of_pos hγ)
  rcases lt_trichotomy γ 1 with hlt | rfl | hgt
  · obtain ⟨u₁, hu₁, hlo⟩ := Real.exists_mul_rpow_le_shiftedGammaRatio_nat hγ hlt
    obtain ⟨u₂, hu₂, hhi⟩ := Real.exists_shiftedGammaRatio_le_mul_rpow hγ hlt
    refine ⟨(Real.Gamma γ)⁻¹ * u₂⁻¹ * a, (Real.Gamma γ)⁻¹ * u₁⁻¹ * b,
      by positivity, by positivity, fun {l} hl ↦ ?_⟩
    rw [ascPochhammer_div_factorial_eq_Gamma hγ l]
    have hshift : Real.Gamma ((l : ℝ) + γ) / Real.Gamma ((l : ℝ) + 1) =
        (Real.shiftedGammaRatio 1 γ l)⁻¹ := by
      rw [Real.shiftedGammaRatio_def, inv_div, add_comm (1 : ℝ), add_comm γ]
    have hpos_r := Real.shiftedGammaRatio_pos (by positivity : 0 < 1 + (l : ℝ)) (by positivity)
    have hrpow_inv : (((l : ℝ) + 1) ^ (1 - γ))⁻¹ = ((l : ℝ) + 1) ^ (γ - 1) := by
      rw [← Real.rpow_neg (by positivity), neg_sub]
    rw [hshift]
    obtain ⟨hp1, hp2⟩ := hpow hl
    refine ⟨?_, ?_⟩
    · have h1 : u₂⁻¹ * ((l : ℝ) + 1) ^ (γ - 1) ≤ (Real.shiftedGammaRatio 1 γ l)⁻¹ := by
        rw [← hrpow_inv, ← mul_inv]
        exact inv_anti₀ hpos_r (hhi l (Nat.cast_nonneg l))
      calc
        (Real.Gamma γ)⁻¹ * u₂⁻¹ * a * (l : ℝ) ^ (γ - 1)
            = (Real.Gamma γ)⁻¹ * (u₂⁻¹ * (a * (l : ℝ) ^ (γ - 1))) := by ring
        _ ≤ (Real.Gamma γ)⁻¹ * (u₂⁻¹ * ((l : ℝ) + 1) ^ (γ - 1)) := by gcongr
        _ ≤ (Real.Gamma γ)⁻¹ * (Real.shiftedGammaRatio 1 γ l)⁻¹ := by gcongr
    · have h2 : (Real.shiftedGammaRatio 1 γ l)⁻¹ ≤ u₁⁻¹ * ((l : ℝ) + 1) ^ (γ - 1) := by
        rw [← hrpow_inv, ← mul_inv]
        exact inv_anti₀ (by positivity) (hlo l)
      calc
        (Real.Gamma γ)⁻¹ * (Real.shiftedGammaRatio 1 γ l)⁻¹
            ≤ (Real.Gamma γ)⁻¹ * (u₁⁻¹ * ((l : ℝ) + 1) ^ (γ - 1)) := by gcongr
        _ ≤ (Real.Gamma γ)⁻¹ * (u₁⁻¹ * (b * (l : ℝ) ^ (γ - 1))) := by gcongr
        _ = (Real.Gamma γ)⁻¹ * u₁⁻¹ * b * (l : ℝ) ^ (γ - 1) := by ring
  · refine ⟨1, 1, one_pos, one_pos, fun {l} _ ↦ ?_⟩
    rw [ascPochhammer_div_factorial_eq_Gamma hγ l]
    simp only [Real.Gamma_one, inv_one, one_mul, sub_self, Real.rpow_zero, mul_one]
    rw [div_self (Real.Gamma_pos_of_pos (by positivity : 0 < (l : ℝ) + 1)).ne']
    exact ⟨le_rfl, le_rfl⟩
  · obtain ⟨u₁, hu₁, hlo⟩ := Real.exists_mul_rpow_le_shiftedGammaRatio_nat one_pos hgt
    obtain ⟨u₂, hu₂, hhi⟩ := Real.exists_shiftedGammaRatio_le_mul_rpow one_pos hgt
    refine ⟨(Real.Gamma γ)⁻¹ * u₁ * a, (Real.Gamma γ)⁻¹ * u₂ * b,
      by positivity, by positivity, fun {l} hl ↦ ?_⟩
    rw [ascPochhammer_div_factorial_eq_Gamma hγ l]
    have hshift : Real.Gamma ((l : ℝ) + γ) / Real.Gamma ((l : ℝ) + 1) =
        Real.shiftedGammaRatio γ 1 l := by
      rw [Real.shiftedGammaRatio_def, add_comm γ, add_comm (1 : ℝ)]
    rw [hshift]
    obtain ⟨hp1, hp2⟩ := hpow hl
    refine ⟨?_, ?_⟩
    · calc
        (Real.Gamma γ)⁻¹ * u₁ * a * (l : ℝ) ^ (γ - 1)
            = (Real.Gamma γ)⁻¹ * (u₁ * (a * (l : ℝ) ^ (γ - 1))) := by ring
        _ ≤ (Real.Gamma γ)⁻¹ * (u₁ * ((l : ℝ) + 1) ^ (γ - 1)) := by gcongr
        _ ≤ (Real.Gamma γ)⁻¹ * Real.shiftedGammaRatio γ 1 l :=
            mul_le_mul_of_nonneg_left (hlo l) hGinv.le
    · calc
        (Real.Gamma γ)⁻¹ * Real.shiftedGammaRatio γ 1 l
            ≤ (Real.Gamma γ)⁻¹ * (u₂ * ((l : ℝ) + 1) ^ (γ - 1)) :=
            mul_le_mul_of_nonneg_left (hhi l (Nat.cast_nonneg l)) hGinv.le
        _ ≤ (Real.Gamma γ)⁻¹ * (u₂ * (b * (l : ℝ) ^ (γ - 1))) := by gcongr
        _ = (Real.Gamma γ)⁻¹ * u₂ * b * (l : ℝ) ^ (γ - 1) := by ring

private lemma rpow_mul_exp_neg_ratio_eq {L β x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    (y / x) ^ β * Real.exp (-L * (y - x)) * (x ^ β * Real.exp (-L * x)) =
      y ^ β * Real.exp (-L * y) := by
  rw [Real.div_rpow hy.le hx.le, show -L * (y - x) = -L * y + L * x by ring, Real.exp_add]
  have hxne : x ^ β ≠ 0 := (Real.rpow_pos_of_pos hx β).ne'
  have hexp : Real.exp (L * x) * Real.exp (-L * x) = 1 := by
    rw [← Real.exp_add, show L * x + -L * x = 0 by ring, Real.exp_zero]
  calc
    y ^ β / x ^ β * (Real.exp (-L * y) * Real.exp (L * x)) * (x ^ β * Real.exp (-L * x))
        = y ^ β * (x ^ β / x ^ β) * Real.exp (-L * y) *
            (Real.exp (L * x) * Real.exp (-L * x)) := by ring
    _ = y ^ β * 1 * Real.exp (-L * y) * 1 := by rw [div_self hxne, hexp]
    _ = y ^ β * Real.exp (-L * y) := by ring

private lemma rpow_mul_exp_neg_monotoneOn {L β : ℝ} (hL : 0 < L) (hβ : 0 < β) :
    MonotoneOn (fun x : ℝ ↦ x ^ β * Real.exp (-L * x)) (Set.Icc 0 (β / L)) := by
  intro x hx y hy hxy
  rcases hx.1.eq_or_lt with rfl | hxpos
  · dsimp only; rw [Real.zero_rpow hβ.ne', zero_mul]
    exact mul_nonneg (Real.rpow_nonneg hy.1 β) (Real.exp_pos _).le
  · have hypos : 0 < y := hxpos.trans_le hxy
    have hlog : 1 - x / y ≤ Real.log (y / x) := by
      have h1 := Real.log_le_sub_one_of_pos (div_pos hxpos hypos)
      rw [Real.log_div hxpos.ne' hypos.ne', ← neg_sub (Real.log y) (Real.log x),
        ← Real.log_div hypos.ne' hxpos.ne'] at h1
      linarith
    have hstep : L * (y - x) ≤ β * Real.log (y / x) := by
      have hy_le : L * y ≤ β := by linarith [(le_div_iff₀ hL).mp hy.2]
      have h1 : L * (y - x) ≤ β * (1 - x / y) := by
        calc
          L * (y - x) = (L * y) * (1 - x / y) := by field_simp [hypos.ne']
          _ ≤ β * (1 - x / y) := mul_le_mul_of_nonneg_right hy_le
                (sub_nonneg.mpr ((div_le_one hypos).mpr hxy))
      exact h1.trans (mul_le_mul_of_nonneg_left hlog hβ.le)
    have hratio : 1 ≤ (y / x) ^ β * Real.exp (-L * (y - x)) := by
      rw [Real.rpow_def_of_pos (div_pos hypos hxpos), mul_comm (Real.log (y / x)) β,
        ← Real.exp_add, Real.one_le_exp_iff]
      linarith
    have hmul := mul_le_mul_of_nonneg_right hratio
      (mul_pos (Real.rpow_pos_of_pos hxpos β) (Real.exp_pos (-L * x))).le
    rwa [one_mul, rpow_mul_exp_neg_ratio_eq hxpos hypos] at hmul

private lemma rpow_mul_exp_neg_antitoneOn {L β : ℝ} (hL : 0 < L) (hβ : 0 < β) :
    AntitoneOn (fun x : ℝ ↦ x ^ β * Real.exp (-L * x)) (Set.Ici (β / L)) := by
  intro x hx y hy hxy
  have hxpos : 0 < x := lt_of_lt_of_le (div_pos hβ hL) hx
  have hypos : 0 < y := hxpos.trans_le hxy
  have hlog : Real.log (y / x) ≤ (y - x) / x := by
    have h1 := Real.log_le_sub_one_of_pos (div_pos hypos hxpos)
    rwa [show y / x - 1 = (y - x) / x by field_simp [hxpos.ne']] at h1
  have hstep : β * Real.log (y / x) ≤ L * (y - x) := by
    have hbx : β ≤ L * x := by linarith [(div_le_iff₀ hL).mp hx]
    have h1 : β * ((y - x) / x) ≤ L * (y - x) := by
      calc
        β * ((y - x) / x) ≤ (L * x) * ((y - x) / x) :=
          mul_le_mul_of_nonneg_right hbx (div_nonneg (sub_nonneg.mpr hxy) hxpos.le)
        _ = L * (y - x) := by field_simp [hxpos.ne']
    exact (mul_le_mul_of_nonneg_left hlog hβ.le).trans h1
  have hratio : (y / x) ^ β * Real.exp (-L * (y - x)) ≤ 1 := by
    rw [Real.rpow_def_of_pos (div_pos hypos hxpos), mul_comm (Real.log (y / x)) β,
      ← Real.exp_add, Real.exp_le_one_iff]
    linarith
  have hmul := mul_le_mul_of_nonneg_right hratio
    (mul_pos (Real.rpow_pos_of_pos hxpos β) (Real.exp_pos (-L * x))).le
  rwa [one_mul, rpow_mul_exp_neg_ratio_eq hxpos hypos] at hmul

private lemma setIntegral_Ioc_nat_ge_le {g : ℝ → ℝ} {l : ℕ} {C : ℝ}
    (hint : MeasureTheory.IntegrableOn g (Set.Ioc (l : ℝ) ((l : ℝ) + 1))) :
    ((∀ x ∈ Set.Ioc (l : ℝ) ((l : ℝ) + 1), C ≤ g x) →
        C ≤ ∫ x in Set.Ioc (l : ℝ) ((l : ℝ) + 1), g x) ∧
      ((∀ x ∈ Set.Ioc (l : ℝ) ((l : ℝ) + 1), g x ≤ C) →
        (∫ x in Set.Ioc (l : ℝ) ((l : ℝ) + 1), g x) ≤ C) := by
  have hne : MeasureTheory.volume (Set.Ioc (l : ℝ) ((l : ℝ) + 1)) ≠ ⊤ := by
    rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top
  have hvol : MeasureTheory.volume.real (Set.Ioc (l : ℝ) ((l : ℝ) + 1)) = 1 := by
    rw [Real.volume_real_Ioc_of_le (by linarith)]; ring
  refine ⟨fun hge ↦ ?_, fun hle ↦ ?_⟩
  · simpa [MeasureTheory.setIntegral_const, hvol] using
      MeasureTheory.setIntegral_mono_on (MeasureTheory.integrableOn_const hne) hint
        measurableSet_Ioc hge
  · simpa [MeasureTheory.setIntegral_const, hvol] using
      MeasureTheory.setIntegral_mono_on hint (MeasureTheory.integrableOn_const hne)
        measurableSet_Ioc hle

private lemma rpow_mul_exp_neg_hasSum_integral {L p : ℝ} (hL : 0 < L) (hp : 1 < p) :
    HasSum (fun l : ℕ ↦
        ∫ x in Set.Ioc (l : ℝ) ((l : ℝ) + 1), x ^ (p - 1) * Real.exp (-L * x))
      ((1 / L) ^ p * Real.Gamma p) ∧
      (∀ l : ℕ, MeasureTheory.IntegrableOn (fun x : ℝ ↦ x ^ (p - 1) * Real.exp (-L * x))
        (Set.Ioc (l : ℝ) ((l : ℝ) + 1))) := by
  have hint_Ioi : MeasureTheory.IntegrableOn (fun x : ℝ ↦ x ^ (p - 1) * Real.exp (-L * x))
      (Set.Ioi 0) := by
    simpa [neg_mul] using TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi (by positivity : 0 < p) hL
  have hI_val : ∫ x in Set.Ioi (0 : ℝ), x ^ (p - 1) * Real.exp (-L * x) =
      (1 / L) ^ p * Real.Gamma p := by
    simpa [neg_mul] using Real.integral_rpow_mul_exp_neg_mul_Ioi (by positivity : 0 < p) hL
  have hiUnion : (⋃ l : ℕ, Set.Ioc (l : ℝ) ((l : ℝ) + 1)) = Set.Ioi (0 : ℝ) := by
    ext x; simp only [Set.mem_iUnion, Set.mem_Ioc, Set.mem_Ioi]
    refine ⟨fun ⟨l, hl1, _⟩ ↦ lt_of_le_of_lt (Nat.cast_nonneg l) hl1, fun hx ↦ ?_⟩
    have hc : 1 ≤ ⌈x⌉₊ := Nat.ceil_pos.mpr hx
    exact ⟨⌈x⌉₊ - 1,
      by rw [Nat.cast_sub hc, Nat.cast_one]; linarith [Nat.ceil_lt_add_one hx.le],
      by rw [← Nat.cast_add_one, Nat.sub_add_cancel hc]; exact Nat.le_ceil x⟩
  have hdisj : Pairwise fun a b : ℕ ↦
      Disjoint (Set.Ioc (a : ℝ) ((a : ℝ) + 1)) (Set.Ioc (b : ℝ) ((b : ℝ) + 1)) := by
    intro a b hab; rw [Set.disjoint_iff]; intro x ⟨hxa, hxb⟩
    rcases lt_or_gt_of_ne hab with hlt | hgt
    · have h1 : (a : ℝ) + 1 ≤ b := by exact_mod_cast Nat.succ_le_of_lt hlt
      linarith [hxa.2, hxb.1]
    · have h1 : (b : ℝ) + 1 ≤ a := by exact_mod_cast Nat.succ_le_of_lt hgt
      linarith [hxa.1, hxb.2]
  have hhas := MeasureTheory.hasSum_integral_iUnion (fun _ : ℕ ↦ measurableSet_Ioc) hdisj
    (by rwa [hiUnion])
  rw [hiUnion, hI_val] at hhas
  exact ⟨hhas, fun l ↦ hint_Ioi.mono_set fun x hx ↦ lt_of_le_of_lt (Nat.cast_nonneg l) hx.1⟩

private lemma expPoly_max_le_gamma_integral {L p : ℝ} (hL : 0 < L) (hp : 1 < p) :
    Real.expPolyMaxValue L 1 (p - 1) ≤
      (L * Real.exp 1 / Real.sqrt (2 * Real.pi)) * p ^ (-(1 / 2 : ℝ)) *
        ((1 / L) ^ p * Real.Gamma p) := by
  have hp0 : 0 < p := by positivity
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hst := Real.sqrt_two_pi_mul_rpow_lt_Gamma hp0
  have hsplit : p ^ (p - 1 / 2) = p ^ (1 / 2 : ℝ) * p ^ (p - 1) := by
    rw [← Real.rpow_add hp0]; congr 1; ring
  have hexp : Real.exp (-p) = (Real.exp 1)⁻¹ * (Real.exp 1) ^ (-(p - 1)) := by
    rw [show -p = -1 + -(p - 1) by ring, Real.exp_add, Real.exp_neg 1, Real.exp_one_rpow]
  have hLpow : (1 / L) ^ p = L⁻¹ * (L⁻¹) ^ (p - 1) := by
    conv_lhs => rw [one_div, show p = 1 + (p - 1) by ring, Real.rpow_add (inv_pos.mpr hL),
      Real.rpow_one]
  have hrhs :
      Real.sqrt (2 * Real.pi) * p ^ (p - 1 / 2) * Real.exp (-p) * (1 / L) ^ p =
        Real.sqrt (2 * Real.pi) * p ^ (1 / 2 : ℝ) * (L * Real.exp 1)⁻¹ *
          (p / (L * Real.exp 1)) ^ (p - 1) := by
    have hdiv : (p / (L * Real.exp 1)) ^ (p - 1) =
        p ^ (p - 1) * (L⁻¹) ^ (p - 1) * (Real.exp 1) ^ (-(p - 1)) := by
      rw [div_eq_mul_inv, Real.mul_rpow hp0.le (inv_nonneg.mpr (by positivity)),
        mul_inv, Real.mul_rpow (inv_nonneg.mpr hL.le) (inv_nonneg.mpr (Real.exp_pos 1).le),
        Real.inv_rpow (Real.exp_pos 1).le, ← Real.rpow_neg (Real.exp_pos 1).le]; ring
    rw [hsplit, hexp, hLpow, hdiv]; ring
  have hMle : Real.expPolyMaxValue L 1 (p - 1) ≤ (p / (L * Real.exp 1)) ^ (p - 1) := by
    rw [Real.expPolyMaxValue_def, mul_one, div_one]
    exact Real.rpow_le_rpow (by positivity)
      (div_le_div_of_nonneg_right (by linarith) (by positivity)) hp1.le
  have hIgt : Real.sqrt (2 * Real.pi) * p ^ (1 / 2 : ℝ) * (L * Real.exp 1)⁻¹ *
      Real.expPolyMaxValue L 1 (p - 1) < (1 / L) ^ p * Real.Gamma p := by
    have hlt := mul_lt_mul_of_pos_right hst (Real.rpow_pos_of_pos (one_div_pos.mpr hL) p)
    rw [hrhs] at hlt
    exact (mul_le_mul_of_nonneg_left hMle (by positivity)).trans_lt
      (by rw [mul_comm ((1 / L) ^ p)]; exact hlt)
  have hcancel : (L * Real.exp 1 / Real.sqrt (2 * Real.pi)) * p ^ (-(1 / 2 : ℝ)) *
      (Real.sqrt (2 * Real.pi) * p ^ (1 / 2 : ℝ) * (L * Real.exp 1)⁻¹) = 1 := by
    have hp_canc : p ^ (-(1 / 2 : ℝ)) * p ^ (1 / 2 : ℝ) = 1 := by
      rw [← Real.rpow_add hp0, neg_add_cancel, Real.rpow_zero]
    have hsq_ne : Real.sqrt (2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    have hle_ne : L * Real.exp 1 ≠ 0 := by positivity
    calc
      _ = ((L * Real.exp 1) * (L * Real.exp 1)⁻¹) *
            (Real.sqrt (2 * Real.pi) / Real.sqrt (2 * Real.pi)) *
            (p ^ (-(1 / 2 : ℝ)) * p ^ (1 / 2 : ℝ)) := by ring
      _ = 1 := by rw [mul_inv_cancel₀ hle_ne, div_self hsq_ne, hp_canc, mul_one, mul_one]
  calc
    Real.expPolyMaxValue L 1 (p - 1)
        = ((L * Real.exp 1 / Real.sqrt (2 * Real.pi)) * p ^ (-(1 / 2 : ℝ)) *
            (Real.sqrt (2 * Real.pi) * p ^ (1 / 2 : ℝ) * (L * Real.exp 1)⁻¹)) *
            Real.expPolyMaxValue L 1 (p - 1) := by rw [hcancel, one_mul]
    _ = (L * Real.exp 1 / Real.sqrt (2 * Real.pi)) * p ^ (-(1 / 2 : ℝ)) *
          (Real.sqrt (2 * Real.pi) * p ^ (1 / 2 : ℝ) * (L * Real.exp 1)⁻¹ *
            Real.expPolyMaxValue L 1 (p - 1)) := by ring
    _ ≤ (L * Real.exp 1 / Real.sqrt (2 * Real.pi)) * p ^ (-(1 / 2 : ℝ)) *
          ((1 / L) ^ p * Real.Gamma p) := mul_le_mul_of_nonneg_left hIgt.le (by positivity)

private lemma tsum_rpow_mul_exp_neg_le {L p : ℝ} (hL : 0 < L) (hp : 1 < p) :
    Summable (fun l : ℕ ↦ if l = 0 then (0 : ℝ) else (l : ℝ) ^ (p - 1) * Real.exp (-L * l)) ∧
      (∑' l : ℕ, if l = 0 then (0 : ℝ) else (l : ℝ) ^ (p - 1) * Real.exp (-L * l)) ≤
        (2 + 2 * (L * Real.exp 1 / Real.sqrt (2 * Real.pi))) * ((1 / L) ^ p * Real.Gamma p) := by
  set β : ℝ := p - 1
  have hβ : 0 < β := sub_pos.mpr hp
  set g : ℝ → ℝ := fun x ↦ x ^ β * Real.exp (-L * x)
  set f : ℕ → ℝ := fun l ↦ if l = 0 then 0 else g l
  have hg_nn : ∀ x : ℝ, 0 ≤ x → 0 ≤ g x := fun x hx ↦
    mul_nonneg (Real.rpow_nonneg hx β) (Real.exp_pos _).le
  have hf_nn : ∀ l : ℕ, 0 ≤ f l := fun l ↦ by
    dsimp [f]; split_ifs <;> [exact le_rfl; exact hg_nn l (Nat.cast_nonneg l)]
  obtain ⟨hhasSum, hint_sub⟩ := rpow_mul_exp_neg_hasSum_integral hL hp
  set J : ℕ → ℝ := fun l ↦ ∫ x in Set.Ioc (l : ℝ) ((l : ℝ) + 1), g x
  have hJ_nn : ∀ l : ℕ, 0 ≤ J l := fun l ↦
    MeasureTheory.setIntegral_nonneg measurableSet_Ioc fun x hx ↦
      hg_nn x (le_trans (Nat.cast_nonneg l) hx.1.le)
  set M : ℝ := Real.expPolyMaxValue L 1 β
  have hM_nn : 0 ≤ M := (Real.expPolyMaxValue_pos hL one_pos hβ).le
  have hg_le_M : ∀ x : ℝ, 0 ≤ x → g x ≤ M := fun x hx ↦ by
    simpa [g, M, Real.expPolyMaxValue_def] using Real.rpow_mul_exp_neg_mul_rpow_le hL one_pos hβ hx
  have hmono := rpow_mul_exp_neg_monotoneOn hL hβ
  have hanti := rpow_mul_exp_neg_antitoneOn hL hβ
  set k : ℕ := ⌊β / L⌋₊
  have hmaj : ∀ l : ℕ, f l ≤ (if l + 1 ≤ k then J l else 0) +
      (if l = k ∨ l = k + 1 then M else 0) + (if k + 2 ≤ l then J (l - 1) else 0) := by
    intro l
    have h0a : 0 ≤ if l + 1 ≤ k then J l else 0 := by split_ifs <;> [exact hJ_nn l; exact le_rfl]
    have h0b : 0 ≤ if l = k ∨ l = k + 1 then M else 0 := by
      split_ifs <;> [exact hM_nn; exact le_rfl]
    have h0c : 0 ≤ if k + 2 ≤ l then J (l - 1) else 0 := by
      split_ifs <;> [exact hJ_nn (l - 1); exact le_rfl]
    rcases eq_or_ne l 0 with rfl | hl0
    · simp only [f, ↓reduceIte]; linarith
    · by_cases h1 : l + 1 ≤ k
      · have hk_le : (l : ℝ) + 1 ≤ β / L :=
          (by exact_mod_cast h1 : (l : ℝ) + 1 ≤ (k : ℝ)).trans (Nat.floor_le (div_pos hβ hL).le)
        have hle : f l ≤ J l := by
          dsimp [f]; rw [ite_eq_right hl0]
          refine (setIntegral_Ioc_nat_ge_le (hint_sub l)).1 fun x hx ↦ hmono ?_ ?_ hx.1.le
          · exact ⟨Nat.cast_nonneg l, le_trans (by linarith) hk_le⟩
          · exact ⟨le_trans (Nat.cast_nonneg l) hx.1.le, hx.2.trans hk_le⟩
        simp only [h1, ↓reduceIte]; linarith
      · by_cases h2 : l = k ∨ l = k + 1
        · have hle : f l ≤ M := by
            dsimp [f]; rw [ite_eq_right hl0]; exact hg_le_M l (Nat.cast_nonneg l)
          simp only [h2, ↓reduceIte]; linarith
        · have h3 : k + 2 ≤ l := by omega
          have hk_lt : β / L < ((l - 1 : ℕ) : ℝ) :=
            (Nat.lt_floor_add_one (β / L)).trans_le (by exact_mod_cast (by omega : k + 1 ≤ l - 1))
          have hle : f l ≤ J (l - 1) := by
            dsimp [f]; rw [ite_eq_right hl0]
            refine (setIntegral_Ioc_nat_ge_le (hint_sub (l - 1))).1 fun x hx ↦ ?_
            have hcast : ((l - 1 : ℕ) : ℝ) + 1 = (l : ℝ) := by
              rw [← Nat.cast_add_one, Nat.sub_add_cancel (by omega : 1 ≤ l)]
            have hx_mem : x ∈ Set.Ici (β / L) := hk_lt.le.trans hx.1.le
            have hl_mem : (l : ℝ) ∈ Set.Ici (β / L) := by
              rw [Set.mem_Ici, ← hcast]; linarith [hk_lt]
            have hx_le : x ≤ (l : ℝ) := by rw [← hcast]; exact hx.2
            exact hanti hx_mem hl_mem hx_le
          simp only [h3, ↓reduceIte]; linarith
  have hpartial : ∀ N : ℕ, ∑ l ∈ Finset.range N, f l ≤
      2 * ((1 / L) ^ p * Real.Gamma p) + 2 * M := by
    intro N
    have hsum1 : ∑ l ∈ Finset.range N, (if l + 1 ≤ k then J l else 0) ≤
        (1 / L) ^ p * Real.Gamma p :=
      (Finset.sum_le_sum fun l _ ↦ by split_ifs <;> [exact le_rfl; exact hJ_nn l]).trans
        ((hhasSum.summable.sum_le_tsum _ fun l _ ↦ hJ_nn l).trans_eq hhasSum.tsum_eq)
    have hsum2 : ∑ l ∈ Finset.range N, (if l = k ∨ l = k + 1 then M else 0) ≤ 2 * M := by
      have hsub : (Finset.range N).filter (fun l ↦ l = k ∨ l = k + 1) ⊆ {k, k + 1} :=
        fun l hl ↦ by simp only [Finset.mem_filter, Finset.mem_insert,
          Finset.mem_singleton] at hl ⊢; exact hl.2
      rw [← Finset.sum_filter]
      refine (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ ↦ hM_nn)).trans ?_
      rw [Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_le_two) hM_nn
    have hsum3 : ∑ l ∈ Finset.range N, (if k + 2 ≤ l then J (l - 1) else 0) ≤
        (1 / L) ^ p * Real.Gamma p := by
      have hterm : ∑ l ∈ Finset.range N, (if k + 2 ≤ l then J (l - 1) else 0) ≤
          ∑ l ∈ Finset.range N, J l := by
        cases N with
        | zero => simp
        | succ N =>
          rw [Finset.sum_range_succ', ite_eq_right (by omega : ¬ k + 2 ≤ 0), add_zero]
          refine (Finset.sum_le_sum fun i _ ↦ ?_).trans
            (by rw [Finset.sum_range_succ]; exact le_add_of_nonneg_right (hJ_nn N))
          rw [Nat.add_sub_cancel]; split_ifs <;> [exact le_rfl; exact hJ_nn i]
      exact hterm.trans ((hhasSum.summable.sum_le_tsum _ fun l _ ↦ hJ_nn l).trans_eq
        hhasSum.tsum_eq)
    have htot := calc
      ∑ l ∈ Finset.range N, f l
          ≤ ∑ l ∈ Finset.range N, ((if l + 1 ≤ k then J l else 0) +
              (if l = k ∨ l = k + 1 then M else 0) + (if k + 2 ≤ l then J (l - 1) else 0)) :=
            Finset.sum_le_sum fun l _ ↦ hmaj l
      _ = (∑ l ∈ Finset.range N, (if l + 1 ≤ k then J l else 0)) +
            (∑ l ∈ Finset.range N, (if l = k ∨ l = k + 1 then M else 0)) +
            ∑ l ∈ Finset.range N, (if k + 2 ≤ l then J (l - 1) else 0) := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
    linarith
  have hsum : Summable f := summable_of_sum_range_le hf_nn hpartial
  have htsum_le : ∑' l : ℕ, f l ≤ 2 * ((1 / L) ^ p * Real.Gamma p) + 2 * M :=
    hsum.tsum_le_of_sum_range_le hpartial
  have hM_simple : M ≤ (L * Real.exp 1 / Real.sqrt (2 * Real.pi)) *
      ((1 / L) ^ p * Real.Gamma p) :=
    (expPoly_max_le_gamma_integral hL hp).trans (mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_right (by positivity) (Real.rpow_le_one_of_one_le_of_nonpos hp.le
        (by norm_num))) (by positivity))
  refine ⟨hsum, htsum_le.trans ?_⟩
  linarith

private lemma le_tsum_rpow_mul_exp_neg_of_large {L p : ℝ} (hL : 0 < L)
    (hp_large : max (L + 1) ((2 * L * Real.exp 1 / Real.sqrt (2 * Real.pi)) ^ 2) ≤ p) :
    (1 / 4 : ℝ) * ((1 / L) ^ p * Real.Gamma p) ≤
      ∑' l : ℕ, if l = 0 then (0 : ℝ) else (l : ℝ) ^ (p - 1) * Real.exp (-L * l) := by
  have hpL : L + 1 ≤ p := (le_max_left _ _).trans hp_large
  have hpSq : (2 * L * Real.exp 1 / Real.sqrt (2 * Real.pi)) ^ 2 ≤ p :=
    (le_max_right _ _).trans hp_large
  have hp : 1 < p := by linarith
  set β : ℝ := p - 1
  have hβ : 0 < β := sub_pos.mpr hp
  set g : ℝ → ℝ := fun x ↦ x ^ β * Real.exp (-L * x)
  set f : ℕ → ℝ := fun l ↦ if l = 0 then 0 else g l
  have hg_nn : ∀ x : ℝ, 0 ≤ x → 0 ≤ g x := fun x hx ↦
    mul_nonneg (Real.rpow_nonneg hx β) (Real.exp_pos _).le
  obtain ⟨hhasSum, hint_sub⟩ := rpow_mul_exp_neg_hasSum_integral hL hp
  set M : ℝ := Real.expPolyMaxValue L 1 β
  have hM_nn : 0 ≤ M := (Real.expPolyMaxValue_pos hL one_pos hβ).le
  have hg_le_M : ∀ x : ℝ, 0 ≤ x → g x ≤ M := fun x hx ↦ by
    simpa [g, M, Real.expPolyMaxValue_def] using Real.rpow_mul_exp_neg_mul_rpow_le hL one_pos hβ hx
  have hmono := rpow_mul_exp_neg_monotoneOn hL hβ
  have hanti := rpow_mul_exp_neg_antitoneOn hL hβ
  set k : ℕ := ⌊β / L⌋₊
  have hsum_f := (tsum_rpow_mul_exp_neg_le hL hp).1
  have hsum_shift : Summable (fun l : ℕ ↦ g ((l : ℝ) + 1)) := by
    have heq : (fun l : ℕ ↦ g ((l : ℝ) + 1)) = (fun l : ℕ ↦ f (l + 1)) := by
      funext l; simp [f]
    rw [heq]; exact (summable_nat_add_iff 1).mpr hsum_f
  have htsum_shift : ∑' l : ℕ, g ((l : ℝ) + 1) = ∑' l : ℕ, f l := by
    have heq : (fun l : ℕ ↦ g ((l : ℝ) + 1)) = (fun l : ℕ ↦
        if l + 1 = 0 then (0 : ℝ) else ((l + 1 : ℕ) : ℝ) ^ (p - 1) *
          Real.exp (-L * ((l + 1 : ℕ) : ℝ))) := by
      funext l; simp [g, β]
    rw [heq]
    have h0 := hsum_f.tsum_eq_zero_add
    simp only [↓reduceIte, zero_add] at h0
    exact h0.symm
  have hmaj_term : ∀ l : ℕ,
      (∫ x in Set.Ioc (l : ℝ) ((l : ℝ) + 1), g x) ≤
        (if l = k then M else 0) + g ((l : ℝ) + 1) + f l := by
    intro l
    have hg_l1 : 0 ≤ g ((l : ℝ) + 1) := hg_nn _ (by positivity)
    have hf_l : 0 ≤ f l := by
      dsimp [f]; split_ifs <;> [exact le_rfl; exact hg_nn _ (Nat.cast_nonneg l)]
    have hM_ite : 0 ≤ (if l = k then M else 0) := by split_ifs <;> [exact hM_nn; exact le_rfl]
    rcases lt_trichotomy l k with hlt | rfl | hgt
    · have hk_le : (l : ℝ) + 1 ≤ β / L :=
        (by exact_mod_cast Nat.succ_le_of_lt hlt : (l : ℝ) + 1 ≤ (k : ℝ)).trans
          (Nat.floor_le (div_pos hβ hL).le)
      have hint_le : (∫ x in Set.Ioc (l : ℝ) ((l : ℝ) + 1), g x) ≤ g ((l : ℝ) + 1) :=
        (setIntegral_Ioc_nat_ge_le (hint_sub l)).2 fun x hx ↦
          hmono ⟨le_trans (Nat.cast_nonneg l) hx.1.le, hx.2.trans hk_le⟩
            ⟨by positivity, hk_le⟩ hx.2
      linarith
    · have hint_le : (∫ x in Set.Ioc (k : ℝ) ((k : ℝ) + 1), g x) ≤ M :=
        (setIntegral_Ioc_nat_ge_le (hint_sub k)).2 fun x hx ↦
          hg_le_M x (le_trans (Nat.cast_nonneg k) hx.1.le)
      simp only [↓reduceIte]; linarith
    · have hk_lt : β / L < (l : ℝ) :=
        (Nat.lt_floor_add_one (β / L)).trans_le (by exact_mod_cast Nat.succ_le_of_lt hgt)
      have hl0 : l ≠ 0 := by omega
      have hint_le : (∫ x in Set.Ioc (l : ℝ) ((l : ℝ) + 1), g x) ≤ f l := by
        dsimp [f]; rw [ite_eq_right hl0]
        exact (setIntegral_Ioc_nat_ge_le (hint_sub l)).2 fun x hx ↦
          hanti hk_lt.le (hk_lt.le.trans hx.1.le) hx.1.le
      linarith
  have hsum_ind : Summable (fun l : ℕ ↦ if l = k then M else 0) :=
    summable_of_ne_finset_zero (s := {k}) fun l hl ↦ by
      simp only [Finset.mem_singleton] at hl; simp [hl]
  have htsum_ind : (∑' l : ℕ, if l = k then M else 0) = M := by
    rw [tsum_eq_single k (fun l hl ↦ by simp [hl])]; simp
  have hI_le : (1 / L) ^ p * Real.Gamma p ≤ M + 2 * ∑' l : ℕ, f l := by
    have h1 : (1 / L) ^ p * Real.Gamma p =
        ∑' l : ℕ, ∫ x in Set.Ioc (l : ℝ) ((l : ℝ) + 1), g x := hhasSum.tsum_eq.symm
    have h2 : (∑' l : ℕ, ∫ x in Set.Ioc (l : ℝ) ((l : ℝ) + 1), g x) ≤
        ∑' l : ℕ, ((if l = k then M else 0) + g ((l : ℝ) + 1) + f l) :=
      hhasSum.summable.tsum_le_tsum hmaj_term ((hsum_ind.add hsum_shift).add hsum_f)
    have h3 : (∑' l : ℕ, ((if l = k then M else 0) + g ((l : ℝ) + 1) + f l)) =
        (∑' l : ℕ, if l = k then M else 0) + (∑' l : ℕ, g ((l : ℝ) + 1)) + ∑' l : ℕ, f l := by
      rw [Summable.tsum_add (hsum_ind.add hsum_shift) hsum_f,
        Summable.tsum_add hsum_ind hsum_shift]
    rw [htsum_ind, htsum_shift] at h3
    linarith
  have hp_half : 2 * L * Real.exp 1 / Real.sqrt (2 * Real.pi) ≤ p ^ (1 / 2 : ℝ) := by
    rw [← Real.sqrt_eq_rpow]; exact Real.le_sqrt_of_sq_le hpSq
  have hfac_half : (L * Real.exp 1 / Real.sqrt (2 * Real.pi)) * p ^ (-(1 / 2 : ℝ)) ≤ 1 / 2 := by
    have hp_pos : (0 : ℝ) < p := by positivity
    calc
      (L * Real.exp 1 / Real.sqrt (2 * Real.pi)) * p ^ (-(1 / 2 : ℝ))
          = (L * Real.exp 1 / Real.sqrt (2 * Real.pi)) / p ^ (1 / 2 : ℝ) := by
            rw [Real.rpow_neg hp_pos.le]; simp only [div_eq_mul_inv]
      _ ≤ (L * Real.exp 1 / Real.sqrt (2 * Real.pi)) /
            (2 * L * Real.exp 1 / Real.sqrt (2 * Real.pi)) := by gcongr
      _ = 1 / 2 := by field_simp [(by positivity : Real.sqrt (2 * Real.pi) ≠ 0), hL.ne']
  have hM_half : M ≤ (1 / 2 : ℝ) * ((1 / L) ^ p * Real.Gamma p) :=
    (expPoly_max_le_gamma_integral hL hp).trans (mul_le_mul_of_nonneg_right hfac_half
      (by positivity))
  linarith

private lemma abs_tCoeff_eq_scaled_tsum {α γ : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hγ : 0 < γ)
    {n : ℕ} (hn : 1 ≤ n) :
    |tCoeff α γ n| = (1 - α) ^ γ * (γ ^ n)⁻¹ *
      ∑' l : ℕ, if l = 0 then (0 : ℝ)
        else (l : ℝ) ^ n * ((ascPochhammer ℝ l).eval γ / (l.factorial : ℝ)) *
          Real.exp (-Real.log α⁻¹ * l) := by
  have hαabs : |α| < 1 := abs_lt.mpr ⟨by linarith, hα1⟩
  rw [abs_tCoeff_eq hα0 hα1 hγ n, tCoeff_eq_tsum hαabs n]
  have hsign : (-1 : ℝ) ^ n * ((-1 : ℝ) ^ n * (γ ^ n)⁻¹ * (1 - α) ^ γ *
      ∑' l : ℕ, (l : ℝ) ^ n * ((ascPochhammer ℝ l).eval γ / (l.factorial : ℝ)) * α ^ l) =
      (1 - α) ^ γ * (γ ^ n)⁻¹ *
        ∑' l : ℕ, (l : ℝ) ^ n * ((ascPochhammer ℝ l).eval γ / (l.factorial : ℝ)) * α ^ l := by
    have h1 : (-1 : ℝ) ^ n * (-1 : ℝ) ^ n = 1 := by rw [← mul_pow]; simp
    calc
      _ = ((-1 : ℝ) ^ n * (-1 : ℝ) ^ n) * ((1 - α) ^ γ * (γ ^ n)⁻¹ *
          ∑' l : ℕ, (l : ℝ) ^ n * ((ascPochhammer ℝ l).eval γ / (l.factorial : ℝ)) * α ^ l) := by
            ring
      _ = _ := by rw [h1, one_mul]
  rw [hsign]; congr 1; refine tsum_congr fun l ↦ ?_
  have hexp_a : Real.exp (-Real.log α⁻¹ * l) = α ^ l := by
    rw [Real.log_inv, neg_neg, mul_comm, Real.exp_nat_mul, Real.exp_log hα0]
  rw [hexp_a]
  cases l with
  | zero => simp [Nat.ne_of_gt hn]
  | succ l => simp

private lemma tCoeff_exp_tsum_two_sided {α γ : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hγ : 0 < γ)
    {c₁ c₂ : ℝ}
    (hpoch : ∀ {l : ℕ}, 1 ≤ l →
      c₁ * (l : ℝ) ^ (γ - 1) ≤ (ascPochhammer ℝ l).eval γ / (l.factorial : ℝ) ∧
        (ascPochhammer ℝ l).eval γ / (l.factorial : ℝ) ≤ c₂ * (l : ℝ) ^ (γ - 1))
    {n : ℕ} (hn : 1 ≤ n) :
    let L : ℝ := Real.log α⁻¹
    c₁ * (∑' l : ℕ, if l = 0 then (0 : ℝ) else
        (l : ℝ) ^ ((n : ℝ) + γ - 1) * Real.exp (-L * l)) ≤
      (∑' l : ℕ, if l = 0 then (0 : ℝ) else
        (l : ℝ) ^ n * ((ascPochhammer ℝ l).eval γ / (l.factorial : ℝ)) * Real.exp (-L * l)) ∧
      (∑' l : ℕ, if l = 0 then (0 : ℝ) else
        (l : ℝ) ^ n * ((ascPochhammer ℝ l).eval γ / (l.factorial : ℝ)) * Real.exp (-L * l)) ≤
        c₂ * (∑' l : ℕ, if l = 0 then (0 : ℝ) else
          (l : ℝ) ^ ((n : ℝ) + γ - 1) * Real.exp (-L * l)) := by
  intro L
  have hL : 0 < L := Real.log_pos (one_lt_inv_iff₀.mpr ⟨hα0, hα1⟩)
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hp : 1 < (n : ℝ) + γ := by linarith
  have hsum_g := (tsum_rpow_mul_exp_neg_le hL hp).1
  have hsum_t : Summable (fun l : ℕ ↦ if l = 0 then (0 : ℝ) else
      (l : ℝ) ^ n * ((ascPochhammer ℝ l).eval γ / (l.factorial : ℝ)) * Real.exp (-L * l)) := by
    have hαabs : |α| < 1 := abs_lt.mpr ⟨by linarith, hα1⟩
    refine (hasSum_power_mul_ascPochhammer (γ := γ) hαabs n).summable.of_norm_bounded fun l ↦ ?_
    have hexp_a : Real.exp (-L * l) = α ^ l := by
      rw [show L = Real.log α⁻¹ from rfl, Real.log_inv, neg_neg, mul_comm, Real.exp_nat_mul,
        Real.exp_log hα0]
    cases l with
    | zero => simp
    | succ l =>
      have hpoch_nn : 0 ≤ (ascPochhammer ℝ (l + 1)).eval γ / ((l + 1).factorial : ℝ) := by
        rw [ascPochhammer_div_factorial_eq_Gamma hγ (l + 1)]
        exact mul_nonneg (inv_nonneg.mpr (Real.Gamma_pos_of_pos hγ).le)
          (div_nonneg (Real.Gamma_pos_of_pos (by positivity)).le
            (Real.Gamma_pos_of_pos (by positivity)).le)
      have hpos : 0 ≤ ((l + 1 : ℕ) : ℝ) ^ n *
          ((ascPochhammer ℝ (l + 1)).eval γ / ((l + 1).factorial : ℝ)) *
          Real.exp (-L * ((l + 1 : ℕ) : ℝ)) :=
        mul_nonneg (mul_nonneg (pow_nonneg (Nat.cast_nonneg _) n) hpoch_nn) (Real.exp_pos _).le
      rw [ite_eq_right (Nat.succ_ne_zero l), Real.norm_of_nonneg hpos, hexp_a]
      exact le_of_eq (by ring)
  have hbounds : ∀ l : ℕ,
      c₁ * (if l = 0 then (0 : ℝ) else (l : ℝ) ^ ((n : ℝ) + γ - 1) * Real.exp (-L * l)) ≤
        (if l = 0 then (0 : ℝ) else
          (l : ℝ) ^ n * ((ascPochhammer ℝ l).eval γ / (l.factorial : ℝ)) * Real.exp (-L * l)) ∧
        (if l = 0 then (0 : ℝ) else
          (l : ℝ) ^ n * ((ascPochhammer ℝ l).eval γ / (l.factorial : ℝ)) * Real.exp (-L * l)) ≤
          c₂ * (if l = 0 then (0 : ℝ) else (l : ℝ) ^ ((n : ℝ) + γ - 1) * Real.exp (-L * l)) := by
    intro l
    cases l with
    | zero => simp
    | succ l =>
      have hlpos : (0 : ℝ) < (l + 1 : ℕ) := by positivity
      have hpow_eq : ((l + 1 : ℕ) : ℝ) ^ ((n : ℝ) + γ - 1) =
          ((l + 1 : ℕ) : ℝ) ^ n * ((l + 1 : ℕ) : ℝ) ^ (γ - 1) := by
        rw [show (n : ℝ) + γ - 1 = (n : ℝ) + (γ - 1) by ring, Real.rpow_add hlpos,
          Real.rpow_natCast]
      obtain ⟨hlo, hhi⟩ := hpoch (Nat.succ_pos l)
      simp only [Nat.succ_ne_zero, ↓reduceIte]
      rw [hpow_eq]
      refine ⟨?_, ?_⟩
      · calc
          c₁ * (((l + 1 : ℕ) : ℝ) ^ n * ((l + 1 : ℕ) : ℝ) ^ (γ - 1) *
              Real.exp (-L * ((l + 1 : ℕ) : ℝ)))
              = ((l + 1 : ℕ) : ℝ) ^ n * (c₁ * ((l + 1 : ℕ) : ℝ) ^ (γ - 1)) *
                  Real.exp (-L * ((l + 1 : ℕ) : ℝ)) := by ring
          _ ≤ _ := by gcongr
      · calc
          ((l + 1 : ℕ) : ℝ) ^ n * ((ascPochhammer ℝ (l + 1)).eval γ / ((l + 1).factorial : ℝ)) *
              Real.exp (-L * ((l + 1 : ℕ) : ℝ))
              ≤ ((l + 1 : ℕ) : ℝ) ^ n * (c₂ * ((l + 1 : ℕ) : ℝ) ^ (γ - 1)) *
                  Real.exp (-L * ((l + 1 : ℕ) : ℝ)) := by gcongr
          _ = c₂ * (((l + 1 : ℕ) : ℝ) ^ n * ((l + 1 : ℕ) : ℝ) ^ (γ - 1) *
                Real.exp (-L * ((l + 1 : ℕ) : ℝ))) := by ring
  refine ⟨?_, ?_⟩
  · rw [← tsum_mul_left]
    exact (hsum_g.mul_left c₁).tsum_le_tsum (fun l ↦ (hbounds l).1) hsum_t
  · rw [← tsum_mul_left]
    exact hsum_t.tsum_le_tsum (fun l ↦ (hbounds l).2) (hsum_g.mul_left c₂)

private lemma tCoeff_scale_eq {α γ : ℝ} (hL : 0 < Real.log α⁻¹) (n : ℕ) (κ : ℝ) :
    (1 - α) ^ γ * (γ ^ n)⁻¹ * (κ * ((1 / Real.log α⁻¹) ^ ((n : ℝ) + γ) *
        Real.Gamma ((n : ℝ) + γ))) =
      κ * (1 - α) ^ γ * (1 / Real.log α⁻¹) ^ γ *
        (Real.Gamma ((n : ℝ) + γ) / (γ * Real.log α⁻¹) ^ n) := by
  have hL_split : (1 / Real.log α⁻¹) ^ ((n : ℝ) + γ) =
      (1 / Real.log α⁻¹) ^ n * (1 / Real.log α⁻¹) ^ γ := by
    rw [Real.rpow_add (one_div_pos.mpr hL), Real.rpow_natCast]
  rw [hL_split, one_div (Real.log α⁻¹), inv_pow, mul_pow]; ring

/-- Lower bound comparing `|tCoeff α γ n|` with `Γ(n + γ) / (γ log α⁻¹)^n` for all `0 < α < 1`,
`0 < γ`, and `n ≥ 1`. -/
theorem exists_mul_Gamma_div_le_abs_tCoeff {α γ : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hγ : 0 < γ) :
    ∃ c > 0, ∀ {n : ℕ}, 1 ≤ n →
      c * (Real.Gamma ((n : ℝ) + γ) / (γ * Real.log α⁻¹) ^ n) ≤ |tCoeff α γ n| := by
  have hL : 0 < Real.log α⁻¹ := Real.log_pos (one_lt_inv_iff₀.mpr ⟨hα0, hα1⟩)
  set L : ℝ := Real.log α⁻¹
  obtain ⟨c₁, c₂, hc₁, hc₂, hpoch⟩ := exists_ascPochhammer_div_factorial_two_sided hγ
  set T : ℝ := max (L + 1) ((2 * L * Real.exp 1 / Real.sqrt (2 * Real.pi)) ^ 2)
  set N₁ : ℕ := ⌈T⌉₊ + 1
  let ratio : ℕ → ℝ := fun n ↦ |tCoeff α γ n| / (Real.Gamma ((n : ℝ) + γ) / (γ * L) ^ n)
  have hratio_pos : ∀ n : ℕ, 1 ≤ n → 0 < ratio n := fun n _ ↦ by
    have htn : 0 < |tCoeff α γ n| := by
      rw [abs_tCoeff_eq hα0 hα1 hγ n]; exact neg_one_pow_mul_tCoeff_pos hα0 hα1 hγ n
    exact div_pos htn (div_pos (Real.Gamma_pos_of_pos (by positivity)) (pow_pos (mul_pos hγ hL) n))
  set c_large : ℝ := (c₁ * (1 / 4 : ℝ)) * (1 - α) ^ γ * (1 / L) ^ γ
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  have hc_large : 0 < c_large := by positivity
  have hne : (Finset.Icc 1 N₁).Nonempty := Finset.nonempty_Icc.mpr (by omega)
  let c : ℝ := min c_large ((Finset.Icc 1 N₁).inf' hne ratio)
  have hc_pos : 0 < c := lt_min hc_large ((Finset.lt_inf'_iff hne).mpr fun n hn ↦
    hratio_pos n (Finset.mem_Icc.mp hn).1)
  refine ⟨c, hc_pos, fun {n} hn ↦ ?_⟩
  by_cases hsmall : n ≤ N₁
  · have hle := (min_le_right c_large _).trans
      (Finset.inf'_le ratio (Finset.mem_Icc.mpr ⟨hn, hsmall⟩))
    have hden : 0 < Real.Gamma ((n : ℝ) + γ) / (γ * L) ^ n :=
      div_pos (Real.Gamma_pos_of_pos (by positivity)) (pow_pos (mul_pos hγ hL) n)
    exact (le_div_iff₀ hden).mp hle
  · push Not at hsmall
    have hp_large : T ≤ (n : ℝ) + γ := by
      have hT_le : T ≤ (N₁ : ℝ) := (Nat.le_ceil T).trans (by exact_mod_cast Nat.le_succ _)
      have hN1_le : (N₁ : ℝ) ≤ (n : ℝ) := by exact_mod_cast hsmall.le
      linarith
    have hlow := le_tsum_rpow_mul_exp_neg_of_large hL hp_large
    have hcmp := (tCoeff_exp_tsum_two_sided hα0 hα1 hγ hpoch hn).1
    rw [abs_tCoeff_eq_scaled_tsum hα0 hα1 hγ hn]
    calc
      c * (Real.Gamma ((n : ℝ) + γ) / (γ * L) ^ n)
          ≤ c_large * (Real.Gamma ((n : ℝ) + γ) / (γ * L) ^ n) :=
          mul_le_mul_of_nonneg_right (min_le_left _ _) (div_nonneg
            (Real.Gamma_pos_of_pos (by positivity)).le (pow_nonneg (mul_pos hγ hL).le n))
      _ = (1 - α) ^ γ * (γ ^ n)⁻¹ * (c₁ * ((1 / 4 : ℝ) *
            ((1 / L) ^ ((n : ℝ) + γ) * Real.Gamma ((n : ℝ) + γ)))) := by
          dsimp [c_large, L]
          simpa [mul_assoc] using (tCoeff_scale_eq (γ := γ) hL n (c₁ * (1 / 4 : ℝ))).symm
      _ ≤ (1 - α) ^ γ * (γ ^ n)⁻¹ * (c₁ * ∑' l : ℕ, if l = 0 then (0 : ℝ) else
            (l : ℝ) ^ ((n : ℝ) + γ - 1) * Real.exp (-L * l)) := by gcongr
      _ ≤ _ := by gcongr

/-- Upper bound comparing `|tCoeff α γ n|` with `Γ(n + γ) / (γ log α⁻¹)^n` for all `0 < α < 1`,
`0 < γ`, and `n ≥ 1`. -/
theorem exists_abs_tCoeff_le_mul_Gamma_div {α γ : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hγ : 0 < γ) :
    ∃ C > 0, ∀ {n : ℕ}, 1 ≤ n →
      |tCoeff α γ n| ≤ C * (Real.Gamma ((n : ℝ) + γ) / (γ * Real.log α⁻¹) ^ n) := by
  have hL : 0 < Real.log α⁻¹ := Real.log_pos (one_lt_inv_iff₀.mpr ⟨hα0, hα1⟩)
  set L : ℝ := Real.log α⁻¹
  obtain ⟨c₁, c₂, hc₁, hc₂, hpoch⟩ := exists_ascPochhammer_div_factorial_two_sided hγ
  set K : ℝ := 2 + 2 * (L * Real.exp 1 / Real.sqrt (2 * Real.pi))
  set C : ℝ := (c₂ * K) * (1 - α) ^ γ * (1 / L) ^ γ
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  refine ⟨C, by positivity, fun {n} hn ↦ ?_⟩
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hp : 1 < (n : ℝ) + γ := by linarith
  have hup := (tsum_rpow_mul_exp_neg_le hL hp).2
  have hcmp := (tCoeff_exp_tsum_two_sided hα0 hα1 hγ hpoch hn).2
  rw [abs_tCoeff_eq_scaled_tsum hα0 hα1 hγ hn]
  calc
    (1 - α) ^ γ * (γ ^ n)⁻¹ * ∑' l : ℕ, (if l = 0 then (0 : ℝ) else
          (l : ℝ) ^ n * ((ascPochhammer ℝ l).eval γ / (l.factorial : ℝ)) * Real.exp (-L * l))
        ≤ (1 - α) ^ γ * (γ ^ n)⁻¹ * (c₂ * ∑' l : ℕ, if l = 0 then (0 : ℝ) else
            (l : ℝ) ^ ((n : ℝ) + γ - 1) * Real.exp (-L * l)) := by gcongr
    _ ≤ (1 - α) ^ γ * (γ ^ n)⁻¹ * (c₂ * (K * ((1 / L) ^ ((n : ℝ) + γ) *
          Real.Gamma ((n : ℝ) + γ)))) := by gcongr
    _ = C * (Real.Gamma ((n : ℝ) + γ) / (γ * L) ^ n) := by
        dsimp [C, L]; rw [← mul_assoc c₂ K]; exact tCoeff_scale_eq (γ := γ) hL n (c₂ * K)

private lemma abs_tCoeff_mul_div_abs_tCoeff_le_gamma {α γ c C : ℝ} (hc : 0 < c) (hC : 0 < C)
    (hγ : 0 < γ) (hL : 0 < Real.log α⁻¹)
    (hlow : ∀ {n : ℕ}, 1 ≤ n → c * (Real.Gamma ((n : ℝ) + γ) / (γ * Real.log α⁻¹) ^ n) ≤
      |tCoeff α γ n|)
    (hhigh : ∀ {n : ℕ}, 1 ≤ n → |tCoeff α γ n| ≤
      C * (Real.Gamma ((n : ℝ) + γ) / (γ * Real.log α⁻¹) ^ n))
    {m j : ℕ} (hj : 1 ≤ j) (hjm : j < m) :
    |tCoeff α γ (m - j)| * |tCoeff α γ j| / |tCoeff α γ m| ≤
      (C ^ 2 / c) * (Real.Gamma ((m - j : ℕ) + γ) * Real.Gamma ((j : ℝ) + γ) /
        Real.Gamma ((m : ℝ) + γ)) := by
  have hmj : 1 ≤ m - j := by omega
  have hm1 : 1 ≤ m := by omega
  have htm_pos : 0 < c * (Real.Gamma ((m : ℝ) + γ) / (γ * Real.log α⁻¹) ^ m) :=
    mul_pos hc (div_pos (Real.Gamma_pos_of_pos (by positivity)) (pow_pos (mul_pos hγ hL) m))
  have hpow : (γ * Real.log α⁻¹) ^ (m - j) * (γ * Real.log α⁻¹) ^ j =
      (γ * Real.log α⁻¹) ^ m := by
    rw [← pow_add, Nat.sub_add_cancel hjm.le]
  have hnum : |tCoeff α γ (m - j)| * |tCoeff α γ j| ≤
      C ^ 2 * (Real.Gamma ((m - j : ℕ) + γ) * Real.Gamma ((j : ℝ) + γ) /
        (γ * Real.log α⁻¹) ^ m) := by
    calc
      |tCoeff α γ (m - j)| * |tCoeff α γ j|
          ≤ (C * (Real.Gamma ((m - j : ℕ) + γ) / (γ * Real.log α⁻¹) ^ (m - j))) *
              (C * (Real.Gamma ((j : ℝ) + γ) / (γ * Real.log α⁻¹) ^ j)) :=
            mul_le_mul (hhigh hmj) (hhigh hj) (abs_nonneg _) (by positivity)
      _ = C ^ 2 * (Real.Gamma ((m - j : ℕ) + γ) * Real.Gamma ((j : ℝ) + γ) /
            ((γ * Real.log α⁻¹) ^ (m - j) * (γ * Real.log α⁻¹) ^ j)) := by ring
      _ = _ := by rw [hpow]
  refine (div_le_div₀ (by positivity) hnum htm_pos (hlow hm1)).trans_eq ?_
  have hpow_ne : (γ * Real.log (1 / α)) ^ m ≠ 0 := by
    simpa [one_div] using pow_ne_zero m (mul_pos hγ hL).ne'
  have hG_ne : Real.Gamma ((m : ℝ) + γ) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
  rw [← one_div]
  field_simp [hc.ne', hpow_ne, hG_ne]

private lemma Gamma_symm_prod_le_two {γ : ℝ} (hγ : 0 < γ) {m j : ℕ} (hm : 4 ≤ m)
    (hj2 : 2 ≤ j) (hjm : j ≤ m - 2) :
    Real.Gamma ((m - j : ℕ) + γ) * Real.Gamma ((j : ℝ) + γ) ≤
      Real.Gamma ((m - 2 : ℕ) + γ) * Real.Gamma ((2 : ℝ) + γ) := by
  have hhalf : ∀ r : ℕ, 2 ≤ r → 2 * r ≤ m →
      Real.Gamma ((m - r : ℕ) + γ) * Real.Gamma ((r : ℝ) + γ) ≤
        Real.Gamma ((m - 2 : ℕ) + γ) * Real.Gamma ((2 : ℝ) + γ) := by
    intro r hr2 hrm
    induction r, hr2 using Nat.le_induction with
    | base => exact le_rfl
    | succ r hr2 ih =>
      have hmr1 : m - r = (m - (r + 1)) + 1 := by omega
      have hcast1 : ((m - r : ℕ) : ℝ) + γ = (((m - (r + 1) : ℕ) : ℝ) + γ) + 1 := by
        rw [hmr1, Nat.cast_add, Nat.cast_one]; ring
      have hcast2 : ((r + 1 : ℕ) : ℝ) + γ = ((r : ℝ) + γ) + 1 := by
        rw [Nat.cast_add, Nat.cast_one]; ring
      have hstep : Real.Gamma ((m - (r + 1) : ℕ) + γ) * Real.Gamma (((r + 1 : ℕ) : ℝ) + γ) ≤
          Real.Gamma ((m - r : ℕ) + γ) * Real.Gamma ((r : ℝ) + γ) := by
        rw [hcast1, hcast2, Real.Gamma_add_one (by positivity), Real.Gamma_add_one (by positivity)]
        have hr_nat : r ≤ m - (r + 1) := by omega
        have hr_r : (r : ℝ) ≤ ((m - (r + 1) : ℕ) : ℝ) := by exact_mod_cast hr_nat
        have hcmp : (r : ℝ) + γ ≤ ((m - (r + 1) : ℕ) : ℝ) + γ := by linarith [hr_r]
        have hnn : 0 ≤ Real.Gamma ((m - (r + 1) : ℕ) + γ) * Real.Gamma ((r : ℝ) + γ) :=
          mul_nonneg (Real.Gamma_pos_of_pos (by positivity)).le
            (Real.Gamma_pos_of_pos (by positivity)).le
        nlinarith [hcmp, hnn]
      exact hstep.trans (ih (by omega))
  by_cases h2j : 2 * j ≤ m
  · exact hhalf j hj2 h2j
  · have hsymm := hhalf (m - j) (by omega) (by omega)
    rw [Nat.sub_sub_self (by omega : j ≤ m), mul_comm (Real.Gamma ((j : ℝ) + γ))] at hsymm
    exact hsymm

/-- Fixed-`k` ratio bound `|t_{m-k}| |t_k| / |t_m| = O(m^{-k})` for `0 < α < 1` and `0 < γ`. -/
theorem isBigO_abs_tCoeff_mul_div_abs_tCoeff {α γ : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hγ : 0 < γ) (k : ℕ) :
    (fun m : ℕ ↦ |tCoeff α γ (m - k)| * |tCoeff α γ k| / |tCoeff α γ m|) =O[atTop]
      (fun m : ℕ ↦ (m : ℝ)⁻¹ ^ k) := by
  rcases eq_or_ne k 0 with rfl | hk0
  · refine IsBigO.of_bound 1 ?_
    filter_upwards [eventually_ge_atTop 1] with m _
    simp [tCoeff_zero, div_self (abs_ne_zero.mpr (tCoeff_ne_zero hα0 hα1 hγ m))]
  · obtain ⟨c, hc, hlow⟩ := exists_mul_Gamma_div_le_abs_tCoeff hα0 hα1 hγ
    obtain ⟨C, hC, hhigh⟩ := exists_abs_tCoeff_le_mul_Gamma_div hα0 hα1 hγ
    have hL : 0 < Real.log α⁻¹ := Real.log_pos (one_lt_inv_iff₀.mpr ⟨hα0, hα1⟩)
    set K : ℝ := (C ^ 2 / c) * Real.Gamma ((k : ℝ) + γ) * (2 : ℝ) ^ k
    refine IsBigO.of_bound K ?_
    filter_upwards [eventually_ge_atTop (2 * k + 1)] with m hm
    have hm_pos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
    have hdiv_le := abs_tCoeff_mul_div_abs_tCoeff_le_gamma hc hC hγ hL hlow hhigh
      (Nat.pos_of_ne_zero hk0) (by omega : k < m)
    have hGm_prod : Real.Gamma ((m : ℝ) + γ) =
        (∏ i ∈ Finset.range k, (((m - k + i : ℕ) : ℝ) + γ)) *
          Real.Gamma (((m - k : ℕ) : ℝ) + γ) := by
      have hrec : ∀ s : ℕ, Real.Gamma ((((m - k) + s : ℕ) : ℝ) + γ) =
          (∏ i ∈ Finset.range s, (((m - k + i : ℕ) : ℝ) + γ)) *
            Real.Gamma (((m - k : ℕ) : ℝ) + γ) := by
        intro s; induction s with
        | zero => simp
        | succ s ih =>
          have hcast : ((m - k + (s + 1) : ℕ) : ℝ) + γ =
              (((m - k + s : ℕ) : ℝ) + γ) + 1 := by push_cast; ring
          rw [Finset.prod_range_succ, hcast, Real.Gamma_add_one (by positivity), ih]; ring
      simpa [Nat.sub_add_cancel (by omega : k ≤ m)] using hrec k
    have hprod_lb : ((m : ℝ) / 2) ^ k ≤ ∏ i ∈ Finset.range k, (((m - k + i : ℕ) : ℝ) + γ) := by
      have hconst : ((m : ℝ) / 2) ^ k = ∏ _i ∈ Finset.range k, ((m : ℝ) / 2) := by
        rw [Finset.prod_const, Finset.card_range]
      rw [hconst]
      refine Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun i _ ↦ ?_
      have hir : (m : ℝ) / 2 ≤ ((m - k + i : ℕ) : ℝ) :=
        (div_le_iff₀ two_pos).mpr (by exact_mod_cast (by omega : m ≤ (m - k + i) * 2))
      linarith
    have hG_ratio : Real.Gamma (((m - k : ℕ) : ℝ) + γ) * Real.Gamma ((k : ℝ) + γ) /
        Real.Gamma ((m : ℝ) + γ) ≤ Real.Gamma ((k : ℝ) + γ) * (2 : ℝ) ^ k * (m : ℝ)⁻¹ ^ k := by
      rw [hGm_prod]
      have hGmk_ne : Real.Gamma (((m - k : ℕ) : ℝ) + γ) ≠ 0 :=
        (Real.Gamma_pos_of_pos (by positivity)).ne'
      rw [show Real.Gamma (((m - k : ℕ) : ℝ) + γ) * Real.Gamma ((k : ℝ) + γ) /
          ((∏ i ∈ Finset.range k, (((m - k + i : ℕ) : ℝ) + γ)) *
            Real.Gamma (((m - k : ℕ) : ℝ) + γ)) =
          Real.Gamma ((k : ℝ) + γ) /
            ∏ i ∈ Finset.range k, (((m - k + i : ℕ) : ℝ) + γ) by field_simp [hGmk_ne]]
      refine (div_le_div_of_nonneg_left (Real.Gamma_pos_of_pos (by positivity)).le
        (pow_pos (div_pos hm_pos two_pos) k) hprod_lb).trans_eq ?_
      rw [div_pow, inv_pow]; field_simp
    rw [Real.norm_of_nonneg (by positivity),
      Real.norm_of_nonneg (pow_nonneg (inv_nonneg.mpr (Nat.cast_nonneg m)) k)]
    refine (hdiv_le.trans (mul_le_mul_of_nonneg_left hG_ratio (by positivity))).trans_eq ?_
    dsimp [K]; ring

/-- Uniform `O(m⁻¹)` bound on the weighted convolution sum
`∑_{j=1}^{m-1} (j / m) * (|t_{m-j}| * |t_j| / |t_m|)` for all `m ≥ 2`. -/
theorem exists_sum_mul_tCoeff_ratio_le {α γ : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hγ : 0 < γ) :
    ∃ C > 0, ∀ {m : ℕ}, 2 ≤ m →
      ∑ j ∈ Finset.Ico 1 m, ((j : ℝ) / (m : ℝ)) *
        (|tCoeff α γ (m - j)| * |tCoeff α γ j| / |tCoeff α γ m|) ≤ C / (m : ℝ) := by
  obtain ⟨c, hc, hlow⟩ := exists_mul_Gamma_div_le_abs_tCoeff hα0 hα1 hγ
  obtain ⟨C, hC, hhigh⟩ := exists_abs_tCoeff_le_mul_Gamma_div hα0 hα1 hγ
  have hL : 0 < Real.log α⁻¹ := Real.log_pos (one_lt_inv_iff₀.mpr ⟨hα0, hα1⟩)
  let S : ℕ → ℝ := fun m ↦ ∑ j ∈ Finset.Ico 1 m, ((j : ℝ) / (m : ℝ)) *
    (|tCoeff α γ (m - j)| * |tCoeff α γ j| / |tCoeff α γ m|)
  set K₄ : ℝ := (C ^ 2 / c) * (4 * Real.Gamma (1 + γ) + 4 * Real.Gamma (2 + γ))
  set K : ℝ := max (max K₄ (max (2 * S 2) (3 * S 3))) 1
  refine ⟨K, lt_of_lt_of_le zero_lt_one (le_max_right _ _), fun {m} hm ↦ ?_⟩
  rcases eq_or_lt_of_le hm with rfl | hm2
  · have h2 : 2 * S 2 ≤ K := ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_left _ _)
    dsimp [S] at h2
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < (2 : ℕ))]; push_cast; linarith
  · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hm2) with rfl | hm3
    · have h3 : 3 * S 3 ≤ K :=
        ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_left _ _)
      dsimp [S] at h3
      rw [le_div_iff₀ (by norm_num : (0 : ℝ) < (3 : ℕ))]; push_cast; linarith
    · have hm4 : 4 ≤ m := hm3
      have hmpos : (0 : ℝ) < m := by positivity
      let Gterm : ℕ → ℝ := fun j ↦ ((j : ℝ) / (m : ℝ)) *
        (Real.Gamma ((m - j : ℕ) + γ) * Real.Gamma ((j : ℝ) + γ) / Real.Gamma ((m : ℝ) + γ))
      have hS_le : ∑ j ∈ Finset.Ico 1 m, ((j : ℝ) / (m : ℝ)) *
            (|tCoeff α γ (m - j)| * |tCoeff α γ j| / |tCoeff α γ m|) ≤
          (C ^ 2 / c) * ∑ j ∈ Finset.Ico 1 m, Gterm j := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun j hj ↦ ?_
        have hj_mem := Finset.mem_Ico.mp hj
        have hle := abs_tCoeff_mul_div_abs_tCoeff_le_gamma hc hC hγ hL hlow hhigh
          hj_mem.1 hj_mem.2
        calc
          ((j : ℝ) / (m : ℝ)) * (|tCoeff α γ (m - j)| * |tCoeff α γ j| / |tCoeff α γ m|)
              ≤ ((j : ℝ) / (m : ℝ)) * ((C ^ 2 / c) *
                  (Real.Gamma ((m - j : ℕ) + γ) * Real.Gamma ((j : ℝ) + γ) /
                    Real.Gamma ((m : ℝ) + γ))) :=
                mul_le_mul_of_nonneg_left hle (by positivity)
          _ = (C ^ 2 / c) * Gterm j := by dsimp [Gterm]; ring
      have hsplit : ∑ j ∈ Finset.Ico 1 m, Gterm j =
          Gterm 1 + (∑ j ∈ Finset.Ico 2 (m - 1), Gterm j) + Gterm (m - 1) := by
        rw [Finset.sum_eq_sum_Ico_succ_bot (by omega : 1 < m),
          show Finset.Ico 2 m = Finset.Ico 2 ((m - 1) + 1) by congr 1; omega,
          Finset.sum_Ico_succ_top (by omega : 2 ≤ m - 1)]
        ring
      have hm1_lb : (m : ℝ) / 2 ≤ ((m - 1 : ℕ) : ℝ) + γ := by
        have hnat : m ≤ (m - 1) * 2 := by omega
        have : (m : ℝ) / 2 ≤ ((m - 1 : ℕ) : ℝ) := (div_le_iff₀ two_pos).mpr (by exact_mod_cast hnat)
        linarith
      have hm2_lb : (m : ℝ) / 2 ≤ ((m - 2 : ℕ) : ℝ) + γ := by
        have hnat : m ≤ (m - 2) * 2 := by omega
        have : (m : ℝ) / 2 ≤ ((m - 2 : ℕ) : ℝ) := (div_le_iff₀ two_pos).mpr (by exact_mod_cast hnat)
        linarith
      have hm_eq : m = (m - 1) + 1 := by omega
      have hm1_eq : m - 1 = (m - 2) + 1 := by omega
      have hcast1 : (m : ℝ) + γ = (((m - 1 : ℕ) : ℝ) + γ) + 1 := by
        conv_lhs => rw [hm_eq, Nat.cast_add, Nat.cast_one]
        ring
      have hcast2 : ((m - 1 : ℕ) : ℝ) + γ = (((m - 2 : ℕ) : ℝ) + γ) + 1 := by
        conv_lhs => rw [hm1_eq, Nat.cast_add, Nat.cast_one]
        ring
      have hG1 : Real.Gamma ((m - 1 : ℕ) + γ) * Real.Gamma (1 + γ) /
          Real.Gamma ((m : ℝ) + γ) ≤ 2 * Real.Gamma (1 + γ) / (m : ℝ) := by
        rw [hcast1, Real.Gamma_add_one (by positivity)]
        have hGne : Real.Gamma (((m - 1 : ℕ) : ℝ) + γ) ≠ 0 :=
          (Real.Gamma_pos_of_pos (by positivity)).ne'
        have h1 : Real.Gamma ((m - 1 : ℕ) + γ) * Real.Gamma (1 + γ) /
            ((((m - 1 : ℕ) : ℝ) + γ) * Real.Gamma (((m - 1 : ℕ) : ℝ) + γ)) =
            Real.Gamma (1 + γ) / (((m - 1 : ℕ) : ℝ) + γ) := by field_simp [hGne]
        rw [h1]
        refine (div_le_div_of_nonneg_left (Real.Gamma_pos_of_pos (by positivity)).le
          (by positivity) hm1_lb).trans_eq ?_
        field_simp
      have hG_bot : Gterm 1 ≤ 2 * Real.Gamma (1 + γ) / (m : ℝ) := by
        dsimp [Gterm]; push_cast
        have h1m : (1 : ℝ) / (m : ℝ) ≤ 1 :=
          div_le_one_of_le₀ (by exact_mod_cast (by omega : 1 ≤ m)) hmpos.le
        exact (mul_le_of_le_one_left (by positivity) h1m).trans hG1
      have hG_top : Gterm (m - 1) ≤ 2 * Real.Gamma (1 + γ) / (m : ℝ) := by
        dsimp [Gterm]
        have hm_le : ((m - 1 : ℕ) : ℝ) / (m : ℝ) ≤ 1 :=
          div_le_one_of_le₀ (by exact_mod_cast Nat.sub_le m 1) hmpos.le
        rw [show m - (m - 1) = 1 by omega, Nat.cast_one, mul_comm (Real.Gamma (1 + γ))]
        exact (mul_le_of_le_one_left (by positivity) hm_le).trans hG1
      have hG_mid : ∑ j ∈ Finset.Ico 2 (m - 1), Gterm j ≤ 4 * Real.Gamma (2 + γ) / (m : ℝ) := by
        have h2 : Real.Gamma ((m - 2 : ℕ) + γ) * Real.Gamma ((2 : ℝ) + γ) /
            Real.Gamma ((m : ℝ) + γ) ≤ 4 * Real.Gamma (2 + γ) / (m : ℝ) ^ 2 := by
          rw [hcast1, Real.Gamma_add_one (by positivity), hcast2,
            Real.Gamma_add_one (by positivity)]
          have hGne : Real.Gamma (((m - 2 : ℕ) : ℝ) + γ) ≠ 0 :=
            (Real.Gamma_pos_of_pos (by positivity)).ne'
          have heq : Real.Gamma ((m - 2 : ℕ) + γ) * Real.Gamma (2 + γ) /
              (((((m - 2 : ℕ) : ℝ) + γ) + 1) * ((((m - 2 : ℕ) : ℝ) + γ) *
                Real.Gamma (((m - 2 : ℕ) : ℝ) + γ))) =
              Real.Gamma (2 + γ) / (((((m - 2 : ℕ) : ℝ) + γ) + 1) * (((m - 2 : ℕ) : ℝ) + γ)) := by
            field_simp [hGne]
          rw [heq, ← hcast2]
          have hden_lb : (m : ℝ) ^ 2 / 4 ≤
              (((m - 1 : ℕ) : ℝ) + γ) * (((m - 2 : ℕ) : ℝ) + γ) := by
            nlinarith [hm1_lb, hm2_lb]
          refine (div_le_div_of_nonneg_left (Real.Gamma_pos_of_pos (by positivity)).le
            (by positivity) hden_lb).trans_eq ?_
          field_simp
        have hterm_mid : ∀ j ∈ Finset.Ico 2 (m - 1),
            Gterm j ≤ 4 * Real.Gamma (2 + γ) / (m : ℝ) ^ 2 := fun j hj ↦ by
          have hj_mem := Finset.mem_Ico.mp hj
          have hj_le : (j : ℝ) / (m : ℝ) ≤ 1 :=
            div_le_one_of_le₀ (by exact_mod_cast (by omega : j ≤ m)) hmpos.le
          have hsym := Gamma_symm_prod_le_two hγ hm4 hj_mem.1 (by omega : j ≤ m - 2)
          dsimp [Gterm]
          calc
            ((j : ℝ) / m) * (Real.Gamma ((m - j : ℕ) + γ) * Real.Gamma ((j : ℝ) + γ) /
                Real.Gamma ((m : ℝ) + γ))
                ≤ Real.Gamma ((m - j : ℕ) + γ) * Real.Gamma ((j : ℝ) + γ) /
                    Real.Gamma ((m : ℝ) + γ) := mul_le_of_le_one_left (by positivity) hj_le
            _ ≤ Real.Gamma ((m - 2 : ℕ) + γ) * Real.Gamma ((2 : ℝ) + γ) /
                  Real.Gamma ((m : ℝ) + γ) :=
                div_le_div_of_nonneg_right hsym (Real.Gamma_pos_of_pos (by positivity)).le
            _ ≤ 4 * Real.Gamma (2 + γ) / (m : ℝ) ^ 2 := h2
        calc
          ∑ j ∈ Finset.Ico 2 (m - 1), Gterm j
              ≤ ∑ _j ∈ Finset.Ico 2 (m - 1), (4 * Real.Gamma (2 + γ) / (m : ℝ) ^ 2) :=
                Finset.sum_le_sum hterm_mid
          _ = ((Finset.Ico 2 (m - 1)).card : ℝ) * (4 * Real.Gamma (2 + γ) / (m : ℝ) ^ 2) := by
            rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (m : ℝ) * (4 * Real.Gamma (2 + γ) / (m : ℝ) ^ 2) := by
            have hcard : (Finset.Ico 2 (m - 1)).card ≤ m := by simp; omega
            exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
          _ = 4 * Real.Gamma (2 + γ) / (m : ℝ) := by field_simp
      have h4 : (4 * Real.Gamma (1 + γ) + 4 * Real.Gamma (2 + γ)) / (m : ℝ) =
          2 * Real.Gamma (1 + γ) / (m : ℝ) + 4 * Real.Gamma (2 + γ) / (m : ℝ) +
            2 * Real.Gamma (1 + γ) / (m : ℝ) := by ring
      have htot : ∑ j ∈ Finset.Ico 1 m, Gterm j ≤
          (4 * Real.Gamma (1 + γ) + 4 * Real.Gamma (2 + γ)) / (m : ℝ) := by
        rw [hsplit, h4]; linarith
      have hK4_eq : C ^ 2 / c * ((4 * Real.Gamma (1 + γ) + 4 * Real.Gamma (2 + γ)) / (m : ℝ)) =
          K₄ / (m : ℝ) := by dsimp [K₄]; ring
      exact ((hS_le.trans (mul_le_mul_of_nonneg_left htot (by positivity))).trans_eq
        hK4_eq).trans (div_le_div_of_nonneg_right ((le_max_left K₄ _).trans (le_max_left _ 1))
          hmpos.le)

private lemma tendsto_const_rpow_inv_nat {a : ℝ} (ha : 0 < a) :
    Tendsto (fun n : ℕ ↦ a ^ ((n : ℝ)⁻¹)) atTop (𝓝 1) := by
  have heq : (fun n : ℕ ↦ a ^ ((n : ℝ)⁻¹)) = fun n : ℕ ↦ Real.exp (Real.log a * (n : ℝ)⁻¹) := by
    funext n; rw [Real.rpow_def_of_pos ha]
  rw [heq, ← Real.exp_zero]
  refine Real.continuous_exp.continuousAt.tendsto.comp ?_
  simpa using (tendsto_const_nhds (x := Real.log a)).mul
    (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)

private lemma tendsto_add_const_rpow_inv_nat (b s : ℝ) :
    Tendsto (fun n : ℕ ↦ ((n : ℝ) + b) ^ (s / (n : ℝ))) atTop (𝓝 1) := by
  have hlog_div : Tendsto (fun n : ℕ ↦ Real.log ((n : ℝ) + b) / (n : ℝ)) atTop (𝓝 0) := by
    have hsplit : ∀ᶠ n : ℕ in atTop,
        Real.log ((n : ℝ) + b) / (n : ℝ) =
          Real.log (n : ℝ) / (n : ℝ) + Real.log (1 + b / (n : ℝ)) / (n : ℝ) := by
      filter_upwards [eventually_ge_atTop (⌈|b|⌉₊ + 2)] with n hn
      have hn1 : 1 ≤ n := by omega
      have hn_pos : (0 : ℝ) < n := by positivity
      have hnb_pos : 0 < (n : ℝ) + b := by
        have h1 : |b| + 1 ≤ (n : ℝ) := by
          have : (⌈|b|⌉₊ : ℝ) + 2 ≤ n := by exact_mod_cast hn
          linarith [Nat.le_ceil |b|]
        linarith [(abs_le.mp (le_refl |b|)).1]
      have h1b_pos : 0 < 1 + b / (n : ℝ) := by
        rw [show 1 + b / (n : ℝ) = ((n : ℝ) + b) / n by field_simp]
        exact div_pos hnb_pos hn_pos
      rw [show (n : ℝ) + b = (n : ℝ) * (1 + b / (n : ℝ)) by field_simp,
        Real.log_mul hn_pos.ne' h1b_pos.ne', add_div]
    have h1 : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ) / (n : ℝ)) atTop (𝓝 0) :=
      (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero).comp tendsto_natCast_atTop_atTop
    have h2 : Tendsto (fun n : ℕ ↦ Real.log (1 + b / (n : ℝ)) / (n : ℝ)) atTop (𝓝 0) := by
      have h_in : Tendsto (fun n : ℕ ↦ 1 + b / (n : ℝ)) atTop (𝓝 1) := by
        simpa using tendsto_const_nhds.add
          ((tendsto_const_nhds (x := b)).div_atTop tendsto_natCast_atTop_atTop)
      have h_log : Tendsto (fun n : ℕ ↦ Real.log (1 + b / (n : ℝ))) atTop (𝓝 0) := by
        rw [← Real.log_one]
        exact (Real.continuousAt_log one_ne_zero).tendsto.comp h_in
      simpa [div_eq_mul_inv] using
        h_log.mul (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
    refine Tendsto.congr' (hsplit.mono fun _ h ↦ h.symm) ?_
    simpa using h1.add h2
  have heq : ∀ᶠ n : ℕ in atTop,
      ((n : ℝ) + b) ^ (s / (n : ℝ)) = Real.exp (s * (Real.log ((n : ℝ) + b) / (n : ℝ))) := by
    filter_upwards [eventually_ge_atTop (⌈|b|⌉₊ + 2)] with n hn
    have hnb_pos : 0 < (n : ℝ) + b := by
      have h1 : |b| + 1 ≤ (n : ℝ) := by
        have : (⌈|b|⌉₊ : ℝ) + 2 ≤ n := by exact_mod_cast hn
        linarith [Nat.le_ceil |b|]
      linarith [(abs_le.mp (le_refl |b|)).1]
    rw [Real.rpow_def_of_pos hnb_pos]; ring_nf
  refine Tendsto.congr' (heq.mono fun _ h ↦ h.symm) ?_
  rw [← Real.exp_zero]
  exact Real.continuous_exp.continuousAt.tendsto.comp (by simpa using hlog_div.const_mul s)

private lemma tendsto_inv_mul_Gamma_add_rpow_inv {γ : ℝ} (hγ : 0 < γ) :
    Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * Real.Gamma ((n : ℝ) + γ) ^ ((n : ℝ)⁻¹))
      atTop (𝓝 (Real.exp 1)⁻¹) := by
  set C_st : ℝ := Real.sqrt (2 * Real.pi) * Real.exp (1 / 12)
  have hC0 : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
  have hC1 : 0 < C_st := by positivity
  have hcore : Tendsto (fun n : ℕ ↦
      (n : ℝ)⁻¹ * (((n : ℝ) + γ) ^ ((n : ℝ) + γ - 1 / 2) * Real.exp (-((n : ℝ) + γ))) ^
        ((n : ℝ)⁻¹)) atTop (𝓝 (Real.exp 1)⁻¹) := by
    have heq : ∀ᶠ n : ℕ in atTop,
        (n : ℝ)⁻¹ * (((n : ℝ) + γ) ^ ((n : ℝ) + γ - 1 / 2) * Real.exp (-((n : ℝ) + γ))) ^
          ((n : ℝ)⁻¹) =
          (1 + γ / (n : ℝ)) * ((n : ℝ) + γ) ^ ((γ - 1 / 2) / (n : ℝ)) *
            Real.exp (-(1 + γ / (n : ℝ))) := by
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hn_pos : (0 : ℝ) < n := by positivity
      have hp_pos : (0 : ℝ) < (n : ℝ) + γ := by positivity
      rw [Real.mul_rpow (Real.rpow_nonneg hp_pos.le _) (Real.exp_pos _).le,
        ← Real.rpow_mul hp_pos.le, ← Real.exp_mul]
      have hexp1 : ((n : ℝ) + γ - 1 / 2) * (n : ℝ)⁻¹ = 1 + (γ - 1 / 2) / (n : ℝ) := by
        field_simp [hn_pos.ne']; ring
      have hexp2 : -((n : ℝ) + γ) * (n : ℝ)⁻¹ = -(1 + γ / (n : ℝ)) := by
        field_simp [hn_pos.ne']
      rw [hexp1, hexp2, Real.rpow_add hp_pos, Real.rpow_one]
      field_simp [hn_pos.ne']
    refine Tendsto.congr' (heq.mono fun _ h ↦ h.symm) ?_
    have h1 : Tendsto (fun n : ℕ ↦ 1 + γ / (n : ℝ)) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.add
        ((tendsto_const_nhds (x := γ)).div_atTop tendsto_natCast_atTop_atTop)
    have h2 := tendsto_add_const_rpow_inv_nat γ (γ - 1 / 2)
    have h3 : Tendsto (fun n : ℕ ↦ Real.exp (-(1 + γ / (n : ℝ)))) atTop (𝓝 (Real.exp 1)⁻¹) := by
      rw [← Real.exp_neg 1]
      exact Real.continuous_exp.continuousAt.tendsto.comp (by simpa using h1.neg)
    simpa using (h1.mul h2).mul h3
  have hlo : Tendsto (fun n : ℕ ↦ Real.sqrt (2 * Real.pi) ^ ((n : ℝ)⁻¹) *
      ((n : ℝ)⁻¹ * (((n : ℝ) + γ) ^ ((n : ℝ) + γ - 1 / 2) * Real.exp (-((n : ℝ) + γ))) ^
        ((n : ℝ)⁻¹))) atTop (𝓝 (Real.exp 1)⁻¹) := by
    simpa using (tendsto_const_rpow_inv_nat hC0).mul hcore
  have hhi : Tendsto (fun n : ℕ ↦ C_st ^ ((n : ℝ)⁻¹) *
      ((n : ℝ)⁻¹ * (((n : ℝ) + γ) ^ ((n : ℝ) + γ - 1 / 2) * Real.exp (-((n : ℝ) + γ))) ^
        ((n : ℝ)⁻¹))) atTop (𝓝 (Real.exp 1)⁻¹) := by
    simpa using (tendsto_const_rpow_inv_nat hC1).mul hcore
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hp_pos : (0 : ℝ) < (n : ℝ) + γ := by positivity
    have hst := Real.sqrt_two_pi_mul_rpow_lt_Gamma hp_pos
    have hr := Real.rpow_le_rpow (by positivity) hst.le (inv_nonneg.mpr (Nat.cast_nonneg n))
    rw [mul_assoc (Real.sqrt (2 * Real.pi)), Real.mul_rpow hC0.le (by positivity)] at hr
    calc
      Real.sqrt (2 * Real.pi) ^ ((n : ℝ)⁻¹) *
          ((n : ℝ)⁻¹ * (((n : ℝ) + γ) ^ ((n : ℝ) + γ - 1 / 2) *
            Real.exp (-((n : ℝ) + γ))) ^ ((n : ℝ)⁻¹))
          = (n : ℝ)⁻¹ * (Real.sqrt (2 * Real.pi) ^ ((n : ℝ)⁻¹) *
              (((n : ℝ) + γ) ^ ((n : ℝ) + γ - 1 / 2) *
                Real.exp (-((n : ℝ) + γ))) ^ ((n : ℝ)⁻¹)) := by ring
      _ ≤ (n : ℝ)⁻¹ * Real.Gamma ((n : ℝ) + γ) ^ ((n : ℝ)⁻¹) :=
          mul_le_mul_of_nonneg_left hr (inv_nonneg.mpr (Nat.cast_nonneg n))
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hp_pos : (0 : ℝ) < (n : ℝ) + γ := by positivity
    have hst := Real.Gamma_lt_sqrt_two_pi_mul_rpow_exp hp_pos
    have hexp_le : Real.exp (1 / (12 * ((n : ℝ) + γ))) ≤ Real.exp (1 / 12) := by
      rw [Real.exp_le_exp]
      exact div_le_div_of_nonneg_left zero_le_one (by positivity)
        (by linarith [hγ, (by exact_mod_cast hn : (1 : ℝ) ≤ n)])
    have hup : Real.Gamma ((n : ℝ) + γ) ≤ C_st *
        (((n : ℝ) + γ) ^ ((n : ℝ) + γ - 1 / 2) * Real.exp (-((n : ℝ) + γ))) := by
      calc
        Real.Gamma ((n : ℝ) + γ)
            ≤ Real.sqrt (2 * Real.pi) * ((n : ℝ) + γ) ^ ((n : ℝ) + γ - 1 / 2) *
                Real.exp (-((n : ℝ) + γ)) * Real.exp (1 / (12 * ((n : ℝ) + γ))) := hst.le
        _ ≤ Real.sqrt (2 * Real.pi) * ((n : ℝ) + γ) ^ ((n : ℝ) + γ - 1 / 2) *
              Real.exp (-((n : ℝ) + γ)) * Real.exp (1 / 12) := by gcongr
        _ = C_st * (((n : ℝ) + γ) ^ ((n : ℝ) + γ - 1 / 2) *
              Real.exp (-((n : ℝ) + γ))) := by dsimp [C_st]; ring
    have hr := Real.rpow_le_rpow (Real.Gamma_pos_of_pos hp_pos).le hup
      (inv_nonneg.mpr (Nat.cast_nonneg n))
    rw [Real.mul_rpow hC1.le (by positivity)] at hr
    calc
      (n : ℝ)⁻¹ * Real.Gamma ((n : ℝ) + γ) ^ ((n : ℝ)⁻¹)
          ≤ (n : ℝ)⁻¹ * (C_st ^ ((n : ℝ)⁻¹) *
              (((n : ℝ) + γ) ^ ((n : ℝ) + γ - 1 / 2) *
                Real.exp (-((n : ℝ) + γ))) ^ ((n : ℝ)⁻¹)) :=
            mul_le_mul_of_nonneg_left hr (inv_nonneg.mpr (Nat.cast_nonneg n))
      _ = C_st ^ ((n : ℝ)⁻¹) *
            ((n : ℝ)⁻¹ * (((n : ℝ) + γ) ^ ((n : ℝ) + γ - 1 / 2) *
              Real.exp (-((n : ℝ) + γ))) ^ ((n : ℝ)⁻¹)) := by ring

/-- Root-growth asymptotic `n⁻¹ * |tCoeff α γ n|^(1/n) → 1 / (e * γ * log α⁻¹)` as `n → ∞`
for `0 < α < 1` and `0 < γ`. -/
theorem tendsto_inv_mul_abs_tCoeff_rpow_inv {α γ : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hγ : 0 < γ) :
    Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * |tCoeff α γ n| ^ ((n : ℝ)⁻¹))
      atTop (𝓝 (1 / (Real.exp 1 * γ * Real.log α⁻¹))) := by
  have hL : 0 < Real.log α⁻¹ := Real.log_pos (one_lt_inv_iff₀.mpr ⟨hα0, hα1⟩)
  set L : ℝ := Real.log α⁻¹
  obtain ⟨c, hc, hlow⟩ := exists_mul_Gamma_div_le_abs_tCoeff hα0 hα1 hγ
  obtain ⟨C, hC, hhigh⟩ := exists_abs_tCoeff_le_mul_Gamma_div hα0 hα1 hγ
  have hbase : Tendsto (fun n : ℕ ↦
      (n : ℝ)⁻¹ * (Real.Gamma ((n : ℝ) + γ) / (γ * L) ^ n) ^ ((n : ℝ)⁻¹))
      atTop (𝓝 (1 / (Real.exp 1 * γ * L))) := by
    have heq : ∀ᶠ n : ℕ in atTop,
        (n : ℝ)⁻¹ * (Real.Gamma ((n : ℝ) + γ) / (γ * L) ^ n) ^ ((n : ℝ)⁻¹) =
          ((n : ℝ)⁻¹ * Real.Gamma ((n : ℝ) + γ) ^ ((n : ℝ)⁻¹)) * (γ * L)⁻¹ := by
      filter_upwards [eventually_ge_atTop 1] with n hn
      rw [Real.div_rpow (Real.Gamma_pos_of_pos (by positivity)).le
          (pow_nonneg (mul_pos hγ hL).le n),
        Real.pow_rpow_inv_natCast (mul_pos hγ hL).le (by omega)]
      ring
    refine Tendsto.congr' (heq.mono fun _ h ↦ h.symm) ?_
    have hlim := (tendsto_inv_mul_Gamma_add_rpow_inv hγ).mul_const (γ * L)⁻¹
    simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using hlim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (by simpa using (tendsto_const_rpow_inv_nat hc).mul hbase)
    (by simpa using (tendsto_const_rpow_inv_nat hC).mul hbase) ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hr := Real.rpow_le_rpow (by positivity) (hlow hn) (inv_nonneg.mpr (Nat.cast_nonneg n))
    rw [Real.mul_rpow hc.le (by positivity)] at hr
    linarith [mul_le_mul_of_nonneg_left hr (inv_nonneg.mpr (Nat.cast_nonneg n))]
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hr := Real.rpow_le_rpow (abs_nonneg _) (hhigh hn) (inv_nonneg.mpr (Nat.cast_nonneg n))
    rw [Real.mul_rpow hC.le (by positivity)] at hr
    linarith [mul_le_mul_of_nonneg_left hr (inv_nonneg.mpr (Nat.cast_nonneg n))]

end TBounds

end Papers.arxiv_2306_10655
