/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiangtao Li, "Rational deformations of the
   set of multiple zeta-star values", arXiv:2309.10259v1, https://arxiv.org/abs/2309.10259v1.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.NumberTheory.Harmonic.Defs

import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.NumberTheory.ZetaValues

/-!
# Analytic Bounds for Rational Deformations of Multiple Zeta-Star Values

Formalizes the analytic generating functions, power-series expansions, exponential approximation
bounds, and integral gap estimates used in the study of rational deformations of multiple
zeta-star values.

## Main declarations

- **Truncated exponential & discrepancy (Lemma 4.1)**:
  - `MultipleZeta.RationalDeformation.eFn`, `MultipleZeta.RationalDeformation.eFn_def`,
    `MultipleZeta.RationalDeformation.one_le_eFn_of_nonneg`,
    `MultipleZeta.RationalDeformation.one_lt_eFn_of_pos`,
    `MultipleZeta.RationalDeformation.eFn_le_exp_harmonic_mul`,
    `MultipleZeta.RationalDeformation.eFn_one_lt`
  - `MultipleZeta.RationalDeformation.deltaFn`, `MultipleZeta.RationalDeformation.deltaFn_def`,
    `MultipleZeta.RationalDeformation.deltaFn_bounds`
  - `MultipleZeta.RationalDeformation.eCoeff`,
    `MultipleZeta.RationalDeformation.eCoeff_eq_one_of_le`,
    `MultipleZeta.RationalDeformation.eCoeff_succ_self`,
    `MultipleZeta.RationalDeformation.eCoeff_pos`, `MultipleZeta.RationalDeformation.eCoeff_le_one`,
    `MultipleZeta.RationalDeformation.hasSum_eCoeff_mul_pow`,
    `MultipleZeta.RationalDeformation.summable_eCoeff`,
    `MultipleZeta.RationalDeformation.tsum_eCoeff_le_eFn_one`
- **Iterated-integral generating coefficients (Lemma 3.4)**:
  - `MultipleZeta.RationalDeformation.cPolyCoeff`, `MultipleZeta.RationalDeformation.gCoeff`,
    `MultipleZeta.RationalDeformation.bCoeff`, `MultipleZeta.RationalDeformation.bCoeff_def`,
    `MultipleZeta.RationalDeformation.bCoeff_succ_eq`,
    `MultipleZeta.RationalDeformation.gCoeff_eq_bCoeff`,
    `MultipleZeta.RationalDeformation.gCoeff_pos`,
    `MultipleZeta.RationalDeformation.gCoeff_le_bCoeff`,
    `MultipleZeta.RationalDeformation.gCoeff_lt_bCoeff`,
    `MultipleZeta.RationalDeformation.gCoeff_le_diff`,
    `MultipleZeta.RationalDeformation.cPolyCoeff_nonneg`,
    `MultipleZeta.RationalDeformation.cPolyCoeff_eq_zero_of_lt`,
    `MultipleZeta.RationalDeformation.cPolyCoeff_mono`,
    `MultipleZeta.RationalDeformation.cPolyCoeff_le_gCoeff`,
    `MultipleZeta.RationalDeformation.tendsto_cPolyCoeff_gCoeff`
  - `MultipleZeta.RationalDeformation.summable_gCoeff_mul_pow`,
    `MultipleZeta.RationalDeformation.summable_succ_mul_gCoeff_mul_pow`,
    `MultipleZeta.RationalDeformation.summable_sq_mul_gCoeff_mul_pow`,
    `MultipleZeta.RationalDeformation.one_add_geomTail_mul_gSeries`,
    `MultipleZeta.RationalDeformation.integral_one_add_geomTail_mul_gSeries`
- **Concrete series bounds & bi-Lipschitz constant**:
  - `MultipleZeta.RationalDeformation.tsum_two_div_sq_mul_add_two`,
    `MultipleZeta.RationalDeformation.pi_sq_div_six_sub_three_fourths_lt_one`,
    `MultipleZeta.RationalDeformation.bilipC1`, `MultipleZeta.RationalDeformation.bilipC1_def`,
    `MultipleZeta.RationalDeformation.bilipC1_pos`,
    `MultipleZeta.RationalDeformation.tsum_gCoeff_tail_bound_one`,
    `MultipleZeta.RationalDeformation.tsum_gCoeff_tail_bound_ge_two`,
    `MultipleZeta.RationalDeformation.gSeries_integral_lt`,
    `MultipleZeta.RationalDeformation.gSeries_integral_lower_gap`

## Source correspondence

Corresponds to `main.tex` (Lemma 3.4, Lemma 4.1,
and the generating-series and integral gap estimates).
-/

@[expose] public section

namespace Papers.arxiv_2309_10259.MultipleZeta.RationalDeformation

open Filter Finset MeasureTheory
open scoped Topology

/-! ### Private Algebraic and Analytical Helpers -/

private lemma one_add_sum_Icc_pow (u : ℝ) (n : ℕ) :
    1 + ∑ j ∈ Finset.Icc 1 n, u ^ j = ∑ j ∈ Finset.range (n + 1), u ^ j := by
  rw [Finset.sum_range_eq_add_Ico _ (Nat.succ_pos n), pow_zero,
    Nat.succ_eq_add_one, Finset.Ico_add_one_right_eq_Icc]

private lemma sum_range_min_sub_eq_sum_Icc (f : ℕ → ℝ) (n m : ℕ) :
    ∑ j ∈ Finset.range (min (n + 1) (m + 1)), f (m - j) =
      ∑ l ∈ Finset.Icc (m - n) m, f l := by
  refine Finset.sum_bij (fun j _ ↦ m - j) ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · intro j hj; rw [Finset.mem_range, lt_min_iff] at hj; rw [Finset.mem_Icc]; omega
  · intro j₁ hj₁ j₂ hj₂ h; rw [Finset.mem_range, lt_min_iff] at hj₁ hj₂; omega
  · intro l hl; rw [Finset.mem_Icc] at hl
    exact ⟨m - l, Finset.mem_range.mpr (lt_min_iff.mpr ⟨by omega, by omega⟩), by omega⟩

private lemma hasSum_sum_range_pow_mul_tsum {a : ℕ → ℝ} {u : ℝ}
    (ha : Summable (fun l ↦ a l * u ^ l)) (k : ℕ) :
    HasSum (fun m ↦ (∑ j ∈ Finset.range (min k (m + 1)), a (m - j)) * u ^ m)
      ((∑ j ∈ Finset.range k, u ^ j) * ∑' l, a l * u ^ l) := by
  have hpiece : ∀ j ∈ Finset.range k,
      HasSum (fun m ↦ if j ≤ m then a (m - j) * u ^ m else 0)
        (u ^ j * ∑' l, a l * u ^ l) := by
    intro j _
    rw [← hasSum_nat_add_iff' j]
    have hzero : ∑ i ∈ Finset.range j, (if j ≤ i then a (i - j) * u ^ i else 0) = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by simp [Nat.not_le_of_lt (Finset.mem_range.mp hi)]
    rw [hzero, sub_zero]
    have hshift : (fun n ↦ if j ≤ n + j then a (n + j - j) * u ^ (n + j) else 0) =
        fun n ↦ u ^ j * (a n * u ^ n) := by
      ext n
      simp only [Nat.le_add_left, ↓reduceIte, Nat.add_sub_cancel, pow_add]
      ring
    rw [hshift]
    exact ha.hasSum.mul_left (u ^ j)
  have hsum := hasSum_sum hpiece
  rw [← Finset.sum_mul] at hsum
  refine hsum.congr_fun fun m ↦ ?_
  have hcongr : ∑ j ∈ Finset.range k, (if j ≤ m then a (m - j) * u ^ m else 0) =
      (∑ j ∈ Finset.range k, if j ≤ m then a (m - j) else 0) * u ^ m := by
    simp only [Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> simp
  rw [hcongr]
  congr 1
  rw [← Finset.sum_filter]
  congr 1
  ext j
  simp only [Finset.mem_filter, Finset.mem_range, lt_min_iff]
  omega

private lemma harmonic_cast_eq_sum_Icc (n : ℕ) :
    (harmonic n : ℝ) = ∑ j ∈ Finset.Icc 1 n, (j : ℝ)⁻¹ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [harmonic_succ, Rat.cast_add, ih, Finset.sum_Icc_succ_top (Nat.le_add_left 1 n)]
    simp

private lemma hasSum_sub_add_of_nonneg_of_tendsto_zero {a : ℕ → ℝ} {d : ℕ}
    (ha_nonneg : ∀ k, 0 ≤ a k) (ha_anti : ∀ k, a (k + d) ≤ a k)
    (ha_lim : Tendsto a atTop (𝓝 0)) :
    HasSum (fun k ↦ a k - a (k + d)) (∑ j ∈ Finset.range d, a j) := by
  have hpart : ∀ N : ℕ,
      ∑ k ∈ Finset.range N, (a k - a (k + d)) =
        ∑ j ∈ Finset.range d, a j - ∑ j ∈ Finset.range d, a (N + j) := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, ih]
      have h1 : ∑ j ∈ Finset.range d, a (N + j) + a (N + d) =
          ∑ j ∈ Finset.range (d + 1), a (N + j) := (Finset.sum_range_succ _ d).symm
      have h2 : ∑ j ∈ Finset.range (d + 1), a (N + j) =
          ∑ j ∈ Finset.range d, a (N + 1 + j) + a N := by
        rw [Finset.sum_range_succ', add_zero]
        congr 1
        refine Finset.sum_congr rfl fun j _ ↦ by rw [add_assoc, add_comm j 1, ← add_assoc]
      linarith
  have hsumm : Summable (fun k ↦ a k - a (k + d)) := by
    refine summable_of_sum_range_le (c := ∑ j ∈ Finset.range d, a j)
      (fun k ↦ sub_nonneg.mpr (ha_anti k)) fun N ↦ ?_
    rw [hpart N]
    have hrem : 0 ≤ ∑ j ∈ Finset.range d, a (N + j) :=
      Finset.sum_nonneg fun j _ ↦ ha_nonneg (N + j)
    linarith
  rw [hsumm.hasSum_iff_tendsto_nat]
  have htend_rem : Tendsto (fun N ↦ ∑ j ∈ Finset.range d, a (N + j)) atTop (𝓝 0) := by
    have hzero : (0 : ℝ) = ∑ _j ∈ Finset.range d, (0 : ℝ) := by simp
    rw [hzero]
    exact tendsto_finsetSum _ fun j _ ↦ ha_lim.comp (tendsto_add_atTop_nat j)
  simpa only [hpart, sub_zero] using tendsto_const_nhds.sub htend_rem

private lemma hasSum_inv_shift_sub (c d : ℕ) (hc : 1 ≤ c) :
    HasSum (fun k : ℕ ↦ ((k + c : ℕ) : ℝ)⁻¹ - ((k + d + c : ℕ) : ℝ)⁻¹)
      (∑ j ∈ Finset.range d, ((j + c : ℕ) : ℝ)⁻¹) := by
  let a : ℕ → ℝ := fun k ↦ ((k + c : ℕ) : ℝ)⁻¹
  have ha_anti : ∀ k, a (k + d) ≤ a k := fun k ↦
    inv_anti₀ (by positivity : (0 : ℝ) < ((k + c : ℕ) : ℝ))
      (by exact_mod_cast (by omega : k + c ≤ k + d + c))
  have ha_lim : Tendsto a atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat c))
  simpa [a, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using
    hasSum_sub_add_of_nonneg_of_tendsto_zero (fun k ↦ inv_nonneg.mpr (Nat.cast_nonneg _))
      ha_anti ha_lim

private lemma sum_Icc_inv_telescope (a b : ℕ) (hab : a ≤ b) :
    ∑ l ∈ Finset.Icc a b, ((l + 1 : ℝ)⁻¹ - (l + 2 : ℝ)⁻¹) =
      (a + 1 : ℝ)⁻¹ - (b + 2 : ℝ)⁻¹ := by
  induction b, hab using Nat.le_induction with
  | base => simp only [Finset.Icc_self, Finset.sum_singleton]
  | succ k hk ih =>
    rw [Finset.sum_Icc_succ_top (Nat.le_trans hk (Nat.le_succ k)), ih]
    push_cast
    ring

private lemma integral_const_mul_pow_Ioc (c : ℝ) (m : ℕ) :
    ∫ x in Set.Ioc (0 : ℝ) 1, c * x ^ m = c / (m + 1 : ℝ) := by
  rw [← intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_const_mul,
    integral_pow, one_pow, zero_pow (Nat.succ_ne_zero m), sub_zero]
  ring

/-! ### Truncated Exponentials, `deltaFn`, and `eCoeff` -/

section TruncatedExponential

/-- The truncated exponential function $e_n(u) = \exp(\sum_{j=1}^n u^j / j)$. -/
noncomputable def eFn (n : ℕ) (u : ℝ) : ℝ :=
  Real.exp (∑ j ∈ Finset.Icc 1 n, u ^ j / (j : ℝ))

/-- Definitional formula for `eFn`. -/
theorem eFn_def (n : ℕ) (u : ℝ) :
    eFn n u = Real.exp (∑ j ∈ Finset.Icc 1 n, u ^ j / (j : ℝ)) :=
  rfl

/-- `eFn 0 u = 1`. -/
@[simp, grind =]
theorem eFn_zero (u : ℝ) : eFn 0 u = 1 := by
  simp [eFn_def]

/-- `eFn n 0 = 1`. -/
@[simp, grind =]
theorem eFn_apply_zero (n : ℕ) : eFn n 0 = 1 := by
  have hzero : ∑ j ∈ Finset.Icc 1 n, (0 : ℝ) ^ j / (j : ℝ) = 0 :=
    Finset.sum_eq_zero fun j hj ↦ by
      rw [Finset.mem_Icc] at hj
      simp [show j ≠ 0 by omega]
  simp [eFn_def, hzero]

/-- For $u \ge 0$, $1 \le e_n(u)$. -/
theorem one_le_eFn_of_nonneg (n : ℕ) {u : ℝ} (hu : 0 ≤ u) : 1 ≤ eFn n u := by
  rw [eFn_def, Real.one_le_exp_iff]
  exact Finset.sum_nonneg fun j _ ↦ div_nonneg (pow_nonneg hu j) (Nat.cast_nonneg j)

/-- For $n \ge 1$ and $u > 0$, $1 < e_n(u)$. -/
theorem one_lt_eFn_of_pos {n : ℕ} {u : ℝ} (hn : 1 ≤ n) (hu : 0 < u) : 1 < eFn n u := by
  rw [eFn_def, Real.one_lt_exp_iff]
  have hterm : u ^ 1 / ((1 : ℕ) : ℝ) ≤ ∑ j ∈ Finset.Icc 1 n, u ^ j / (j : ℝ) :=
    Finset.single_le_sum (f := fun j : ℕ ↦ u ^ j / (j : ℝ))
      (fun j _ ↦ div_nonneg (pow_nonneg hu.le j) (Nat.cast_nonneg j))
      (Finset.mem_Icc.mpr ⟨(le_rfl : (1 : ℕ) ≤ 1), hn⟩)
  have hu1 : (0 : ℝ) < u ^ 1 / ((1 : ℕ) : ℝ) := by simpa using hu
  exact hu1.trans_le hterm

/-- For $u \in [0, 1]$, $e_n(u) \le \exp(H_n u)$ where $H_n$ is the $n$-th harmonic number. -/
theorem eFn_le_exp_harmonic_mul (n : ℕ) {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    eFn n u ≤ Real.exp ((harmonic n : ℝ) * u) := by
  rw [eFn_def, Real.exp_le_exp, harmonic_cast_eq_sum_Icc, Finset.sum_mul]
  refine Finset.sum_le_sum fun j hj ↦ ?_
  rw [Finset.mem_Icc] at hj
  have hpow : u ^ j ≤ u := (pow_le_pow_of_le_one hu.1 hu.2 hj.1).trans_eq (pow_one u)
  rw [div_eq_mul_inv, mul_comm]
  exact mul_le_mul_of_nonneg_left hpow (inv_nonneg.mpr (Nat.cast_nonneg j))

/-- For $n \ge 1$, $e_n(1) < 3n$. -/
theorem eFn_one_lt {n : ℕ} (hn : 1 ≤ n) : eFn n 1 < 3 * (n : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have h1 : eFn n 1 = Real.exp (harmonic n : ℝ) := by
    rw [eFn_def, harmonic_cast_eq_sum_Icc]
    congr 1
    exact Finset.sum_congr rfl fun j _ ↦ by rw [one_pow, one_div]
  have h2 : Real.exp (harmonic n : ℝ) ≤ Real.exp (1 + Real.log n) :=
    Real.exp_le_exp.mpr (harmonic_le_one_add_log n)
  have h3 : Real.exp (1 + Real.log n) = Real.exp 1 * (n : ℝ) := by
    rw [Real.exp_add, Real.exp_log hn_pos]
  have h4 : Real.exp 1 * (n : ℝ) < 3 * (n : ℝ) :=
    mul_lt_mul_of_pos_right (by linarith [Real.exp_one_lt_d9]) hn_pos
  linarith

/-- The exponential tail discrepancy $\Delta_n(u) = e_n(u) - (1 + \sum_{j=1}^n u^j)$. -/
noncomputable def deltaFn (n : ℕ) (u : ℝ) : ℝ :=
  eFn n u - (1 + ∑ j ∈ Finset.Icc 1 n, u ^ j)

/-- Definitional formula for `deltaFn`. -/
theorem deltaFn_def (n : ℕ) (u : ℝ) :
    deltaFn n u = eFn n u - (1 + ∑ j ∈ Finset.Icc 1 n, u ^ j) :=
  rfl

/-- `deltaFn 0 u = 0`. -/
@[simp, grind =]
theorem deltaFn_zero (u : ℝ) : deltaFn 0 u = 0 := by
  simp [deltaFn_def]

/-- `deltaFn n 0 = 0`. -/
@[simp, grind =]
theorem deltaFn_apply_zero (n : ℕ) : deltaFn n 0 = 0 := by
  have hzero : ∑ j ∈ Finset.Icc 1 n, (0 : ℝ) ^ j = 0 :=
    Finset.sum_eq_zero fun j hj ↦ by
      rw [Finset.mem_Icc] at hj
      simp [show j ≠ 0 by omega]
  simp [deltaFn_def, hzero]

/-- Power-series coefficients of $e_n(u)$ defined by the ODE recurrence. -/
noncomputable def eCoeff (n : ℕ) : ℕ → ℝ
  | 0 => 1
  | m + 1 => ((m + 1 : ℝ))⁻¹ * ∑ j ∈ Finset.range (min n (m + 1)), eCoeff n (m - j)

/-- Base case `eCoeff n 0 = 1`. -/
@[simp, grind =]
theorem eCoeff_zero (n : ℕ) : eCoeff n 0 = 1 := by
  rw [eCoeff]

/-- Recurrence equation for `eCoeff n (m + 1)`. -/
theorem eCoeff_succ (n m : ℕ) :
    eCoeff n (m + 1) =
      ((m + 1 : ℝ))⁻¹ * ∑ j ∈ Finset.range (min n (m + 1)), eCoeff n (m - j) := by
  conv_lhs => rw [eCoeff]

/-- `eCoeff 0 (m + 1) = 0`. -/
@[simp, grind =]
theorem eCoeff_zero_succ (m : ℕ) : eCoeff 0 (m + 1) = 0 := by
  simp [eCoeff_succ]

private lemma eCoeff_nonneg (n m : ℕ) : 0 ≤ eCoeff n m := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    cases m with
    | zero => simp
    | succ k =>
      rw [eCoeff_succ]
      exact mul_nonneg (inv_nonneg.mpr (by positivity))
        (Finset.sum_nonneg fun j _ ↦ ih (k - j) (by omega))

/-- For $m \le n$, `eCoeff n m = 1`. -/
theorem eCoeff_eq_one_of_le {n m : ℕ} (hm : m ≤ n) : eCoeff n m = 1 := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    cases m with
    | zero => simp
    | succ k =>
      rw [eCoeff_succ, min_eq_right hm]
      have hsum : ∑ j ∈ Finset.range (k + 1), eCoeff n (k - j) = (k + 1 : ℝ) := by
        calc
          ∑ j ∈ Finset.range (k + 1), eCoeff n (k - j)
              = ∑ _j ∈ Finset.range (k + 1), (1 : ℝ) :=
                  Finset.sum_congr rfl fun j _ ↦ ih (k - j) (by omega) (by omega)
          _ = (k + 1 : ℝ) := by simp
      rw [hsum, inv_mul_cancel₀ (by positivity)]

/-- For $n \ge 1$, `eCoeff n (n + 1) = n / (n + 1)`. -/
theorem eCoeff_succ_self {n : ℕ} (hn : 1 ≤ n) :
    eCoeff n (n + 1) = (n : ℝ) / (n + 1 : ℝ) := by
  cases n with
  | zero => exact absurd hn (by decide)
  | succ k =>
    rw [eCoeff_succ, min_eq_left (Nat.le_succ (k + 1))]
    have hsum : ∑ j ∈ Finset.range (k + 1), eCoeff (k + 1) (k + 1 - j) = ((k + 1 : ℕ) : ℝ) := by
      calc
        ∑ j ∈ Finset.range (k + 1), eCoeff (k + 1) (k + 1 - j)
            = ∑ _j ∈ Finset.range (k + 1), (1 : ℝ) :=
                Finset.sum_congr rfl fun j _ ↦ eCoeff_eq_one_of_le (Nat.sub_le (k + 1) j)
        _ = ((k + 1 : ℕ) : ℝ) := by simp
    rw [hsum, inv_mul_eq_div]

/-- For $n \ge 1$ and any $m$, $0 < \mathrm{eCoeff}\,n\,m$. -/
theorem eCoeff_pos {n : ℕ} (hn : 1 ≤ n) (m : ℕ) : 0 < eCoeff n m := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    cases m with
    | zero => simp
    | succ k =>
      rw [eCoeff_succ]
      exact mul_pos (inv_pos.mpr (by positivity))
        (Finset.sum_pos (fun j _ ↦ ih (k - j) (by omega))
          ⟨0, Finset.mem_range.mpr (lt_min hn (Nat.succ_pos k))⟩)

/-- For all $n, m$, $\mathrm{eCoeff}\,n\,m \le 1$. -/
theorem eCoeff_le_one (n m : ℕ) : eCoeff n m ≤ 1 := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    cases m with
    | zero => simp
    | succ k =>
      rw [eCoeff_succ]
      have hsum : ∑ j ∈ Finset.range (min n (k + 1)), eCoeff n (k - j) ≤ (k + 1 : ℝ) := by
        calc
          ∑ j ∈ Finset.range (min n (k + 1)), eCoeff n (k - j)
              ≤ ∑ _j ∈ Finset.range (min n (k + 1)), (1 : ℝ) :=
                  Finset.sum_le_sum fun j _ ↦ ih (k - j) (by omega)
          _ = ((min n (k + 1) : ℕ) : ℝ) := by simp
          _ ≤ (k + 1 : ℝ) := by exact_mod_cast min_le_right n (k + 1)
      calc
        ((k + 1 : ℝ))⁻¹ * ∑ j ∈ Finset.range (min n (k + 1)), eCoeff n (k - j)
            ≤ ((k + 1 : ℝ))⁻¹ * (k + 1 : ℝ) :=
                mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr (by positivity))
        _ = 1 := inv_mul_cancel₀ (by positivity)

private lemma summable_eCoeff_mul_pow (n : ℕ) {u : ℝ} (hu : |u| < 1) :
    Summable (fun m ↦ eCoeff n m * u ^ m) := by
  refine Summable.of_norm_bounded (summable_geometric_of_abs_lt_one hu).abs fun m ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg (eCoeff_nonneg n m)]
  exact mul_le_of_le_one_left (pow_nonneg (abs_nonneg u) m) (eCoeff_le_one n m)

/-- For $|u| < 1$, $\sum_{m=0}^\infty \mathrm{eCoeff}\,n\,m \cdot u^m = e_n(u)$. -/
theorem hasSum_eCoeff_mul_pow (n : ℕ) {u : ℝ} (hu : |u| < 1) :
    HasSum (fun m ↦ eCoeff n m * u ^ m) (eFn n u) := by
  let r : ℝ := (|u| + 1) / 2
  have hr0 : 0 < r := by positivity
  have hr1 : r < 1 := by dsimp only [r]; linarith
  have hur : |u| < r := by dsimp only [r]; linarith
  have hnorm_r : ‖r‖ < 1 := by simpa [Real.norm_eq_abs, abs_of_pos hr0] using hr1
  let F : ℝ → ℝ := fun y ↦ ∑' m : ℕ, eCoeff n m * y ^ m
  let g : ℕ → ℝ → ℝ := fun m y ↦ eCoeff n m * y ^ m
  let g' : ℕ → ℝ → ℝ := fun m y ↦ match m with
    | 0 => 0
    | k + 1 => (k + 1 : ℝ) * eCoeff n (k + 1) * y ^ k
  let bnd : ℕ → ℝ := fun m ↦ match m with | 0 => 0 | k + 1 => (k + 1 : ℝ) * r ^ k
  have hbnd_summ : Summable bnd := by
    rw [← summable_nat_add_iff 1]
    exact ((summable_pow_mul_geometric_of_norm_lt_one 1 hnorm_r).add
      (summable_geometric_of_lt_one hr0.le hr1)).congr fun k ↦ by simp [bnd, add_mul]
  have hderiv_F : ∀ y ∈ Metric.ball (0 : ℝ) r,
      HasDerivAt F ((∑ j ∈ Finset.range n, y ^ j) * F y) y := by
    intro y hy
    have hball : ∀ m z, z ∈ Metric.ball (0 : ℝ) r → HasDerivAt (g m) (g' m z) z := by
      intro m z _
      cases m with
      | zero => simpa [g, g'] using hasDerivAt_const z (eCoeff n 0)
      | succ k =>
        refine ((hasDerivAt_pow (k + 1) z).const_mul (eCoeff n (k + 1))).congr_deriv ?_
        simp only [g', Nat.add_sub_cancel]; push_cast; ring
    have hbound : ∀ m z, z ∈ Metric.ball (0 : ℝ) r → ‖g' m z‖ ≤ bnd m := by
      intro m z hz
      rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hz
      cases m with
      | zero => simp [g', bnd]
      | succ k =>
        simp only [g', bnd, Real.norm_eq_abs, abs_mul, abs_pow,
          abs_of_nonneg (by positivity : (0 : ℝ) ≤ k + 1),
          abs_of_nonneg (eCoeff_nonneg n (k + 1))]
        calc
          (k + 1 : ℝ) * eCoeff n (k + 1) * |z| ^ k
              ≤ (k + 1 : ℝ) * 1 * |z| ^ k := by gcongr; exact eCoeff_le_one n (k + 1)
          _ = (k + 1 : ℝ) * |z| ^ k := by ring
          _ ≤ (k + 1 : ℝ) * r ^ k := by gcongr
    have hdF := hasDerivAt_tsum_of_isPreconnected hbnd_summ Metric.isOpen_ball
      (convex_ball (0 : ℝ) r).isPreconnected hball hbound
      (Metric.mem_ball_self hr0) (summable_eCoeff_mul_pow n (by norm_num)) hy
    have hy_abs : |y| < 1 := by
      rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hy; exact hy.trans hr1
    have hsumm_g' : Summable (fun m ↦ g' m y) := hbnd_summ.of_norm_bounded fun m ↦ hbound m y hy
    have hconv := hasSum_sum_range_pow_mul_tsum (summable_eCoeff_mul_pow n hy_abs) n
    have htsum_eq : ∑' m, g' m y = (∑ j ∈ Finset.range n, y ^ j) * F y := by
      rw [hsumm_g'.tsum_eq_zero_add, show g' 0 y = 0 from rfl, zero_add, ← hconv.tsum_eq]
      refine tsum_congr fun m ↦ ?_
      simp only [g', eCoeff_succ]
      rw [← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
    rwa [htsum_eq] at hdF
  let H : ℝ → ℝ := fun y ↦ F y * Real.exp (-(∑ j ∈ Finset.Icc 1 n, y ^ j / (j : ℝ)))
  have hderiv_H : ∀ y ∈ Metric.ball (0 : ℝ) r, HasDerivAt H 0 y := by
    intro y hy
    have hpoly : HasDerivAt (fun z ↦ -(∑ j ∈ Finset.Icc 1 n, z ^ j / (j : ℝ)))
        (-(∑ j ∈ Finset.range n, y ^ j)) y := by
      have hsum : HasDerivAt (fun z ↦ ∑ j ∈ Finset.Icc 1 n, z ^ j / (j : ℝ))
          (∑ j ∈ Finset.Icc 1 n, ((j : ℝ) * y ^ (j - 1)) / (j : ℝ)) y :=
        HasDerivAt.fun_sum fun j _ ↦ (hasDerivAt_pow j y).div_const (j : ℝ)
      refine hsum.neg.congr_deriv ?_
      congr 1
      have hsimp : ∑ j ∈ Finset.Icc 1 n, ((j : ℝ) * y ^ (j - 1)) / (j : ℝ) =
          ∑ j ∈ Finset.Icc 1 n, y ^ (j - 1) :=
        Finset.sum_congr rfl fun j hj ↦ by
          rw [Finset.mem_Icc] at hj
          have hjpos : (j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          field_simp [hjpos]
      rw [hsimp]
      refine Finset.sum_bij (fun j _ ↦ j - 1) ?_ ?_ ?_ (fun _ _ ↦ rfl)
      · intro j hj; rw [Finset.mem_Icc] at hj; rw [Finset.mem_range]; omega
      · intro j₁ hj₁ j₂ hj₂ h; rw [Finset.mem_Icc] at hj₁ hj₂; omega
      · intro k hk; rw [Finset.mem_range] at hk
        exact ⟨k + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    exact ((hderiv_F y hy).mul hpoly.exp).congr_deriv (by ring)
  have hconst : H u = H 0 :=
    Metric.isOpen_ball.is_const_of_deriv_eq_zero (convex_ball (0 : ℝ) r).isPreconnected
      (fun y hy ↦ (hderiv_H y hy).differentiableAt.differentiableWithinAt)
      (fun y hy ↦ (hderiv_H y hy).deriv)
      (Metric.mem_ball.mpr (by simpa [dist_zero_right, Real.norm_eq_abs] using hur))
      (Metric.mem_ball_self hr0)
  have hH0 : H 0 = 1 := by
    have hF0 : F 0 = 1 := by
      change ∑' m, eCoeff n m * (0 : ℝ) ^ m = 1
      rw [(summable_eCoeff_mul_pow n (by norm_num)).tsum_eq_zero_add]
      simp [eCoeff_zero]
    have hsum0 : ∑ j ∈ Finset.Icc 1 n, (0 : ℝ) ^ j / (j : ℝ) = 0 :=
      Finset.sum_eq_zero fun j hj ↦ by
        rw [Finset.mem_Icc] at hj; simp [show j ≠ 0 by omega]
    simp [H, hF0, hsum0]
  have hFu : F u = eFn n u := by
    rw [hH0] at hconst
    simp only [H, Real.exp_neg] at hconst
    exact eq_of_mul_inv_eq_one hconst
  rw [← hFu]
  exact (summable_eCoeff_mul_pow n hu).hasSum

private lemma sum_eCoeff_le_eFn_one (n : ℕ) (s : Finset ℕ) :
    ∑ m ∈ s, eCoeff n m ≤ eFn n 1 := by
  have hbound : ∀ u ∈ Set.Ioo (0 : ℝ) 1, ∑ m ∈ s, eCoeff n m * u ^ m ≤ eFn n 1 := by
    intro u hu
    have hu_abs : |u| < 1 := abs_lt.mpr ⟨by linarith [hu.1], hu.2⟩
    have hle1 : ∑ m ∈ s, eCoeff n m * u ^ m ≤ ∑' m, eCoeff n m * u ^ m :=
      (summable_eCoeff_mul_pow n hu_abs).sum_le_tsum s fun m _ ↦
        mul_nonneg (eCoeff_nonneg n m) (pow_nonneg hu.1.le m)
    rw [(hasSum_eCoeff_mul_pow n hu_abs).tsum_eq] at hle1
    have hle2 : eFn n u ≤ eFn n 1 := by
      rw [eFn_def, eFn_def, Real.exp_le_exp]
      exact Finset.sum_le_sum fun j _ ↦
        div_le_div_of_nonneg_right (pow_le_pow_left₀ hu.1.le hu.2.le j) (Nat.cast_nonneg j)
    exact hle1.trans hle2
  have hcont : Continuous (fun u : ℝ ↦ ∑ m ∈ s, eCoeff n m * u ^ m) := by fun_prop
  have htend : Tendsto (fun u : ℝ ↦ ∑ m ∈ s, eCoeff n m * u ^ m)
      (𝓝[<] 1) (𝓝 (∑ m ∈ s, eCoeff n m * (1 : ℝ) ^ m)) :=
    hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  simpa using le_of_tendsto htend (Filter.Eventually.mono (Ioo_mem_nhdsLT zero_lt_one) hbound)

/-- The sequence `eCoeff n` is summable. -/
theorem summable_eCoeff (n : ℕ) : Summable (eCoeff n) :=
  summable_of_sum_le (eCoeff_nonneg n) (sum_eCoeff_le_eFn_one n)

/-- $\sum_{m=0}^\infty \mathrm{eCoeff}\,n\,m \le e_n(1)$. -/
theorem tsum_eCoeff_le_eFn_one (n : ℕ) : ∑' m, eCoeff n m ≤ eFn n 1 :=
  Real.tsum_le_of_sum_le (eCoeff_nonneg n) (sum_eCoeff_le_eFn_one n)

/-- **Lemma 4.1**: for $n \ge 1$ and $u \in (0, 1)$,
$\frac{n}{n+1} u^{n+1} < \Delta_n(u) < 2 n u^{n+1}$. -/
theorem deltaFn_bounds {n : ℕ} {u : ℝ} (hn : 1 ≤ n) (hu : u ∈ Set.Ioo (0 : ℝ) 1) :
    (n : ℝ) * u ^ (n + 1) / (n + 1 : ℝ) < deltaFn n u ∧
      deltaFn n u < 2 * (n : ℝ) * u ^ (n + 1) := by
  have hu_abs : |u| < 1 := abs_lt.mpr ⟨by linarith [hu.1], hu.2⟩
  have hsumm := summable_eCoeff_mul_pow n hu_abs
  have htsum : ∑' m, eCoeff n m * u ^ m = eFn n u :=
    (hasSum_eCoeff_mul_pow n hu_abs).tsum_eq
  have hsplit := hsumm.sum_add_tsum_nat_add (n + 1)
  have hhead : ∑ m ∈ Finset.range (n + 1), eCoeff n m * u ^ m =
      1 + ∑ j ∈ Finset.Icc 1 n, u ^ j := by
    rw [one_add_sum_Icc_pow]
    exact Finset.sum_congr rfl fun m hm ↦ by
      rw [eCoeff_eq_one_of_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)), one_mul]
  have hdelta : deltaFn n u =
      ∑' k : ℕ, eCoeff n (k + (n + 1)) * u ^ (k + (n + 1)) := by
    rw [deltaFn_def, ← htsum, ← hsplit, hhead]; ring
  have htail_summ : Summable (fun k : ℕ ↦ eCoeff n (k + (n + 1)) * u ^ (k + (n + 1))) :=
    (summable_nat_add_iff (n + 1)).mpr hsumm
  constructor
  · have h2 := htail_summ.sum_add_tsum_nat_add 2
    rw [Finset.sum_range_succ, Finset.sum_range_one] at h2
    have ht0 : eCoeff n (0 + (n + 1)) * u ^ (0 + (n + 1)) =
        (n : ℝ) * u ^ (n + 1) / (n + 1 : ℝ) := by
      rw [zero_add, eCoeff_succ_self hn]; ring
    have ht1 : 0 < eCoeff n (1 + (n + 1)) * u ^ (1 + (n + 1)) :=
      mul_pos (eCoeff_pos hn (1 + (n + 1))) (pow_pos hu.1 (1 + (n + 1)))
    have hrem : 0 ≤ ∑' k : ℕ, eCoeff n (k + 2 + (n + 1)) * u ^ (k + 2 + (n + 1)) :=
      tsum_nonneg fun k ↦ mul_nonneg (eCoeff_nonneg n _) (pow_nonneg hu.1.le _)
    linarith
  · have hfactor : deltaFn n u = u ^ (n + 1) * ∑' k : ℕ, eCoeff n (k + (n + 1)) * u ^ k := by
      rw [hdelta, ← tsum_mul_left]
      exact tsum_congr fun k ↦ by rw [add_comm k (n + 1), pow_add]; ring
    have hcoeff_summ : Summable (fun k : ℕ ↦ eCoeff n (k + (n + 1))) :=
      (summable_nat_add_iff (n + 1)).mpr (summable_eCoeff n)
    have hlt_tsum : ∑' k : ℕ, eCoeff n (k + (n + 1)) * u ^ k <
        ∑' k : ℕ, eCoeff n (k + (n + 1)) := by
      refine Summable.tsum_lt_tsum_of_nonneg (i := 1)
        (fun k ↦ mul_nonneg (eCoeff_nonneg n _) (pow_nonneg hu.1.le k))
        (fun k ↦ mul_le_of_le_one_right (eCoeff_nonneg n _) (pow_le_one₀ hu.1.le hu.2.le))
        ?_ hcoeff_summ
      simpa using mul_lt_of_lt_one_right (eCoeff_pos hn (1 + (n + 1))) hu.2
    have hsum_all := (summable_eCoeff n).sum_add_tsum_nat_add (n + 1)
    have hhead_c : ∑ m ∈ Finset.range (n + 1), eCoeff n m = (n + 1 : ℝ) := by
      calc
        ∑ m ∈ Finset.range (n + 1), eCoeff n m
            = ∑ _m ∈ Finset.range (n + 1), (1 : ℝ) :=
                Finset.sum_congr rfl fun m hm ↦
                  eCoeff_eq_one_of_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm))
        _ = (n + 1 : ℝ) := by simp
    have htail_lt : ∑' k : ℕ, eCoeff n (k + (n + 1)) < 2 * (n : ℝ) := by
      linarith [tsum_eCoeff_le_eFn_one n, eFn_one_lt hn]
    have hmul := mul_lt_mul_of_pos_left (hlt_tsum.trans htail_lt) (pow_pos hu.1 (n + 1))
    rw [← hfactor] at hmul
    linarith

end TruncatedExponential

/-! ### Generating-Function Coefficients `bCoeff`, `gCoeff`, and `cPolyCoeff` -/

section GeneratingCoefficients

/-- Dominant comparison sequence $b_m = \frac{2}{(m + 1)(m + 2)}$. -/
noncomputable def bCoeff (m : ℕ) : ℝ :=
  2 / ((m + 1 : ℝ) * (m + 2 : ℝ))

/-- Definitional formula for `bCoeff`. -/
theorem bCoeff_def (m : ℕ) : bCoeff m = 2 / ((m + 1 : ℝ) * (m + 2 : ℝ)) :=
  rfl

/-- `bCoeff 0 = 1`. -/
@[simp, grind =]
theorem bCoeff_zero : bCoeff 0 = 1 := by
  simp [bCoeff_def]

private lemma bCoeff_pos (m : ℕ) : 0 < bCoeff m := by
  rw [bCoeff_def]
  positivity

private lemma bCoeff_eq_two_mul_sub (m : ℕ) :
    bCoeff m = 2 * ((m + 1 : ℝ)⁻¹ - (m + 2 : ℝ)⁻¹) := by
  rw [bCoeff_def]
  have h1 : (m + 1 : ℝ) ≠ 0 := by positivity
  have h2 : (m + 2 : ℝ) ≠ 0 := by positivity
  field_simp [h1, h2]
  ring

private lemma sum_Icc_bCoeff (m : ℕ) :
    ∑ l ∈ Finset.Icc 0 m, bCoeff l = 2 * (m + 1 : ℝ) / (m + 2 : ℝ) := by
  simp_rw [bCoeff_eq_two_mul_sub, ← Finset.mul_sum, sum_Icc_inv_telescope 0 m (Nat.zero_le m)]
  have h2 : (m + 2 : ℝ) ≠ 0 := by positivity
  field_simp [h2]
  ring

private lemma summable_bCoeff : Summable bCoeff := by
  have hsub := (hasSum_inv_shift_sub 1 1 le_rfl).mul_left 2
  simp only [Finset.sum_range_one, zero_add, Nat.cast_one, inv_one, mul_one] at hsub
  exact (hsub.congr_fun fun m ↦ by rw [bCoeff_eq_two_mul_sub]; push_cast; ring).summable

/-- Recurrence identity for `bCoeff`:
$b_{m+1} = \frac{1}{(m + 1)(m + 3)} \sum_{l=0}^m b_l$. -/
theorem bCoeff_succ_eq (m : ℕ) :
    bCoeff (m + 1) = ((m + 1 : ℝ) * (m + 3))⁻¹ * ∑ l ∈ Finset.Icc 0 m, bCoeff l := by
  rw [sum_Icc_bCoeff, bCoeff_def]
  push_cast
  have h1 : (m + 1 : ℝ) ≠ 0 := by positivity
  have h2 : (m + 2 : ℝ) ≠ 0 := by positivity
  have h3 : (m + 3 : ℝ) ≠ 0 := by positivity
  field_simp [h1, h2, h3]
  ring

/-- Polynomial coefficients $c_{r, m}$ arising from $2r$-fold iterated integrals. -/
noncomputable def cPolyCoeff (n : ℕ) : ℕ → ℕ → ℝ
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | r + 1, m => ((m + 1 : ℝ) ^ 2)⁻¹ * ∑ l ∈ Finset.Icc (m - n) m, cPolyCoeff n r l

/-- Base case `cPolyCoeff n 0 0 = 1`. -/
theorem cPolyCoeff_zero_zero (n : ℕ) : cPolyCoeff n 0 0 = 1 :=
  rfl

/-- Base case `cPolyCoeff n 0 (m + 1) = 0`. -/
@[simp, grind =]
theorem cPolyCoeff_zero_succ (n m : ℕ) : cPolyCoeff n 0 (m + 1) = 0 :=
  rfl

/-- Step recurrence for `cPolyCoeff n (r + 1) m`. -/
theorem cPolyCoeff_succ (n r m : ℕ) :
    cPolyCoeff n (r + 1) m =
      ((m + 1 : ℝ) ^ 2)⁻¹ * ∑ l ∈ Finset.Icc (m - n) m, cPolyCoeff n r l :=
  rfl

/-- Constant term `cPolyCoeff n r 0 = 1`. -/
@[simp, grind =]
theorem cPolyCoeff_apply_zero (n r : ℕ) : cPolyCoeff n r 0 = 1 := by
  induction r with
  | zero => rfl
  | succ r ih => simp [cPolyCoeff_succ, ih]

/-- Power-series coefficients of $g_n(u)$ defined by strong recursion. -/
noncomputable def gCoeff (n : ℕ) : ℕ → ℝ
  | 0 => 1
  | m + 1 =>
    ((m + 1 : ℝ) * (m + 3))⁻¹ *
      ∑ l ∈ (Finset.Icc (m + 1 - n) m).attach, gCoeff n l.1
decreasing_by
  have hl := l.2
  rw [Finset.mem_Icc] at hl
  omega

/-- Constant term `gCoeff n 0 = 1`. -/
@[simp, grind =]
theorem gCoeff_zero (n : ℕ) : gCoeff n 0 = 1 := by
  rw [gCoeff]

/-- Recurrence identity for `gCoeff n (m + 1)`. -/
theorem gCoeff_succ (n m : ℕ) :
    gCoeff n (m + 1) =
      ((m + 1 : ℝ) * (m + 3))⁻¹ * ∑ l ∈ Finset.Icc (m + 1 - n) m, gCoeff n l := by
  conv_lhs => rw [gCoeff]
  rw [Finset.sum_attach (Finset.Icc (m + 1 - n) m) (fun l ↦ gCoeff n l)]

/-- `gCoeff 0 (m + 1) = 0`. -/
@[simp, grind =]
theorem gCoeff_zero_succ (m : ℕ) : gCoeff 0 (m + 1) = 0 := by
  rw [gCoeff_succ]
  simp

private lemma gCoeff_nonneg (n m : ℕ) : 0 ≤ gCoeff n m := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    cases m with
    | zero => simp
    | succ k =>
      rw [gCoeff_succ]
      exact mul_nonneg (inv_nonneg.mpr (by positivity))
        (Finset.sum_nonneg fun l hl ↦ ih l (by rw [Finset.mem_Icc] at hl; omega))

/-- For $m \le n$, `gCoeff n m = bCoeff m`. -/
theorem gCoeff_eq_bCoeff {n m : ℕ} (hm : m ≤ n) : gCoeff n m = bCoeff m := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    cases m with
    | zero => simp
    | succ k =>
      rw [gCoeff_succ, bCoeff_succ_eq, Nat.sub_eq_zero_of_le hm]
      congr 1
      refine Finset.sum_congr rfl fun l hl ↦ ?_
      rw [Finset.mem_Icc] at hl
      exact ih l (by omega) (by omega)

/-- For $n \ge 1$ and all $m$, $0 < \mathrm{gCoeff}\,n\,m$. -/
theorem gCoeff_pos {n : ℕ} (hn : 1 ≤ n) (m : ℕ) : 0 < gCoeff n m := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    cases m with
    | zero => simp
    | succ k =>
      rw [gCoeff_succ]
      exact mul_pos (inv_pos.mpr (by positivity))
        (Finset.sum_pos (fun l hl ↦ ih l (by rw [Finset.mem_Icc] at hl; omega))
          ⟨k, Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩⟩)

/-- For all $n, m$, $\mathrm{gCoeff}\,n\,m \le b_m$. -/
theorem gCoeff_le_bCoeff (n m : ℕ) : gCoeff n m ≤ bCoeff m := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    cases m with
    | zero => simp
    | succ k =>
      rw [gCoeff_succ, bCoeff_succ_eq]
      refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (by positivity))
      calc
        ∑ l ∈ Finset.Icc (k + 1 - n) k, gCoeff n l
            ≤ ∑ l ∈ Finset.Icc (k + 1 - n) k, bCoeff l :=
                Finset.sum_le_sum fun l hl ↦ ih l (by rw [Finset.mem_Icc] at hl; omega)
        _ ≤ ∑ l ∈ Finset.Icc 0 k, bCoeff l :=
                Finset.sum_le_sum_of_subset_of_nonneg
                  (Finset.Icc_subset_Icc_left (Nat.zero_le _)) (fun l _ _ ↦ (bCoeff_pos l).le)

/-- For $n \ge 1$ and $n < m$, $\mathrm{gCoeff}\,n\,m < b_m$. -/
theorem gCoeff_lt_bCoeff {n m : ℕ} (hn : 1 ≤ n) (hm : n < m) : gCoeff n m < bCoeff m := by
  cases m with
  | zero => omega
  | succ k =>
    rw [gCoeff_succ, bCoeff_succ_eq]
    refine mul_lt_mul_of_pos_left ?_ (inv_pos.mpr (by positivity))
    have hle : ∑ l ∈ Finset.Icc (k + 1 - n) k, gCoeff n l ≤
        ∑ l ∈ Finset.Icc (k + 1 - n) k, bCoeff l :=
      Finset.sum_le_sum fun l _ ↦ gCoeff_le_bCoeff n l
    have hlt : ∑ l ∈ Finset.Icc (k + 1 - n) k, bCoeff l < ∑ l ∈ Finset.Icc 0 k, bCoeff l :=
      Finset.sum_lt_sum_of_subset (Finset.Icc_subset_Icc_left (Nat.zero_le _))
        (Finset.mem_Icc.mpr ⟨le_rfl, Nat.zero_le k⟩)
        (by rw [Finset.mem_Icc]; omega) (bCoeff_pos 0) (fun l _ _ ↦ (bCoeff_pos l).le)
    exact hle.trans_lt hlt

/-- For $n \ge 1$ and $m > n$,
$\mathrm{gCoeff}\,n\,m \le \frac{2}{m(m+2)} \left(\frac{1}{m + 1 - n} - \frac{1}{m + 1}\right)$. -/
theorem gCoeff_le_diff {n m : ℕ} (hn : 1 ≤ n) (hm : n < m) :
    gCoeff n m ≤ 2 / ((m : ℝ) * (m + 2)) *
      (1 / ((m + 1 - n : ℕ) : ℝ) - 1 / ((m + 1 : ℕ) : ℝ)) := by
  cases m with
  | zero => omega
  | succ k =>
    rw [gCoeff_succ]
    have hsum : ∑ l ∈ Finset.Icc (k + 1 - n) k, gCoeff n l ≤
        2 * (1 / (((k + 1) + 1 - n : ℕ) : ℝ) - 1 / (((k + 1) + 1 : ℕ) : ℝ)) := by
      calc
        ∑ l ∈ Finset.Icc (k + 1 - n) k, gCoeff n l
            ≤ ∑ l ∈ Finset.Icc (k + 1 - n) k, bCoeff l :=
                Finset.sum_le_sum fun l _ ↦ gCoeff_le_bCoeff n l
        _ = 2 * ∑ l ∈ Finset.Icc (k + 1 - n) k, ((l + 1 : ℝ)⁻¹ - (l + 2 : ℝ)⁻¹) := by
                rw [Finset.mul_sum]
                exact Finset.sum_congr rfl fun l _ ↦ bCoeff_eq_two_mul_sub l
        _ = 2 * (((k + 1 - n : ℕ) : ℝ) + 1)⁻¹ - 2 * ((k + 2 : ℝ)⁻¹) := by
                rw [sum_Icc_inv_telescope (k + 1 - n) k (by omega)]; ring
        _ = 2 * (1 / (((k + 1) + 1 - n : ℕ) : ℝ) - 1 / (((k + 1) + 1 : ℕ) : ℝ)) := by
                have hcast1 : ((k + 1 - n : ℕ) : ℝ) + 1 = (((k + 1) + 1 - n : ℕ) : ℝ) := by
                  exact_mod_cast (by omega : k + 1 - n + 1 = (k + 1) + 1 - n)
                have hcast2 : (k + 2 : ℝ) = (((k + 1) + 1 : ℕ) : ℝ) := by push_cast; ring
                rw [hcast1, hcast2, one_div, one_div]; ring
    have hmul := mul_le_mul_of_nonneg_left hsum
      (inv_nonneg.mpr (by positivity : (0 : ℝ) ≤ (k + 1) * (k + 3)))
    refine hmul.trans_eq ?_
    push_cast
    ring

private lemma gCoeff_fixed_point (n m : ℕ) :
    gCoeff n m = ((m + 1 : ℝ) ^ 2)⁻¹ * ∑ l ∈ Finset.Icc (m - n) m, gCoeff n l := by
  cases m with
  | zero => simp
  | succ k =>
    rw [Finset.sum_Icc_succ_top (Nat.sub_le (k + 1) n)]
    have hsum : ∑ l ∈ Finset.Icc (k + 1 - n) k, gCoeff n l =
        ((k + 1 : ℝ) * (k + 3)) * gCoeff n (k + 1) := by
      rw [gCoeff_succ, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
    rw [hsum]
    push_cast
    have hk2 : (k + 1 + 1 : ℝ) ≠ 0 := by positivity
    field_simp [hk2]
    ring

/-- All polynomial coefficients $c_{r, m}$ are nonnegative. -/
theorem cPolyCoeff_nonneg (n r m : ℕ) : 0 ≤ cPolyCoeff n r m := by
  induction r generalizing m with
  | zero => cases m <;> simp
  | succ r ih =>
    rw [cPolyCoeff_succ]
    exact mul_nonneg (inv_nonneg.mpr (by positivity)) (Finset.sum_nonneg fun l _ ↦ ih l)

/-- For $m > n r$, $c_{r, m} = 0$. -/
theorem cPolyCoeff_eq_zero_of_lt {n r m : ℕ} (hm : n * r < m) : cPolyCoeff n r m = 0 := by
  induction r generalizing m with
  | zero => cases m with | zero => simp at hm | succ k => simp
  | succ r ih =>
    rw [cPolyCoeff_succ]
    have hsum : ∑ l ∈ Finset.Icc (m - n) m, cPolyCoeff n r l = 0 :=
      Finset.sum_eq_zero fun l hl ↦ by
        rw [Finset.mem_Icc] at hl; rw [Nat.mul_succ] at hm; exact ih (by omega)
    rw [hsum, mul_zero]

/-- $r \mapsto c_{r, m}$ is monotone increasing. -/
theorem cPolyCoeff_mono (n m : ℕ) : Monotone (fun r ↦ cPolyCoeff n r m) := by
  refine monotone_nat_of_le_succ fun r ↦ ?_
  induction r generalizing m with
  | zero =>
    cases m with
    | zero => simp
    | succ k => simp only [cPolyCoeff_zero_succ]; exact cPolyCoeff_nonneg n 1 (k + 1)
  | succ r ih =>
    rw [cPolyCoeff_succ, cPolyCoeff_succ]
    exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun l _ ↦ ih l)
      (inv_nonneg.mpr (by positivity))

/-- For all $n, r, m$, $c_{r, m} \le \mathrm{gCoeff}\,n\,m$. -/
theorem cPolyCoeff_le_gCoeff (n r m : ℕ) : cPolyCoeff n r m ≤ gCoeff n m := by
  induction r generalizing m with
  | zero =>
    cases m with
    | zero => simp
    | succ k => rw [cPolyCoeff_zero_succ]; exact gCoeff_nonneg n (k + 1)
  | succ r ih =>
    rw [cPolyCoeff_succ, gCoeff_fixed_point n m]
    exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun l _ ↦ ih l)
      (inv_nonneg.mpr (by positivity))

/-- For $n \ge 1$ and every $m$, $\lim_{r \to \infty} c_{r, m} = \mathrm{gCoeff}\,n\,m$. -/
theorem tendsto_cPolyCoeff_gCoeff {n : ℕ} (hn : 1 ≤ n) (m : ℕ) :
    Tendsto (fun r ↦ cPolyCoeff n r m) atTop (𝓝 (gCoeff n m)) := by
  cases n with
  | zero => exact absurd hn (by decide)
  | succ n =>
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      cases m with
      | zero => simp only [cPolyCoeff_apply_zero, gCoeff_zero]; exact tendsto_const_nhds
      | succ k =>
        let L : ℝ := ⨆ r, cPolyCoeff (n + 1) r (k + 1)
        have hbdd : BddAbove (Set.range (fun r ↦ cPolyCoeff (n + 1) r (k + 1))) :=
          ⟨gCoeff (n + 1) (k + 1), by rintro _ ⟨r, rfl⟩; exact cPolyCoeff_le_gCoeff _ r _⟩
        have hL : Tendsto (fun r ↦ cPolyCoeff (n + 1) r (k + 1)) atTop (𝓝 L) :=
          tendsto_atTop_ciSup (cPolyCoeff_mono (n + 1) (k + 1)) hbdd
        have hL_succ : Tendsto (fun r ↦ cPolyCoeff (n + 1) (r + 1) (k + 1)) atTop (𝓝 L) :=
          hL.comp (tendsto_add_atTop_nat 1)
        have hsum_tend : Tendsto
            (fun r ↦ ∑ l ∈ Finset.Icc (k + 1 - (n + 1)) k, cPolyCoeff (n + 1) r l)
            atTop (𝓝 (∑ l ∈ Finset.Icc (k + 1 - (n + 1)) k, gCoeff (n + 1) l)) :=
          tendsto_finsetSum _ fun l hl ↦ by
            rw [Finset.mem_Icc] at hl; exact ih l (by omega)
        have hrec_eq : (fun r ↦ cPolyCoeff (n + 1) (r + 1) (k + 1)) =
            fun r ↦ ((k + 2 : ℝ) ^ 2)⁻¹ * (cPolyCoeff (n + 1) r (k + 1) +
              ∑ l ∈ Finset.Icc (k + 1 - (n + 1)) k, cPolyCoeff (n + 1) r l) := by
          ext r
          rw [cPolyCoeff_succ, Finset.sum_Icc_succ_top (Nat.sub_le (k + 1) (n + 1))]
          push_cast; ring
        rw [hrec_eq] at hL_succ
        have hLeq : L = ((k + 2 : ℝ) ^ 2)⁻¹ *
            (L + ∑ l ∈ Finset.Icc (k + 1 - (n + 1)) k, gCoeff (n + 1) l) :=
          tendsto_nhds_unique hL_succ (tendsto_const_nhds.mul (hL.add hsum_tend))
        have hLg : L = gCoeff (n + 1) (k + 1) := by
          rw [gCoeff_succ]
          have hk2 : (k + 2 : ℝ) ^ 2 ≠ 0 := by positivity
          have hk13 : (k + 1 : ℝ) * (k + 3) ≠ 0 := by positivity
          have hmul : (k + 2 : ℝ) ^ 2 * L =
              L + ∑ l ∈ Finset.Icc (k + 1 - (n + 1)) k, gCoeff (n + 1) l := by
            calc
              (k + 2 : ℝ) ^ 2 * L
                  = (k + 2 : ℝ) ^ 2 * (((k + 2 : ℝ) ^ 2)⁻¹ *
                      (L + ∑ l ∈ Finset.Icc (k + 1 - (n + 1)) k, gCoeff (n + 1) l)) := by
                      rw [← hLeq]
              _ = L + ∑ l ∈ Finset.Icc (k + 1 - (n + 1)) k, gCoeff (n + 1) l := by
                    rw [← mul_assoc, mul_inv_cancel₀ hk2, one_mul]
          have hfactor : ((k + 1 : ℝ) * (k + 3)) * L =
              ∑ l ∈ Finset.Icc (k + 1 - (n + 1)) k, gCoeff (n + 1) l := by linarith
          field_simp [hk13]
          linarith
        rwa [hLg] at hL

/-- For $|u| \le 1$, $\sum_{m=0}^\infty \mathrm{gCoeff}\,n\,m \cdot u^m$ is summable. -/
theorem summable_gCoeff_mul_pow (n : ℕ) {u : ℝ} (hu : |u| ≤ 1) :
    Summable (fun m : ℕ ↦ gCoeff n m * u ^ m) := by
  refine Summable.of_norm_bounded summable_bCoeff fun m ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg (gCoeff_nonneg n m)]
  calc
    gCoeff n m * |u| ^ m ≤ gCoeff n m * 1 :=
        mul_le_mul_of_nonneg_left (pow_le_one₀ (abs_nonneg u) hu) (gCoeff_nonneg n m)
    _ = gCoeff n m := mul_one _
    _ ≤ bCoeff m := gCoeff_le_bCoeff n m

/-- For $|u| < 1$, $\sum_{m=0}^\infty (m + 1)\,\mathrm{gCoeff}\,n\,m \cdot u^m$ is summable. -/
theorem summable_succ_mul_gCoeff_mul_pow (n : ℕ) {u : ℝ} (hu : |u| < 1) :
    Summable (fun m : ℕ ↦ (m + 1 : ℝ) * gCoeff n m * u ^ m) := by
  refine Summable.of_norm_bounded ((summable_geometric_of_abs_lt_one hu).abs.mul_left 2)
    fun m ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow,
    abs_of_nonneg (by positivity : (0 : ℝ) ≤ m + 1), abs_of_nonneg (gCoeff_nonneg n m)]
  have hb : (m + 1 : ℝ) * gCoeff n m ≤ 2 := by
    calc
      (m + 1 : ℝ) * gCoeff n m ≤ (m + 1 : ℝ) * bCoeff m :=
          mul_le_mul_of_nonneg_left (gCoeff_le_bCoeff n m) (by positivity)
      _ = 2 / (m + 2 : ℝ) := by
          rw [bCoeff_def]
          have hm1 : (m + 1 : ℝ) ≠ 0 := by positivity
          field_simp [hm1]
      _ ≤ 2 / 1 := by gcongr; linarith
      _ = 2 := by norm_num
  simpa only [abs_pow] using mul_le_mul_of_nonneg_right hb (pow_nonneg (abs_nonneg u) m)

/-- For $|u| < 1$, $\sum_{m=0}^\infty (m + 1)^2\,\mathrm{gCoeff}\,n\,m \cdot u^m$ is summable. -/
theorem summable_sq_mul_gCoeff_mul_pow (n : ℕ) {u : ℝ} (hu : |u| < 1) :
    Summable (fun m : ℕ ↦ (m + 1 : ℝ) ^ 2 * gCoeff n m * u ^ m) := by
  have hnorm : ‖|u|‖ < 1 := by simpa [Real.norm_eq_abs, abs_abs] using hu
  have h1 := summable_pow_mul_geometric_of_norm_lt_one 1 hnorm
  have h0 : Summable (fun m : ℕ ↦ |u| ^ m) := by
    simpa only [abs_pow] using (summable_geometric_of_abs_lt_one hu).abs
  refine Summable.of_norm_bounded ((h1.add h0).mul_left 2) fun m ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, abs_pow,
    abs_of_nonneg (by positivity : (0 : ℝ) ≤ m + 1), abs_of_nonneg (gCoeff_nonneg n m)]
  have hb : (m + 1 : ℝ) ^ 2 * gCoeff n m ≤ 2 * (m + 1 : ℝ) := by
    calc
      (m + 1 : ℝ) ^ 2 * gCoeff n m ≤ (m + 1 : ℝ) ^ 2 * bCoeff m :=
          mul_le_mul_of_nonneg_left (gCoeff_le_bCoeff n m) (by positivity)
      _ = 2 * (m + 1 : ℝ) / (m + 2 : ℝ) := by
          rw [bCoeff_def]
          have hm1 : (m + 1 : ℝ) ≠ 0 := by positivity
          field_simp [hm1]
      _ ≤ 2 * (m + 1 : ℝ) / 1 := by gcongr; linarith
      _ = 2 * (m + 1 : ℝ) := by ring
  calc
    (m + 1 : ℝ) ^ 2 * gCoeff n m * |u| ^ m
        ≤ 2 * (m + 1 : ℝ) * |u| ^ m := mul_le_mul_of_nonneg_right hb (pow_nonneg (abs_nonneg u) m)
    _ = 2 * ((m : ℝ) ^ 1 * |u| ^ m + |u| ^ m) := by ring

/-- Series identity for $(1 + t_n(u)) g_n(u)$ on $|u| < 1$:
$(1 + \sum_{j=1}^n u^j) \sum_{m=0}^\infty \mathrm{gCoeff}\,n\,m \cdot u^m
= 1 + \sum_{m=0}^\infty (m + 2)^2\,\mathrm{gCoeff}\,n\,(m + 1) \cdot u^{m+1}$. -/
theorem one_add_geomTail_mul_gSeries (n : ℕ) {u : ℝ} (hu : |u| < 1) :
    (1 + ∑ j ∈ Finset.Icc 1 n, u ^ j) * (∑' m : ℕ, gCoeff n m * u ^ m) =
      1 + ∑' m : ℕ, ((m + 2 : ℝ) ^ 2 * gCoeff n (m + 1)) * u ^ (m + 1) := by
  rw [one_add_sum_Icc_pow]
  have hconv := hasSum_sum_range_pow_mul_tsum (summable_gCoeff_mul_pow n hu.le) (n + 1)
  rw [← hconv.tsum_eq]
  have hterm : (fun m : ℕ ↦
      (∑ j ∈ Finset.range (min (n + 1) (m + 1)), gCoeff n (m - j)) * u ^ m) =
      fun m : ℕ ↦ (m + 1 : ℝ) ^ 2 * gCoeff n m * u ^ m := by
    ext m
    rw [sum_range_min_sub_eq_sum_Icc (gCoeff n) n m, gCoeff_fixed_point n m]
    have hm1 : (m + 1 : ℝ) ^ 2 ≠ 0 := by positivity
    rw [← mul_assoc, mul_inv_cancel₀ hm1, one_mul]
  rw [hterm, (summable_sq_mul_gCoeff_mul_pow n hu).tsum_eq_zero_add]
  simp only [Nat.cast_zero, zero_add, one_pow, gCoeff_zero, pow_zero, mul_one]
  congr 1
  exact tsum_congr fun m ↦ by push_cast; ring

/-- Integrated series identity on $u \in (0, 1)$:
$\int_0^1 (1 + t_n(ux)) g_n(ux)\,dx = 1 + \sum_{m=1}^n \frac{2}{m + 2} u^m
+ \sum_{k=0}^\infty (n + k + 2)\,\mathrm{gCoeff}\,n\,(n + k + 1)\,u^{n+k+1}$. -/
theorem integral_one_add_geomTail_mul_gSeries (n : ℕ) {u : ℝ} (hu : u ∈ Set.Ioo (0 : ℝ) 1) :
    ∫ x in (0 : ℝ)..1,
        (1 + ∑ j ∈ Finset.Icc 1 n, (u * x) ^ j) * (∑' m : ℕ, gCoeff n m * (u * x) ^ m) =
      1 + ∑ m ∈ Finset.Icc 1 n, (2 / ((m : ℝ) + 2)) * u ^ m +
        ∑' k : ℕ, ((n + k + 2 : ℝ) * gCoeff n (n + k + 1)) * u ^ (n + k + 1) := by
  let μ : Measure ℝ := volume.restrict (Set.Ioc (0 : ℝ) 1)
  let F : ℕ → ℝ → ℝ := fun m x ↦ ((m + 1 : ℝ) ^ 2 * gCoeff n m * u ^ m) * x ^ m
  have hu_abs : |u| < 1 := abs_lt.mpr ⟨by linarith [hu.1], hu.2⟩
  have hF_eq : ∀ x ∈ Set.Ioc (0 : ℝ) 1,
      (1 + ∑ j ∈ Finset.Icc 1 n, (u * x) ^ j) * (∑' m : ℕ, gCoeff n m * (u * x) ^ m) =
        ∑' m : ℕ, F m x := by
    intro x hx
    have hux : |u * x| < 1 := by
      rw [abs_mul, abs_of_pos hu.1, abs_of_pos hx.1]; nlinarith [hu.1, hu.2, hx.1, hx.2]
    rw [one_add_geomTail_mul_gSeries n hux]
    have hsumm_x : Summable (fun m : ℕ ↦ F m x) :=
      (summable_sq_mul_gCoeff_mul_pow n hux).congr fun m ↦ by simp only [F, mul_pow]; ring
    rw [hsumm_x.tsum_eq_zero_add, show F 0 x = 1 by simp [F]]
    congr 1
    exact tsum_congr fun m ↦ by simp only [F, mul_pow]; push_cast; ring
  have hF_val_int : ∀ m : ℕ, ∫ x, F m x ∂μ = (m + 1 : ℝ) * gCoeff n m * u ^ m := by
    intro m
    change ∫ x in Set.Ioc (0 : ℝ) 1, ((m + 1 : ℝ) ^ 2 * gCoeff n m * u ^ m) * x ^ m = _
    rw [integral_const_mul_pow_Ioc]
    have hm1 : (m + 1 : ℝ) ≠ 0 := by positivity
    field_simp [hm1]
  have hF_norm_int : ∀ m : ℕ, ∫ x, ‖F m x‖ ∂μ = (m + 1 : ℝ) * gCoeff n m * u ^ m := by
    intro m
    have hnonneg : ∀ x ∈ Set.Ioc (0 : ℝ) 1, ‖F m x‖ = F m x := fun x hx ↦
      Real.norm_of_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by positivity) (gCoeff_nonneg n m))
        (pow_nonneg hu.1.le m)) (pow_nonneg hx.1.le m))
    rw [setIntegral_congr_fun measurableSet_Ioc hnonneg]
    exact hF_val_int m
  have hF_summ_norm : Summable (fun m : ℕ ↦ ∫ x, ‖F m x‖ ∂μ) := by
    simp_rw [hF_norm_int]; exact summable_succ_mul_gCoeff_mul_pow n hu_abs
  have htsum_int := MeasureTheory.integral_tsum_of_summable_integral_norm (F := F)
    (fun m ↦ (continuous_const.mul (continuous_pow m)).integrableOn_Ioc) hF_summ_norm
  rw [intervalIntegral.integral_of_le zero_le_one,
    setIntegral_congr_fun measurableSet_Ioc hF_eq, ← htsum_int]
  dsimp only [μ] at hF_val_int
  simp_rw [hF_val_int]
  have hsumm_all := summable_succ_mul_gCoeff_mul_pow n hu_abs
  rw [← hsumm_all.sum_add_tsum_nat_add (n + 1), Finset.sum_range_eq_add_Ico _ (Nat.succ_pos n),
    Nat.succ_eq_add_one]
  simp only [Nat.cast_zero, zero_add, gCoeff_zero, pow_zero, mul_one]
  have hmid : ∑ m ∈ Finset.Ico 1 (n + 1), (m + 1 : ℝ) * gCoeff n m * u ^ m =
      ∑ m ∈ Finset.Icc 1 n, (2 / ((m : ℝ) + 2)) * u ^ m := by
    rw [Finset.Ico_add_one_right_eq_Icc]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    rw [Finset.mem_Icc] at hm
    rw [gCoeff_eq_bCoeff hm.2, bCoeff_def]
    have hm1 : (m + 1 : ℝ) ≠ 0 := by positivity
    field_simp [hm1]
  rw [hmid]
  congr 1
  exact tsum_congr fun k ↦ by
    have hk : k + (n + 1) = n + k + 1 := by omega
    rw [hk]; push_cast; ring

end GeneratingCoefficients

/-! ### Concrete Series Bounds and Bi-Lipschitz Gap Constant -/

section ConcreteBounds

/-- Exact sum $\sum_{k=0}^\infty \frac{2}{(k + 1)^2 (k + 3)} = \frac{\pi^2}{6} - \frac{3}{4}$. -/
theorem tsum_two_div_sq_mul_add_two :
    ∑' k : ℕ, (2 : ℝ) / ((k + 1 : ℝ) ^ 2 * (k + 3 : ℝ)) = Real.pi ^ 2 / 6 - 3 / 4 := by
  have hz : HasSum (fun k : ℕ ↦ (1 : ℝ) / (k + 1 : ℝ) ^ 2) (Real.pi ^ 2 / 6) := by
    have hz0 := hasSum_zeta_two
    rw [← hasSum_nat_add_iff' 1] at hz0
    simp only [Finset.sum_range_one, CharP.cast_eq_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, div_zero, sub_zero] at hz0
    exact hz0.congr_fun fun k ↦ by push_cast; rfl
  have htel : HasSum (fun k : ℕ ↦ ((k + 1 : ℝ)⁻¹ - (k + 3 : ℝ)⁻¹) / 2) (3 / 4) := by
    have hinv := (hasSum_inv_shift_sub 1 2 le_rfl).div_const 2
    have hsum2 : (∑ j ∈ Finset.range 2, ((j + 1 : ℕ) : ℝ)⁻¹) / 2 = 3 / 4 := by
      rw [Finset.sum_range_succ, Finset.sum_range_one]; norm_num
    rw [hsum2] at hinv
    exact hinv.congr_fun fun k ↦ by push_cast; ring_nf
  have hterm : (fun k : ℕ ↦ (1 : ℝ) / (k + 1 : ℝ) ^ 2 - ((k + 1 : ℝ)⁻¹ - (k + 3 : ℝ)⁻¹) / 2) =
      fun k : ℕ ↦ (2 : ℝ) / ((k + 1 : ℝ) ^ 2 * (k + 3 : ℝ)) := by
    ext k
    have hk1 : (k + 1 : ℝ) ≠ 0 := by positivity
    have hk3 : (k + 3 : ℝ) ≠ 0 := by positivity
    field_simp [hk1, hk3]; ring
  have hdiff := hz.sub htel
  rw [hterm] at hdiff
  exact hdiff.tsum_eq

/-- Numerical bound $\frac{\pi^2}{6} - \frac{3}{4} < 1$. -/
theorem pi_sq_div_six_sub_three_fourths_lt_one :
    Real.pi ^ 2 / 6 - 3 / 4 < 1 := by
  have hpi : Real.pi ^ 2 < 3.15 ^ 2 := by nlinarith [Real.pi_pos, Real.pi_lt_d2]
  linarith

/-- Lower bi-Lipschitz gap constant $c_1 = \min(7/4 - \pi^2/6, 1/3)$. -/
noncomputable def bilipC1 : ℝ :=
  min (7 / 4 - Real.pi ^ 2 / 6) (1 / 3)

/-- Definitional formula for `bilipC1`. -/
theorem bilipC1_def : bilipC1 = min (7 / 4 - Real.pi ^ 2 / 6) (1 / 3) :=
  rfl

/-- Strict positivity of `bilipC1`. -/
theorem bilipC1_pos : 0 < bilipC1 := by
  rw [bilipC1_def]
  exact lt_min (by linarith [pi_sq_div_six_sub_three_fourths_lt_one]) (by norm_num)

private lemma summable_two_div_sq_mul_add_two :
    Summable (fun j : ℕ ↦ (2 : ℝ) / ((j + 1 : ℝ) ^ 2 * (j + 3 : ℝ))) := by
  refine Summable.of_nonneg_of_le (fun j ↦ by positivity) (fun j ↦ ?_) summable_bCoeff
  rw [bCoeff_def]
  have hj1 : (0 : ℝ) < (j + 1 : ℝ) := by positivity
  have hj_le : (j + 1 : ℝ) * (j + 2 : ℝ) ≤ (j + 1 : ℝ) ^ 2 * (j + 3 : ℝ) := by nlinarith
  exact div_le_div_of_nonneg_left (by norm_num) (by positivity) hj_le

private lemma summable_two_div_shift_sq_mul_add_four :
    Summable (fun k : ℕ ↦ (2 : ℝ) / ((k + 2 : ℝ) ^ 2 * (k + 4 : ℝ))) :=
  ((summable_nat_add_iff 1).mpr summable_two_div_sq_mul_add_two).congr fun k ↦ by
    push_cast; ring_nf

private lemma gCoeff_tail_le_scaled {n : ℕ} (hn : 1 ≤ n) (k : ℕ) :
    (n + k + 2 : ℝ) * gCoeff n (n + k + 1) ≤
      (n : ℝ) * ((2 : ℝ) / ((k + 2 : ℝ) ^ 2 * (k + 4 : ℝ))) := by
  have hdiff := gCoeff_le_diff (n := n) (m := n + k + 1) hn (by omega)
  have hmul := mul_le_mul_of_nonneg_left hdiff (by positivity : (0 : ℝ) ≤ n + k + 2)
  have hsub : ((n + k + 1 + 1 - n : ℕ) : ℝ) = (k + 2 : ℝ) := by
    exact_mod_cast (by omega : n + k + 1 + 1 - n = k + 2)
  rw [hsub] at hmul
  have hsimp : (n + k + 2 : ℝ) * (2 / (((n + k + 1 : ℕ) : ℝ) * (((n + k + 1 : ℕ) : ℝ) + 2)) *
      (1 / (k + 2 : ℝ) - 1 / (((n + k + 1 + 1 : ℕ) : ℝ)))) =
      (n : ℝ) * ((2 : ℝ) / ((k + 2 : ℝ) * ((n + k + 1 : ℝ) * (n + k + 3 : ℝ)))) := by
    push_cast
    have hk2 : (k + 2 : ℝ) ≠ 0 := by positivity
    have hnk1 : (n + k + 1 : ℝ) ≠ 0 := by positivity
    have hnk2 : (n + k + 2 : ℝ) ≠ 0 := by positivity
    have hnk3 : (n + k + 3 : ℝ) ≠ 0 := by positivity
    field_simp [hk2, hnk1, hnk2, hnk3]; ring
  rw [hsimp] at hmul
  refine hmul.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg n))
  refine div_le_div_of_nonneg_left (by norm_num) (by positivity) ?_
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hk2_pos : (0 : ℝ) < k + 2 := by positivity
  have hk4_pos : (0 : ℝ) < k + 4 := by positivity
  have hprod : (k + 2 : ℝ) * (k + 4) ≤ (n + k + 1 : ℝ) * (n + k + 3) := by nlinarith
  calc
    (k + 2 : ℝ) ^ 2 * (k + 4 : ℝ) = (k + 2 : ℝ) * ((k + 2 : ℝ) * (k + 4)) := by ring
    _ ≤ (k + 2 : ℝ) * ((n + k + 1 : ℝ) * (n + k + 3)) :=
        mul_le_mul_of_nonneg_left hprod hk2_pos.le

private lemma summable_gCoeff_tail {n : ℕ} (hn : 1 ≤ n) :
    Summable (fun k : ℕ ↦ (n + k + 2 : ℝ) * gCoeff n (n + k + 1)) :=
  Summable.of_nonneg_of_le (fun k ↦ mul_nonneg (by positivity) (gCoeff_nonneg n _))
    (gCoeff_tail_le_scaled hn) (summable_two_div_shift_sq_mul_add_four.mul_left (n : ℝ))

/-- Tail series upper bound for $n = 1$:
$\sum_{k=0}^\infty (1 + k + 2)\,\mathrm{gCoeff}\,1\,(1 + k + 1) \le
\frac{\pi^2}{6} - \frac{3}{4} - \frac{2}{3}$. -/
theorem tsum_gCoeff_tail_bound_one :
    ∑' k : ℕ, (1 + k + 2 : ℝ) * gCoeff 1 (1 + k + 1) ≤ Real.pi ^ 2 / 6 - 3 / 4 - 2 / 3 := by
  have hle_term : ∀ k : ℕ,
      (1 + k + 2 : ℝ) * gCoeff 1 (1 + k + 1) ≤ (2 : ℝ) / ((k + 2 : ℝ) ^ 2 * (k + 4 : ℝ)) := by
    intro k
    simpa only [Nat.cast_one, one_mul] using gCoeff_tail_le_scaled (n := 1) le_rfl k
  have hsumm_lhs : Summable (fun k : ℕ ↦ (1 + k + 2 : ℝ) * gCoeff 1 (1 + k + 1)) := by
    simpa only [Nat.cast_one] using summable_gCoeff_tail (n := 1) le_rfl
  have htsum_le := hsumm_lhs.tsum_le_tsum hle_term summable_two_div_shift_sq_mul_add_four
  have hsplit := summable_two_div_sq_mul_add_two.tsum_eq_zero_add
  rw [tsum_two_div_sq_mul_add_two] at hsplit
  simp only [CharP.cast_eq_zero, zero_add, one_pow, one_mul] at hsplit
  have htail_eq : ∑' k : ℕ, (2 : ℝ) / ((k + 2 : ℝ) ^ 2 * (k + 4 : ℝ)) =
      ∑' k : ℕ, (2 : ℝ) / (((k + 1 : ℕ) + 1 : ℝ) ^ 2 * ((k + 1 : ℕ) + 3 : ℝ)) :=
    tsum_congr fun k ↦ by push_cast; ring_nf
  rw [← htail_eq] at hsplit
  norm_num at hsplit
  linarith

/-- Tail series upper bound for $n \ge 2$:
$\sum_{k=0}^\infty (n + k + 2)\,\mathrm{gCoeff}\,n\,(n + k + 1)
\le 1 - \left(\frac{1}{n + 1} + \frac{1}{n + 2}\right)$. -/
theorem tsum_gCoeff_tail_bound_ge_two {n : ℕ} (hn : 2 ≤ n) :
    ∑' k : ℕ, (n + k + 2 : ℝ) * gCoeff n (n + k + 1) ≤
      1 - (1 / (n + 1 : ℝ) + 1 / (n + 2 : ℝ)) := by
  let p₁ : ℕ → ℝ := fun k ↦ (((k + 2 : ℕ) : ℝ)⁻¹ - ((k + (n + 1) + 2 : ℕ) : ℝ)⁻¹) / (n + 1 : ℝ)
  let p₂ : ℕ → ℝ := fun k ↦ (((k + 2 : ℕ) : ℝ)⁻¹ - ((k + (n - 1) + 2 : ℕ) : ℝ)⁻¹) / (n - 1 : ℝ)
  let p₃ : ℕ → ℝ := fun k ↦ (((k + (n + 1) : ℕ) : ℝ)⁻¹ - ((k + 2 + (n + 1) : ℕ) : ℝ)⁻¹)
  have h1 : HasSum p₁ ((∑ j ∈ Finset.range (n + 1), ((j + 2 : ℕ) : ℝ)⁻¹) / (n + 1 : ℝ)) :=
    (hasSum_inv_shift_sub 2 (n + 1) (by omega)).div_const (n + 1 : ℝ)
  have h2 : HasSum p₂ ((∑ j ∈ Finset.range (n - 1), ((j + 2 : ℕ) : ℝ)⁻¹) / (n - 1 : ℝ)) := by
    have h := (hasSum_inv_shift_sub 2 (n - 1) (by omega)).div_const (n - 1 : ℝ)
    simpa only [p₂] using h
  have h3 : HasSum p₃ (1 / (n + 1 : ℝ) + 1 / (n + 2 : ℝ)) := by
    have h := hasSum_inv_shift_sub (n + 1) 2 (by omega)
    have hsum2 : ∑ j ∈ Finset.range 2, ((j + (n + 1) : ℕ) : ℝ)⁻¹ =
        1 / (n + 1 : ℝ) + 1 / (n + 2 : ℝ) := by
      rw [Finset.sum_range_succ, Finset.sum_range_one]; push_cast; ring_nf
    rwa [hsum2] at h
  have hpf := (h1.add h2).sub h3
  have hle_term : ∀ k : ℕ,
      (n + k + 2 : ℝ) * gCoeff n (n + k + 1) ≤ p₁ k + p₂ k - p₃ k := by
    intro k
    have hdiff := gCoeff_le_diff (n := n) (m := n + k + 1) (by omega) (by omega)
    have hmul := mul_le_mul_of_nonneg_left hdiff (by positivity : (0 : ℝ) ≤ n + k + 2)
    refine hmul.trans_eq ?_
    have hcast_sub : ((n + k + 1 + 1 - n : ℕ) : ℝ) = (k + 2 : ℝ) := by
      exact_mod_cast (by omega : n + k + 1 + 1 - n = k + 2)
    have hp2_sub : ((k + (n - 1) + 2 : ℕ) : ℝ) = (n : ℝ) + k + 1 := by
      exact_mod_cast (by omega : k + (n - 1) + 2 = n + k + 1)
    rw [hcast_sub]
    simp only [p₁, p₂, p₃, hp2_sub]
    push_cast
    have hn_ne1 : (n : ℝ) - 1 ≠ 0 := by
      have : (2 : ℝ) ≤ n := by exact_mod_cast hn
      linarith
    have hn_ne2 : (n : ℝ) + 1 ≠ 0 := by positivity
    have hk2 : (k : ℝ) + 2 ≠ 0 := by positivity
    have hnk1 : (n : ℝ) + k + 1 ≠ 0 := by positivity
    have hnk2 : (n : ℝ) + k + 2 ≠ 0 := by positivity
    have hnk3 : (n : ℝ) + k + 3 ≠ 0 := by positivity
    field_simp [hn_ne1, hn_ne2, hk2, hnk1, hnk2, hnk3]
    ring
  have htsum_le := (summable_gCoeff_tail (by omega : 1 ≤ n)).tsum_le_tsum hle_term hpf.summable
  rw [hpf.tsum_eq] at htsum_le
  have hb1 : (∑ j ∈ Finset.range (n + 1), ((j + 2 : ℕ) : ℝ)⁻¹) / (n + 1 : ℝ) ≤ 1 / 2 := by
    rw [div_le_iff₀ (by positivity)]
    calc
      ∑ j ∈ Finset.range (n + 1), ((j + 2 : ℕ) : ℝ)⁻¹
          ≤ ∑ _j ∈ Finset.range (n + 1), (1 / 2 : ℝ) := Finset.sum_le_sum fun j _ ↦ by
              rw [one_div, inv_le_inv₀ (by positivity) (by norm_num)]
              exact_mod_cast (by omega : 2 ≤ j + 2)
      _ = 1 / 2 * (n + 1 : ℝ) := by simp; ring
  have hb2 : (∑ j ∈ Finset.range (n - 1), ((j + 2 : ℕ) : ℝ)⁻¹) / (n - 1 : ℝ) ≤ 1 / 2 := by
    have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
      have : (2 : ℝ) ≤ n := by exact_mod_cast hn
      linarith
    rw [div_le_iff₀ hn1_pos]
    calc
      ∑ j ∈ Finset.range (n - 1), ((j + 2 : ℕ) : ℝ)⁻¹
          ≤ ∑ _j ∈ Finset.range (n - 1), (1 / 2 : ℝ) := Finset.sum_le_sum fun j _ ↦ by
              rw [one_div, inv_le_inv₀ (by positivity) (by norm_num)]
              exact_mod_cast (by omega : 2 ≤ j + 2)
      _ = ((n - 1 : ℕ) : ℝ) * (1 / 2) := by simp
      _ = 1 / 2 * ((n : ℝ) - 1) := by
          have : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
            exact_mod_cast Nat.cast_sub (by omega : 1 ≤ n)
          rw [this]; ring
  linarith

/-- Lower gap estimate on $[0, 1]$: for $n \ge 1$ and $u \in (0, 1)$,
$c_1 u \le (1 + \sum_{j=1}^n u^j) - \int_0^1 (1 + t_n(ux)) g_n(ux)\,dx$. -/
theorem gSeries_integral_lower_gap {n : ℕ} {u : ℝ} (hn : 1 ≤ n) (hu : u ∈ Set.Ioo (0 : ℝ) 1) :
    bilipC1 * u ≤ (1 + ∑ j ∈ Finset.Icc 1 n, u ^ j) -
      ∫ x in (0 : ℝ)..1,
        (1 + ∑ j ∈ Finset.Icc 1 n, (u * x) ^ j) * (∑' m : ℕ, gCoeff n m * (u * x) ^ m) := by
  rw [integral_one_add_geomTail_mul_gSeries n hu]
  have hu_abs : |u| < 1 := abs_lt.mpr ⟨by linarith [hu.1], hu.2⟩
  have htail_summ := summable_gCoeff_tail hn
  have htail_u_summ :
      Summable (fun k : ℕ ↦ ((n + k + 2 : ℝ) * gCoeff n (n + k + 1)) * u ^ (n + k + 1)) := by
    have hs := (summable_nat_add_iff (n + 1)).mpr (summable_succ_mul_gCoeff_mul_pow n hu_abs)
    refine hs.congr fun k ↦ ?_
    have hk : k + (n + 1) = n + k + 1 := by omega
    rw [hk]; push_cast; ring
  have htail_nonneg : 0 ≤ ∑' k : ℕ, (n + k + 2 : ℝ) * gCoeff n (n + k + 1) :=
    tsum_nonneg fun k ↦ mul_nonneg (by positivity) (gCoeff_nonneg n _)
  have htail_le :
      ∑' k : ℕ, ((n + k + 2 : ℝ) * gCoeff n (n + k + 1)) * u ^ (n + k + 1) ≤
        (∑' k : ℕ, (n + k + 2 : ℝ) * gCoeff n (n + k + 1)) * u ^ n := by
    have hle1 :
        ∑' k : ℕ, ((n + k + 2 : ℝ) * gCoeff n (n + k + 1)) * u ^ (n + k + 1) ≤
          (∑' k : ℕ, (n + k + 2 : ℝ) * gCoeff n (n + k + 1)) * u ^ (n + 1) := by
      rw [← tsum_mul_right]
      exact htail_u_summ.tsum_le_tsum (fun k ↦ mul_le_mul_of_nonneg_left
        (pow_le_pow_of_le_one hu.1.le hu.2.le (by omega))
        (mul_nonneg (by positivity) (gCoeff_nonneg n _))) (htail_summ.mul_right _)
    exact hle1.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one hu.1.le hu.2.le (Nat.le_succ n)) htail_nonneg)
  rcases eq_or_lt_of_le hn with rfl | hn_gt
  · have htb : ∑' k : ℕ, (((1 : ℕ) : ℝ) + k + 2) * gCoeff 1 (1 + k + 1) ≤
        Real.pi ^ 2 / 6 - 3 / 4 - 2 / 3 := by
      simpa only [Nat.cast_one] using tsum_gCoeff_tail_bound_one
    have htail_1 : ∑' k : ℕ, (((1 : ℕ) : ℝ) + k + 2) * gCoeff 1 (1 + k + 1) * u ^ (1 + k + 1) ≤
        (Real.pi ^ 2 / 6 - 3 / 4 - 2 / 3) * u := by
      refine htail_le.trans ?_
      simpa only [pow_one] using mul_le_mul_of_nonneg_right htb hu.1.le
    have hsum1 : ∑ m ∈ Finset.Icc (1 : ℕ) 1, (2 / ((m : ℝ) + 2)) * u ^ m = (2 / 3) * u := by
      simp only [Finset.Icc_self, Finset.sum_singleton, Nat.cast_one, pow_one]; ring
    have hsum2 : ∑ j ∈ Finset.Icc (1 : ℕ) 1, u ^ j = u := by
      simp only [Finset.Icc_self, Finset.sum_singleton, pow_one]
    have hC1u : bilipC1 * u ≤ (7 / 4 - Real.pi ^ 2 / 6) * u :=
      mul_le_mul_of_nonneg_right (min_le_left _ _) hu.1.le
    rw [hsum1, hsum2]
    linarith
  · have hn2 : 2 ≤ n := hn_gt
    have htail_2 : ∑' k : ℕ, ((n + k + 2 : ℝ) * gCoeff n (n + k + 1)) * u ^ (n + k + 1) ≤
        (1 - (1 / (n + 1 : ℝ) + 1 / (n + 2 : ℝ))) * u ^ n :=
      htail_le.trans (mul_le_mul_of_nonneg_right (tsum_gCoeff_tail_bound_ge_two hn2)
        (pow_nonneg hu.1.le n))
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    have hk1 : 1 ≤ k := by omega
    have hdiff_sum :
        (∑ j ∈ Finset.Icc 1 n, u ^ j) - ∑ m ∈ Finset.Icc 1 n, (2 / ((m : ℝ) + 2)) * u ^ m =
          (∑ m ∈ Finset.Icc 1 k, (1 - 2 / ((m : ℝ) + 2)) * u ^ m) +
            (1 - 2 / ((n : ℝ) + 2)) * u ^ n := by
      rw [← Finset.sum_sub_distrib]
      have hsplit : ∑ m ∈ Finset.Icc 1 n, (u ^ m - 2 / ((m : ℝ) + 2) * u ^ m) =
          (∑ m ∈ Finset.Icc 1 k, (u ^ m - 2 / ((m : ℝ) + 2) * u ^ m)) +
            (u ^ n - 2 / ((n : ℝ) + 2) * u ^ n) := by
        rw [hk, Finset.sum_Icc_succ_top (by omega : 1 ≤ k + 1)]
      rw [hsplit]
      congr 1
      · exact Finset.sum_congr rfl fun m _ ↦ by ring
      · ring
    have hfirst : (1 / 3 : ℝ) * u ≤ ∑ m ∈ Finset.Icc 1 k, (1 - 2 / ((m : ℝ) + 2)) * u ^ m := by
      have hsingle := Finset.single_le_sum (f := fun m : ℕ ↦ (1 - 2 / ((m : ℝ) + 2)) * u ^ m)
        (fun m hm ↦ by
          rw [Finset.mem_Icc] at hm
          have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm.1
          have hcoeff : 0 ≤ 1 - 2 / ((m : ℝ) + 2) := by
            rw [sub_nonneg, div_le_one (by positivity)]; linarith
          exact mul_nonneg hcoeff (pow_nonneg hu.1.le m))
        (Finset.mem_Icc.mpr ⟨(le_rfl : (1 : ℕ) ≤ 1), hk1⟩)
      refine hsingle.trans_eq' ?_
      norm_num
    have hlast :
        0 ≤ (1 - 2 / ((n : ℝ) + 2) - (1 - (1 / (n + 1 : ℝ) + 1 / (n + 2 : ℝ)))) * u ^ n := by
      refine mul_nonneg ?_ (pow_nonneg hu.1.le n)
      have heq : 1 - 2 / ((n : ℝ) + 2) - (1 - (1 / (n + 1 : ℝ) + 1 / (n + 2 : ℝ))) =
          1 / ((n : ℝ) + 1) - 1 / ((n : ℝ) + 2) := by ring
      rw [heq]
      have hinv : 1 / ((n : ℝ) + 2) ≤ 1 / ((n : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) (by linarith)
      linarith
    have hC1u : bilipC1 * u ≤ (1 / 3 : ℝ) * u :=
      mul_le_mul_of_nonneg_right (min_le_right _ _) hu.1.le
    linarith

/-- Strict integral upper bound: for $n \ge 1$ and $u \in (0, 1)$,
$\int_0^1 (1 + t_n(ux)) g_n(ux)\,dx < 1 + \sum_{j=1}^n u^j$. -/
theorem gSeries_integral_lt {n : ℕ} {u : ℝ} (hn : 1 ≤ n) (hu : u ∈ Set.Ioo (0 : ℝ) 1) :
    ∫ x in (0 : ℝ)..1,
        (1 + ∑ j ∈ Finset.Icc 1 n, (u * x) ^ j) * (∑' m : ℕ, gCoeff n m * (u * x) ^ m) <
      1 + ∑ j ∈ Finset.Icc 1 n, u ^ j := by
  have hgap := gSeries_integral_lower_gap hn hu
  have hpos : 0 < bilipC1 * u := mul_pos bilipC1_pos hu.1
  linarith

end ConcreteBounds

end Papers.arxiv_2309_10259.MultipleZeta.RationalDeformation
