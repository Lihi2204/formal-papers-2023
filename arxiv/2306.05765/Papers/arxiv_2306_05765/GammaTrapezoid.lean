module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anatoly Neishtadt, "On change of slow
   variables at crossing the separatrices", arXiv:2306.05765, https://arxiv.org/abs/2306.05765.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

import PaperLib.Analysis.SpecialFunctions.StirlingGamma

/-!
# Gamma Trapezoidal Remainder Asymptotics for Separatrix Crossing

This module establishes the discrete-vs-integral logarithmic trapezoidal sum asymptotics in Lean
with standard Lean axioms, supporting both the single-loop and double-loop (figure-eight)
separatrix crossing calculations.

1. **Telescoping log-Gamma sum**: exact evaluation of `∑ n ∈ Finset.range N, Real.log (x + n)`
   as `Real.log (Real.Gamma (x + N)) - Real.log (Real.Gamma x)` for `0 < x`.
2. **Stirling quantitative logarithmic error**: derivation of the `1 / (12 * t)` logarithmic
   Stirling bound from `Real.sqrt_two_pi_mul_rpow_lt_Gamma` and
   `Real.Gamma_lt_sqrt_two_pi_mul_rpow_exp`, together with the `O(1 / N)` asymptotic for
   `(x + θ + N - 1 / 2) * (Real.log (x + θ + N) - Real.log (x + N)) - θ`.
3. **Single-loop Gamma trapezoidal sum**: exact log-Gamma formula, `1 / (12 * (ξ + N))` error
   bound, and convergence to `singleLoopTrapLimit ξ`.
4. **Double-loop Gamma trapezoidal sum**: scale invariance `doubleLoopTrapSum_eq_unit`, scaled
   sum identity `doubleLoopTrapSum_scaled`, quantitative `O(1 / N)` convergence to
   `doubleLoopTrapLimit ξ θ₁ θ₂`, and the scaled asymptotic limit theorem.

## Main declarations

* `sum_range_log_add`: telescoping log-Gamma sum over `Finset.range N`.
* `abs_log_Gamma_sub_stirling_le`: `1 / (12 * t)` Stirling logarithmic error bound for `0 < t`.
* `abs_log_add_sub_log_le`, `tendsto_mul_log_add_sub_log`: quantitative `O(1 / N)` bound and
  limit for `(x + θ + N - 1 / 2) * (Real.log (x + θ + N) - Real.log (x + N))`.
* `singleLoopTrapSum`, `singleLoopTrapLimit`, `singleLoopTrapSum_eq_log_Gamma`,
  `abs_singleLoopTrapSum_sub_limit_le`, `tendsto_singleLoopTrapSum`: single-loop trapezoidal
  asymptotics.
* `doubleLoopTrapSum`, `doubleLoopTrapLimit`, `doubleLoopTrapSum_eq_unit`,
  `abs_doubleLoopTrapSum_sub_limit_le`, `tendsto_doubleLoopTrapSum`, `doubleLoopTrapSum_scaled`,
  `tendsto_doubleLoopTrapSum_scaled`: double-loop trapezoidal asymptotics and scaled match.

## Source correspondence

* `slow_jump.tex`:
  * Section 3.4(b), eq. (3.11) (departure in `G_2`): `singleLoopTrapSum`, `singleLoopTrapLimit`,
    `tendsto_singleLoopTrapSum`
  * Section 3.2(b), eqs. (3.5)–(3.7) (approach in `G_3`): `doubleLoopTrapSum`,
    `doubleLoopTrapLimit`, `doubleLoopTrapSum_eq_unit`, `tendsto_doubleLoopTrapSum`,
    `doubleLoopTrapSum_scaled`, `tendsto_doubleLoopTrapSum_scaled`

## Formalization Notes

None.
-/

public section

open Filter Topology

namespace Papers.arxiv_2306_05765

/-! ### Telescoping log-Gamma and trapezoidal index sums -/

/-- Exact telescoping evaluation of `∑ n ∈ Finset.range N, Real.log (x + n)` in terms of
`Real.Gamma` for `0 < x`. -/
theorem sum_range_log_add {x : ℝ} (hx : 0 < x) (N : ℕ) :
    ∑ n ∈ Finset.range N, Real.log (x + n) =
      Real.log (Real.Gamma (x + N)) - Real.log (Real.Gamma x) := by
  induction N with
  | zero => simp
  | succ N ih =>
    have hxN : 0 < x + (N : ℝ) := by positivity
    have hG : Real.Gamma (x + (N : ℝ) + 1) = (x + (N : ℝ)) * Real.Gamma (x + (N : ℝ)) :=
      Real.Gamma_add_one hxN.ne'
    rw [Finset.sum_range_succ, ih, Nat.cast_succ, ← add_assoc, hG,
      Real.log_mul hxN.ne' (Real.Gamma_pos_of_pos hxN).ne']
    ring

private theorem sum_range_trap (f : ℕ → ℝ) (N : ℕ) :
    ∑ n ∈ Finset.range N, (f n / 2 + f (n + 1) / 2) =
      (∑ n ∈ Finset.range N, f n) + (f N - f 0) / 2 := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ]
    ring

/-! ### Stirling logarithmic error and logarithmic difference bounds -/

/-- Quantitative logarithmic Stirling bound for `0 < t`, derived from
`Real.sqrt_two_pi_mul_rpow_lt_Gamma` and `Real.Gamma_lt_sqrt_two_pi_mul_rpow_exp`:
`|log (Γ t) - ((t - 1 / 2) * log t - t + log (2 * π) / 2)| ≤ 1 / (12 * t)`. -/
theorem abs_log_Gamma_sub_stirling_le {t : ℝ} (ht : 0 < t) :
    |Real.log (Real.Gamma t) - ((t - 1 / 2) * Real.log t - t + Real.log (2 * Real.pi) / 2)| ≤
      1 / (12 * t) := by
  have hlo := Real.sqrt_two_pi_mul_rpow_lt_Gamma ht
  have hhi := Real.Gamma_lt_sqrt_two_pi_mul_rpow_exp ht
  have hsqrt_pos : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
  have hrpow_pos : 0 < t ^ (t - 1 / 2) := Real.rpow_pos_of_pos ht _
  have hexp_pos : 0 < Real.exp (-t) := Real.exp_pos _
  have hbase_pos : 0 < Real.sqrt (2 * Real.pi) * t ^ (t - 1 / 2) * Real.exp (-t) := by positivity
  have hlog_base :
      Real.log (Real.sqrt (2 * Real.pi) * t ^ (t - 1 / 2) * Real.exp (-t)) =
        (t - 1 / 2) * Real.log t - t + Real.log (2 * Real.pi) / 2 := by
    rw [Real.log_mul (mul_pos hsqrt_pos hrpow_pos).ne' hexp_pos.ne',
      Real.log_mul hsqrt_pos.ne' hrpow_pos.ne', Real.log_sqrt (by positivity),
      Real.log_rpow ht, Real.log_exp]
    ring
  have hlog_lo : (t - 1 / 2) * Real.log t - t + Real.log (2 * Real.pi) / 2 <
      Real.log (Real.Gamma t) := by
    have h := Real.log_lt_log hbase_pos hlo
    rwa [hlog_base] at h
  have hlog_hi : Real.log (Real.Gamma t) <
      (t - 1 / 2) * Real.log t - t + Real.log (2 * Real.pi) / 2 + 1 / (12 * t) := by
    have h := Real.log_lt_log (Real.Gamma_pos_of_pos ht) hhi
    rwa [Real.log_mul hbase_pos.ne' (Real.exp_pos _).ne', hlog_base, Real.log_exp] at h
  exact (abs_lt.mpr ⟨by linarith [show (0 : ℝ) < 1 / (12 * t) by positivity],
    by linarith⟩).le

private theorem abs_log_one_add_sub_le {y : ℝ} (hy : 0 ≤ y) :
    |Real.log (1 + y) - y| ≤ y ^ 2 := by
  have hy1 : 0 < 1 + y := by linarith
  have hup : Real.log (1 + y) ≤ y := by
    linarith [Real.log_le_sub_one_of_pos hy1]
  have hlo_inv : Real.log (1 + y)⁻¹ ≤ (1 + y)⁻¹ - 1 :=
    Real.log_le_sub_one_of_pos (inv_pos.mpr hy1)
  rw [Real.log_inv] at hlo_inv
  have hgap : y - (1 - (1 + y)⁻¹) = y ^ 2 / (1 + y) := by
    field_simp [hy1.ne']
    ring
  have hdiv : y ^ 2 / (1 + y) ≤ y ^ 2 :=
    div_le_self (sq_nonneg y) (by linarith)
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private theorem abs_log_add_sub_log_le_div {x θ : ℝ} (hx : 0 < x) (hθ : 0 < θ) {N : ℕ}
    (hN : 1 ≤ N) :
    |(x + θ + N - 1 / 2) * Real.log (x + θ + N) -
        (x + θ + N - 1 / 2) * Real.log (x + N) - θ| ≤
      (θ * |θ - 1 / 2| + θ ^ 2 + θ ^ 3) / (x + N) := by
  set u : ℝ := x + N
  have hu1 : 1 ≤ u := by
    have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  have hu_pos : 0 < u := by positivity
  have huθ_pos : 0 < u + θ := by positivity
  have hlog_eq : Real.log (x + θ + N) - Real.log (x + N) = Real.log (1 + θ / u) := by
    rw [show x + θ + N = u + θ by simp only [u]; ring,
      show x + N = u by rfl, ← Real.log_div huθ_pos.ne' hu_pos.ne']
    congr 1
    field_simp [hu_pos.ne']
  set r : ℝ := Real.log (1 + θ / u) - θ / u
  have hr : |r| ≤ (θ / u) ^ 2 := abs_log_one_add_sub_le (div_nonneg hθ.le hu_pos.le)
  have halg : (x + θ + N - 1 / 2) * Real.log (x + θ + N) -
      (x + θ + N - 1 / 2) * Real.log (x + N) - θ =
      θ * (θ - 1 / 2) / u + (u + θ - 1 / 2) * r := by
    have hdiff : (x + θ + N - 1 / 2) * Real.log (x + θ + N) -
        (x + θ + N - 1 / 2) * Real.log (x + N) =
        (u + θ - 1 / 2) * (Real.log (x + θ + N) - Real.log (x + N)) := by
      simp only [u]
      ring
    rw [hdiff, hlog_eq, show Real.log (1 + θ / u) = θ / u + r by simp only [r]; ring]
    field_simp [hu_pos.ne']
    ring
  rw [halg]
  have hpos_coeff : 0 ≤ u + θ - 1 / 2 := by linarith
  have h1 : |θ * (θ - 1 / 2) / u| = θ * |θ - 1 / 2| / u := by
    rw [abs_div, abs_mul, abs_of_pos hθ, abs_of_pos hu_pos]
  have h2 : |(u + θ - 1 / 2) * r| ≤ (θ ^ 2 + θ ^ 3) / u := by
    rw [abs_mul, abs_of_nonneg hpos_coeff]
    have hmul : (u + θ - 1 / 2) * |r| ≤ (u + θ) * (θ / u) ^ 2 :=
      mul_le_mul (by linarith) hr (abs_nonneg r) (by positivity)
    have hsq : u ≤ u ^ 2 := by nlinarith
    have hcube : θ ^ 3 / u ^ 2 ≤ θ ^ 3 / u :=
      div_le_div_of_nonneg_left (by positivity) hu_pos hsq
    have hexpand : (u + θ) * (θ / u) ^ 2 = θ ^ 2 / u + θ ^ 3 / u ^ 2 := by
      field_simp [hu_pos.ne']
    linarith [show θ ^ 2 / u + θ ^ 3 / u = (θ ^ 2 + θ ^ 3) / u by ring]
  calc |θ * (θ - 1 / 2) / u + (u + θ - 1 / 2) * r|
      ≤ |θ * (θ - 1 / 2) / u| + |(u + θ - 1 / 2) * r| := abs_add_le _ _
    _ ≤ θ * |θ - 1 / 2| / u + (θ ^ 2 + θ ^ 3) / u := add_le_add h1.le h2
    _ = (θ * |θ - 1 / 2| + θ ^ 2 + θ ^ 3) / (x + N) := by
      simp only [u]
      ring

/-- Quantitative `O(1 / N)` bound for the logarithmic difference
`(x + θ + N - 1 / 2) * (Real.log (x + θ + N) - Real.log (x + N)) - θ` when `0 < x`, `0 < θ`,
and `1 ≤ N`. -/
theorem abs_log_add_sub_log_le {x θ : ℝ} (hx : 0 < x) (hθ : 0 < θ) {N : ℕ} (hN : 1 ≤ N) :
    |(x + θ + N - 1 / 2) * Real.log (x + θ + N) -
        (x + θ + N - 1 / 2) * Real.log (x + N) - θ| ≤
      (θ * |θ - 1 / 2| + θ ^ 2 + θ ^ 3) / N := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  refine (abs_log_add_sub_log_le_div hx hθ hN).trans ?_
  exact div_le_div_of_nonneg_left (by positivity) hNpos (by linarith)

/-- Asymptotic limit `(x + θ + N - 1 / 2) * (log (x + θ + N) - log (x + N)) → θ` as
`N → ∞` for `0 < x` and `0 < θ`. -/
theorem tendsto_mul_log_add_sub_log {x θ : ℝ} (hx : 0 < x) (hθ : 0 < θ) :
    Tendsto (fun N : ℕ ↦
      (x + θ + N - 1 / 2) * Real.log (x + θ + N) - (x + θ + N - 1 / 2) * Real.log (x + N))
      atTop (nhds θ) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hlim : Tendsto (fun N : ℕ ↦ (θ * |θ - 1 / 2| + θ ^ 2 + θ ^ 3) / (N : ℝ))
      atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hlim
  filter_upwards [eventually_ge_atTop 1] with N hN
  rw [Real.norm_eq_abs]
  exact abs_log_add_sub_log_le hx hθ hN

/-! ### Single-loop Gamma trapezoidal sum -/

/-- Difference between the logarithmic integral on `[ξ, ξ + N]` and its unit-step trapezoidal rule
over `N` intervals. -/
noncomputable def singleLoopTrapSum (ξ : ℝ) (N : ℕ) : ℝ :=
  (∫ u in ξ..(ξ + N), Real.log u) -
    ∑ n ∈ Finset.range N, (Real.log (ξ + n) / 2 + Real.log (ξ + n + 1) / 2)

/-- Definitional unfolding of `singleLoopTrapSum`. -/
theorem singleLoopTrapSum_def (ξ : ℝ) (N : ℕ) :
    singleLoopTrapSum ξ N =
      (∫ u in ξ..(ξ + N), Real.log u) -
        ∑ n ∈ Finset.range N, (Real.log (ξ + n) / 2 + Real.log (ξ + n + 1) / 2) := by
  rfl

/-- Zero-step evaluation of `singleLoopTrapSum`. -/
@[simp, grind =]
theorem singleLoopTrapSum_zero (ξ : ℝ) : singleLoopTrapSum ξ 0 = 0 := by
  simp [singleLoopTrapSum_def]

/-- Asymptotic `N → ∞` limit of `singleLoopTrapSum ξ N` for `0 < ξ`. -/
noncomputable def singleLoopTrapLimit (ξ : ℝ) : ℝ :=
  -Real.log (Real.sqrt (2 * Real.pi) / Real.Gamma ξ) + ξ + (1 / 2 - ξ) * Real.log ξ

/-- Definitional unfolding of `singleLoopTrapLimit`. -/
theorem singleLoopTrapLimit_def (ξ : ℝ) :
    singleLoopTrapLimit ξ =
      -Real.log (Real.sqrt (2 * Real.pi) / Real.Gamma ξ) + ξ + (1 / 2 - ξ) * Real.log ξ := by
  rfl

/-- Exact evaluation of `singleLoopTrapSum ξ N` in terms of `Real.log (Real.Gamma (ξ + N))` and
`Real.log (Real.Gamma ξ)` for `0 < ξ`. -/
theorem singleLoopTrapSum_eq_log_Gamma {ξ : ℝ} (hξ : 0 < ξ) (N : ℕ) :
    singleLoopTrapSum ξ N =
      ((ξ + N - 1 / 2) * Real.log (ξ + N) - (ξ + N) - Real.log (Real.Gamma (ξ + N))) -
        ((ξ - 1 / 2) * Real.log ξ - ξ - Real.log (Real.Gamma ξ)) := by
  rw [singleLoopTrapSum_def, integral_log]
  have htrap :
      ∑ n ∈ Finset.range N, (Real.log (ξ + n) / 2 + Real.log (ξ + n + 1) / 2) =
        Real.log (Real.Gamma (ξ + N)) - Real.log (Real.Gamma ξ) +
          (Real.log (ξ + N) - Real.log ξ) / 2 := by
    have hsum := sum_range_trap (fun n ↦ Real.log (ξ + n)) N
    have hcast : ∀ n : ℕ, Real.log (ξ + ((n + 1 : ℕ) : ℝ)) = Real.log (ξ + n + 1) := by
      intro n
      rw [Nat.cast_succ, ← add_assoc]
    simp only [hcast, Nat.cast_zero, add_zero] at hsum
    rw [hsum, sum_range_log_add hξ N]
  rw [htrap]
  ring

private theorem singleLoopTrapSum_sub_limit_eq {ξ : ℝ} (hξ : 0 < ξ) (N : ℕ) :
    singleLoopTrapSum ξ N - singleLoopTrapLimit ξ =
      -(Real.log (Real.Gamma (ξ + N)) -
        (((ξ + N) - 1 / 2) * Real.log (ξ + N) - (ξ + N) + Real.log (2 * Real.pi) / 2)) := by
  have hsqrt_pos : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
  have hlim_eq :
      singleLoopTrapLimit ξ =
        Real.log (Real.Gamma ξ) - Real.log (2 * Real.pi) / 2 + ξ + (1 / 2 - ξ) * Real.log ξ := by
    rw [singleLoopTrapLimit_def, Real.log_div hsqrt_pos.ne' (Real.Gamma_pos_of_pos hξ).ne',
      Real.log_sqrt (by positivity)]
    ring
  rw [singleLoopTrapSum_eq_log_Gamma hξ N, hlim_eq]
  ring

/-- Quantitative `1 / (12 * (ξ + N))` convergence bound for `singleLoopTrapSum ξ N`. -/
theorem abs_singleLoopTrapSum_sub_limit_le {ξ : ℝ} (hξ : 0 < ξ) (N : ℕ) :
    |singleLoopTrapSum ξ N - singleLoopTrapLimit ξ| ≤ 1 / (12 * (ξ + N)) := by
  rw [singleLoopTrapSum_sub_limit_eq hξ N, abs_neg]
  exact abs_log_Gamma_sub_stirling_le (by positivity)

/-- Convergence of the single-loop logarithmic trapezoidal sum `singleLoopTrapSum ξ N` to
`singleLoopTrapLimit ξ` as `N → ∞` for `0 < ξ`. -/
theorem tendsto_singleLoopTrapSum {ξ : ℝ} (hξ : 0 < ξ) :
    Tendsto (singleLoopTrapSum ξ) atTop (nhds (singleLoopTrapLimit ξ)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hlim : Tendsto (fun N : ℕ ↦ 1 / (12 * (ξ + N))) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop
      ((tendsto_atTop_add_const_left atTop ξ tendsto_natCast_atTop_atTop).const_mul_atTop
        (by norm_num : (0 : ℝ) < 12))
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun N ↦ ?_) hlim
  rw [Real.norm_eq_abs]
  exact abs_singleLoopTrapSum_sub_limit_le hξ N

/-! ### Double-loop (figure-eight) Gamma trapezoidal sum -/

/-- Double-loop logarithmic integral minus the discrete figure-eight trapezoidal rule with step
`Δ` and inner-loop offset `θ₁`. -/
noncomputable def doubleLoopTrapSum (ξ θ₁ Δ : ℝ) (N : ℕ) : ℝ :=
  (2 / Δ) * (∫ h in (Δ * ξ)..(Δ * (ξ + N)), Real.log h) -
    ∑ n ∈ Finset.range N,
      (Real.log (Δ * (ξ + n)) / 2 + Real.log (Δ * (ξ + θ₁ + n)) +
        Real.log (Δ * (ξ + n + 1)) / 2)

/-- Definitional unfolding of `doubleLoopTrapSum`. -/
theorem doubleLoopTrapSum_def (ξ θ₁ Δ : ℝ) (N : ℕ) :
    doubleLoopTrapSum ξ θ₁ Δ N =
      (2 / Δ) * (∫ h in (Δ * ξ)..(Δ * (ξ + N)), Real.log h) -
        ∑ n ∈ Finset.range N,
          (Real.log (Δ * (ξ + n)) / 2 + Real.log (Δ * (ξ + θ₁ + n)) +
            Real.log (Δ * (ξ + n + 1)) / 2) := by
  rfl

/-- Zero-step evaluation of `doubleLoopTrapSum`. -/
@[simp, grind =]
theorem doubleLoopTrapSum_zero (ξ θ₁ Δ : ℝ) : doubleLoopTrapSum ξ θ₁ Δ 0 = 0 := by
  simp [doubleLoopTrapSum_def]

/-- Asymptotic constant in the double-loop trapezoidal remainder for `0 < ξ`, `0 < θ₁`,
`θ₁ + θ₂ = 1`. -/
noncomputable def doubleLoopTrapLimit (ξ θ₁ θ₂ : ℝ) : ℝ :=
  2 * (-1 / 2 * Real.log (2 * Real.pi / (Real.Gamma ξ * Real.Gamma (ξ + θ₁))) +
    ξ + (-ξ + 1 / 2 * θ₂) * Real.log ξ)

/-- Definitional unfolding of `doubleLoopTrapLimit`. -/
theorem doubleLoopTrapLimit_def (ξ θ₁ θ₂ : ℝ) :
    doubleLoopTrapLimit ξ θ₁ θ₂ =
      2 * (-1 / 2 * Real.log (2 * Real.pi / (Real.Gamma ξ * Real.Gamma (ξ + θ₁))) +
        ξ + (-ξ + 1 / 2 * θ₂) * Real.log ξ) := by
  rfl

/-- Scale invariance of `doubleLoopTrapSum` under positive step scaling `Δ > 0`. -/
theorem doubleLoopTrapSum_eq_unit {ξ θ₁ Δ : ℝ} (hξ : 0 < ξ) (hθ₁ : 0 < θ₁) (hΔ : 0 < Δ)
    (N : ℕ) :
    doubleLoopTrapSum ξ θ₁ Δ N = doubleLoopTrapSum ξ θ₁ 1 N := by
  rw [doubleLoopTrapSum_def, doubleLoopTrapSum_def, div_one, one_mul, one_mul]
  have hint :
      (2 / Δ) * (∫ h in (Δ * ξ)..(Δ * (ξ + N)), Real.log h) =
        2 * (N : ℝ) * Real.log Δ + 2 * (∫ u in ξ..(ξ + N), Real.log u) := by
    rw [integral_log, integral_log, Real.log_mul hΔ.ne' (by positivity),
      Real.log_mul hΔ.ne' hξ.ne']
    field_simp [hΔ.ne']
    ring
  have hsum :
      ∑ n ∈ Finset.range N,
          (Real.log (Δ * (ξ + n)) / 2 + Real.log (Δ * (ξ + θ₁ + n)) +
            Real.log (Δ * (ξ + n + 1)) / 2) =
        2 * (N : ℝ) * Real.log Δ +
          ∑ n ∈ Finset.range N,
            (Real.log (1 * (ξ + n)) / 2 + Real.log (1 * (ξ + θ₁ + n)) +
              Real.log (1 * (ξ + n + 1)) / 2) := by
    have hterm : ∀ n ∈ Finset.range N,
        Real.log (Δ * (ξ + n)) / 2 + Real.log (Δ * (ξ + θ₁ + n)) +
            Real.log (Δ * (ξ + n + 1)) / 2 =
          2 * Real.log Δ +
            (Real.log (1 * (ξ + n)) / 2 + Real.log (1 * (ξ + θ₁ + n)) +
              Real.log (1 * (ξ + n + 1)) / 2) := by
      intro n _
      rw [Real.log_mul hΔ.ne' (by positivity), Real.log_mul hΔ.ne' (by positivity),
        Real.log_mul hΔ.ne' (by positivity), one_mul, one_mul, one_mul]
      ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul]
    ring
  rw [hint, hsum]
  ring

private theorem doubleLoopTrapSum_unit_eq_log_Gamma {ξ θ₁ : ℝ} (hξ : 0 < ξ) (hθ₁ : 0 < θ₁)
    (N : ℕ) :
    doubleLoopTrapSum ξ θ₁ 1 N =
      2 * (ξ + N) * Real.log (ξ + N) - 2 * ξ * Real.log ξ - 2 * N -
        Real.log (Real.Gamma (ξ + N)) + Real.log (Real.Gamma ξ) -
        Real.log (ξ + N) / 2 + Real.log ξ / 2 -
        Real.log (Real.Gamma (ξ + θ₁ + N)) + Real.log (Real.Gamma (ξ + θ₁)) := by
  rw [doubleLoopTrapSum_def, div_one, one_mul, one_mul, integral_log]
  simp only [one_mul]
  have hsplit :
      ∑ n ∈ Finset.range N,
          (Real.log (ξ + n) / 2 + Real.log (ξ + θ₁ + n) + Real.log (ξ + n + 1) / 2) =
        (∑ n ∈ Finset.range N, (Real.log (ξ + n) / 2 + Real.log (ξ + n + 1) / 2)) +
          ∑ n ∈ Finset.range N, Real.log (ξ + θ₁ + n) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    ring
  have htrap :
      ∑ n ∈ Finset.range N, (Real.log (ξ + n) / 2 + Real.log (ξ + n + 1) / 2) =
        Real.log (Real.Gamma (ξ + N)) - Real.log (Real.Gamma ξ) +
          (Real.log (ξ + N) - Real.log ξ) / 2 := by
    have hsum := sum_range_trap (fun n ↦ Real.log (ξ + n)) N
    have hcast : ∀ n : ℕ, Real.log (ξ + ((n + 1 : ℕ) : ℝ)) = Real.log (ξ + n + 1) := by
      intro n
      rw [Nat.cast_succ, ← add_assoc]
    simp only [hcast, Nat.cast_zero, add_zero] at hsum
    rw [hsum, sum_range_log_add hξ N]
  have hshift :
      ∑ n ∈ Finset.range N, Real.log (ξ + θ₁ + n) =
        Real.log (Real.Gamma (ξ + θ₁ + N)) - Real.log (Real.Gamma (ξ + θ₁)) :=
    sum_range_log_add (by positivity) N
  rw [hsplit, htrap, hshift]
  ring

private theorem doubleLoopTrapSum_sub_limit_eq {ξ θ₁ θ₂ Δ : ℝ} (hξ : 0 < ξ) (hθ₁ : 0 < θ₁)
    (hsum : θ₁ + θ₂ = 1) (hΔ : 0 < Δ) (N : ℕ) :
    doubleLoopTrapSum ξ θ₁ Δ N -
        1 / 2 * (θ₂ - θ₁) * (Real.log (Δ * (ξ + N)) - Real.log (Δ * ξ)) -
        doubleLoopTrapLimit ξ θ₁ θ₂ =
      -(Real.log (Real.Gamma (ξ + N)) -
          (((ξ + N) - 1 / 2) * Real.log (ξ + N) - (ξ + N) + Real.log (2 * Real.pi) / 2)) -
        (Real.log (Real.Gamma (ξ + θ₁ + N)) -
          (((ξ + θ₁ + N) - 1 / 2) * Real.log (ξ + θ₁ + N) - (ξ + θ₁ + N) +
            Real.log (2 * Real.pi) / 2)) -
        ((ξ + θ₁ + N - 1 / 2) * Real.log (ξ + θ₁ + N) -
          (ξ + θ₁ + N - 1 / 2) * Real.log (ξ + N) - θ₁) := by
  have hlogΔ : Real.log (Δ * (ξ + N)) - Real.log (Δ * ξ) = Real.log (ξ + N) - Real.log ξ := by
    rw [Real.log_mul hΔ.ne' (by positivity), Real.log_mul hΔ.ne' hξ.ne']
    ring
  have hGprod : 0 < Real.Gamma ξ * Real.Gamma (ξ + θ₁) :=
    mul_pos (Real.Gamma_pos_of_pos hξ) (Real.Gamma_pos_of_pos (by positivity))
  have hlim_eq :
      doubleLoopTrapLimit ξ θ₁ θ₂ =
        -Real.log (2 * Real.pi) + Real.log (Real.Gamma ξ) + Real.log (Real.Gamma (ξ + θ₁)) +
          2 * ξ + (-2 * ξ + θ₂) * Real.log ξ := by
    rw [doubleLoopTrapLimit_def, Real.log_div (by positivity) hGprod.ne',
      Real.log_mul (Real.Gamma_pos_of_pos hξ).ne' (Real.Gamma_pos_of_pos (by positivity)).ne']
    ring
  rw [doubleLoopTrapSum_eq_unit hξ hθ₁ hΔ N, doubleLoopTrapSum_unit_eq_log_Gamma hξ hθ₁ N,
    hlogΔ, hlim_eq]
  have hθ₂ : θ₂ = 1 - θ₁ := by linarith
  rw [hθ₂]
  ring

/-- Quantitative `O(1 / N)` convergence bound for `doubleLoopTrapSum ξ θ₁ Δ N` with the
logarithmic drift term `1 / 2 * (θ₂ - θ₁) * (log (Δ * (ξ + N)) - log (Δ * ξ))` subtracted,
valid for `0 < ξ`, `0 < θ₁`, `θ₁ + θ₂ = 1`, `0 < Δ`, and `1 ≤ N`. -/
theorem abs_doubleLoopTrapSum_sub_limit_le {ξ θ₁ θ₂ Δ : ℝ} (hξ : 0 < ξ) (hθ₁ : 0 < θ₁)
    (hsum : θ₁ + θ₂ = 1) (hΔ : 0 < Δ) {N : ℕ} (hN : 1 ≤ N) :
    |doubleLoopTrapSum ξ θ₁ Δ N -
        1 / 2 * (θ₂ - θ₁) * (Real.log (Δ * (ξ + N)) - Real.log (Δ * ξ)) -
        doubleLoopTrapLimit ξ θ₁ θ₂| ≤
      (1 / 6 + θ₁ * |θ₁ - 1 / 2| + θ₁ ^ 2 + θ₁ ^ 3) / N := by
  rw [doubleLoopTrapSum_sub_limit_eq hξ hθ₁ hsum hΔ N]
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have hE1 :
      |Real.log (Real.Gamma (ξ + N)) -
          (((ξ + N) - 1 / 2) * Real.log (ξ + N) - (ξ + N) + Real.log (2 * Real.pi) / 2)| ≤
        1 / (12 * N) :=
    (abs_log_Gamma_sub_stirling_le (by positivity)).trans
      (div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith))
  have hE2 :
      |Real.log (Real.Gamma (ξ + θ₁ + N)) -
          (((ξ + θ₁ + N) - 1 / 2) * Real.log (ξ + θ₁ + N) - (ξ + θ₁ + N) +
            Real.log (2 * Real.pi) / 2)| ≤
        1 / (12 * N) :=
    (abs_log_Gamma_sub_stirling_le (by positivity)).trans
      (div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith))
  have hR := abs_log_add_sub_log_le hξ hθ₁ hN
  have htri1 :
      ∀ a b c : ℝ, |-a - b - c| ≤ |a| + |b| + |c| := by
    intro a b c
    calc |-a - b - c| = |-(a + b) + (-c)| := by ring_nf
      _ ≤ |-(a + b)| + |-c| := abs_add_le _ _
      _ = |a + b| + |c| := by rw [abs_neg, abs_neg]
      _ ≤ |a| + |b| + |c| := by gcongr; exact abs_add_le a b
  refine (htri1 _ _ _).trans ?_
  calc
    _ ≤ 1 / (12 * (N : ℝ)) + 1 / (12 * (N : ℝ)) +
          (θ₁ * |θ₁ - 1 / 2| + θ₁ ^ 2 + θ₁ ^ 3) / N :=
        add_le_add (add_le_add hE1 hE2) hR
    _ = (1 / 6 + θ₁ * |θ₁ - 1 / 2| + θ₁ ^ 2 + θ₁ ^ 3) / N := by ring

/-- Asymptotic convergence of the double-loop logarithmic trapezoidal remainder to
`doubleLoopTrapLimit ξ θ₁ θ₂` as `N → ∞` when `0 < ξ`, `0 < θ₁`, `θ₁ + θ₂ = 1`, and `0 < Δ`. -/
theorem tendsto_doubleLoopTrapSum {ξ θ₁ θ₂ Δ : ℝ} (hξ : 0 < ξ) (hθ₁ : 0 < θ₁)
    (hsum : θ₁ + θ₂ = 1) (hΔ : 0 < Δ) :
    Tendsto (fun N : ℕ ↦
      doubleLoopTrapSum ξ θ₁ Δ N -
        1 / 2 * (θ₂ - θ₁) * (Real.log (Δ * (ξ + N)) - Real.log (Δ * ξ)))
      atTop (nhds (doubleLoopTrapLimit ξ θ₁ θ₂)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hlim :
      Tendsto (fun N : ℕ ↦ (1 / 6 + θ₁ * |θ₁ - 1 / 2| + θ₁ ^ 2 + θ₁ ^ 3) / (N : ℝ))
        atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hlim
  filter_upwards [eventually_ge_atTop 1] with N hN
  rw [Real.norm_eq_abs]
  exact abs_doubleLoopTrapSum_sub_limit_le hξ hθ₁ hsum hΔ hN

/-- Exact match between the round-by-round discrete-vs-integral logarithmic difference with grid
`h_n = Δ * (ξ + n)`, `Δ = ε * Θ₃`, `θ₁ = Θ₁ / Θ₃` (`0 < ξ`, `0 < ε`, `0 < Θ₁`, `0 < Θ₃`) and
`doubleLoopTrapSum ξ θ₁ Δ N`. -/
theorem doubleLoopTrapSum_scaled {ξ ε Θ₁ Θ₃ : ℝ} (hξ : 0 < ξ) (hε : 0 < ε) (hΘ₁ : 0 < Θ₁)
    (hΘ₃ : 0 < Θ₃) (N : ℕ) :
    let Δ := ε * Θ₃
    let θ₁ := Θ₁ / Θ₃
    let h : ℕ → ℝ := fun n ↦ Δ * (ξ + n)
    ∑ n ∈ Finset.range N,
      ((2 / Δ) * (∫ u in (h n)..(h (n + 1)), Real.log u) -
        (Real.log (h n) / 2 + Real.log (h n + ε * Θ₁) + Real.log (h (n + 1)) / 2)) =
      doubleLoopTrapSum ξ θ₁ Δ N := by
  intro Δ θ₁ h
  have hΔ : 0 < Δ := mul_pos hε hΘ₃
  have hθ₁ : 0 < θ₁ := div_pos hΘ₁ hΘ₃
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum,
    intervalIntegral.sum_integral_adjacent_intervals
      (fun _ _ ↦ intervalIntegral.intervalIntegrable_log'),
    doubleLoopTrapSum_eq_unit hξ hθ₁ hΔ N, doubleLoopTrapSum_def, div_one, one_mul, one_mul]
  have h0 : h 0 = Δ * ξ := by simp [h]
  have hN : h N = Δ * (ξ + N) := by simp [h]
  have hint :
      (2 / Δ) * (∫ u in (h 0)..(h N), Real.log u) =
        2 * (N : ℝ) * Real.log Δ + 2 * (∫ u in ξ..(ξ + N), Real.log u) := by
    rw [h0, hN, integral_log, integral_log, Real.log_mul hΔ.ne' (by positivity),
      Real.log_mul hΔ.ne' hξ.ne']
    field_simp [hΔ.ne']
    ring
  have hsum :
      ∑ n ∈ Finset.range N,
          (Real.log (h n) / 2 + Real.log (h n + ε * Θ₁) + Real.log (h (n + 1)) / 2) =
        2 * (N : ℝ) * Real.log Δ +
          ∑ n ∈ Finset.range N,
            (Real.log (1 * (ξ + n)) / 2 + Real.log (1 * (ξ + θ₁ + n)) +
              Real.log (1 * (ξ + n + 1)) / 2) := by
    have hterm : ∀ n ∈ Finset.range N,
        Real.log (h n) / 2 + Real.log (h n + ε * Θ₁) + Real.log (h (n + 1)) / 2 =
          2 * Real.log Δ +
            (Real.log (1 * (ξ + n)) / 2 + Real.log (1 * (ξ + θ₁ + n)) +
              Real.log (1 * (ξ + n + 1)) / 2) := by
      intro n _
      have hn1 : h (n + 1) = Δ * (ξ + n + 1) := by simp only [h, Nat.cast_succ]; ring
      have hmid : h n + ε * Θ₁ = Δ * (ξ + θ₁ + n) := by
        simp only [h, Δ, θ₁]; field_simp [hΘ₃.ne']; ring
      rw [show h n = Δ * (ξ + n) from rfl, hn1, hmid,
        Real.log_mul hΔ.ne' (by positivity), Real.log_mul hΔ.ne' (by positivity),
        Real.log_mul hΔ.ne' (by positivity), one_mul, one_mul, one_mul]
      ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul]
    ring
  rw [hint, hsum]
  ring

/-- Asymptotic convergence of the scaled round-by-round double-loop difference with
`Δ = ε * Θ₃`, `θ₁ = Θ₁ / Θ₃`, `θ₂ = Θ₂ / Θ₃`, `Θ₁ + Θ₂ = Θ₃`, and `h_n = Δ * (ξ + n)`. -/
theorem tendsto_doubleLoopTrapSum_scaled {ξ ε Θ₁ Θ₂ Θ₃ : ℝ} (hξ : 0 < ξ) (hε : 0 < ε)
    (hΘ₁ : 0 < Θ₁) (hΘ₂ : 0 < Θ₂) (hΘsum : Θ₁ + Θ₂ = Θ₃) :
    let Δ := ε * Θ₃
    let θ₁ := Θ₁ / Θ₃
    let θ₂ := Θ₂ / Θ₃
    let h : ℕ → ℝ := fun n ↦ Δ * (ξ + n)
    Tendsto (fun N : ℕ ↦
      (∑ n ∈ Finset.range N,
        ((2 / Δ) * (∫ u in (h n)..(h (n + 1)), Real.log u) -
          (Real.log (h n) / 2 + Real.log (h n + ε * Θ₁) + Real.log (h (n + 1)) / 2))) -
        1 / 2 * (θ₂ - θ₁) * (Real.log (h N) - Real.log (h 0)))
      atTop (nhds (doubleLoopTrapLimit ξ θ₁ θ₂)) := by
  intro Δ θ₁ θ₂ h
  have hΘ₃ : 0 < Θ₃ := by linarith
  have hΔ : 0 < Δ := mul_pos hε hΘ₃
  have hθ₁ : 0 < θ₁ := div_pos hΘ₁ hΘ₃
  have hθsum : θ₁ + θ₂ = 1 := by
    simp only [θ₁, θ₂, ← add_div, hΘsum, div_self hΘ₃.ne']
  have hlim := tendsto_doubleLoopTrapSum hξ hθ₁ hθsum hΔ
  refine hlim.congr fun N ↦ ?_
  have h0 : h 0 = Δ * ξ := by simp [h]
  have hN : h N = Δ * (ξ + N) := by simp [h]
  rw [doubleLoopTrapSum_scaled hξ hε hΘ₁ hΘ₃ N, h0, hN]

end Papers.arxiv_2306_05765
