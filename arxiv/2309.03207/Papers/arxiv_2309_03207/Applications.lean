module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oleg Yaremko, Andrey Yachmenev, "Fractional
   integration and differentiation", arXiv:2309.03207 (v1), https://arxiv.org/abs/2309.03207.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_03207.Defs
public import Papers.arxiv_2309_03207.FractionalSeries
public import Papers.arxiv_2309_03207.SeriesIntegration

import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Applications, Integer-Order Consistency, and Worked Examples for `arXiv:2309.03207`

Formalizes Section 6 of Yaremko and Yachmenev (`arXiv:2309.03207v1`):

1. Truncation convergence of the fractional-derivative series `fractDiffTrunc` (`FractDiff`) for
   real-analytic functions and exact finite evaluation when derivatives above order `n` vanish.
2. Integer-order consistency of the left- and right-sided Grünwald–Letnikov finite-difference
   operators `\eqref{1.3}`–`\eqref{1.4}` for `C^m` functions
   (`hasGrunwaldLetnikovLeftDeriv_natCast` and `hasGrunwaldLetnikovRightDeriv_natCast`).
3. Example 4: exact evaluation of `D^{1/3}(x^2) = (2 / Γ(8/3)) x^{5/3}` and exact reproduction by
   the 3-term truncation `fractDiffTrunc 2 (1 / 3)`.
4. Pointwise fractional linear differential equations `\eqref{1.18}`, their `n`-term truncations
   `\eqref{1.19}`, and asymptotic consistency along analytic solutions.
5. Example 5: exact half-integral, half-derivative, series identity, and fractional differential
   equation for `Real.log` on `(0, ∞)`, together with the exact 2-parameter Euler–Cauchy general
   solution of the 3-term truncated equation.

## Main declarations

- `Papers.«arxiv-2309.03207».tendsto_fractDiffTrunc`,
  `Papers.«arxiv-2309.03207».fractDiffTrunc_eq_of_iteratedDeriv_eq_zero`: truncation convergence
  and polynomial exactness for `fractDiffTrunc`.
- `Papers.«arxiv-2309.03207».grunwaldLetnikovTerm_natCast_eq_zero`,
  `Papers.«arxiv-2309.03207».grunwaldLetnikovTerm_natCast_eq`,
  `Papers.«arxiv-2309.03207».grunwaldLetnikovLeftApprox_natCast_eq`,
  `Papers.«arxiv-2309.03207».hasGrunwaldLetnikovLeftDeriv_natCast`,
  `Papers.«arxiv-2309.03207».hasGrunwaldLetnikovRightDeriv_natCast`: integer-order consistency of
  Grünwald–Letnikov finite differences.
- `Papers.«arxiv-2309.03207».riemannLiouvilleDerivOrder_one_third_sq`,
  `Papers.«arxiv-2309.03207».rlDerivPiecewise_one_third_sq`,
  `Papers.«arxiv-2309.03207».fractDiffTrunc_two_one_third_sq`: Example 4.
- `Papers.«arxiv-2309.03207».fractionalLinearDE`,
  `Papers.«arxiv-2309.03207».fractDiffTruncDE`,
  `Papers.«arxiv-2309.03207».tendsto_fractDiffTruncDE_of_solution`:
  equations `\eqref{1.18}`–`\eqref{1.19}`.
- `Papers.«arxiv-2309.03207».riemannLiouvilleIntegral_half_log`,
  `Papers.«arxiv-2309.03207».riemannLiouvilleDeriv_half_log`,
  `Papers.«arxiv-2309.03207».rlDerivPiecewise_half_log`,
  `Papers.«arxiv-2309.03207».hasSum_rlDerivSeriesTerm_half_log`,
  `Papers.«arxiv-2309.03207».realLog_solves_example5_exact`,
  `Papers.«arxiv-2309.03207».example5_general_solution_solves_truncDE`: Example 5.

## Source correspondence

* `main.tex` (`arXiv:2309.03207v1`, Section 6):
  - `FractDiff` truncation: `tendsto_fractDiffTrunc`,
    `fractDiffTrunc_eq_of_iteratedDeriv_eq_zero`.
  - `\eqref{1.3}`–`\eqref{1.4}` integer consistency: `grunwaldLetnikovTerm_natCast_eq`,
    `grunwaldLetnikovLeftApprox_natCast_eq`, `hasGrunwaldLetnikovLeftDeriv_natCast`,
    `hasGrunwaldLetnikovRightDeriv_natCast`.
  - Example 4 (Table 1): `riemannLiouvilleDerivOrder_one_third_sq`,
    `rlDerivPiecewise_one_third_sq`, `fractDiffTrunc_two_one_third_sq`.
  - `\eqref{1.18}`–`\eqref{1.19}`: `fractionalLinearDE`, `fractDiffTruncDE`,
    `tendsto_fractDiffTruncDE_of_solution`.
  - Example 5: `riemannLiouvilleIntegral_half_log`, `riemannLiouvilleDeriv_half_log`,
    `rlDerivPiecewise_half_log`, `hasSum_rlDerivSeriesTerm_half_log`,
    `realLog_solves_example5_exact`, `example5IndicialPoly`, `example5Root₁`, `example5Root₂`,
    `example5_general_solution_solves_truncDE`.
-/

public section

open Filter MeasureTheory Set
open scoped ContDiff ENNReal Nat Topology

namespace Papers.arxiv_2309_03207

/-! ### Truncation Convergence of the Fractional Derivative Series -/

section Truncation

/-- Convergence of the `n`-term truncated fractional-derivative series `fractDiffTrunc n α f x`
to `rlDerivPiecewise α 0 f x` as `n → ∞` for real-analytic `f` on a ball around `x > 0` of
radius `r > ‖x‖ₑ`. -/
theorem tendsto_fractDiffTrunc {f : ℝ → ℝ} {p : FormalMultilinearSeries ℝ ℝ ℝ}
    {α x : ℝ} {r : ℝ≥0∞} (hx : 0 < x)
    (hf : HasFPowerSeriesOnBall f p x r) (hxr : ‖x‖ₑ < r) :
    Tendsto (fun n : ℕ ↦ fractDiffTrunc n α f x) atTop (𝓝 (rlDerivPiecewise α 0 f x)) := by
  simp_rw [fractDiffTrunc_def]
  exact (hasSum_rlDerivSeriesTerm hx hf hxr).tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)

/-- Exact finite evaluation without truncation error when all derivatives of order `> n` vanish
at `x` (for example, polynomials of degree at most `n`). -/
theorem fractDiffTrunc_eq_of_iteratedDeriv_eq_zero {n : ℕ} {α : ℝ} {f : ℝ → ℝ} {x : ℝ}
    (hf : ∀ k : ℕ, n < k → iteratedDeriv k f x = 0) :
    fractDiffTrunc n α f x = ∑' k : ℕ, rlDerivSeriesTerm α f x k := by
  rw [fractDiffTrunc_def]
  refine (tsum_eq_sum fun k hk ↦ ?_).symm
  rw [Finset.mem_range, not_lt] at hk
  rw [rlDerivSeriesTerm_def, hf k (Nat.lt_of_succ_le hk), mul_zero]

/-- Exact equality `fractDiffTrunc n α f x = rlDerivPiecewise α 0 f x` for real-analytic `f` at
`x > 0` whose derivatives of order `> n` vanish at `x`. -/
theorem fractDiffTrunc_eq_rlDerivPiecewise_of_iteratedDeriv_eq_zero
    {n : ℕ} {f : ℝ → ℝ} {p : FormalMultilinearSeries ℝ ℝ ℝ}
    {α x : ℝ} {r : ℝ≥0∞} (hx : 0 < x)
    (hf : HasFPowerSeriesOnBall f p x r) (hxr : ‖x‖ₑ < r)
    (hvan : ∀ k : ℕ, n < k → iteratedDeriv k f x = 0) :
    fractDiffTrunc n α f x = rlDerivPiecewise α 0 f x := by
  rw [fractDiffTrunc_eq_of_iteratedDeriv_eq_zero hvan,
    (hasSum_rlDerivSeriesTerm hx hf hxr).tsum_eq]

end Truncation

/-! ### Grünwald–Letnikov Integer-Order Consistency -/

section GrunwaldLetnikovNat

/-- For a natural number order `m : ℕ` and `m < k`, the `k`-th Grünwald–Letnikov term vanishes
because `Γ(m - k + 1) = 0` at non-positive integers. -/
theorem grunwaldLetnikovTerm_natCast_eq_zero {m k : ℕ} (hmk : m < k)
    (f : ℝ → ℝ) (x s : ℝ) :
    grunwaldLetnikovTerm (m : ℝ) f x s k = 0 := by
  rw [grunwaldLetnikovTerm_def]
  have hsub : (m : ℝ) - (k : ℝ) + 1 = -(((k - m - 1 : ℕ) : ℝ)) := by
    have : m + 1 ≤ k := hmk
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]
    ring
  rw [hsub, Real.Gamma_neg_nat_eq_zero, mul_zero, div_zero]

/-- For a natural number order `m : ℕ` and `k ≤ m`, the `k`-th Grünwald–Letnikov term reduces
to the standard binomial difference term `(-1)^k * (m.choose k) * f(x + k * s)`. -/
theorem grunwaldLetnikovTerm_natCast_eq {m k : ℕ} (hkm : k ≤ m)
    (f : ℝ → ℝ) (x s : ℝ) :
    grunwaldLetnikovTerm (m : ℝ) f x s k =
      (-1 : ℝ) ^ k * (m.choose k : ℝ) * f (x + (k : ℝ) * s) := by
  rw [grunwaldLetnikovTerm_def]
  have hsub : (m : ℝ) - (k : ℝ) + 1 = ((m - k : ℕ) : ℝ) + 1 := by
    rw [Nat.cast_sub hkm]
  rw [hsub, Real.Gamma_nat_eq_factorial, Real.Gamma_nat_eq_factorial, Real.Gamma_nat_eq_factorial]
  have hchoose : (m.factorial : ℝ) =
      (m.choose k : ℝ) * (k.factorial : ℝ) * ((m - k).factorial : ℝ) := by
    exact_mod_cast (Nat.choose_mul_factorial_mul_factorial hkm).symm
  have hk_ne : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hmk_ne : ((m - k).factorial : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (m - k))
  rw [hchoose]
  field_simp [hk_ne, hmk_ne]

/-- Truncated binomial finite-difference form of `grunwaldLetnikovLeftApprox (m : ℝ)` whenever
`m ≤ Nat.floor ((x - a) / h)`. -/
theorem grunwaldLetnikovLeftApprox_natCast_eq {m : ℕ} {a x h : ℝ}
    (hm : m ≤ Nat.floor ((x - a) / h)) (f : ℝ → ℝ) :
    grunwaldLetnikovLeftApprox (m : ℝ) a f x h =
      h ^ (-(m : ℝ)) * ∑ k ∈ Finset.range (m + 1),
        (-1 : ℝ) ^ k * (m.choose k : ℝ) * f (x - (k : ℝ) * h) := by
  rw [grunwaldLetnikovLeftApprox_def]
  congr 1
  have hsub : Finset.range (m + 1) ⊆ Finset.range (Nat.floor ((x - a) / h) + 1) :=
    Finset.range_mono (Nat.add_le_add_right hm 1)
  rw [← Finset.sum_subset hsub]
  · refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [grunwaldLetnikovTerm_natCast_eq (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))]
    ring_nf
  · intro k _ hknot
    rw [Finset.mem_range, not_lt] at hknot
    exact grunwaldLetnikovTerm_natCast_eq_zero (Nat.lt_of_succ_le hknot) f x (-h)

/-- Step-size specialization of `grunwaldLetnikovLeftApprox_natCast_eq` for `0 < h` and
`(m : ℝ) * h ≤ x - a`. -/
theorem grunwaldLetnikovLeftApprox_natCast_eq_of_le {m : ℕ} {a x h : ℝ}
    (hh : 0 < h) (hmh : (m : ℝ) * h ≤ x - a) (f : ℝ → ℝ) :
    grunwaldLetnikovLeftApprox (m : ℝ) a f x h =
      h ^ (-(m : ℝ)) * ∑ k ∈ Finset.range (m + 1),
        (-1 : ℝ) ^ k * (m.choose k : ℝ) * f (x - (k : ℝ) * h) :=
  grunwaldLetnikovLeftApprox_natCast_eq (Nat.le_floor ((le_div_iff₀ hh).mpr hmh)) f

/-- Truncated binomial finite-difference form of `grunwaldLetnikovRightApprox (m : ℝ)` whenever
`m ≤ Nat.floor ((b - x) / h)`. -/
theorem grunwaldLetnikovRightApprox_natCast_eq {m : ℕ} {b x h : ℝ}
    (hm : m ≤ Nat.floor ((b - x) / h)) (f : ℝ → ℝ) :
    grunwaldLetnikovRightApprox (m : ℝ) b f x h =
      h ^ (-(m : ℝ)) * ∑ k ∈ Finset.range (m + 1),
        (-1 : ℝ) ^ k * (m.choose k : ℝ) * f (x + (k : ℝ) * h) := by
  rw [grunwaldLetnikovRightApprox_def]
  congr 1
  have hsub : Finset.range (m + 1) ⊆ Finset.range (Nat.floor ((b - x) / h) + 1) :=
    Finset.range_mono (Nat.add_le_add_right hm 1)
  rw [← Finset.sum_subset hsub]
  · refine Finset.sum_congr rfl fun k hk ↦ ?_
    exact grunwaldLetnikovTerm_natCast_eq (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)) f x h
  · intro k _ hknot
    rw [Finset.mem_range, not_lt] at hknot
    exact grunwaldLetnikovTerm_natCast_eq_zero (Nat.lt_of_succ_le hknot) f x h

/-- Step-size specialization of `grunwaldLetnikovRightApprox_natCast_eq` for `0 < h` and
`(m : ℝ) * h ≤ b - x`. -/
theorem grunwaldLetnikovRightApprox_natCast_eq_of_le {m : ℕ} {b x h : ℝ}
    (hh : 0 < h) (hmh : (m : ℝ) * h ≤ b - x) (f : ℝ → ℝ) :
    grunwaldLetnikovRightApprox (m : ℝ) b f x h =
      h ^ (-(m : ℝ)) * ∑ k ∈ Finset.range (m + 1),
        (-1 : ℝ) ^ k * (m.choose k : ℝ) * f (x + (k : ℝ) * h) :=
  grunwaldLetnikovRightApprox_natCast_eq (Nat.le_floor ((le_div_iff₀ hh).mpr hmh)) f

private lemma iteratedDeriv_exp_const_mul (j : ℕ) (c t : ℝ) :
    iteratedDeriv j (fun u : ℝ ↦ Real.exp (c * u)) t = c ^ j * Real.exp (c * t) := by
  induction j generalizing t with
  | zero => simp
  | succ j ih =>
    rw [iteratedDeriv_succ']
    have hev : deriv (fun u : ℝ ↦ Real.exp (c * u)) = fun u ↦ c * Real.exp (c * u) := by
      ext u
      exact ((Real.hasDerivAt_exp (c * u)).comp u
        ((hasDerivAt_id' u).const_mul c)).congr_deriv (by ring) |>.deriv
    rw [hev, iteratedDeriv_const_mul_field, ih, pow_succ]
    ring

private lemma iteratedDeriv_one_sub_exp_pow_zero :
    ∀ {m j : ℕ}, j ≤ m →
      iteratedDeriv j (fun t : ℝ ↦ (1 - Real.exp t) ^ m) 0 =
        if j = m then (-1 : ℝ) ^ m * (m.factorial : ℝ) else 0
  | 0, 0, _ => by simp
  | 0, j + 1, hjm => by omega
  | m + 1, 0, _ => by simp
  | m + 1, j + 1, hjm => by
    have hfun : (fun t : ℝ ↦ (1 - Real.exp t) ^ (m + 1)) =
        (fun t : ℝ ↦ 1 - Real.exp t) * (fun t : ℝ ↦ (1 - Real.exp t) ^ m) := by
      ext t
      simp [pow_succ']
    have hcd1 : ContDiffAt ℝ (j + 1) (fun t : ℝ ↦ 1 - Real.exp t) 0 :=
      (contDiff_const.sub Real.contDiff_exp).contDiffAt
    have hcd2 : ContDiffAt ℝ (j + 1) (fun t : ℝ ↦ (1 - Real.exp t) ^ m) 0 :=
      ((contDiff_const.sub Real.contDiff_exp).pow m).contDiffAt
    rw [hfun, iteratedDeriv_mul hcd1 hcd2]
    dsimp only
    have h0 : iteratedDeriv 0 (fun t : ℝ ↦ 1 - Real.exp t) 0 = 0 := by simp
    have h1 : iteratedDeriv 1 (fun t : ℝ ↦ 1 - Real.exp t) 0 = -1 := by
      rw [iteratedDeriv_one]
      have hd : HasDerivAt (fun t : ℝ ↦ 1 - Real.exp t) (-Real.exp 0) 0 :=
        ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub (Real.hasDerivAt_exp 0)).congr_deriv (by ring)
      rw [hd.deriv, Real.exp_zero]
    rw [Finset.sum_range_succ', h0, mul_zero, zero_mul, add_zero,
      Finset.sum_range_succ', Nat.choose_one_right, h1, show j + 1 - (0 + 1) = j by omega]
    have hrest : ∑ i ∈ Finset.range j,
        ((j + 1).choose (i + 2) : ℝ) * iteratedDeriv (i + 2) (fun t : ℝ ↦ 1 - Real.exp t) 0 *
          iteratedDeriv (j + 1 - (i + 2)) (fun t : ℝ ↦ (1 - Real.exp t) ^ m) 0 = 0 := by
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      have hi_lt : i < j := Finset.mem_range.mp hi
      have hsub_lt : j + 1 - (i + 2) < m := by omega
      rw [iteratedDeriv_one_sub_exp_pow_zero hsub_lt.le,
        ite_eq_right_iff.mpr fun h ↦ absurd h hsub_lt.ne, mul_zero]
    rw [hrest, zero_add, iteratedDeriv_one_sub_exp_pow_zero (Nat.le_of_succ_le_succ hjm)]
    split_ifs with hjm_eq hjm1_eq
    · subst hjm_eq
      rw [Nat.factorial_succ, pow_succ]
      push_cast
      ring
    · omega
    · omega
    · simp

/-- Standard finite-difference identity: for `j ≤ m`,
`∑_{k=0}^m (-1)^k \binom{m}{k} k^j = δ_{j, m} (-1)^m m!`. -/
theorem sum_neg_one_pow_choose_mul_pow {m j : ℕ} (hjm : j ≤ m) :
    ∑ k ∈ Finset.range (m + 1), (-1 : ℝ) ^ k * (m.choose k : ℝ) * (k : ℝ) ^ j =
      if j = m then (-1 : ℝ) ^ m * (m.factorial : ℝ) else 0 := by
  have hbin : (fun t : ℝ ↦ (1 - Real.exp t) ^ m) =
      fun t : ℝ ↦ ∑ k ∈ Finset.range (m + 1),
        ((-1 : ℝ) ^ k * (m.choose k : ℝ)) * Real.exp ((k : ℝ) * t) := by
    ext t
    rw [sub_eq_add_neg, add_pow, ← Finset.sum_range_reflect]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hidx : m + 1 - 1 - k = m - k := by omega
    rw [hidx, Nat.sub_sub_self hkm, Nat.choose_symm hkm, one_pow, one_mul, neg_pow,
      ← Real.exp_nat_mul]
    ring
  have hder : iteratedDeriv j (fun t : ℝ ↦ (1 - Real.exp t) ^ m) 0 =
      ∑ k ∈ Finset.range (m + 1), (-1 : ℝ) ^ k * (m.choose k : ℝ) * (k : ℝ) ^ j := by
    rw [hbin]
    have hcd : ∀ k ∈ Finset.range (m + 1),
        ContDiffAt ℝ j
          (fun t : ℝ ↦ ((-1 : ℝ) ^ k * (m.choose k : ℝ)) * Real.exp ((k : ℝ) * t)) 0 :=
      fun k _ ↦ ((contDiff_const.mul
        (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id :
          ContDiff ℝ ∞ fun t : ℝ ↦ (k : ℝ) * t))).of_le
        (WithTop.coe_le_coe.mpr le_top)).contDiffAt
    rw [iteratedDeriv_fun_sum hcd]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [iteratedDeriv_const_mul_field, iteratedDeriv_exp_const_mul, mul_zero, Real.exp_zero,
      mul_one, mul_assoc]
  rw [← hder, iteratedDeriv_one_sub_exp_pow_zero hjm]

private lemma tendsto_signed_binomial_diff_natCast {m : ℕ} {f : ℝ → ℝ} {x : ℝ} (σ : ℝ)
    (hf : ContDiffAt ℝ m f x) :
    Tendsto (fun h : ℝ ↦ h ^ (-(m : ℝ)) * ∑ k ∈ Finset.range (m + 1),
      (-1 : ℝ) ^ k * (m.choose k : ℝ) * f (x + (k : ℝ) * (σ * h)))
      (𝓝[>] 0) (𝓝 ((-σ) ^ m * iteratedDeriv m f x)) := by
  obtain ⟨u, hu_mem, hu_cd⟩ := hf.contDiffOn le_rfl (fun h ↦ by simp at h)
  obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.mem_nhds_iff.mp hu_mem
  let s : Set ℝ := Ioo (x - δ) (x + δ)
  have hs_sub : s ⊆ u := fun y hy ↦ hδ_sub (by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    exact ⟨by linarith [hy.1], by linarith [hy.2]⟩)
  have hs_cd : ContDiffOn ℝ m f s := hu_cd.mono hs_sub
  have hs_conv : Convex ℝ s := convex_Ioo (x - δ) (x + δ)
  have hxs : x ∈ s := ⟨by linarith, by linarith⟩
  have hs_nhds : s ∈ 𝓝 x := Ioo_mem_nhds (by linarith) (by linarith)
  let R : ℝ → ℝ := fun y ↦ (f y - taylorWithinEval f m s x y) / (y - x) ^ m
  have hR_tendsto : Tendsto R (𝓝 x) (𝓝 0) := by
    have ht := Real.taylor_tendsto hs_conv hxs hs_cd
    rwa [nhdsWithin_eq_nhds.mpr hs_nhds] at ht
  have hf_exp : ∀ (k : ℕ) (h : ℝ),
      f (x + (k : ℝ) * (σ * h)) =
        (∑ j ∈ Finset.range (m + 1),
          ((j.factorial : ℝ)⁻¹ * ((k : ℝ) * (σ * h)) ^ j) * iteratedDeriv j f x) +
          R (x + (k : ℝ) * (σ * h)) * ((k : ℝ) * (σ * h)) ^ m := by
    intro k h
    have htay : taylorWithinEval f m s x (x + (k : ℝ) * (σ * h)) =
        ∑ j ∈ Finset.range (m + 1),
          ((j.factorial : ℝ)⁻¹ * ((k : ℝ) * (σ * h)) ^ j) * iteratedDeriv j f x := by
      rw [taylor_within_apply]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [add_sub_cancel_left, smul_eq_mul,
        iteratedDerivWithin_of_isOpen (isOpen_Ioo) hxs]
    by_cases hstep : (k : ℝ) * (σ * h) = 0
    · have hpt : x + (k : ℝ) * (σ * h) = x := by rw [hstep, add_zero]
      rw [← htay, hpt, taylorWithinEval_self]
      rcases eq_or_ne m 0 with rfl | hm0
      · simp [R]
      · rw [hstep, zero_pow hm0, mul_zero, add_zero]
    · dsimp only [R]
      rw [add_sub_cancel_left, div_mul_cancel₀ _ (pow_ne_zero m hstep), ← htay, add_sub_cancel]
  have hev : (fun h : ℝ ↦ h ^ (-(m : ℝ)) * ∑ k ∈ Finset.range (m + 1),
        (-1 : ℝ) ^ k * (m.choose k : ℝ) * f (x + (k : ℝ) * (σ * h))) =ᶠ[𝓝[>] 0]
      fun h : ℝ ↦ (-σ) ^ m * iteratedDeriv m f x +
        ∑ k ∈ Finset.range (m + 1),
          (-1 : ℝ) ^ k * (m.choose k : ℝ) * ((k : ℝ) * σ) ^ m *
            R (x + (k : ℝ) * (σ * h)) := by
    filter_upwards [self_mem_nhdsWithin] with h hh
    have hh_pos : 0 < h := hh
    have hh_pow_ne : h ^ m ≠ 0 := pow_ne_zero m hh_pos.ne'
    have hrpow : h ^ (-(m : ℝ)) = (h ^ m)⁻¹ := by
      rw [Real.rpow_neg hh_pos.le, Real.rpow_natCast]
    simp_rw [hf_exp, mul_add, Finset.sum_add_distrib]
    have hmain : (h ^ m)⁻¹ * ∑ k ∈ Finset.range (m + 1),
        (-1 : ℝ) ^ k * (m.choose k : ℝ) *
          (∑ j ∈ Finset.range (m + 1),
            ((j.factorial : ℝ)⁻¹ * ((k : ℝ) * (σ * h)) ^ j) * iteratedDeriv j f x) =
        (-σ) ^ m * iteratedDeriv m f x := by
      have hswap : (∑ k ∈ Finset.range (m + 1),
          (-1 : ℝ) ^ k * (m.choose k : ℝ) *
            (∑ j ∈ Finset.range (m + 1),
              ((j.factorial : ℝ)⁻¹ * ((k : ℝ) * (σ * h)) ^ j) * iteratedDeriv j f x)) =
          ∑ j ∈ Finset.range (m + 1),
            (((j.factorial : ℝ)⁻¹ * (σ * h) ^ j * iteratedDeriv j f x) *
              ∑ k ∈ Finset.range (m + 1),
                (-1 : ℝ) ^ k * (m.choose k : ℝ) * (k : ℝ) ^ j) := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
        rw [mul_pow]
        ring
      rw [hswap, Finset.sum_eq_single m]
      · rw [sum_neg_one_pow_choose_mul_pow le_rfl, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
        have hm_fact_ne : (m.factorial : ℝ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
        rw [mul_pow, show (-σ) ^ m = (-1 : ℝ) ^ m * σ ^ m by
          rw [show -σ = (-1 : ℝ) * σ by ring, mul_pow]]
        field_simp [hh_pow_ne, hm_fact_ne]
      · intro j hj hjm_ne
        have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        rw [sum_neg_one_pow_choose_mul_pow hjm,
          ite_eq_right_iff.mpr fun h ↦ absurd h hjm_ne, mul_zero]
      · intro hm_not
        exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self m)) hm_not
    have hrem : (h ^ m)⁻¹ * ∑ k ∈ Finset.range (m + 1),
        (-1 : ℝ) ^ k * (m.choose k : ℝ) *
          (R (x + (k : ℝ) * (σ * h)) * ((k : ℝ) * (σ * h)) ^ m) =
        ∑ k ∈ Finset.range (m + 1),
          (-1 : ℝ) ^ k * (m.choose k : ℝ) * ((k : ℝ) * σ) ^ m *
            R (x + (k : ℝ) * (σ * h)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [show (k : ℝ) * (σ * h) = ((k : ℝ) * σ) * h by ring, mul_pow]
      field_simp [hh_pow_ne]
    rw [hrpow, mul_add, hmain, hrem]
  refine (Tendsto.congr' hev.symm ?_)
  have hterm_zero : ∀ k : ℕ, Tendsto (fun h : ℝ ↦
      (-1 : ℝ) ^ k * (m.choose k : ℝ) * ((k : ℝ) * σ) ^ m *
        R (x + (k : ℝ) * (σ * h))) (𝓝[>] 0) (𝓝 0) := fun k ↦ by
    have harg : Tendsto (fun h : ℝ ↦ x + (k : ℝ) * (σ * h)) (𝓝[>] 0) (𝓝 x) := by
      have hcont : Continuous (fun h : ℝ ↦ x + (k : ℝ) * (σ * h)) := by fun_prop
      simpa using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
    simpa using tendsto_const_nhds.mul (hR_tendsto.comp harg)
  have hrem_zero : ∀ N : ℕ, Tendsto (fun h : ℝ ↦ ∑ k ∈ Finset.range N,
      (-1 : ℝ) ^ k * (m.choose k : ℝ) * ((k : ℝ) * σ) ^ m *
        R (x + (k : ℝ) * (σ * h))) (𝓝[>] 0) (𝓝 0) := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      simp_rw [Finset.sum_range_succ]
      simpa using ih.add (hterm_zero N)
  simpa using tendsto_const_nhds.add (hrem_zero (m + 1))

/-- **Left-sided Grünwald–Letnikov integer-order consistency (`\eqref{1.3}`)**:
for every `m : ℕ`, `a < x`, and `f` of class `C^m` at `x`, the left-sided Grünwald–Letnikov
fractional derivative of order `(m : ℝ)` equals `iteratedDeriv m f x`. -/
theorem hasGrunwaldLetnikovLeftDeriv_natCast {m : ℕ} {a x : ℝ} (hax : a < x)
    {f : ℝ → ℝ} (hf : ContDiffAt ℝ m f x) :
    HasGrunwaldLetnikovLeftDeriv (m : ℝ) a f x (iteratedDeriv m f x) := by
  rw [hasGrunwaldLetnikovLeftDeriv_iff]
  have hlim := tendsto_signed_binomial_diff_natCast (m := m) (f := f) (x := x) (-1) hf
  simp only [neg_neg, one_pow, one_mul, neg_one_mul] at hlim
  refine hlim.congr' ?_
  have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hev_lt : ∀ᶠ h : ℝ in 𝓝[>] 0, h < (x - a) / ((m : ℝ) + 1) :=
    nhdsWithin_le_nhds (Iio_mem_nhds (div_pos (sub_pos.mpr hax) hm1_pos))
  filter_upwards [self_mem_nhdsWithin, hev_lt] with h hh hh_lt
  have hh_pos : 0 < h := hh
  have hmh : (m : ℝ) * h ≤ x - a := by
    have h1 : h * ((m : ℝ) + 1) < x - a := (lt_div_iff₀ hm1_pos).mp hh_lt
    nlinarith
  rw [grunwaldLetnikovLeftApprox_natCast_eq_of_le hh_pos hmh]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  ring_nf

/-- **Right-sided Grünwald–Letnikov integer-order consistency (`\eqref{1.4}`)**:
for every `m : ℕ`, `x < b`, and `f` of class `C^m` at `x`, the right-sided Grünwald–Letnikov
fractional derivative of order `(m : ℝ)` equals `(-1)^m * iteratedDeriv m f x`. -/
theorem hasGrunwaldLetnikovRightDeriv_natCast {m : ℕ} {b x : ℝ} (hxb : x < b)
    {f : ℝ → ℝ} (hf : ContDiffAt ℝ m f x) :
    HasGrunwaldLetnikovRightDeriv (m : ℝ) b f x ((-1 : ℝ) ^ m * iteratedDeriv m f x) := by
  rw [hasGrunwaldLetnikovRightDeriv_iff]
  have hlim := tendsto_signed_binomial_diff_natCast (m := m) (f := f) (x := x) 1 hf
  simp only [one_mul] at hlim
  refine hlim.congr' ?_
  have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hev_lt : ∀ᶠ h : ℝ in 𝓝[>] 0, h < (b - x) / ((m : ℝ) + 1) :=
    nhdsWithin_le_nhds (Iio_mem_nhds (div_pos (sub_pos.mpr hxb) hm1_pos))
  filter_upwards [self_mem_nhdsWithin, hev_lt] with h hh hh_lt
  have hh_pos : 0 < h := hh
  have hmh : (m : ℝ) * h ≤ b - x := by
    have h1 : h * ((m : ℝ) + 1) < b - x := (lt_div_iff₀ hm1_pos).mp hh_lt
    nlinarith
  exact (grunwaldLetnikovRightApprox_natCast_eq_of_le hh_pos hmh f).symm

end GrunwaldLetnikovNat

/-! ### Example 4: Fractional Derivative of `x ^ 2` of Order `1 / 3` -/

section Example4

private lemma ring_choose_succ (a : ℝ) (n : ℕ) :
    Ring.choose a (n + 1) = Ring.choose a n * (a - (n : ℝ)) / ((n + 1 : ℕ) : ℝ) := by
  have hn_ne : ((n + 1).factorial : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n + 1))
  apply mul_left_cancel₀ hn_ne
  rw [← fallingFactorial_eq_factorial_mul_choose, fallingFactorial_succ,
    fallingFactorial_eq_factorial_mul_choose]
  have hfact : ((n + 1).factorial : ℝ) = ((n + 1 : ℕ) : ℝ) * (n.factorial : ℝ) := by
    rw [Nat.factorial_succ]
    push_cast
    ring
  have hn1_ne : ((n + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
  rw [hfact]
  field_simp [hn1_ne]

/-- **Example 4 (exact value)**: for `0 < x`,
`riemannLiouvilleDerivOrder 1 (1 / 3) 0 (fun t ↦ t ^ 2) x = (2 / Γ(8/3)) x^{5/3}`. -/
theorem riemannLiouvilleDerivOrder_one_third_sq {x : ℝ} (hx : 0 < x) :
    riemannLiouvilleDerivOrder 1 (1 / 3 : ℝ) 0 (fun t : ℝ ↦ t ^ 2) x =
      (2 / Real.Gamma (8 / 3 : ℝ)) * x ^ (5 / 3 : ℝ) := by
  have h := riemannLiouvilleDerivOrder_sub_pow (n := 1) (ν := 1 / 3) (a := 0) (x := x) 2
    hx (by norm_num) (by norm_num)
  simp only [sub_zero, Nat.factorial_two] at h
  push_cast at h
  rw [show (2 : ℝ) + 1 - 1 / 3 = 8 / 3 by norm_num,
    show (2 : ℝ) - 1 / 3 = 5 / 3 by norm_num] at h
  exact h

/-- **Example 4 (piecewise operator)**: for `0 < x`,
`rlDerivPiecewise (1 / 3) 0 (fun t ↦ t ^ 2) x = (2 / Γ(8/3)) x^{5/3}`. -/
theorem rlDerivPiecewise_one_third_sq {x : ℝ} (hx : 0 < x) :
    rlDerivPiecewise (1 / 3 : ℝ) 0 (fun t : ℝ ↦ t ^ 2) x =
      (2 / Real.Gamma (8 / 3 : ℝ)) * x ^ (5 / 3 : ℝ) := by
  rw [rlDerivPiecewise_of_zero_lt_lt_one (by norm_num) (by norm_num),
    ← riemannLiouvilleDerivOrder_one, riemannLiouvilleDerivOrder_one_third_sq hx]

/-- **Example 4 (Table 1, 3-term truncation)**: for `0 < x`, the 3-term truncation `k = 0, 1, 2`
of `\eqref{1.13}` reproduces `(2 / Γ(8/3)) x^{5/3}` identically. -/
theorem fractDiffTrunc_two_one_third_sq {x : ℝ} (hx : 0 < x) :
    fractDiffTrunc 2 (1 / 3 : ℝ) (fun t : ℝ ↦ t ^ 2) x =
      (2 / Real.Gamma (8 / 3 : ℝ)) * x ^ (5 / 3 : ℝ) := by
  rw [fractDiffTrunc_def, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one,
    rlDerivSeriesTerm_def, rlDerivSeriesTerm_def, rlDerivSeriesTerm_def]
  have hd0 : iteratedDeriv 0 (fun t : ℝ ↦ t ^ 2) x = x ^ 2 := by simp
  have hd1 : iteratedDeriv 1 (fun t : ℝ ↦ t ^ 2) x = 2 * x := by
    rw [iteratedDeriv_one]
    simp
  have hd2 : iteratedDeriv 2 (fun t : ℝ ↦ t ^ 2) x = 2 := by
    rw [iteratedDeriv_succ', show deriv (fun t : ℝ ↦ t ^ 2) = fun t ↦ 2 * t from by
      ext t; simp, iteratedDeriv_one]
    simp
  have hc0 : Ring.choose (1 / 3 : ℝ) 0 = 1 := Ring.choose_zero_right _
  have hc1 : Ring.choose (1 / 3 : ℝ) 1 = 1 / 3 := Ring.choose_one_right _
  have hc2 : Ring.choose (1 / 3 : ℝ) 2 = -1 / 9 := by
    rw [ring_choose_succ (1 / 3 : ℝ) 1, hc1]
    norm_num
  have hG8 : Real.Gamma (8 / 3 : ℝ) = (5 / 3 : ℝ) * Real.Gamma (5 / 3 : ℝ) := by
    rw [show (8 / 3 : ℝ) = (5 / 3 : ℝ) + 1 by norm_num, Real.Gamma_add_one (by norm_num)]
  have hG5 : Real.Gamma (5 / 3 : ℝ) = (2 / 3 : ℝ) * Real.Gamma (2 / 3 : ℝ) := by
    rw [show (5 / 3 : ℝ) = (2 / 3 : ℝ) + 1 by norm_num, Real.Gamma_add_one (by norm_num)]
  have hG2_ne : Real.Gamma (2 / 3 : ℝ) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
  have hp0 : x ^ ((0 : ℝ) - 1 / 3) * x ^ 2 = x ^ (5 / 3 : ℝ) := by
    rw [← Real.rpow_natCast x 2, ← Real.rpow_add hx]
    congr 1
    norm_num
  have hp1 : x ^ ((1 : ℝ) - 1 / 3) * x = x ^ (5 / 3 : ℝ) := by
    calc x ^ ((1 : ℝ) - 1 / 3) * x = x ^ ((1 : ℝ) - 1 / 3) * x ^ (1 : ℝ) := by
          rw [Real.rpow_one]
      _ = x ^ (5 / 3 : ℝ) := by
          rw [← Real.rpow_add hx]
          congr 1
          norm_num
  have hp2 : x ^ ((2 : ℝ) - 1 / 3) = x ^ (5 / 3 : ℝ) := by
    congr 1
    norm_num
  rw [hd0, hd1, hd2, hc0, hc1, hc2]
  simp only [Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat]
  rw [show (0 : ℝ) - 1 / 3 + 1 = 2 / 3 by norm_num,
    show (1 : ℝ) - 1 / 3 + 1 = 5 / 3 by norm_num,
    show (2 : ℝ) - 1 / 3 + 1 = 8 / 3 by norm_num,
    hp2]
  calc 1 * (x ^ ((0 : ℝ) - 1 / 3) / Real.Gamma (2 / 3)) * x ^ 2 +
          1 / 3 * (x ^ ((1 : ℝ) - 1 / 3) / Real.Gamma (5 / 3)) * (2 * x) +
          -1 / 9 * (x ^ (5 / 3 : ℝ) / Real.Gamma (8 / 3)) * 2
      = (x ^ ((0 : ℝ) - 1 / 3) * x ^ 2) / Real.Gamma (2 / 3) +
          (2 / 3) * ((x ^ ((1 : ℝ) - 1 / 3) * x) / Real.Gamma (5 / 3)) -
          (2 / 9) * (x ^ (5 / 3 : ℝ) / Real.Gamma (8 / 3)) := by ring
    _ = x ^ (5 / 3 : ℝ) / Real.Gamma (2 / 3) +
          (2 / 3) * (x ^ (5 / 3 : ℝ) / Real.Gamma (5 / 3)) -
          (2 / 9) * (x ^ (5 / 3 : ℝ) / Real.Gamma (8 / 3)) := by rw [hp0, hp1]
    _ = (2 / Real.Gamma (8 / 3 : ℝ)) * x ^ (5 / 3 : ℝ) := by
        rw [hG8, hG5]
        field_simp [hG2_ne]
        ring

end Example4

/-! ### Fractional Linear Differential Equations `\eqref{1.18}` and Truncation `\eqref{1.19}` -/

section DifferentialEquations

/-- Pointwise fractional linear differential equation `\eqref{1.18}`:
`rlDerivPiecewise α 0 u x + b * x ^ ((m : ℝ) - α) * iteratedDeriv m u x = g x`. -/
def fractionalLinearDE (α b : ℝ) (m : ℕ) (u g : ℝ → ℝ) (x : ℝ) : Prop :=
  rlDerivPiecewise α 0 u x + b * x ^ ((m : ℝ) - α) * iteratedDeriv m u x = g x

/-- Unfolding equivalence for `fractionalLinearDE`. -/
@[simp]
theorem fractionalLinearDE_iff (α b : ℝ) (m : ℕ) (u g : ℝ → ℝ) (x : ℝ) :
    fractionalLinearDE α b m u g x ↔
      rlDerivPiecewise α 0 u x + b * x ^ ((m : ℝ) - α) * iteratedDeriv m u x = g x := by
  rw [fractionalLinearDE]

/-- Pointwise `n`-term truncated differential equation `\eqref{1.19}`:
`fractDiffTrunc n α u x + b * x ^ ((m : ℝ) - α) * iteratedDeriv m u x = g x`. -/
def fractDiffTruncDE (n : ℕ) (α b : ℝ) (m : ℕ) (u g : ℝ → ℝ) (x : ℝ) : Prop :=
  fractDiffTrunc n α u x + b * x ^ ((m : ℝ) - α) * iteratedDeriv m u x = g x

/-- Unfolding equivalence for `fractDiffTruncDE`. -/
@[simp]
theorem fractDiffTruncDE_iff (n : ℕ) (α b : ℝ) (m : ℕ) (u g : ℝ → ℝ) (x : ℝ) :
    fractDiffTruncDE n α b m u g x ↔
      fractDiffTrunc n α u x + b * x ^ ((m : ℝ) - α) * iteratedDeriv m u x = g x := by
  rw [fractDiffTruncDE]

/-- Asymptotic consistency of the truncated differential operator `\eqref{1.19}` along an
analytic solution `u` of `\eqref{1.18}` at `x > 0`. -/
theorem tendsto_fractDiffTruncDE_of_solution {u g : ℝ → ℝ}
    {p : FormalMultilinearSeries ℝ ℝ ℝ} {α b x : ℝ} {m : ℕ} {r : ℝ≥0∞}
    (hx : 0 < x) (hu : HasFPowerSeriesOnBall u p x r) (hxr : ‖x‖ₑ < r)
    (hsol : fractionalLinearDE α b m u g x) :
    Tendsto (fun n : ℕ ↦ fractDiffTrunc n α u x + b * x ^ ((m : ℝ) - α) * iteratedDeriv m u x)
      atTop (𝓝 (g x)) := by
  rw [fractionalLinearDE_iff] at hsol
  rw [← hsol]
  exact (tendsto_fractDiffTrunc hx hu hxr).add_const _

end DifferentialEquations

/-! ### Example 5: Half-Derivative of `Real.log` and the Truncated Euler–Cauchy Equation -/

section Example5

private noncomputable def logHalfAntideriv (s : ℝ) : ℝ :=
  2 * ((1 - Real.sqrt (1 - s)) * Real.log (1 - Real.sqrt (1 - s)) -
    (1 + Real.sqrt (1 - s)) * Real.log (1 + Real.sqrt (1 - s)) +
    2 * Real.sqrt (1 - s))

private lemma continuousOn_logHalfAntideriv : ContinuousOn logHalfAntideriv (Icc 0 1) := by
  have hsqrt : Continuous fun s : ℝ ↦ Real.sqrt (1 - s) :=
    Real.continuous_sqrt.comp (continuous_const.sub continuous_id)
  have h1 : Continuous fun s : ℝ ↦
      (1 - Real.sqrt (1 - s)) * Real.log (1 - Real.sqrt (1 - s)) :=
    Real.continuous_mul_log.comp (continuous_const.sub hsqrt)
  have h2 : Continuous fun s : ℝ ↦
      (1 + Real.sqrt (1 - s)) * Real.log (1 + Real.sqrt (1 - s)) :=
    Real.continuous_mul_log.comp (continuous_const.add hsqrt)
  exact ((continuous_const.mul ((h1.sub h2).add (continuous_const.mul hsqrt)))).continuousOn

private lemma hasDerivAt_sqrt_one_sub {s : ℝ} (hs1 : 0 < 1 - s) :
    HasDerivAt (fun t : ℝ ↦ Real.sqrt (1 - t)) (-1 / (2 * Real.sqrt (1 - s))) s := by
  have hinner : HasDerivAt (fun t : ℝ ↦ 1 - t) (-1) s :=
    ((hasDerivAt_const s (1 : ℝ)).sub (hasDerivAt_id' s)).congr_deriv (by ring)
  have hrpow : HasDerivAt (fun t : ℝ ↦ (1 - t) ^ (1 / 2 : ℝ))
      ((-1) * (1 / 2 : ℝ) * (1 - s) ^ ((1 / 2 : ℝ) - 1)) s :=
    hinner.rpow_const (p := (1 / 2 : ℝ)) (Or.inl hs1.ne')
  have hfun : (fun t : ℝ ↦ (1 - t) ^ (1 / 2 : ℝ)) = fun t : ℝ ↦ Real.sqrt (1 - t) := by
    ext t
    exact (Real.sqrt_eq_rpow (1 - t)).symm
  rw [hfun] at hrpow
  refine hrpow.congr_deriv ?_
  have hneg : (1 - s) ^ ((1 / 2 : ℝ) - 1) = (Real.sqrt (1 - s))⁻¹ := by
    rw [show (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) by norm_num,
      Real.rpow_neg hs1.le, ← Real.sqrt_eq_rpow]
  have hu_ne : Real.sqrt (1 - s) ≠ 0 := (Real.sqrt_pos.mpr hs1).ne'
  rw [hneg]
  field_simp [hu_ne]

private lemma hasDerivAt_logHalfAntideriv {s : ℝ} (hs : s ∈ Ioo 0 1) :
    HasDerivAt logHalfAntideriv ((1 - s) ^ (-(1 / 2 : ℝ)) * Real.log s) s := by
  have hs0 : 0 < s := hs.1
  have hs1 : 0 < 1 - s := sub_pos.mpr hs.2
  set u : ℝ := Real.sqrt (1 - s)
  have hu_pos : 0 < u := Real.sqrt_pos.mpr hs1
  have hu_lt : u < 1 := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_lt_sqrt hs1.le (by linarith)
  have hu_sq : u ^ 2 = 1 - s := Real.sq_sqrt hs1.le
  have h1u_pos : 0 < 1 - u := sub_pos.mpr hu_lt
  have h2u_pos : 0 < 1 + u := by linarith
  have hdu : HasDerivAt (fun t : ℝ ↦ Real.sqrt (1 - t)) (-1 / (2 * u)) s :=
    hasDerivAt_sqrt_one_sub hs1
  have hd_minus : HasDerivAt
      (fun t : ℝ ↦ (1 - Real.sqrt (1 - t)) * Real.log (1 - Real.sqrt (1 - t)))
      ((Real.log (1 - u) + 1) * (1 / (2 * u))) s := by
    have h1 : HasDerivAt (fun t : ℝ ↦ 1 - Real.sqrt (1 - t)) (1 / (2 * u)) s :=
      ((hasDerivAt_const s (1 : ℝ)).sub hdu).congr_deriv (by ring)
    exact (Real.hasDerivAt_mul_log h1u_pos.ne').comp s h1
  have hd_plus : HasDerivAt
      (fun t : ℝ ↦ (1 + Real.sqrt (1 - t)) * Real.log (1 + Real.sqrt (1 - t)))
      ((Real.log (1 + u) + 1) * (-1 / (2 * u))) s := by
    have h1 : HasDerivAt (fun t : ℝ ↦ 1 + Real.sqrt (1 - t)) (-1 / (2 * u)) s :=
      ((hasDerivAt_const s (1 : ℝ)).add hdu).congr_deriv (by ring)
    exact (Real.hasDerivAt_mul_log h2u_pos.ne').comp s h1
  have hd_comb : HasDerivAt logHalfAntideriv
      (2 * (((Real.log (1 - u) + 1) * (1 / (2 * u))) -
        ((Real.log (1 + u) + 1) * (-1 / (2 * u))) + 2 * (-1 / (2 * u)))) s :=
    ((hd_minus.sub hd_plus).add (hdu.const_mul 2)).const_mul 2
  refine hd_comb.congr_deriv ?_
  have hlog : Real.log (1 - u) + Real.log (1 + u) = Real.log s := by
    rw [← Real.log_mul h1u_pos.ne' h2u_pos.ne',
      show (1 - u) * (1 + u) = 1 - u ^ 2 by ring, hu_sq, sub_sub_cancel]
  have hrpow : (1 - s) ^ (-(1 / 2 : ℝ)) = u⁻¹ := by
    rw [Real.rpow_neg hs1.le, ← Real.sqrt_eq_rpow]
  rw [hrpow]
  have hu_ne : u ≠ 0 := hu_pos.ne'
  calc 2 * (((Real.log (1 - u) + 1) * (1 / (2 * u))) -
          ((Real.log (1 + u) + 1) * (-1 / (2 * u))) + 2 * (-1 / (2 * u)))
      = (Real.log (1 - u) + Real.log (1 + u)) / u := by
        field_simp [hu_ne]
        ring
    _ = u⁻¹ * Real.log s := by rw [hlog, div_eq_inv_mul]

private lemma intervalIntegrable_rpow_neg_half_mul_log :
    IntervalIntegrable (fun s : ℝ ↦ (1 - s) ^ (-(1 / 2 : ℝ)) * Real.log s) volume 0 1 := by
  have hneg := intervalIntegral.intervalIntegrable_deriv_of_nonneg
    (g := fun s ↦ -logHalfAntideriv s)
    (g' := fun s ↦ -((1 - s) ^ (-(1 / 2 : ℝ)) * Real.log s))
    (by rw [uIcc_of_le zero_le_one]; exact continuousOn_logHalfAntideriv.neg)
    (fun s hs ↦ by
      rw [min_eq_left zero_le_one, max_eq_right zero_le_one] at hs
      exact (hasDerivAt_logHalfAntideriv hs).neg)
    (fun s hs ↦ by
      rw [min_eq_left zero_le_one, max_eq_right zero_le_one] at hs
      have h1 : 0 ≤ (1 - s) ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg (by linarith [hs.2]) _
      have h2 : Real.log s ≤ 0 := Real.log_nonpos hs.1.le hs.2.le
      nlinarith)
  exact hneg.neg.congr fun _ _ ↦ neg_neg _

private lemma integral_rpow_neg_half_one_sub :
    ∫ s in (0 : ℝ)..1, (1 - s) ^ (-(1 / 2 : ℝ)) = 2 := by
  have hcomp := intervalIntegral.integral_comp_sub_left
    (fun u : ℝ ↦ u ^ (-(1 / 2 : ℝ))) 1 (a := (0 : ℝ)) (b := 1)
  simp only [sub_zero, sub_self] at hcomp
  rw [hcomp, integral_rpow (Or.inl (by norm_num : (-1 : ℝ) < -(1 / 2)))]
  norm_num

private lemma integral_rpow_neg_half_mul_log :
    ∫ s in (0 : ℝ)..1, (1 - s) ^ (-(1 / 2 : ℝ)) * Real.log s = 2 * Real.log 4 - 4 := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one
    continuousOn_logHalfAntideriv (fun _ hs ↦ hasDerivAt_logHalfAntideriv hs)
    intervalIntegrable_rpow_neg_half_mul_log]
  have hf1 : logHalfAntideriv 1 = 0 := by
    simp [logHalfAntideriv]
  have hf0 : logHalfAntideriv 0 = 4 - 4 * Real.log 2 := by
    simp [logHalfAntideriv, one_add_one_eq_two]
    ring
  have hlog4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]
    norm_num
  rw [hf1, hf0, hlog4]
  ring

/-- **Example 5 (half-integral of `Real.log`)**: for `0 < x`,
`riemannLiouvilleIntegral (1 / 2) 0 Real.log x = (2 * √x / √π) * (Real.log (4 * x) - 2)`. -/
theorem riemannLiouvilleIntegral_half_log {x : ℝ} (hx : 0 < x) :
    riemannLiouvilleIntegral (1 / 2 : ℝ) 0 Real.log x =
      (2 * Real.sqrt x / Real.sqrt Real.pi) * (Real.log (4 * x) - 2) := by
  rw [riemannLiouvilleIntegral_def, Real.Gamma_one_half_eq, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le hx.le]
  have hpull :
      (∫ t in (0 : ℝ)..x, ((x - t) ^ ((1 / 2 : ℝ) - 1) / Real.sqrt Real.pi) • Real.log t) =
      (Real.sqrt Real.pi)⁻¹ * ∫ t in (0 : ℝ)..x, (x - t) ^ (-(1 / 2 : ℝ)) * Real.log t := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    rw [smul_eq_mul, show (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) by norm_num]
    ring
  have hmul := intervalIntegral.integral_comp_mul_left
    (fun t : ℝ ↦ (x - t) ^ (-(1 / 2 : ℝ)) * Real.log t) (a := (0 : ℝ)) (b := 1) hx.ne'
  simp only [mul_zero, mul_one, smul_eq_mul] at hmul
  have hscale : ∫ t in (0 : ℝ)..x, (x - t) ^ (-(1 / 2 : ℝ)) * Real.log t =
      x * ∫ s in (0 : ℝ)..1, (x - x * s) ^ (-(1 / 2 : ℝ)) * Real.log (x * s) := by
    rw [hmul, ← mul_assoc, mul_inv_cancel₀ hx.ne', one_mul]
  have hsplit_int : ∫ s in (0 : ℝ)..1, (x - x * s) ^ (-(1 / 2 : ℝ)) * Real.log (x * s) =
      x ^ (-(1 / 2 : ℝ)) *
        ∫ s in (0 : ℝ)..1,
          ((1 - s) ^ (-(1 / 2 : ℝ)) * Real.log x + (1 - s) ^ (-(1 / 2 : ℝ)) * Real.log s) := by
    rw [← intervalIntegral.integral_const_mul]
    have hne1 : ∀ᵐ s ∂volume, s ≠ (1 : ℝ) := ae_iff.mpr (by simp)
    refine intervalIntegral.integral_congr_ae (hne1.mono fun s hs1 hs_ioc ↦ ?_)
    rw [uIoc_of_le zero_le_one] at hs_ioc
    have hs0 : 0 < s := hs_ioc.1
    have hs1' : 0 < 1 - s := sub_pos.mpr (lt_of_le_of_ne hs_ioc.2 hs1)
    rw [show x - x * s = x * (1 - s) by ring, Real.mul_rpow hx.le hs1'.le,
      Real.log_mul hx.ne' hs0.ne']
    ring
  have hint1 :
      IntervalIntegrable (fun s : ℝ ↦ (1 - s) ^ (-(1 / 2 : ℝ)) * Real.log x) volume 0 1 := by
    have h1 : IntervalIntegrable (fun s : ℝ ↦ (1 - s) ^ (-(1 / 2 : ℝ))) volume 0 1 := by
      have h0 := (intervalIntegral.intervalIntegrable_rpow'
        (by norm_num : (-1 : ℝ) < -(1 / 2)) (a := (0 : ℝ)) (b := 1)).comp_sub_left 1
      simpa using h0.symm
    exact h1.mul_const (Real.log x)
  have hsum_int : ∫ s in (0 : ℝ)..1,
        ((1 - s) ^ (-(1 / 2 : ℝ)) * Real.log x + (1 - s) ^ (-(1 / 2 : ℝ)) * Real.log s) =
      2 * (Real.log (4 * x) - 2) := by
    rw [intervalIntegral.integral_add hint1 intervalIntegrable_rpow_neg_half_mul_log,
      intervalIntegral.integral_mul_const, integral_rpow_neg_half_one_sub,
      integral_rpow_neg_half_mul_log, Real.log_mul (by norm_num) hx.ne']
    ring
  have hx_sqrt : x * x ^ (-(1 / 2 : ℝ)) = Real.sqrt x := by
    calc x * x ^ (-(1 / 2 : ℝ)) = x ^ (1 : ℝ) * x ^ (-(1 / 2 : ℝ)) := by rw [Real.rpow_one]
      _ = Real.sqrt x := by
          rw [← Real.rpow_add hx, Real.sqrt_eq_rpow]
          congr 1
          norm_num
  rw [hpull, hscale, hsplit_int, hsum_int]
  calc (Real.sqrt Real.pi)⁻¹ * (x * (x ^ (-(1 / 2 : ℝ)) * (2 * (Real.log (4 * x) - 2))))
      = (Real.sqrt Real.pi)⁻¹ * ((x * x ^ (-(1 / 2 : ℝ))) * (2 * (Real.log (4 * x) - 2))) := by
        ring
    _ = (2 * Real.sqrt x / Real.sqrt Real.pi) * (Real.log (4 * x) - 2) := by
        rw [hx_sqrt]
        ring

/-- **Example 5 (half-derivative of `Real.log`)**: for `0 < x`,
`riemannLiouvilleDeriv (1 / 2) 0 Real.log x = Real.log (4 * x) / √(π * x)`. -/
theorem riemannLiouvilleDeriv_half_log {x : ℝ} (hx : 0 < x) :
    riemannLiouvilleDeriv (1 / 2 : ℝ) 0 Real.log x =
      Real.log (4 * x) / Real.sqrt (Real.pi * x) := by
  rw [riemannLiouvilleDeriv_def]
  have hev : riemannLiouvilleIntegral (1 - (1 / 2 : ℝ)) 0 Real.log =ᶠ[𝓝 x]
      fun y : ℝ ↦ (2 * Real.sqrt y / Real.sqrt Real.pi) * (Real.log (4 * y) - 2) := by
    filter_upwards [Ioi_mem_nhds hx] with y hy
    rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num]
    exact riemannLiouvilleIntegral_half_log (mem_Ioi.mp hy)
  have hd_sqrt : HasDerivAt Real.sqrt (1 / (2 * Real.sqrt x)) x := by
    have hrpow : HasDerivAt (fun y : ℝ ↦ y ^ (1 / 2 : ℝ))
        ((1 / 2 : ℝ) * x ^ ((1 / 2 : ℝ) - 1)) x :=
      Real.hasDerivAt_rpow_const (Or.inl hx.ne')
    have hfun : (fun y : ℝ ↦ y ^ (1 / 2 : ℝ)) = Real.sqrt := by
      ext y
      exact (Real.sqrt_eq_rpow y).symm
    rw [hfun] at hrpow
    refine hrpow.congr_deriv ?_
    have hneg : x ^ ((1 / 2 : ℝ) - 1) = (Real.sqrt x)⁻¹ := by
      rw [show (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) by norm_num,
        Real.rpow_neg hx.le, ← Real.sqrt_eq_rpow]
    have hx_ne : Real.sqrt x ≠ 0 := (Real.sqrt_pos.mpr hx).ne'
    rw [hneg]
    field_simp [hx_ne]
  have hd1 : HasDerivAt (fun y : ℝ ↦ 2 * Real.sqrt y / Real.sqrt Real.pi)
      (2 * (1 / (2 * Real.sqrt x)) / Real.sqrt Real.pi) x :=
    (hd_sqrt.const_mul 2).div_const (Real.sqrt Real.pi)
  have hd2 : HasDerivAt (fun y : ℝ ↦ Real.log (4 * y) - 2) (4 / (4 * x)) x := by
    have h4x : 4 * x ≠ 0 := by positivity
    have hl : HasDerivAt (fun y : ℝ ↦ Real.log (4 * y)) (4 / (4 * x)) x :=
      ((Real.hasDerivAt_log h4x).comp x ((hasDerivAt_id' x).const_mul 4)).congr_deriv
        (by field_simp [hx.ne'])
    exact hl.sub_const 2
  have hd := hd1.mul hd2
  rw [(hd.congr_of_eventuallyEq hev).deriv, Real.sqrt_mul Real.pi_pos.le x]
  have hpi_ne : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hx_ne : Real.sqrt x ≠ 0 := (Real.sqrt_pos.mpr hx).ne'
  have hsq : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hx.le
  calc 2 * (1 / (2 * Real.sqrt x)) / Real.sqrt Real.pi * (Real.log (4 * x) - 2) +
          2 * Real.sqrt x / Real.sqrt Real.pi * (4 / (4 * x))
      = (Real.log (4 * x) - 2) / (Real.sqrt Real.pi * Real.sqrt x) +
          2 * (Real.sqrt x * Real.sqrt x) / (Real.sqrt Real.pi * Real.sqrt x * x) := by
        field_simp [hpi_ne, hx_ne, hx.ne']
    _ = Real.log (4 * x) / (Real.sqrt Real.pi * Real.sqrt x) := by
        rw [hsq]
        field_simp [hpi_ne, hx_ne, hx.ne']
        ring

/-- **Example 5 (piecewise half-derivative of `Real.log`)**: for `0 < x`,
`rlDerivPiecewise (1 / 2) 0 Real.log x = Real.log (4 * x) / √(π * x)`. -/
theorem rlDerivPiecewise_half_log {x : ℝ} (hx : 0 < x) :
    rlDerivPiecewise (1 / 2 : ℝ) 0 Real.log x =
      Real.log (4 * x) / Real.sqrt (Real.pi * x) := by
  rw [rlDerivPiecewise_of_zero_lt_lt_one (by norm_num) (by norm_num),
    riemannLiouvilleDeriv_half_log hx]

private lemma choose_half_succ_div_gamma :
    ∀ k : ℕ, Ring.choose (1 / 2 : ℝ) (k + 1) / Real.Gamma ((k : ℝ) + 3 / 2) =
      (-1 : ℝ) ^ k / (((k + 1).factorial : ℝ) * (2 * (k : ℝ) + 1) * Real.sqrt Real.pi)
  | 0 => by
    have hG : Real.Gamma (3 / 2 : ℝ) = (1 / 2 : ℝ) * Real.sqrt Real.pi := by
      rw [show (3 / 2 : ℝ) = (1 / 2 : ℝ) + 1 by norm_num,
        Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq]
    have hpi_ne : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
    simp only [Nat.cast_zero, zero_add, Ring.choose_one_right, pow_zero, Nat.factorial_one,
      Nat.cast_one, mul_zero, one_mul, hG]
    field_simp [hpi_ne]
  | k + 1 => by
    have ih := choose_half_succ_div_gamma k
    have hch : Ring.choose (1 / 2 : ℝ) (k + 2) =
        Ring.choose (1 / 2 : ℝ) (k + 1) * (-(2 * (k : ℝ) + 1) / 2) / ((k : ℝ) + 2) := by
      rw [ring_choose_succ (1 / 2 : ℝ) (k + 1)]
      push_cast
      ring
    have hG : Real.Gamma (((k + 1 : ℕ) : ℝ) + 3 / 2) =
        ((2 * (k : ℝ) + 3) / 2) * Real.Gamma ((k : ℝ) + 3 / 2) := by
      rw [show ((k + 1 : ℕ) : ℝ) + 3 / 2 = ((k : ℝ) + 3 / 2) + 1 by push_cast; ring,
        Real.Gamma_add_one (by positivity)]
      ring
    have hfact : ((k + 2).factorial : ℝ) = ((k : ℝ) + 2) * ((k + 1).factorial : ℝ) := by
      rw [Nat.factorial_succ]
      push_cast
      ring
    have hG_ne : Real.Gamma ((k : ℝ) + 3 / 2) ≠ 0 :=
      (Real.Gamma_pos_of_pos (by positivity)).ne'
    have hpi_ne : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
    have hfact_ne : ((k + 1).factorial : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (k + 1))
    have hk1_ne : 2 * (k : ℝ) + 1 ≠ 0 := by positivity
    have hk2_ne : (k : ℝ) + 2 ≠ 0 := by positivity
    have hk3_ne : 2 * (k : ℝ) + 3 ≠ 0 := by positivity
    rw [hch, hG]
    calc Ring.choose (1 / 2 : ℝ) (k + 1) * (-(2 * (k : ℝ) + 1) / 2) / ((k : ℝ) + 2) /
            ((2 * (k : ℝ) + 3) / 2 * Real.Gamma ((k : ℝ) + 3 / 2))
        = (Ring.choose (1 / 2 : ℝ) (k + 1) / Real.Gamma ((k : ℝ) + 3 / 2)) *
            (-(2 * (k : ℝ) + 1) / (((k : ℝ) + 2) * (2 * (k : ℝ) + 3))) := by
          field_simp [hG_ne, hk2_ne, hk3_ne]
      _ = ((-1 : ℝ) ^ k / (((k + 1).factorial : ℝ) * (2 * (k : ℝ) + 1) * Real.sqrt Real.pi)) *
            (-(2 * (k : ℝ) + 1) / (((k : ℝ) + 2) * (2 * (k : ℝ) + 3))) := by rw [ih]
      _ = (-1 : ℝ) ^ (k + 1) /
            (((k + 2).factorial : ℝ) * (2 * ((k + 1 : ℕ) : ℝ) + 1) * Real.sqrt Real.pi) := by
          rw [hfact, pow_succ]
          push_cast
          field_simp [hpi_ne, hfact_ne, hk1_ne, hk2_ne, hk3_ne]
          ring

private lemma sum_range_integral_zero_one (g : ℕ → ℝ → ℝ)
    (hg : ∀ k : ℕ, IntervalIntegrable (g k) volume 0 1) (n : ℕ) :
    (∑ k ∈ Finset.range n, ∫ t in (0 : ℝ)..1, g k t) =
      ∫ t in (0 : ℝ)..1, ∑ k ∈ Finset.range n, g k t := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hadd := intervalIntegral.integral_add
      (IntervalIntegrable.sum (Finset.range n) fun k _ ↦ hg k) (hg n)
    simp only [Finset.sum_apply] at hadd
    rw [Finset.sum_range_succ, ih, ← hadd]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    rw [Finset.sum_range_succ]

private lemma intervalIntegrable_pow_div_one_add (n : ℕ) :
    IntervalIntegrable (fun t : ℝ ↦ t ^ n / (1 + t)) volume 0 1 := by
  have hcont : ContinuousOn (fun t : ℝ ↦ t ^ n / (1 + t)) (uIcc 0 1) :=
    (continuous_pow n).continuousOn.div (continuous_const.add continuous_id).continuousOn
      fun t ht ↦ by rw [uIcc_of_le zero_le_one] at ht; linarith [ht.1]
  exact hcont.intervalIntegrable

private lemma hasSum_inv_succ_mul_two_mul_add_one :
    HasSum (fun k : ℕ ↦ (1 : ℝ) / (((k : ℝ) + 1) * (2 * (k : ℝ) + 1))) (Real.log 4) := by
  rw [hasSum_iff_tendsto_nat_of_nonneg (fun k ↦ by positivity)]
  have hterm : ∀ k : ℕ,
      (1 : ℝ) / (((k : ℝ) + 1) * (2 * (k : ℝ) + 1)) =
        ∫ t in (0 : ℝ)..1, 2 * (t ^ (2 * k) - t ^ (2 * k + 1)) := fun k ↦ by
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_sub (intervalIntegral.intervalIntegrable_pow (n := 2 * k))
        (intervalIntegral.intervalIntegrable_pow (n := 2 * k + 1)),
      integral_pow, integral_pow]
    push_cast
    have h1 : 2 * (k : ℝ) + 1 ≠ 0 := by positivity
    have h2 : 2 * (k : ℝ) + 2 ≠ 0 := by positivity
    have hk : (k : ℝ) + 1 ≠ 0 := by positivity
    field_simp [h1, h2, hk]
    ring
  have hsum : ∀ n : ℕ,
      (∑ k ∈ Finset.range n, (1 : ℝ) / (((k : ℝ) + 1) * (2 * (k : ℝ) + 1))) =
        Real.log 4 - 2 * ∫ t in (0 : ℝ)..1, t ^ (2 * n) / (1 + t) := fun n ↦ by
    simp_rw [hterm]
    rw [sum_range_integral_zero_one _ fun k ↦
      ((intervalIntegral.intervalIntegrable_pow (n := 2 * k)).sub
        (intervalIntegral.intervalIntegrable_pow (n := 2 * k + 1))).const_mul 2]
    have hint_main_ib : IntervalIntegrable (fun t : ℝ ↦ 2 / (1 + t)) volume 0 1 := by
      have hcont : ContinuousOn (fun t : ℝ ↦ 2 / (1 + t)) (uIcc 0 1) :=
        continuousOn_const.div (continuous_const.add continuous_id).continuousOn
          fun t ht ↦ by rw [uIcc_of_le zero_le_one] at ht; linarith [ht.1]
      exact hcont.intervalIntegrable
    have hint_main : ∫ t in (0 : ℝ)..1, 2 / (1 + t) = Real.log 4 := by
      have hd : ∀ t ∈ Ioo (0 : ℝ) 1,
          HasDerivAt (fun u : ℝ ↦ 2 * Real.log (1 + u)) (2 / (1 + t)) t := by
        intro t ht
        have h1t : 1 + t ≠ 0 := by linarith [ht.1]
        have hl : HasDerivAt (fun u : ℝ ↦ Real.log (1 + u)) (1 / (1 + t)) t :=
          ((Real.hasDerivAt_log h1t).comp t ((hasDerivAt_id' t).const_add 1)).congr_deriv
            (by ring)
        exact (hl.const_mul 2).congr_deriv (by ring)
      have hcont : ContinuousOn (fun u : ℝ ↦ 2 * Real.log (1 + u)) (Icc 0 1) := by
        refine ContinuousOn.mul continuousOn_const (Real.continuousOn_log.comp
          ((continuousOn_const (s := Icc (0 : ℝ) 1)).add continuousOn_id) fun u hu ↦ ?_)
        have hpos : 0 < 1 + u := by linarith [hu.1]
        exact hpos.ne'
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hcont hd hint_main_ib,
        add_zero, Real.log_one, mul_zero, sub_zero, one_add_one_eq_two,
        show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]
      norm_num
    have hcongr : ∫ t in (0 : ℝ)..1, ∑ k ∈ Finset.range n, 2 * (t ^ (2 * k) - t ^ (2 * k + 1)) =
        ∫ t in (0 : ℝ)..1, (2 / (1 + t) - 2 * (t ^ (2 * n) / (1 + t))) := by
      refine intervalIntegral.integral_congr_ae ?_
      have hne1 : ∀ᵐ t ∂volume, t ≠ (1 : ℝ) := ae_iff.mpr (by simp)
      refine hne1.mono fun t ht1 ht_ioc ↦ ?_
      rw [uIoc_of_le zero_le_one] at ht_ioc
      have ht_lt1 : t < 1 := lt_of_le_of_ne ht_ioc.2 ht1
      have ht0 : 0 < t := ht_ioc.1
      have h1pt : 1 + t ≠ 0 := by linarith
      have h1mt : 1 - t ≠ 0 := by linarith
      have ht2_ne : t ^ 2 ≠ 1 := by nlinarith
      have hgeom : ∑ k ∈ Finset.range n, (t ^ 2) ^ k = (t ^ (2 * n) - 1) / (t ^ 2 - 1) := by
        rw [geom_sum_eq ht2_ne, ← pow_mul]
      have hsum_eq : ∑ k ∈ Finset.range n, 2 * (t ^ (2 * k) - t ^ (2 * k + 1)) =
          2 * (1 - t) * ∑ k ∈ Finset.range n, (t ^ 2) ^ k := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [← pow_mul, pow_succ]
        ring
      rw [hsum_eq, hgeom]
      have hfac : t ^ 2 - 1 = -(1 - t) * (1 + t) := by ring
      rw [hfac]
      field_simp [h1pt, h1mt]
      ring
    rw [hcongr, intervalIntegral.integral_sub hint_main_ib
      ((intervalIntegrable_pow_div_one_add (2 * n)).const_mul 2), hint_main,
      intervalIntegral.integral_const_mul]
  simp_rw [hsum]
  have hrem_tendsto : Tendsto (fun n : ℕ ↦ 2 * ∫ t in (0 : ℝ)..1, t ^ (2 * n) / (1 + t))
      atTop (𝓝 0) := by
    have hbound : ∀ n : ℕ, 0 ≤ ∫ t in (0 : ℝ)..1, t ^ (2 * n) / (1 + t) ∧
        ∫ t in (0 : ℝ)..1, t ^ (2 * n) / (1 + t) ≤ 1 / ((2 * n : ℝ) + 1) := fun n ↦ by
      refine ⟨intervalIntegral.integral_nonneg zero_le_one fun t ht ↦ div_nonneg
        (pow_nonneg ht.1 _) (by linarith [ht.1]), ?_⟩
      calc ∫ t in (0 : ℝ)..1, t ^ (2 * n) / (1 + t)
          ≤ ∫ t in (0 : ℝ)..1, t ^ (2 * n) := by
            refine intervalIntegral.integral_mono_on zero_le_one
              (intervalIntegrable_pow_div_one_add (2 * n))
              (intervalIntegral.intervalIntegrable_pow (n := 2 * n)) fun t ht ↦ ?_
            exact div_le_self (pow_nonneg ht.1 _) (by linarith [ht.1])
        _ = 1 / ((2 * n : ℝ) + 1) := by
            rw [integral_pow]
            push_cast
            ring
    have hupper : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((2 * n : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        ((tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num : (0 : ℝ) < 2)).atTop_add
          tendsto_const_nhds)
    have hmid : Tendsto (fun n : ℕ ↦ ∫ t in (0 : ℝ)..1, t ^ (2 * n) / (1 + t)) atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper
        (fun n ↦ (hbound n).1) (fun n ↦ (hbound n).2)
    simpa using hmid.const_mul 2
  simpa using tendsto_const_nhds.sub hrem_tendsto

/-- **Example 5 (series evaluation at `Real.log`)**: for `0 < x`, the fractional-derivative
series `rlDerivSeriesTerm (1 / 2) Real.log x` sums to `Real.log (4 * x) / √(π * x)`. -/
theorem hasSum_rlDerivSeriesTerm_half_log {x : ℝ} (hx : 0 < x) :
    HasSum (rlDerivSeriesTerm (1 / 2 : ℝ) Real.log x)
      (Real.log (4 * x) / Real.sqrt (Real.pi * x)) := by
  rw [← hasSum_nat_add_iff' 1, Finset.sum_range_one]
  have hpi_ne : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hx_ne : Real.sqrt x ≠ 0 := (Real.sqrt_pos.mpr hx).ne'
  have h0 : rlDerivSeriesTerm (1 / 2 : ℝ) Real.log x 0 =
      Real.log x / Real.sqrt (Real.pi * x) := by
    rw [rlDerivSeriesTerm_def, Nat.cast_zero, Ring.choose_zero_right, iteratedDeriv_zero,
      show (0 : ℝ) - 1 / 2 + 1 = 1 / 2 by norm_num, Real.Gamma_one_half_eq,
      Real.sqrt_mul Real.pi_pos.le x, show (0 : ℝ) - 1 / 2 = -(1 / 2 : ℝ) by norm_num,
      Real.rpow_neg hx.le, ← Real.sqrt_eq_rpow]
    field_simp [hpi_ne, hx_ne]
  have hshift : (fun k : ℕ ↦ rlDerivSeriesTerm (1 / 2 : ℝ) Real.log x (k + 1)) =
      fun k : ℕ ↦ (Real.sqrt (Real.pi * x))⁻¹ *
        ((1 : ℝ) / (((k : ℝ) + 1) * (2 * (k : ℝ) + 1))) := by
    ext k
    rw [rlDerivSeriesTerm_def, iteratedDeriv_succ_log_real hx]
    have harg : ((k + 1 : ℕ) : ℝ) - 1 / 2 + 1 = (k : ℝ) + 3 / 2 := by
      push_cast
      ring
    have hexp : ((k + 1 : ℕ) : ℝ) - 1 / 2 = (k : ℝ) + 1 / 2 := by
      push_cast
      ring
    have hpow : x ^ ((k : ℝ) + 1 / 2) * x ^ (-(k : ℤ) - 1) = (Real.sqrt x)⁻¹ := by
      rw [← Real.rpow_intCast x (-(k : ℤ) - 1), ← Real.rpow_add hx, Int.cast_sub,
        Int.cast_neg, Int.cast_natCast, Int.cast_one,
        show (k : ℝ) + 1 / 2 + (-(k : ℝ) - 1) = -(1 / 2 : ℝ) by ring,
        Real.rpow_neg hx.le, ← Real.sqrt_eq_rpow]
    have hsign : (-1 : ℝ) ^ k * (-1 : ℝ) ^ k = 1 := by
      rw [← pow_add, ← two_mul, pow_mul]
      norm_num
    have hfact : ((k + 1).factorial : ℝ) = ((k : ℝ) + 1) * (k.factorial : ℝ) := by
      rw [Nat.factorial_succ]
      push_cast
      ring
    have hfact_ne : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    have hk1_ne : (k : ℝ) + 1 ≠ 0 := by positivity
    have h2k1_ne : 2 * (k : ℝ) + 1 ≠ 0 := by positivity
    rw [harg, hexp, Real.sqrt_mul Real.pi_pos.le x]
    calc Ring.choose (1 / 2 : ℝ) (k + 1) *
            (x ^ ((k : ℝ) + 1 / 2) / Real.Gamma ((k : ℝ) + 3 / 2)) *
            ((-1 : ℝ) ^ k * (k.factorial : ℝ) * x ^ (-(k : ℤ) - 1))
        = (Ring.choose (1 / 2 : ℝ) (k + 1) / Real.Gamma ((k : ℝ) + 3 / 2)) *
            ((-1 : ℝ) ^ k * (k.factorial : ℝ) *
              (x ^ ((k : ℝ) + 1 / 2) * x ^ (-(k : ℤ) - 1))) := by ring
      _ = ((-1 : ℝ) ^ k / (((k + 1).factorial : ℝ) * (2 * (k : ℝ) + 1) * Real.sqrt Real.pi)) *
            ((-1 : ℝ) ^ k * (k.factorial : ℝ) * (Real.sqrt x)⁻¹) := by
          rw [choose_half_succ_div_gamma k, hpow]
      _ = (((-1 : ℝ) ^ k * (-1 : ℝ) ^ k) * (k.factorial : ℝ) * (Real.sqrt x)⁻¹) /
            (((k + 1).factorial : ℝ) * (2 * (k : ℝ) + 1) * Real.sqrt Real.pi) := by ring
      _ = (Real.sqrt Real.pi * Real.sqrt x)⁻¹ *
            ((1 : ℝ) / (((k : ℝ) + 1) * (2 * (k : ℝ) + 1))) := by
          rw [hsign, hfact]
          field_simp [hpi_ne, hx_ne, hfact_ne, hk1_ne, h2k1_ne]
  rw [h0, hshift]
  have hval : Real.log (4 * x) / Real.sqrt (Real.pi * x) -
      Real.log x / Real.sqrt (Real.pi * x) =
      (Real.sqrt (Real.pi * x))⁻¹ * Real.log 4 := by
    rw [Real.log_mul (by norm_num) hx.ne']
    ring
  rw [hval]
  exact hasSum_inv_succ_mul_two_mul_add_one.mul_left _

/-- **Example 5 (exact fractional ODE solution)**: for `0 < x`, `Real.log` solves
`D^{1/2} u(x) + x^{1/2} u'(x) = ln(4x) / √(π x) + 1 / √x`. -/
theorem realLog_solves_example5_exact {x : ℝ} (hx : 0 < x) :
    rlDerivPiecewise (1 / 2 : ℝ) 0 Real.log x + x ^ (1 / 2 : ℝ) * deriv Real.log x =
      Real.log (4 * x) / Real.sqrt (Real.pi * x) + 1 / Real.sqrt x := by
  rw [rlDerivPiecewise_half_log hx, Real.deriv_log x, ← Real.sqrt_eq_rpow]
  have hx_ne : Real.sqrt x ≠ 0 := (Real.sqrt_pos.mpr hx).ne'
  have hsq : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hx.le
  congr 1
  calc Real.sqrt x * x⁻¹ = Real.sqrt x / (Real.sqrt x * Real.sqrt x) := by
        rw [hsq, div_eq_mul_inv]
    _ = 1 / Real.sqrt x := by
        field_simp [hx_ne]

/-- Indicial polynomial of the 3-term truncated Euler–Cauchy equation in Example 5:
`-(1 / (6 √π)) r (r - 1) + (1 / √π + 1) r + 1 / √π`. -/
noncomputable def example5IndicialPoly (r : ℝ) : ℝ :=
  -(1 / (6 * Real.sqrt Real.pi)) * r * (r - 1) + (1 / Real.sqrt Real.pi + 1) * r +
    1 / Real.sqrt Real.pi

/-- Definitional unfolding of `example5IndicialPoly`. -/
lemma example5IndicialPoly_def (r : ℝ) :
    example5IndicialPoly r =
      -(1 / (6 * Real.sqrt Real.pi)) * r * (r - 1) + (1 / Real.sqrt Real.pi + 1) * r +
        1 / Real.sqrt Real.pi := by
  rw [example5IndicialPoly]

/-- First root of `example5IndicialPoly` (`≈ -0.333915`). -/
noncomputable def example5Root₁ : ℝ :=
  ((7 + 6 * Real.sqrt Real.pi) - Real.sqrt ((7 + 6 * Real.sqrt Real.pi) ^ 2 + 24)) / 2

/-- Second root of `example5IndicialPoly` (`≈ 17.968637`). -/
noncomputable def example5Root₂ : ℝ :=
  ((7 + 6 * Real.sqrt Real.pi) + Real.sqrt ((7 + 6 * Real.sqrt Real.pi) ^ 2 + 24)) / 2

private lemma example5IndicialPoly_eq_zero_of_quad {r : ℝ}
    (hr : r ^ 2 - (7 + 6 * Real.sqrt Real.pi) * r - 6 = 0) :
    example5IndicialPoly r = 0 := by
  rw [example5IndicialPoly_def]
  have hpi_ne : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  calc -(1 / (6 * Real.sqrt Real.pi)) * r * (r - 1) + (1 / Real.sqrt Real.pi + 1) * r +
          1 / Real.sqrt Real.pi
      = -(r ^ 2 - (7 + 6 * Real.sqrt Real.pi) * r - 6) / (6 * Real.sqrt Real.pi) := by
        field_simp [hpi_ne]
        ring
    _ = 0 := by rw [hr, neg_zero, zero_div]

/-- `example5Root₁` is a root of `example5IndicialPoly`. -/
theorem example5IndicialPoly_root₁ : example5IndicialPoly example5Root₁ = 0 := by
  refine example5IndicialPoly_eq_zero_of_quad ?_
  dsimp only [example5Root₁]
  set B : ℝ := 7 + 6 * Real.sqrt Real.pi
  have hsq : Real.sqrt (B ^ 2 + 24) ^ 2 = B ^ 2 + 24 := Real.sq_sqrt (by positivity)
  nlinarith

/-- `example5Root₂` is a root of `example5IndicialPoly`. -/
theorem example5IndicialPoly_root₂ : example5IndicialPoly example5Root₂ = 0 := by
  refine example5IndicialPoly_eq_zero_of_quad ?_
  dsimp only [example5Root₂]
  set B : ℝ := 7 + 6 * Real.sqrt Real.pi
  have hsq : Real.sqrt (B ^ 2 + 24) ^ 2 = B ^ 2 + 24 := Real.sq_sqrt (by positivity)
  nlinarith

private noncomputable def example5TruncOp (v : ℝ → ℝ) (x : ℝ) : ℝ :=
  fractDiffTrunc 2 (1 / 2 : ℝ) v x + x ^ (1 / 2 : ℝ) * deriv v x

private lemma example5TruncOp_expand (v : ℝ → ℝ) {x : ℝ} (hx : 0 < x) :
    example5TruncOp v x =
      (1 / Real.sqrt (Real.pi * x)) * v x +
        (1 / Real.sqrt Real.pi + 1) * Real.sqrt x * deriv v x -
        (x * Real.sqrt x / (6 * Real.sqrt Real.pi)) * iteratedDeriv 2 v x := by
  dsimp only [example5TruncOp]
  rw [fractDiffTrunc_def, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one,
    rlDerivSeriesTerm_def, rlDerivSeriesTerm_def, rlDerivSeriesTerm_def]
  have hpi_ne : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hx_ne : Real.sqrt x ≠ 0 := (Real.sqrt_pos.mpr hx).ne'
  have hc0 : Ring.choose (1 / 2 : ℝ) 0 = 1 := Ring.choose_zero_right _
  have hc1 : Ring.choose (1 / 2 : ℝ) 1 = 1 / 2 := Ring.choose_one_right _
  have hc2 : Ring.choose (1 / 2 : ℝ) 2 = -1 / 8 := by
    rw [ring_choose_succ (1 / 2 : ℝ) 1, hc1]
    norm_num
  have hG1 : Real.Gamma ((0 : ℝ) - 1 / 2 + 1) = Real.sqrt Real.pi := by
    rw [show (0 : ℝ) - 1 / 2 + 1 = 1 / 2 by norm_num, Real.Gamma_one_half_eq]
  have hG3 : Real.Gamma ((1 : ℝ) - 1 / 2 + 1) = (1 / 2 : ℝ) * Real.sqrt Real.pi := by
    rw [show (1 : ℝ) - 1 / 2 + 1 = (1 / 2 : ℝ) + 1 by norm_num,
      Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq]
  have hG5 : Real.Gamma ((2 : ℝ) - 1 / 2 + 1) = (3 / 4 : ℝ) * Real.sqrt Real.pi := by
    rw [show (2 : ℝ) - 1 / 2 + 1 = (3 / 2 : ℝ) + 1 by norm_num,
      Real.Gamma_add_one (by norm_num),
      show (3 / 2 : ℝ) = (1 / 2 : ℝ) + 1 by norm_num,
      Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq]
    ring
  have hp0 : x ^ ((0 : ℝ) - 1 / 2) = (Real.sqrt x)⁻¹ := by
    rw [show (0 : ℝ) - 1 / 2 = -(1 / 2 : ℝ) by norm_num,
      Real.rpow_neg hx.le, ← Real.sqrt_eq_rpow]
  have hp1 : x ^ ((1 : ℝ) - 1 / 2) = Real.sqrt x := by
    rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow]
  have hp2 : x ^ ((2 : ℝ) - 1 / 2) = x * Real.sqrt x := by
    rw [show (2 : ℝ) - 1 / 2 = (1 : ℝ) + 1 / 2 by norm_num,
      Real.rpow_add hx, Real.rpow_one, ← Real.sqrt_eq_rpow]
  simp only [Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, iteratedDeriv_zero, iteratedDeriv_one]
  rw [hc0, hc1, hc2, hG1, hG3, hG5, hp0, hp1, hp2, ← Real.sqrt_eq_rpow,
    Real.sqrt_mul Real.pi_pos.le x]
  field_simp [hpi_ne, hx_ne]
  ring

private lemma example5TruncOp_add {v₁ v₂ : ℝ → ℝ} {x : ℝ} (hx : 0 < x)
    (hv₁ : ContDiffAt ℝ 2 v₁ x) (hv₂ : ContDiffAt ℝ 2 v₂ x) :
    example5TruncOp (fun t ↦ v₁ t + v₂ t) x = example5TruncOp v₁ x + example5TruncOp v₂ x := by
  have hd1 : deriv (fun t ↦ v₁ t + v₂ t) x = deriv v₁ x + deriv v₂ x :=
    deriv_add (hv₁.differentiableAt (by norm_num)) (hv₂.differentiableAt (by norm_num))
  have hd2 : iteratedDeriv 2 (fun t ↦ v₁ t + v₂ t) x =
      iteratedDeriv 2 v₁ x + iteratedDeriv 2 v₂ x :=
    iteratedDeriv_add hv₁ hv₂
  rw [example5TruncOp_expand _ hx, example5TruncOp_expand v₁ hx, example5TruncOp_expand v₂ hx,
    hd1, hd2]
  ring

private lemma example5TruncOp_const_mul (c : ℝ) (v : ℝ → ℝ) {x : ℝ} (hx : 0 < x) :
    example5TruncOp (fun t ↦ c * v t) x = c * example5TruncOp v x := by
  have hd1 : deriv (fun t ↦ c * v t) x = c * deriv v x := by
    rw [deriv_const_mul_field]
  have hd2 : iteratedDeriv 2 (fun t ↦ c * v t) x = c * iteratedDeriv 2 v x :=
    iteratedDeriv_const_mul_field c v
  rw [example5TruncOp_expand _ hx, example5TruncOp_expand v hx, hd1, hd2]
  ring

private lemma example5TruncOp_const (C : ℝ) {x : ℝ} (hx : 0 < x) :
    example5TruncOp (fun _ : ℝ ↦ C) x = C / Real.sqrt (Real.pi * x) := by
  have hd1 : deriv (fun _ : ℝ ↦ C) x = 0 := deriv_const x C
  have hd2 : iteratedDeriv 2 (fun _ : ℝ ↦ C) x = 0 := by
    rw [iteratedDeriv_succ]
    have hev : iteratedDeriv 1 (fun _ : ℝ ↦ C) = fun _ : ℝ ↦ 0 := by
      ext t
      rw [iteratedDeriv_one]
      exact deriv_const t C
    rw [hev]
    exact deriv_const x 0
  rw [example5TruncOp_expand _ hx, hd1, hd2]
  ring

private lemma example5TruncOp_rpow (r : ℝ) {x : ℝ} (hx : 0 < x) :
    example5TruncOp (fun t : ℝ ↦ t ^ r) x = example5IndicialPoly r * x ^ (r - 1 / 2) := by
  have hd1 : deriv (fun t : ℝ ↦ t ^ r) x = r * x ^ (r - 1) := by
    simpa using (Real.hasDerivAt_rpow_const (Or.inl hx.ne')).deriv
  have hd2 : iteratedDeriv 2 (fun t : ℝ ↦ t ^ r) x = r * (r - 1) * x ^ (r - 2) := by
    have h1 := iteratedDeriv_sub_rpow 2 (a := 0) (x := x) r hx
    simp only [sub_zero, Finset.prod_range_succ, Finset.prod_range_zero, Nat.cast_zero,
      Nat.cast_one, one_mul] at h1
    exact h1
  have hpi_ne : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hx_ne : Real.sqrt x ≠ 0 := (Real.sqrt_pos.mpr hx).ne'
  have hp0 : (Real.sqrt x)⁻¹ * x ^ r = x ^ (r - 1 / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hx.le, ← Real.rpow_add hx]
    congr 1
    ring
  have hp1 : Real.sqrt x * x ^ (r - 1) = x ^ (r - 1 / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hx]
    congr 1
    ring
  have hp2 : (x * Real.sqrt x) * x ^ (r - 2) = x ^ (r - 1 / 2) := by
    calc (x * Real.sqrt x) * x ^ (r - 2)
        = (x ^ (1 : ℝ) * x ^ (1 / 2 : ℝ)) * x ^ (r - 2) := by
          rw [Real.rpow_one, Real.sqrt_eq_rpow]
      _ = x ^ (r - 1 / 2) := by
          rw [← Real.rpow_add hx, ← Real.rpow_add hx]
          congr 1
          ring
  rw [example5TruncOp_expand _ hx, hd1, hd2, example5IndicialPoly_def,
    Real.sqrt_mul Real.pi_pos.le x]
  calc (1 / (Real.sqrt Real.pi * Real.sqrt x)) * x ^ r +
          (1 / Real.sqrt Real.pi + 1) * Real.sqrt x * (r * x ^ (r - 1)) -
          (x * Real.sqrt x / (6 * Real.sqrt Real.pi)) * (r * (r - 1) * x ^ (r - 2))
      = (1 / Real.sqrt Real.pi) * ((Real.sqrt x)⁻¹ * x ^ r) +
          ((1 / Real.sqrt Real.pi + 1) * r) * (Real.sqrt x * x ^ (r - 1)) -
          ((1 / (6 * Real.sqrt Real.pi)) * r * (r - 1)) * ((x * Real.sqrt x) * x ^ (r - 2)) := by
        field_simp [hpi_ne, hx_ne]
    _ = example5IndicialPoly r * x ^ (r - 1 / 2) := by
        rw [hp0, hp1, hp2, example5IndicialPoly_def]
        ring

private lemma example5TruncOp_log {x : ℝ} (hx : 0 < x) :
    example5TruncOp Real.log x =
      (Real.log x + 7 / 6) / Real.sqrt (Real.pi * x) + 1 / Real.sqrt x := by
  have hd1 : deriv Real.log x = x⁻¹ := Real.deriv_log x
  have hd2 : iteratedDeriv 2 Real.log x = -(x ^ (-2 : ℤ)) := by
    simpa [Nat.factorial_one] using iteratedDeriv_succ_log_real (k := 1) hx
  have hpi_ne : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hx_ne : Real.sqrt x ≠ 0 := (Real.sqrt_pos.mpr hx).ne'
  have hsq : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hx.le
  rw [example5TruncOp_expand _ hx, hd1, hd2, Real.sqrt_mul Real.pi_pos.le x]
  have hx2 : x ^ (-2 : ℤ) = (x * x)⁻¹ := by
    have h1 : x ^ (-2 : ℤ) = (x ^ (2 : ℕ))⁻¹ := zpow_neg x 2
    rw [h1, sq]
  rw [hx2]
  calc (1 / (Real.sqrt Real.pi * Real.sqrt x)) * Real.log x +
          (1 / Real.sqrt Real.pi + 1) * Real.sqrt x * x⁻¹ -
          (x * Real.sqrt x / (6 * Real.sqrt Real.pi)) * -((x * x)⁻¹)
      = (Real.log x + 7 / 6) / (Real.sqrt Real.pi * Real.sqrt x) +
          (Real.sqrt x * Real.sqrt x) / (Real.sqrt x * x) := by
        field_simp [hpi_ne, hx_ne, hx.ne']
        rw [Real.sq_sqrt hx.le]
        ring
    _ = (Real.log x + 7 / 6) / (Real.sqrt Real.pi * Real.sqrt x) + 1 / Real.sqrt x := by
        congr 1
        rw [hsq]
        field_simp [hx_ne, hx.ne']

/-- **Example 5 (2-parameter general solution of the 3-term truncated equation)**:
for all constants `c₁ c₂ : ℝ` and every `x > 0`,
`u(x) = (ln 4 - 7/6) + c₂ x^{r₂} + c₁ x^{r₁} + ln x`
is an exact solution to the 3-term truncated differential equation `\eqref{1.19}`
`fractDiffTrunc 2 (1 / 2) u x + x^{1/2} u'(x) = ln(4x) / √(π x) + 1 / √x`. -/
theorem example5_general_solution_solves_truncDE (c₁ c₂ : ℝ) {x : ℝ} (hx : 0 < x) :
    fractDiffTrunc 2 (1 / 2 : ℝ)
        (fun t : ℝ ↦ (Real.log 4 - 7 / 6) + c₂ * t ^ example5Root₂ +
          c₁ * t ^ example5Root₁ + Real.log t) x +
      x ^ (1 / 2 : ℝ) *
        deriv (fun t : ℝ ↦ (Real.log 4 - 7 / 6) + c₂ * t ^ example5Root₂ +
          c₁ * t ^ example5Root₁ + Real.log t) x =
      Real.log (4 * x) / Real.sqrt (Real.pi * x) + 1 / Real.sqrt x := by
  change example5TruncOp
      (fun t : ℝ ↦ (Real.log 4 - 7 / 6) + c₂ * t ^ example5Root₂ +
        c₁ * t ^ example5Root₁ + Real.log t) x = _
  have hcd0 : ContDiffAt ℝ 2 (fun _ : ℝ ↦ Real.log 4 - 7 / 6) x := contDiffAt_const
  have hcd2 : ContDiffAt ℝ 2 (fun t : ℝ ↦ c₂ * t ^ example5Root₂) x :=
    contDiffAt_const.mul (Real.contDiffAt_rpow_const_of_ne hx.ne')
  have hcd1 : ContDiffAt ℝ 2 (fun t : ℝ ↦ c₁ * t ^ example5Root₁) x :=
    contDiffAt_const.mul (Real.contDiffAt_rpow_const_of_ne hx.ne')
  have hcd_log : ContDiffAt ℝ 2 Real.log x :=
    (Real.contDiffAt_log (n := (2 : ℕ))).mpr hx.ne'
  rw [example5TruncOp_add hx ((hcd0.add hcd2).add hcd1) hcd_log,
    example5TruncOp_add hx (hcd0.add hcd2) hcd1,
    example5TruncOp_add hx hcd0 hcd2,
    example5TruncOp_const_mul c₂ _ hx,
    example5TruncOp_const_mul c₁ _ hx,
    example5TruncOp_const (Real.log 4 - 7 / 6) hx,
    example5TruncOp_rpow example5Root₂ hx,
    example5TruncOp_rpow example5Root₁ hx,
    example5TruncOp_log hx,
    example5IndicialPoly_root₂, example5IndicialPoly_root₁,
    zero_mul, mul_zero, zero_mul, mul_zero, add_zero, add_zero,
    Real.log_mul (by norm_num) hx.ne']
  ring

end Example5

end Papers.arxiv_2309_03207
