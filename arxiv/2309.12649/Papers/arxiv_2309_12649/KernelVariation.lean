module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Gabriela Ileana Sebe and Dan Lascu,
"On the ψ-mixing coefficients of Rényi-type maps", arXiv:2309.12649 (v1),
https://arxiv.org/abs/2309.12649. Original paper copyright (c) 2023 Gabriela Ileana Sebe
and Dan Lascu, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2309_12649.SecondIterateError

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Kernel Total Variation Bound and Proposition 4.1

Stieltjes integration-by-parts density difference bound
$|f^t_{N, n}(x) - \nu_N(x)| \le \log(N / (N - 1)) K_N \alpha^t_{N, n} \nu_N(x)$ and exponential
decay $\varepsilon_{N, n} \le \log(N / (N - 1)) K_N \frac{1}{N} \tilde{c}_N^{n - 2}$ for
$n \ge 2$, together with $\varepsilon_{N, n + 1} < 1$ for $n \ge 1$:

- `renyiKernelVariationSup`, `renyiKernelVariationSup_two`
- `Papers.arxiv_2309_12649.abs_renyiIterateDensity_sub_renyiDensity_le`,
  `renyiFutureError_one_le_const`, `renyiFutureError_le`,
  `renyiFutureError_two_lt_one`, `renyiFutureError_succ_lt_one`

## Source correspondence

In `arXiv:2309.12649v1`:
- Section 4, `Proposition 4.1` and eq. `(4.6)` (lines 927–1021):
  `renyiKernelVariationSup`, `renyiKernelVariationSup_two`,
  `abs_renyiIterateDensity_sub_renyiDensity_le`, `renyiFutureError_one_le_const`,
  `renyiFutureError_le`, `renyiFutureError_two_lt_one`, `renyiFutureError_succ_lt_one`.

## Formalization Notes

In `arXiv:2309.12649v1`, Section 4, `Proposition 4.1` (eq. `(4.6)`, lines 931–938) inherits the
initial bound $\delta_N$ and contraction rate $c_N$ from `Theorem 3.1` (where $\alpha^t_{N, 1} \le
1 / N$ and the sharp one-step contraction $\tilde{c}_N = \max(c_N, 1 / N)$ hold on all of $I$).
`renyiFutureError_le` uses the uniform factor $\frac{1}{N} \tilde{c}_N^{n - 2}$ (agreeing with
`c_N^{n - 2}` for $N \ge 7$, and correcting the `c_N^{n - 1}` exponent typo on line 935 to match
the proof at line 1017).
-/

public section

noncomputable section

open Filter Function MeasureTheory Set
open scoped unitInterval ENNReal NNReal Topology Interval

namespace Papers.arxiv_2309_12649

private lemma coe_lt_one_of_ne_one {x : I} (hx : x ≠ 1) : (x : ℝ) < 1 :=
  lt_of_le_of_ne x.2.2 fun h ↦ hx (Subtype.ext h)
private lemma zero_le_I (x : I) : (0 : I) ≤ x := Subtype.coe_le_coe.1 x.2.1
private lemma le_one_I (x : I) : x ≤ (1 : I) := Subtype.coe_le_coe.1 x.2.2
private lemma Iic_one_eq_univ : Set.Iic (1 : I) = Set.univ := by
  ext x; exact ⟨fun _ ↦ trivial, fun _ ↦ le_one_I x⟩
/-! ### 2. Kernel Total Variation Bound and Proposition 4.1 -/

/-- Constant $K_N := N + \frac{N^3}{(N - 1)^2} - (N - 1) \left[\frac{(2N - 1)N}{(N - 1)^2 + N^2} +
\frac{2N + 1}{2N}\right]$ from `Proposition 4.1` (eq. `(4.6)`, line 941). -/
@[nolint defsWithUnderscore]
def renyiKernelVariationSup (N : ℕ) : ℝ :=
  (N : ℝ) + (N : ℝ) ^ 3 / ((N : ℝ) - 1) ^ 2 -
    ((N : ℝ) - 1) * (((2 * (N : ℝ) - 1) * (N : ℝ)) / (((N : ℝ) - 1) ^ 2 + (N : ℝ) ^ 2) +
      (2 * (N : ℝ) + 1) / (2 * (N : ℝ)))
theorem renyiKernelVariationSup_def (N : ℕ) :
    renyiKernelVariationSup N =
      (N : ℝ) + (N : ℝ) ^ 3 / ((N : ℝ) - 1) ^ 2 -
        ((N : ℝ) - 1) * (((2 * (N : ℝ) - 1) * (N : ℝ)) / (((N : ℝ) - 1) ^ 2 + (N : ℝ) ^ 2) +
          (2 * (N : ℝ) + 1) / (2 * (N : ℝ))) := by rfl

/-- Exact evaluation $K_2 = 151 / 20 = 7.55$ (line 934). -/
theorem renyiKernelVariationSup_two : renyiKernelVariationSup 2 = 151 / 20 := by
  rw [renyiKernelVariationSup_def]; norm_num

private lemma kernelDenom_pos {N : ℕ} (hN : 2 ≤ N) {s x : ℝ}
    (hs : s ∈ Set.Icc (0 : ℝ) 1) (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    0 < (N : ℝ) - (1 - x) * (1 - s) := by
  have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hprod : (1 - x) * (1 - s) ≤ 1 * 1 :=
    mul_le_mul (by linarith [hx.1]) (by linarith [hs.1]) (by linarith [hs.2]) zero_le_one
  linarith

private lemma hasDerivAt_kernel {N : ℕ} (hN : 2 ≤ N) {x s : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    HasDerivAt (fun z : ℝ ↦ (N : ℝ) * ((N : ℝ) - 1 + z) / ((N : ℝ) - (1 - x) * (1 - z)) ^ 2)
      ((N : ℝ) * ((N : ℝ) - (1 - x) * (2 * (N : ℝ) - 1 + s)) /
        ((N : ℝ) - (1 - x) * (1 - s)) ^ 3) s := by
  have hden_pos : 0 < (N : ℝ) - (1 - x) * (1 - s) := kernelDenom_pos hN hs hx
  have hd1 : HasDerivAt (fun z : ℝ ↦ (N : ℝ) * ((N : ℝ) - 1 + z)) (N : ℝ) s := by
    have h1 : HasDerivAt (fun z : ℝ ↦ (N : ℝ) - 1 + z) 1 s := by
      simpa using (hasDerivAt_id s).const_add ((N : ℝ) - 1)
    simpa using _root_.HasDerivAt.const_mul (N : ℝ) h1
  have hd2 : HasDerivAt (fun z : ℝ ↦ ((N : ℝ) - (1 - x) * (1 - z)) ^ 2)
      (2 * ((N : ℝ) - (1 - x) * (1 - s)) * (1 - x)) s := by
    have h0 : HasDerivAt (fun z : ℝ ↦ 1 - z) (-1) s := by
      simpa using HasDerivAt.const_sub 1 (hasDerivAt_id s)
    have h1 : HasDerivAt (fun z : ℝ ↦ (N : ℝ) - (1 - x) * (1 - z)) (1 - x) s := by
      simpa using HasDerivAt.const_sub (N : ℝ) (_root_.HasDerivAt.const_mul (1 - x) h0)
    convert HasDerivAt.pow h1 2 using 1
    ring
  refine (HasDerivAt.div hd1 hd2 (pow_pos hden_pos 2).ne').congr_deriv ?_
  field_simp [hden_pos.ne']; ring

private lemma three_le_renyiKernelVariationSup {N : ℕ} (hN : 2 ≤ N) :
    3 ≤ renyiKernelVariationSup N := by
  have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hN_pos : (0 : ℝ) < N := by linarith
  have hN1_pos : (0 : ℝ) < (N : ℝ) - 1 := by linarith
  rw [renyiKernelVariationSup_def, ← sub_nonneg]
  have hq_pos : 0 < ((N : ℝ) - 1) ^ 2 + (N : ℝ) ^ 2 := by positivity
  let DEN : ℝ := 2 * (N : ℝ) * ((N : ℝ) - 1) ^ 2 * (((N : ℝ) - 1) ^ 2 + (N : ℝ) ^ 2)
  have hid : (N : ℝ) + (N : ℝ) ^ 3 / ((N : ℝ) - 1) ^ 2 -
      ((N : ℝ) - 1) * (((2 * (N : ℝ) - 1) * (N : ℝ)) / (((N : ℝ) - 1) ^ 2 + (N : ℝ) ^ 2) +
        (2 * (N : ℝ) + 1) / (2 * (N : ℝ))) - 3 =
      (16 * (N : ℝ) ^ 4 - 31 * (N : ℝ) ^ 3 + 25 * (N : ℝ) ^ 2 - 9 * (N : ℝ) + 1) / DEN := by
    have hD : DEN ≠ 0 := by dsimp [DEN]; positivity
    have hc1 : ((N : ℝ) ^ 3 / ((N : ℝ) - 1) ^ 2) * ((N : ℝ) - 1) ^ 2 = (N : ℝ) ^ 3 :=
      div_mul_cancel₀ _ (pow_ne_zero 2 hN1_pos.ne')
    have hc2 : (((2 * (N : ℝ) - 1) * (N : ℝ)) / (((N : ℝ) - 1) ^ 2 + (N : ℝ) ^ 2)) *
        (((N : ℝ) - 1) ^ 2 + (N : ℝ) ^ 2) = (2 * (N : ℝ) - 1) * (N : ℝ) :=
      div_mul_cancel₀ _ hq_pos.ne'
    have hc3 : ((2 * (N : ℝ) + 1) / (2 * (N : ℝ))) * (2 * (N : ℝ)) = 2 * (N : ℝ) + 1 :=
      div_mul_cancel₀ _ (by positivity)
    rw [eq_div_iff hD]
    dsimp [DEN]
    linear_combination 2 * (N : ℝ) * (((N : ℝ) - 1) ^ 2 + (N : ℝ) ^ 2) * hc1 -
      ((N : ℝ) - 1) * 2 * (N : ℝ) * ((N : ℝ) - 1) ^ 2 * hc2 -
      ((N : ℝ) - 1) * ((N : ℝ) - 1) ^ 2 * (((N : ℝ) - 1) ^ 2 + (N : ℝ) ^ 2) * hc3
  rw [hid]
  refine div_nonneg ?_ (by dsimp [DEN]; positivity)
  nlinarith [sq_nonneg ((N : ℝ) - 2)]

private lemma integral_abs_kernel_deriv_le {N : ℕ} (hN : 2 ≤ N) {x : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    (∫ s in (0 : ℝ)..(1 : ℝ),
      |(N : ℝ) * ((N : ℝ) - (1 - x) * (2 * (N : ℝ) - 1 + s)) /
        ((N : ℝ) - (1 - x) * (1 - s)) ^ 3|) ≤
      renyiKernelVariationSup N / (x + (N : ℝ) - 1) := by
  have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hN_pos : (0 : ℝ) < N := by linarith
  have hN1_pos : (0 : ℝ) < (N : ℝ) - 1 := by linarith
  have hxN_pos : 0 < x + (N : ℝ) - 1 := by linarith [hx.1]
  let K : ℝ → ℝ := fun s ↦
    (N : ℝ) * ((N : ℝ) - 1 + s) / ((N : ℝ) - (1 - x) * (1 - s)) ^ 2
  let K' : ℝ → ℝ := fun s ↦
    (N : ℝ) * ((N : ℝ) - (1 - x) * (2 * (N : ℝ) - 1 + s)) /
      ((N : ℝ) - (1 - x) * (1 - s)) ^ 3
  have hK_deriv : ∀ s ∈ Set.Icc (0 : ℝ) 1, HasDerivAt K (K' s) s :=
    fun s hs ↦ hasDerivAt_kernel hN hx hs
  have hK'_cont : ContinuousOn K' (Set.Icc (0 : ℝ) 1) := by
    refine (continuousOn_const.mul (continuousOn_const.sub
      (continuousOn_const.mul (continuousOn_const.add continuousOn_id)))).div
      (((continuousOn_const.sub (continuousOn_const.mul
        (continuousOn_const.sub continuousOn_id))).pow 3))
      fun s hs ↦ (pow_pos (kernelDenom_pos hN hs hx) 3).ne'
  have hK0 : K 0 = (N : ℝ) * ((N : ℝ) - 1) / (x + (N : ℝ) - 1) ^ 2 := by
    dsimp [K]; congr 1 <;> ring
  have hK1 : K 1 = 1 := by
    dsimp [K]; simp only [sub_self, mul_zero, sub_zero]; field_simp [hN_pos.ne']; ring
  have hKN_ge : 3 ≤ renyiKernelVariationSup N := three_le_renyiKernelVariationSup hN
  rw [le_div_iff₀ hxN_pos]
  by_cases hx_low : x < ((N : ℝ) - 1) / (2 * (N : ℝ) - 1)
  · have hK'_neg : ∀ s ∈ Set.Icc (0 : ℝ) 1, K' s ≤ 0 := fun s hs ↦ by
      dsimp [K']
      refine div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hN_pos.le ?_)
        (pow_nonneg (kernelDenom_pos hN hs hx).le 3)
      rw [lt_div_iff₀ (by linarith)] at hx_low
      have h1x : 0 ≤ 1 - x := by linarith [hx.2]
      have hmul : (1 - x) * (2 * (N : ℝ) - 1) ≤ (1 - x) * (2 * (N : ℝ) - 1 + s) :=
        mul_le_mul_of_nonneg_left (by linarith [hs.1]) h1x
      linarith
    have hcongr : Set.EqOn (fun s ↦ |K' s|) (fun s ↦ -K' s) (Set.uIcc 0 1) := fun s hs ↦ by
      rw [Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] at hs
      exact abs_of_nonpos (hK'_neg s hs)
    have hint : (∫ s in (0 : ℝ)..(1 : ℝ), |K' s|) = K 0 - K 1 := by
      rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_neg,
        intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun s hs ↦ hK_deriv s (Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1) ▸ hs))
          (hK'_cont.intervalIntegrable_of_Icc zero_le_one)]
      ring
    change (∫ s in (0 : ℝ)..(1 : ℝ), |K' s|) * (x + (N : ℝ) - 1) ≤ renyiKernelVariationSup N
    rw [hint, hK0, hK1]
    have hid : ((N : ℝ) * ((N : ℝ) - 1) / (x + (N : ℝ) - 1) ^ 2 - 1) * (x + (N : ℝ) - 1) =
        (N : ℝ) * ((N : ℝ) - 1) / (x + (N : ℝ) - 1) - (x + (N : ℝ) - 1) := by
      field_simp [hxN_pos.ne']
    rw [hid]
    have h1 : (N : ℝ) * ((N : ℝ) - 1) / (x + (N : ℝ) - 1) ≤ (N : ℝ) := by
      rw [div_le_iff₀ hxN_pos]; nlinarith [hx.1]
    linarith [hx.1]
  · push Not at hx_low
    have hx_pos : 0 < x := lt_of_lt_of_le (div_pos hN1_pos (by linarith)) hx_low
    by_cases hx_high : (1 / 2 : ℝ) < x
    · have hK'_pos : ∀ s ∈ Set.Icc (0 : ℝ) 1, 0 ≤ K' s := fun s hs ↦ by
        dsimp [K']
        refine div_nonneg (mul_nonneg hN_pos.le ?_)
          (pow_nonneg (kernelDenom_pos hN hs hx).le 3)
        have h1x : 0 ≤ 1 - x := by linarith [hx.2]
        have hmul : (1 - x) * (2 * (N : ℝ) - 1 + s) ≤ (1 - x) * (2 * (N : ℝ)) :=
          mul_le_mul_of_nonneg_left (by linarith [hs.2]) h1x
        nlinarith
      have hcongr : Set.EqOn (fun s ↦ |K' s|) K' (Set.uIcc 0 1) := fun s hs ↦ by
        rw [Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] at hs
        exact abs_of_nonneg (hK'_pos s hs)
      have hint : (∫ s in (0 : ℝ)..(1 : ℝ), |K' s|) = K 1 - K 0 := by
        rw [intervalIntegral.integral_congr hcongr,
          intervalIntegral.integral_eq_sub_of_hasDerivAt
            (fun s hs ↦ hK_deriv s (Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1) ▸ hs))
            (hK'_cont.intervalIntegrable_of_Icc zero_le_one)]
      change (∫ s in (0 : ℝ)..(1 : ℝ), |K' s|) * (x + (N : ℝ) - 1) ≤ renyiKernelVariationSup N
      rw [hint, hK1, hK0]
      have hid : (1 - (N : ℝ) * ((N : ℝ) - 1) / (x + (N : ℝ) - 1) ^ 2) * (x + (N : ℝ) - 1) =
          (x + (N : ℝ) - 1) - (N : ℝ) * ((N : ℝ) - 1) / (x + (N : ℝ) - 1) := by
        field_simp [hxN_pos.ne']
      rw [hid]
      have h1 : (N : ℝ) - 1 ≤ (N : ℝ) * ((N : ℝ) - 1) / (x + (N : ℝ) - 1) := by
        rw [le_div_iff₀ hxN_pos]; nlinarith [hx.2]
      linarith [hx.2]
    · push Not at hx_high
      have h1x_pos : 0 < 1 - x := by linarith
      let s₀ : ℝ := ((2 * (N : ℝ) - 1) * x - (N : ℝ) + 1) / (1 - x)
      have hs₀0 : 0 ≤ s₀ := by
        dsimp [s₀]
        refine div_nonneg ?_ h1x_pos.le
        rw [div_le_iff₀ (by linarith)] at hx_low
        linarith
      have hs₀1 : s₀ ≤ 1 := by
        dsimp [s₀]
        rw [div_le_one h1x_pos]
        nlinarith
      have hK'_pos : ∀ s ∈ Set.Icc (0 : ℝ) s₀, 0 ≤ K' s := fun s hs ↦ by
        dsimp [K']
        refine div_nonneg (mul_nonneg hN_pos.le ?_)
          (pow_nonneg (kernelDenom_pos hN ⟨hs.1, hs.2.trans hs₀1⟩ hx).le 3)
        have hs_le : s ≤ s₀ := hs.2
        dsimp [s₀] at hs_le
        rw [le_div_iff₀ h1x_pos] at hs_le
        linarith
      have hK'_neg : ∀ s ∈ Set.Icc s₀ 1, K' s ≤ 0 := fun s hs ↦ by
        dsimp [K']
        refine div_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_of_nonneg_of_nonpos hN_pos.le ?_)
          (pow_nonneg (kernelDenom_pos hN ⟨hs₀0.trans hs.1, hs.2⟩ hx).le 3)
        have hs_ge : s₀ ≤ s := hs.1
        dsimp [s₀] at hs_ge
        rw [div_le_iff₀ h1x_pos] at hs_ge
        linarith
      have hint_abs : IntervalIntegrable (fun s ↦ |K' s|) volume 0 1 :=
        (hK'_cont.abs).intervalIntegrable_of_Icc zero_le_one
      have hint1 : (∫ s in (0 : ℝ)..s₀, |K' s|) = K s₀ - K 0 := by
        have hcongr : Set.EqOn (fun s ↦ |K' s|) K' (Set.uIcc 0 s₀) := fun s hs ↦ by
          rw [Set.uIcc_of_le hs₀0] at hs
          exact abs_of_nonneg (hK'_pos s hs)
        rw [intervalIntegral.integral_congr hcongr,
          intervalIntegral.integral_eq_sub_of_hasDerivAt
            (fun s hs ↦ hK_deriv s (Set.Icc_subset_Icc le_rfl hs₀1 (Set.uIcc_of_le hs₀0 ▸ hs)))
            ((hK'_cont.mono (Set.Icc_subset_Icc le_rfl hs₀1)).intervalIntegrable_of_Icc hs₀0)]
      have hint2 : (∫ s in s₀..(1 : ℝ), |K' s|) = K s₀ - K 1 := by
        have hcongr : Set.EqOn (fun s ↦ |K' s|) (fun s ↦ -K' s) (Set.uIcc s₀ 1) := fun s hs ↦ by
          rw [Set.uIcc_of_le hs₀1] at hs
          exact abs_of_nonpos (hK'_neg s hs)
        rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_neg,
          intervalIntegral.integral_eq_sub_of_hasDerivAt
            (fun s hs ↦ hK_deriv s (Set.Icc_subset_Icc hs₀0 le_rfl (Set.uIcc_of_le hs₀1 ▸ hs)))
            ((hK'_cont.mono (Set.Icc_subset_Icc hs₀0 le_rfl)).intervalIntegrable_of_Icc hs₀1)]
        ring
      have hKs₀ : 2 * K s₀ = 1 / (2 * x * (1 - x)) := by
        dsimp [K, s₀]
        have hnum : (N : ℝ) - 1 + ((2 * (N : ℝ) - 1) * x - (N : ℝ) + 1) / (1 - x) =
            (N : ℝ) * x / (1 - x) := by field_simp [h1x_pos.ne']; ring
        have hden : (N : ℝ) - (1 - x) * (1 - ((2 * (N : ℝ) - 1) * x - (N : ℝ) + 1) / (1 - x)) =
            2 * (N : ℝ) * x := by field_simp [h1x_pos.ne']; ring
        rw [hnum, hden]
        field_simp [hN_pos.ne', hx_pos.ne', h1x_pos.ne']
      have hint_mid : (∫ s in (0 : ℝ)..(1 : ℝ), |K' s|) =
          1 / (2 * x * (1 - x)) - (N : ℝ) * ((N : ℝ) - 1) / (x + (N : ℝ) - 1) ^ 2 - 1 := by
        have hs₀_u : s₀ ∈ Set.uIcc (0 : ℝ) 1 := by
          rw [Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)]; exact ⟨hs₀0, hs₀1⟩
        rw [← intervalIntegral.integral_add_adjacent_intervals
            (hint_abs.mono_set (Set.uIcc_subset_uIcc_left hs₀_u))
            (hint_abs.mono_set (Set.uIcc_subset_uIcc_right hs₀_u)),
          hint1, hint2, hK0, hK1]
        linarith
      change (∫ s in (0 : ℝ)..(1 : ℝ), |K' s|) * (x + (N : ℝ) - 1) ≤ renyiKernelVariationSup N
      rw [hint_mid]
      have hid : (1 / (2 * x * (1 - x)) - (N : ℝ) * ((N : ℝ) - 1) / (x + (N : ℝ) - 1) ^ 2 - 1) *
          (x + (N : ℝ) - 1) =
          (x + (N : ℝ) - 1) / (2 * x * (1 - x)) -
            (N : ℝ) * ((N : ℝ) - 1) / (x + (N : ℝ) - 1) - (x + (N : ℝ) - 1) := by
        field_simp [hx_pos.ne', h1x_pos.ne', hxN_pos.ne']
      rw [hid, renyiKernelVariationSup_def]
      have hx_high2 : x ≤ (N : ℝ) / (2 * (N : ℝ) - 1) := by
        rw [le_div_iff₀ (by linarith)]; nlinarith
      have hterm1 : (x + (N : ℝ) - 1) / (2 * x * (1 - x)) ≤
          (N : ℝ) + (N : ℝ) ^ 3 / ((N : ℝ) - 1) ^ 2 := by
        have hx_top : x + (N : ℝ) - 1 ≤ (((N : ℝ) - 1) ^ 2 + (N : ℝ) ^ 2) / (2 * (N : ℝ) - 1) := by
          rw [le_div_iff₀ (by linarith)] at hx_high2
          rw [le_div_iff₀ (by linarith)]; linarith
        have hx_bot : 2 * (N : ℝ) * ((N : ℝ) - 1) / (2 * (N : ℝ) - 1) ^ 2 ≤ 2 * x * (1 - x) := by
          have h2Nm1 : 2 * (N : ℝ) - 1 ≠ 0 := by linarith
          have h1 : (N : ℝ) / (2 * (N : ℝ) - 1) - 1 / 2 = 1 / (2 * (2 * (N : ℝ) - 1)) := by
            have hc : ((N : ℝ) / (2 * (N : ℝ) - 1)) * (2 * (N : ℝ) - 1) = (N : ℝ) :=
              div_mul_cancel₀ _ h2Nm1
            rw [eq_div_iff (mul_ne_zero (by norm_num) h2Nm1)]
            linear_combination 2 * hc
          have h2 : 1 / 2 - ((N : ℝ) - 1) / (2 * (N : ℝ) - 1) = 1 / (2 * (2 * (N : ℝ) - 1)) := by
            have hc : (((N : ℝ) - 1) / (2 * (N : ℝ) - 1)) * (2 * (N : ℝ) - 1) = (N : ℝ) - 1 :=
              div_mul_cancel₀ _ h2Nm1
            rw [eq_div_iff (mul_ne_zero (by norm_num) h2Nm1)]
            linear_combination -2 * hc
          have hfar : |x - 1 / 2| ≤ 1 / (2 * (2 * (N : ℝ) - 1)) := by
            rw [abs_le]
            constructor <;> linarith
          have hsq : (x - 1 / 2) ^ 2 ≤ (1 / (2 * (2 * (N : ℝ) - 1))) ^ 2 := by
            have hpos_r : 0 < 1 / (2 * (2 * (N : ℝ) - 1)) := by
              exact div_pos zero_lt_one (by linarith)
            rw [← abs_of_pos hpos_r] at hfar
            exact sq_le_sq.2 hfar
          have h4 : 2 * (N : ℝ) * ((N : ℝ) - 1) / (2 * (N : ℝ) - 1) ^ 2 =
              1 / 2 - 2 * (1 / (2 * (2 * (N : ℝ) - 1))) ^ 2 := by
            field_simp [h2Nm1]; ring
          have h4x : 2 * x * (1 - x) = 1 / 2 - 2 * (x - 1 / 2) ^ 2 := by ring
          linarith
        have h2Nm1 : 2 * (N : ℝ) - 1 ≠ 0 := by linarith
        have h1 : (x + (N : ℝ) - 1) / (2 * x * (1 - x)) ≤
            ((((N : ℝ) - 1) ^ 2 + (N : ℝ) ^ 2) / (2 * (N : ℝ) - 1)) /
              (2 * (N : ℝ) * ((N : ℝ) - 1) / (2 * (N : ℝ) - 1) ^ 2) :=
          div_le_div₀ (div_nonneg (by positivity) (by linarith)) hx_top
            (div_pos (by positivity) (pow_pos (by linarith) 2)) hx_bot
        refine h1.trans ?_
        rw [← sub_nonneg]
        have hquot_eq : ((((N : ℝ) - 1) ^ 2 + (N : ℝ) ^ 2) / (2 * (N : ℝ) - 1)) /
            (2 * (N : ℝ) * ((N : ℝ) - 1) / (2 * (N : ℝ) - 1) ^ 2) =
            (((N : ℝ) - 1) ^ 2 + (N : ℝ) ^ 2) * (2 * (N : ℝ) - 1) /
              (2 * (N : ℝ) * ((N : ℝ) - 1)) := by
          rw [div_div_div_eq, sq (2 * (N : ℝ) - 1), ← mul_assoc,
            mul_comm (2 * (N : ℝ) - 1) (2 * (N : ℝ) * ((N : ℝ) - 1)),
            mul_div_mul_right _ _ h2Nm1]
        rw [hquot_eq]
        have hid1 : (N : ℝ) + (N : ℝ) ^ 3 / ((N : ℝ) - 1) ^ 2 -
            (((N : ℝ) - 1) ^ 2 + (N : ℝ) ^ 2) * (2 * (N : ℝ) - 1) /
              (2 * (N : ℝ) * ((N : ℝ) - 1)) =
            (6 * (N : ℝ) ^ 3 - 8 * (N : ℝ) ^ 2 + 5 * (N : ℝ) - 1) /
              (2 * (N : ℝ) * ((N : ℝ) - 1) ^ 2) := by
          field_simp [hN_pos.ne', hN1_pos.ne']; ring
        rw [hid1]
        refine div_nonneg ?_ (by positivity)
        nlinarith [sq_nonneg ((N : ℝ) - 2)]
      have hterm2 : ((N : ℝ) - 1) * (((2 * (N : ℝ) - 1) * (N : ℝ)) /
          (((N : ℝ) - 1) ^ 2 + (N : ℝ) ^ 2)) ≤
          (N : ℝ) * ((N : ℝ) - 1) / (x + (N : ℝ) - 1) := by
        have hx_top : x + (N : ℝ) - 1 ≤ (((N : ℝ) - 1) ^ 2 + (N : ℝ) ^ 2) / (2 * (N : ℝ) - 1) := by
          rw [le_div_iff₀ (by linarith)] at hx_high2
          rw [le_div_iff₀ (by linarith)]; linarith
        refine le_trans ?_ (div_le_div_of_nonneg_left (by positivity) hxN_pos hx_top)
        field_simp [hN_pos.ne']; exact le_rfl
      have hterm3 : ((N : ℝ) - 1) * ((2 * (N : ℝ) + 1) / (2 * (N : ℝ))) ≤ x + (N : ℝ) - 1 := by
        have hx_low2 : ((N : ℝ) - 1) / (2 * (N : ℝ)) ≤ x :=
          le_trans (div_le_div_of_nonneg_left hN1_pos.le (by linarith) (by linarith)) hx_low
        have hid3 : ((N : ℝ) - 1) * ((2 * (N : ℝ) + 1) / (2 * (N : ℝ))) =
            ((N : ℝ) - 1) / (2 * (N : ℝ)) + (N : ℝ) - 1 := by
          field_simp [hN_pos.ne']; ring
        linarith
      linarith

/-- Pointwise density difference bound (`Proposition 4.1`, lines 962–1018):
for all $2 \le N$, $n \in \mathbb{N}$, and $t, x \in I$,
$$\left|f^t_{N, n}(x) - \nu_N(x)\right| \le \log\left(\frac{N}{N - 1}\right) K_N \,
\alpha^t_{N, n} \, \nu_N(x).$$ -/
theorem abs_renyiIterateDensity_sub_renyiDensity_le {N : ℕ} (hN : 2 ≤ N) (n : ℕ) (t x : I) :
    |renyiIterateDensity N t n (x : ℝ) - renyiDensity N (x : ℝ)| ≤
      Real.log ((N : ℝ) / ((N : ℝ) - 1)) * renyiKernelVariationSup N *
        renyiStateError N t n * renyiDensity N (x : ℝ) := by
  have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hN_pos : (0 : ℝ) < N := by linarith
  have hN1_pos : (0 : ℝ) < (N : ℝ) - 1 := by linarith
  have hlog_pos : 0 < Real.log ((N : ℝ) / ((N : ℝ) - 1)) :=
    Real.log_pos ((one_lt_div hN1_pos).2 (by linarith))
  have := isProbabilityMeasure_renyiCondMeasure hN t
  have := isProbabilityMeasure_renyiMeasure hN
  let μ₁ : Measure I := (renyiCondMeasure N t).map (renyiState N t n)
  have : IsProbabilityMeasure μ₁ :=
    ⟨by rw [Measure.map_apply (measurable_renyiState N t n) MeasurableSet.univ,
      Set.preimage_univ, measure_univ]⟩
  let K : ℝ → ℝ := fun s ↦
    (N : ℝ) * ((N : ℝ) - 1 + s) / ((N : ℝ) - (1 - (x : ℝ)) * (1 - s)) ^ 2
  let K' : ℝ → ℝ := fun s ↦
    (N : ℝ) * ((N : ℝ) - (1 - (x : ℝ)) * (2 * (N : ℝ) - 1 + s)) /
      ((N : ℝ) - (1 - (x : ℝ)) * (1 - s)) ^ 3
  have hK_deriv : ∀ s ∈ Set.Icc (0 : ℝ) 1, HasDerivAt K (K' s) s :=
    fun s hs ↦ hasDerivAt_kernel hN x.2 hs
  have hK'_cont : ContinuousOn K' (Set.Icc (0 : ℝ) 1) := by
    refine (continuousOn_const.mul (continuousOn_const.sub
      (continuousOn_const.mul (continuousOn_const.add continuousOn_id)))).div
      (((continuousOn_const.sub (continuousOn_const.mul
        (continuousOn_const.sub continuousOn_id))).pow 3))
      fun s hs ↦ (pow_pos (kernelDenom_pos hN hs x.2) 3).ne'
  have hK_cont : ContinuousOn K (Set.Icc (0 : ℝ) 1) :=
    HasDerivAt.continuousOn fun s hs ↦ hK_deriv s hs
  have hK_int₁ : Integrable (fun s : I ↦ K (s : ℝ)) μ₁ :=
    (hK_cont.comp_continuous continuous_subtype_val fun s ↦ s.2).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hK_int₂ : Integrable (fun s : I ↦ K (s : ℝ)) (renyiMeasure N) :=
    (hK_cont.comp_continuous continuous_subtype_val fun s ↦ s.2).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have huniv_split : (Set.univ : Set I) = Set.Iio 1 ∪ {(1 : I)} := by
    ext s
    constructor
    · intro _
      rcases lt_or_eq_of_le (le_one_I s) with h | h
      · exact Or.inl h
      · exact Or.inr h
    · intro _; trivial
  have hdisj : Disjoint (Set.Iio (1 : I)) {(1 : I)} := Set.disjoint_singleton_right.2 (lt_irrefl _)
  have hK1 : K 1 = 1 := by
    dsimp [K]; simp only [sub_self, mul_zero, sub_zero]; field_simp [hN_pos.ne']; ring
  have hint_split₁ : (∫ s : I, K (s : ℝ) ∂μ₁) =
      (∫ s in Set.Iio (1 : I), K (s : ℝ) ∂μ₁) + μ₁.real {(1 : I)} := by
    rw [← setIntegral_univ, huniv_split, setIntegral_union hdisj (measurableSet_singleton _)
        hK_int₁.integrableOn hK_int₁.integrableOn, integral_singleton, smul_eq_mul,
      Set.Icc.coe_one, hK1, mul_one]
  have hint_split₂ : (∫ s : I, K (s : ℝ) ∂(renyiMeasure N)) =
      (∫ s in Set.Iio (1 : I), K (s : ℝ) ∂(renyiMeasure N)) +
        (renyiMeasure N).real {(1 : I)} := by
    rw [← setIntegral_univ, huniv_split, setIntegral_union hdisj (measurableSet_singleton _)
        hK_int₂.integrableOn hK_int₂.integrableOn, integral_singleton, smul_eq_mul,
      Set.Icc.coe_one, hK1, mul_one]
  have hatom₁ : μ₁.real (Set.Iio 1) + μ₁.real {(1 : I)} = 1 := by
    rw [← measureReal_union hdisj (measurableSet_singleton _), ← huniv_split, probReal_univ]
  have hatom₂ : (renyiMeasure N).real (Set.Iio 1) + (renyiMeasure N).real {(1 : I)} = 1 := by
    rw [← measureReal_union hdisj (measurableSet_singleton _), ← huniv_split, probReal_univ]
  have hibp := setIntegral_Iio_sub_eq_sub_integral_deriv (μ₁ := μ₁) (μ₂ := renyiMeasure N)
    hK_deriv hK'_cont 1
  rw [Set.Icc.coe_one, hK1, one_mul] at hibp
  have hdiff_eq : renyiIterateDensity N t n (x : ℝ) - renyiDensity N (x : ℝ) =
      -(∫ u in (0 : ℝ)..(1 : ℝ), K' u *
        (if hu : u ∈ Set.Icc (0 : ℝ) 1 then
          renyiStateCDF N t n ⟨u, hu⟩ - renyiCDF N ⟨u, hu⟩
        else 0)) := by
    rw [renyiIterateDensity_def, renyiDensity_eq_integral hN x.2]
    change (∫ s : I, K (s : ℝ) ∂μ₁) - (∫ s : I, K (s : ℝ) ∂(renyiMeasure N)) = _
    rw [hint_split₁, hint_split₂]
    have h1 : (∫ s in Set.Iio (1 : I), K (s : ℝ) ∂μ₁) -
        (∫ s in Set.Iio (1 : I), K (s : ℝ) ∂(renyiMeasure N)) =
        (μ₁.real (Set.Iio 1) - (renyiMeasure N).real (Set.Iio 1)) -
          ∫ u in (0 : ℝ)..(1 : ℝ), K' u *
            (if hu : u ∈ Set.Icc (0 : ℝ) 1 then
              μ₁.real (Set.Iio ⟨u, hu⟩) - (renyiMeasure N).real (Set.Iio ⟨u, hu⟩)
            else 0) := hibp
    have hcongr_u : ∀ u : ℝ,
        (if hu : u ∈ Set.Icc (0 : ℝ) 1 then
          μ₁.real (Set.Iio ⟨u, hu⟩) - (renyiMeasure N).real (Set.Iio ⟨u, hu⟩)
        else 0) =
        (if hu : u ∈ Set.Icc (0 : ℝ) 1 then
          renyiStateCDF N t n ⟨u, hu⟩ - renyiCDF N ⟨u, hu⟩
        else 0) := fun u ↦ by
      split_ifs with hu
      · dsimp [μ₁]
        rw [map_renyiState_real_Iio, renyiMeasure_real_Iio_eq_renyiCDF]
      · rfl
    simp_rw [hcongr_u] at h1
    linarith
  rw [hdiff_eq, abs_neg]
  have hdom : ∀ u ∈ Set.Ioc (0 : ℝ) (1 : ℝ),
      ‖K' u * (if hu : u ∈ Set.Icc (0 : ℝ) 1 then
        renyiStateCDF N t n ⟨u, hu⟩ - renyiCDF N ⟨u, hu⟩
      else 0)‖ ≤ |K' u| * renyiStateError N t n := fun u hu ↦ by
    have hu1 : u ∈ Set.Icc (0 : ℝ) 1 := ⟨hu.1.le, hu.2⟩
    rw [dite_eq_left hu1, Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_left (abs_renyiStateCDF_sub_renyiCDF_le hN t n ⟨u, hu1⟩)
      (abs_nonneg _)
  have hint_abs : IntervalIntegrable (fun u ↦ |K' u|) volume 0 1 :=
    (hK'_cont.abs).intervalIntegrable_of_Icc zero_le_one
  have hbound1 : |∫ u in (0 : ℝ)..(1 : ℝ), K' u *
      (if hu : u ∈ Set.Icc (0 : ℝ) 1 then
        renyiStateCDF N t n ⟨u, hu⟩ - renyiCDF N ⟨u, hu⟩
      else 0)| ≤
      (∫ u in (0 : ℝ)..(1 : ℝ), |K' u|) * renyiStateError N t n := by
    simpa [intervalIntegral.integral_mul_const] using
      intervalIntegral.norm_integral_le_of_norm_le zero_le_one (Eventually.of_forall hdom)
        (hint_abs.mul_const (renyiStateError N t n))
  have hbound2 : (∫ u in (0 : ℝ)..(1 : ℝ), |K' u|) ≤
      renyiKernelVariationSup N / ((x : ℝ) + (N : ℝ) - 1) :=
    integral_abs_kernel_deriv_le hN x.2
  have hν_eq : renyiKernelVariationSup N / ((x : ℝ) + (N : ℝ) - 1) =
      Real.log ((N : ℝ) / ((N : ℝ) - 1)) * renyiKernelVariationSup N * renyiDensity N (x : ℝ) := by
    rw [renyiDensity_def]
    have hxN_pos : 0 < (x : ℝ) + (N : ℝ) - 1 := by linarith [x.2.1]
    field_simp [hlog_pos.ne', hxN_pos.ne']
  refine hbound1.trans ?_
  calc
    (∫ u in (0 : ℝ)..(1 : ℝ), |K' u|) * renyiStateError N t n
      ≤ (renyiKernelVariationSup N / ((x : ℝ) + (N : ℝ) - 1)) * renyiStateError N t n :=
        mul_le_mul_of_nonneg_right hbound2 (renyiStateError_nonneg hN t n)
    _ = Real.log ((N : ℝ) / ((N : ℝ) - 1)) * renyiKernelVariationSup N *
          renyiStateError N t n * renyiDensity N (x : ℝ) := by
        rw [hν_eq]; ring

private lemma renyiKernelVariationSup_pos {N : ℕ} (hN : 2 ≤ N) :
    0 < renyiKernelVariationSup N := by
  linarith [three_le_renyiKernelVariationSup hN]

/-- First-step bound in `Proposition 4.1` (line 928): for every $2 \le N$,
$$\varepsilon_{N, 1} \le \log\left(\frac{N}{N - 1}\right) K_N.$$ -/
theorem renyiFutureError_one_le_const {N : ℕ} (hN : 2 ≤ N) :
    renyiFutureError N 1 ≤ Real.log ((N : ℝ) / ((N : ℝ) - 1)) * renyiKernelVariationSup N := by
  have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hN1_pos : (0 : ℝ) < (N : ℝ) - 1 := by linarith
  have hlog_pos : 0 < Real.log ((N : ℝ) / ((N : ℝ) - 1)) :=
    Real.log_pos ((one_lt_div hN1_pos).2 (by linarith))
  have hKN_pos : 0 < renyiKernelVariationSup N := renyiKernelVariationSup_pos hN
  rw [renyiFutureError_eq_renyiDensityError hN le_rfl]
  refine renyiDensityError_le_of_forall 1 fun t x ↦ ?_
  rw [Nat.sub_self]
  have hν_pos : 0 < renyiDensity N (x : ℝ) := by
    rw [renyiDensity_def]; exact div_pos (inv_pos.2 hlog_pos) (by linarith [x.2.1])
  rw [div_sub_one hν_pos.ne', abs_div, abs_of_pos hν_pos, div_le_iff₀ hν_pos]
  have h1 := abs_renyiIterateDensity_sub_renyiDensity_le hN 0 t x
  have hα_le : renyiStateError N t 0 ≤ 1 := by
    have := isProbabilityMeasure_renyiMeasure hN
    rw [renyiStateError_zero_eq hN t, renyiCDF_def]
    exact max_le measureReal_le_one (sub_le_self 1 measureReal_nonneg)
  calc
    |renyiIterateDensity N t 0 (x : ℝ) - renyiDensity N (x : ℝ)|
      ≤ Real.log ((N : ℝ) / ((N : ℝ) - 1)) * renyiKernelVariationSup N *
          renyiStateError N t 0 * renyiDensity N (x : ℝ) := h1
    _ ≤ Real.log ((N : ℝ) / ((N : ℝ) - 1)) * renyiKernelVariationSup N *
          1 * renyiDensity N (x : ℝ) := by
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hα_le (mul_nonneg hlog_pos.le hKN_pos.le)) hν_pos.le
    _ = Real.log ((N : ℝ) / ((N : ℝ) - 1)) * renyiKernelVariationSup N *
          renyiDensity N (x : ℝ) := by ring

/-- Exponential error bound (`Proposition 4.1`, eq. `(4.6)`, lines 930–939):
for every $2 \le N$ and $2 \le n$,
$$\varepsilon_{N, n} \le \log\left(\frac{N}{N - 1}\right) K_N \cdot
\frac{1}{N} \tilde{c}_N^{n - 2}.$$ -/
theorem renyiFutureError_le {N n : ℕ} (hN : 2 ≤ N) (hn : 2 ≤ n) :
    renyiFutureError N n ≤
      Real.log ((N : ℝ) / ((N : ℝ) - 1)) * renyiKernelVariationSup N *
        ((1 / (N : ℝ)) * (renyiUniformContractionRate N) ^ (n - 2)) := by
  have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hN1_pos : (0 : ℝ) < (N : ℝ) - 1 := by linarith
  have hlog_pos : 0 < Real.log ((N : ℝ) / ((N : ℝ) - 1)) :=
    Real.log_pos ((one_lt_div hN1_pos).2 (by linarith))
  have hKN_pos : 0 < renyiKernelVariationSup N := renyiKernelVariationSup_pos hN
  have hconst_nn : 0 ≤ Real.log ((N : ℝ) / ((N : ℝ) - 1)) * renyiKernelVariationSup N :=
    mul_nonneg hlog_pos.le hKN_pos.le
  rw [renyiFutureError_eq_renyiDensityError hN (by omega)]
  refine renyiDensityError_le_of_forall n fun t x ↦ ?_
  have hν_pos : 0 < renyiDensity N (x : ℝ) := by
    rw [renyiDensity_def]; exact div_pos (inv_pos.2 hlog_pos) (by linarith [x.2.1])
  rw [div_sub_one hν_pos.ne', abs_div, abs_of_pos hν_pos, div_le_iff₀ hν_pos]
  have h1 := abs_renyiIterateDensity_sub_renyiDensity_le hN (n - 1) t x
  have hα := renyiStateError_le hN (by omega : 1 ≤ n - 1) t
  rw [show (n - 1) - 1 = n - 2 by omega] at hα
  calc
    |renyiIterateDensity N t (n - 1) (x : ℝ) - renyiDensity N (x : ℝ)|
      ≤ Real.log ((N : ℝ) / ((N : ℝ) - 1)) * renyiKernelVariationSup N *
          renyiStateError N t (n - 1) * renyiDensity N (x : ℝ) := h1
    _ ≤ Real.log ((N : ℝ) / ((N : ℝ) - 1)) * renyiKernelVariationSup N *
          ((1 / (N : ℝ)) * (renyiUniformContractionRate N) ^ (n - 2)) *
          renyiDensity N (x : ℝ) := by
        have hstep := mul_le_mul_of_nonneg_left hα hconst_nn
        exact mul_le_mul_of_nonneg_right hstep hν_pos.le

/-- For every $2 \le N$, $\varepsilon_{N, 2} < 1$. -/
theorem renyiFutureError_two_lt_one {N : ℕ} (hN : 2 ≤ N) :
    renyiFutureError N 2 < 1 := by
  by_cases hN2 : N = 2
  · subst hN2
    rw [renyiFutureError_two_two_eq]
    have hpi : Real.pi < 3.1416 := Real.pi_lt_d4
    have hl2 : Real.log 2 < 0.6931471808 := Real.log_two_lt_d9
    have hpi_sq : Real.pi ^ 2 < 3.1416 ^ 2 := pow_lt_pow_left₀ hpi Real.pi_nonneg (by norm_num)
    nlinarith [Real.log_pos (by norm_num : (1 : ℝ) < 2)]
  · have hN3 : 3 ≤ N := by omega
    have hN3_r : (3 : ℝ) ≤ N := by exact_mod_cast hN3
    have hN_pos : (0 : ℝ) < N := by linarith
    have hN1_pos : (0 : ℝ) < (N : ℝ) - 1 := by linarith
    let L : ℝ := Real.log ((N : ℝ) / ((N : ℝ) - 1))
    have hL_pos : 0 < L := Real.log_pos ((one_lt_div hN1_pos).2 (by linarith))
    have hL_le : L ≤ 1 / ((N : ℝ) - 1) := by
      have hdiv : (N : ℝ) / ((N : ℝ) - 1) = 1 + 1 / ((N : ℝ) - 1) := by field_simp; ring
      dsimp [L]
      rw [hdiv]
      exact (Real.log_le_sub_one_of_pos (by positivity)).trans_eq (by ring)
    let ζN : ℝ := ∑' i : ℕ, if N ≤ i then 1 / (i : ℝ) ^ 2 else 0
    let ζN1 : ℝ := ∑' i : ℕ, if N + 1 ≤ i then 1 / (i : ℝ) ^ 2 else 0
    have hζN_nn : 0 ≤ ζN := tsum_nonneg fun _ ↦ by split_ifs <;> positivity
    have hζN1_nn : 0 ≤ ζN1 := tsum_nonneg fun _ ↦ by split_ifs <;> positivity
    have hζN_le : ζN ≤ 1 / ((N : ℝ) - 1) := tsum_inv_sq_ge_sub_one_le hN
    have hζN1_le : ζN1 ≤ 1 / (N : ℝ) := by
      simpa [ζN1, Nat.cast_add, add_sub_cancel_right] using
        tsum_inv_sq_ge_sub_one_le (M := N + 1) (by omega)
    have hNL : (N : ℝ) * L ≤ 3 / 2 := by
      calc
        (N : ℝ) * L ≤ (N : ℝ) * (1 / ((N : ℝ) - 1)) :=
          mul_le_mul_of_nonneg_left hL_le hN_pos.le
        _ ≤ 3 / 2 := by
          rw [mul_one_div, div_le_div_iff₀ hN1_pos zero_lt_two]
          linarith
    rw [renyiFutureError_two_eq hN, max_lt_iff]
    change |((1 + ((N : ℝ) - 1) ^ 2 * ζN) * L - 1)| < 1 ∧
      |((1 + (N : ℝ) ^ 2 * ζN1 - (N : ℝ) * ζN) * L - 1)| < 1
    constructor
    · rw [abs_lt]
      have hmul : ((N : ℝ) - 1) ^ 2 * ζN ≤ (N : ℝ) - 1 :=
        (mul_le_mul_of_nonneg_left hζN_le (sq_nonneg _)).trans_eq (by field_simp)
      have h1 : (1 + ((N : ℝ) - 1) ^ 2 * ζN) * L ≤ (N : ℝ) * L :=
        mul_le_mul_of_nonneg_right (by linarith) hL_pos.le
      have hpos : 0 < (1 + ((N : ℝ) - 1) ^ 2 * ζN) * L :=
        mul_pos (by positivity) hL_pos
      constructor <;> linarith
    · rw [abs_lt]
      have hrec : ζN = 1 / (N : ℝ) ^ 2 + ζN1 := hurwitz_two_succ N (by omega)
      have hterm : 1 + (N : ℝ) ^ 2 * ζN1 - (N : ℝ) * ζN =
          1 - 1 / (N : ℝ) + (N : ℝ) * ((N : ℝ) - 1) * ζN1 := by
        rw [hrec]; field_simp
      rw [hterm]
      have h1N : 1 / (N : ℝ) < 1 := (div_lt_one hN_pos).2 (by linarith)
      have hcoeff_pos : 0 < 1 - 1 / (N : ℝ) + (N : ℝ) * ((N : ℝ) - 1) * ζN1 := by
        have hnn : 0 ≤ (N : ℝ) * ((N : ℝ) - 1) * ζN1 := by positivity
        linarith
      have hmul : (N : ℝ) * ((N : ℝ) - 1) * ζN1 ≤ (N : ℝ) - 1 :=
        (mul_le_mul_of_nonneg_left hζN1_le (by positivity)).trans_eq (by field_simp)
      have hcoeff_le : 1 - 1 / (N : ℝ) + (N : ℝ) * ((N : ℝ) - 1) * ζN1 ≤ (N : ℝ) := by
        have hnn : 0 ≤ 1 / (N : ℝ) := by positivity
        linarith
      have h2 : (1 - 1 / (N : ℝ) + (N : ℝ) * ((N : ℝ) - 1) * ζN1) * L ≤ (N : ℝ) * L :=
        mul_le_mul_of_nonneg_right hcoeff_le hL_pos.le
      have hpos : 0 < (1 - 1 / (N : ℝ) + (N : ℝ) * ((N : ℝ) - 1) * ζN1) * L :=
        mul_pos hcoeff_pos hL_pos
      constructor <;> linarith

/-- For every $2 \le N$ and $1 \le n$, $\varepsilon_{N, n + 1} < 1$. -/
theorem renyiFutureError_succ_lt_one {N n : ℕ} (hN : 2 ≤ N) (hn : 1 ≤ n) :
    renyiFutureError N (n + 1) < 1 :=
  (renyiFutureError_antitone hN (by norm_num) (by omega)).trans_lt (renyiFutureError_two_lt_one hN)

end Papers.arxiv_2309_12649
end
