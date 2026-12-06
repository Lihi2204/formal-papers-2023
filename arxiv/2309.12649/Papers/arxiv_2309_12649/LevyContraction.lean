module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Gabriela Ileana Sebe and Dan Lascu,
"On the ψ-mixing coefficients of Rényi-type maps", arXiv:2309.12649 (v1),
https://arxiv.org/abs/2309.12649. Original paper copyright (c) 2023 Gabriela Ileana Sebe
and Dan Lascu, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2309_12649.TransProbVariation

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Lévy-Type Contraction and Exponential Convergence Estimates

One-step contraction $\alpha^t_{N, n+1} \le \tilde{c}_N \alpha^t_{N, n}$ (with
$\tilde{c}_N = \max(c_N, 1 / N) < 1$, agreeing with $1 / N$ for $2 \le N \le 6$ and $c_N$ for
$N \ge 7$), the sharp initial bound $\alpha^t_{N, 1} \le 1 / N$, and the exponential convergence
estimates for $G^t_{N, n} - G_N$ and $F^t_{N, n} - G_N$:

1. **Contraction rates and one-step inequality**: $0 < c_N \le \tilde{c}_N < 1$ for all $N \ge 2$,
   $\tilde{c}_N = 1 / N$ for $2 \le N \le 6$, $\tilde{c}_N = c_N$ for $N \ge 7$, and
   $\alpha^t_{N, n+1} \le \tilde{c}_N \alpha^t_{N, n}$ for $n \ge 1$.
2. **Initial error and main convergence theorem**: $\alpha^t_{N, 1} \le 1 / N$ for all $t \in I$,
   yielding $|G^t_{N, n}(x) - G_N(x)| \le \frac{1}{N} \tilde{c}_N^{n-1}$ and
   $|F^t_{N, n}(x) - G_N(x)| \le \beta_N \frac{1}{N} \tilde{c}_N^{n-1}$ for all $n \ge 1$.

## Main declarations

- `Papers.arxiv_2309_12649.renyiContractionRate_pos`,
  `Papers.arxiv_2309_12649.renyiContractionRate_lt_one`,
  `Papers.arxiv_2309_12649.renyiContractionRate_le_renyiUniformContractionRate`,
  `Papers.arxiv_2309_12649.one_div_le_renyiUniformContractionRate`,
  `Papers.arxiv_2309_12649.renyiUniformContractionRate_pos`,
  `Papers.arxiv_2309_12649.renyiUniformContractionRate_lt_one`,
  `Papers.arxiv_2309_12649.renyiUniformContractionRate_eq_one_div_of_le_six`,
  `Papers.arxiv_2309_12649.renyiUniformContractionRate_eq_of_seven_le`,
  `Papers.arxiv_2309_12649.renyiStateError_succ_le`,
  `Papers.arxiv_2309_12649.renyiStateError_one_le`
- `Papers.arxiv_2309_12649.renyiStateError_le`,
  `Papers.arxiv_2309_12649.abs_renyiStateCDF_sub_renyiCDF_le_pow`,
  `Papers.arxiv_2309_12649.abs_renyiIterateCDF_sub_renyiCDF_le_pow`

## Source correspondence

In `arXiv:2309.12649v1`:
- Section 3, eq. `(3.16)` (lines 708–726): `renyiContractionRate_pos`,
  `renyiContractionRate_lt_one`, `renyiUniformContractionRate_pos`,
  `renyiUniformContractionRate_lt_one`, `renyiStateError_succ_le`.
- Section 3, eq. `(3.17)` and Appendix A (lines 749–755, 1281–1300): `renyiStateError_one_le`.
- Section 3, `Theorem 3.1` (lines 525–554, 757–770): `renyiStateError_le`,
  `abs_renyiStateCDF_sub_renyiCDF_le_pow`, `abs_renyiIterateCDF_sub_renyiCDF_le_pow`.

## Formalization Notes

In `arXiv:2309.12649v1`, Section 3 (`Theorem 3.1`, lines 529–546; eq. `(3.16)`, line 709;
eq. `(3.17)`, lines 750–755; Appendix A, lines 1281–1300):
1. Lines 709 and 750 restrict the suprema for $\alpha^t_{N, n+1} / \alpha^t_{N, n}$ and
   $\alpha^t_{N, 1}$ to points $1 - N / (i + 1 + \theta)$ with $i \ge N$ and $\theta \in [0, 1)$,
   which only covers $[1 / (N + 1), 1)$ and omits $[0, 1 / (N + 1))$. On $[0, 1 / (N + 1))$, the
   one-step transition bound is $1 / N$, yielding the sharp uniform contraction rate
   $\tilde{c}_N = \max(c_N, 1 / N)$ across all of $I$ (equal to $1 / N$ for $2 \le N \le 6$ and
   to $c_N$ for $N \ge 7$); at $t = 0$ and any $s \in (0, 1 / (N + 1))$, $G^0_{N, 1}(s) =
   \rho^0_N(a_1 = N) = 1 / N$, so $\alpha^0_{N, 1} \ge 1 / N > \delta_N$ for every $N \ge 2$
   (for instance at $N = 2$, $1 / 2 > 2 / 3 - \log(4 / 3) / \log 2 \approx 0.25163$). On all of
   $I$ the sharp uniform bounds are $\alpha^t_{N, n+1} \le \tilde{c}_N \alpha^t_{N, n}$
   (`renyiStateError_succ_le`) and $\alpha^t_{N, 1} \le 1 / N$ (`renyiStateError_one_le`).
2. For $N = 2$, the decimal truncations $0.171$, $0.251$, and $0.348$ in `Theorem 3.1`
   slightly underestimate $\beta_2 = 3 - 2\sqrt{2} \approx 0.17157$, $\delta_2 \approx 0.25163$,
   and $c_2 = 9 - 1 / 6 - 6\sqrt{2} \approx 0.34805$. Exact symbolic constants are used here.
-/

public section

noncomputable section

open Filter Function MeasureTheory Set
open scoped unitInterval ENNReal NNReal Topology Interval

namespace Papers.arxiv_2309_12649

private lemma zero_le_I (x : I) : (0 : I) ≤ x := Subtype.coe_le_coe.1 x.2.1
private lemma le_one_I (x : I) : x ≤ (1 : I) := Subtype.coe_le_coe.1 x.2.2
private lemma coe_lt_one_of_ne_one {x : I} (hx : x ≠ 1) : (x : ℝ) < 1 :=
  lt_of_le_of_ne x.2.2 fun h ↦ hx (Subtype.ext h)
private lemma ne_one_of_coe_lt_one {x : I} (h : (x : ℝ) < 1) : x ≠ 1 :=
  fun hx ↦ by rw [hx] at h; exact lt_irrefl (1 : ℝ) h
private lemma Iic_one_eq_univ : Set.Iic (1 : I) = Set.univ := by
  ext x; exact ⟨fun _ ↦ trivial, fun _ ↦ le_one_I x⟩

/-! ### 2. Contraction Rate Bounds and One-Step Contraction -/

/-- For every $2 \le N$, the contraction factor $c_N$ is strictly positive. -/
theorem renyiContractionRate_pos {N : ℕ} (hN : 2 ≤ N) : 0 < renyiContractionRate N := by
  rcases eq_or_lt_of_le hN with rfl | hN3
  · rw [renyiContractionRate_two]
    have hsq2 : Real.sqrt 2 < 141422 / 100000 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 141422 / 100000)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    linarith
  · rw [renyiContractionRate_of_ne_two (by omega), renyiKernelSup_def]
    have hN3R : (3 : ℝ) ≤ N := by exact_mod_cast hN3
    have hsq_lt : Real.sqrt ((N : ℝ) * ((N : ℝ) - 1)) < (N : ℝ) - 1 / 2 := by
      rw [← Real.sqrt_sq (by linarith : 0 ≤ (N : ℝ) - 1 / 2)]
      exact Real.sqrt_lt_sqrt (mul_nonneg (by linarith) (by linarith)) (by nlinarith)
    have hfrac : 0 < ((N : ℝ) - 1) / ((N : ℝ) * ((N : ℝ) + 1)) :=
      div_pos (by linarith) (mul_pos (by linarith) (by linarith))
    linarith

/-- For every $2 \le N$, $c_N < 1$ (and in fact $c_N < 3 / 8$ for $N \ge 3$). -/
theorem renyiContractionRate_lt_one {N : ℕ} (hN : 2 ≤ N) : renyiContractionRate N < 1 := by
  rcases eq_or_lt_of_le hN with rfl | hN3
  · rw [renyiContractionRate_two]
    have h1 : (0 : ℝ) ≤ (7 / 5) ^ 2 := by norm_num
    have h2 : ((7 / 5 : ℝ) ^ 2) < 2 := by norm_num
    have hsq2 : 7 / 5 < Real.sqrt 2 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 7 / 5)]
      exact Real.sqrt_lt_sqrt h1 h2
    linarith
  · rw [renyiContractionRate_of_ne_two (by omega), renyiKernelSup_def]
    have hN3R : (3 : ℝ) ≤ N := by exact_mod_cast hN3
    let a : ℝ := (N : ℝ) - 1 / 2 - 1 / (8 * ((N : ℝ) - 1))
    have ha_pos : 0 < a := by
      dsimp [a]
      have : 1 / (8 * ((N : ℝ) - 1)) ≤ 1 / 16 := by
        rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
      linarith
    have ha_lt : a < Real.sqrt ((N : ℝ) * ((N : ℝ) - 1)) := by
      rw [← Real.sqrt_sq ha_pos.le]
      refine Real.sqrt_lt_sqrt (sq_nonneg a) ?_
      dsimp [a]
      have hN1_ne : (N : ℝ) - 1 ≠ 0 := by linarith
      rw [← sub_pos]
      have hid : (N : ℝ) * ((N : ℝ) - 1) -
          ((N : ℝ) - 1 / 2 - 1 / (8 * ((N : ℝ) - 1))) ^ 2 =
          (8 * ((N : ℝ) - 1) - 1) / (64 * ((N : ℝ) - 1) ^ 2) := by field_simp; ring
      rw [hid]
      exact div_pos (by linarith) (mul_pos (by norm_num) (sq_pos_of_pos (by linarith)))
    have hβ : 2 * (N : ℝ) - 1 - 2 * Real.sqrt ((N : ℝ) * ((N : ℝ) - 1)) < 1 / 4 := by
      have h1 : 1 / (4 * ((N : ℝ) - 1)) ≤ 1 / 8 := by
        rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
      have h2 : 2 * (N : ℝ) - 1 - 2 * a = 1 / (4 * ((N : ℝ) - 1)) := by
        dsimp [a]; field_simp; ring
      linarith
    have hfrac : ((N : ℝ) - 1) / ((N : ℝ) * ((N : ℝ) + 1)) < 1 / 4 := by
      rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    linarith

/-- For every $N$, $c_N \le \tilde{c}_N = \max(c_N, 1 / N)$. -/
theorem renyiContractionRate_le_renyiUniformContractionRate (N : ℕ) :
    renyiContractionRate N ≤ renyiUniformContractionRate N := by
  rw [renyiUniformContractionRate_def]
  exact le_max_left _ _

/-- For every $N$, $1 / N \le \tilde{c}_N = \max(c_N, 1 / N)$. -/
theorem one_div_le_renyiUniformContractionRate (N : ℕ) :
    1 / (N : ℝ) ≤ renyiUniformContractionRate N := by
  rw [renyiUniformContractionRate_def]
  exact le_max_right _ _

/-- For every $2 \le N$, $0 < \tilde{c}_N$. -/
theorem renyiUniformContractionRate_pos {N : ℕ} (hN : 2 ≤ N) :
    0 < renyiUniformContractionRate N :=
  (renyiContractionRate_pos hN).trans_le (renyiContractionRate_le_renyiUniformContractionRate N)

/-- For every $2 \le N$, $\tilde{c}_N < 1$. -/
theorem renyiUniformContractionRate_lt_one {N : ℕ} (hN : 2 ≤ N) :
    renyiUniformContractionRate N < 1 := by
  rw [renyiUniformContractionRate_def]
  have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  exact max_lt (renyiContractionRate_lt_one hN) ((div_lt_one (by linarith)).2 (by linarith))

/-- For $2 \le N \le 6$, $c_N < 1 / N$. -/
theorem renyiContractionRate_lt_one_div_of_le_six {N : ℕ} (hN : 2 ≤ N) (hN6 : N ≤ 6) :
    renyiContractionRate N < 1 / (N : ℝ) := by
  rcases eq_or_lt_of_le hN with rfl | hN3
  · rw [renyiContractionRate_two]
    have hsq2 : 7 / 5 < Real.sqrt 2 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 7 / 5)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    norm_num; linarith
  · rw [renyiContractionRate_of_ne_two (by omega), renyiKernelSup_def]
    have hN3R : (3 : ℝ) ≤ N := by exact_mod_cast hN3
    have hden_pos : 0 < (N : ℝ) * ((N : ℝ) + 1) := by positivity
    let L : ℝ := 2 * (N : ℝ) - 1 - 2 / ((N : ℝ) * ((N : ℝ) + 1))
    have hL_pos : 0 < L := by
      have hdiv_lt : 2 / ((N : ℝ) * ((N : ℝ) + 1)) < 1 := by
        rw [div_lt_one hden_pos]; nlinarith
      dsimp [L]; linarith
    have hL_lt : L < 2 * Real.sqrt ((N : ℝ) * ((N : ℝ) - 1)) := by
      rw [← Real.sqrt_sq hL_pos.le]
      have h4 : 2 * Real.sqrt ((N : ℝ) * ((N : ℝ) - 1)) =
          Real.sqrt (4 * ((N : ℝ) * ((N : ℝ) - 1))) := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_mul (sq_nonneg 2),
          Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
      rw [h4, Real.sqrt_lt_sqrt_iff (sq_nonneg _), ← sub_pos]
      have hid : 4 * ((N : ℝ) * ((N : ℝ) - 1)) - L ^ 2 =
          ((N : ℝ) * ((N : ℝ) + 1) * (7 * (N : ℝ) - (N : ℝ) ^ 2 - 4) - 4) /
            ((N : ℝ) ^ 2 * ((N : ℝ) + 1) ^ 2) := by
        dsimp [L]; field_simp; ring
      rw [hid]
      refine div_pos ?_ (by positivity)
      have hcases : N = 3 ∨ N = 4 ∨ N = 5 ∨ N = 6 := by omega
      rcases hcases with rfl | rfl | rfl | rfl <;> norm_num
    have hfrac_id : ((N : ℝ) - 1) / ((N : ℝ) * ((N : ℝ) + 1)) + 2 / ((N : ℝ) * ((N : ℝ) + 1)) =
        1 / (N : ℝ) := by
      field_simp; ring
    dsimp [L] at hL_lt
    linarith

/-- For $2 \le N \le 6$, $\tilde{c}_N = 1 / N$. -/
theorem renyiUniformContractionRate_eq_one_div_of_le_six {N : ℕ} (hN : 2 ≤ N) (hN6 : N ≤ 6) :
    renyiUniformContractionRate N = 1 / (N : ℝ) := by
  rw [renyiUniformContractionRate_def]
  exact max_eq_right (renyiContractionRate_lt_one_div_of_le_six hN hN6).le

/-- For $7 \le N$, $1 / N \le c_N$. -/
theorem one_div_le_renyiContractionRate_of_seven_le {N : ℕ} (hN : 7 ≤ N) :
    1 / (N : ℝ) ≤ renyiContractionRate N := by
  rw [renyiContractionRate_of_ne_two (by omega), renyiKernelSup_def]
  have hN7R : (7 : ℝ) ≤ N := by exact_mod_cast hN
  have hden_pos : 0 < (N : ℝ) * ((N : ℝ) + 1) := by positivity
  let L : ℝ := 2 * (N : ℝ) - 1 - 2 / ((N : ℝ) * ((N : ℝ) + 1))
  have hL_pos : 0 < L := by
    have hdiv_lt : 2 / ((N : ℝ) * ((N : ℝ) + 1)) < 1 := by
      rw [div_lt_one hden_pos]; nlinarith
    dsimp [L]; linarith
  have hsq_le : 2 * Real.sqrt ((N : ℝ) * ((N : ℝ) - 1)) ≤ L := by
    have h4 : 2 * Real.sqrt ((N : ℝ) * ((N : ℝ) - 1)) =
        Real.sqrt (4 * ((N : ℝ) * ((N : ℝ) - 1))) := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_mul (sq_nonneg 2),
        Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    rw [h4, ← Real.sqrt_sq hL_pos.le]
    refine Real.sqrt_le_sqrt ?_
    rw [← sub_nonneg]
    have hid : L ^ 2 - 4 * ((N : ℝ) * ((N : ℝ) - 1)) =
        ((N : ℝ) * ((N : ℝ) + 1) * ((N : ℝ) ^ 2 - 7 * (N : ℝ) + 4) + 4) /
          ((N : ℝ) ^ 2 * ((N : ℝ) + 1) ^ 2) := by
      dsimp [L]; field_simp; ring
    rw [hid]
    refine div_nonneg ?_ (by positivity)
    have hquad : 0 ≤ (N : ℝ) ^ 2 - 7 * (N : ℝ) + 4 := by nlinarith
    nlinarith
  have hfrac_id : ((N : ℝ) - 1) / ((N : ℝ) * ((N : ℝ) + 1)) + 2 / ((N : ℝ) * ((N : ℝ) + 1)) =
      1 / (N : ℝ) := by
    field_simp; ring
  dsimp [L] at hsq_le
  linarith

/-- For $7 \le N$, $\tilde{c}_N = c_N$. -/
theorem renyiUniformContractionRate_eq_of_seven_le {N : ℕ} (hN : 7 ≤ N) :
    renyiUniformContractionRate N = renyiContractionRate N := by
  rw [renyiUniformContractionRate_def]
  exact max_eq_left (one_div_le_renyiContractionRate_of_seven_le hN)

/-- Uniform one-step contraction across all of $I$: for $2 \le N$, $t \in I$, and $1 \le n$,
$\alpha^t_{N, n+1} \le \tilde{c}_N \cdot \alpha^t_{N, n}$. -/
theorem renyiStateError_succ_le {N n : ℕ} (hN : 2 ≤ N) (hn : 1 ≤ n) (t : I) :
    renyiStateError N t (n + 1) ≤ renyiUniformContractionRate N * renyiStateError N t n := by
  have := isProbabilityMeasure_renyiCondMeasure hN t
  have := isProbabilityMeasure_renyiMeasure hN
  have : IsProbabilityMeasure ((renyiCondMeasure N t).map (renyiState N t n)) :=
    ⟨by rw [Measure.map_apply (measurable_renyiState N t n) MeasurableSet.univ,
      Set.preimage_univ, measure_univ]⟩
  have hN1 : 1 ≤ N := Nat.one_le_of_lt hN
  have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  refine renyiStateError_le_of_forall t (n + 1) fun s ↦ ?_
  by_cases hs1 : s = 1
  · subst hs1
    have hG1 : renyiCDF N 1 = 1 := by
      rw [renyiCDF_def, Iic_one_eq_univ, probReal_univ]
    have hGtn1 : renyiStateCDF N t (n + 1) 1 = 1 := by
      have hae : renyiState N t (n + 1) ⁻¹' Set.Iio (1 : I) =ᵐ[renyiCondMeasure N t] Set.univ := by
        rw [eventuallyEqSet_iff]
        have hne1 : ∀ᵐ u ∂(renyiCondMeasure N t), u ≠ (1 : I) := by
          change (renyiCondMeasure N t) {u : I | ¬u ≠ (1 : I)} = 0; simp [measure_singleton]
        filter_upwards [hne1] with u hu1
        simp only [Set.mem_preimage, Set.mem_Iio, Set.mem_univ, iff_true, ← Subtype.coe_lt_coe,
          Set.Icc.coe_one]
        rw [renyiState_succ, renyiDigit_eq_coe_renyiNatDigit N (Or.inl hu1), renyiExtBranch_coe]
        exact coe_renyiBranch_lt_one hN1 (le_renyiNatDigit hN1 (Or.inl hu1)) _
      rw [renyiStateCDF_def, measureReal_def, measure_congr hae, ← measureReal_def, probReal_univ]
    rw [hG1, hGtn1, sub_self, abs_zero]
    exact mul_nonneg (renyiUniformContractionRate_pos hN).le (renyiStateError_nonneg hN t n)
  · have hs1R : (s : ℝ) < 1 := coe_lt_one_of_ne_one hs1
    by_cases hs_low : (s : ℝ) < 1 / ((N : ℝ) + 1)
    · have hN1_pos : (0 : ℝ) < (N : ℝ) + 1 := by linarith
      have hlt1 : ((N : ℝ) + 1) * (s : ℝ) < 1 := by
        linarith [(lt_div_iff₀ hN1_pos).1 hs_low]
      have hθ_mem : (N : ℝ) / (1 - (s : ℝ)) - (N : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by
        have h1s_pos : 0 < 1 - (s : ℝ) := by linarith
        refine ⟨sub_nonneg.2 ((le_div_iff₀ h1s_pos).2 (by nlinarith [s.2.1])), ?_⟩
        rw [sub_le_iff_le_add, div_le_iff₀ h1s_pos]
        have hfac : ((N : ℝ) + 1) * (1 - (s : ℝ)) = 1 + (N : ℝ) - ((N : ℝ) + 1) * (s : ℝ) := by ring
        linarith
      let θ : I := ⟨(N : ℝ) / (1 - (s : ℝ)) - (N : ℝ), hθ_mem⟩
      have hθ1 : θ ≠ 1 := by
        apply ne_one_of_coe_lt_one
        dsimp [θ]
        rw [sub_lt_iff_lt_add, div_lt_iff₀ (by linarith : 0 < 1 - (s : ℝ))]
        have hfac : (1 + (N : ℝ)) * (1 - (s : ℝ)) = 1 + (N : ℝ) - ((N : ℝ) + 1) * (s : ℝ) := by ring
        linarith
      have hs_eq : s = renyiBranch N N θ := by
        ext
        rw [coe_renyiBranch hN1 le_rfl θ]
        dsimp [θ]
        have h1s_ne : 1 - (s : ℝ) ≠ 0 := by linarith
        have hden_ne : (N : ℝ) / (1 - (s : ℝ)) - (N : ℝ) + (N : ℝ) ≠ 0 := by
          rw [sub_add_cancel]; exact div_ne_zero (by linarith) h1s_ne
        field_simp; ring
      have h0_eq : renyiBranch N N 0 = 0 := by
        ext; simp [coe_renyiBranch hN1 le_rfl 0, div_self (by linarith : (N : ℝ) ≠ 0)]
      have hG0 : renyiCDF N 0 = 0 := by
        rw [renyiCDF_eq_log hN]; simp [div_self (by linarith : (N : ℝ) - 1 ≠ 0)]
      rw [hs_eq, ← sub_zero (renyiStateCDF N t (n + 1) (renyiBranch N N θ)),
        ← renyiStateCDF_at_zero N t (n + 1),
        ← sub_zero (renyiCDF N (renyiBranch N N θ)), ← hG0, ← h0_eq,
        renyiStateCDF_branch_sub_eq_integral hN le_rfl (Or.inl hn) hθ1,
        ← renyiCDF_branch_sub_eq_integral hN le_rfl θ]
      have hφ : ∀ y ∈ Set.Icc (0 : ℝ) 1,
          HasDerivAt (renyiTransProb N N) (renyiTransProbDeriv N (N - 1) y) y := fun y hy ↦ by
        have hN_sub : N - 1 + 1 = N := Nat.sub_add_cancel hN1
        have hN_sub_le : N - 1 ≤ N := Nat.sub_le N 1
        have h2' : 2 ≤ N := hN
        have h1y : y + (N : ℝ) ≠ 0 := by linarith [hy.1]
        have h1y1 : y + (N : ℝ) - 1 ≠ 0 := by linarith [hy.1]
        have hnum : HasDerivAt (fun z : ℝ ↦ z + (N : ℝ) - 1) 1 y := by
          simpa using ((hasDerivAt_id y).add_const (N : ℝ)).sub_const 1
        have hden : HasDerivAt (fun z : ℝ ↦ (z + (N : ℝ)) * (z + (N : ℝ) - 1))
            (2 * (y + (N : ℝ)) - 1) y := by
          have hd1 : HasDerivAt (fun z : ℝ ↦ z + (N : ℝ)) 1 y := by
            simpa using (hasDerivAt_id y).add_const (N : ℝ)
          have hd2 : HasDerivAt (fun z : ℝ ↦ z + (N : ℝ) - 1) 1 y := by
            simpa using ((hasDerivAt_id y).add_const (N : ℝ)).sub_const 1
          refine (hd1.mul hd2).congr_deriv ?_
          ring
        have hfn : renyiTransProb N N =
            (fun z : ℝ ↦ z + (N : ℝ) - 1) / fun z : ℝ ↦ (z + (N : ℝ)) * (z + (N : ℝ) - 1) := by
          ext z; rw [renyiTransProb_def]; rfl
        rw [hfn]
        refine (hnum.div hden (mul_ne_zero h1y h1y1)).congr_deriv ?_
        rw [renyiTransProbDeriv_def, Nat.cast_sub hN1, Nat.cast_one]
        rw [show y + ((N : ℝ) - 1) + 1 = y + (N : ℝ) by ring,
          show y + ((N : ℝ) - 1) = y + (N : ℝ) - 1 by ring]
        field_simp; ring
      have hφ' : ContinuousOn (renyiTransProbDeriv N (N - 1)) (Set.Icc (0 : ℝ) 1) := by
        have hfn' : renyiTransProbDeriv N (N - 1) = fun z : ℝ ↦
            ((N : ℝ) - 1 - (N : ℝ) + 1) / (z + ((N : ℝ) - 1)) ^ 2 -
              ((N : ℝ) - 1 - (N : ℝ) + 2) / (z + ((N : ℝ) - 1) + 1) ^ 2 := by
          ext z; rw [renyiTransProbDeriv_def, Nat.cast_sub hN1, Nat.cast_one]
        rw [hfn']
        refine (continuousOn_const.div ((continuousOn_id.add continuousOn_const).pow 2)
          fun y hy ↦ pow_ne_zero 2 (by dsimp; linarith [hy.1])).sub
          (continuousOn_const.div
            (((continuousOn_id.add continuousOn_const).add continuousOn_const).pow 2)
            fun y hy ↦ pow_ne_zero 2 (by dsimp; linarith [hy.1]))
      rw [setIntegral_Iio_sub_eq_sub_integral_deriv hφ hφ' θ]
      have hP_nn : 0 ≤ renyiTransProb N N (θ : ℝ) := renyiTransProb_nonneg hN le_rfl θ.2.1
      have hbound_ibp : |renyiTransProb N N (θ : ℝ) *
          (((renyiCondMeasure N t).map (renyiState N t n)).real (Set.Iio θ) -
            (renyiMeasure N).real (Set.Iio θ)) -
          ∫ u in (0 : ℝ)..(θ : ℝ), renyiTransProbDeriv N (N - 1) u *
            (if hu : u ∈ Set.Icc (0 : ℝ) 1 then
              ((renyiCondMeasure N t).map (renyiState N t n)).real (Set.Iio ⟨u, hu⟩) -
                (renyiMeasure N).real (Set.Iio ⟨u, hu⟩)
            else 0)| ≤
          ((∫ u in (0 : ℝ)..(θ : ℝ), |renyiTransProbDeriv N (N - 1) u|) +
            renyiTransProb N N (θ : ℝ)) * renyiStateError N t n := by
        have h1 : |renyiTransProb N N (θ : ℝ) *
            (((renyiCondMeasure N t).map (renyiState N t n)).real (Set.Iio θ) -
              (renyiMeasure N).real (Set.Iio θ))| ≤
            renyiTransProb N N (θ : ℝ) * renyiStateError N t n := by
          rw [abs_mul, abs_of_nonneg hP_nn, map_renyiState_real_Iio,
            renyiMeasure_real_Iio_eq_renyiCDF]
          exact mul_le_mul_of_nonneg_left (abs_renyiStateCDF_sub_renyiCDF_le hN t n θ) hP_nn
        have hdom : ∀ u ∈ Set.Ioc (0 : ℝ) (θ : ℝ),
            ‖renyiTransProbDeriv N (N - 1) u *
              (if hu : u ∈ Set.Icc (0 : ℝ) 1 then
                ((renyiCondMeasure N t).map (renyiState N t n)).real (Set.Iio ⟨u, hu⟩) -
                  (renyiMeasure N).real (Set.Iio ⟨u, hu⟩)
              else 0)‖ ≤
              |renyiTransProbDeriv N (N - 1) u| * renyiStateError N t n := fun u hu ↦ by
          have hu1 : u ∈ Set.Icc (0 : ℝ) 1 := ⟨hu.1.le, hu.2.trans θ.2.2⟩
          rw [dite_eq_left hu1, Real.norm_eq_abs, abs_mul, map_renyiState_real_Iio,
            renyiMeasure_real_Iio_eq_renyiCDF]
          exact mul_le_mul_of_nonneg_left
            (abs_renyiStateCDF_sub_renyiCDF_le hN t n ⟨u, hu1⟩) (abs_nonneg _)
        have hint_abs :
            IntervalIntegrable (fun u ↦ |renyiTransProbDeriv N (N - 1) u|) volume 0 (θ : ℝ) :=
          ((hφ'.abs).mono (Set.Icc_subset_Icc le_rfl θ.2.2)).intervalIntegrable_of_Icc θ.2.1
        have h2 : |∫ u in (0 : ℝ)..(θ : ℝ), renyiTransProbDeriv N (N - 1) u *
            (if hu : u ∈ Set.Icc (0 : ℝ) 1 then
              ((renyiCondMeasure N t).map (renyiState N t n)).real (Set.Iio ⟨u, hu⟩) -
                (renyiMeasure N).real (Set.Iio ⟨u, hu⟩)
            else 0)| ≤
            (∫ u in (0 : ℝ)..(θ : ℝ), |renyiTransProbDeriv N (N - 1) u|) *
              renyiStateError N t n := by
          simpa [intervalIntegral.integral_mul_const] using
            intervalIntegral.norm_integral_le_of_norm_le θ.2.1 (Eventually.of_forall hdom)
              (hint_abs.mul_const (renyiStateError N t n))
        have htri := abs_sub
          (renyiTransProb N N (θ : ℝ) *
            (((renyiCondMeasure N t).map (renyiState N t n)).real (Set.Iio θ) -
              (renyiMeasure N).real (Set.Iio θ)))
          (∫ u in (0 : ℝ)..(θ : ℝ), renyiTransProbDeriv N (N - 1) u *
            (if hu : u ∈ Set.Icc (0 : ℝ) 1 then
              ((renyiCondMeasure N t).map (renyiState N t n)).real (Set.Iio ⟨u, hu⟩) -
                (renyiMeasure N).real (Set.Iio ⟨u, hu⟩)
            else 0))
        linarith
      have hvar_small : (∫ u in (0 : ℝ)..(θ : ℝ), |renyiTransProbDeriv N (N - 1) u|) +
          renyiTransProb N N (θ : ℝ) ≤ renyiUniformContractionRate N := by
        have hneg_d : ∀ u ∈ Set.Icc (0 : ℝ) 1, renyiTransProbDeriv N (N - 1) u ≤ 0 := fun u hu ↦ by
          rw [renyiTransProbDeriv_def, Nat.cast_sub hN1, Nat.cast_one]
          have h1 : (N : ℝ) - 1 - (N : ℝ) + 1 = 0 := by ring
          have h2 : (N : ℝ) - 1 - (N : ℝ) + 2 = 1 := by ring
          rw [h1, h2, zero_div, zero_sub]
          exact neg_nonpos.2 (div_nonneg zero_le_one (sq_nonneg _))
        have hcongr : Set.EqOn (fun u ↦ |renyiTransProbDeriv N (N - 1) u|)
            (fun u ↦ -renyiTransProbDeriv N (N - 1) u) (Set.uIcc 0 (θ : ℝ)) := fun u hu ↦ by
          rw [Set.uIcc_of_le θ.2.1] at hu
          exact abs_of_nonpos (hneg_d u ⟨hu.1, hu.2.trans θ.2.2⟩)
        have hsub_uIcc : Set.uIcc (0 : ℝ) (θ : ℝ) ⊆ Set.Icc (0 : ℝ) 1 := by
          rw [Set.uIcc_of_le θ.2.1]; exact Set.Icc_subset_Icc le_rfl θ.2.2
        rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_neg,
          intervalIntegral.integral_eq_sub_of_hasDerivAt
            (fun u hu ↦ hφ u (hsub_uIcc hu))
            ((hφ'.mono (Set.Icc_subset_Icc le_rfl θ.2.2)).intervalIntegrable_of_Icc θ.2.1)]
        have hP0 : renyiTransProb N N 0 = 1 / (N : ℝ) := by
          rw [renyiTransProb_def]
          simp only [zero_add]
          have hN_ne : (N : ℝ) ≠ 0 := by linarith
          have hN1_ne : (N : ℝ) - 1 ≠ 0 := by linarith
          field_simp [hN_ne, hN1_ne]
        have hsum_eq : -(renyiTransProb N N (θ : ℝ) - renyiTransProb N N 0) +
            renyiTransProb N N (θ : ℝ) = 1 / (N : ℝ) := by linarith
        rw [hsum_eq]
        exact one_div_le_renyiUniformContractionRate N
      exact hbound_ibp.trans (mul_le_mul_of_nonneg_right hvar_small (renyiStateError_nonneg hN t n))
    · have hs_ge : 1 / ((N : ℝ) + 1) ≤ (s : ℝ) := le_of_not_gt hs_low
      have hs_ge' : 1 ≤ (s : ℝ) * ((N : ℝ) + 1) := (div_le_iff₀ (by positivity)).1 hs_ge
      let i : ℕ := ⌊(N : ℝ) / (1 - (s : ℝ))⌋₊ - 1
      have h1s_pos : 0 < 1 - (s : ℝ) := sub_pos.2 hs1R
      have hfl_ge : N + 1 ≤ ⌊(N : ℝ) / (1 - (s : ℝ))⌋₊ := by
        refine Nat.le_floor ((le_div_iff₀ h1s_pos).2 ?_)
        push_cast; nlinarith
      have hi_ge : N ≤ i := by dsimp [i]; omega
      have hi1_eq : i + 1 = ⌊(N : ℝ) / (1 - (s : ℝ))⌋₊ := by dsimp [i]; omega
      have hθ_mem : (N : ℝ) / (1 - (s : ℝ)) - ((i : ℝ) + 1) ∈ Set.Icc (0 : ℝ) 1 := by
        have h1 : ((⌊(N : ℝ) / (1 - (s : ℝ))⌋₊ : ℕ) : ℝ) ≤ (N : ℝ) / (1 - (s : ℝ)) :=
          Nat.floor_le (div_nonneg (Nat.cast_nonneg N) h1s_pos.le)
        have h2 : (N : ℝ) / (1 - (s : ℝ)) < ((⌊(N : ℝ) / (1 - (s : ℝ))⌋₊ : ℕ) : ℝ) + 1 :=
          Nat.lt_floor_add_one _
        have hcast : ((⌊(N : ℝ) / (1 - (s : ℝ))⌋₊ : ℕ) : ℝ) = (i : ℝ) + 1 := by
          rw [← hi1_eq]; push_cast; ring
        rw [hcast] at h1 h2
        exact ⟨by linarith, by linarith⟩
      let θ : I := ⟨(N : ℝ) / (1 - (s : ℝ)) - ((i : ℝ) + 1), hθ_mem⟩
      have hθ1 : θ ≠ 1 := by
        apply ne_one_of_coe_lt_one
        dsimp [θ]
        have h2 : (N : ℝ) / (1 - (s : ℝ)) < ((⌊(N : ℝ) / (1 - (s : ℝ))⌋₊ : ℕ) : ℝ) + 1 :=
          Nat.lt_floor_add_one _
        have hcast : ((⌊(N : ℝ) / (1 - (s : ℝ))⌋₊ : ℕ) : ℝ) = (i : ℝ) + 1 := by
          rw [← hi1_eq]; push_cast; ring
        rw [hcast] at h2; linarith
      have hs_eq : s = renyiBranch N (i + 1) θ := by
        ext
        rw [coe_renyiBranch hN1 (Nat.le_succ_of_le hi_ge) θ]
        dsimp [θ]; push_cast
        rw [sub_add_cancel]
        have hN_ne : (N : ℝ) ≠ 0 := by linarith
        have h1s_ne : 1 - (s : ℝ) ≠ 0 := h1s_pos.ne'
        field_simp; ring
      let z₀ : I := renyiBranch N (i + 1) 0
      have hz₀_eq : z₀ = renyiBranch N i 1 := by
        ext
        rw [show (z₀ : ℝ) = (renyiBranch N (i + 1) 0 : ℝ) from rfl,
          coe_renyiBranch hN1 (Nat.le_succ_of_le hi_ge) 0,
          coe_renyiBranch hN1 hi_ge 1, Set.Icc.coe_zero, Set.Icc.coe_one]
        push_cast; ring
      rw [hs_eq]
      have hdecomp : renyiStateCDF N t (n + 1) (renyiBranch N (i + 1) θ) -
          renyiCDF N (renyiBranch N (i + 1) θ) =
          (renyiIterateCDF N t n z₀ - renyiCDF N z₀) +
            ((renyiStateCDF N t (n + 1) (renyiBranch N (i + 1) θ) -
                renyiStateCDF N t (n + 1) z₀) -
              (renyiCDF N (renyiBranch N (i + 1) θ) - renyiCDF N z₀)) := by
        rw [hz₀_eq, renyiIterateCDF_branch_one_eq_renyiStateCDF hN hi_ge (Or.inl hn)]
        ring
      rw [hdecomp,
        renyiStateCDF_branch_sub_eq_integral hN (Nat.le_succ_of_le hi_ge) (Or.inl hn) hθ1,
        ← renyiCDF_branch_sub_eq_integral hN (Nat.le_succ_of_le hi_ge) θ,
        setIntegral_Iio_sub_eq_sub_integral_deriv
          (fun y hy ↦ hasDerivAt_renyiTransProb_succ hN hi_ge hy.1)
          (continuousOn_renyiTransProbDeriv hN hi_ge) θ]
      have hP_nn : 0 ≤ renyiTransProb N (i + 1) (θ : ℝ) :=
        renyiTransProb_nonneg hN (Nat.le_succ_of_le hi_ge) θ.2.1
      have hbound_ibp : |renyiTransProb N (i + 1) (θ : ℝ) *
          (((renyiCondMeasure N t).map (renyiState N t n)).real (Set.Iio θ) -
            (renyiMeasure N).real (Set.Iio θ)) -
          ∫ u in (0 : ℝ)..(θ : ℝ), renyiTransProbDeriv N i u *
            (if hu : u ∈ Set.Icc (0 : ℝ) 1 then
              ((renyiCondMeasure N t).map (renyiState N t n)).real (Set.Iio ⟨u, hu⟩) -
                (renyiMeasure N).real (Set.Iio ⟨u, hu⟩)
            else 0)| ≤
          renyiTransProbVar N i (θ : ℝ) * renyiStateError N t n := by
        rw [renyiTransProbVar_def]
        have h1 : |renyiTransProb N (i + 1) (θ : ℝ) *
            (((renyiCondMeasure N t).map (renyiState N t n)).real (Set.Iio θ) -
              (renyiMeasure N).real (Set.Iio θ))| ≤
            renyiTransProb N (i + 1) (θ : ℝ) * renyiStateError N t n := by
          rw [abs_mul, abs_of_nonneg hP_nn, map_renyiState_real_Iio,
            renyiMeasure_real_Iio_eq_renyiCDF]
          exact mul_le_mul_of_nonneg_left (abs_renyiStateCDF_sub_renyiCDF_le hN t n θ) hP_nn
        have hdom : ∀ u ∈ Set.Ioc (0 : ℝ) (θ : ℝ),
            ‖renyiTransProbDeriv N i u *
              (if hu : u ∈ Set.Icc (0 : ℝ) 1 then
                ((renyiCondMeasure N t).map (renyiState N t n)).real (Set.Iio ⟨u, hu⟩) -
                  (renyiMeasure N).real (Set.Iio ⟨u, hu⟩)
              else 0)‖ ≤
              |renyiTransProbDeriv N i u| * renyiStateError N t n := fun u hu ↦ by
          have hu1 : u ∈ Set.Icc (0 : ℝ) 1 := ⟨hu.1.le, hu.2.trans θ.2.2⟩
          rw [dite_eq_left hu1, Real.norm_eq_abs, abs_mul, map_renyiState_real_Iio,
            renyiMeasure_real_Iio_eq_renyiCDF]
          exact mul_le_mul_of_nonneg_left
            (abs_renyiStateCDF_sub_renyiCDF_le hN t n ⟨u, hu1⟩) (abs_nonneg _)
        have hint_abs :
            IntervalIntegrable (fun u ↦ |renyiTransProbDeriv N i u|) volume 0 (θ : ℝ) :=
          (((continuousOn_renyiTransProbDeriv hN hi_ge).abs).mono
            (Set.Icc_subset_Icc le_rfl θ.2.2)).intervalIntegrable_of_Icc θ.2.1
        have h2 : |∫ u in (0 : ℝ)..(θ : ℝ), renyiTransProbDeriv N i u *
            (if hu : u ∈ Set.Icc (0 : ℝ) 1 then
              ((renyiCondMeasure N t).map (renyiState N t n)).real (Set.Iio ⟨u, hu⟩) -
                (renyiMeasure N).real (Set.Iio ⟨u, hu⟩)
            else 0)| ≤
            (∫ u in (0 : ℝ)..(θ : ℝ), |renyiTransProbDeriv N i u|) * renyiStateError N t n := by
          simpa [intervalIntegral.integral_mul_const] using
            intervalIntegral.norm_integral_le_of_norm_le θ.2.1 (Eventually.of_forall hdom)
              (hint_abs.mul_const (renyiStateError N t n))
        have htri := abs_sub
          (renyiTransProb N (i + 1) (θ : ℝ) *
            (((renyiCondMeasure N t).map (renyiState N t n)).real (Set.Iio θ) -
              (renyiMeasure N).real (Set.Iio θ)))
          (∫ u in (0 : ℝ)..(θ : ℝ), renyiTransProbDeriv N i u *
            (if hu : u ∈ Set.Icc (0 : ℝ) 1 then
              ((renyiCondMeasure N t).map (renyiState N t n)).real (Set.Iio ⟨u, hu⟩) -
                (renyiMeasure N).real (Set.Iio ⟨u, hu⟩)
            else 0))
        linarith
      have hvar_le := renyiTransProbVar_le hN hi_ge θ.2.1 θ.2.2
      have hrate_eq : renyiKernelSup N +
          (if N = 2 then 6 - 4 * Real.sqrt 2 - 1 / 6
           else ((N : ℝ) - 1) / ((N : ℝ) * ((N : ℝ) + 1))) = renyiContractionRate N := by
        rcases eq_or_lt_of_le hN with rfl | hN3
        · rw [ite_eq_left rfl, renyiContractionRate_two,
            renyiKernelSup_def]; norm_num; ring
        · rw [ite_eq_right (by omega), renyiContractionRate_of_ne_two (by omega)]
      have h1_le := abs_renyiIterateCDF_sub_renyiCDF_le hN t n z₀
      calc
        |(renyiIterateCDF N t n z₀ - renyiCDF N z₀) +
            (renyiTransProb N (i + 1) (θ : ℝ) *
                (((renyiCondMeasure N t).map (renyiState N t n)).real (Set.Iio θ) -
                  (renyiMeasure N).real (Set.Iio θ)) -
              ∫ u in (0 : ℝ)..(θ : ℝ), renyiTransProbDeriv N i u *
                (if hu : u ∈ Set.Icc (0 : ℝ) 1 then
                  ((renyiCondMeasure N t).map (renyiState N t n)).real (Set.Iio ⟨u, hu⟩) -
                    (renyiMeasure N).real (Set.Iio ⟨u, hu⟩)
                else 0))|
          ≤ renyiKernelSup N * renyiStateError N t n +
              renyiTransProbVar N i (θ : ℝ) * renyiStateError N t n := by
            linarith [abs_add_le (renyiIterateCDF N t n z₀ - renyiCDF N z₀)
              (renyiTransProb N (i + 1) (θ : ℝ) *
                  (((renyiCondMeasure N t).map (renyiState N t n)).real (Set.Iio θ) -
                    (renyiMeasure N).real (Set.Iio θ)) -
                ∫ u in (0 : ℝ)..(θ : ℝ), renyiTransProbDeriv N i u *
                  (if hu : u ∈ Set.Icc (0 : ℝ) 1 then
                    ((renyiCondMeasure N t).map (renyiState N t n)).real (Set.Iio ⟨u, hu⟩) -
                      (renyiMeasure N).real (Set.Iio ⟨u, hu⟩)
                  else 0))]
        _ ≤ (renyiKernelSup N +
              (if N = 2 then 6 - 4 * Real.sqrt 2 - 1 / 6
               else ((N : ℝ) - 1) / ((N : ℝ) * ((N : ℝ) + 1)))) * renyiStateError N t n := by
            rw [add_mul]
            exact add_le_add_right
              (mul_le_mul_of_nonneg_right hvar_le (renyiStateError_nonneg hN t n)) _
        _ = renyiContractionRate N * renyiStateError N t n := by rw [hrate_eq]
        _ ≤ renyiUniformContractionRate N * renyiStateError N t n :=
            mul_le_mul_of_nonneg_right (renyiContractionRate_le_renyiUniformContractionRate N)
              (renyiStateError_nonneg hN t n)

/-! ### 3. Initial Error Bound and Theorem 3.1 -/

private lemma renyiIterateCDF_zero_eq_frac {N : ℕ} (hN : 2 ≤ N) (t x : I) :
    renyiIterateCDF N t 0 x =
      (N : ℝ) * (x : ℝ) / ((N : ℝ) - (1 - (x : ℝ)) * (1 - (t : ℝ))) := by
  have := isProbabilityMeasure_renyiCondMeasure hN t
  rw [renyiIterateCDF_eq_integral hN t 0 x]
  have hmap0 : ((renyiCondMeasure N t).map (renyiState N t 0)) = Measure.dirac t := by
    have heq : renyiState N t 0 = fun _ ↦ t := funext (renyiState_zero N t)
    rw [heq, Measure.map_const, measure_univ, one_smul]
  rw [hmap0]
  exact integral_dirac (fun s : I ↦
    (N : ℝ) * (x : ℝ) / ((N : ℝ) - (1 - (x : ℝ)) * (1 - (s : ℝ)))) t

private lemma renyiCDF_le_linear_frac {N : ℕ} (hN : 2 ≤ N) (x : I) :
    renyiCDF N x ≤ (N : ℝ) * (x : ℝ) / ((N : ℝ) - 1 + (x : ℝ)) := by
  have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hN_pos : (0 : ℝ) < N := by linarith
  have hN1_pos : (0 : ℝ) < (N : ℝ) - 1 := by linarith
  have hlog_pos : 0 < Real.log ((N : ℝ) / ((N : ℝ) - 1)) :=
    Real.log_pos ((one_lt_div hN1_pos).2 (by linarith))
  let c : ℝ := (Real.log ((N : ℝ) / ((N : ℝ) - 1)))⁻¹
  have hc_pos : 0 < c := inv_pos.2 hlog_pos
  let g : ℝ → ℝ := fun y ↦ (N : ℝ) * y / ((N : ℝ) - 1 + y) -
    c * Real.log ((y + (N : ℝ) - 1) / ((N : ℝ) - 1))
  let g' : ℝ → ℝ := fun y ↦
    ((N : ℝ) * ((N : ℝ) - 1) - c * (y + (N : ℝ) - 1)) / (y + (N : ℝ) - 1) ^ 2
  have hg_deriv : ∀ y ∈ Set.Icc (0 : ℝ) 1, HasDerivAt g (g' y) y := fun y hy ↦ by
    have hy_pos : 0 < y + (N : ℝ) - 1 := by linarith [hy.1]
    have hy_pos2 : 0 < (N : ℝ) - 1 + y := by linarith [hy.1]
    have hd1 : HasDerivAt (fun z : ℝ ↦ (N : ℝ) * z) (N : ℝ) y := by
      simpa using (hasDerivAt_id y).const_mul (N : ℝ)
    have hd2 : HasDerivAt (fun z : ℝ ↦ (N : ℝ) - 1 + z) 1 y := by
      simpa using (hasDerivAt_id y).const_add ((N : ℝ) - 1)
    have hd3 : HasDerivAt (fun z : ℝ ↦ z + (N : ℝ) - 1) 1 y := by
      simpa using ((hasDerivAt_id y).add_const (N : ℝ)).sub_const 1
    have hlog3 := (hd3.div_const ((N : ℝ) - 1)).log (div_pos hy_pos hN1_pos).ne'
    have hquot := HasDerivAt.div hd1 hd2 hy_pos2.ne'
    refine (hquot.sub (HasDerivAt.const_mul c hlog3)).congr_deriv ?_
    dsimp [g']; field_simp [hy_pos.ne', hy_pos2.ne']; ring
  have hg_cont : ContinuousOn g (Set.Icc (0 : ℝ) 1) :=
    HasDerivAt.continuousOn fun y hy ↦ hg_deriv y hy
  have hg0 : g 0 = 0 := by dsimp [g]; simp [div_self hN1_pos.ne']
  have hg1 : g 1 = 0 := by
    dsimp [g, c]
    have h1 : (N : ℝ) * 1 / ((N : ℝ) - 1 + 1) = 1 := by
      rw [mul_one, sub_add_cancel, div_self hN_pos.ne']
    have h2 : (1 + (N : ℝ) - 1) / ((N : ℝ) - 1) = (N : ℝ) / ((N : ℝ) - 1) := by ring
    rw [h1, h2, inv_mul_cancel₀ hlog_pos.ne', sub_self]
  let y_star : ℝ := (N : ℝ) * ((N : ℝ) - 1) / c - ((N : ℝ) - 1)
  have hg_nn : 0 ≤ g (x : ℝ) := by
    by_cases hle : (x : ℝ) ≤ y_star
    · rcases eq_or_lt_of_le x.2.1 with hx0 | hx_pos
      · rw [← hx0, hg0]
      · obtain ⟨ξ, hξ_mem, hξ_eq⟩ := exists_hasDerivAt_eq_slope g g' hx_pos
          (hg_cont.mono (Set.Icc_subset_Icc le_rfl x.2.2))
          (fun y hy ↦ hg_deriv y ⟨hy.1.le, hy.2.le.trans x.2.2⟩)
        have hξ_le : ξ ≤ y_star := hξ_mem.2.le.trans hle
        have hg'ξ : 0 ≤ g' ξ := by
          dsimp [g']
          refine div_nonneg (sub_nonneg.2 ?_) (sq_nonneg _)
          have h1 : c * (ξ + ((N : ℝ) - 1)) ≤ c * (y_star + ((N : ℝ) - 1)) :=
            mul_le_mul_of_nonneg_left (by linarith) hc_pos.le
          have h2 : c * (y_star + ((N : ℝ) - 1)) = (N : ℝ) * ((N : ℝ) - 1) := by
            dsimp [y_star]; rw [sub_add_cancel, mul_div_cancel₀ _ hc_pos.ne']
          linarith
        have hslope : 0 ≤ (g (x : ℝ) - g 0) / ((x : ℝ) - 0) := hξ_eq ▸ hg'ξ
        rw [hg0, sub_zero, sub_zero, div_nonneg_iff] at hslope
        rcases hslope with ⟨h, _⟩ | ⟨_, h⟩
        · exact h
        · linarith
    · have hgt : y_star < (x : ℝ) := lt_of_not_ge hle
      rcases eq_or_lt_of_le x.2.2 with hx1 | hx_lt1
      · rw [hx1, hg1]
      · obtain ⟨ξ, hξ_mem, hξ_eq⟩ := exists_hasDerivAt_eq_slope g g' hx_lt1
          (hg_cont.mono (Set.Icc_subset_Icc x.2.1 le_rfl))
          (fun y hy ↦ hg_deriv y ⟨x.2.1.trans hy.1.le, hy.2.le⟩)
        have hξ_ge : y_star ≤ ξ := hgt.le.trans hξ_mem.1.le
        have hg'ξ : g' ξ ≤ 0 := by
          dsimp [g']
          refine div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 ?_) (sq_nonneg _)
          have h1 : c * (y_star + ((N : ℝ) - 1)) ≤ c * (ξ + ((N : ℝ) - 1)) :=
            mul_le_mul_of_nonneg_left (by linarith) hc_pos.le
          have h2 : c * (y_star + ((N : ℝ) - 1)) = (N : ℝ) * ((N : ℝ) - 1) := by
            dsimp [y_star]; rw [sub_add_cancel, mul_div_cancel₀ _ hc_pos.ne']
          linarith
        have hslope : (g 1 - g (x : ℝ)) / (1 - (x : ℝ)) ≤ 0 := hξ_eq ▸ hg'ξ
        rw [hg1, zero_sub, div_nonpos_iff] at hslope
        rcases hslope with ⟨_, h⟩ | ⟨h, _⟩ <;> linarith
  rw [renyiCDF_eq_log hN]; dsimp [g, c] at hg_nn; linarith

private lemma linear_frac_le_renyiCDF {N : ℕ} (hN : 2 ≤ N) (x : I) :
    ((N : ℝ) - 1) * (x : ℝ) / ((N : ℝ) - 1 + (x : ℝ)) ≤ renyiCDF N x := by
  have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hN1_pos : (0 : ℝ) < (N : ℝ) - 1 := by linarith
  have hden_pos : 0 < (N : ℝ) - 1 + (x : ℝ) := by linarith [x.2.1]
  have harg_pos : 0 < ((x : ℝ) + (N : ℝ) - 1) / ((N : ℝ) - 1) := by
    apply div_pos <;> linarith [x.2.1]
  have hlog_le : Real.log ((N : ℝ) / ((N : ℝ) - 1)) ≤ 1 / ((N : ℝ) - 1) := by
    have h1 := Real.log_le_sub_one_of_pos
      (x := (N : ℝ) / ((N : ℝ) - 1)) (div_pos (by linarith) hN1_pos)
    have h2 : (N : ℝ) / ((N : ℝ) - 1) - 1 = 1 / ((N : ℝ) - 1) := by field_simp; ring
    linarith
  have hlog_pos : 0 < Real.log ((N : ℝ) / ((N : ℝ) - 1)) :=
    Real.log_pos ((one_lt_div hN1_pos).2 (by linarith))
  have hc_ge : (N : ℝ) - 1 ≤ (Real.log ((N : ℝ) / ((N : ℝ) - 1)))⁻¹ := by
    rw [le_inv_comm₀ hN1_pos hlog_pos]; simpa only [one_div] using hlog_le
  have hlog_x : (x : ℝ) / ((N : ℝ) - 1 + (x : ℝ)) ≤
      Real.log (((x : ℝ) + (N : ℝ) - 1) / ((N : ℝ) - 1)) := by
    have h1 := Real.one_sub_inv_le_log_of_pos harg_pos
    have h2 : 1 - (((x : ℝ) + (N : ℝ) - 1) / ((N : ℝ) - 1))⁻¹ =
        (x : ℝ) / ((N : ℝ) - 1 + (x : ℝ)) := by
      have hne : (x : ℝ) + (N : ℝ) - 1 ≠ 0 := by linarith [x.2.1]
      field_simp; ring
    linarith
  rw [renyiCDF_eq_log hN]
  calc
    ((N : ℝ) - 1) * (x : ℝ) / ((N : ℝ) - 1 + (x : ℝ))
      = ((N : ℝ) - 1) * ((x : ℝ) / ((N : ℝ) - 1 + (x : ℝ))) := by ring
    _ ≤ (Real.log ((N : ℝ) / ((N : ℝ) - 1)))⁻¹ *
          Real.log (((x : ℝ) + (N : ℝ) - 1) / ((N : ℝ) - 1)) :=
        mul_le_mul hc_ge hlog_x (div_nonneg x.2.1 hden_pos.le) (inv_nonneg.2 hlog_pos.le)

private lemma linear_frac_sub_renyiCDF_le {N : ℕ} (hN : 2 ≤ N) (x : I) :
    (N : ℝ) * (x : ℝ) / ((N : ℝ) - 1 + (x : ℝ)) - renyiCDF N x ≤ 1 / (N : ℝ) := by
  have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hN_pos : (0 : ℝ) < N := by linarith
  have hden_pos : 0 < (N : ℝ) - 1 + (x : ℝ) := by linarith [x.2.1]
  have hG_ge := linear_frac_le_renyiCDF hN x
  have hfrac_le : (x : ℝ) / ((N : ℝ) - 1 + (x : ℝ)) ≤ 1 / (N : ℝ) := by
    rw [div_le_div_iff₀ hden_pos hN_pos]; nlinarith [x.2.1, x.2.2]
  have hsub : (N : ℝ) * (x : ℝ) / ((N : ℝ) - 1 + (x : ℝ)) -
      ((N : ℝ) - 1) * (x : ℝ) / ((N : ℝ) - 1 + (x : ℝ)) =
      (x : ℝ) / ((N : ℝ) - 1 + (x : ℝ)) := by ring
  linarith

private lemma renyiCDF_branch_sub_branch_zero_le {N k : ℕ} (hN : 2 ≤ N) (hk : N + 1 ≤ k) :
    renyiCDF N (renyiBranch N k 1) - renyiCDF N (renyiBranch N k 0) ≤ 1 / (N : ℝ) := by
  have hN1 : 1 ≤ N := Nat.one_le_of_lt hN
  have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hk_ge : (N : ℝ) + 1 ≤ k := by exact_mod_cast hk
  have hk_pos : (0 : ℝ) < k := by linarith
  have hN_pos : (0 : ℝ) < N := by linarith
  have hN1_pos : (0 : ℝ) < (N : ℝ) - 1 := by linarith
  have hlog_ge : 1 / (N : ℝ) ≤ Real.log ((N : ℝ) / ((N : ℝ) - 1)) := by
    have h1 := Real.one_sub_inv_le_log_of_pos
      (x := (N : ℝ) / ((N : ℝ) - 1)) (div_pos (by linarith) hN1_pos)
    have h2 : 1 - ((N : ℝ) / ((N : ℝ) - 1))⁻¹ = 1 / (N : ℝ) := by field_simp; ring
    linarith
  have hlog_pos : 0 < Real.log ((N : ℝ) / ((N : ℝ) - 1)) :=
    lt_of_lt_of_le (by positivity) hlog_ge
  have hc_le : (Real.log ((N : ℝ) / ((N : ℝ) - 1)))⁻¹ ≤ (N : ℝ) := by
    rw [inv_le_comm₀ hlog_pos (by positivity)]; simpa only [one_div] using hlog_ge
  let a : ℝ := (renyiBranch N k 0 : ℝ)
  let b : ℝ := (renyiBranch N k 1 : ℝ)
  have ha_eq : a = 1 - (N : ℝ) / (k : ℝ) := by
    simp [a, coe_renyiBranch hN1 (Nat.le_of_succ_le hk) 0]
  have hb_eq : b = 1 - (N : ℝ) / ((k : ℝ) + 1) := by
    rw [show b = (renyiBranch N k 1 : ℝ) from rfl,
      coe_renyiBranch hN1 (Nat.le_of_succ_le hk) 1, Set.Icc.coe_one, add_comm]
  have ha_ge : 1 / ((N : ℝ) + 1) ≤ a := by
    rw [ha_eq, show 1 / ((N : ℝ) + 1) = 1 - (N : ℝ) / ((N : ℝ) + 1) by field_simp; ring,
      sub_le_sub_iff_left, div_le_div_iff₀ hk_pos (by positivity)]
    nlinarith
  have hab : a < b := by
    rw [ha_eq, hb_eq, sub_lt_sub_iff_left, div_lt_div_iff₀ (by positivity) hk_pos]
    nlinarith
  let c : ℝ := (Real.log ((N : ℝ) / ((N : ℝ) - 1)))⁻¹
  have hc_pos : 0 < c := inv_pos.2 hlog_pos
  let G : ℝ → ℝ := fun y ↦ c * Real.log ((y + (N : ℝ) - 1) / ((N : ℝ) - 1))
  let G' : ℝ → ℝ := fun y ↦ c / (y + (N : ℝ) - 1)
  have hG_deriv : ∀ y ∈ Set.Icc a b, HasDerivAt G (G' y) y := fun y hy ↦ by
    have ha0 : 0 ≤ a := le_trans (by positivity) ha_ge
    have hy_pos : 0 < y + (N : ℝ) - 1 := by linarith [hy.1]
    have hd : HasDerivAt (fun z : ℝ ↦ z + (N : ℝ) - 1) 1 y := by
      simpa using ((hasDerivAt_id y).add_const (N : ℝ)).sub_const 1
    have hlog3 := (hd.div_const ((N : ℝ) - 1)).log (div_pos hy_pos hN1_pos).ne'
    refine (HasDerivAt.const_mul c hlog3).congr_deriv ?_
    dsimp [G']; field_simp
  obtain ⟨ξ, hξ_mem, hξ_eq⟩ := exists_hasDerivAt_eq_slope G G' hab
    (HasDerivAt.continuousOn fun y hy ↦ hG_deriv y hy)
    (fun y hy ↦ hG_deriv y ⟨hy.1.le, hy.2.le⟩)
  have hξ_den : (N : ℝ) ^ 2 / ((N : ℝ) + 1) ≤ ξ + (N : ℝ) - 1 := by
    have : 1 / ((N : ℝ) + 1) ≤ ξ := ha_ge.trans hξ_mem.1.le
    rw [div_le_iff₀ (by positivity)] at this ⊢; nlinarith
  have hG'ξ : G' ξ ≤ ((N : ℝ) + 1) / (N : ℝ) := by
    dsimp [G']
    have hden_pos : 0 < (N : ℝ) ^ 2 / ((N : ℝ) + 1) := by positivity
    refine (div_le_div_of_nonneg_left hc_pos.le hden_pos hξ_den).trans
      ((div_le_div_of_nonneg_right hc_le hden_pos.le).trans_eq ?_)
    field_simp
  have hba : b - a = (N : ℝ) / ((k : ℝ) * ((k : ℝ) + 1)) := by
    rw [ha_eq, hb_eq]; field_simp; ring
  have hdiff_le : G b - G a ≤ 1 / (N : ℝ) := by
    have hslope : (G b - G a) / (b - a) ≤ ((N : ℝ) + 1) / (N : ℝ) := hξ_eq ▸ hG'ξ
    rw [div_le_iff₀ (sub_pos.2 hab)] at hslope
    have hprod : ((N : ℝ) + 1) / (N : ℝ) * (b - a) ≤ 1 / (N : ℝ) := by
      rw [hba]
      have hid : ((N : ℝ) + 1) / (N : ℝ) * ((N : ℝ) / ((k : ℝ) * ((k : ℝ) + 1))) =
          ((N : ℝ) + 1) / ((k : ℝ) * ((k : ℝ) + 1)) := by field_simp
      rw [hid, div_le_div_iff₀ (by positivity) hN_pos]; nlinarith
    linarith
  rw [renyiCDF_eq_log hN, renyiCDF_eq_log hN]; exact hdiff_le

private lemma renyiStateError_one_lower_diff {N : ℕ} (hN : 2 ≤ N) (t s : I) {i : ℕ}
    (hi_ge : N ≤ i) (hbr_le : (renyiBranch N i 1 : ℝ) ≤ (s : ℝ))
    (hlt_br_succ : (s : ℝ) < (renyiBranch N (i + 1) 1 : ℝ)) :
    renyiCDF N s - renyiStateCDF N t 1 s ≤ 1 / (N : ℝ) := by
  have := isProbabilityMeasure_renyiCondMeasure hN t
  have := isProbabilityMeasure_renyiMeasure hN
  have hN1 : 1 ≤ N := Nat.one_le_of_lt hN
  have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hN_pos : (0 : ℝ) < N := by linarith
  have hN1_pos : (0 : ℝ) < (N : ℝ) - 1 := by linarith
  have ht0 : (0 : ℝ) ≤ (t : ℝ) := Set.Icc.coe_nonneg t
  have ht1 : (t : ℝ) ≤ 1 := Set.Icc.coe_le_one t
  have hi_pos : (0 : ℝ) < i := by
    have hiR : (N : ℝ) ≤ i := by exact_mod_cast hi_ge
    linarith
  have hne1 : ∀ᵐ u ∂(renyiCondMeasure N t), u ≠ (1 : I) := by
    change (renyiCondMeasure N t) {u : I | ¬u ≠ (1 : I)} = 0; simp [measure_singleton]
  have hF0_ge_id : ∀ x : I, (x : ℝ) ≤ renyiIterateCDF N t 0 x := fun x ↦ by
    have hprod_nn : 0 ≤ (1 - (x : ℝ)) * (1 - (t : ℝ)) :=
      mul_nonneg (by linarith [x.2.2]) (by linarith)
    have hprod_le : (1 - (x : ℝ)) * (1 - (t : ℝ)) ≤ 1 - (x : ℝ) :=
      mul_le_of_le_one_right (by linarith [x.2.2]) (by linarith)
    have hden : 0 < (N : ℝ) - (1 - (x : ℝ)) * (1 - (t : ℝ)) := by linarith [x.2.1]
    rw [renyiIterateCDF_zero_eq_frac hN t x, le_div_iff₀ hden]
    nlinarith [x.2.1]
  rcases eq_or_lt_of_le hi_ge with hi_eq_N | hi_gt
  · by_cases hs_eq_inv : s = renyiBranch N N 1
    · rw [hs_eq_inv]
      have hG_at_inv : renyiCDF N (renyiBranch N N 1) ≤ 1 / (N : ℝ) := by
        refine (renyiCDF_le_linear_frac hN (renyiBranch N N 1)).trans ?_
        rw [coe_renyiBranch hN1 le_rfl 1, Set.Icc.coe_one]
        have hden_pos : 0 < (N : ℝ) - 1 + (1 - (N : ℝ) / (1 + (N : ℝ))) := by
          have : (N : ℝ) - 1 + (1 - (N : ℝ) / (1 + (N : ℝ))) = (N : ℝ) ^ 2 / (1 + (N : ℝ)) := by
            field_simp; ring
          rw [this]; positivity
        rw [div_le_div_iff₀ hden_pos hN_pos]; field_simp; nlinarith [hN2]
      linarith [renyiStateCDF_nonneg N t 1 (renyiBranch N N 1)]
    · have hbr_N : 1 / ((N : ℝ) + 1) < (s : ℝ) := by
        have hbr_lt' : (renyiBranch N N 1 : ℝ) < (s : ℝ) := by
          have hbr_le' : (renyiBranch N N 1 : ℝ) ≤ (s : ℝ) := by simpa [← hi_eq_N] using hbr_le
          exact lt_of_le_of_ne hbr_le' fun h ↦ hs_eq_inv (Subtype.ext h.symm)
        rw [coe_renyiBranch hN1 le_rfl 1, Set.Icc.coe_one] at hbr_lt'
        have : 1 - (N : ℝ) / (1 + (N : ℝ)) = 1 / ((N : ℝ) + 1) := by field_simp; ring
        linarith
      have hae_sup : Set.Iio (renyiBranch N N 1) ≤ᵐ[renyiCondMeasure N t]
          renyiState N t 1 ⁻¹' Set.Iio s := by
        filter_upwards [hne1] with u hu1 hu_mem
        simp only [Set.mem_preimage, Set.mem_Iio, ← Subtype.coe_lt_coe] at hu_mem ⊢
        rw [coe_renyiState_succ_of_ne_one hN1 t 0 hu1, renyiState_zero]
        simp only [zero_add]
        have h1u_pos : 0 < 1 - (u : ℝ) := sub_pos.2 (coe_lt_one_of_ne_one hu1)
        rw [coe_renyiBranch hN1 le_rfl 1, Set.Icc.coe_one] at hu_mem
        have hfl_lt : (N : ℝ) / (1 - (u : ℝ)) < (N : ℝ) + 1 := by
          rw [div_lt_iff₀ h1u_pos]; rw [lt_sub_comm, div_lt_iff₀ (by positivity)] at hu_mem
          linarith
        have hdig_le : renyiNatDigit N 1 u ≤ N := by
          have hcast : ((N + 1 : ℕ) : ℝ) = (N : ℝ) + 1 := by push_cast; ring
          rw [← hcast, ← Nat.floor_lt (div_nonneg (Nat.cast_nonneg N) h1u_pos.le),
            ← renyiNatDigit_one_eq] at hfl_lt
          omega
        have hd_eq : (renyiNatDigit N 1 u : ℝ) = N := by
          exact_mod_cast le_antisymm hdig_le (le_renyiNatDigit hN1 (Or.inl hu1))
        rw [hd_eq]
        have hle_br : 1 - (N : ℝ) / ((N : ℝ) + (t : ℝ)) ≤ 1 / ((N : ℝ) + 1) := by
          rw [show 1 / ((N : ℝ) + 1) = 1 - (N : ℝ) / ((N : ℝ) + 1) by field_simp; ring,
            sub_le_sub_iff_left, div_le_div_iff₀ (by positivity) (by linarith)]
          nlinarith
        linarith [hbr_N]
      have hGt_ge : renyiIterateCDF N t 0 (renyiBranch N N 1) ≤ renyiStateCDF N t 1 s := by
        rw [renyiStateCDF_def, renyiIterateCDF_zero]
        exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hae_sup)
      have hF0_ge : 1 / ((N : ℝ) + 1) ≤ renyiIterateCDF N t 0 (renyiBranch N N 1) := by
        rw [renyiIterateCDF_zero_eq_frac hN t (renyiBranch N N 1),
          coe_renyiBranch hN1 le_rfl 1, Set.Icc.coe_one]
        have hden_pos : 0 < (N : ℝ) - (1 - (1 - (N : ℝ) / (1 + (N : ℝ)))) * (1 - (t : ℝ)) := by
          have : (N : ℝ) - (1 - (1 - (N : ℝ) / (1 + (N : ℝ)))) * (1 - (t : ℝ)) =
              (N : ℝ) * ((N : ℝ) + (t : ℝ)) / (1 + (N : ℝ)) := by field_simp; ring
          rw [this]; exact div_pos (mul_pos (by positivity) (by linarith)) (by positivity)
        rw [div_le_div_iff₀ (by positivity) hden_pos]
        have hid : ((N : ℝ) + 1) * ((N : ℝ) * (1 - (N : ℝ) / (1 + (N : ℝ)))) -
            1 * ((N : ℝ) - (1 - (1 - (N : ℝ) / (1 + (N : ℝ)))) * (1 - (t : ℝ))) =
            (N : ℝ) * (1 - (t : ℝ)) / (1 + (N : ℝ)) := by field_simp; ring
        have hquot_nn : 0 ≤ (N : ℝ) * (1 - (t : ℝ)) / (1 + (N : ℝ)) :=
          div_nonneg (mul_nonneg (by positivity) (by linarith)) (by positivity)
        linarith
      have hG_le : renyiCDF N s ≤ 2 / ((N : ℝ) + 1) := by
        have hmono : renyiCDF N s ≤ renyiCDF N (renyiBranch N (N + 1) 1) := by
          rw [renyiCDF_def, renyiCDF_def]
          exact measureReal_mono (Set.Iic_subset_Iic.2 (Subtype.coe_le_coe.1
            (hi_eq_N ▸ hlt_br_succ.le)))
        refine hmono.trans ((renyiCDF_le_linear_frac hN (renyiBranch N (N + 1) 1)).trans ?_)
        rw [coe_renyiBranch hN1 (Nat.le_succ N) 1, Set.Icc.coe_one]
        push_cast
        have hdiv1 : (N : ℝ) / (1 + ((N : ℝ) + 1)) < 1 :=
          (div_lt_one (by positivity)).2 (by linarith)
        rw [div_le_div_iff₀ (by linarith) (by positivity)]
        have hid : 2 * ((N : ℝ) - 1 + (1 - (N : ℝ) / (1 + ((N : ℝ) + 1)))) -
            ((N : ℝ) * (1 - (N : ℝ) / (1 + ((N : ℝ) + 1)))) * ((N : ℝ) + 1) = 0 := by
          field_simp; ring
        linarith
      have hdiff : 2 / ((N : ℝ) + 1) - 1 / ((N : ℝ) + 1) ≤ 1 / (N : ℝ) := by
        rw [div_sub_div_same, div_le_div_iff₀ (by positivity) hN_pos]; nlinarith
      linarith
  · by_cases hs_mid : (s : ℝ) ≤ (renyiBranch N (i + 1) t : ℝ)
    · by_cases hs_eq_br : s = renyiBranch N i 1
      · rw [hs_eq_br]
        have hae_sup : Set.Iio (renyiBranch N i 0) ≤ᵐ[renyiCondMeasure N t]
            renyiState N t 1 ⁻¹' Set.Iio (renyiBranch N i 1) := by
          filter_upwards [hne1] with u hu1 hu_mem
          simp only [Set.mem_preimage, Set.mem_Iio, ← Subtype.coe_lt_coe] at hu_mem ⊢
          rw [coe_renyiState_succ_of_ne_one hN1 t 0 hu1, renyiState_zero]
          simp only [zero_add]
          have h1u_pos : 0 < 1 - (u : ℝ) := sub_pos.2 (coe_lt_one_of_ne_one hu1)
          rw [coe_renyiBranch hN1 hi_ge 0, Set.Icc.coe_zero, zero_add] at hu_mem
          have hfl_lt : (N : ℝ) / (1 - (u : ℝ)) < (i : ℝ) := by
            rw [div_lt_iff₀ h1u_pos]
            rw [lt_sub_comm, div_lt_iff₀ hi_pos] at hu_mem
            linarith
          have hdig_lt : renyiNatDigit N 1 u < i := by
            rw [← Nat.floor_lt (div_nonneg (Nat.cast_nonneg N) h1u_pos.le),
              ← renyiNatDigit_one_eq] at hfl_lt
            exact hfl_lt
          have hd_ge2 : (2 : ℝ) ≤ (renyiNatDigit N 1 u : ℝ) := by
            exact_mod_cast le_trans hN (le_renyiNatDigit hN1 (Or.inl hu1))
          have hiR : (N : ℝ) + 1 ≤ i := by exact_mod_cast hi_gt
          have hd_pos : 0 < (t : ℝ) + (renyiNatDigit N 1 u : ℝ) := by linarith
          rw [coe_renyiBranch hN1 hi_ge 1, Set.Icc.coe_one, add_comm, sub_lt_sub_iff_left,
            div_lt_div_iff₀ (by linarith) hd_pos]
          have hd_le : (renyiNatDigit N 1 u : ℝ) + 1 ≤ (i : ℝ) := by
            exact_mod_cast Nat.succ_le_of_lt hdig_lt
          nlinarith
        have hGt_ge : renyiIterateCDF N t 0 (renyiBranch N i 0) ≤
            renyiStateCDF N t 1 (renyiBranch N i 1) := by
          rw [renyiStateCDF_def, renyiIterateCDF_zero]
          exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hae_sup)
        have hF0_ge : ((i : ℝ) - (N : ℝ)) / (i : ℝ) ≤
            renyiIterateCDF N t 0 (renyiBranch N i 0) := by
          refine (le_trans ?_ (hF0_ge_id (renyiBranch N i 0)))
          rw [coe_renyiBranch hN1 hi_ge 0, Set.Icc.coe_zero, zero_add]
          field_simp [hi_pos.ne']
          exact le_rfl
        have hG_le : renyiCDF N (renyiBranch N i 1) ≤ ((i : ℝ) + 1 - (N : ℝ)) / (i : ℝ) := by
          refine (renyiCDF_le_linear_frac hN (renyiBranch N i 1)).trans ?_
          rw [coe_renyiBranch hN1 hi_ge 1, Set.Icc.coe_one, add_comm]
          have hden : (N : ℝ) - 1 + (1 - (N : ℝ) / ((i : ℝ) + 1)) =
              (N : ℝ) * (i : ℝ) / ((i : ℝ) + 1) := by field_simp; ring
          rw [hden, div_le_div_iff₀
            (div_pos (mul_pos (by linarith) hi_pos) (by linarith)) hi_pos]
          field_simp; nlinarith
        have hdiff : ((i : ℝ) + 1 - (N : ℝ)) / (i : ℝ) - ((i : ℝ) - (N : ℝ)) / (i : ℝ) ≤
            1 / (N : ℝ) := by
          have hnum : ((i : ℝ) + 1 - (N : ℝ)) / (i : ℝ) - ((i : ℝ) - (N : ℝ)) / (i : ℝ) =
              1 / (i : ℝ) := by rw [div_sub_div_same]; ring
          rw [hnum, div_le_div_iff₀ hi_pos hN_pos]
          have hiR : (N : ℝ) ≤ i := by exact_mod_cast hi_ge
          nlinarith
        linarith
      · have hbr_lt : (renyiBranch N i 1 : ℝ) < (s : ℝ) :=
          lt_of_le_of_ne hbr_le fun h ↦ hs_eq_br (Subtype.ext h.symm)
        have hae_sup : Set.Iio (renyiBranch N (i + 1) 0) ≤ᵐ[renyiCondMeasure N t]
            renyiState N t 1 ⁻¹' Set.Iio s := by
          filter_upwards [hne1] with u hu1 hu_mem
          simp only [Set.mem_preimage, Set.mem_Iio, ← Subtype.coe_lt_coe] at hu_mem ⊢
          rw [coe_renyiState_succ_of_ne_one hN1 t 0 hu1, renyiState_zero]
          simp only [zero_add]
          have h1u_pos : 0 < 1 - (u : ℝ) := sub_pos.2 (coe_lt_one_of_ne_one hu1)
          rw [coe_renyiBranch hN1 (Nat.le_succ_of_le hi_ge) 0,
            Set.Icc.coe_zero, zero_add] at hu_mem
          have hfl_lt : (N : ℝ) / (1 - (u : ℝ)) < (i : ℝ) + 1 := by
            rw [div_lt_iff₀ h1u_pos]
            rw [lt_sub_comm, div_lt_iff₀ (by positivity)] at hu_mem
            push_cast at hu_mem ⊢; linarith
          have hdig_le : renyiNatDigit N 1 u ≤ i := by
            have hcast : ((i + 1 : ℕ) : ℝ) = (i : ℝ) + 1 := by push_cast; ring
            rw [← hcast, ← Nat.floor_lt (div_nonneg (Nat.cast_nonneg N) h1u_pos.le),
              ← renyiNatDigit_one_eq] at hfl_lt
            omega
          have hle_br : 1 - (N : ℝ) / ((renyiNatDigit N 1 u : ℝ) + (t : ℝ)) ≤
              (renyiBranch N i 1 : ℝ) := by
            have hd_ge2 : (2 : ℝ) ≤ (renyiNatDigit N 1 u : ℝ) := by
              exact_mod_cast le_trans hN (le_renyiNatDigit hN1 (Or.inl hu1))
            have hd_pos : 0 < (renyiNatDigit N 1 u : ℝ) + (t : ℝ) := by linarith
            rw [coe_renyiBranch hN1 hi_ge 1, Set.Icc.coe_one, sub_le_sub_iff_left,
              div_le_div_iff₀ (by linarith) hd_pos]
            have hd_le : (renyiNatDigit N 1 u : ℝ) ≤ i := by exact_mod_cast hdig_le
            exact mul_le_mul_of_nonneg_left (by linarith) hN_pos.le
          linarith
        have hGt_ge : renyiIterateCDF N t 0 (renyiBranch N (i + 1) 0) ≤
            renyiStateCDF N t 1 s := by
          rw [renyiStateCDF_def, renyiIterateCDF_zero]
          exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hae_sup)
        have hG_le : renyiCDF N s ≤ renyiCDF N (renyiBranch N (i + 1) 1) := by
          rw [renyiCDF_def, renyiCDF_def]
          exact measureReal_mono (Set.Iic_subset_Iic.2 (Subtype.coe_le_coe.1 hlt_br_succ.le))
        have hF0_ge : ((i : ℝ) + 1 - (N : ℝ)) / ((i : ℝ) + 1) ≤
            renyiIterateCDF N t 0 (renyiBranch N (i + 1) 0) := by
          refine (le_trans ?_ (hF0_ge_id (renyiBranch N (i + 1) 0)))
          rw [coe_renyiBranch hN1 (Nat.le_succ_of_le hi_ge) 0, Set.Icc.coe_zero, zero_add]
          push_cast
          field_simp [show (i : ℝ) + 1 ≠ 0 by linarith]
          exact le_rfl
        have hG_br : renyiCDF N (renyiBranch N (i + 1) 1) ≤
            ((i : ℝ) + 2 - (N : ℝ)) / ((i : ℝ) + 1) := by
          refine (renyiCDF_le_linear_frac hN (renyiBranch N (i + 1) 1)).trans ?_
          rw [coe_renyiBranch hN1 (Nat.le_succ_of_le hi_ge) 1, Set.Icc.coe_one]
          push_cast
          have hden : (N : ℝ) - 1 + (1 - (N : ℝ) / (1 + ((i : ℝ) + 1))) =
              (N : ℝ) * ((i : ℝ) + 1) / (1 + ((i : ℝ) + 1)) := by
            field_simp [show 1 + ((i : ℝ) + 1) ≠ 0 by linarith]; ring
          rw [hden, div_le_div_iff₀
            (div_pos (mul_pos hN_pos (by linarith)) (by linarith)) (by linarith)]
          field_simp [hN_pos.ne', show (i : ℝ) + 1 ≠ 0 by linarith,
            show 1 + ((i : ℝ) + 1) ≠ 0 by linarith]
          nlinarith
        have hdiff : ((i : ℝ) + 2 - (N : ℝ)) / ((i : ℝ) + 1) -
            ((i : ℝ) + 1 - (N : ℝ)) / ((i : ℝ) + 1) ≤ 1 / (N : ℝ) := by
          have hnum : ((i : ℝ) + 2 - (N : ℝ)) / ((i : ℝ) + 1) -
              ((i : ℝ) + 1 - (N : ℝ)) / ((i : ℝ) + 1) = 1 / ((i : ℝ) + 1) := by
            rw [div_sub_div_same]; ring
          rw [hnum, div_le_div_iff₀ (by linarith) hN_pos]
          have hiR : (N : ℝ) ≤ i := by exact_mod_cast hi_ge
          nlinarith
        linarith
    · have hs_gt_t : (renyiBranch N (i + 1) t : ℝ) < (s : ℝ) := lt_of_not_ge hs_mid
      have hae_sup : Set.Iio (renyiBranch N (i + 1) 1) ≤ᵐ[renyiCondMeasure N t]
          renyiState N t 1 ⁻¹' Set.Iio s := by
        filter_upwards [hne1] with u hu1 hu_mem
        simp only [Set.mem_preimage, Set.mem_Iio, ← Subtype.coe_lt_coe] at hu_mem ⊢
        rw [coe_renyiState_succ_of_ne_one hN1 t 0 hu1, renyiState_zero]
        simp only [zero_add]
        have h1u_pos : 0 < 1 - (u : ℝ) := sub_pos.2 (coe_lt_one_of_ne_one hu1)
        have hu_br : (u : ℝ) < 1 - (N : ℝ) / (1 + ((i : ℝ) + 1)) := by
          rw [coe_renyiBranch hN1 (Nat.le_succ_of_le hi_ge) 1] at hu_mem
          have h1coe : ((1 : I) : ℝ) = 1 := rfl
          rw [h1coe] at hu_mem
          push_cast at hu_mem
          exact hu_mem
        have hfl_lt : (N : ℝ) / (1 - (u : ℝ)) < 1 + ((i : ℝ) + 1) := by
          rw [div_lt_iff₀ h1u_pos]
          rw [lt_sub_comm, div_lt_iff₀ (by linarith)] at hu_br
          linarith
        have hdig_le : renyiNatDigit N 1 u ≤ i + 1 := by
          have hcast : ((i + 1 + 1 : ℕ) : ℝ) = 1 + ((i : ℝ) + 1) := by push_cast; ring
          rw [← hcast, ← Nat.floor_lt (div_nonneg (Nat.cast_nonneg N) h1u_pos.le),
            ← renyiNatDigit_one_eq] at hfl_lt
          omega
        have hle_br : 1 - (N : ℝ) / ((renyiNatDigit N 1 u : ℝ) + (t : ℝ)) ≤
            (renyiBranch N (i + 1) t : ℝ) := by
          have hd_ge2 : (2 : ℝ) ≤ (renyiNatDigit N 1 u : ℝ) := by
            exact_mod_cast le_trans hN (le_renyiNatDigit hN1 (Or.inl hu1))
          have hd_pos : 0 < (renyiNatDigit N 1 u : ℝ) + (t : ℝ) := by linarith
          rw [coe_renyiBranch hN1 (Nat.le_succ_of_le hi_ge) t, sub_le_sub_iff_left,
            div_le_div_iff₀ (by push_cast; linarith) hd_pos]
          have hd_le : (renyiNatDigit N 1 u : ℝ) ≤ (i : ℝ) + 1 := by
            exact_mod_cast hdig_le
          push_cast
          exact mul_le_mul_of_nonneg_left (by linarith) hN_pos.le
        linarith
      have hGt_ge : renyiIterateCDF N t 0 (renyiBranch N (i + 1) 1) ≤
          renyiStateCDF N t 1 s := by
        rw [renyiStateCDF_def, renyiIterateCDF_zero]
        exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hae_sup)
      have hG_le : renyiCDF N s ≤ renyiCDF N (renyiBranch N (i + 1) 1) := by
        rw [renyiCDF_def, renyiCDF_def]
        exact measureReal_mono (Set.Iic_subset_Iic.2 (Subtype.coe_le_coe.1 hlt_br_succ.le))
      have hF0_ge : ((i : ℝ) + 2 - (N : ℝ)) / ((i : ℝ) + 2) ≤
          renyiIterateCDF N t 0 (renyiBranch N (i + 1) 1) := by
        refine (le_trans ?_ (hF0_ge_id (renyiBranch N (i + 1) 1)))
        rw [coe_renyiBranch hN1 (Nat.le_succ_of_le hi_ge) 1, Set.Icc.coe_one]
        push_cast
        field_simp [show 1 + ((i : ℝ) + 1) ≠ 0 by linarith]
        have hiR : (N : ℝ) ≤ i := by exact_mod_cast hi_ge
        nlinarith
      have hG_br : renyiCDF N (renyiBranch N (i + 1) 1) ≤
          ((i : ℝ) + 2 - (N : ℝ)) / ((i : ℝ) + 1) := by
        refine (renyiCDF_le_linear_frac hN (renyiBranch N (i + 1) 1)).trans ?_
        rw [coe_renyiBranch hN1 (Nat.le_succ_of_le hi_ge) 1, Set.Icc.coe_one]
        push_cast
        have hden : (N : ℝ) - 1 + (1 - (N : ℝ) / (1 + ((i : ℝ) + 1))) =
            (N : ℝ) * ((i : ℝ) + 1) / (1 + ((i : ℝ) + 1)) := by
          field_simp [show 1 + ((i : ℝ) + 1) ≠ 0 by linarith]; ring
        rw [hden, div_le_div_iff₀
          (div_pos (mul_pos hN_pos (by linarith)) (by linarith)) (by linarith)]
        field_simp [hN_pos.ne', show (i : ℝ) + 1 ≠ 0 by linarith,
          show 1 + ((i : ℝ) + 1) ≠ 0 by linarith]
        nlinarith
      have hdiff : ((i : ℝ) + 2 - (N : ℝ)) / ((i : ℝ) + 1) -
          ((i : ℝ) + 2 - (N : ℝ)) / ((i : ℝ) + 2) ≤ 1 / (N : ℝ) := by
        have hid : ((i : ℝ) + 2 - (N : ℝ)) / ((i : ℝ) + 1) -
            ((i : ℝ) + 2 - (N : ℝ)) / ((i : ℝ) + 2) =
            ((i : ℝ) + 2 - (N : ℝ)) / (((i : ℝ) + 1) * ((i : ℝ) + 2)) := by
          field_simp [show (i : ℝ) + 1 ≠ 0 by linarith, show (i : ℝ) + 2 ≠ 0 by linarith]
          ring
        rw [hid, div_le_div_iff₀ (by positivity) hN_pos]
        have hiR : (N : ℝ) ≤ i := by exact_mod_cast hi_ge
        nlinarith [sq_nonneg ((i : ℝ) - (N : ℝ))]
      linarith

/-- Sharp uniform initial error bound `(3.17)` on all of $I$: for every $2 \le N$ and $t \in I$,
$\alpha^t_{N, 1} \le 1 / N$. -/
theorem renyiStateError_one_le {N : ℕ} (hN : 2 ≤ N) (t : I) :
    renyiStateError N t 1 ≤ 1 / (N : ℝ) := by
  have := isProbabilityMeasure_renyiCondMeasure hN t
  have := isProbabilityMeasure_renyiMeasure hN
  have hN1 : 1 ≤ N := Nat.one_le_of_lt hN
  have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hN_pos : (0 : ℝ) < N := by linarith
  have hN1_pos : (0 : ℝ) < (N : ℝ) - 1 := by linarith
  have ht0 : (0 : ℝ) ≤ (t : ℝ) := Set.Icc.coe_nonneg t
  have ht1 : (t : ℝ) ≤ 1 := Set.Icc.coe_le_one t
  have hne1 : ∀ᵐ u ∂(renyiCondMeasure N t), u ≠ (1 : I) := by
    change (renyiCondMeasure N t) {u : I | ¬u ≠ (1 : I)} = 0; simp [measure_singleton]
  have hG_at_inv : renyiCDF N (renyiBranch N N 1) ≤ 1 / (N : ℝ) := by
    refine (renyiCDF_le_linear_frac hN (renyiBranch N N 1)).trans ?_
    rw [coe_renyiBranch hN1 le_rfl 1, Set.Icc.coe_one]
    have hden_pos : 0 < (N : ℝ) - 1 + (1 - (N : ℝ) / (1 + (N : ℝ))) := by
      have : (N : ℝ) - 1 + (1 - (N : ℝ) / (1 + (N : ℝ))) = (N : ℝ) ^ 2 / (1 + (N : ℝ)) := by
        field_simp; ring
      rw [this]; positivity
    rw [div_le_div_iff₀ hden_pos hN_pos]; field_simp; nlinarith [hN2]
  have hF0_at_inv : renyiIterateCDF N t 0 (renyiBranch N N 1) ≤ 1 / (N : ℝ) := by
    rw [renyiIterateCDF_zero_eq_frac hN t (renyiBranch N N 1),
      coe_renyiBranch hN1 le_rfl 1, Set.Icc.coe_one]
    have hden_pos : 0 < (N : ℝ) - (1 - (1 - (N : ℝ) / (1 + (N : ℝ)))) * (1 - (t : ℝ)) := by
      have : (N : ℝ) - (1 - (1 - (N : ℝ) / (1 + (N : ℝ)))) * (1 - (t : ℝ)) =
          (N : ℝ) * ((N : ℝ) + (t : ℝ)) / (1 + (N : ℝ)) := by field_simp; ring
      rw [this]; exact div_pos (mul_pos (by positivity) (by linarith)) (by positivity)
    rw [div_le_div_iff₀ hden_pos hN_pos]; field_simp; ring_nf; nlinarith [ht0, ht1, hN2]
  have hF0_le_frac : ∀ x : I,
      renyiIterateCDF N t 0 x ≤ (N : ℝ) * (x : ℝ) / ((N : ℝ) - 1 + (x : ℝ)) := fun x ↦ by
    have hprod_le : (1 - (x : ℝ)) * (1 - (t : ℝ)) ≤ 1 - (x : ℝ) :=
      mul_le_of_le_one_right (by linarith [x.2.2]) (by linarith)
    have hden1 : 0 < (N : ℝ) - (1 - (x : ℝ)) * (1 - (t : ℝ)) := by linarith [x.2.1]
    have hden2 : 0 < (N : ℝ) - 1 + (x : ℝ) := by linarith [x.2.1]
    rw [renyiIterateCDF_zero_eq_frac hN t x, div_le_div_iff₀ hden1 hden2]
    exact mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hN_pos.le x.2.1)
  refine renyiStateError_le_of_forall t 1 fun s ↦ ?_
  by_cases hs1 : s = 1
  · subst hs1
    have hG1 : renyiCDF N 1 = 1 := by rw [renyiCDF_def, Iic_one_eq_univ, probReal_univ]
    have hGt1 : renyiStateCDF N t 1 1 = 1 := by
      have hae : renyiState N t 1 ⁻¹' Set.Iio (1 : I) =ᵐ[renyiCondMeasure N t] Set.univ := by
        rw [eventuallyEqSet_iff]
        filter_upwards [hne1] with u hu1
        simp only [Set.mem_preimage, Set.mem_Iio, Set.mem_univ, iff_true, ← Subtype.coe_lt_coe,
          Set.Icc.coe_one]
        rw [renyiState_succ, renyiDigit_eq_coe_renyiNatDigit N (Or.inl hu1), renyiExtBranch_coe]
        exact coe_renyiBranch_lt_one hN1 (le_renyiNatDigit hN1 (Or.inl hu1)) _
      rw [renyiStateCDF_def, measureReal_def, measure_congr hae, ← measureReal_def, probReal_univ]
    rw [hG1, hGt1, sub_self, abs_zero]; positivity
  · have hs1R : (s : ℝ) < 1 := coe_lt_one_of_ne_one hs1
    by_cases hs_le : (s : ℝ) ≤ 1 / ((N : ℝ) + 1)
    · have hs_le_br : s ≤ renyiBranch N N 1 := by
        rw [← Subtype.coe_le_coe, coe_renyiBranch hN1 le_rfl 1, Set.Icc.coe_one]
        have : 1 - (N : ℝ) / (1 + (N : ℝ)) = 1 / ((N : ℝ) + 1) := by field_simp; ring
        linarith
      have hG_le : renyiCDF N s ≤ 1 / (N : ℝ) := by
        have hmono : renyiCDF N s ≤ renyiCDF N (renyiBranch N N 1) := by
          rw [renyiCDF_def, renyiCDF_def]
          exact measureReal_mono (Set.Iic_subset_Iic.2 hs_le_br)
        exact hmono.trans hG_at_inv
      have hGt_le : renyiStateCDF N t 1 s ≤ 1 / (N : ℝ) := by
        have hae_sub : renyiState N t 1 ⁻¹' Set.Iio s ≤ᵐ[renyiCondMeasure N t]
            Set.Iio (renyiBranch N N 1) := by
          filter_upwards [hne1] with u hu1 hu_mem
          simp only [Set.mem_preimage, Set.mem_Iio, ← Subtype.coe_lt_coe] at hu_mem ⊢
          rw [coe_renyiState_succ_of_ne_one hN1 t 0 hu1, renyiState_zero] at hu_mem
          simp only [zero_add] at hu_mem
          rw [coe_renyiBranch hN1 le_rfl 1, Set.Icc.coe_one]
          have hd_ge : N ≤ renyiNatDigit N 1 u := le_renyiNatDigit hN1 (Or.inl hu1)
          have hdig_eq : renyiNatDigit N 1 u = N := by
            by_contra hne_N
            have hd_succ : (N : ℝ) + 1 ≤ (renyiNatDigit N 1 u : ℝ) := by
              exact_mod_cast (show N + 1 ≤ _ by omega)
            have hlow : 1 / ((N : ℝ) + 1) ≤
                1 - (N : ℝ) / ((renyiNatDigit N 1 u : ℝ) + (t : ℝ)) := by
              have hd_pos : 0 < (renyiNatDigit N 1 u : ℝ) + (t : ℝ) := by linarith
              rw [show 1 / ((N : ℝ) + 1) = 1 - (N : ℝ) / ((N : ℝ) + 1) by field_simp; ring,
                sub_le_sub_iff_left, div_le_div_iff₀ hd_pos (by positivity)]
              nlinarith
            linarith
          have h1u_pos : 0 < 1 - (u : ℝ) := sub_pos.2 (coe_lt_one_of_ne_one hu1)
          have hfl_lt : (N : ℝ) / (1 - (u : ℝ)) < (N : ℝ) + 1 := by
            have hcast : ((N + 1 : ℕ) : ℝ) = (N : ℝ) + 1 := by push_cast; ring
            rw [← hcast, ← Nat.floor_lt (div_nonneg (Nat.cast_nonneg N) h1u_pos.le),
              ← renyiNatDigit_one_eq, hdig_eq]
            omega
          rw [lt_sub_comm, div_lt_iff₀ (by positivity), mul_comm (1 - (u : ℝ)) (1 + (N : ℝ))]
          rw [div_lt_iff₀ h1u_pos] at hfl_lt
          linarith
        have hle_F0 : renyiStateCDF N t 1 s ≤ renyiIterateCDF N t 0 (renyiBranch N N 1) := by
          rw [renyiStateCDF_def, renyiIterateCDF_zero]
          exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hae_sub)
        exact hle_F0.trans hF0_at_inv
      have hG_nn : 0 ≤ renyiCDF N s := by rw [renyiCDF_def]; exact measureReal_nonneg
      rw [abs_le]
      exact ⟨by linarith [renyiStateCDF_nonneg N t 1 s], by linarith⟩
    · have hs_gt : 1 / ((N : ℝ) + 1) < (s : ℝ) := lt_of_not_ge hs_le
      let i : ℕ := ⌊(N : ℝ) / (1 - (s : ℝ))⌋₊ - 1
      have h1s_pos : 0 < 1 - (s : ℝ) := sub_pos.2 hs1R
      have hfl_ge : N + 1 ≤ ⌊(N : ℝ) / (1 - (s : ℝ))⌋₊ := by
        rw [div_lt_iff₀ (by positivity)] at hs_gt
        refine Nat.le_floor ((le_div_iff₀ h1s_pos).2 ?_)
        push_cast; linarith
      have hi_ge : N ≤ i := by dsimp [i]; omega
      have hi_pos : (0 : ℝ) < i := by
        have hiR : (N : ℝ) ≤ i := by exact_mod_cast hi_ge
        linarith
      have hi1_eq : i + 1 = ⌊(N : ℝ) / (1 - (s : ℝ))⌋₊ := by dsimp [i]; omega
      clear_value i
      have hbr_le : (renyiBranch N i 1 : ℝ) ≤ (s : ℝ) := by
        rw [coe_renyiBranch hN1 hi_ge 1, Set.Icc.coe_one, add_comm]
        have h1 : ((⌊(N : ℝ) / (1 - (s : ℝ))⌋₊ : ℕ) : ℝ) ≤ (N : ℝ) / (1 - (s : ℝ)) :=
          Nat.floor_le (div_nonneg (Nat.cast_nonneg N) h1s_pos.le)
        have hcast : ((⌊(N : ℝ) / (1 - (s : ℝ))⌋₊ : ℕ) : ℝ) = (i : ℝ) + 1 := by
          rw [← hi1_eq]; push_cast; ring
        rw [hcast] at h1
        rw [sub_le_comm, le_div_iff₀ (by linarith)]
        rw [le_div_iff₀ h1s_pos] at h1
        linarith
      have hlt_br_succ : (s : ℝ) < (renyiBranch N (i + 1) 1 : ℝ) := by
        rw [coe_renyiBranch hN1 (Nat.le_succ_of_le hi_ge) 1, Set.Icc.coe_one, add_comm]
        have h2 : (N : ℝ) / (1 - (s : ℝ)) < ((⌊(N : ℝ) / (1 - (s : ℝ))⌋₊ : ℕ) : ℝ) + 1 :=
          Nat.lt_floor_add_one _
        have hcast : ((⌊(N : ℝ) / (1 - (s : ℝ))⌋₊ : ℕ) : ℝ) = (i : ℝ) + 1 := by
          rw [← hi1_eq]; push_cast; ring
        rw [hcast] at h2
        push_cast
        rw [lt_sub_comm, div_lt_iff₀ (by linarith)]
        rw [div_lt_iff₀ h1s_pos] at h2
        linarith
      have hGt_upper :
          renyiStateCDF N t 1 s ≤ renyiIterateCDF N t 0 (renyiBranch N (i + 1) 1) := by
        have hae_sub : renyiState N t 1 ⁻¹' Set.Iio s ≤ᵐ[renyiCondMeasure N t]
            Set.Iio (renyiBranch N (i + 1) 1) := by
          filter_upwards [hne1] with u hu1 hu_mem
          simp only [Set.mem_preimage, Set.mem_Iio, ← Subtype.coe_lt_coe] at hu_mem ⊢
          rw [coe_renyiState_succ_of_ne_one hN1 t 0 hu1, renyiState_zero] at hu_mem
          simp only [zero_add] at hu_mem
          have hdig_le : renyiNatDigit N 1 u ≤ i + 1 := by
            by_contra hgt_i
            have hd_succ : (i : ℝ) + 2 ≤ (renyiNatDigit N 1 u : ℝ) := by
              have hcast : ((i + 2 : ℕ) : ℝ) = (i : ℝ) + 2 := by push_cast; ring
              rw [← hcast]; exact_mod_cast (show i + 2 ≤ _ by omega)
            have hlow : (renyiBranch N (i + 1) 1 : ℝ) ≤
                1 - (N : ℝ) / ((renyiNatDigit N 1 u : ℝ) + (t : ℝ)) := by
              have hd_pos : 0 < (renyiNatDigit N 1 u : ℝ) + (t : ℝ) := by linarith
              rw [coe_renyiBranch hN1 (Nat.le_succ_of_le hi_ge) 1, Set.Icc.coe_one,
                sub_le_sub_iff_left, div_le_div_iff₀ hd_pos (by push_cast; linarith)]
              push_cast
              have h1 : 1 + ((i : ℝ) + 1) ≤ (renyiNatDigit N 1 u : ℝ) + (t : ℝ) := by
                linarith [ht0]
              exact mul_le_mul_of_nonneg_left h1 (by positivity)
            linarith
          have h1u_pos : 0 < 1 - (u : ℝ) := sub_pos.2 (coe_lt_one_of_ne_one hu1)
          have hfl_lt : (N : ℝ) / (1 - (u : ℝ)) < ((i + 1 : ℕ) : ℝ) + 1 := by
            have hcast : ((i + 1 + 1 : ℕ) : ℝ) = ((i + 1 : ℕ) : ℝ) + 1 := by push_cast; ring
            rw [← hcast, ← Nat.floor_lt (div_nonneg (Nat.cast_nonneg N) h1u_pos.le),
              ← renyiNatDigit_one_eq]
            omega
          rw [coe_renyiBranch hN1 (Nat.le_succ_of_le hi_ge) 1, Set.Icc.coe_one, add_comm,
            lt_sub_comm, div_lt_iff₀ (by push_cast; linarith),
            mul_comm (1 - (u : ℝ)) (((i + 1 : ℕ) : ℝ) + 1)]
          rw [div_lt_iff₀ h1u_pos] at hfl_lt
          linarith
        rw [renyiStateCDF_def, renyiIterateCDF_zero]
        exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hae_sub)
      have hG_lower : renyiCDF N (renyiBranch N i 1) ≤ renyiCDF N s := by
        rw [renyiCDF_def, renyiCDF_def]
        exact measureReal_mono (Set.Iic_subset_Iic.2 (Subtype.coe_le_coe.1 hbr_le))
      have hupper_diff : renyiStateCDF N t 1 s - renyiCDF N s ≤ 1 / (N : ℝ) := by
        by_cases hs_mid : (s : ℝ) ≤ (renyiBranch N (i + 1) t : ℝ)
        · have hae_sub : renyiState N t 1 ⁻¹' Set.Iio s ≤ᵐ[renyiCondMeasure N t]
              Set.Iio (renyiBranch N i 1) := by
            filter_upwards [hne1] with u hu1 hu_mem
            simp only [Set.mem_preimage, Set.mem_Iio, ← Subtype.coe_lt_coe] at hu_mem ⊢
            rw [coe_renyiState_succ_of_ne_one hN1 t 0 hu1, renyiState_zero, zero_add] at hu_mem
            have h1u_pos : 0 < 1 - (u : ℝ) := sub_pos.2 (coe_lt_one_of_ne_one hu1)
            have hdig_le : renyiNatDigit N 1 u ≤ i := by
              by_contra hgt_i
              have hd_succ : (i : ℝ) + 1 ≤ (renyiNatDigit N 1 u : ℝ) := by
                exact_mod_cast (show i + 1 ≤ _ by omega)
              have hlow : (renyiBranch N (i + 1) t : ℝ) ≤
                  1 - (N : ℝ) / ((renyiNatDigit N 1 u : ℝ) + (t : ℝ)) := by
                have hd_pos : 0 < (renyiNatDigit N 1 u : ℝ) + (t : ℝ) := by linarith
                rw [coe_renyiBranch hN1 (Nat.le_succ_of_le hi_ge) t, sub_le_sub_iff_left,
                  div_le_div_iff₀ hd_pos (by push_cast; linarith)]
                push_cast
                exact mul_le_mul_of_nonneg_left (by linarith) hN_pos.le
              linarith
            have hfl_lt : (N : ℝ) / (1 - (u : ℝ)) < (i : ℝ) + 1 := by
              have hcast : ((i + 1 : ℕ) : ℝ) = (i : ℝ) + 1 := by push_cast; ring
              rw [← hcast, ← Nat.floor_lt (div_nonneg (Nat.cast_nonneg N) h1u_pos.le),
                ← renyiNatDigit_one_eq]
              omega
            rw [coe_renyiBranch hN1 hi_ge 1, Set.Icc.coe_one, add_comm,
              lt_sub_comm, div_lt_iff₀ (by linarith), mul_comm (1 - (u : ℝ)) ((i : ℝ) + 1)]
            rw [div_lt_iff₀ h1u_pos] at hfl_lt
            linarith
          have hGt_le_i : renyiStateCDF N t 1 s ≤ renyiIterateCDF N t 0 (renyiBranch N i 1) := by
            rw [renyiStateCDF_def, renyiIterateCDF_zero]
            exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hae_sub)
          have h1 := hF0_le_frac (renyiBranch N i 1)
          have h2 := linear_frac_sub_renyiCDF_le hN (renyiBranch N i 1)
          linarith
        · have hs_gt_t : (renyiBranch N (i + 1) t : ℝ) < (s : ℝ) := lt_of_not_ge hs_mid
          have hG_ge_t : renyiCDF N (renyiBranch N (i + 1) t) ≤ renyiCDF N s := by
            rw [renyiCDF_def, renyiCDF_def]
            exact measureReal_mono (Set.Iic_subset_Iic.2 (Subtype.coe_le_coe.1 hs_gt_t.le))
          have hiR : (N : ℝ) ≤ i := by exact_mod_cast hi_ge
          have h1 : renyiIterateCDF N t 0 (renyiBranch N (i + 1) 1) =
              ((i : ℝ) + 2 - (N : ℝ)) / ((i : ℝ) + 1 + (t : ℝ)) := by
            rw [renyiIterateCDF_zero_eq_frac hN t (renyiBranch N (i + 1) 1),
              coe_renyiBranch hN1 (Nat.le_succ_of_le hi_ge) 1, Set.Icc.coe_one]
            push_cast
            have hden : (N : ℝ) - (1 - (1 - (N : ℝ) / (1 + ((i : ℝ) + 1)))) * (1 - (t : ℝ)) =
                (N : ℝ) * ((i : ℝ) + 1 + (t : ℝ)) / (1 + ((i : ℝ) + 1)) := by
              field_simp [show 1 + ((i : ℝ) + 1) ≠ 0 by linarith]; ring
            rw [hden, div_eq_div_iff (by positivity) (by positivity)]
            field_simp [show 1 + ((i : ℝ) + 1) ≠ 0 by linarith]; ring
          have h2 : ((N : ℝ) - 1) * ((i : ℝ) + 1 + (t : ℝ) - (N : ℝ)) /
              ((N : ℝ) * ((i : ℝ) + (t : ℝ))) ≤ renyiCDF N (renyiBranch N (i + 1) t) := by
            refine le_trans ?_ (linear_frac_le_renyiCDF hN (renyiBranch N (i + 1) t))
            rw [coe_renyiBranch hN1 (Nat.le_succ_of_le hi_ge) t]
            push_cast
            have hden1 : 0 < (N : ℝ) * ((i : ℝ) + (t : ℝ)) := by positivity
            have hden2 : 0 < (N : ℝ) - 1 + (1 - (N : ℝ) / ((t : ℝ) + ((i : ℝ) + 1))) := by
              have : (N : ℝ) - 1 + (1 - (N : ℝ) / ((t : ℝ) + ((i : ℝ) + 1))) =
                  (N : ℝ) * ((i : ℝ) + (t : ℝ)) / ((t : ℝ) + ((i : ℝ) + 1)) := by
                field_simp [show (t : ℝ) + ((i : ℝ) + 1) ≠ 0 by linarith]; ring
              rw [this]; positivity
            rw [div_le_div_iff₀ hden1 hden2]
            field_simp [show (t : ℝ) + ((i : ℝ) + 1) ≠ 0 by linarith]
            ring_nf
            exact le_rfl
          have h3 : ((i : ℝ) + 2 - (N : ℝ)) / ((i : ℝ) + 1 + (t : ℝ)) -
              ((N : ℝ) - 1) * ((i : ℝ) + 1 + (t : ℝ) - (N : ℝ)) /
                ((N : ℝ) * ((i : ℝ) + (t : ℝ))) ≤ 1 / (N : ℝ) := by
            have hdenL : 0 < ((i : ℝ) + 1 + (t : ℝ)) * ((N : ℝ) * ((i : ℝ) + (t : ℝ))) := by
              positivity
            rw [div_sub_div _ _ (by positivity) (by positivity),
              div_le_div_iff₀ hdenL hN_pos]
            let d : ℝ := (i : ℝ) - (N : ℝ)
            have hd0 : 0 ≤ d := sub_nonneg.2 hiR
            have hi_eq_d : (i : ℝ) = (N : ℝ) + d := by dsimp [d]; ring
            rw [hi_eq_d]
            have hpoly : 1 * (((N : ℝ) + d + 1 + (t : ℝ)) * ((N : ℝ) * ((N : ℝ) + d + (t : ℝ)))) -
                (((N : ℝ) + d + 2 - (N : ℝ)) * ((N : ℝ) * ((N : ℝ) + d + (t : ℝ))) -
                  ((N : ℝ) + d + 1 + (t : ℝ)) *
                    (((N : ℝ) - 1) * ((N : ℝ) + d + 1 + (t : ℝ) - (N : ℝ)))) * (N : ℝ) =
                (N : ℝ) * (((N : ℝ) - 1) * (d + (t : ℝ) + 1) +
                  (N : ℝ) * (t : ℝ) * ((N : ℝ) + d + (t : ℝ))) := by ring
            rw [← sub_nonneg, hpoly]
            positivity
          linarith
      have hlower_diff : renyiCDF N s - renyiStateCDF N t 1 s ≤ 1 / (N : ℝ) :=
        renyiStateError_one_lower_diff hN t s hi_ge hbr_le hlt_br_succ
      rw [abs_le]
      refine ⟨?_, ?_⟩
      · linarith [hlower_diff]
      · linarith [hupper_diff]

/-- Exponential error bound (`Theorem 3.1`): for $2 \le N$, $t \in I$, and $1 \le n$,
$\alpha^t_{N, n} \le \frac{1}{N} \tilde{c}_N^{n - 1}$. -/
theorem renyiStateError_le {N n : ℕ} (hN : 2 ≤ N) (hn : 1 ≤ n) (t : I) :
    renyiStateError N t n ≤ (1 / (N : ℝ)) * (renyiUniformContractionRate N) ^ (n - 1) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  rw [Nat.add_sub_cancel]
  induction k with
  | zero =>
    rw [pow_zero, mul_one]
    exact renyiStateError_one_le hN t
  | succ k ih =>
    calc
      renyiStateError N t (k + 1 + 1)
        ≤ renyiUniformContractionRate N * renyiStateError N t (k + 1) :=
          renyiStateError_succ_le hN (by omega) t
      _ ≤ renyiUniformContractionRate N *
            ((1 / (N : ℝ)) * (renyiUniformContractionRate N) ^ k) :=
          mul_le_mul_of_nonneg_left (ih (by omega)) (renyiUniformContractionRate_pos hN).le
      _ = (1 / (N : ℝ)) * (renyiUniformContractionRate N) ^ (k + 1) := by
          rw [pow_succ]; ring

/-- Pointwise exponential convergence for $G^t_{N, n}$ (`Theorem 3.1`): for $2 \le N$,
$t, x \in I$, and $1 \le n$,
$|G^t_{N, n}(x) - G_N(x)| \le \frac{1}{N} \tilde{c}_N^{n - 1}$. -/
theorem abs_renyiStateCDF_sub_renyiCDF_le_pow {N n : ℕ} (hN : 2 ≤ N) (hn : 1 ≤ n) (t x : I) :
    |renyiStateCDF N t n x - renyiCDF N x| ≤
      (1 / (N : ℝ)) * (renyiUniformContractionRate N) ^ (n - 1) :=
  (abs_renyiStateCDF_sub_renyiCDF_le hN t n x).trans (renyiStateError_le hN hn t)

/-- Pointwise exponential convergence for $F^t_{N, n}$ (`Theorem 3.1`): for $2 \le N$,
$t, x \in I$, and $1 \le n$,
$|F^t_{N, n}(x) - G_N(x)| \le \beta_N \cdot \frac{1}{N} \tilde{c}_N^{n - 1}$. -/
theorem abs_renyiIterateCDF_sub_renyiCDF_le_pow {N n : ℕ} (hN : 2 ≤ N) (hn : 1 ≤ n) (t x : I) :
    |renyiIterateCDF N t n x - renyiCDF N x| ≤
      renyiKernelSup N * ((1 / (N : ℝ)) * (renyiUniformContractionRate N) ^ (n - 1)) := by
  have hβ_nn : 0 ≤ renyiKernelSup N := by
    have h0 := (isLUB_kernel_range_eq_renyiKernelSup hN).1 ⟨0, rfl⟩
    simp only [Set.Icc.coe_zero, zero_mul, zero_div] at h0
    exact h0
  exact (abs_renyiIterateCDF_sub_renyiCDF_le hN t n x).trans
    (mul_le_mul_of_nonneg_left (renyiStateError_le hN hn t) hβ_nn)

/-- Denominator positivity guard for Section 4: for $2 \le N$ and $1 \le n$,
$\frac{1}{N} \tilde{c}_N^n < 1$. -/
theorem inv_mul_renyiUniformContractionRate_pow_lt_one {N n : ℕ} (hN : 2 ≤ N) (hn : 1 ≤ n) :
    (1 / (N : ℝ)) * (renyiUniformContractionRate N) ^ n < 1 := by
  have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have h1 : 1 / (N : ℝ) ≤ 1 := by
    rw [div_le_one (by linarith)]; linarith
  have h2 : (renyiUniformContractionRate N) ^ n < 1 :=
    pow_lt_one₀ (renyiUniformContractionRate_pos hN).le
      (renyiUniformContractionRate_lt_one hN) (by omega)
  calc
    (1 / (N : ℝ)) * (renyiUniformContractionRate N) ^ n
      ≤ 1 * (renyiUniformContractionRate N) ^ n :=
        mul_le_mul_of_nonneg_right h1 (pow_nonneg (renyiUniformContractionRate_pos hN).le n)
    _ = (renyiUniformContractionRate N) ^ n := one_mul _
    _ < 1 := h2

/-- Denominator positivity guard for Section 4: for $2 \le N$ and $1 \le n$,
$\frac{1}{N - 1} \tilde{c}_N^n < 1$. -/
theorem inv_pred_mul_renyiUniformContractionRate_pow_lt_one {N n : ℕ} (hN : 2 ≤ N) (hn : 1 ≤ n) :
    (1 / ((N : ℝ) - 1)) * (renyiUniformContractionRate N) ^ n < 1 := by
  have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have h1 : 1 / ((N : ℝ) - 1) ≤ 1 := by
    rw [div_le_one (by linarith)]; linarith
  have h2 : (renyiUniformContractionRate N) ^ n < 1 :=
    pow_lt_one₀ (renyiUniformContractionRate_pos hN).le
      (renyiUniformContractionRate_lt_one hN) (by omega)
  calc
    (1 / ((N : ℝ) - 1)) * (renyiUniformContractionRate N) ^ n
      ≤ 1 * (renyiUniformContractionRate N) ^ n :=
        mul_le_mul_of_nonneg_right h1 (pow_nonneg (renyiUniformContractionRate_pos hN).le n)
    _ = (renyiUniformContractionRate N) ^ n := one_mul _
    _ < 1 := h2

end Papers.arxiv_2309_12649
end
