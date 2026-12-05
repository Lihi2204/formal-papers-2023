module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Molla Basir Ahamed, Taimur Rahman, "Complex
   symmetric weighted composition operators on the space $\mathcal{H}^2_2(\mathbb{D})$",
   arXiv:2311.15192, https://arxiv.org/abs/2311.15192. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Complex.WeightedHardy.Operators
public import Papers.arxiv_2311_15192.Space

/-!
# Multiplication Operators and Algebra Structure on $\mathcal{H}^2_2(\mathbb{D})$

Formalizes Section 3 of Molla Basir Ahamed and Taimur Rahman, *Complex symmetric weighted
composition operators on the space $\mathcal{H}^2_2(\mathbb{D})$* (`arXiv:2311.15192`,
`main.tex`, lines 183–267):

1. **Sharp uniform supremum bound (Theorem 3.1)**:
   $\|f\|_\infty \le \sqrt{\zeta(4) - \zeta(5)}\,\|f\|_{\mathcal{H}^2_2}$ (`thm_3_1_supNorm_le`)
   with sharp extremal witness $f_0(z) = \sum_{n=0}^\infty \frac{n+1}{(n+2)^5} z^n$
   (`h22Extremal`, `thm_3_1_sharp`).
2. **Schur convolution property, algebra structure, and disk-algebra inclusion (Proposition 3.1)**:
   `isSchurWeight_h22Weight`, pointwise product `h22Mul` (`pro_3_1_algebra`), and uniform
   convergence of partial sums on $\overline{\mathbb{D}}$ (`pro_3_1_continuousOn_closedBall`).
3. **Submultiplicative norm inequality (Theorem 3.2)**:
   $\|fg\|_{\mathcal{H}^2_2} \le 2\sqrt{2}\sqrt{\zeta(4) - \zeta(5)}\,\|f\|_{\mathcal{H}^2_2}
   \|g\|_{\mathcal{H}^2_2}$ (`thm_3_2_norm_mul_le`).
4. **Characterization and norm bounds of multiplication operators (Theorem 3.3)**:
   `h22MulOp`, `thm_3_3_bounded_iff`, `thm_3_3_norm_bounds`, and the counterexample
   `erratum_thm_3_3_lower_bound` showing that $\|1\|_{\mathcal{H}^2_2} = \sqrt{32} > 1 = \|M_1\|$.

## Main declarations

* `Papers.arxiv_2311_15192.thm_3_1_supNorm_le`, `Papers.arxiv_2311_15192.h22Extremal`,
  `Papers.arxiv_2311_15192.norm_h22Extremal_sq`,
  `Papers.arxiv_2311_15192.h22SupNorm_h22Extremal`, `Papers.arxiv_2311_15192.thm_3_1_sharp`.
* `Papers.arxiv_2311_15192.isSchurWeight_h22Weight`, `Papers.arxiv_2311_15192.h22Mul`,
  `Papers.arxiv_2311_15192.pro_3_1_algebra`,
  `Papers.arxiv_2311_15192.pro_3_1_continuousOn_closedBall`.
* `Papers.arxiv_2311_15192.thm_3_2_norm_mul_le`.
* `Papers.arxiv_2311_15192.h22MulOp`, `Papers.arxiv_2311_15192.thm_3_3_bounded_iff`,
  `Papers.arxiv_2311_15192.thm_3_3_norm_bounds`,
  `Papers.arxiv_2311_15192.erratum_thm_3_3_lower_bound`.

## Source correspondence

* `main.tex` (Section 3, lines 183–267):
  - Theorem `\label{thm-3.1}` (lines 193–208): `thm_3_1_supNorm_le`, `h22Extremal`,
    `thm_3_1_sharp`.
  - Proposition `\label{pro-3.1}` (lines 210–226): `h22Mul`, `pro_3_1_algebra`,
    `pro_3_1_continuousOn_closedBall`.
  - Theorem `\label{thm-3.2}` (lines 238–247): `thm_3_2_norm_mul_le`.
  - Theorem `\label{thm-3.3}` (lines 248–267): `h22MulOp`, `thm_3_3_bounded_iff`,
    `thm_3_3_norm_bounds`.

## Formalization Notes

* Theorem `\label{thm-3.3}` (`lines 251, 255, 264` of `arXiv:2311.15192`): the source asserts
  $\max\{\|f\|_\infty, \|f\|_{\mathcal{H}^2_2}\} \le \|M_f\|$ from $\|M_f 1\|_{\mathcal{H}^2_2} =
  \|f\|_{\mathcal{H}^2_2}$. Since $\|1\|_{\mathcal{H}^2_2} = \sqrt{32} > 1$, for $f(z) = 1$ we have
  $\|M_1\| = 1 < \sqrt{32} = \|1\|_{\mathcal{H}^2_2}$ (`erratum_thm_3_3_lower_bound`); the sharp
  lower bound is $\max\{\|f\|_\infty, \|f\|_{\mathcal{H}^2_2}/\sqrt{32}\} \le \|M_f\|$
  (`thm_3_3_norm_bounds`).
-/

@[expose] public section

noncomputable section

open Complex Filter Metric Set Topology
open scoped ComplexConjugate InnerProductSpace

namespace Papers.arxiv_2311_15192

/-! ### 1. Sharp Supremum Bound (Theorem 3.1) -/

section SharpSupremumBound

/-- Uniform supremum inequality
$\|f\|_\infty \le \sqrt{\zeta(4) - \zeta(5)}\,\|f\|_{\mathcal{H}^2_2}$ on `H22Space`. -/
theorem thm_3_1_supNorm_le (f : H22Space) :
    h22SupNorm f ≤ Real.sqrt h22ZetaDiff * ‖f‖ := by
  rw [h22SupNorm_le_iff]
  intro z _
  simpa [tsum_inv_h22Weight_eq] using
    WeightedHardySpace.norm_apply_le_sqrt_tsum_inv summable_inv_h22Weight f z

/-- Extremal function $f_0(z) = \sum_{n=0}^\infty \frac{n+1}{(n+2)^5} z^n$ in `H22Space`
witnessing sharpness of the constant $\sqrt{\zeta(4) - \zeta(5)}$. -/
def h22Extremal : H22Space :=
  WeightedHardySpace.sharpSupWitness h22Weight summable_inv_h22Weight

/-- Definitional expansion of `h22Extremal`. -/
theorem h22Extremal_def :
    h22Extremal = WeightedHardySpace.sharpSupWitness h22Weight summable_inv_h22Weight := rfl

/-- Pointwise evaluation of `h22Extremal` on `Metric.ball (0 : ℂ) 1`. -/
@[simp, grind =] theorem h22Extremal_apply_of_mem {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    h22Extremal z = h22KernelSeries z := by
  rw [h22Extremal_def, WeightedHardySpace.sharpSupWitness_apply_of_mem hz,
    h22KernelSeries_def]

/-- `h22Extremal` is nonzero. -/
theorem h22Extremal_ne_zero : h22Extremal ≠ 0 :=
  WeightedHardySpace.sharpSupWitness_ne_zero summable_inv_h22Weight

/-- Squared norm of `h22Extremal`, equal to $\zeta(4) - \zeta(5)$. -/
theorem norm_h22Extremal_sq : ‖h22Extremal‖ ^ 2 = h22ZetaDiff := by
  rw [h22Extremal_def, WeightedHardySpace.norm_sharpSupWitness_sq, tsum_inv_h22Weight_eq]

/-- Norm of `h22Extremal`, equal to $\sqrt{\zeta(4) - \zeta(5)}$. -/
theorem norm_h22Extremal : ‖h22Extremal‖ = Real.sqrt h22ZetaDiff := by
  rw [← Real.sqrt_sq (norm_nonneg _), norm_h22Extremal_sq]

/-- Exact supremum norm `h22SupNorm h22Extremal = ζ(4) - ζ(5)`. -/
theorem h22SupNorm_h22Extremal : h22SupNorm h22Extremal = h22ZetaDiff := by
  refine le_antisymm ?_ ?_
  · calc
      h22SupNorm h22Extremal ≤ Real.sqrt h22ZetaDiff * ‖h22Extremal‖ :=
        thm_3_1_supNorm_le h22Extremal
      _ = Real.sqrt h22ZetaDiff * Real.sqrt h22ZetaDiff := by rw [norm_h22Extremal]
      _ = h22ZetaDiff := Real.mul_self_sqrt h22ZetaDiff_pos.le
  · have htend := WeightedHardySpace.tendsto_sharpSupWitness_one summable_inv_h22Weight
    rw [tsum_inv_h22Weight_eq, ← h22Extremal_def, norm_h22Extremal,
      Real.mul_self_sqrt h22ZetaDiff_pos.le] at htend
    refine le_of_tendsto htend ?_
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
    exact norm_apply_le_h22SupNorm h22Extremal (r : ℂ)

/-- Sharpness of $\sqrt{\zeta(4) - \zeta(5)}$ in the uniform bound on `H22Space`. -/
theorem thm_3_1_sharp :
    h22SupNorm h22Extremal = Real.sqrt h22ZetaDiff * ‖h22Extremal‖ ∧
      ∀ C : ℝ, C < Real.sqrt h22ZetaDiff → ∃ f : H22Space, C * ‖f‖ < h22SupNorm f := by
  refine ⟨?_, fun C hC ↦ ⟨h22Extremal, ?_⟩⟩
  · rw [h22SupNorm_h22Extremal, norm_h22Extremal, Real.mul_self_sqrt h22ZetaDiff_pos.le]
  · have hnorm_pos : 0 < ‖h22Extremal‖ := norm_pos_iff.mpr h22Extremal_ne_zero
    calc
      C * ‖h22Extremal‖ < Real.sqrt h22ZetaDiff * ‖h22Extremal‖ :=
        mul_lt_mul_of_pos_right hC hnorm_pos
      _ = h22SupNorm h22Extremal := by
        rw [h22SupNorm_h22Extremal, norm_h22Extremal, Real.mul_self_sqrt h22ZetaDiff_pos.le]

end SharpSupremumBound

/-! ### 2. Schur Property, Algebra Structure, and Multiplication Operators (Proposition 3.1,
Theorems 3.2 and 3.3) -/

section SchurAndMultiplication

private lemma inv_h22Weight_le_inv_add_two_pow_four (n : ℕ) :
    (h22Weight n)⁻¹ ≤ ((n : ℝ) + 2)⁻¹ ^ 4 := by
  rw [h22Weight_def, inv_div]
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hn2 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
  have hle : ((n : ℝ) + 1) / ((n : ℝ) + 2) ≤ 1 := (div_le_one hn2).mpr (by linarith)
  calc
    ((n : ℝ) + 1) / ((n : ℝ) + 2) ^ 5
        = (((n : ℝ) + 1) / ((n : ℝ) + 2)) * ((n : ℝ) + 2)⁻¹ ^ 4 := by
          field_simp [hn2.ne']
    _ ≤ 1 * ((n : ℝ) + 2)⁻¹ ^ 4 := mul_le_mul_of_nonneg_right hle (by positivity)
    _ = ((n : ℝ) + 2)⁻¹ ^ 4 := one_mul _

private lemma add_pow_four_le_eight_mul (a b : ℝ) :
    (a + b) ^ 4 ≤ 8 * (a ^ 4 + b ^ 4) := by
  have hdiff : 8 * (a ^ 4 + b ^ 4) - (a + b) ^ 4 =
      (a - b) ^ 4 + 6 * (a ^ 2 - b ^ 2) ^ 2 := by ring
  nlinarith [sq_nonneg ((a - b) ^ 2), sq_nonneg (a ^ 2 - b ^ 2)]

private lemma interior_schur_term_le (m j : ℕ) (hj : j ≤ m) :
    h22Weight (m + 4) / (h22Weight (j + 2) * h22Weight (m + 2 - j)) ≤
      (48 : ℝ) / 5 * (((j : ℝ) + 4)⁻¹ ^ 4 + (((m - j : ℕ) : ℝ) + 4)⁻¹ ^ 4) := by
  set a : ℝ := (j : ℝ) + 4
  set b : ℝ := ((m - j : ℕ) : ℝ) + 4
  have ha : 0 < a := by dsimp [a]; positivity
  have hb : 0 < b := by dsimp [b]; positivity
  have hab_eq : a + b = (m : ℝ) + 8 := by
    dsimp [a, b]; rw [Nat.cast_sub hj]; ring
  have hm6_le : (m : ℝ) + 6 ≤ a + b := by linarith
  have hratio : ((m + 4 : ℕ) : ℝ) + 2 ≤ (6 : ℝ) / 5 * (((m + 4 : ℕ) : ℝ) + 1) := by
    push_cast; linarith [Nat.cast_nonneg (α := ℝ) m]
  have hwn_le : h22Weight (m + 4) ≤ (6 : ℝ) / 5 * (a + b) ^ 4 := by
    rw [h22Weight_def, div_le_iff₀ (by positivity)]
    have hpow4 : (((m + 4 : ℕ) : ℝ) + 2) ^ 4 ≤ (a + b) ^ 4 := by
      refine pow_le_pow_left₀ (by positivity) ?_ 4
      push_cast; linarith
    calc
      (((m + 4 : ℕ) : ℝ) + 2) ^ 5
          = (((m + 4 : ℕ) : ℝ) + 2) * (((m + 4 : ℕ) : ℝ) + 2) ^ 4 := by ring
      _ ≤ ((6 : ℝ) / 5 * (((m + 4 : ℕ) : ℝ) + 1)) * (a + b) ^ 4 :=
          mul_le_mul hratio hpow4 (by positivity) (by positivity)
      _ = (6 : ℝ) / 5 * (a + b) ^ 4 * (((m + 4 : ℕ) : ℝ) + 1) := by ring
  have hwj : (h22Weight (j + 2))⁻¹ ≤ a⁻¹ ^ 4 := by
    have h := inv_h22Weight_le_inv_add_two_pow_four (j + 2)
    have ha_eq : ((j + 2 : ℕ) : ℝ) + 2 = a := by dsimp [a]; push_cast; ring
    rwa [ha_eq] at h
  have hwmj : (h22Weight (m + 2 - j))⁻¹ ≤ b⁻¹ ^ 4 := by
    have hsub : m + 2 - j = (m - j) + 2 := by omega
    rw [hsub]
    have h := inv_h22Weight_le_inv_add_two_pow_four ((m - j) + 2)
    have hb_eq : (((m - j) + 2 : ℕ) : ℝ) + 2 = b := by dsimp [b]; push_cast; ring
    rwa [hb_eq] at h
  calc
    h22Weight (m + 4) / (h22Weight (j + 2) * h22Weight (m + 2 - j))
        = h22Weight (m + 4) * ((h22Weight (j + 2))⁻¹ * (h22Weight (m + 2 - j))⁻¹) := by
          rw [div_eq_mul_inv, mul_inv]
    _ ≤ ((6 : ℝ) / 5 * (a + b) ^ 4) * (a⁻¹ ^ 4 * b⁻¹ ^ 4) :=
          mul_le_mul hwn_le
            (mul_le_mul hwj hwmj (inv_nonneg.mpr (h22Weight_nonneg _)) (by positivity))
            (mul_nonneg (inv_nonneg.mpr (h22Weight_nonneg _)) (inv_nonneg.mpr (h22Weight_nonneg _)))
            (mul_nonneg (by norm_num) (by positivity))
    _ ≤ ((6 : ℝ) / 5 * (8 * (a ^ 4 + b ^ 4))) * (a⁻¹ ^ 4 * b⁻¹ ^ 4) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (add_pow_four_le_eight_mul a b) (by norm_num))
            (by positivity)
    _ = (48 : ℝ) / 5 * (a⁻¹ ^ 4 + b⁻¹ ^ 4) := by field_simp [ha.ne', hb.ne']; ring

private lemma sum_range_inv_add_four_pow_four_le (N : ℕ) :
    ∑ j ∈ Finset.range N, ((j : ℝ) + 4)⁻¹ ^ 4 ≤ (7 : ℝ) / 768 := by
  cases N with
  | zero => norm_num
  | succ M =>
    rw [Finset.sum_range_succ']
    simp only [Nat.cast_zero, zero_add]
    let g : ℕ → ℝ := fun r ↦ ((r : ℝ) + 4)⁻¹ ^ 3
    have hterm : ∀ r ∈ Finset.range M,
        (((r + 1 : ℕ) : ℝ) + 4)⁻¹ ^ 4 ≤ (1 : ℝ) / 3 * (g r - g (r + 1)) := fun r _ ↦ by
      dsimp only [g]; push_cast
      set u : ℝ := (r : ℝ) + 4
      have hu : 0 < u := by dsimp [u]; positivity
      have hu1 : 0 < u + 1 := by linarith
      rw [show (r : ℝ) + 1 + 4 = u + 1 by dsimp [u]; ring, ← sub_nonneg,
        show (1 : ℝ) / 3 * (u⁻¹ ^ 3 - (u + 1)⁻¹ ^ 3) - (u + 1)⁻¹ ^ 4 =
          (6 * u ^ 2 + 4 * u + 1) / (3 * u ^ 3 * (u + 1) ^ 4) by
          field_simp [hu.ne', hu1.ne']; ring]
      positivity
    have htele : ∑ r ∈ Finset.range M, (1 : ℝ) / 3 * (g r - g (r + 1)) =
        (1 : ℝ) / 3 * (g 0 - g M) := by
      rw [← Finset.mul_sum, Finset.sum_range_sub' g M]
    have hg0 : g 0 = 1 / 64 := by dsimp [g]; norm_num
    have hgM : 0 ≤ g M := by dsimp [g]; positivity
    have hsum_le := (Finset.sum_le_sum hterm).trans_eq htele
    linarith [show ((4 : ℝ))⁻¹ ^ 4 = 1 / 256 by norm_num]

private lemma edge_one_schur_term_le (m : ℕ) :
    h22Weight (m + 4) / (h22Weight 1 * h22Weight (m + 3)) ≤ (64 : ℝ) / 3125 := by
  have hw1 : h22Weight 1 = 243 / 2 := by rw [h22Weight_def]; norm_num
  rw [hw1, h22Weight_def, h22Weight_def]
  set x : ℝ := (m : ℝ) + 5
  have hx : (5 : ℝ) ≤ x := by dsimp [x]; linarith [Nat.cast_nonneg (α := ℝ) m]
  have hx_pos : 0 < x := by linarith
  have h1 : ((m + 4 : ℕ) : ℝ) + 2 = x + 1 := by dsimp [x]; push_cast; ring
  have h2 : ((m + 4 : ℕ) : ℝ) + 1 = x := by dsimp [x]; push_cast; ring
  have h3 : ((m + 3 : ℕ) : ℝ) + 2 = x := by dsimp [x]; push_cast; ring
  have h4 : ((m + 3 : ℕ) : ℝ) + 1 = x - 1 := by dsimp [x]; push_cast; ring
  rw [h1, h2, h3, h4]
  have hx1_pos : 0 < x - 1 := by linarith
  have hdiv_eq : (x + 1) ^ 5 / x / (243 / 2 * (x ^ 5 / (x - 1))) =
      (2 / 243) * ((x + 1) / x) ^ 5 * ((x - 1) / x) := by
    field_simp [hx_pos.ne', hx1_pos.ne']
  rw [hdiv_eq]
  have hrat1 : (x + 1) / x ≤ 6 / 5 := by rw [div_le_iff₀ hx_pos]; linarith
  have hrat2 : (x - 1) / x ≤ 1 := (div_le_one hx_pos).mpr (by linarith)
  have hpow5 : ((x + 1) / x) ^ 5 ≤ (6 / 5 : ℝ) ^ 5 :=
    pow_le_pow_left₀ (by positivity) hrat1 5
  calc
    (2 / 243 : ℝ) * ((x + 1) / x) ^ 5 * ((x - 1) / x)
        ≤ (2 / 243 : ℝ) * (6 / 5 : ℝ) ^ 5 * 1 :=
          mul_le_mul (mul_le_mul_of_nonneg_left hpow5 (by norm_num)) hrat2
            (by positivity) (by positivity)
    _ = 64 / 3125 := by norm_num

private lemma schur_row_sum_h22Weight_le (n : ℕ) :
    (∑ k ∈ Finset.range (n + 1), h22Weight n / (h22Weight k * h22Weight (n - k))) ≤
      (307 : ℝ) / 972 := by
  have hw0 : h22Weight 0 = 32 := h22Weight_zero
  have hw1 : h22Weight 1 = 243 / 2 := by rw [h22Weight_def]; norm_num
  have hw2 : h22Weight 2 = 1024 / 3 := by rw [h22Weight_def]; norm_num
  have hw3 : h22Weight 3 = 3125 / 4 := by rw [h22Weight_def]; norm_num
  rcases n with _ | _ | _ | _ | m
  · simp [hw0]; norm_num
  · simp [Finset.sum_range_succ, hw0, hw1]; norm_num
  · simp [Finset.sum_range_succ, hw0, hw1, hw2]; norm_num
  · simp [Finset.sum_range_succ, hw0, hw1, hw2, hw3]; norm_num
  · have hsplit1 :
        (∑ k ∈ Finset.range (m + 5),
          h22Weight (m + 4) / (h22Weight k * h22Weight (m + 4 - k))) =
        (1 : ℝ) / 16 + 2 * (h22Weight (m + 4) / (h22Weight 1 * h22Weight (m + 3))) +
          ∑ j ∈ Finset.range (m + 1),
            h22Weight (m + 4) / (h22Weight (j + 2) * h22Weight (m + 2 - j)) := by
      rw [Finset.sum_range_succ, Nat.sub_self, mul_comm (h22Weight (m + 4)) (h22Weight 0),
        div_mul_cancel_right₀ (h22Weight_pos (m + 4)).ne',
        Finset.sum_range_succ, show m + 4 - (m + 3) = 1 by omega,
        mul_comm (h22Weight (m + 3)) (h22Weight 1),
        Finset.sum_range_succ', Nat.sub_zero,
        div_mul_cancel_right₀ (h22Weight_pos (m + 4)).ne',
        Finset.sum_range_succ', show m + 4 - (0 + 1) = m + 3 by omega, hw0]
      have hshift :
          (∑ x ∈ Finset.range (m + 1),
            h22Weight (m + 4) / (h22Weight (x + 1 + 1) * h22Weight (m + 4 - (x + 1 + 1)))) =
          ∑ j ∈ Finset.range (m + 1),
            h22Weight (m + 4) / (h22Weight (j + 2) * h22Weight (m + 2 - j)) :=
        Finset.sum_congr rfl fun x _ ↦ by
          rw [show x + 1 + 1 = x + 2 by omega, show m + 4 - (x + 1 + 1) = m + 2 - x by omega]
      rw [hshift]; ring
    have hrefl :
        (∑ j ∈ Finset.range (m + 1), (((m - j : ℕ) : ℝ) + 4)⁻¹ ^ 4) =
          ∑ j ∈ Finset.range (m + 1), ((j : ℝ) + 4)⁻¹ ^ 4 := by
      have hr := Finset.sum_range_reflect (fun r : ℕ ↦ ((r : ℝ) + 4)⁻¹ ^ 4) (m + 1)
      simpa only [Nat.add_sub_cancel_right] using hr
    have hint_sum :
        (∑ j ∈ Finset.range (m + 1),
          h22Weight (m + 4) / (h22Weight (j + 2) * h22Weight (m + 2 - j))) ≤
        (96 : ℝ) / 5 * ∑ j ∈ Finset.range (m + 1), ((j : ℝ) + 4)⁻¹ ^ 4 := by
      calc
        (∑ j ∈ Finset.range (m + 1),
            h22Weight (m + 4) / (h22Weight (j + 2) * h22Weight (m + 2 - j)))
            ≤ ∑ j ∈ Finset.range (m + 1),
                (48 : ℝ) / 5 * (((j : ℝ) + 4)⁻¹ ^ 4 + (((m - j : ℕ) : ℝ) + 4)⁻¹ ^ 4) :=
              Finset.sum_le_sum fun j hj ↦
                interior_schur_term_le m j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
        _ = (48 : ℝ) / 5 * (∑ j ∈ Finset.range (m + 1), ((j : ℝ) + 4)⁻¹ ^ 4) +
              (48 : ℝ) / 5 * ∑ j ∈ Finset.range (m + 1), (((m - j : ℕ) : ℝ) + 4)⁻¹ ^ 4 := by
            rw [← Finset.mul_sum, Finset.sum_add_distrib, mul_add]
        _ = (96 : ℝ) / 5 * ∑ j ∈ Finset.range (m + 1), ((j : ℝ) + 4)⁻¹ ^ 4 := by
            rw [hrefl]; ring
    rw [hsplit1]
    have h1 := edge_one_schur_term_le m
    have h2 := hint_sum.trans
      (mul_le_mul_of_nonneg_left (sum_range_inv_add_four_pow_four_le (m + 1)) (by norm_num))
    linarith

/-- `h22Weight` satisfies the Schur convolution condition with constant `8 * h22ZetaDiff`. -/
theorem isSchurWeight_h22Weight : Complex.IsSchurWeight h22Weight (8 * h22ZetaDiff) := by
  refine ⟨h22Weight_pos, by positivity [h22ZetaDiff_pos], fun n ↦ ?_⟩
  exact (schur_row_sum_h22Weight_le n).trans (by linarith [h22ZetaDiff_gt])

/-- Pointwise multiplication on `H22Space`. -/
def h22Mul (f g : H22Space) : H22Space :=
  WeightedHardySpace.mul isSchurWeight_h22Weight f g

/-- Pointwise evaluation of `h22Mul f g`. -/
@[simp, grind =] theorem h22Mul_apply (f g : H22Space) (z : ℂ) :
    h22Mul f g z = f z * g z :=
  WeightedHardySpace.mul_apply isSchurWeight_h22Weight f g z

/-- `H22Space` is closed under pointwise multiplication on `Metric.ball (0 : ℂ) 1` and forms a
commutative unital associative algebra with unit `h22Monomial 0`. -/
theorem pro_3_1_algebra :
    (∀ f g : H22Space, ∃ h : H22Space, ∀ z ∈ ball (0 : ℂ) 1, h z = f z * g z) ∧
      (∀ f g : H22Space, h22Mul f g = h22Mul g f) ∧
      (∀ f g h : H22Space, h22Mul (h22Mul f g) h = h22Mul f (h22Mul g h)) ∧
      (∀ f : H22Space, h22Mul f (h22Monomial 0) = f) ∧
      (∀ f g h : H22Space, h22Mul f (g + h) = h22Mul f g + h22Mul f h) :=
  ⟨fun f g ↦ ⟨h22Mul f g, fun z _ ↦ h22Mul_apply f g z⟩,
    fun f g ↦ WeightedHardySpace.mul_comm isSchurWeight_h22Weight f g,
    fun f g h ↦ WeightedHardySpace.mul_assoc isSchurWeight_h22Weight f g h,
    fun f ↦ WeightedHardySpace.mul_monomial_zero isSchurWeight_h22Weight f,
    fun f g h ↦ WeightedHardySpace.mul_add isSchurWeight_h22Weight f g h⟩

/-- Every `f : H22Space` has uniformly convergent Taylor partial sums on the closed unit disc
`Metric.closedBall (0 : ℂ) 1`, so its Taylor series defines a continuous function on
`Metric.closedBall (0 : ℂ) 1` (embedding `H22Space` into the disk algebra $A(\mathbb{D})$). -/
theorem pro_3_1_continuousOn_closedBall (f : H22Space) :
    TendstoUniformlyOn (fun N : ℕ ↦ fun z : ℂ ↦ ∑ n ∈ Finset.range N, f.coeff n * z ^ n)
      (fun z : ℂ ↦ ∑' n : ℕ, f.coeff n * z ^ n) atTop (closedBall (0 : ℂ) 1) ∧
    ContinuousOn (fun z : ℂ ↦ ∑' n : ℕ, f.coeff n * z ^ n) (closedBall (0 : ℂ) 1) :=
  ⟨WeightedHardySpace.tendstoUniformlyOn_partialSum_closedBall summable_inv_h22Weight f,
    WeightedHardySpace.continuousOn_taylorSeries_closedBall summable_inv_h22Weight f⟩

/-- Submultiplicative norm inequality
$\|fg\|_{\mathcal{H}^2_2} \le 2\sqrt{2}\sqrt{\zeta(4) - \zeta(5)}\,\|f\|_{\mathcal{H}^2_2}
\|g\|_{\mathcal{H}^2_2}$ on `H22Space`. -/
theorem thm_3_2_norm_mul_le (f g : H22Space) :
    ‖h22Mul f g‖ ≤ 2 * Real.sqrt 2 * Real.sqrt h22ZetaDiff * ‖f‖ * ‖g‖ := by
  have hsqrt : Real.sqrt (8 * h22ZetaDiff) = 2 * Real.sqrt 2 * Real.sqrt h22ZetaDiff := by
    rw [show (8 : ℝ) * h22ZetaDiff = (2 ^ 2 * 2) * h22ZetaDiff by ring,
      Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
      Real.sqrt_sq (by norm_num)]
  rw [h22Mul, ← hsqrt]
  exact WeightedHardySpace.norm_mul_le isSchurWeight_h22Weight f g

/-- Bounded multiplication operator $M_f(g) = f \cdot g$ induced by `f : H22Space`. -/
def h22MulOp (f : H22Space) : H22Space →L[ℂ] H22Space :=
  WeightedHardySpace.mulOp isSchurWeight_h22Weight f

/-- Evaluation of `h22MulOp`. -/
@[simp, grind =] theorem h22MulOp_apply (f g : H22Space) :
    h22MulOp f g = h22Mul f g := rfl

/-- Characterization of bounded multiplication operators on `H22Space`: a holomorphic function
`f : ℂ → ℂ` on `Metric.ball (0 : ℂ) 1` induces a bounded linear multiplication operator on
`H22Space` iff it agrees on `Metric.ball (0 : ℂ) 1` with an element of `H22Space`. -/
theorem thm_3_3_bounded_iff {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1)) :
    (∃ T : H22Space →L[ℂ] H22Space,
        ∀ g : H22Space, ∀ z ∈ ball (0 : ℂ) 1, T g z = f z * g z) ↔
      ∃ F : H22Space, ∀ z ∈ ball (0 : ℂ) 1, F z = f z := by
  change (∃ T : WeightedHardySpace h22Weight →L[ℂ] WeightedHardySpace h22Weight,
      ∀ g : WeightedHardySpace h22Weight, ∀ z ∈ ball (0 : ℂ) 1, T g z = f z * g z) ↔
    ∃ F : WeightedHardySpace h22Weight, ∀ z ∈ ball (0 : ℂ) 1, F z = f z
  exact (WeightedHardySpace.multiplier_tfae isSchurWeight_h22Weight hf).out 2 3

/-- Sharp two-sided operator norm bounds for `h22MulOp f` on `H22Space`:
$\max\{\|f\|_\infty, \|f\|_{\mathcal{H}^2_2}/\sqrt{32}\} \le \|M_f\| \le
2\sqrt{2}\sqrt{\zeta(4) - \zeta(5)}\,\|f\|_{\mathcal{H}^2_2}$. -/
theorem thm_3_3_norm_bounds (f : H22Space) :
    max (h22SupNorm f) ((Real.sqrt 32)⁻¹ * ‖f‖) ≤ ‖h22MulOp f‖ ∧
      ‖h22MulOp f‖ ≤ 2 * Real.sqrt 2 * Real.sqrt h22ZetaDiff * ‖f‖ := by
  refine ⟨max_le ((h22SupNorm_le_iff _ _).mpr fun z hz ↦
      WeightedHardySpace.norm_apply_le_norm_mulOp isSchurWeight_h22Weight f hz) ?_, ?_⟩
  · rw [h22MulOp, ← h22Weight_zero]
    exact WeightedHardySpace.inv_sqrt_mul_norm_le_norm_mulOp isSchurWeight_h22Weight f
  · have hsqrt : Real.sqrt (8 * h22ZetaDiff) = 2 * Real.sqrt 2 * Real.sqrt h22ZetaDiff := by
      rw [show (8 : ℝ) * h22ZetaDiff = (2 ^ 2 * 2) * h22ZetaDiff by ring,
        Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
        Real.sqrt_sq (by norm_num)]
    rw [h22MulOp, ← hsqrt]
    exact WeightedHardySpace.norm_mulOp_le isSchurWeight_h22Weight f

/-- Counterexample to the unscaled lower bound $\|f\|_{\mathcal{H}^2_2} \le \|M_f\|$: for the
constant unit function `h22Monomial 0`, $\|M_1\| = 1 < \sqrt{32} = \|1\|_{\mathcal{H}^2_2}$. -/
theorem erratum_thm_3_3_lower_bound :
    ‖h22MulOp (h22Monomial 0)‖ = 1 ∧ ‖h22Monomial 0‖ = Real.sqrt 32 ∧
      ‖h22MulOp (h22Monomial 0)‖ < ‖h22Monomial 0‖ := by
  have hop : h22MulOp (h22Monomial 0) = 1 :=
    WeightedHardySpace.mulOp_monomial_zero isSchurWeight_h22Weight
  have hnorm_op : ‖h22MulOp (h22Monomial 0)‖ = 1 := by
    rw [hop]; exact ContinuousLinearMap.norm_id
  have hnorm_one : ‖h22Monomial 0‖ = Real.sqrt 32 := by
    rw [norm_h22Monomial, h22Weight_zero]
  refine ⟨hnorm_op, hnorm_one, ?_⟩
  rw [hnorm_op, hnorm_one, ← Real.sqrt_one]
  exact Real.sqrt_lt_sqrt zero_le_one (by norm_num)

end SchurAndMultiplication

end Papers.arxiv_2311_15192
