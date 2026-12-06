module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Javier Chico Vazquez, Andrew J. Horning,
   "The limiting distribution of a random variable transformed by Chebyshev Polynomials",
   arXiv:2310.17039, https://arxiv.org/abs/2310.17039. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2310_17039.TransformedDensity

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.Polynomial
import Papers.arxiv_2310_17039.Preliminaries

/-!
# Chebyshev Mode Expansion and Trigonometric Closed Forms

This module formalizes the normalization constraint on Chebyshev coefficients, the series
exchange for the even-degree branch sum $S_{2m}(z)$, the exact trigonometric closed forms for
modes $l = 0$, $l = 1$, and $l \ge 2$, and their mode-wise limits as $m \to \infty$ from
Section 5 (lines 169–240) of Javier Chico Vázquez and Andrew J. Horning,
*The limiting distribution of a random variable transformed by Chebyshev Polynomials*
(`arXiv:2310.17039`).

## Main declarations

- `Papers.arxiv_2310_17039.chebyshevNormalization_constraint`: the linear constraint
  $1 = 2\mu_0 + \sum_{l=2}^\infty \mu_l \frac{(-1)^l + 1}{1 - l^2}$ arising from
  $\int_{-1}^1 f_X(x)\,dx = 1$ (Eq. (5.1)).
- `Papers.arxiv_2310_17039.chebyshevModeSum`: the $l$-th mode sum $I_{2m,l}(z)$.
- `Papers.arxiv_2310_17039.chebyshevSumEven_eq_tsum_modeSum`: absolute-convergence exchange of
  summation $S_{2m}(z) = \sum_{l=0}^\infty \mu_l I_{2m,l}(z)$ (Eq. (5.3a)).
- `Papers.arxiv_2310_17039.abs_chebyshevModeSum_le_one`: uniform bound $|I_{2m,l}(z)| \le 1$.
- `Papers.arxiv_2310_17039.chebyshevModeSum_zero`,
  `Papers.arxiv_2310_17039.chebyshevModeSum_one`,
  `Papers.arxiv_2310_17039.chebyshevModeSum_odd`,
  `Papers.arxiv_2310_17039.chebyshevModeSum_even_two_term`, and
  `Papers.arxiv_2310_17039.chebyshevModeSum_ge_two`: exact trigonometric closed forms for
  $l = 0$, $l = 1$, odd $l$, and even $l \ge 2$.
- `Papers.arxiv_2310_17039.tendsto_chebyshevModeSum`: limit of $I_{2m,l}(z)$ as $m \to \infty$
  for every mode $l \in \mathbb{N}$.

## Source correspondence

- `main.tex`, Section 5 (lines 169–240), Eqs. (5.1) and (5.3a).
-/

namespace Papers.arxiv_2310_17039

open MeasureTheory Polynomial.Chebyshev Real Set Filter
open scoped Topology

public section

/-- The `l`-th Chebyshev mode contribution `I_{2m, l}(z)` to `S_{2m}(z)` for `k = 2 * m`
(Section 5, lines 193–198 of `arXiv:2310.17039`). -/
@[expose, nolint defsWithUnderscore]
noncomputable def chebyshevModeSum (m l : ℕ) (z : ℝ) : ℝ :=
  (1 / (2 * (m : ℝ))) *
    ∑ j ∈ Finset.Icc (1 : ℕ) m,
      (Real.sin ((Real.pi / (m : ℝ)) * (j : ℝ) - Real.arccos z / (2 * (m : ℝ))) *
          Real.cos ((l : ℝ) * ((Real.pi / (m : ℝ)) * (j : ℝ) - Real.arccos z / (2 * (m : ℝ)))) +
        Real.sin ((Real.pi / (m : ℝ)) * ((j : ℝ) - 1) + Real.arccos z / (2 * (m : ℝ))) *
          Real.cos ((l : ℝ) *
            ((Real.pi / (m : ℝ)) * ((j : ℝ) - 1) + Real.arccos z / (2 * (m : ℝ)))))

lemma chebyshevModeSum_def (m l : ℕ) (z : ℝ) :
    chebyshevModeSum m l z =
      (1 / (2 * (m : ℝ))) *
        ∑ j ∈ Finset.Icc (1 : ℕ) m,
          (Real.sin ((Real.pi / (m : ℝ)) * (j : ℝ) - Real.arccos z / (2 * (m : ℝ))) *
              Real.cos ((l : ℝ) * ((Real.pi / (m : ℝ)) * (j : ℝ) - Real.arccos z / (2 * (m : ℝ)))) +
            Real.sin ((Real.pi / (m : ℝ)) * ((j : ℝ) - 1) + Real.arccos z / (2 * (m : ℝ))) *
              Real.cos ((l : ℝ) *
                ((Real.pi / (m : ℝ)) * ((j : ℝ) - 1) + Real.arccos z / (2 * (m : ℝ))))) :=
  rfl

/-- Normalization constraint on the Chebyshev expansion coefficients `μ_l` of a density `f_X`
with `∫_{-1}^1 f_X(x) dx = 1` (Eq. (5.1), lines 174–181). -/
theorem chebyshevNormalization_constraint {fX : ℝ → ℝ} {μ : ℕ → ℝ}
    (hsum : Summable μ)
    (hf_series : ∀ x ∈ Icc (-1 : ℝ) 1, fX x = ∑' l : ℕ, μ l * (T ℝ l).eval x)
    (hf_int : ∫ x in (-1 : ℝ)..1, fX x = 1) :
    2 * μ 0 +
      ∑' l : ℕ, μ (l + 2) * (((-1 : ℝ) ^ (l + 2) + 1) / (1 - ((l + 2 : ℕ) : ℝ) ^ 2)) = 1 := by
  have hdom : ∀ l : ℕ, ∀ᵐ x ∂volume, x ∈ uIoc (-1 : ℝ) 1 →
      ‖μ l * (T ℝ l).eval x‖ ≤ ‖μ l‖ := by
    intro l
    refine Filter.Eventually.of_forall fun x hx ↦ ?_
    rw [uIoc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hx
    have hxIcc : x ∈ Icc (-1 : ℝ) 1 := ⟨hx.1.le, hx.2⟩
    rw [norm_mul, Real.norm_eq_abs, chebyshevT_eq_cos_arccos l hxIcc]
    exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)
  have hhasSum : HasSum (fun l : ℕ ↦ ∫ x in (-1 : ℝ)..1, μ l * (T ℝ l).eval x)
      (∫ x in (-1 : ℝ)..1, fX x) := by
    refine intervalIntegral.hasSum_integral_of_dominated_convergence
      (fun l _ ↦ ‖μ l‖)
      (fun l ↦ (continuous_const.mul (T ℝ l).continuous).aestronglyMeasurable)
      hdom (Filter.Eventually.of_forall fun _ _ ↦ hsum.norm) intervalIntegrable_const ?_
    refine Filter.Eventually.of_forall fun x hx ↦ ?_
    rw [uIoc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hx
    have hxIcc : x ∈ Icc (-1 : ℝ) 1 := ⟨hx.1.le, hx.2⟩
    rw [hf_series x hxIcc]
    have hsumm_x : Summable (fun l : ℕ ↦ μ l * (T ℝ l).eval x) := by
      refine Summable.of_norm_bounded (g := fun l ↦ ‖μ l‖) hsum.norm fun l ↦ ?_
      rw [norm_mul, Real.norm_eq_abs, chebyshevT_eq_cos_arccos l hxIcc]
      exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)
    exact hsumm_x.hasSum
  have htsum_eq : ∑' l : ℕ, μ l * (∫ x in (-1 : ℝ)..1, (T ℝ l).eval x) = 1 := by
    have h1 : (fun l : ℕ ↦ μ l * (∫ x in (-1 : ℝ)..1, (T ℝ l).eval x)) =
        fun l : ℕ ↦ ∫ x in (-1 : ℝ)..1, μ l * (T ℝ l).eval x := by
      ext l; exact (intervalIntegral.integral_const_mul _ _).symm
    rw [h1, hhasSum.tsum_eq, hf_int]
  have hsumm_term : Summable (fun l : ℕ ↦ μ l * (∫ x in (-1 : ℝ)..1, (T ℝ l).eval x)) := by
    have h1 : (fun l : ℕ ↦ μ l * (∫ x in (-1 : ℝ)..1, (T ℝ l).eval x)) =
        fun l : ℕ ↦ ∫ x in (-1 : ℝ)..1, μ l * (T ℝ l).eval x := by
      ext l; exact (intervalIntegral.integral_const_mul _ _).symm
    rw [h1]
    exact hhasSum.summable
  rw [← hsumm_term.sum_add_tsum_nat_add 2] at htsum_eq
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
    integral_chebyshevT_Icc, Nat.cast_zero, ne_eq, zero_ne_one, not_false_eq_true, ↓reduceIte,
    pow_zero, one_add_one_eq_two, zero_pow, two_ne_zero, sub_zero, div_one,
    mul_zero, add_zero] at htsum_eq
  have htail : (∑' l : ℕ, μ (l + 2) *
      (if l + 2 = 1 then 0 else ((-1 : ℝ) ^ (l + 2) + 1) / (1 - ((l + 2 : ℕ) : ℝ) ^ 2))) =
      ∑' l : ℕ, μ (l + 2) * (((-1 : ℝ) ^ (l + 2) + 1) / (1 - ((l + 2 : ℕ) : ℝ) ^ 2)) := by
    refine tsum_congr fun l ↦ ?_
    have hne : l + 2 ≠ 1 := by omega
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hne)]
  rw [htail] at htsum_eq
  linarith

/-- Uniform bound `|chebyshevModeSum m l z| ≤ 1` for all `1 ≤ m`, `l : ℕ`, and `z : ℝ`. -/
theorem abs_chebyshevModeSum_le_one {m : ℕ} (hm : 1 ≤ m) (l : ℕ) (z : ℝ) :
    |chebyshevModeSum m l z| ≤ 1 := by
  have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  rw [chebyshevModeSum_def, abs_mul, abs_of_pos (by positivity : 0 < 1 / (2 * (m : ℝ)))]
  set term : ℕ → ℝ := fun j ↦
    Real.sin ((Real.pi / (m : ℝ)) * (j : ℝ) - Real.arccos z / (2 * (m : ℝ))) *
        Real.cos ((l : ℝ) * ((Real.pi / (m : ℝ)) * (j : ℝ) - Real.arccos z / (2 * (m : ℝ)))) +
      Real.sin ((Real.pi / (m : ℝ)) * ((j : ℝ) - 1) + Real.arccos z / (2 * (m : ℝ))) *
        Real.cos ((l : ℝ) *
          ((Real.pi / (m : ℝ)) * ((j : ℝ) - 1) + Real.arccos z / (2 * (m : ℝ))))
  have hsum_le : |∑ j ∈ Finset.Icc (1 : ℕ) m, term j| ≤ 2 * (m : ℝ) := by
    calc
      _ ≤ ∑ j ∈ Finset.Icc (1 : ℕ) m, |term j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j ∈ Finset.Icc (1 : ℕ) m, (2 : ℝ) := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          dsimp only [term]
          have hsc : ∀ a b : ℝ, |Real.sin a * Real.cos b| ≤ 1 := fun a b ↦ by
            rw [abs_mul]
            simpa using mul_le_mul (Real.abs_sin_le_one a) (Real.abs_cos_le_one b)
              (abs_nonneg _) zero_le_one
          linarith [abs_add_le
            (Real.sin ((Real.pi / (m : ℝ)) * (j : ℝ) - Real.arccos z / (2 * (m : ℝ))) *
              Real.cos ((l : ℝ) * ((Real.pi / (m : ℝ)) * (j : ℝ) - Real.arccos z / (2 * (m : ℝ)))))
            (Real.sin ((Real.pi / (m : ℝ)) * ((j : ℝ) - 1) + Real.arccos z / (2 * (m : ℝ))) *
              Real.cos ((l : ℝ) *
                ((Real.pi / (m : ℝ)) * ((j : ℝ) - 1) + Real.arccos z / (2 * (m : ℝ))))),
            hsc ((Real.pi / (m : ℝ)) * (j : ℝ) - Real.arccos z / (2 * (m : ℝ)))
              ((l : ℝ) * ((Real.pi / (m : ℝ)) * (j : ℝ) - Real.arccos z / (2 * (m : ℝ)))),
            hsc ((Real.pi / (m : ℝ)) * ((j : ℝ) - 1) + Real.arccos z / (2 * (m : ℝ)))
              ((l : ℝ) *
                ((Real.pi / (m : ℝ)) * ((j : ℝ) - 1) + Real.arccos z / (2 * (m : ℝ))))]
      _ = 2 * (m : ℝ) := by
          simp only [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
          ring
  calc
    1 / (2 * (m : ℝ)) * |_| ≤ 1 / (2 * (m : ℝ)) * (2 * (m : ℝ)) :=
      mul_le_mul_of_nonneg_left hsum_le (by positivity)
    _ = 1 := one_div_mul_cancel (by positivity)

/-- Series representation of `S_{2m}(z)` obtained by exchanging summation over `j` and `l`
(Section 5, lines 192–198 and corrected Eq. (5.3a)). -/
theorem chebyshevSumEven_eq_tsum_modeSum {fX : ℝ → ℝ} {μ : ℕ → ℝ}
    (hsum : Summable μ)
    (hf_series : ∀ x ∈ Icc (-1 : ℝ) 1, fX x = ∑' l : ℕ, μ l * (T ℝ l).eval x)
    {m : ℕ} (hm : 1 ≤ m) {z : ℝ} (hz : z ∈ Ioo (-1 : ℝ) 1) :
    chebyshevSumEven fX m z = ∑' l : ℕ, μ l * chebyshevModeSum m l z := by
  have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hβ0 : 0 < Real.arccos z := Real.arccos_pos.mpr hz.2
  have hβpi : Real.arccos z < Real.pi := Real.arccos_lt_pi.mpr hz.1
  have hterm : ∀ j ∈ Finset.Icc (1 : ℕ) m,
      scaledArccosDensity fX (2 * m) (2 * Real.pi * (j : ℝ) - Real.arccos z) +
        scaledArccosDensity fX (2 * m) (2 * Real.pi * ((j : ℝ) - 1) + Real.arccos z) =
        ∑' l : ℕ, μ l * ((1 / (2 * (m : ℝ))) *
          (Real.sin ((Real.pi / (m : ℝ)) * (j : ℝ) - Real.arccos z / (2 * (m : ℝ))) *
              Real.cos ((l : ℝ) * ((Real.pi / (m : ℝ)) * (j : ℝ) - Real.arccos z / (2 * (m : ℝ)))) +
            Real.sin ((Real.pi / (m : ℝ)) * ((j : ℝ) - 1) + Real.arccos z / (2 * (m : ℝ))) *
              Real.cos ((l : ℝ) *
                ((Real.pi / (m : ℝ)) * ((j : ℝ) - 1) + Real.arccos z / (2 * (m : ℝ)))))) := by
    intro j hj
    obtain ⟨hj1, hjm⟩ := Finset.mem_Icc.mp hj
    have hj_ge1 : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj1
    have hj_lem : (j : ℝ) ≤ (m : ℝ) := by exact_mod_cast hjm
    have hmem1 : 2 * Real.pi * (j : ℝ) - Real.arccos z ∈
        Ioo 0 (((2 * m : ℕ) : ℝ) * Real.pi) := by
      refine ⟨by nlinarith [Real.pi_pos], ?_⟩
      push_cast; nlinarith [Real.pi_pos]
    have hmem2 : 2 * Real.pi * ((j : ℝ) - 1) + Real.arccos z ∈
        Ioo 0 (((2 * m : ℕ) : ℝ) * Real.pi) := by
      refine ⟨by nlinarith [Real.pi_pos], ?_⟩
      push_cast; nlinarith [Real.pi_pos]
    rw [scaledArccosDensity_of_mem_Ioo hmem1, scaledArccosDensity_of_mem_Ioo hmem2]
    have harg1 : (2 * Real.pi * (j : ℝ) - Real.arccos z) / ((2 * m : ℕ) : ℝ) =
        (Real.pi / (m : ℝ)) * (j : ℝ) - Real.arccos z / (2 * (m : ℝ)) := by
      push_cast; field_simp
    have harg2 : (2 * Real.pi * ((j : ℝ) - 1) + Real.arccos z) / ((2 * m : ℕ) : ℝ) =
        (Real.pi / (m : ℝ)) * ((j : ℝ) - 1) + Real.arccos z / (2 * (m : ℝ)) := by
      push_cast; field_simp
    rw [harg1, harg2]
    have hcos_mem : ∀ θ : ℝ, Real.cos θ ∈ Icc (-1 : ℝ) 1 :=
      fun θ ↦ ⟨Real.neg_one_le_cos θ, Real.cos_le_one θ⟩
    have hcast : ((2 * m : ℕ) : ℝ) = 2 * (m : ℝ) := by push_cast; ring
    rw [hcast]
    have hfactor :
        1 / (2 * (m : ℝ)) *
            fX (Real.cos ((Real.pi / (m : ℝ)) * (j : ℝ) - Real.arccos z / (2 * (m : ℝ)))) *
            Real.sin ((Real.pi / (m : ℝ)) * (j : ℝ) - Real.arccos z / (2 * (m : ℝ))) +
          1 / (2 * (m : ℝ)) *
            fX (Real.cos ((Real.pi / (m : ℝ)) * ((j : ℝ) - 1) + Real.arccos z / (2 * (m : ℝ)))) *
            Real.sin ((Real.pi / (m : ℝ)) * ((j : ℝ) - 1) + Real.arccos z / (2 * (m : ℝ))) =
        (1 / (2 * (m : ℝ))) *
          (fX (Real.cos ((Real.pi / (m : ℝ)) * (j : ℝ) - Real.arccos z / (2 * (m : ℝ)))) *
              Real.sin ((Real.pi / (m : ℝ)) * (j : ℝ) - Real.arccos z / (2 * (m : ℝ))) +
            fX (Real.cos ((Real.pi / (m : ℝ)) * ((j : ℝ) - 1) + Real.arccos z / (2 * (m : ℝ)))) *
              Real.sin ((Real.pi / (m : ℝ)) * ((j : ℝ) - 1) + Real.arccos z / (2 * (m : ℝ)))) := by
      ring
    rw [hfactor, hf_series _ (hcos_mem _), hf_series _ (hcos_mem _)]
    have hsumm1 : Summable (fun l : ℕ ↦ μ l * (T ℝ l).eval
        (Real.cos ((Real.pi / (m : ℝ)) * (j : ℝ) - Real.arccos z / (2 * (m : ℝ))))) := by
      refine Summable.of_norm_bounded (g := fun l ↦ ‖μ l‖) hsum.norm fun l ↦ ?_
      rw [norm_mul, Real.norm_eq_abs, T_real_cos]
      exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)
    have hsumm2 : Summable (fun l : ℕ ↦ μ l * (T ℝ l).eval
        (Real.cos ((Real.pi / (m : ℝ)) * ((j : ℝ) - 1) + Real.arccos z / (2 * (m : ℝ))))) := by
      refine Summable.of_norm_bounded (g := fun l ↦ ‖μ l‖) hsum.norm fun l ↦ ?_
      rw [norm_mul, Real.norm_eq_abs, T_real_cos]
      exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)
    rw [← tsum_mul_right, ← tsum_mul_right,
      ← (hsumm1.mul_right _).tsum_add (hsumm2.mul_right _), ← tsum_mul_left]
    refine tsum_congr fun l ↦ ?_
    rw [T_real_cos, T_real_cos]
    simp only [Int.cast_natCast]
    ring
  rw [chebyshevSumEven_def, Finset.sum_congr rfl hterm, ← Summable.tsum_finsetSum]
  · refine tsum_congr fun l ↦ ?_
    rw [chebyshevModeSum_def]
    simp_rw [← Finset.mul_sum]
  · intro j _
    refine Summable.of_norm_bounded (g := fun l ↦ ‖μ l‖ * (1 / (m : ℝ)))
      (hsum.norm.mul_right _) fun l ↦ ?_
    simp only [norm_mul, Real.norm_eq_abs, abs_of_pos (by positivity : 0 < 1 / (2 * (m : ℝ)))]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    have hsc : ∀ a b : ℝ, |Real.sin a * Real.cos b| ≤ 1 := fun a b ↦ by
      rw [abs_mul]
      simpa using mul_le_mul (Real.abs_sin_le_one a) (Real.abs_cos_le_one b)
        (abs_nonneg _) zero_le_one
    have habs :
        |Real.sin ((Real.pi / (m : ℝ)) * (j : ℝ) - Real.arccos z / (2 * (m : ℝ))) *
            Real.cos ((l : ℝ) * ((Real.pi / (m : ℝ)) * (j : ℝ) - Real.arccos z / (2 * (m : ℝ)))) +
          Real.sin ((Real.pi / (m : ℝ)) * ((j : ℝ) - 1) + Real.arccos z / (2 * (m : ℝ))) *
            Real.cos ((l : ℝ) *
              ((Real.pi / (m : ℝ)) * ((j : ℝ) - 1) + Real.arccos z / (2 * (m : ℝ))))| ≤ 2 := by
      linarith [abs_add_le
        (Real.sin ((Real.pi / (m : ℝ)) * (j : ℝ) - Real.arccos z / (2 * (m : ℝ))) *
          Real.cos ((l : ℝ) * ((Real.pi / (m : ℝ)) * (j : ℝ) - Real.arccos z / (2 * (m : ℝ)))))
        (Real.sin ((Real.pi / (m : ℝ)) * ((j : ℝ) - 1) + Real.arccos z / (2 * (m : ℝ))) *
          Real.cos ((l : ℝ) *
            ((Real.pi / (m : ℝ)) * ((j : ℝ) - 1) + Real.arccos z / (2 * (m : ℝ))))),
        hsc ((Real.pi / (m : ℝ)) * (j : ℝ) - Real.arccos z / (2 * (m : ℝ)))
          ((l : ℝ) * ((Real.pi / (m : ℝ)) * (j : ℝ) - Real.arccos z / (2 * (m : ℝ)))),
        hsc ((Real.pi / (m : ℝ)) * ((j : ℝ) - 1) + Real.arccos z / (2 * (m : ℝ)))
          ((l : ℝ) *
            ((Real.pi / (m : ℝ)) * ((j : ℝ) - 1) + Real.arccos z / (2 * (m : ℝ))))]
    calc
      1 / (2 * (m : ℝ)) * |_| ≤ 1 / (2 * (m : ℝ)) * 2 :=
        mul_le_mul_of_nonneg_left habs (by positivity)
      _ = 1 / (m : ℝ) := by field_simp

private lemma sum_sin_odd_multiple_eq {m r : ℕ} (hm : 1 ≤ m) (hr : Odd r)
    (_hsin : Real.sin ((r : ℝ) * Real.pi / (2 * (m : ℝ))) ≠ 0) :
    ∑ j ∈ Finset.Icc (1 : ℕ) m,
      Real.sin ((r : ℝ) * Real.pi * (2 * (j : ℝ) - 1) / (2 * (m : ℝ))) =
      1 / Real.sin ((r : ℝ) * Real.pi / (2 * (m : ℝ))) := by
  have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  refine eq_one_div_of_mul_eq_one_left ?_
  rw [Finset.sum_mul]
  have htel : ∀ j ∈ Finset.Icc (1 : ℕ) m,
      Real.sin ((r : ℝ) * Real.pi * (2 * (j : ℝ) - 1) / (2 * (m : ℝ))) *
        Real.sin ((r : ℝ) * Real.pi / (2 * (m : ℝ))) =
      (1 / 2 : ℝ) * (Real.cos ((r : ℝ) * Real.pi * ((j : ℝ) - 1) / (m : ℝ)) -
        Real.cos ((r : ℝ) * Real.pi * (j : ℝ) / (m : ℝ))) := by
    intro j _
    have h1 : Real.cos ((r : ℝ) * Real.pi * ((j : ℝ) - 1) / (m : ℝ)) =
        Real.cos ((r : ℝ) * Real.pi * (2 * (j : ℝ) - 1) / (2 * (m : ℝ))) *
          Real.cos ((r : ℝ) * Real.pi / (2 * (m : ℝ))) +
        Real.sin ((r : ℝ) * Real.pi * (2 * (j : ℝ) - 1) / (2 * (m : ℝ))) *
          Real.sin ((r : ℝ) * Real.pi / (2 * (m : ℝ))) := by
      have harg : (r : ℝ) * Real.pi * ((j : ℝ) - 1) / (m : ℝ) =
          (r : ℝ) * Real.pi * (2 * (j : ℝ) - 1) / (2 * (m : ℝ)) -
          (r : ℝ) * Real.pi / (2 * (m : ℝ)) := by field_simp; ring
      rw [harg, Real.cos_sub]
    have h2 : Real.cos ((r : ℝ) * Real.pi * (j : ℝ) / (m : ℝ)) =
        Real.cos ((r : ℝ) * Real.pi * (2 * (j : ℝ) - 1) / (2 * (m : ℝ))) *
          Real.cos ((r : ℝ) * Real.pi / (2 * (m : ℝ))) -
        Real.sin ((r : ℝ) * Real.pi * (2 * (j : ℝ) - 1) / (2 * (m : ℝ))) *
          Real.sin ((r : ℝ) * Real.pi / (2 * (m : ℝ))) := by
      have harg : (r : ℝ) * Real.pi * (j : ℝ) / (m : ℝ) =
          (r : ℝ) * Real.pi * (2 * (j : ℝ) - 1) / (2 * (m : ℝ)) +
          (r : ℝ) * Real.pi / (2 * (m : ℝ)) := by field_simp; ring
      rw [harg, Real.cos_add]
    linarith
  rw [Finset.sum_congr rfl htel, ← Finset.mul_sum]
  have hshift : ∑ j ∈ Finset.Icc (1 : ℕ) m,
      (Real.cos ((r : ℝ) * Real.pi * ((j : ℝ) - 1) / (m : ℝ)) -
        Real.cos ((r : ℝ) * Real.pi * (j : ℝ) / (m : ℝ))) =
      ∑ i ∈ Finset.range m,
        (Real.cos ((r : ℝ) * Real.pi * (i : ℝ) / (m : ℝ)) -
          Real.cos ((r : ℝ) * Real.pi * ((i + 1 : ℕ) : ℝ) / (m : ℝ))) := by
    refine Finset.sum_bij (fun j _ ↦ j - 1) ?_ ?_ ?_ ?_
    · intro j hj; simp only [Finset.mem_Icc] at hj; exact Finset.mem_range.mpr (by omega)
    · intro j₁ hj₁ j₂ hj₂ h; simp only [Finset.mem_Icc] at hj₁ hj₂; omega
    · intro i hi; simp only [Finset.mem_range] at hi
      exact ⟨i + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro j hj
      have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
      have h1 : ((j - 1 : ℕ) : ℝ) = (j : ℝ) - 1 := by rw [Nat.cast_sub hj1, Nat.cast_one]
      have h2 : ((j - 1 + 1 : ℕ) : ℝ) = (j : ℝ) := by congr 1; omega
      rw [h1, h2]
  rw [hshift,
    Finset.sum_range_sub' (fun i : ℕ ↦ Real.cos ((r : ℝ) * Real.pi * (i : ℝ) / (m : ℝ))) m]
  simp only [Nat.cast_zero, mul_zero, zero_div, Real.cos_zero]
  have hcos_m : Real.cos ((r : ℝ) * Real.pi * (m : ℝ) / (m : ℝ)) = -1 := by
    have harg : (r : ℝ) * Real.pi * (m : ℝ) / (m : ℝ) = (r : ℝ) * Real.pi := by field_simp
    rw [harg, Real.cos_nat_mul_pi, hr.neg_one_pow]
  rw [hcos_m]
  ring

private lemma sum_sin_two_mul_eq {m : ℕ} (hm : 1 ≤ m) :
    ∑ j ∈ Finset.Icc (1 : ℕ) m,
      Real.sin (2 * Real.pi * (2 * (j : ℝ) - 1) / (2 * (m : ℝ))) = 0 := by
  have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  by_cases hsin : Real.sin (Real.pi / (m : ℝ)) = 0
  · have hpi_le : Real.pi / (m : ℝ) ≤ Real.pi :=
      div_le_self Real.pi_pos.le (by exact_mod_cast hm)
    have hpi_pos : 0 < Real.pi / (m : ℝ) := by positivity
    rcases lt_or_eq_of_le hpi_le with hlt | heq
    · exact absurd hsin (Real.sin_pos_of_pos_of_lt_pi hpi_pos hlt).ne'
    · have hm1 : m = 1 := by
        have h1 : Real.pi = Real.pi * (m : ℝ) := (div_eq_iff hmpos.ne').mp heq
        have h2 : (m : ℝ) = (1 : ℕ) := by
          rw [Nat.cast_one]
          exact mul_left_cancel₀ Real.pi_ne_zero (by linarith)
        exact Nat.cast_injective h2
      subst hm1
      simp only [Finset.Icc_self, Finset.sum_singleton, Nat.cast_one]
      have harg : 2 * Real.pi * (2 * (1 : ℝ) - 1) / (2 * (1 : ℝ)) = Real.pi := by ring
      rw [harg, Real.sin_pi]
  · refine mul_left_cancel₀ hsin ?_
    rw [mul_zero, Finset.mul_sum]
    have htel : ∀ j ∈ Finset.Icc (1 : ℕ) m,
        Real.sin (Real.pi / (m : ℝ)) *
          Real.sin (2 * Real.pi * (2 * (j : ℝ) - 1) / (2 * (m : ℝ))) =
        (1 / 2 : ℝ) * (Real.cos (2 * Real.pi * ((j : ℝ) - 1) / (m : ℝ)) -
          Real.cos (2 * Real.pi * (j : ℝ) / (m : ℝ))) := by
      intro j _
      have h1 : Real.cos (2 * Real.pi * ((j : ℝ) - 1) / (m : ℝ)) =
          Real.cos (2 * Real.pi * (2 * (j : ℝ) - 1) / (2 * (m : ℝ))) *
            Real.cos (Real.pi / (m : ℝ)) +
          Real.sin (2 * Real.pi * (2 * (j : ℝ) - 1) / (2 * (m : ℝ))) *
            Real.sin (Real.pi / (m : ℝ)) := by
        have harg : 2 * Real.pi * ((j : ℝ) - 1) / (m : ℝ) =
            2 * Real.pi * (2 * (j : ℝ) - 1) / (2 * (m : ℝ)) - Real.pi / (m : ℝ) := by
          field_simp; ring
        rw [harg, Real.cos_sub]
      have h2 : Real.cos (2 * Real.pi * (j : ℝ) / (m : ℝ)) =
          Real.cos (2 * Real.pi * (2 * (j : ℝ) - 1) / (2 * (m : ℝ))) *
            Real.cos (Real.pi / (m : ℝ)) -
          Real.sin (2 * Real.pi * (2 * (j : ℝ) - 1) / (2 * (m : ℝ))) *
            Real.sin (Real.pi / (m : ℝ)) := by
        have harg : 2 * Real.pi * (j : ℝ) / (m : ℝ) =
            2 * Real.pi * (2 * (j : ℝ) - 1) / (2 * (m : ℝ)) + Real.pi / (m : ℝ) := by
          field_simp; ring
        rw [harg, Real.cos_add]
      linarith
    rw [Finset.sum_congr rfl htel, ← Finset.mul_sum]
    have hshift : ∑ j ∈ Finset.Icc (1 : ℕ) m,
        (Real.cos (2 * Real.pi * ((j : ℝ) - 1) / (m : ℝ)) -
          Real.cos (2 * Real.pi * (j : ℝ) / (m : ℝ))) =
        ∑ i ∈ Finset.range m,
          (Real.cos (2 * Real.pi * (i : ℝ) / (m : ℝ)) -
            Real.cos (2 * Real.pi * ((i + 1 : ℕ) : ℝ) / (m : ℝ))) := by
      refine Finset.sum_bij (fun j _ ↦ j - 1) ?_ ?_ ?_ ?_
      · intro j hj; simp only [Finset.mem_Icc] at hj; exact Finset.mem_range.mpr (by omega)
      · intro j₁ hj₁ j₂ hj₂ h; simp only [Finset.mem_Icc] at hj₁ hj₂; omega
      · intro i hi; simp only [Finset.mem_range] at hi
        exact ⟨i + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro j hj
        have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
        have h1 : ((j - 1 : ℕ) : ℝ) = (j : ℝ) - 1 := by rw [Nat.cast_sub hj1, Nat.cast_one]
        have h2 : ((j - 1 + 1 : ℕ) : ℝ) = (j : ℝ) := by congr 1; omega
        rw [h1, h2]
    rw [hshift, Finset.sum_range_sub' (fun i : ℕ ↦ Real.cos (2 * Real.pi * (i : ℝ) / (m : ℝ))) m]
    simp only [Nat.cast_zero, mul_zero, zero_div, Real.cos_zero]
    have hcos_m : Real.cos (2 * Real.pi * (m : ℝ) / (m : ℝ)) = 1 := by
      have harg : 2 * Real.pi * (m : ℝ) / (m : ℝ) = 2 * Real.pi := by field_simp
      rw [harg, Real.cos_two_pi]
    rw [hcos_m]
    ring

/-- Closed form for mode `l = 0` (`I_{2m, 0}(z)`, Section 5, line 201). -/
theorem chebyshevModeSum_zero {m : ℕ} (hm : 1 ≤ m) (z : ℝ) :
    chebyshevModeSum m 0 z =
      2 * Real.cos ((Real.pi - Real.arccos z) / (2 * (m : ℝ))) /
        ((2 * (m : ℝ)) * Real.sin (Real.pi / (2 * (m : ℝ)))) := by
  have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hsin_ne : Real.sin ((1 : ℕ) * Real.pi / (2 * (m : ℝ))) ≠ 0 := by
    simp only [Nat.cast_one, one_mul]
    refine (Real.sin_pos_of_pos_of_lt_pi (by positivity) ?_).ne'
    have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    exact div_lt_self Real.pi_pos (by linarith)
  rw [chebyshevModeSum_def]
  simp only [Nat.cast_zero, zero_mul, Real.cos_zero, mul_one]
  have hpair : ∀ j ∈ Finset.Icc (1 : ℕ) m,
      Real.sin ((Real.pi / (m : ℝ)) * (j : ℝ) - Real.arccos z / (2 * (m : ℝ))) +
        Real.sin ((Real.pi / (m : ℝ)) * ((j : ℝ) - 1) + Real.arccos z / (2 * (m : ℝ))) =
      2 * Real.cos ((Real.pi - Real.arccos z) / (2 * (m : ℝ))) *
        Real.sin ((1 : ℕ) * Real.pi * (2 * (j : ℝ) - 1) / (2 * (m : ℝ))) := by
    intro j _
    set M := (1 : ℕ) * Real.pi * (2 * (j : ℝ) - 1) / (2 * (m : ℝ))
    set D := (Real.pi - Real.arccos z) / (2 * (m : ℝ))
    have h1 : (Real.pi / (m : ℝ)) * (j : ℝ) - Real.arccos z / (2 * (m : ℝ)) = M + D := by
      dsimp [M, D]; field_simp; ring
    have h2 : (Real.pi / (m : ℝ)) * ((j : ℝ) - 1) + Real.arccos z / (2 * (m : ℝ)) = M - D := by
      dsimp [M, D]; field_simp; ring
    rw [h1, h2, Real.sin_add, Real.sin_sub]
    ring
  rw [Finset.sum_congr rfl hpair, ← Finset.mul_sum,
    sum_sin_odd_multiple_eq hm odd_one hsin_ne]
  simp only [Nat.cast_one, one_mul]
  field_simp

/-- Identical vanishing of mode `l = 1` (`I_{2m, 1}(z) = 0`, Section 5, lines 207–210). -/
theorem chebyshevModeSum_one {m : ℕ} (hm : 1 ≤ m) (z : ℝ) :
    chebyshevModeSum m 1 z = 0 := by
  have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  rw [chebyshevModeSum_def]
  simp only [Nat.cast_one, one_mul]
  have hpair : ∀ j ∈ Finset.Icc (1 : ℕ) m,
      Real.sin ((Real.pi / (m : ℝ)) * (j : ℝ) - Real.arccos z / (2 * (m : ℝ))) *
          Real.cos ((Real.pi / (m : ℝ)) * (j : ℝ) - Real.arccos z / (2 * (m : ℝ))) +
        Real.sin ((Real.pi / (m : ℝ)) * ((j : ℝ) - 1) + Real.arccos z / (2 * (m : ℝ))) *
          Real.cos ((Real.pi / (m : ℝ)) * ((j : ℝ) - 1) + Real.arccos z / (2 * (m : ℝ))) =
      Real.cos (2 * (Real.pi - Real.arccos z) / (2 * (m : ℝ))) *
        Real.sin (2 * Real.pi * (2 * (j : ℝ) - 1) / (2 * (m : ℝ))) := by
    intro j _
    set M := 2 * Real.pi * (2 * (j : ℝ) - 1) / (2 * (m : ℝ))
    set D := 2 * (Real.pi - Real.arccos z) / (2 * (m : ℝ))
    have hsin1 : Real.sin ((Real.pi / (m : ℝ)) * (j : ℝ) - Real.arccos z / (2 * (m : ℝ))) *
        Real.cos ((Real.pi / (m : ℝ)) * (j : ℝ) - Real.arccos z / (2 * (m : ℝ))) =
        (1 / 2 : ℝ) * Real.sin (M + D) := by
      have harg : M + D =
          2 * ((Real.pi / (m : ℝ)) * (j : ℝ) - Real.arccos z / (2 * (m : ℝ))) := by
        dsimp [M, D]; field_simp; ring
      rw [harg, Real.sin_two_mul]; ring
    have hsin2 : Real.sin ((Real.pi / (m : ℝ)) * ((j : ℝ) - 1) + Real.arccos z / (2 * (m : ℝ))) *
        Real.cos ((Real.pi / (m : ℝ)) * ((j : ℝ) - 1) + Real.arccos z / (2 * (m : ℝ))) =
        (1 / 2 : ℝ) * Real.sin (M - D) := by
      have harg : M - D =
          2 * ((Real.pi / (m : ℝ)) * ((j : ℝ) - 1) + Real.arccos z / (2 * (m : ℝ))) := by
        dsimp [M, D]; field_simp; ring
      rw [harg, Real.sin_two_mul]; ring
    rw [hsin1, hsin2, Real.sin_add, Real.sin_sub]
    ring
  rw [Finset.sum_congr rfl hpair, ← Finset.mul_sum, sum_sin_two_mul_eq hm, mul_zero, mul_zero]

/-- Identical vanishing of every odd mode `l` (`I_{2m, l}(z) = 0` when `Odd l`). -/
theorem chebyshevModeSum_odd {m l : ℕ} (hm : 1 ≤ m) (hl : Odd l) (z : ℝ) :
    chebyshevModeSum m l z = 0 := by
  have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  rw [chebyshevModeSum_def]
  let f : ℕ → ℝ := fun j ↦
    Real.sin ((Real.pi / (m : ℝ)) * (j : ℝ) - Real.arccos z / (2 * (m : ℝ))) *
      Real.cos ((l : ℝ) * ((Real.pi / (m : ℝ)) * (j : ℝ) - Real.arccos z / (2 * (m : ℝ)))) +
    Real.sin ((Real.pi / (m : ℝ)) * ((j : ℝ) - 1) + Real.arccos z / (2 * (m : ℝ))) *
      Real.cos ((l : ℝ) * ((Real.pi / (m : ℝ)) * ((j : ℝ) - 1) + Real.arccos z / (2 * (m : ℝ))))
  have hrefl : ∑ j ∈ Finset.Icc (1 : ℕ) m, f j = ∑ j ∈ Finset.Icc (1 : ℕ) m, f (m + 1 - j) := by
    refine Finset.sum_bij' (fun j _ ↦ m + 1 - j) (fun j _ ↦ m + 1 - j) ?_ ?_ ?_ ?_ ?_
    · intro j hj; simp only [Finset.mem_Icc] at hj ⊢; omega
    · intro j hj; simp only [Finset.mem_Icc] at hj ⊢; omega
    · intro j hj; simp only [Finset.mem_Icc] at hj; omega
    · intro j hj; simp only [Finset.mem_Icc] at hj; omega
    · intro j hj; simp only [Finset.mem_Icc] at hj; congr 1; omega
  have hneg : ∀ j ∈ Finset.Icc (1 : ℕ) m, f (m + 1 - j) = -f j := by
    intro j hj
    have hjm : j ≤ m + 1 := by have := (Finset.mem_Icc.mp hj).2; omega
    have hj1 : 1 ≤ m + 1 - j := by have := (Finset.mem_Icc.mp hj).2; omega
    have hcast1 : ((m + 1 - j : ℕ) : ℝ) = (m : ℝ) + 1 - (j : ℝ) := by
      rw [Nat.cast_sub hjm]; push_cast; ring
    have hcast2 : (((m + 1 - j - 1 : ℕ)) : ℝ) = (m : ℝ) - (j : ℝ) := by
      have : m + 1 - j - 1 = m - j := by omega
      rw [this, Nat.cast_sub (Finset.mem_Icc.mp hj).2]
    dsimp [f]
    rw [hcast1]
    set A := (Real.pi / (m : ℝ)) * (j : ℝ) - Real.arccos z / (2 * (m : ℝ))
    set B := (Real.pi / (m : ℝ)) * ((j : ℝ) - 1) + Real.arccos z / (2 * (m : ℝ))
    have hargA : (Real.pi / (m : ℝ)) * ((m : ℝ) + 1 - (j : ℝ)) - Real.arccos z / (2 * (m : ℝ)) =
        Real.pi - B := by
      dsimp [B]; field_simp; ring
    have hargB : (Real.pi / (m : ℝ)) * ((m : ℝ) + 1 - (j : ℝ) - 1) + Real.arccos z / (2 * (m : ℝ)) =
        Real.pi - A := by
      dsimp [A]; field_simp; ring
    rw [hargA, hargB, Real.sin_pi_sub, Real.sin_pi_sub]
    have hcos_pi_sub : ∀ u : ℝ, Real.cos ((l : ℝ) * (Real.pi - u)) = -Real.cos ((l : ℝ) * u) := by
      intro u
      have : (l : ℝ) * (Real.pi - u) = (l : ℝ) * Real.pi - (l : ℝ) * u := by ring
      rw [this, Real.cos_sub, Real.cos_nat_mul_pi, Real.sin_nat_mul_pi, hl.neg_one_pow]
      ring
    rw [hcos_pi_sub B, hcos_pi_sub A]
    ring
  have hsum_zero : ∑ j ∈ Finset.Icc (1 : ℕ) m, f j = 0 := by
    have h1 := hrefl
    rw [Finset.sum_congr rfl hneg, Finset.sum_neg_distrib] at h1
    linarith
  change (1 / (2 * (m : ℝ))) * ∑ j ∈ Finset.Icc (1 : ℕ) m, f j = 0
  rw [hsum_zero, mul_zero]

/-- Two-term closed form for even modes `l ≥ 2` when `2 * m > l + 1`. -/
theorem chebyshevModeSum_even_two_term {m l : ℕ} (hm : 1 ≤ m) (hl : Even l) (hl2 : 2 ≤ l)
    (hml : l + 1 < 2 * m) (z : ℝ) :
    chebyshevModeSum m l z =
      Real.cos (((l : ℝ) + 1) * (Real.pi - Real.arccos z) / (2 * (m : ℝ))) /
          ((2 * (m : ℝ)) * Real.sin (((l : ℝ) + 1) * Real.pi / (2 * (m : ℝ)))) -
        Real.cos (((l : ℝ) - 1) * (Real.pi - Real.arccos z) / (2 * (m : ℝ))) /
          ((2 * (m : ℝ)) * Real.sin (((l : ℝ) - 1) * Real.pi / (2 * (m : ℝ)))) := by
  have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hodd_plus : Odd (l + 1) := hl.add_odd odd_one
  have hodd_minus : Odd (l - 1) := by
    obtain ⟨r, rfl⟩ := hl
    refine ⟨r - 1, by omega⟩
  have hcast_minus : ((l - 1 : ℕ) : ℝ) = (l : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ l), Nat.cast_one]
  have hsin_plus : Real.sin (((l + 1 : ℕ) : ℝ) * Real.pi / (2 * (m : ℝ))) ≠ 0 := by
    refine (Real.sin_pos_of_pos_of_lt_pi (by positivity) ?_).ne'
    have hlt : ((l + 1 : ℕ) : ℝ) < 2 * (m : ℝ) := by exact_mod_cast hml
    exact (div_lt_iff₀ (by positivity)).mpr (by nlinarith [Real.pi_pos])
  have hsin_minus : Real.sin (((l - 1 : ℕ) : ℝ) * Real.pi / (2 * (m : ℝ))) ≠ 0 := by
    have hpos_l1 : 1 ≤ l - 1 := by omega
    refine (Real.sin_pos_of_pos_of_lt_pi (by positivity) ?_).ne'
    have hlt : ((l - 1 : ℕ) : ℝ) < 2 * (m : ℝ) := by exact_mod_cast (by omega : l - 1 < 2 * m)
    exact (div_lt_iff₀ (by positivity)).mpr (by nlinarith [Real.pi_pos])
  rw [chebyshevModeSum_def]
  have hsplit : ∀ j ∈ Finset.Icc (1 : ℕ) m,
      Real.sin ((Real.pi / (m : ℝ)) * (j : ℝ) - Real.arccos z / (2 * (m : ℝ))) *
          Real.cos ((l : ℝ) * ((Real.pi / (m : ℝ)) * (j : ℝ) - Real.arccos z / (2 * (m : ℝ)))) +
        Real.sin ((Real.pi / (m : ℝ)) * ((j : ℝ) - 1) + Real.arccos z / (2 * (m : ℝ))) *
          Real.cos ((l : ℝ) *
            ((Real.pi / (m : ℝ)) * ((j : ℝ) - 1) + Real.arccos z / (2 * (m : ℝ)))) =
      Real.cos (((l + 1 : ℕ) : ℝ) * (Real.pi - Real.arccos z) / (2 * (m : ℝ))) *
        Real.sin (((l + 1 : ℕ) : ℝ) * Real.pi * (2 * (j : ℝ) - 1) / (2 * (m : ℝ))) -
      Real.cos (((l - 1 : ℕ) : ℝ) * (Real.pi - Real.arccos z) / (2 * (m : ℝ))) *
        Real.sin (((l - 1 : ℕ) : ℝ) * Real.pi * (2 * (j : ℝ) - 1) / (2 * (m : ℝ))) := by
    intro j _
    set A := (Real.pi / (m : ℝ)) * (j : ℝ) - Real.arccos z / (2 * (m : ℝ))
    set B := (Real.pi / (m : ℝ)) * ((j : ℝ) - 1) + Real.arccos z / (2 * (m : ℝ))
    have hprod1 : Real.sin A * Real.cos ((l : ℝ) * A) =
        (1 / 2 : ℝ) * (Real.sin (((l : ℝ) + 1) * A) - Real.sin (((l : ℝ) - 1) * A)) := by
      have s1 : Real.sin (((l : ℝ) + 1) * A) =
          Real.sin ((l : ℝ) * A) * Real.cos A + Real.cos ((l : ℝ) * A) * Real.sin A := by
        have : ((l : ℝ) + 1) * A = (l : ℝ) * A + A := by ring
        rw [this, Real.sin_add]
      have s2 : Real.sin (((l : ℝ) - 1) * A) =
          Real.sin ((l : ℝ) * A) * Real.cos A - Real.cos ((l : ℝ) * A) * Real.sin A := by
        have : ((l : ℝ) - 1) * A = (l : ℝ) * A - A := by ring
        rw [this, Real.sin_sub]
      linarith
    have hprod2 : Real.sin B * Real.cos ((l : ℝ) * B) =
        (1 / 2 : ℝ) * (Real.sin (((l : ℝ) + 1) * B) - Real.sin (((l : ℝ) - 1) * B)) := by
      have s1 : Real.sin (((l : ℝ) + 1) * B) =
          Real.sin ((l : ℝ) * B) * Real.cos B + Real.cos ((l : ℝ) * B) * Real.sin B := by
        have : ((l : ℝ) + 1) * B = (l : ℝ) * B + B := by ring
        rw [this, Real.sin_add]
      have s2 : Real.sin (((l : ℝ) - 1) * B) =
          Real.sin ((l : ℝ) * B) * Real.cos B - Real.cos ((l : ℝ) * B) * Real.sin B := by
        have : ((l : ℝ) - 1) * B = (l : ℝ) * B - B := by ring
        rw [this, Real.sin_sub]
      linarith
    have hsum_r : ∀ r : ℕ,
        (1 / 2 : ℝ) * (Real.sin ((r : ℝ) * A) + Real.sin ((r : ℝ) * B)) =
          Real.cos ((r : ℝ) * (Real.pi - Real.arccos z) / (2 * (m : ℝ))) *
            Real.sin ((r : ℝ) * Real.pi * (2 * (j : ℝ) - 1) / (2 * (m : ℝ))) := by
      intro r
      set M := (r : ℝ) * Real.pi * (2 * (j : ℝ) - 1) / (2 * (m : ℝ))
      set D := (r : ℝ) * (Real.pi - Real.arccos z) / (2 * (m : ℝ))
      have ha : (r : ℝ) * A = M + D := by dsimp [A, M, D]; field_simp; ring
      have hb : (r : ℝ) * B = M - D := by dsimp [B, M, D]; field_simp; ring
      rw [ha, hb, Real.sin_add, Real.sin_sub]
      ring
    rw [hprod1, hprod2]
    have hplus_eq := hsum_r (l + 1)
    have hminus_eq := hsum_r (l - 1)
    simp only [Nat.cast_add, Nat.cast_one] at hplus_eq
    rw [hcast_minus] at hminus_eq
    simp only [Nat.cast_add, Nat.cast_one]
    rw [hcast_minus]
    linarith
  rw [Finset.sum_congr rfl hsplit, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    sum_sin_odd_multiple_eq hm hodd_plus hsin_plus,
    sum_sin_odd_multiple_eq hm hodd_minus hsin_minus]
  push_cast
  rw [hcast_minus]
  field_simp

/-- Four-sine closed form for `I_{2m, l}(z)` when `2 ≤ l` and `2 * m > l + 1`
(Section 5, lines 213–216 of `arXiv:2310.17039`). -/
theorem chebyshevModeSum_ge_two {m l : ℕ} (hm : 1 ≤ m) (hl2 : 2 ≤ l) (hml : l + 1 < 2 * m)
    (z : ℝ) :
    chebyshevModeSum m l z =
      (Real.cos ((l : ℝ) * Real.pi / 2) ^ 2 /
        (2 * (2 * (m : ℝ)) * Real.sin (Real.pi / (2 * (m : ℝ)) * ((l : ℝ) + 1)) *
          Real.sin (Real.pi / (2 * (m : ℝ)) * (1 - (l : ℝ))))) *
      (Real.sin ((2 * Real.pi + ((l : ℝ) - 1) * Real.arccos z) / (2 * (m : ℝ))) +
        Real.sin ((2 * Real.pi * (l : ℝ) + (1 - (l : ℝ)) * Real.arccos z) / (2 * (m : ℝ))) +
        Real.sin ((2 * Real.pi - ((l : ℝ) + 1) * Real.arccos z) / (2 * (m : ℝ))) +
        Real.sin ((-2 * Real.pi * (l : ℝ) + ((l : ℝ) + 1) * Real.arccos z) / (2 * (m : ℝ)))) := by
  rcases Nat.even_or_odd l with heven | hodd
  · rw [chebyshevModeSum_even_two_term hm heven hl2 hml z]
    obtain ⟨r, rfl⟩ := heven
    have hcos_sq : Real.cos (((r + r : ℕ) : ℝ) * Real.pi / 2) ^ 2 = 1 := by
      have harg : ((r + r : ℕ) : ℝ) * Real.pi / 2 = (r : ℝ) * Real.pi := by push_cast; ring
      rw [harg, Real.cos_nat_mul_pi, ← pow_mul, mul_comm, pow_mul]
      norm_num
    rw [hcos_sq]
    have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
    have h2mpos : (0 : ℝ) < 2 * (m : ℝ) := by positivity
    have hsin1 : Real.sin (Real.pi / (2 * (m : ℝ)) * (((r + r : ℕ) : ℝ) + 1)) ≠ 0 := by
      refine (Real.sin_pos_of_pos_of_lt_pi (by positivity) ?_).ne'
      have hlt : (((r + r : ℕ) : ℝ) + 1) < 2 * (m : ℝ) := by exact_mod_cast hml
      rw [div_mul_eq_mul_div, div_lt_iff₀ h2mpos]
      nlinarith [Real.pi_pos]
    have hsin2 : Real.sin (Real.pi / (2 * (m : ℝ)) * (1 - ((r + r : ℕ) : ℝ))) ≠ 0 := by
      have hneg : Real.pi / (2 * (m : ℝ)) * (1 - ((r + r : ℕ) : ℝ)) =
          -(Real.pi / (2 * (m : ℝ)) * (((r + r : ℕ) : ℝ) - 1)) := by ring
      rw [hneg, Real.sin_neg, neg_ne_zero]
      have hpos_r : (1 : ℝ) ≤ ((r + r : ℕ) : ℝ) - 1 := by
        have : (2 : ℝ) ≤ ((r + r : ℕ) : ℝ) := by exact_mod_cast hl2
        linarith
      refine (Real.sin_pos_of_pos_of_lt_pi (by positivity) ?_).ne'
      have hlt : ((r + r : ℕ) : ℝ) - 1 < 2 * (m : ℝ) := by
        have hlt1 : (((r + r : ℕ) : ℝ) + 1) < 2 * (m : ℝ) := by exact_mod_cast hml
        linarith
      rw [div_mul_eq_mul_div, div_lt_iff₀ h2mpos]
      nlinarith [Real.pi_pos]
    set L := ((r + r : ℕ) : ℝ)
    set β := Real.arccos z
    set K := 2 * (m : ℝ)
    have hpair12 :
        Real.sin ((2 * Real.pi + (L - 1) * β) / K) +
          Real.sin ((2 * Real.pi * L + (1 - L) * β) / K) =
        2 * Real.sin (Real.pi / K * (L + 1)) * Real.cos ((L - 1) * (Real.pi - β) / K) := by
      set U := Real.pi / K * (L + 1)
      set V := (L - 1) * (Real.pi - β) / K
      have a1 : (2 * Real.pi + (L - 1) * β) / K = U - V := by dsimp [U, V]; field_simp; ring
      have a2 : (2 * Real.pi * L + (1 - L) * β) / K = U + V := by dsimp [U, V]; field_simp; ring
      rw [a1, a2, Real.sin_sub, Real.sin_add]
      ring
    have hpair34 :
        Real.sin ((2 * Real.pi - (L + 1) * β) / K) +
          Real.sin ((-2 * Real.pi * L + (L + 1) * β) / K) =
        2 * Real.sin (Real.pi / K * (1 - L)) * Real.cos ((L + 1) * (Real.pi - β) / K) := by
      set U := Real.pi / K * (1 - L)
      set V := (L + 1) * (Real.pi - β) / K
      have a3 : (2 * Real.pi - (L + 1) * β) / K = U + V := by dsimp [U, V]; field_simp; ring
      have a4 : (-2 * Real.pi * L + (L + 1) * β) / K = U - V := by dsimp [U, V]; field_simp; ring
      rw [a3, a4, Real.sin_add, Real.sin_sub]
      ring
    have hsum4 :
        Real.sin ((2 * Real.pi + (L - 1) * β) / K) +
          Real.sin ((2 * Real.pi * L + (1 - L) * β) / K) +
          Real.sin ((2 * Real.pi - (L + 1) * β) / K) +
          Real.sin ((-2 * Real.pi * L + (L + 1) * β) / K) =
        2 * Real.sin (Real.pi / K * (L + 1)) * Real.cos ((L - 1) * (Real.pi - β) / K) +
          2 * Real.sin (Real.pi / K * (1 - L)) * Real.cos ((L + 1) * (Real.pi - β) / K) := by
      linarith
    rw [hsum4]
    have hsin_lhs1 : Real.sin ((L + 1) * Real.pi / K) = Real.sin (Real.pi / K * (L + 1)) := by
      congr 1; ring
    have hsin_lhs2 : Real.sin ((L - 1) * Real.pi / K) = -Real.sin (Real.pi / K * (1 - L)) := by
      have : (L - 1) * Real.pi / K = -(Real.pi / K * (1 - L)) := by ring
      rw [this, Real.sin_neg]
    rw [hsin_lhs1, hsin_lhs2]
    have hsin1'' : Real.sin ((L + 1) * Real.pi / K) ≠ 0 := by
      convert hsin1 using 2
    have hsin2'' : Real.sin (Real.pi * (1 - L) / K) ≠ 0 := by
      convert hsin2 using 2; ring
    field_simp
    ring
  · rw [chebyshevModeSum_odd hm hodd z]
    obtain ⟨r, rfl⟩ := hodd
    have hcos_zero : Real.cos (((2 * r + 1 : ℕ) : ℝ) * Real.pi / 2) = 0 := by
      have harg : ((2 * r + 1 : ℕ) : ℝ) * Real.pi / 2 = (r : ℝ) * Real.pi + Real.pi / 2 := by
        push_cast; ring
      rw [harg, Real.cos_add_pi_div_two, Real.sin_nat_mul_pi, neg_zero]
    rw [hcos_zero]
    ring

private lemma tendsto_cos_div_mul_sin {c : ℝ} (hc : c ≠ 0) (a : ℝ) :
    Tendsto (fun m : ℕ ↦ Real.cos (c * a / (2 * (m : ℝ))) /
        ((2 * (m : ℝ)) * Real.sin (c * Real.pi / (2 * (m : ℝ)))))
      atTop (𝓝 (1 / (c * Real.pi))) := by
  have harg0 : Tendsto (fun m : ℕ ↦ c * a / (2 * (m : ℝ))) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num))
  have hnum : Tendsto (fun m : ℕ ↦ Real.cos (c * a / (2 * (m : ℝ)))) atTop (𝓝 1) := by
    have hcomp : (fun m : ℕ ↦ Real.cos (c * a / (2 * (m : ℝ)))) =
        Real.cos ∘ (fun m : ℕ ↦ c * a / (2 * (m : ℝ))) := rfl
    rw [hcomp]
    simpa using Real.continuous_cos.continuousAt.tendsto.comp harg0
  have hu0 : Tendsto (fun m : ℕ ↦ c * Real.pi / (2 * (m : ℝ))) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num))
  have hu_ne : ∀ᶠ m : ℕ in atTop, c * Real.pi / (2 * (m : ℝ)) ≠ 0 := by
    filter_upwards [eventually_gt_atTop 0] with m hm
    have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
    exact div_ne_zero (mul_ne_zero hc Real.pi_ne_zero) (by positivity)
  have hsinc : Tendsto (fun m : ℕ ↦
      Real.sin (c * Real.pi / (2 * (m : ℝ))) / (c * Real.pi / (2 * (m : ℝ)))) atTop (𝓝 1) :=
    Tendsto.comp Real.tendsto_sin_div_nhdsNE_zero
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within (s := {0}ᶜ) _ hu0 hu_ne)
  have hden : Tendsto (fun m : ℕ ↦ (2 * (m : ℝ)) * Real.sin (c * Real.pi / (2 * (m : ℝ))))
      atTop (𝓝 (c * Real.pi)) := by
    have heq : (fun m : ℕ ↦ (c * Real.pi) * (Real.sin (c * Real.pi / (2 * (m : ℝ))) /
        (c * Real.pi / (2 * (m : ℝ))))) =ᶠ[atTop]
        fun m : ℕ ↦ (2 * (m : ℝ)) * Real.sin (c * Real.pi / (2 * (m : ℝ))) := by
      filter_upwards [eventually_gt_atTop 0] with m hm
      have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
      field_simp
    simpa only [mul_one] using Tendsto.congr' heq (Tendsto.const_mul (c * Real.pi) hsinc)
  exact hnum.div hden (mul_ne_zero hc Real.pi_ne_zero)

/-- Mode-wise limit `lim_{m → ∞} I_{2m, l}(z) = (1 / π) ∫_{-1}^1 T_l(x) dx` for every
`l : ℕ` and `z : ℝ` (Section 5, lines 203, 210, 220). -/
theorem tendsto_chebyshevModeSum (l : ℕ) (z : ℝ) :
    Tendsto (fun m : ℕ ↦ chebyshevModeSum m l z) atTop
      (𝓝 ((1 / Real.pi) * (if l = 1 then 0 else ((-1 : ℝ) ^ l + 1) / (1 - (l : ℝ) ^ 2)))) := by
  rcases eq_or_ne l 0 with rfl | hl0
  · simp only [Nat.cast_zero, ne_eq, zero_ne_one, not_false_eq_true, ↓reduceIte, pow_zero,
      one_add_one_eq_two, zero_pow, two_ne_zero, sub_zero, div_one]
    have hlim := (tendsto_cos_div_mul_sin one_ne_zero (Real.pi - Real.arccos z)).const_mul 2
    have hcongr : (fun m : ℕ ↦ 2 * (Real.cos (1 * (Real.pi - Real.arccos z) / (2 * (m : ℝ))) /
        ((2 * (m : ℝ)) * Real.sin (1 * Real.pi / (2 * (m : ℝ)))))) =ᶠ[atTop]
        fun m : ℕ ↦ chebyshevModeSum m 0 z := by
      filter_upwards [eventually_ge_atTop 1] with m hm
      rw [chebyshevModeSum_zero hm z]
      ring_nf
    have hgoal : (1 / Real.pi) * 2 = 2 * (1 / (1 * Real.pi)) := by ring
    rw [hgoal]
    exact Tendsto.congr' hcongr hlim
  · rcases Nat.even_or_odd l with heven | hodd
    · have hl2 : 2 ≤ l := by
        obtain ⟨r, rfl⟩ := heven
        omega
      have hl_ne1 : l ≠ 1 := by omega
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hl_ne1)]
      have hc1 : (l : ℝ) + 1 ≠ 0 := by positivity
      have hc2 : (l : ℝ) - 1 ≠ 0 := by
        have : (2 : ℝ) ≤ (l : ℝ) := by exact_mod_cast hl2
        linarith
      have hlim1 := tendsto_cos_div_mul_sin hc1 (Real.pi - Real.arccos z)
      have hlim2 := tendsto_cos_div_mul_sin hc2 (Real.pi - Real.arccos z)
      have hdiff := hlim1.sub hlim2
      have hcongr : (fun m : ℕ ↦
          Real.cos (((l : ℝ) + 1) * (Real.pi - Real.arccos z) / (2 * (m : ℝ))) /
            ((2 * (m : ℝ)) * Real.sin (((l : ℝ) + 1) * Real.pi / (2 * (m : ℝ)))) -
          Real.cos (((l : ℝ) - 1) * (Real.pi - Real.arccos z) / (2 * (m : ℝ))) /
            ((2 * (m : ℝ)) * Real.sin (((l : ℝ) - 1) * Real.pi / (2 * (m : ℝ))))) =ᶠ[atTop]
          fun m : ℕ ↦ chebyshevModeSum m l z := by
        filter_upwards [eventually_gt_atTop (l + 1)] with m hml
        have hm1 : 1 ≤ m := by omega
        have hml2 : l + 1 < 2 * m := by omega
        exact (chebyshevModeSum_even_two_term hm1 heven hl2 hml2 z).symm
      have hgoal : (1 / Real.pi) * (((-1 : ℝ) ^ l + 1) / (1 - (l : ℝ) ^ 2)) =
          1 / (((l : ℝ) + 1) * Real.pi) - 1 / (((l : ℝ) - 1) * Real.pi) := by
        rw [heven.neg_one_pow]
        have hsq : 1 - (l : ℝ) ^ 2 = -(((l : ℝ) + 1) * ((l : ℝ) - 1)) := by ring
        rw [hsq]
        field_simp
        ring
      rw [hgoal]
      exact Tendsto.congr' hcongr hdiff
    · have hcongr : (fun _ : ℕ ↦ (0 : ℝ)) =ᶠ[atTop] fun m : ℕ ↦ chebyshevModeSum m l z := by
        filter_upwards [eventually_ge_atTop 1] with m hm
        exact (chebyshevModeSum_odd hm hodd z).symm
      have hlim0 : (1 / Real.pi) *
          (if l = 1 then 0 else ((-1 : ℝ) ^ l + 1) / (1 - (l : ℝ) ^ 2)) = 0 := by
        split_ifs with h1
        · simp
        · rw [hodd.neg_one_pow]; ring
      rw [hlim0]
      exact Tendsto.congr' hcongr tendsto_const_nhds

end

end Papers.arxiv_2310_17039
