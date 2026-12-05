module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaoyu Liu, Xinhua Xiong, "Values and
   recurrence relations for integrals of powers of arctan and logarithm and associated
   Euler-like sums", arXiv:2308.01583, https://arxiv.org/abs/2308.01583. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2308_01583/README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.ArctanSeries
public import PaperLib.Analysis.SpecialFunctions.LogRationalIntegral
public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import Papers.arxiv_2308_01583.Defs

import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Papers.arxiv_2308_01583.ClosedFormIntegrals
import Papers.arxiv_2308_01583.DoubleSeries
import Papers.arxiv_2308_01583.EulerLikeSumsI
import Papers.arxiv_2308_01583.MixedClosedFormIntegrals
import Papers.arxiv_2308_01583.StructureTheorems

/-!
# Euler-Like Sums Involving $h_n$ and $t_n$ (Part II: Theorems `TH4`–`TH5`)

Formalization of Theorems `TH4` and `TH5` and their numerical examples in Section 3 of Xiaoyu Liu
and Xinhua Xiong, *Values and recurrence relations for integrals of powers of arctan and logarithm
and associated Euler-like sums* (`1-6.05.tex`, `arXiv:2308.01583v1`,
lines 930–1076; public-domain dedication `CC0 1.0`).
-/

@[expose] public section

namespace Papers.arxiv_2308_01583

open Filter MeasureTheory Set PaperLib
open scoped Topology

/-! ### Theorem `\label{TH4}` (`\eqref{EQTH4.1}`, `\eqref{EQTH4.2}`, Lines 930–1006) -/

private lemma hasSum_TH4_oddHarmonic (m : ℕ) :
    HasSum (fun n : ℕ ↦ (-1 : ℝ) ^ (n + 1) * Harmonic.oddHarmonic (n + 1) 1 /
      (((n : ℝ) + 1) * (2 * (n : ℝ) + (m : ℝ) + 3) ^ 2)) (paperI (m + 2) 2 1 0) := by
  refine (hasSum_oddHarmonic_arctan_sq_integral m 1).congr_fun fun n ↦ ?_
  push_cast; simp only [Nat.factorial_one, Nat.cast_one, mul_one]

private lemma hasSum_TH4_1_milgram (k : ℕ) :
    HasSum (fun n : ℕ ↦ (-1 : ℝ) ^ (n + 1) * Real.milgramConst n 1 /
      (2 * ((n : ℝ) + 1) * (2 * (n : ℝ) + 2 * (k : ℝ) + 3) ^ 2)) (paperI (2 * k + 2) 2 1 0) :=
  hasSum_milgram_one_of_oddHarmonic (fun _ ↦ by positivity)
    (by simpa using hasSum_TH4_oddHarmonic (2 * k))

/-- Theorem `\label{TH4}`, equation `\eqref{EQTH4.1}` (`1-6.05.tex`, lines 931–951):
for all $k \in \mathbb{N}$,
$$\sum_{n=0}^\infty \frac{(-1)^{n+1} h_{n+1}}{(n + 1)(2n + 2k + 3)^2}
  = \sum_{n=0}^\infty \frac{(-1)^{n+1} t_n(1)}{2(n + 1)(2n + 2k + 3)^2}
  = I(2k + 2, 2, 1, 0).$$ -/
theorem theorem_TH4_1 (k : ℕ) :
    (∑' n : ℕ,
      (-1 : ℝ) ^ (n + 1) * Harmonic.oddHarmonic (n + 1) 1 /
        (((n : ℝ) + 1) * (2 * (n : ℝ) + 2 * (k : ℝ) + 3) ^ 2)) =
      (∑' n : ℕ,
        (-1 : ℝ) ^ (n + 1) * Real.milgramConst n 1 /
          (2 * ((n : ℝ) + 1) * (2 * (n : ℝ) + 2 * (k : ℝ) + 3) ^ 2)) ∧
    (∑' n : ℕ,
      (-1 : ℝ) ^ (n + 1) * Real.milgramConst n 1 /
        (2 * ((n : ℝ) + 1) * (2 * (n : ℝ) + 2 * (k : ℝ) + 3) ^ 2)) =
      1 / (2 * (k : ℝ) + 1) *
        (-Real.pi ^ 2 / 16 +
          (k : ℝ) / (2 * (k : ℝ) + 1) *
            (Real.pi ^ 2 / 8 -
              (-1 : ℝ) ^ k * (2 * DirichletBeta.catalanConstant) +
              (-1 : ℝ) ^ k * (Real.pi * Real.log 2 / 2) -
              (∑ j ∈ Finset.Icc 1 k, (-1 : ℝ) ^ (j + 1) *
                ((Real.pi +
                    fracHarmonic ((2 * (k : ℝ) - 2 * (j : ℝ) - 1) / 4) -
                    fracHarmonic ((2 * (k : ℝ) - 2 * (j : ℝ) + 1) / 4)) /
                  (2 + 2 * (k : ℝ) - 2 * (j : ℝ))))) -
          2 *
            ((∑ j ∈ Finset.Icc 1 k,
                (-1 : ℝ) ^ (j + 1) / (64 * ((k : ℝ) + 1 - (j : ℝ)) ^ 2) *
                  (-4 * Real.pi +
                    4 * Real.polygamma 0 ((2 * (k : ℝ) + 5 - 2 * (j : ℝ)) / 4) -
                    4 * Real.polygamma 0 ((2 * (k : ℝ) + 3 - 2 * (j : ℝ)) / 4) -
                    2 * ((k : ℝ) + 1 - (j : ℝ)) *
                      (Real.polygamma 1 ((2 * (k : ℝ) + 5 - 2 * (j : ℝ)) / 4) -
                        Real.polygamma 1 ((2 * (k : ℝ) + 3 - 2 * (j : ℝ)) / 4)))) +
              (-1 : ℝ) ^ k / 96 *
                (3 * Real.pi ^ 3 + 6 * Real.pi * (Real.log 2) ^ 2 - 192 * paperW3)) +
          2 *
            ((∑ j ∈ Finset.Icc 1 k, (-1 : ℝ) ^ (j + 1) *
                ((Real.pi +
                    fracHarmonic ((2 * (k : ℝ) - 1 - 2 * (j : ℝ)) / 4) -
                    fracHarmonic ((2 * (k : ℝ) + 1 - 2 * (j : ℝ)) / 4)) /
                  (8 * ((k : ℝ) + 1 - (j : ℝ))))) +
              (-1 : ℝ) ^ k / 8 * (4 * DirichletBeta.catalanConstant - Real.pi * Real.log 2))) := by
  rw [(by simpa using hasSum_TH4_oddHarmonic (2 * k) : HasSum _ _).tsum_eq,
    (hasSum_TH4_1_milgram k).tsum_eq, lemma_PTH4_even k]
  refine ⟨rfl, ?_⟩
  congr 1
  have hsum :
      (∑ j ∈ Finset.Icc 1 k,
        (-1 : ℝ) ^ (j + 1) / (64 * ((k : ℝ) + 1 - (j : ℝ)) ^ 2) *
          (-4 * Real.pi +
            4 * Real.polygamma 0 ((2 * (k : ℝ) + 5 - 2 * (j : ℝ)) / 4) -
            4 * Real.polygamma 0 ((2 * (k : ℝ) + 3 - 2 * (j : ℝ)) / 4) -
            2 * ((k : ℝ) + 1 - (j : ℝ)) *
              Real.polygamma 1 ((2 * (k : ℝ) + 5 - 2 * (j : ℝ)) / 4) +
            2 * ((k : ℝ) + 1 - (j : ℝ)) *
              Real.polygamma 1 ((2 * (k : ℝ) + 3 - 2 * (j : ℝ)) / 4))) =
      ∑ j ∈ Finset.Icc 1 k,
        (-1 : ℝ) ^ (j + 1) / (64 * ((k : ℝ) + 1 - (j : ℝ)) ^ 2) *
          (-4 * Real.pi +
            4 * Real.polygamma 0 ((2 * (k : ℝ) + 5 - 2 * (j : ℝ)) / 4) -
            4 * Real.polygamma 0 ((2 * (k : ℝ) + 3 - 2 * (j : ℝ)) / 4) -
            2 * ((k : ℝ) + 1 - (j : ℝ)) *
              (Real.polygamma 1 ((2 * (k : ℝ) + 5 - 2 * (j : ℝ)) / 4) -
                Real.polygamma 1 ((2 * (k : ℝ) + 3 - 2 * (j : ℝ)) / 4))) :=
    Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hsum]; ring

/-- Counterexample at $k = 2$ showing that the shifted denominator $2(n + 1)(2n + 2k - 1)^2$
printed on line 933 (and line 998) disagrees with $I(6, 2, 1, 0)$. -/
theorem theorem_TH4_1_source_denom_ne_two :
    (∑' n : ℕ,
      (-1 : ℝ) ^ (n + 1) * Real.milgramConst n 1 /
        (2 * ((n : ℝ) + 1) * (2 * (n : ℝ) + 3) ^ 2)) ≠
      paperI 6 2 1 0 := by
  have h0 :
      (∑' n : ℕ,
        (-1 : ℝ) ^ (n + 1) * Real.milgramConst n 1 /
          (2 * ((n : ℝ) + 1) * (2 * (n : ℝ) + 3) ^ 2)) =
        paperI 2 2 1 0 :=
    (tsum_congr fun n ↦ by push_cast; ring).trans (hasSum_TH4_1_milgram 0).tsum_eq
  rw [h0]; exact paperI_add_ne_of_lt (by decide : 0 < 4) 2 1 0 (by decide)

private lemma hasSum_TH4_2_milgram (k : ℕ) :
    HasSum (fun n : ℕ ↦ (-1 : ℝ) ^ (n + 1) * Real.milgramConst n 1 /
      (2 * ((n : ℝ) + 1) * (2 * (n : ℝ) + 2 * (k : ℝ) + 4) ^ 2)) (paperI (2 * k + 3) 2 1 0) :=
  hasSum_milgram_one_of_oddHarmonic (fun _ ↦ by positivity)
    (by convert hasSum_TH4_oddHarmonic (2 * k + 1) using 3; push_cast; ring)

/-- Theorem `\label{TH4}`, equation `\eqref{EQTH4.2}` (`1-6.05.tex`, lines 953–969):
for all $k \in \mathbb{N}$,
$$\sum_{n=0}^\infty \frac{(-1)^{n+1} h_{n+1}}{(n + 1)(2n + 2k + 4)^2}
  = \sum_{n=0}^\infty \frac{(-1)^{n+1} t_n(1)}{2(n + 1)(2n + 2k + 4)^2}
  = I(2k + 3, 2, 1, 0).$$ -/
theorem theorem_TH4_2 (k : ℕ) :
    (∑' n : ℕ,
      (-1 : ℝ) ^ (n + 1) * Harmonic.oddHarmonic (n + 1) 1 /
        (((n : ℝ) + 1) * (2 * (n : ℝ) + 2 * (k : ℝ) + 4) ^ 2)) =
      (∑' n : ℕ,
        (-1 : ℝ) ^ (n + 1) * Real.milgramConst n 1 /
          (2 * ((n : ℝ) + 1) * (2 * (n : ℝ) + 2 * (k : ℝ) + 4) ^ 2)) ∧
    (∑' n : ℕ,
      (-1 : ℝ) ^ (n + 1) * Real.milgramConst n 1 /
        (2 * ((n : ℝ) + 1) * (2 * (n : ℝ) + 2 * (k : ℝ) + 4) ^ 2)) =
      1 / (2 * ((k : ℝ) + 1)) *
        (-Real.pi ^ 2 / 16 +
          (2 * (k : ℝ) + 1) / (4 * ((k : ℝ) + 1)) *
            (Real.pi ^ 2 / 8 -
              (∑ j ∈ Finset.Icc 1 (k + 1), (-1 : ℝ) ^ (j + 1) *
                ((Real.pi +
                    fracHarmonic (((k : ℝ) - (j : ℝ)) / 2) -
                    fracHarmonic (((k : ℝ) - (j : ℝ) + 1) / 2)) /
                  (2 * (k : ℝ) - 2 * (j : ℝ) + 3))) -
              (-1 : ℝ) ^ (k + 1) * Real.pi ^ 2 / 8) -
          2 *
            ((∑ j ∈ Finset.Icc 1 (k + 1),
                (-1 : ℝ) ^ (j + 1) / (16 * (2 * (k : ℝ) + 3 - 2 * (j : ℝ)) ^ 2) *
                  (-4 * Real.pi +
                    4 * Real.polygamma 0 (((k : ℝ) + 3 - (j : ℝ)) / 2) -
                    4 * Real.polygamma 0 (((k : ℝ) + 2 - (j : ℝ)) / 2) -
                    (2 * (k : ℝ) + 3 - 2 * (j : ℝ)) *
                      (Real.polygamma 1 (((k : ℝ) + 3 - (j : ℝ)) / 2) -
                        Real.polygamma 1 (((k : ℝ) + 2 - (j : ℝ)) / 2)))) +
              (-1 : ℝ) ^ (k + 1) / 16 *
                (-4 * DirichletBeta.catalanConstant * Real.pi + 7 * (riemannZeta 3).re)) +
          2 *
            ((∑ j ∈ Finset.Icc 1 (k + 1), (-1 : ℝ) ^ (j + 1) *
                ((Real.pi +
                    fracHarmonic (((k : ℝ) - (j : ℝ)) / 2) -
                    fracHarmonic (((k : ℝ) + 1 - (j : ℝ)) / 2)) /
                  (4 * (2 * (k : ℝ) + 3 - 2 * (j : ℝ))))) +
              (-1 : ℝ) ^ (k + 1) * (Real.pi ^ 2 / 32))) := by
  rw [(by convert hasSum_TH4_oddHarmonic (2 * k + 1) using 3; push_cast; ring :
        HasSum _ _).tsum_eq,
    (hasSum_TH4_2_milgram k).tsum_eq, lemma_PTH4_odd k]
  refine ⟨rfl, ?_⟩
  congr 1
  have hsum :
      (∑ j ∈ Finset.Icc 1 (k + 1),
        (-1 : ℝ) ^ (j + 1) / (16 * (2 * (k : ℝ) + 3 - 2 * (j : ℝ)) ^ 2) *
          (-4 * Real.pi +
            4 * Real.polygamma 0 (((k : ℝ) + 3 - (j : ℝ)) / 2) -
            4 * Real.polygamma 0 (((k : ℝ) + 2 - (j : ℝ)) / 2) -
            (2 * (k : ℝ) + 3 - 2 * (j : ℝ)) *
              Real.polygamma 1 (((k : ℝ) + 3 - (j : ℝ)) / 2) +
            (2 * (k : ℝ) + 3 - 2 * (j : ℝ)) *
              Real.polygamma 1 (((k : ℝ) + 2 - (j : ℝ)) / 2))) =
      ∑ j ∈ Finset.Icc 1 (k + 1),
        (-1 : ℝ) ^ (j + 1) / (16 * (2 * (k : ℝ) + 3 - 2 * (j : ℝ)) ^ 2) *
          (-4 * Real.pi +
            4 * Real.polygamma 0 (((k : ℝ) + 3 - (j : ℝ)) / 2) -
            4 * Real.polygamma 0 (((k : ℝ) + 2 - (j : ℝ)) / 2) -
            (2 * (k : ℝ) + 3 - 2 * (j : ℝ)) *
              (Real.polygamma 1 (((k : ℝ) + 3 - (j : ℝ)) / 2) -
                Real.polygamma 1 (((k : ℝ) + 2 - (j : ℝ)) / 2))) :=
    Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hsum]

/-- Counterexample at $k = 2$ showing that the shifted denominator $2(n + 1)(2n + 2k)^2$
printed on line 955 (and line 1002) disagrees with $I(7, 2, 1, 0)$. -/
theorem theorem_TH4_2_source_denom_ne_two :
    (∑' n : ℕ,
      (-1 : ℝ) ^ (n + 1) * Real.milgramConst n 1 /
        (2 * ((n : ℝ) + 1) * (2 * (n : ℝ) + 4) ^ 2)) ≠
      paperI 7 2 1 0 := by
  have h0 :
      (∑' n : ℕ,
        (-1 : ℝ) ^ (n + 1) * Real.milgramConst n 1 /
          (2 * ((n : ℝ) + 1) * (2 * (n : ℝ) + 4) ^ 2)) =
        paperI 3 2 1 0 :=
    (tsum_congr fun n ↦ by push_cast; ring).trans (hasSum_TH4_2_milgram 0).tsum_eq
  rw [h0]; exact paperI_add_ne_of_lt (by decide : 1 < 5) 2 1 0 (by decide)

/-- Example of Theorem `\label{TH4}` (`\eqref{EQTH4.1}`, $k = 1$, lines 989–993). -/
theorem example_TH4_1_one :
    (∑' n : ℕ, (-1 : ℝ) ^ (n + 1) * Harmonic.oddHarmonic (n + 1) 1 /
        (((n : ℝ) + 1) * (2 * (n : ℝ) + 5) ^ 2)) =
      1 / 144 * (-88 + 32 * DirichletBeta.catalanConstant + 3 * Real.pi ^ 3 - Real.pi ^ 2 +
        Real.pi * (20 + 6 * (Real.log 2) ^ 2 + Real.log 16) - 192 * paperW3) ∧
    (∑' n : ℕ, (-1 : ℝ) ^ (n + 1) * Real.milgramConst n 1 /
        (2 * ((n : ℝ) + 1) * (2 * (n : ℝ) + 5) ^ 2)) =
      1 / 144 * (-88 + 32 * DirichletBeta.catalanConstant + 3 * Real.pi ^ 3 - Real.pi ^ 2 +
        Real.pi * (20 + 6 * (Real.log 2) ^ 2 + Real.log 16) - 192 * paperW3) := by
  refine eq_and_eq_of_rel (tsum_congr fun n ↦ by push_cast; ring) (theorem_TH4_1 1).1
    (tsum_congr fun n ↦ by push_cast; ring) (theorem_TH4_1 1).2 ?_
  simp only [Nat.cast_one, Finset.Icc_self, Finset.sum_singleton, pow_one, mul_one]
  norm_num
  simp only [← Real.polygamma_zero, ← neg_div]
  rw [eq_add_of_sub_eq fracHarmonic_neg_quarter_sub_quarter,
    eq_add_of_sub_eq polygamma_zero_five_quarter_sub_three_quarter,
    eq_add_of_sub_eq polygamma_one_five_quarter_sub_three_quarter,
    show Real.log 16 = 4 * Real.log 2 by
      rw [show (16 : ℝ) = (2 : ℝ) ^ 4 by norm_num, Real.log_pow 2 4]; norm_num]
  ring

/-- Example of Theorem `\label{TH4}` (`\eqref{EQTH4.2}`, $k = 1$, lines 994–996). -/
theorem example_TH4_2_one :
    (∑' n : ℕ, (-1 : ℝ) ^ (n + 1) * Harmonic.oddHarmonic (n + 1) 1 /
        (((n : ℝ) + 1) * (2 * (n : ℝ) + 6) ^ 2)) =
      1 / 288 * (-26 + 2 * Real.pi * (-19 + 18 * DirichletBeta.catalanConstant + 2 * Real.pi) +
        104 * Real.log 2 - 63 * (riemannZeta 3).re) ∧
    (∑' n : ℕ, (-1 : ℝ) ^ (n + 1) * Real.milgramConst n 1 /
        (2 * ((n : ℝ) + 1) * (2 * (n : ℝ) + 6) ^ 2)) =
      1 / 288 * (-26 + 2 * Real.pi * (-19 + 18 * DirichletBeta.catalanConstant + 2 * Real.pi) +
        104 * Real.log 2 - 63 * (riemannZeta 3).re) := by
  refine eq_and_eq_of_rel (tsum_congr fun n ↦ by push_cast; ring) (theorem_TH4_2 1).1
    (tsum_congr fun n ↦ by push_cast; ring) (theorem_TH4_2 1).2 ?_
  simp only [Nat.cast_one, show (1 : ℕ) + 1 = 2 by decide,
    Finset.sum_Icc_succ_top (by decide : 1 ≤ 2), Finset.Icc_self, Finset.sum_singleton]
  norm_num
  simp only [← Real.polygamma_zero, ← neg_div]
  rw [fracHarmonic_one_half, fracHarmonic_neg_half,
    eq_add_of_sub_eq polygamma_zero_three_half_sub_one,
    eq_add_of_sub_eq polygamma_zero_one_sub_half,
    polygamma_one_three_half, Real.polygamma_one_one_half]
  ring

/-- Example of Theorem `\label{TH4}` (`\eqref{EQTH4.1}`, $k = 2$, lines 998–1001). -/
theorem example_TH4_1_two :
    (∑' n : ℕ, (-1 : ℝ) ^ (n + 1) * Harmonic.oddHarmonic (n + 1) 1 /
        (((n : ℝ) + 1) * (2 * (n : ℝ) + 7) ^ 2)) =
      1 / 3600 * (1652 - 936 * DirichletBeta.catalanConstant - 45 * Real.pi ^ 3 - 9 * Real.pi ^ 2 -
        18 * Real.pi * (14 + 5 * (Real.log 2) ^ 2 + Real.log 4) + 2880 * paperW3) ∧
    (∑' n : ℕ, (-1 : ℝ) ^ (n + 1) * Real.milgramConst n 1 /
        (2 * ((n : ℝ) + 1) * (2 * (n : ℝ) + 7) ^ 2)) =
      1 / 3600 * (1652 - 936 * DirichletBeta.catalanConstant - 45 * Real.pi ^ 3 - 9 * Real.pi ^ 2 -
        18 * Real.pi * (14 + 5 * (Real.log 2) ^ 2 + Real.log 4) + 2880 * paperW3) := by
  refine eq_and_eq_of_rel (tsum_congr fun n ↦ by push_cast; ring) (theorem_TH4_1 2).1
    (tsum_congr fun n ↦ by push_cast; ring) (theorem_TH4_1 2).2 ?_
  simp only [Nat.cast_ofNat, Finset.sum_Icc_succ_top (by decide : 1 ≤ 2),
    Finset.Icc_self, Finset.sum_singleton]
  norm_num
  simp only [← Real.polygamma_zero, ← neg_div]
  rw [eq_add_of_sub_eq fracHarmonic_neg_quarter_sub_quarter,
    eq_add_of_sub_eq fracHarmonic_quarter_sub_three_quarter,
    eq_add_of_sub_eq polygamma_zero_seven_quarter_sub_five_quarter,
    eq_add_of_sub_eq polygamma_zero_five_quarter_sub_three_quarter,
    eq_add_of_sub_eq polygamma_one_seven_quarter_sub_five_quarter,
    eq_add_of_sub_eq polygamma_one_five_quarter_sub_three_quarter,
    show Real.log 4 = 2 * Real.log 2 by
      rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, Real.log_pow 2 2]; norm_num]
  ring

/-- Example of Theorem `\label{TH4}` (`\eqref{EQTH4.2}`, $k = 2$, lines 1002–1004). -/
theorem example_TH4_2_two :
    (∑' n : ℕ, (-1 : ℝ) ^ (n + 1) * Harmonic.oddHarmonic (n + 1) 1 /
        (((n : ℝ) + 1) * (2 * (n : ℝ) + 8) ^ 2)) =
      (1602 + (1932 - 1800 * DirichletBeta.catalanConstant - 305 * Real.pi) * Real.pi -
        5064 * Real.log 2 + 3150 * (riemannZeta 3).re) / 21600 ∧
    (∑' n : ℕ, (-1 : ℝ) ^ (n + 1) * Real.milgramConst n 1 /
        (2 * ((n : ℝ) + 1) * (2 * (n : ℝ) + 8) ^ 2)) =
      (1602 + (1932 - 1800 * DirichletBeta.catalanConstant - 305 * Real.pi) * Real.pi -
        5064 * Real.log 2 + 3150 * (riemannZeta 3).re) / 21600 := by
  refine eq_and_eq_of_rel (tsum_congr fun n ↦ by push_cast; ring) (theorem_TH4_2 2).1
    (tsum_congr fun n ↦ by push_cast; ring) (theorem_TH4_2 2).2 ?_
  simp only [Nat.cast_ofNat, show (2 : ℕ) + 1 = 3 by decide,
    Finset.sum_Icc_succ_top (by decide : 1 ≤ 3),
    Finset.sum_Icc_succ_top (by decide : 1 ≤ 2), Finset.Icc_self, Finset.sum_singleton]
  norm_num
  simp only [← Real.polygamma_zero, ← neg_div]
  rw [fracHarmonic_one, fracHarmonic_one_half, fracHarmonic_neg_half,
    eq_add_of_sub_eq polygamma_zero_two_sub_three_half,
    eq_add_of_sub_eq polygamma_zero_three_half_sub_one,
    eq_add_of_sub_eq polygamma_zero_one_sub_half, polygamma_one_two, polygamma_one_three_half,
    Real.polygamma_one_one_half]
  ring

/-! ### Theorem `\label{TH5}` (`\eqref{EQTH5}`, Lines 1009–1076) -/

private lemma hasSum_TH5_milgram (k : ℕ) :
    HasSum (fun z : ℕ × ℕ ↦ (-1 : ℝ) ^ (z.1 + z.2 + 1) * Real.milgramConst z.1 1 /
      (2 * ((z.1 : ℝ) + 1) * (2 * (z.1 : ℝ) + 2 * (z.2 : ℝ) + 2 * (k : ℝ) + 3) ^ 2))
      (paperI (2 * k + 2) 2 1 1) := by
  refine ((Equiv.prodComm ℕ ℕ).hasSum_iff.mpr
    (hasSum_doubleSeriesTerm_of_r_eq_one (a := 2 * k + 2) (p := 2) (q := 1)
      (by decide) (by omega) le_rfl)).congr_fun fun z ↦ ?_
  dsimp only [Function.comp_apply, Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap]
  rw [doubleSeriesTerm_def, show (1 : ℕ).factorial = 1 by decide,
    show 2 - 1 = 1 by decide, show 1 + 1 = 2 by decide]
  push_cast
  have hg3 : Real.Gamma ((2 : ℝ) + 1) = 2 := by
    rw [show (2 : ℝ) + 1 = ((2 : ℕ) : ℝ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]
    norm_num [Nat.factorial]
  have hg_j : Real.Gamma (1 + (z.2 : ℝ)) = (z.2.factorial : ℝ) := by
    rw [add_comm, Real.Gamma_nat_eq_factorial]
  have hj : (z.2.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero z.2)
  rw [hg3, hg_j, Real.Gamma_one, mul_one (z.2.factorial : ℝ),
    mul_div_cancel_right₀ ((-1 : ℝ) ^ z.2) hj,
    show z.1 + z.2 + 1 = 1 + z.2 + z.1 by omega, pow_add (-1 : ℝ) (1 + z.2) z.1,
    pow_add (-1 : ℝ) 1 z.2,
    show 2 * (k : ℝ) + 2 + 2 * (z.2 : ℝ) + 2 * (z.1 : ℝ) + 1 =
      2 * (z.1 : ℝ) + 2 * (z.2 : ℝ) + 2 * (k : ℝ) + 3 by ring,
    show (z.1 : ℝ) + 2 / 2 = (z.1 : ℝ) + 1 by ring,
    mul_assoc (2 : ℝ) ((z.1 : ℝ) + 1),
    div_mul_eq_div_div
      ((-1 : ℝ) ^ 1 * (-1 : ℝ) ^ z.2 * (-1 : ℝ) ^ z.1 * Real.milgramConst z.1 1) 2]
  ring

private lemma hasSum_TH5_oddHarmonic (k : ℕ) :
    HasSum (fun z : ℕ × ℕ ↦ (-1 : ℝ) ^ (z.1 + 1 + z.2) * Harmonic.oddHarmonic (z.1 + 1) 1 /
      (((z.1 : ℝ) + 1) * (2 * (z.2 : ℝ) + 2 * (z.1 : ℝ) + 2 * (k : ℝ) + 3) ^ 2))
      (paperI (2 * k + 2) 2 1 1) := by
  refine (hasSum_TH5_milgram k).congr_fun fun z ↦ ?_
  rw [Real.milgramConst_one_right, show z.1 + 1 + z.2 = z.1 + z.2 + 1 by omega]
  have hn1 : (z.1 : ℝ) + 1 ≠ 0 := by positivity
  have hden : (2 * (z.1 : ℝ) + 2 * (z.2 : ℝ) + 2 * (k : ℝ) + 3) ^ 2 ≠ 0 := by positivity
  rw [show 2 * (z.2 : ℝ) + 2 * (z.1 : ℝ) + 2 * (k : ℝ) + 3 =
    2 * (z.1 : ℝ) + 2 * (z.2 : ℝ) + 2 * (k : ℝ) + 3 by ring]
  field_simp [hn1, hden]

/-- Theorem `\label{TH5}`, equation `\eqref{EQTH5}` (`1-6.05.tex`, lines 1010–1036):
for all $k \in \mathbb{N}$,
$$\sum_{(n, j) \in \mathbb{N} \times \mathbb{N}}
    \frac{(-1)^{n+1+j} h_{n+1}}{(n + 1)(2j + 2n + 2k + 3)^2}
  = \sum_{(n, j) \in \mathbb{N} \times \mathbb{N}}
    \frac{(-1)^{n+j+1} t_n(1)}{2(n + 1)(2n + 2j + 2k + 3)^2}
  = I(2k + 2, 2, 1, 1).$$ -/
theorem theorem_TH5 (k : ℕ) :
    (∑' z : ℕ × ℕ,
      (-1 : ℝ) ^ (z.1 + 1 + z.2) * Harmonic.oddHarmonic (z.1 + 1) 1 /
        (((z.1 : ℝ) + 1) * (2 * (z.2 : ℝ) + 2 * (z.1 : ℝ) + 2 * (k : ℝ) + 3) ^ 2)) =
      (∑' z : ℕ × ℕ,
        (-1 : ℝ) ^ (z.1 + z.2 + 1) * Real.milgramConst z.1 1 /
          (2 * ((z.1 : ℝ) + 1) * (2 * (z.1 : ℝ) + 2 * (z.2 : ℝ) + 2 * (k : ℝ) + 3) ^ 2)) ∧
    (∑' z : ℕ × ℕ,
      (-1 : ℝ) ^ (z.1 + z.2 + 1) * Real.milgramConst z.1 1 /
        (2 * ((z.1 : ℝ) + 1) * (2 * (z.1 : ℝ) + 2 * (z.2 : ℝ) + 2 * (k : ℝ) + 3) ^ 2)) =
      (∑ j ∈ Finset.Icc 1 k,
        (-1 : ℝ) ^ (j + 1) / (2 * (k : ℝ) - 2 * (j : ℝ) + 1) *
          (-Real.pi ^ 2 / 16 +
            ((k : ℝ) - (j : ℝ)) / (2 * (k : ℝ) - 2 * (j : ℝ) + 1) *
              (Real.pi ^ 2 / 8 -
                (-1 : ℝ) ^ (k - j) * (2 * DirichletBeta.catalanConstant) +
                (-1 : ℝ) ^ (k - j) / 2 * Real.pi * Real.log 2 -
                ∑ j' ∈ Finset.Icc 1 (k - j), (-1 : ℝ) ^ (j' + 1) *
                  ((Real.pi +
                      fracHarmonic ((2 * (k : ℝ) - 2 * (j : ℝ) - 2 * (j' : ℝ) - 1) / 4) -
                      fracHarmonic ((2 * (k : ℝ) - 2 * (j : ℝ) - 2 * (j' : ℝ) + 1) / 4)) /
                    (2 * (k : ℝ) + 2 - 2 * (j : ℝ) - 2 * (j' : ℝ)))) -
            2 *
              ((∑ j' ∈ Finset.Icc 1 (k - j),
                  (-1 : ℝ) ^ (j' + 1) / (64 * ((k : ℝ) + 1 - (j : ℝ) - (j' : ℝ)) ^ 2) *
                    (-4 * Real.pi +
                      4 * Real.polygamma 0 ((2 * (k : ℝ) + 5 - 2 * (j : ℝ) - 2 * (j' : ℝ)) / 4) -
                      4 * Real.polygamma 0 ((2 * (k : ℝ) + 3 - 2 * (j : ℝ) - 2 * (j' : ℝ)) / 4) -
                      2 * ((k : ℝ) + 1 - (j : ℝ) - (j' : ℝ)) *
                        (Real.polygamma 1 ((2 * (k : ℝ) + 5 - 2 * (j : ℝ) - 2 * (j' : ℝ)) / 4) -
                          Real.polygamma 1
                            ((2 * (k : ℝ) + 3 - 2 * (j : ℝ) - 2 * (j' : ℝ)) / 4)))) +
                (-1 : ℝ) ^ (k - j) / 96 *
                  (3 * Real.pi ^ 3 + 6 * Real.pi * (Real.log 2) ^ 2 - 192 * paperW3)) +
            2 *
              ((∑ j' ∈ Finset.Icc 1 (k - j), (-1 : ℝ) ^ (j' + 1) *
                  ((Real.pi +
                      fracHarmonic ((2 * (k : ℝ) - 1 - 2 * (j : ℝ) - 2 * (j' : ℝ)) / 4) -
                      fracHarmonic ((2 * (k : ℝ) + 1 - 2 * (j : ℝ) - 2 * (j' : ℝ)) / 4)) /
                    (8 * ((k : ℝ) + 1 - (j : ℝ) - (j' : ℝ))))) +
                (-1 : ℝ) ^ (k - j) *
                  ((4 * DirichletBeta.catalanConstant - Real.pi * Real.log 2) / 8)))) +
        (-1 : ℝ) ^ k / 48 *
          (-3 * DirichletBeta.catalanConstant * Real.pi ^ 2 +
            24 * (DirichletBeta.dirichletBeta 4).re) := by
  rw [(hasSum_TH5_oddHarmonic k).tsum_eq, (hasSum_TH5_milgram k).tsum_eq, lemma_PTH5 k]
  refine ⟨rfl, ?_⟩
  congr 1
  · refine Finset.sum_congr rfl fun j _ ↦ ?_; congr 1
    have hinner :
        (∑ j' ∈ Finset.Icc 1 (k - j),
          (-1 : ℝ) ^ (j' + 1) / (64 * ((k : ℝ) + 1 - (j : ℝ) - (j' : ℝ)) ^ 2) *
            (-4 * Real.pi +
              4 * Real.polygamma 0 ((2 * (k : ℝ) + 5 - 2 * (j : ℝ) - 2 * (j' : ℝ)) / 4) -
              4 * Real.polygamma 0 ((2 * (k : ℝ) + 3 - 2 * (j : ℝ) - 2 * (j' : ℝ)) / 4) -
              2 * ((k : ℝ) + 1 - (j : ℝ) - (j' : ℝ)) *
                Real.polygamma 1 ((2 * (k : ℝ) + 5 - 2 * (j : ℝ) - 2 * (j' : ℝ)) / 4) +
              2 * ((k : ℝ) + 1 - (j : ℝ) - (j' : ℝ)) *
                Real.polygamma 1 ((2 * (k : ℝ) + 3 - 2 * (j : ℝ) - 2 * (j' : ℝ)) / 4))) =
        ∑ j' ∈ Finset.Icc 1 (k - j),
          (-1 : ℝ) ^ (j' + 1) / (64 * ((k : ℝ) + 1 - (j : ℝ) - (j' : ℝ)) ^ 2) *
            (-4 * Real.pi +
              4 * Real.polygamma 0 ((2 * (k : ℝ) + 5 - 2 * (j : ℝ) - 2 * (j' : ℝ)) / 4) -
              4 * Real.polygamma 0 ((2 * (k : ℝ) + 3 - 2 * (j : ℝ) - 2 * (j' : ℝ)) / 4) -
              2 * ((k : ℝ) + 1 - (j : ℝ) - (j' : ℝ)) *
                (Real.polygamma 1 ((2 * (k : ℝ) + 5 - 2 * (j : ℝ) - 2 * (j' : ℝ)) / 4) -
                  Real.polygamma 1 ((2 * (k : ℝ) + 3 - 2 * (j : ℝ) - 2 * (j' : ℝ)) / 4))) :=
      Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hinner]
  · ring

/-- Counterexample at $k = 2$ showing that the shifted denominator
$2(n + 1)(2n + 2j + 2k - 1)^2$ printed on line 1012 (and line 1056) disagrees with
$I(6, 2, 1, 1)$. -/
theorem theorem_TH5_source_denom_ne_two :
    (∑' z : ℕ × ℕ,
      (-1 : ℝ) ^ (z.1 + z.2 + 1) * Real.milgramConst z.1 1 /
        (2 * ((z.1 : ℝ) + 1) * (2 * (z.1 : ℝ) + 2 * (z.2 : ℝ) + 3) ^ 2)) ≠
      paperI 6 2 1 1 := by
  have h0 :
      (∑' z : ℕ × ℕ,
        (-1 : ℝ) ^ (z.1 + z.2 + 1) * Real.milgramConst z.1 1 /
          (2 * ((z.1 : ℝ) + 1) * (2 * (z.1 : ℝ) + 2 * (z.2 : ℝ) + 3) ^ 2)) =
        paperI 2 2 1 1 :=
    (tsum_congr fun z ↦ by push_cast; ring).trans (hasSum_TH5_milgram 0).tsum_eq
  rw [h0]; exact paperI_add_ne_of_lt (by decide : 0 < 4) 2 1 1 (by decide)

/-- Corrected Example of Theorem `\label{TH5}` at $k = 1$ (lines 1055–1060, with `12288 * paperW3`
instead of printed `1228 * paperW3`). -/
theorem example_TH5_one :
    (∑' z : ℕ × ℕ,
      (-1 : ℝ) ^ (z.1 + 1 + z.2) * Harmonic.oddHarmonic (z.1 + 1) 1 /
        (((z.1 : ℝ) + 1) * (2 * (z.2 : ℝ) + 2 * (z.1 : ℝ) + 5) ^ 2)) =
      1 / 3072 * (192 * DirichletBeta.catalanConstant * (16 + Real.pi ^ 2) -
        64 * (3 * Real.pi ^ 3 + 3 * Real.pi ^ 2 +
          6 * Real.pi * Real.log 2 * (2 + Real.log 2)) -
        1536 * (DirichletBeta.dirichletBeta 4).re + 12288 * paperW3) ∧
    (∑' z : ℕ × ℕ,
      (-1 : ℝ) ^ (z.1 + z.2 + 1) * Real.milgramConst z.1 1 /
        (2 * ((z.1 : ℝ) + 1) * (2 * (z.1 : ℝ) + 2 * (z.2 : ℝ) + 5) ^ 2)) =
      1 / 3072 * (192 * DirichletBeta.catalanConstant * (16 + Real.pi ^ 2) -
        64 * (3 * Real.pi ^ 3 + 3 * Real.pi ^ 2 +
          6 * Real.pi * Real.log 2 * (2 + Real.log 2)) -
        1536 * (DirichletBeta.dirichletBeta 4).re + 12288 * paperW3) := by
  refine eq_and_eq_of_rel (tsum_congr fun z ↦ by push_cast; ring) (theorem_TH5 1).1
    (tsum_congr fun z ↦ by push_cast; ring) (theorem_TH5 1).2 ?_
  simp only [Nat.cast_one, Finset.Icc_self, Finset.sum_singleton, sub_self,
    Finset.Icc_eq_empty (by decide : ¬ (1 : ℕ) ≤ 0), Finset.sum_empty, pow_one, mul_one]
  norm_num; ring

/-- Inequality showing that the printed coefficient `1228` on line 1060 of `1-6.05.tex` differs
from the true coefficient `12288` in `example_TH5_one`. -/
theorem example_TH5_one_source_1228_ne :
    (∑' z : ℕ × ℕ,
      (-1 : ℝ) ^ (z.1 + 1 + z.2) * Harmonic.oddHarmonic (z.1 + 1) 1 /
        (((z.1 : ℝ) + 1) * (2 * (z.2 : ℝ) + 2 * (z.1 : ℝ) + 5) ^ 2)) ≠
      1 / 3072 * (192 * DirichletBeta.catalanConstant * (16 + Real.pi ^ 2) -
        64 * (3 * Real.pi ^ 3 + 3 * Real.pi ^ 2 +
          6 * Real.pi * Real.log 2 * (2 + Real.log 2)) -
        1536 * (DirichletBeta.dirichletBeta 4).re + 1228 * paperW3) := by
  rw [example_TH5_one.1]; have hw := paperW3_pos; intro heq; linarith

/-- Corrected Example of Theorem `\label{TH5}` at $k = 2$ (lines 1062–1067, with
`(2n + 2j + 7)^2` and `4608 * dirichletBeta 4` instead of printed `(2n + 2j + 2)^2` and
`4068 * dirichletBeta 4`). -/
theorem example_TH5_two :
    (∑' z : ℕ × ℕ,
      (-1 : ℝ) ^ (z.1 + 1 + z.2) * Harmonic.oddHarmonic (z.1 + 1) 1 /
        (((z.1 : ℝ) + 1) * (2 * (z.2 : ℝ) + 2 * (z.1 : ℝ) + 7) ^ 2)) =
      1 / 9216 * (-64 * DirichletBeta.catalanConstant * (112 + 9 * Real.pi ^ 2) +
        4608 * (DirichletBeta.dirichletBeta 4).re - 5632 +
        256 * (3 * Real.pi ^ 3 + 2 * Real.pi ^ 2 +
          Real.pi * (5 + Real.log 4 * (5 + Real.log 8))) - 49152 * paperW3) ∧
    (∑' z : ℕ × ℕ,
      (-1 : ℝ) ^ (z.1 + z.2 + 1) * Real.milgramConst z.1 1 /
        (2 * ((z.1 : ℝ) + 1) * (2 * (z.1 : ℝ) + 2 * (z.2 : ℝ) + 7) ^ 2)) =
      1 / 9216 * (-64 * DirichletBeta.catalanConstant * (112 + 9 * Real.pi ^ 2) +
        4608 * (DirichletBeta.dirichletBeta 4).re - 5632 +
        256 * (3 * Real.pi ^ 3 + 2 * Real.pi ^ 2 +
          Real.pi * (5 + Real.log 4 * (5 + Real.log 8))) - 49152 * paperW3) := by
  refine eq_and_eq_of_rel (tsum_congr fun z ↦ by push_cast; ring) (theorem_TH5 2).1
    (tsum_congr fun z ↦ by push_cast; ring) (theorem_TH5 2).2 ?_
  simp only [Nat.cast_ofNat, Finset.sum_Icc_succ_top (by decide : 1 ≤ 2),
    Finset.Icc_self, Finset.sum_singleton,
    Finset.Icc_eq_empty (by decide : ¬ (1 : ℕ) ≤ 0), Finset.sum_empty]
  norm_num
  simp only [← Real.polygamma_zero, ← neg_div]
  rw [eq_add_of_sub_eq fracHarmonic_neg_quarter_sub_quarter,
    eq_add_of_sub_eq polygamma_zero_five_quarter_sub_three_quarter,
    eq_add_of_sub_eq polygamma_one_five_quarter_sub_three_quarter,
    show Real.log 4 = 2 * Real.log 2 by
      rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, Real.log_pow 2 2]; norm_num,
    show Real.log 8 = 3 * Real.log 2 by
      rw [show (8 : ℝ) = (2 : ℝ) ^ 3 by norm_num, Real.log_pow 2 3]; norm_num]
  ring

/-- Inequality showing that the printed coefficient `4068` on line 1065 of `1-6.05.tex` differs
from the true coefficient `4608` in `example_TH5_two`. -/
theorem example_TH5_two_source_4068_ne :
    (∑' z : ℕ × ℕ,
      (-1 : ℝ) ^ (z.1 + 1 + z.2) * Harmonic.oddHarmonic (z.1 + 1) 1 /
        (((z.1 : ℝ) + 1) * (2 * (z.2 : ℝ) + 2 * (z.1 : ℝ) + 7) ^ 2)) ≠
      1 / 9216 * (-64 * DirichletBeta.catalanConstant * (112 + 9 * Real.pi ^ 2) +
        4068 * (DirichletBeta.dirichletBeta 4).re - 5632 +
        256 * (3 * Real.pi ^ 3 + 2 * Real.pi ^ 2 +
          Real.pi * (5 + Real.log 4 * (5 + Real.log 8))) - 49152 * paperW3) := by
  rw [example_TH5_two.1]
  have hb := DirichletBeta.dirichletBeta_pos_of_pos (by norm_num : (0 : ℝ) < 4)
  norm_num at hb; intro heq; linarith

/-- Example of Theorem `\label{TH5}` at $k = 3$ (lines 1069–1074). -/
theorem example_TH5_three :
    (∑' z : ℕ × ℕ,
      (-1 : ℝ) ^ (z.1 + 1 + z.2) * Harmonic.oddHarmonic (z.1 + 1) 1 /
        (((z.1 : ℝ) + 1) * (2 * (z.2 : ℝ) + 2 * (z.1 : ℝ) + 9) ^ 2)) =
      1 / 230400 * (-115200 * (DirichletBeta.dirichletBeta 4).re -
        64 * (Real.pi * (752 + Real.pi * (209 + 345 * Real.pi)) +
          1036 * Real.pi * Real.log 2 + 690 * Real.pi * (Real.log 2) ^ 2) +
        192 * (1284 + 7360 * paperW3) +
        64 * DirichletBeta.catalanConstant * (1864 + 225 * Real.pi ^ 2)) ∧
    (∑' z : ℕ × ℕ,
      (-1 : ℝ) ^ (z.1 + z.2 + 1) * Real.milgramConst z.1 1 /
        (2 * ((z.1 : ℝ) + 1) * (2 * (z.1 : ℝ) + 2 * (z.2 : ℝ) + 9) ^ 2)) =
      1 / 230400 * (-115200 * (DirichletBeta.dirichletBeta 4).re -
        64 * (Real.pi * (752 + Real.pi * (209 + 345 * Real.pi)) +
          1036 * Real.pi * Real.log 2 + 690 * Real.pi * (Real.log 2) ^ 2) +
        192 * (1284 + 7360 * paperW3) +
        64 * DirichletBeta.catalanConstant * (1864 + 225 * Real.pi ^ 2)) := by
  refine eq_and_eq_of_rel (tsum_congr fun z ↦ by push_cast; ring) (theorem_TH5 3).1
    (tsum_congr fun z ↦ by push_cast; ring) (theorem_TH5 3).2 ?_
  simp only [Nat.cast_ofNat, Finset.sum_Icc_succ_top (by decide : 1 ≤ 3),
    Finset.sum_Icc_succ_top (by decide : 1 ≤ 2), Finset.Icc_self, Finset.sum_singleton,
    Finset.Icc_eq_empty (by decide : ¬ (1 : ℕ) ≤ 0), Finset.sum_empty]
  norm_num
  simp only [← Real.polygamma_zero, ← neg_div]
  rw [eq_add_of_sub_eq fracHarmonic_neg_quarter_sub_quarter,
    eq_add_of_sub_eq fracHarmonic_quarter_sub_three_quarter,
    eq_add_of_sub_eq polygamma_zero_seven_quarter_sub_five_quarter,
    eq_add_of_sub_eq polygamma_zero_five_quarter_sub_three_quarter,
    eq_add_of_sub_eq polygamma_one_seven_quarter_sub_five_quarter,
    eq_add_of_sub_eq polygamma_one_five_quarter_sub_three_quarter]
  ring

end Papers.arxiv_2308_01583
