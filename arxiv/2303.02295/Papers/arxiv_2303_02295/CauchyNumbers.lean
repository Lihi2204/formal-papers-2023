module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Taekyun Kim, Dae San Kim, Hye Kyung Kim,
   "Some identities on degenerate hyperbolic functions arising from $p$-adic integrals on
   $\mathbb{Z}_p$", arXiv:2303.02295, https://arxiv.org/abs/2303.02295v1. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import PaperLib.Combinatorics.Enumerative.CauchyFirst
public import PaperLib.Combinatorics.Enumerative.DegenerateStirling
public import PaperLib.NumberTheory.Padics.DegenerateExp
public import Mathlib.NumberTheory.Padics.Complex

import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-!
# Cauchy Numbers of the First Kind and $p$-adic Convergence Domain

Formal exponential generating series, rational evaluations, $p$-adic ultrametric convergence on
$0 < \|t\|_p < r_p = p^{-1/(p-1)}$, and counterexamples in $\mathbb{C}_3$ on $0 < \|t\|_3 < 1$
for the Cauchy numbers of the first kind $C_n$. The formal series, rational evaluations, and sharp
$p$-adic convergence identities recall `PaperLib.Combinatorics.Enumerative.CauchyFirst`. All
results are proved using standard Lean axioms.

## Main declarations
- `Papers.arxiv_2303_02295.cauchyFirstSeries`, `Papers.arxiv_2303_02295.cauchyFirst`,
  `Papers.arxiv_2303_02295.cauchyFirst_def`, `Papers.arxiv_2303_02295.map_cauchyFirstSeries`,
  `Papers.arxiv_2303_02295.coeff_cauchyFirstSeries`.
- `Papers.arxiv_2303_02295.daehee_mul_cauchyFirstSeries`,
  `Papers.arxiv_2303_02295.cauchyFirstSeries_mul_daehee`,
  `Papers.arxiv_2303_02295.log_mul_cauchyFirstSeries`.
- `Papers.arxiv_2303_02295.cauchyFirst_zero`, `Papers.arxiv_2303_02295.cauchyFirst_one`,
  `Papers.arxiv_2303_02295.cauchyFirst_two`, `Papers.arxiv_2303_02295.cauchyFirst_three`,
  `Papers.arxiv_2303_02295.cauchyFirst_four`.
- `Papers.arxiv_2303_02295.isBoundedPadic_cauchyFirstSeries`,
  `Papers.arxiv_2303_02295.ultrametricEval_cauchyFirstSeries`,
  `Papers.arxiv_2303_02295.tsum_cauchyFirst_div_factorial`,
  `Papers.arxiv_2303_02295.exists_cauchyFirst_witness_padicComplex_three`,
  `Papers.arxiv_2303_02295.exists_primitive_cube_root_sub_one_log_zero`,
  `Papers.arxiv_2303_02295.cauchyFirstSeries_counterexample_of_norm_lt_one`.

## Source correspondence
Formalizes the Cauchy number definitions and identities in Section 1 of
`main.tex` (`arXiv:2303.02295v1`, lines 124–129).

## Formalization notes
- `main.tex` (lines 124–129) states the generating identity
  $t / \log(1 + t) = \sum_{n=0}^\infty C_n t^n / n!$ on $|t|_p < 1, t \neq 0$ in $\mathbb{C}_p$.
  Over $\mathbb{C}_p$, the series only converges on $|t|_p < p^{-1/(p-1)}$ (and $\log(1 + t)$
  vanishes at $t = \zeta_{p^k} - 1$). Theorem `tsum_cauchyFirst_div_factorial` proves the sharp
  identity on $0 < \|t\|_p < r_p$, `exists_primitive_cube_root_sub_one_log_zero` exhibits
  $s = \zeta_3 - 1 \in \mathbb{C}_3$ with $0 < \|s\|_3 < 1$ and $\log(1 + s) = 0$, and
  `cauchyFirstSeries_counterexample_of_norm_lt_one` exhibits $t \in \mathbb{C}_3$ with $t^3 = 3$
  ($0 < \|t\|_3 < 1$) where $\log(1 + t) \neq 0$ while $\sum_{n=0}^\infty C_n t^n / n!$ diverges.
-/

public section

open Filter Topology
open scoped Nat PowerSeries

namespace Papers.arxiv_2303_02295

/-! ### 1. Formal generating series and rational values of $C_n$ -/

section FormalSeries

variable (R : Type*) [CommRing R] [Algebra ℚ R]

/-- The exponential generating series
$\sum_{n=0}^\infty C_n \frac{X^n}{n!} \in R\llbracket X \rrbracket$ of the Cauchy numbers of the
first kind, recalling `PowerSeries.cauchyFirst`. -/
noncomputable abbrev cauchyFirstSeries : R⟦X⟧ :=
  PowerSeries.cauchyFirst R

variable {R}

/-- The $n$-th Cauchy number of the first kind $C_n \in \mathbb{Q}$, recalling
`Combinatorics.cauchyFirstNumber`. -/
noncomputable abbrev cauchyFirst : ℕ → ℚ :=
  Combinatorics.cauchyFirstNumber

/-- Definitional unfolding of `cauchyFirst`. -/
theorem cauchyFirst_def (n : ℕ) :
    cauchyFirst n = (n.factorial : ℚ) * PowerSeries.coeff n (cauchyFirstSeries ℚ) :=
  Combinatorics.cauchyFirstNumber_def n

/-- Base change of `cauchyFirstSeries` along a `ℚ`-algebra homomorphism. -/
theorem map_cauchyFirstSeries {S : Type*} [CommRing S] [Algebra ℚ S] (f : R →+* S) :
    PowerSeries.map f (cauchyFirstSeries R) = cauchyFirstSeries S :=
  PowerSeries.map_cauchyFirst f

/-- Coefficient formula `coeff n (cauchyFirstSeries R) = algebraMap ℚ R (cauchyFirst n / n!)`. -/
theorem coeff_cauchyFirstSeries (n : ℕ) :
    PowerSeries.coeff n (cauchyFirstSeries R) =
      algebraMap ℚ R (cauchyFirst n / (n.factorial : ℚ)) :=
  PowerSeries.coeff_cauchyFirst n

/-- Multiplicative inverse identity `daehee R * cauchyFirstSeries R = 1`. -/
theorem daehee_mul_cauchyFirstSeries :
    PowerSeries.daehee R * cauchyFirstSeries R = 1 :=
  PowerSeries.daehee_mul_cauchyFirst

/-- Multiplicative inverse identity `cauchyFirstSeries R * daehee R = 1`. -/
theorem cauchyFirstSeries_mul_daehee :
    cauchyFirstSeries R * PowerSeries.daehee R = 1 :=
  PowerSeries.cauchyFirst_mul_daehee

/-- Formal generating relation $\log(1 + X) \cdot \sum_{n=0}^\infty C_n \frac{X^n}{n!} = X$. -/
theorem log_mul_cauchyFirstSeries :
    PowerSeries.log R * cauchyFirstSeries R = (PowerSeries.X : R⟦X⟧) :=
  PowerSeries.log_mul_cauchyFirst

/-- Base value $C_0 = 1$. -/
theorem cauchyFirst_zero : cauchyFirst 0 = 1 :=
  Combinatorics.cauchyFirstNumber_zero

/-- First Cauchy number $C_1 = 1 / 2$. -/
theorem cauchyFirst_one : cauchyFirst 1 = 1 / 2 :=
  Combinatorics.cauchyFirstNumber_one

/-- Second Cauchy number $C_2 = -1 / 6$. -/
theorem cauchyFirst_two : cauchyFirst 2 = -1 / 6 :=
  Combinatorics.cauchyFirstNumber_two

/-- Third Cauchy number $C_3 = 1 / 4$. -/
theorem cauchyFirst_three : cauchyFirst 3 = 1 / 4 :=
  Combinatorics.cauchyFirstNumber_three

/-- Fourth Cauchy number $C_4 = -19 / 30$. -/
theorem cauchyFirst_four : cauchyFirst 4 = -19 / 30 :=
  Combinatorics.cauchyFirstNumber_four

end FormalSeries

/-! ### 2. $p$-adic convergence on $\|t\|_p < r_p$ and counterexamples on $\|t\|_3 < 1$ -/

section PadicConvergence

variable {p : ℕ} [hp : Fact p.Prime] {K : Type*} [NormedField K] [CharZero K] [IsUltrametricDist K]
  [NormedAlgebra ℚ_[p] K] [CompleteSpace K]

omit [CompleteSpace K] in
/-- `cauchyFirstSeries K` is bounded at the sharp exponential radius `Padic.expRadius p`. -/
theorem isBoundedPadic_cauchyFirstSeries :
    PowerSeries.IsBoundedPadic (Padic.expRadius p) (cauchyFirstSeries K) :=
  PowerSeries.isBoundedPadic_cauchyFirst (p := p) (K := K)

/-- For `0 < ‖t‖ < Padic.expRadius p`, `ultrametricEval (cauchyFirstSeries K) t = t / log(1 + t)`.
-/
theorem ultrametricEval_cauchyFirstSeries {t : K} (ht0 : t ≠ 0) (ht : ‖t‖ < Padic.expRadius p) :
    PowerSeries.ultrametricEval (cauchyFirstSeries K) t = t / Padic.degLog 1 t :=
  Padic.ultrametricEval_cauchyFirst (p := p) (K := K) ht0 ht

/-- For `0 < ‖t‖ < Padic.expRadius p`, $\sum_{n=0}^\infty C_n \frac{t^n}{n!} =
\frac{t}{\log(1 + t)}$. -/
theorem tsum_cauchyFirst_div_factorial {t : K} (ht0 : t ≠ 0) (ht : ‖t‖ < Padic.expRadius p) :
    ∑' n : ℕ, algebraMap ℚ K (cauchyFirst n) * (t ^ n / (n.factorial : K)) =
      t / Padic.degLog 1 t :=
  Padic.tsum_cauchyFirst_div_factorial (p := p) (K := K) ht0 ht

/-- Concrete non-vacuity witness on $\mathbb{C}_3$ at $t = 3$: $t \neq 0$, $\|t\|_3 < r_3$,
$\sum_{n=0}^\infty C_n 3^n / n! = 3 / \log(1 + 3)$, and $C_2 \neq 0$. -/
theorem exists_cauchyFirst_witness_padicComplex_three :
    ∃ t : ℂ_[3], t ≠ 0 ∧ ‖t‖ < Padic.expRadius 3 ∧
      (∑' n : ℕ, algebraMap ℚ ℂ_[3] (cauchyFirst n) * (t ^ n / (n.factorial : ℂ_[3])) =
        t / Padic.degLog 1 t) ∧
      cauchyFirst 2 ≠ 0 :=
  Padic.exists_cauchyFirst_witness_padicComplex_three

end PadicConvergence

section Counterexample

private instance instFactPrimeThree : Fact (Nat.Prime 3) := ⟨by decide⟩

private lemma norm_natCast_padicComplex (m : ℕ) : ‖(m : ℂ_[3])‖ = ‖(m : ℚ_[3])‖ := by
  rw [← map_natCast (algebraMap ℚ_[3] ℂ_[3]) m]
  exact PadicComplex.norm_extends' 3 (m : ℚ_[3])

private lemma norm_three_padicComplex : ‖(3 : ℂ_[3])‖ = (3 : ℝ)⁻¹ := by
  rw [show (3 : ℂ_[3]) = ((3 : ℕ) : ℂ_[3]) by norm_num, norm_natCast_padicComplex]
  simpa using Padic.norm_p (p := 3)

private lemma norm_two_padicComplex : ‖(2 : ℂ_[3])‖ = 1 := by
  rw [show (2 : ℂ_[3]) = ((2 : ℕ) : ℂ_[3]) by norm_num, norm_natCast_padicComplex,
    show ((2 : ℕ) : ℚ_[3]) = ((2 : ℚ) : ℚ_[3]) by norm_num, Padic.eq_padicNorm]
  exact_mod_cast padicNorm.padicNorm_of_prime_of_ne (p := 3) (q := 2) (by decide)

private lemma norm_inv_natCast_padicComplex_le {m : ℕ} (hm : m ≠ 0) :
    ‖(m : ℂ_[3])‖⁻¹ ≤ (m : ℝ) := by
  have hle : (m : ℝ)⁻¹ ≤ ‖(m : ℂ_[3])‖ := by
    rw [norm_natCast_padicComplex, show (m : ℚ_[3]) = ((m : ℚ) : ℚ_[3]) by norm_cast,
      Padic.eq_padicNorm, padicNorm.eq_zpow_of_ne_zero (Nat.cast_ne_zero.mpr hm)]
    push_cast
    rw [padicValRat.of_nat, zpow_neg, zpow_natCast]
    exact inv_anti₀ (by positivity)
      (by exact_mod_cast Nat.le_of_dvd (Nat.pos_of_ne_zero hm) (pow_multiplicity_dvd 3 m))
  simpa only [inv_inv] using
    inv_anti₀ (inv_pos.mpr (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm))) hle

private lemma nat_add_four_cube_le (m : ℕ) :
    ((m : ℝ) + 4) ^ 3 ≤ (64 / 81 : ℝ) * (3 : ℝ) ^ (m + 4) := by
  induction m with
  | zero => norm_num
  | succ m ih =>
    have hstep : ((m : ℝ) + 1 + 4) ^ 3 ≤ 3 * ((m : ℝ) + 4) ^ 3 := by
      linarith [show 0 ≤ 2 * (m : ℝ) ^ 3 + 21 * (m : ℝ) ^ 2 + 69 * (m : ℝ) + 67 by positivity]
    calc ((m + 1 : ℕ) + 4 : ℝ) ^ 3 = ((m : ℝ) + 1 + 4) ^ 3 := by push_cast; ring
      _ ≤ 3 * ((m : ℝ) + 4) ^ 3 := hstep
      _ ≤ 3 * ((64 / 81 : ℝ) * (3 : ℝ) ^ (m + 4)) := by gcongr
      _ = (64 / 81 : ℝ) * (3 : ℝ) ^ (m + 1 + 4) := by rw [pow_succ']; ring

private lemma summable_succ_mul_pow_real {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) * r ^ k) := by
  have h1 : Summable (fun k : ℕ ↦ (k : ℝ) * r ^ k) := by
    simpa only [pow_one] using summable_pow_mul_geometric_of_norm_lt_one 1
      (by simpa only [Real.norm_eq_abs, abs_of_nonneg hr0] using hr1)
  simpa only [Nat.cast_add, Nat.cast_one, add_mul, one_mul] using
    h1.add (summable_geometric_of_lt_one hr0 hr1)

private lemma norm_log_term_le (z : ℂ_[3]) (k : ℕ) :
    ‖(-1 : ℂ_[3]) ^ k * z ^ (k + 1) / ((k + 1 : ℕ) : ℂ_[3])‖ ≤
      ((k + 1 : ℕ) : ℝ) * ‖z‖ ^ (k + 1) := by
  rw [norm_div, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_pow,
    div_eq_mul_inv, mul_comm]
  exact mul_le_mul_of_nonneg_right (norm_inv_natCast_padicComplex_le (Nat.succ_ne_zero k))
    (by positivity)

private lemma summable_log_of_norm_lt_one {z : ℂ_[3]} (hz_lt : ‖z‖ < 1) :
    Summable (fun k : ℕ ↦ (-1 : ℂ_[3]) ^ k * z ^ (k + 1) / ((k + 1 : ℕ) : ℂ_[3])) := by
  refine Summable.of_norm_bounded
    ((summable_succ_mul_pow_real (norm_nonneg z) hz_lt).mul_right ‖z‖) fun k ↦ ?_
  simpa only [pow_succ, mul_assoc] using norm_log_term_le z k

private lemma exists_cube_root_three_padicComplex :
    ∃ t : ℂ_[3], t ^ 3 = 3 ∧ t ≠ 0 ∧ ‖t‖ < 1 := by
  let P : Polynomial ℂ_[3] := Polynomial.X ^ 3 - Polynomial.C 3
  have hnat : P.natDegree = 3 := by simp [P]
  have hne : P ≠ 0 := fun h0 ↦ by rw [h0, Polynomial.natDegree_zero] at hnat; omega
  have hdeg : P.degree ≠ 0 := by rw [Polynomial.degree_eq_natDegree hne, hnat]; decide
  obtain ⟨t, ht⟩ := IsAlgClosed.exists_root P hdeg
  have ht3 : t ^ 3 = 3 := by simpa [P, Polynomial.IsRoot, sub_eq_zero] using ht
  have ht0 : t ≠ 0 := by rintro rfl; norm_num at ht3
  have hnorm3 : ‖t‖ ^ 3 = (3 : ℝ)⁻¹ := by rw [← norm_pow, ht3, norm_three_padicComplex]
  have ht_lt : ‖t‖ < 1 := by
    by_contra hle; linarith [one_le_pow₀ (n := 3) (not_lt.mp hle)]
  exact ⟨t, ht3, ht0, ht_lt⟩

private lemma summable_and_tsum_ne_zero_of_cube_eq_three {t : ℂ_[3]} (ht3 : t ^ 3 = 3)
    (ht_lt : ‖t‖ < 1) :
    Summable (fun k : ℕ ↦ (-1 : ℂ_[3]) ^ k * t ^ (k + 1) / ((k + 1 : ℕ) : ℂ_[3])) ∧
      (∑' k : ℕ, (-1 : ℂ_[3]) ^ k * t ^ (k + 1) / ((k + 1 : ℕ) : ℂ_[3])) ≠ 0 := by
  let f : ℕ → ℂ_[3] := fun k ↦ (-1 : ℂ_[3]) ^ k * t ^ (k + 1) / ((k + 1 : ℕ) : ℂ_[3])
  have hf_sum : Summable f := summable_log_of_norm_lt_one ht_lt
  have hnorm3 : ‖t‖ ^ 3 = (3 : ℝ)⁻¹ := by rw [← norm_pow, ht3, norm_three_padicComplex]
  have htail_term : ∀ m : ℕ, ‖f (m + 3)‖ ≤ (19 / 20 : ℝ) := fun m ↦ by
    refine le_of_pow_le_pow_left₀ (n := 3) (by decide) (by norm_num) ?_
    have hb3 : ‖f (m + 3)‖ ^ 3 ≤ (((m + 4 : ℕ) : ℝ) * ‖t‖ ^ (m + 4)) ^ 3 :=
      pow_le_pow_left₀ (norm_nonneg _) (norm_log_term_le t (m + 3)) 3
    rw [mul_pow, ← pow_mul, mul_comm (m + 4) 3, pow_mul, hnorm3] at hb3
    have hle : (((m + 4 : ℕ) : ℝ) ^ 3) * (3 : ℝ)⁻¹ ^ (m + 4) ≤ 64 / 81 := by
      calc (((m + 4 : ℕ) : ℝ) ^ 3) * (3 : ℝ)⁻¹ ^ (m + 4)
          = ((m : ℝ) + 4) ^ 3 * (3 : ℝ)⁻¹ ^ (m + 4) := by push_cast; ring
        _ ≤ (64 / 81 : ℝ) * (3 : ℝ) ^ (m + 4) * (3 : ℝ)⁻¹ ^ (m + 4) := by
            gcongr; exact nat_add_four_cube_le m
        _ = 64 / 81 := by
            rw [mul_assoc, ← mul_pow, mul_inv_cancel₀ (by norm_num), one_pow, mul_one]
    exact hb3.trans (hle.trans (by norm_num))
  have htail : ‖∑' m : ℕ, f (m + 3)‖ ≤ (19 / 20 : ℝ) :=
    IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg (by norm_num) htail_term
  have hf0 : ‖f 0‖ < 1 := by simpa [f] using ht_lt
  have hf1 : ‖f 1‖ < 1 := by
    have h1 : ‖f 1‖ = ‖t‖ ^ 2 := by
      simp only [f, pow_one, neg_mul, one_mul, norm_div, norm_neg, norm_pow,
        show ((1 + 1 : ℕ) : ℂ_[3]) = (2 : ℂ_[3]) by norm_num, norm_two_padicComplex, div_one]
    rw [h1]; exact pow_lt_one₀ (norm_nonneg t) ht_lt (by decide)
  have hf2 : f 2 = 1 := by
    dsimp only [f]
    rw [show (-1 : ℂ_[3]) ^ 2 = 1 by norm_num, one_mul, ht3,
      show ((2 + 1 : ℕ) : ℂ_[3]) = (3 : ℂ_[3]) by norm_num, div_self (by norm_num)]
  have hsplit := hf_sum.sum_add_tsum_nat_add 3
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one] at hsplit
  set rest : ℂ_[3] := f 0 + f 1 + ∑' m : ℕ, f (m + 3)
  have hrest : ‖rest‖ < ‖f 2‖ := by
    rw [hf2, norm_one]
    have h01 : ‖f 0 + f 1‖ < 1 :=
      (IsUltrametricDist.norm_add_le_max (f 0) (f 1)).trans_lt (max_lt hf0 hf1)
    exact (IsUltrametricDist.norm_add_le_max (f 0 + f 1) (∑' m : ℕ, f (m + 3))).trans_lt
      (max_lt h01 (htail.trans_lt (by norm_num)))
  have hsum_eq : ∑' k : ℕ, f k = f 2 + rest := by rw [← hsplit]; ring
  refine ⟨hf_sum, norm_ne_zero_iff.mp ?_⟩
  rw [hsum_eq, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hrest.ne', max_eq_left hrest.le,
    hf2, norm_one]
  exact one_ne_zero

private noncomputable def logTruncPoly (N : ℕ) : Polynomial ℚ :=
  ∑ k ∈ Finset.range N, Polynomial.C ((-1 : ℚ) ^ k / ((k + 1 : ℕ) : ℚ)) * Polynomial.X ^ (k + 1)

private noncomputable def cubeDiffPoly : Polynomial ℚ :=
  (1 + Polynomial.X) ^ 3 - 1

private lemma eval_zero_logTruncPoly (N : ℕ) : (logTruncPoly N).eval 0 = 0 := by
  rw [logTruncPoly, ← Polynomial.coe_evalRingHom, map_sum]
  exact Finset.sum_eq_zero fun k _ ↦ by simp

private lemma natDegree_logTruncPoly_le (N : ℕ) : (logTruncPoly N).natDegree ≤ N := by
  refine (Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le fun k hk ↦ ?_)
  have hkN : k < N := Finset.mem_range.mp hk
  exact (Polynomial.natDegree_C_mul_le _ _).trans (by rw [Polynomial.natDegree_X_pow]; omega)

private lemma one_add_X_mul_derivative_logTruncPoly (N : ℕ) :
    (1 + Polynomial.X) * (logTruncPoly N).derivative = 1 - (-Polynomial.X) ^ N := by
  have hderiv : (logTruncPoly N).derivative = ∑ k ∈ Finset.range N, (-Polynomial.X) ^ k := by
    rw [logTruncPoly, Polynomial.derivative_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Polynomial.derivative_C_mul_X_pow,
      div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)), Nat.add_sub_cancel,
      neg_eq_neg_one_mul (Polynomial.X : Polynomial ℚ), mul_pow, map_pow, map_neg, map_one]
  rw [hderiv, show (1 : Polynomial ℚ) + Polynomial.X = 1 - (-Polynomial.X) by ring]
  exact mul_neg_geom_sum (-Polynomial.X) N

private lemma cubeDiffPoly_mul_derivative_diff (N : ℕ) :
    (1 + Polynomial.X) ^ 3 *
        ((logTruncPoly N).comp cubeDiffPoly - 3 * logTruncPoly N).derivative =
      3 * (1 + Polynomial.X) ^ 2 * ((-Polynomial.X) ^ N - (-cubeDiffPoly) ^ N) := by
  have hq : cubeDiffPoly.derivative = 3 * (1 + Polynomial.X) ^ 2 := by
    rw [cubeDiffPoly, Polynomial.derivative_sub, Polynomial.derivative_one, sub_zero,
      Polynomial.derivative_pow, Polynomial.derivative_add, Polynomial.derivative_one,
      Polynomial.derivative_X, zero_add, mul_one, map_natCast]
    norm_num
  have hcomp_deriv :
      ((logTruncPoly N).comp cubeDiffPoly - 3 * logTruncPoly N).derivative =
        3 * (1 + Polynomial.X) ^ 2 * (logTruncPoly N).derivative.comp cubeDiffPoly -
          3 * (logTruncPoly N).derivative := by
    rw [Polynomial.derivative_sub, Polynomial.derivative_comp, hq,
      show (3 : Polynomial ℚ) = Polynomial.C 3 from (map_ofNat Polynomial.C 3).symm,
      Polynomial.derivative_C_mul, map_ofNat]
  have h1 : (1 + Polynomial.X) ^ 3 * (logTruncPoly N).derivative.comp cubeDiffPoly =
      1 - (-cubeDiffPoly) ^ N := by
    have hcomp := congrArg (fun p : Polynomial ℚ ↦ p.comp cubeDiffPoly)
      (one_add_X_mul_derivative_logTruncPoly N)
    simp only [Polynomial.mul_comp, Polynomial.add_comp, Polynomial.one_comp, Polynomial.sub_comp,
      Polynomial.pow_comp, Polynomial.neg_comp, Polynomial.X_comp] at hcomp
    rwa [show (1 : Polynomial ℚ) + cubeDiffPoly = (1 + Polynomial.X) ^ 3 by
      rw [cubeDiffPoly]; ring] at hcomp
  rw [hcomp_deriv]
  calc (1 + Polynomial.X) ^ 3 *
        (3 * (1 + Polynomial.X) ^ 2 * (logTruncPoly N).derivative.comp cubeDiffPoly -
          3 * (logTruncPoly N).derivative)
      = 3 * (1 + Polynomial.X) ^ 2 *
          ((1 + Polynomial.X) ^ 3 * (logTruncPoly N).derivative.comp cubeDiffPoly) -
          3 * (1 + Polynomial.X) ^ 2 * ((1 + Polynomial.X) * (logTruncPoly N).derivative) := by
          ring
    _ = 3 * (1 + Polynomial.X) ^ 2 * (1 - (-cubeDiffPoly) ^ N) -
          3 * (1 + Polynomial.X) ^ 2 * (1 - (-Polynomial.X) ^ N) := by
          rw [h1, one_add_X_mul_derivative_logTruncPoly N]
    _ = 3 * (1 + Polynomial.X) ^ 2 * ((-Polynomial.X) ^ N - (-cubeDiffPoly) ^ N) := by ring

private lemma coeff_derivative_diff_spec (N k : ℕ) :
    (k < N →
        ((logTruncPoly N).comp cubeDiffPoly - 3 * logTruncPoly N).derivative.coeff k = 0) ∧
      ∃ z : ℤ,
        ((logTruncPoly N).comp cubeDiffPoly - 3 * logTruncPoly N).derivative.coeff k = (z : ℚ) := by
  set D : Polynomial ℚ := ((logTruncPoly N).comp cubeDiffPoly - 3 * logTruncPoly N).derivative
  set R : Polynomial ℚ :=
    3 * (1 + Polynomial.X) ^ 2 * ((-Polynomial.X) ^ N - (-cubeDiffPoly) ^ N)
  have hD_eq : D = R - (3 * (Polynomial.X * D) + 3 * (Polynomial.X ^ 2 * D) +
      Polynomial.X ^ 3 * D) := by
    linear_combination cubeDiffPoly_mul_derivative_diff N
  have hR_zero : ∀ j < N, R.coeff j = 0 := by
    rw [← Polynomial.X_pow_dvd_iff]
    have hq_dvd : Polynomial.X ∣ cubeDiffPoly :=
      ⟨3 + 3 * Polynomial.X + Polynomial.X ^ 2, by rw [cubeDiffPoly]; ring⟩
    have h1 : (Polynomial.X : Polynomial ℚ) ^ N ∣ (-Polynomial.X) ^ N := by
      rw [neg_eq_neg_one_mul (Polynomial.X : Polynomial ℚ), mul_pow]; exact dvd_mul_left _ _
    have h2 : Polynomial.X ^ N ∣ (-cubeDiffPoly) ^ N := by
      rw [neg_eq_neg_one_mul cubeDiffPoly, mul_pow]
      exact dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hq_dvd N) _
    exact dvd_mul_of_dvd_right (dvd_sub h1 h2) _
  have hR_int : ∀ j : ℕ, ∃ z : ℤ, R.coeff j = (z : ℚ) := fun j ↦ by
    let Qint : Polynomial ℤ := 3 * Polynomial.X + 3 * Polynomial.X ^ 2 + Polynomial.X ^ 3
    let Rint : Polynomial ℤ := 3 * (1 + Polynomial.X) ^ 2 * ((-Polynomial.X) ^ N - (-Qint) ^ N)
    have hmap : Rint.map (Int.castRingHom ℚ) = R := by
      have hQ : Qint.map (Int.castRingHom ℚ) = cubeDiffPoly := by
        simp only [Qint, cubeDiffPoly, Polynomial.map_add, Polynomial.map_mul,
          Polynomial.map_ofNat, Polynomial.map_X, Polynomial.map_pow]; ring
      simp only [Rint, R, Polynomial.map_mul, Polynomial.map_ofNat, Polynomial.map_add,
        Polynomial.map_one, Polynomial.map_X, Polynomial.map_pow, Polynomial.map_sub,
        Polynomial.map_neg, hQ]
    exact ⟨Rint.coeff j, by rw [← hmap, Polynomial.coeff_map, Int.coe_castRingHom]⟩
  induction k using Nat.strong_induction_on with | _ k ih =>
    have hcoeff : D.coeff k = R.coeff k -
        (3 * (Polynomial.X * D).coeff k + 3 * (Polynomial.X ^ 2 * D).coeff k +
          (Polynomial.X ^ 3 * D).coeff k) := by
      conv_lhs => rw [hD_eq]
      simp only [Polynomial.coeff_sub, Polynomial.coeff_add, Polynomial.coeff_ofNat_mul]
    have hterm : ∀ m ∈ ({1, 2, 3} : Finset ℕ),
        (k < N → (Polynomial.X ^ m * D).coeff k = 0) ∧
          ∃ z : ℤ, (Polynomial.X ^ m * D).coeff k = (z : ℚ) := fun m hm ↦ by
      have hm1 : 1 ≤ m := by fin_cases hm <;> decide
      rw [Polynomial.coeff_X_pow_mul']
      split_ifs with hmk
      · obtain ⟨hz, z, hzeq⟩ := ih (k - m) (by omega)
        exact ⟨fun hkN ↦ hz (by omega), z, hzeq⟩
      · exact ⟨fun _ ↦ rfl, 0, rfl⟩
    obtain ⟨h1z, z1, h1eq⟩ := hterm 1 (by decide)
    obtain ⟨h2z, z2, h2eq⟩ := hterm 2 (by decide)
    obtain ⟨h3z, z3, h3eq⟩ := hterm 3 (by decide)
    rw [pow_one] at h1z h1eq
    refine ⟨fun hkN ↦ ?_, ?_⟩
    · rw [hcoeff, hR_zero k hkN, h1z hkN, h2z hkN, h3z hkN]; ring
    · obtain ⟨z0, h0eq⟩ := hR_int k
      exact ⟨z0 - (3 * z1 + 3 * z2 + z3), by rw [hcoeff, h0eq, h1eq, h2eq, h3eq]; push_cast; ring⟩

private lemma eval_logTruncPoly_of_quad_root {s : ℂ_[3]} (hs : s ^ 2 + 3 * s + 3 = 0)
    (hs_lt : ‖s‖ < 1) {N : ℕ} (hN : 1 ≤ N) :
    ‖Polynomial.eval s ((logTruncPoly N).map (algebraMap ℚ ℂ_[3]))‖ ≤
      9 * (N : ℝ) * ‖s‖ ^ (N + 1) := by
  set G : Polynomial ℚ := (logTruncPoly N).comp cubeDiffPoly - 3 * logTruncPoly N
  have hG0 : G.coeff 0 = 0 := by
    rw [Polynomial.coeff_zero_eq_eval_zero]
    simp [G, cubeDiffPoly, eval_zero_logTruncPoly]
  have hG_deg : G.natDegree < 3 * N + 1 := by
    have hcomp : ((logTruncPoly N).comp cubeDiffPoly).natDegree ≤ 3 * N := by
      refine Polynomial.natDegree_comp_le.trans ?_
      have hq : cubeDiffPoly.natDegree ≤ 3 := by
        rw [show cubeDiffPoly = 3 * Polynomial.X + 3 * Polynomial.X ^ 2 + Polynomial.X ^ 3 by
          rw [cubeDiffPoly]; ring]
        compute_degree!
      exact (Nat.mul_le_mul (natDegree_logTruncPoly_le N) hq).trans (by omega)
    have h3 : (3 * logTruncPoly N).natDegree ≤ 3 * N :=
      Polynomial.natDegree_mul_le.trans (by
        rw [Polynomial.natDegree_ofNat, zero_add]
        exact (natDegree_logTruncPoly_le N).trans (by omega))
    exact (Polynomial.natDegree_sub_le _ _).trans_lt (Nat.lt_succ_of_le (max_le hcomp h3))
  have hG_sum : G = ∑ k ∈ Finset.Ico N (3 * N),
      Polynomial.C (G.derivative.coeff k / ((k + 1 : ℕ) : ℚ)) * Polynomial.X ^ (k + 1) := by
    have has := @Polynomial.as_sum_range_C_mul_X_pow' ℚ _ G (3 * N + 1) hG_deg
    rw [Finset.sum_range_succ', hG0, map_zero, zero_mul, add_zero] at has
    have hG_split : G =
        (∑ k ∈ Finset.range N, Polynomial.C (G.coeff (k + 1)) * Polynomial.X ^ (k + 1)) +
          ∑ k ∈ Finset.Ico N (3 * N), Polynomial.C (G.coeff (k + 1)) * Polynomial.X ^ (k + 1) :=
      has.trans (Finset.sum_range_add_sum_Ico
        (fun k ↦ Polynomial.C (G.coeff (k + 1)) * Polynomial.X ^ (k + 1))
        (by omega : N ≤ 3 * N)).symm
    have hzero : ∑ k ∈ Finset.range N,
        Polynomial.C (G.coeff (k + 1)) * Polynomial.X ^ (k + 1) = 0 := by
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      have hk_deriv : G.coeff (k + 1) * ((k : ℚ) + 1) = 0 := by
        have hspec := (coeff_derivative_diff_spec N k).1 (Finset.mem_range.mp hk)
        rwa [Polynomial.coeff_derivative] at hspec
      simp [(mul_eq_zero.mp hk_deriv).resolve_right (by positivity : ((k : ℚ) + 1) ≠ 0)]
    conv_lhs => rw [hG_split, hzero, zero_add]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Polynomial.coeff_derivative, Nat.cast_add, Nat.cast_one,
      mul_div_cancel_right₀ _ (by positivity : ((k : ℚ) + 1) ≠ 0)]
  have hGs : Polynomial.eval s (G.map (algebraMap ℚ ℂ_[3])) =
      -3 * Polynomial.eval s ((logTruncPoly N).map (algebraMap ℚ ℂ_[3])) := by
    have hqs : Polynomial.eval s (cubeDiffPoly.map (algebraMap ℚ ℂ_[3])) = 0 := by
      have hmap : cubeDiffPoly.map (algebraMap ℚ ℂ_[3]) = (1 + Polynomial.X) ^ 3 - 1 := by
        simp [cubeDiffPoly]
      rw [hmap, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_add,
        Polynomial.eval_one, Polynomial.eval_X]
      calc (1 + s) ^ 3 - 1 = s * (s ^ 2 + 3 * s + 3) := by ring
        _ = 0 := by rw [hs, mul_zero]
    have h0 : Polynomial.eval (0 : ℂ_[3]) ((logTruncPoly N).map (algebraMap ℚ ℂ_[3])) = 0 := by
      rw [logTruncPoly, Polynomial.map_sum, ← Polynomial.coe_evalRingHom, map_sum]
      exact Finset.sum_eq_zero fun k _ ↦ by simp
    simp only [G, Polynomial.map_sub, Polynomial.map_comp, Polynomial.map_mul, Polynomial.map_ofNat,
      Polynomial.eval_sub, Polynomial.eval_comp, hqs, h0, Polynomial.eval_mul,
      Polynomial.eval_ofNat, zero_sub]
    ring
  have hnorm_Gs : ‖Polynomial.eval s (G.map (algebraMap ℚ ℂ_[3]))‖ ≤
      (3 * N : ℝ) * ‖s‖ ^ (N + 1) := by
    conv_lhs => rw [hG_sum]
    rw [Polynomial.map_sum, ← Polynomial.coe_evalRingHom, map_sum]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg
      (mul_nonneg (by positivity) (pow_nonneg (norm_nonneg s) _)) fun k hk ↦ ?_
    rw [Finset.mem_Ico] at hk
    obtain ⟨z, hz⟩ := (coeff_derivative_diff_spec N k).2
    rw [Polynomial.coe_evalRingHom, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow,
      Polynomial.map_X, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
      Polynomial.eval_X, hz, map_div₀, map_intCast, map_natCast, norm_mul, norm_div, norm_pow,
      div_eq_mul_inv]
    have hz1 : ‖(z : ℂ_[3])‖ ≤ 1 := IsUltrametricDist.norm_intCast_le_one ℂ_[3] z
    have hk_inv : ‖((k + 1 : ℕ) : ℂ_[3])‖⁻¹ ≤ ((k + 1 : ℕ) : ℝ) :=
      norm_inv_natCast_padicComplex_le (Nat.succ_ne_zero k)
    have hs_pow : ‖s‖ ^ (k + 1) ≤ ‖s‖ ^ (N + 1) :=
      pow_le_pow_of_le_one (norm_nonneg s) hs_lt.le (by omega)
    have hk_le : ((k + 1 : ℕ) : ℝ) ≤ (3 * N : ℝ) := by exact_mod_cast (by omega : k + 1 ≤ 3 * N)
    calc ‖(z : ℂ_[3])‖ * ‖((k + 1 : ℕ) : ℂ_[3])‖⁻¹ * ‖s‖ ^ (k + 1)
        ≤ 1 * ((k + 1 : ℕ) : ℝ) * ‖s‖ ^ (N + 1) :=
          mul_le_mul (mul_le_mul hz1 hk_inv (by positivity) zero_le_one) hs_pow (by positivity)
            (by positivity)
      _ ≤ (3 * N : ℝ) * ‖s‖ ^ (N + 1) := by rw [one_mul]; gcongr
  rw [hGs, norm_mul, show (-3 : ℂ_[3]) = -(3 : ℂ_[3]) by norm_num, norm_neg,
    norm_three_padicComplex] at hnorm_Gs
  linarith

private lemma tsum_log_eq_zero_of_quad_root {s : ℂ_[3]} (hs : s ^ 2 + 3 * s + 3 = 0)
    (hs_lt : ‖s‖ < 1)
    (hsum : Summable (fun k : ℕ ↦ (-1 : ℂ_[3]) ^ k * s ^ (k + 1) / ((k + 1 : ℕ) : ℂ_[3]))) :
    (∑' k : ℕ, (-1 : ℂ_[3]) ^ k * s ^ (k + 1) / ((k + 1 : ℕ) : ℂ_[3])) = 0 := by
  have heval_eq : ∀ N : ℕ,
      (∑ k ∈ Finset.range N, (-1 : ℂ_[3]) ^ k * s ^ (k + 1) / ((k + 1 : ℕ) : ℂ_[3])) =
        Polynomial.eval s ((logTruncPoly N).map (algebraMap ℚ ℂ_[3])) := fun N ↦ by
    rw [logTruncPoly, Polynomial.map_sum, ← Polynomial.coe_evalRingHom, map_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by simp [div_mul_eq_mul_div]
  have htend_zero : Tendsto (fun N : ℕ ↦
      ∑ k ∈ Finset.range N, (-1 : ℂ_[3]) ^ k * s ^ (k + 1) / ((k + 1 : ℕ) : ℂ_[3]))
      atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hns_tend : Tendsto (fun N : ℕ ↦ (N : ℝ) * ‖s‖ ^ N) atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
        (summable_succ_mul_pow_real (norm_nonneg s) hs_lt).tendsto_atTop_zero
        (Filter.Eventually.of_forall fun N ↦
          mul_nonneg (Nat.cast_nonneg N) (pow_nonneg (norm_nonneg s) N))
        (Filter.Eventually.of_forall fun N ↦ mul_le_mul_of_nonneg_right
          (by exact_mod_cast Nat.le_succ N) (pow_nonneg (norm_nonneg s) N))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa only [mul_zero] using hns_tend.const_mul (9 * ‖s‖))
      (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
    filter_upwards [eventually_ge_atTop 1] with N hN
    rw [heval_eq N, show (9 * ‖s‖) * ((N : ℝ) * ‖s‖ ^ N) = 9 * (N : ℝ) * ‖s‖ ^ (N + 1) by
      rw [pow_succ']; ring]
    exact eval_logTruncPoly_of_quad_root hs hs_lt hN
  exact tendsto_nhds_unique hsum.tendsto_sum_tsum_nat htend_zero

private lemma exists_quad_root_padicComplex :
    ∃ s : ℂ_[3], s ^ 2 + 3 * s + 3 = 0 ∧ s ≠ 0 ∧ ‖s‖ < 1 ∧ ‖s‖ ^ 2 = (3 : ℝ)⁻¹ := by
  let Q : Polynomial ℂ_[3] := Polynomial.X ^ 2 + Polynomial.C 3 * Polynomial.X + Polynomial.C 3
  have hnat : Q.natDegree = 2 := by dsimp only [Q]; compute_degree!
  have hne : Q ≠ 0 := fun h0 ↦ by rw [h0, Polynomial.natDegree_zero] at hnat; omega
  have hdeg : Q.degree ≠ 0 := by rw [Polynomial.degree_eq_natDegree hne, hnat]; decide
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_root Q hdeg
  have hs_eq : s ^ 2 + 3 * s + 3 = 0 := by simpa [Q, Polynomial.IsRoot] using hs
  have hs0 : s ≠ 0 := by rintro rfl; norm_num at hs_eq
  have hs_lt : ‖s‖ < 1 := by
    by_contra hle
    have hle1 : (3 : ℝ)⁻¹ ≤ (3 : ℝ)⁻¹ * ‖s‖ := le_mul_of_one_le_right (by norm_num) (not_lt.mp hle)
    have hbound : ‖s‖ ^ 2 ≤ (3 : ℝ)⁻¹ * ‖s‖ := by
      calc ‖s‖ ^ 2 = ‖s ^ 2‖ := (norm_pow s 2).symm
        _ = ‖3 * s + 3‖ := by rw [show s ^ 2 = -(3 * s + 3) by linear_combination hs_eq, norm_neg]
        _ ≤ max ‖3 * s‖ ‖(3 : ℂ_[3])‖ := IsUltrametricDist.norm_add_le_max _ _
        _ = (3 : ℝ)⁻¹ * ‖s‖ := by rw [norm_mul, norm_three_padicComplex, max_eq_left hle1]
    nlinarith [show (0 : ℝ) < ‖s‖ from norm_pos_iff.mpr hs0]
  have hnorm2 : ‖s‖ ^ 2 = (3 : ℝ)⁻¹ := by
    have hlt3 : ‖3 * s‖ < ‖(3 : ℂ_[3])‖ := by
      rw [norm_mul, norm_three_padicComplex]
      exact mul_lt_of_lt_one_right (by norm_num) hs_lt
    rw [← norm_pow, show s ^ 2 = -(3 + 3 * s) by linear_combination hs_eq, norm_neg,
      IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hlt3.ne', max_eq_left hlt3.le,
      norm_three_padicComplex]
  exact ⟨s, hs_eq, hs0, hs_lt, hnorm2⟩

/-- Explicit zero-logarithm witness on the open unit disk of $\mathbb{C}_3$: choosing
$s = \zeta_3 - 1$ (a root of $s^2 + 3 s + 3 = 0$) gives $s \neq 0$ and $\|s\|_3 < 1$ such that the
$3$-adic logarithm power series $\sum_{k=0}^\infty (-1)^k s^{k+1} / (k+1)$ converges to $0$. -/
theorem exists_primitive_cube_root_sub_one_log_zero :
    ∃ s : ℂ_[3], s ≠ 0 ∧ ‖s‖ < 1 ∧
      Summable (fun k : ℕ ↦ (-1 : ℂ_[3]) ^ k * s ^ (k + 1) / ((k + 1 : ℕ) : ℂ_[3])) ∧
      (∑' k : ℕ, (-1 : ℂ_[3]) ^ k * s ^ (k + 1) / ((k + 1 : ℕ) : ℂ_[3])) = 0 := by
  obtain ⟨s, hs_eq, hs0, hs_lt, _⟩ := exists_quad_root_padicComplex
  have hsum := summable_log_of_norm_lt_one hs_lt
  exact ⟨s, hs0, hs_lt, hsum, tsum_log_eq_zero_of_quad_root hs_eq hs_lt hsum⟩

/-- Counterexample refuting the unguarded domain $|t|_p < 1, t \neq 0$ for the Cauchy generating
identity: over $\mathbb{C}_3$, choosing $t$ with $t^3 = 3$ gives $t \neq 0$ and $\|t\|_3 < 1$ such
that $\log(1 + t)$ converges to a nonzero value while $\sum_{n=0}^\infty C_n t^n / n!$ diverges, so
the two sides are unequal. -/
theorem cauchyFirstSeries_counterexample_of_norm_lt_one :
    ∃ t : ℂ_[3], t ≠ 0 ∧ ‖t‖ < 1 ∧
      Summable (fun k : ℕ ↦ (-1 : ℂ_[3]) ^ k * t ^ (k + 1) / ((k + 1 : ℕ) : ℂ_[3])) ∧
      (∑' k : ℕ, (-1 : ℂ_[3]) ^ k * t ^ (k + 1) / ((k + 1 : ℕ) : ℂ_[3])) ≠ 0 ∧
      ¬ Summable (fun n : ℕ ↦
        algebraMap ℚ ℂ_[3] (cauchyFirst n) * (t ^ n / (n.factorial : ℂ_[3]))) ∧
      t / (∑' k : ℕ, (-1 : ℂ_[3]) ^ k * t ^ (k + 1) / ((k + 1 : ℕ) : ℂ_[3])) ≠
        ∑' n : ℕ, algebraMap ℚ ℂ_[3] (cauchyFirst n) * (t ^ n / (n.factorial : ℂ_[3])) := by
  obtain ⟨t, ht3, ht0, ht_lt⟩ := exists_cube_root_three_padicComplex
  obtain ⟨hf_sum, hf_ne⟩ := summable_and_tsum_ne_zero_of_cube_eq_three ht3 ht_lt
  let c : ℕ → ℂ_[3] := fun n ↦ algebraMap ℚ ℂ_[3] (cauchyFirst n / (n.factorial : ℚ))
  have hterm_eq : ∀ n : ℕ,
      algebraMap ℚ ℂ_[3] (cauchyFirst n) * (t ^ n / (n.factorial : ℂ_[3])) = c n * t ^ n :=
    fun n ↦ by simp only [c, map_div₀, map_natCast, div_mul_eq_mul_div, mul_div_assoc]
  have hnot_sum : ¬ Summable (fun n : ℕ ↦
      algebraMap ℚ ℂ_[3] (cauchyFirst n) * (t ^ n / (n.factorial : ℂ_[3]))) := by
    intro hsum_t
    have hsum_ct : Summable (fun n : ℕ ↦ c n * t ^ n) := by simpa only [hterm_eq] using hsum_t
    obtain ⟨C, hC⟩ := (tendsto_zero_iff_norm_tendsto_zero.mp
      hsum_ct.tendsto_atTop_zero).bddAbove_range
    obtain ⟨s, hs_eq, hs0, hs_lt, hs_norm2⟩ := exists_quad_root_padicComplex
    have ht_norm3 : ‖t‖ ^ 3 = (3 : ℝ)⁻¹ := by rw [← norm_pow, ht3, norm_three_padicComplex]
    have hst_lt : ‖s‖ < ‖t‖ := by
      refine lt_of_pow_lt_pow_left₀ 6 (norm_nonneg t) ?_
      rw [show ‖s‖ ^ 6 = (‖s‖ ^ 2) ^ 3 by ring, show ‖t‖ ^ 6 = (‖t‖ ^ 3) ^ 2 by ring,
        hs_norm2, ht_norm3]
      norm_num
    have hsum_cs_norm : Summable (fun n : ℕ ↦ ‖c n * s ^ n‖) := by
      have hq_lt : ‖s‖ / ‖t‖ < 1 := (div_lt_one (norm_pos_iff.mpr ht0)).mpr hst_lt
      refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
        ((summable_geometric_of_lt_one (div_nonneg (norm_nonneg s) (norm_nonneg t))
          hq_lt).mul_left (max C 0))
      have hcs_eq : c n * s ^ n = (c n * t ^ n) * (s / t) ^ n := by
        rw [div_pow, mul_assoc, mul_div_cancel₀ _ (pow_ne_zero n ht0)]
      rw [hcs_eq, norm_mul, norm_pow, norm_div]
      exact mul_le_mul ((hC ⟨n, rfl⟩).trans (le_max_left C 0)) le_rfl (by positivity)
        (le_max_right C 0)
    let d : ℕ → ℂ_[3] := fun k ↦ PowerSeries.coeff k (PowerSeries.daehee ℂ_[3])
    have hd_eq : ∀ k : ℕ, d k = (-1 : ℂ_[3]) ^ k / ((k + 1 : ℕ) : ℂ_[3]) := fun k ↦ by
      dsimp only [d]
      rw [PowerSeries.coeff_daehee, daeheeNumber_div_factorial]
      push_cast
      simp only [map_div₀, map_pow, map_neg, map_one, map_add, map_natCast]
    have hsum_ds_norm : Summable (fun k : ℕ ↦ ‖d k * s ^ k‖) := by
      refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
        (summable_succ_mul_pow_real (norm_nonneg s) hs_lt)
      rw [hd_eq, norm_mul, norm_div, norm_pow, norm_neg, norm_one, one_pow, one_div, norm_pow]
      exact mul_le_mul_of_nonneg_right (norm_inv_natCast_padicComplex_le (Nat.succ_ne_zero k))
        (by positivity)
    have hprod_one : (∑' k : ℕ, d k * s ^ k) * (∑' n : ℕ, c n * s ^ n) = 1 := by
      rw [tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hsum_ds_norm hsum_cs_norm]
      have hanti : ∀ n : ℕ,
          (∑ ij ∈ Finset.antidiagonal n, (d ij.1 * s ^ ij.1) * (c ij.2 * s ^ ij.2)) =
            PowerSeries.coeff n (1 : ℂ_[3]⟦X⟧) * s ^ n := fun n ↦ by
        have hcoeff : PowerSeries.coeff n (PowerSeries.daehee ℂ_[3] * cauchyFirstSeries ℂ_[3]) =
            PowerSeries.coeff n (1 : ℂ_[3]⟦X⟧) := by rw [daehee_mul_cauchyFirstSeries]
        rw [PowerSeries.coeff_mul] at hcoeff
        simp only [d, c, ← coeff_cauchyFirstSeries] at hcoeff ⊢
        rw [← hcoeff, Finset.sum_mul]
        exact Finset.sum_congr rfl fun ij hij ↦ by
          rw [← Finset.mem_antidiagonal.mp hij, pow_add]; ring
      simp_rw [hanti]
      rw [tsum_eq_single 0 (fun n hn ↦ by simp [PowerSeries.coeff_one, hn])]
      simp
    have hs_mul_d : s * (∑' k : ℕ, d k * s ^ k) = 0 := by
      rw [← hsum_ds_norm.of_norm.tsum_mul_left]
      simp_rw [show ∀ k : ℕ,
          s * (d k * s ^ k) = (-1 : ℂ_[3]) ^ k * s ^ (k + 1) / ((k + 1 : ℕ) : ℂ_[3]) from
        fun k ↦ by rw [hd_eq, pow_succ']; ring]
      exact tsum_log_eq_zero_of_quad_root hs_eq hs_lt (summable_log_of_norm_lt_one hs_lt)
    rw [(mul_eq_zero.mp hs_mul_d).resolve_left hs0, zero_mul] at hprod_one
    exact zero_ne_one hprod_one
  refine ⟨t, ht0, ht_lt, hf_sum, hf_ne, hnot_sum, ?_⟩
  rw [tsum_eq_zero_of_not_summable hnot_sum]
  exact div_ne_zero ht0 hf_ne

end Counterexample

end Papers.arxiv_2303_02295
