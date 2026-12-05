module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cristina Ballantine, Mircea Merca,
   "$6$-regular partitions: new combinatorial properties, congruences, and linear inequalities",
   arXiv:2302.01253 (v1), https://arxiv.org/abs/2302.01253. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Partition.TruncatedRegularConjectures
public import Papers.arxiv_2302_01253.TruncatedRegular

import PaperLib.NumberTheory.QSeries.RamanujanTheta
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Section 8 Open Conjectures, Generating-Series Bridges, and Threshold Analysis

This module formalizes, in Lean with standard axioms, the Section 8 truncated generating-series
identities, combinatorial series rewrites `\eqref{eq:12}`, `\eqref{eq:12a}`, `\eqref{eq:13}`,
`\eqref{eq:13a}`, unconditional $k = 0$ bounds, conditional consequences (`\eqref{conj2_1}` and
the $6$-regular triangular double inequality), cross-conjecture implications, paper-notation
equivalences, and sharp threshold counterexamples in Cristina Ballantine and Mircea Merca,
"$6$-regular partitions: new combinatorial properties, congruences, and linear inequalities"
(`arXiv:2302.01253v1`).

## Main declarations

- **Carrier and truncated-sum bridges**: `b6_eq_regularCount`,
  `q2_eq_distinctAvoidingTwoModSixCount`, `rho_eq_triangularRho`,
  `alphaSeq_eq_sixPentagonalIndicator`, `betaSeq_eq_octagonalSignedIndicator`,
  `gammaSeq_eq_oblongRhoIndicator`, `truncatedOblongPartitionSum_eq_paper`,
  `truncatedTriangularRegularSum_six_eq_paper`, `truncatedPentagonalRegularDiff_eq_paper`,
  `truncatedSymPentagonalRegularDiff_eq_paper`, `truncatedPentagonalDistinctDiff_eq_paper`,
  `truncatedSymPentagonalDistinctDiff_eq_paper`.
- **Section 8.1 (Euler's partition function)**:
  `coeff_q2Series_sub_partitionSeries_mul_truncOblong_int`,
  `coeff_q2Series_sub_partitionSeries_mul_truncOblong_eq_zero_of_lt`,
  `X_pow_dvd_q2Series_sub_partitionSeries_mul_truncOblong`,
  `ballantineMercaEulerConjecture_iff_paper`, `ballantineMercaEulerModThreeConjecture_iff_paper`,
  `q2_le_pInt`, `q2_lt_pInt_of_two_le`, `conj2_1_pInt_of_modThree`,
  `conj2_1_mexEven_of_modThree`, `conj2_1_weak_pInt_of_euler`.
- **Section 8.2 ($6$-regular partitions)**:
  `expand_six_pentagonalSeries_mul_mkSeries`, `truncatedPentagonalRegularDiff_eq_tsum_mInt`,
  `expand_six_pentagonalSeries_mul_pTildeSeries`,
  `truncatedSymPentagonalRegularDiff_eq_tsum_pTildeInt`,
  `ballantineMercaRegularPentagonalConjecture_iff_paper`,
  `ballantineMercaRegularPentagonalConjecture_iff_eq12`,
  `ballantineMercaRegularSymPentagonalConjecture_iff_paper`,
  `ballantineMercaRegularSymPentagonalConjecture_iff_eq12a`,
  `ballantineMercaRegularSymPentagonalConjecture_of_pentagonal_paper`, `eq12a_of_eq12`,
  `not_ballantineMercaRegularSymPentagonalRawConjecture_paper`,
  `tprod_one_sub_six_eq_betaSeries`,
  `coeff_betaSeries_sub_bRegularSeries_mul_truncTriangular_int`,
  `coeff_betaSeries_sub_bRegularSeries_mul_truncTriangular_eq_zero_of_lt`,
  `X_pow_dvd_betaSeries_sub_bRegularSeries_mul_truncTriangular`,
  `ballantineMercaRegularTriangularConjecture_iff_paper`,
  `not_ballantineMercaRegularTriangularRawConjecture_paper`,
  `betaSeq_le_b6`, `betaSeq_lt_b6_of_pos`, `regular_triangular_double_ineq_of_conjecture`.
- **Section 8.3 ($Q_2(n)$)**:
  `tprod_rhoOblongSeries`, `rhoOblongSeries_mul_mkSeries`,
  `truncatedPentagonalDistinctDiff_eq_tsum_mInt`, `rhoOblongSeries_mul_pTildeSeries`,
  `truncatedSymPentagonalDistinctDiff_eq_tsum_pTildeInt`,
  `ballantineMercaDistinctPentagonalConjecture_iff_paper`,
  `ballantineMercaDistinctPentagonalConjecture_iff_eq13`,
  `ballantineMercaDistinctSymPentagonalConjecture_iff_paper`,
  `ballantineMercaDistinctSymPentagonalConjecture_iff_eq13a`,
  `ballantineMercaDistinctSymPentagonalConjecture_of_pentagonal_paper`, `eq13a_of_eq13`.
- **Concrete non-vacuity checks**: `open_conjectures_concrete_witnesses`.

## Source correspondence

Source file: `main.tex` (`arXiv:2302.01253v1`):

- Lines 927–955 (Section 8.1, Conjecture 1 and `\eqref{conj2_1}`):
  `coeff_q2Series_sub_partitionSeries_mul_truncOblong_int` through `conj2_1_weak_pInt_of_euler`.
- Lines 956–1005 (Section 8.2, `\ref{CJ2}`, `\eqref{eq:12}`, `\ref{CJ2a}`, `\eqref{eq:12a}`):
  `expand_six_pentagonalSeries_mul_mkSeries` through
  `not_ballantineMercaRegularSymPentagonalRawConjecture_paper`.
- Lines 1006–1035 (Section 8.2, Conjecture 4 and double inequality):
  `tprod_one_sub_six_eq_betaSeries` through `regular_triangular_double_ineq_of_conjecture`.
- Lines 1037–1097 (Section 8.3, `\ref{CJ5}`, `\eqref{eq:13}`, `\ref{CJ5a}`, `\eqref{eq:13a}`):
  `tprod_rhoOblongSeries` through `eq13a_of_eq13`.

## Formalization notes

- **Lines 990–996 and 1000–1004 (Conjecture 3 / eq. (19))**: The source states the
  strictness threshold $n \ge k(3k + 1)/2$ for the symmetric truncation
  `(-1)^{k-1} (\alpha_n - \sum_{j=-k}^k (-1)^j b_6(n - j(3j - 1)/2)) > 0`. At $k = 1$ and
  $n = 2 = 1 \cdot 4 / 2$, `truncatedSymPentagonalRegularDiff 1 2 = 0`
  (`cj2a_raw_counterexample_one_two`), refuting the raw threshold
  (`not_ballantineMercaRegularSymPentagonalRawConjecture_paper`). By
  `Nat.Partition.truncatedSymPentagonalRegularDiff_eq_add`, the leading term is
  $X^{(k + 1)(3k + 2)/2}$ (`n = 5` at `k = 1`); replacing the strictness threshold with
  $n \ge (k + 1)(3k + 2)/2$ gives the sharp conjecture
  `Nat.Partition.BallantineMercaRegularSymPentagonalConjecture`, which follows from `\ref{CJ2}`
  (`ballantineMercaRegularSymPentagonalConjecture_of_pentagonal_paper`).
- **Lines 1021–1029 (Conjecture 4 (ii))**: Branch `(ii)` states strict inequality
  $\sum_{j=0}^{3k+2} \rho_j b_6(n - j(j + 1)/2) < \beta_n$ for $n \ge (3k + 2)(3k + 3)/2$. At
  $k = 0$ and $n = 3 = 2 \cdot 3 / 2$, $b_6(3) - 2 b_6(2) + b_6(0) = 3 - 4 + 1 = 0 = \beta_3$
  (`conj4_raw_counterexample_zero_three`), refuting the raw threshold
  (`not_ballantineMercaRegularTriangularRawConjecture_paper`). The first potentially nonzero
  coefficient in the truncated series is at $(m + 1)(m + 2)/2$ for $m = 3k + 2$, namely
  $(3k + 3)(3k + 4)/2$ (`n \ge 6` at `k = 0`), giving the sharp conjecture
  `Nat.Partition.BallantineMercaRegularTriangularConjecture`.
-/

public section

namespace Papers.arxiv_2302_01253

open scoped Finset PowerSeries PowerSeries.WithPiTopology

/-! ### 1. Carrier Bridges, Arithmetic Helpers, and Paper-Form Rewrites -/

section CarrierBridges

/-- Bridge identifying `b6 n` with `Nat.Partition.regularCount 6 n`. -/
theorem b6_eq_regularCount (n : ℕ) : b6 n = Nat.Partition.regularCount 6 n := rfl

/-- Bridge identifying `q2 n` with `Nat.Partition.distinctAvoidingTwoModSixCount n`. -/
theorem q2_eq_distinctAvoidingTwoModSixCount (n : ℕ) :
    q2 n = Nat.Partition.distinctAvoidingTwoModSixCount n := rfl

/-- Bridge identifying `rho k` with `Nat.Partition.triangularRho k`. -/
theorem rho_eq_triangularRho (k : ℤ) : rho k = Nat.Partition.triangularRho k := rfl

/-- Bridge identifying `alphaSeq n` with `Nat.Partition.sixPentagonalIndicator n`. -/
theorem alphaSeq_eq_sixPentagonalIndicator (n : ℤ) :
    alphaSeq n = Nat.Partition.sixPentagonalIndicator n := rfl

/-- Bridge identifying `betaSeq n` with `Nat.Partition.octagonalSignedIndicator n`. -/
theorem betaSeq_eq_octagonalSignedIndicator (n : ℤ) :
    betaSeq n = Nat.Partition.octagonalSignedIndicator n := rfl

/-- Bridge identifying `gammaSeq n` with `Nat.Partition.oblongRhoIndicator n`. -/
theorem gammaSeq_eq_oblongRhoIndicator (n : ℕ) :
    gammaSeq n = Nat.Partition.oblongRhoIndicator n := rfl

/-- Integer division form of `pentagonal j`: `(pentagonal j : ℤ) = j * (3 * j - 1) / 2`. -/
theorem pentagonal_eq_ediv (j : ℤ) : (pentagonal j : ℤ) = j * (3 * j - 1) / 2 := by
  have hp := two_mul_natCast_pentagonal j
  omega

private lemma lt_abs_of_notMem_Icc {B j : ℤ} (hj : j ∉ Finset.Icc (-B) B) : B < |j| := by
  rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hj
  rcases hj with h | h
  · exact lt_of_lt_of_le (by omega) (neg_le_abs j)
  · exact lt_of_lt_of_le h (le_abs_self j)

private lemma hasFiniteSupport_Icc {M : Type*} [Zero M] (B : ℤ) {f : ℤ → M}
    (hf : ∀ j : ℤ, B < |j| → f j = 0) : Function.HasFiniteSupport f :=
  (Finset.Icc (-B) B).finite_toSet.subset fun j hj ↦
    by_contra fun hnot ↦ hj (hf j (lt_abs_of_notMem_Icc hnot))

private lemma hasFiniteSupport_range {M : Type*} [Zero M] (B : ℕ) {f : ℕ → M}
    (hf : ∀ j : ℕ, B ≤ j → f j = 0) : Function.HasFiniteSupport f :=
  (Finset.range B).finite_toSet.subset fun j hj ↦ by
    rw [Finset.mem_coe, Finset.mem_range]; by_contra! h; exact hj (hf j h)

private lemma nat_lt_pentagonal_of_lt_abs {n : ℕ} {k : ℤ} (hk : (n : ℤ) < |k|) :
    n < pentagonal k := by
  have h := two_mul_natCast_pentagonal k
  rcases le_or_gt 0 k with h0 | h0
  · rw [abs_of_nonneg h0] at hk; nlinarith
  · rw [abs_of_neg h0] at hk; nlinarith

private lemma nat_lt_six_mul_pentagonal {n : ℕ} {j : ℤ} (hj : (n : ℤ) < |j|) :
    n < 6 * pentagonal j := by
  have h := nat_lt_pentagonal_of_lt_abs hj; omega

private lemma three_mul_sub_one_eq_six_mul_pentagonal (j : ℤ) :
    3 * j * (3 * j - 1) = 6 * (pentagonal j : ℤ) := by
  have hp := two_mul_natCast_pentagonal j; linarith

private lemma two_mul_tri (k : ℕ) : 2 * (k * (k + 1) / 2) = k * (k + 1) :=
  Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_succ_self k))

private lemma tri_mono {a b : ℕ} (hab : a ≤ b) : a * (a + 1) / 2 ≤ b * (b + 1) / 2 := by
  have ha := two_mul_tri a; have hb := two_mul_tri b
  nlinarith

private lemma le_tri (k : ℕ) : k ≤ k * (k + 1) / 2 := by
  have h := two_mul_tri k; rcases k with _ | m <;> [simp; nlinarith]

private lemma coeff_mul_expand_six_pentagonal_finitary {R : Type*} [CommRing R] (f : R⟦X⟧)
    (n : ℕ) :
    (f * PowerSeries.expand 6 (NeZero.ne 6) (PowerSeries.pentagonalSeries R)).coeff n =
      ∑ j ∈ Finset.Icc (-(n : ℤ)) n, (j.negOnePow : R) *
        Int.extendZero (fun m ↦ f.coeff m) ((n : ℤ) - 3 * j * (3 * j - 1)) := by
  rw [PowerSeries.coeff_mul]
  let S : Finset ℤ := (Finset.Icc (-(n : ℤ)) n).filter (fun j ↦ 6 * pentagonal j ≤ n)
  have hS :
      ∑ ab ∈ Finset.antidiagonal n,
          f.coeff ab.1 * (PowerSeries.expand 6 (NeZero.ne 6) (PowerSeries.pentagonalSeries R)).coeff
            ab.2 =
        ∑ j ∈ S, f.coeff (n - 6 * pentagonal j) * (j.negOnePow : R) := by
    symm
    refine Finset.sum_of_injOn (fun j ↦ (n - 6 * pentagonal j, 6 * pentagonal j)) ?_ ?_ ?_ ?_
    · intro j₁ _ j₂ _ h
      have hp : 6 * pentagonal j₁ = 6 * pentagonal j₂ := congrArg Prod.snd h
      exact pentagonal_injective (by omega)
    · intro j hj
      rw [Finset.mem_coe, Finset.mem_filter] at hj
      rw [Finset.mem_coe, Finset.mem_antidiagonal]
      exact Nat.sub_add_cancel hj.2
    · intro ab hab hnot
      rw [Finset.mem_antidiagonal] at hab
      by_cases hd : 6 ∣ ab.2
      · obtain ⟨q, hq⟩ := hd
        by_cases hq_mem : q ∈ Set.range pentagonal
        · obtain ⟨j, hj⟩ := hq_mem
          exfalso; apply hnot
          have h6le : 6 * pentagonal j ≤ n := by omega
          have hj_abs : |j| ≤ (n : ℤ) := by
            by_contra! hlt
            have := nat_lt_six_mul_pentagonal hlt
            omega
          have hj_Icc : j ∈ Finset.Icc (-(n : ℤ)) n := by
            rw [Finset.mem_Icc]
            exact ⟨by linarith [neg_le_abs j], by linarith [le_abs_self j]⟩
          refine ⟨j, Finset.mem_filter.mpr ⟨hj_Icc, h6le⟩, ?_⟩
          exact Prod.ext (by dsimp only; omega) (by dsimp only; omega)
        · rw [hq, PowerSeries.coeff_expand_mul, PowerSeries.coeff_pentagonalSeries_eq_zero R hq_mem,
            mul_zero]
      · rw [PowerSeries.coeff_expand_of_not_dvd 6 (NeZero.ne 6) _ hd, mul_zero]
    · intro j _
      rw [PowerSeries.coeff_expand_mul, PowerSeries.coeff_pentagonalSeries_pentagonal]
  rw [hS, ← Finset.sum_subset
    (Finset.filter_subset (fun j ↦ 6 * pentagonal j ≤ n) (Finset.Icc (-(n : ℤ)) n))]
  · refine Finset.sum_congr rfl fun j hj ↦ ?_
    have h6le : 6 * pentagonal j ≤ n := (Finset.mem_filter.mp hj).2
    rw [three_mul_sub_one_eq_six_mul_pentagonal,
      show (n : ℤ) - 6 * (pentagonal j : ℤ) = ((n - 6 * pentagonal j : ℕ) : ℤ) by omega,
      Int.extendZero_natCast, mul_comm]
  · intro j hj1 hj2
    rw [Finset.mem_filter, not_and, not_le] at hj2
    have hlt := hj2 hj1
    rw [three_mul_sub_one_eq_six_mul_pentagonal, Int.extendZero_of_neg _ (by omega), mul_zero]

private lemma coeff_mul_rhoOblongSeries_finitary {R : Type*} [CommRing R] (f : R⟦X⟧) (n : ℕ) :
    (f * rhoOblongSeries R).coeff n =
      ∑ j ∈ Finset.range (n + 1), (rho j : R) *
        Int.extendZero (fun m ↦ f.coeff m) ((n : ℤ) - (j : ℤ) * ((j : ℤ) + 1)) := by
  rw [PowerSeries.coeff_mul]
  let S : Finset ℕ := (Finset.range (n + 1)).filter (fun j ↦ j * (j + 1) ≤ n)
  have hS :
      ∑ ab ∈ Finset.antidiagonal n, f.coeff ab.1 * (rhoOblongSeries R).coeff ab.2 =
        ∑ j ∈ S, f.coeff (n - j * (j + 1)) * (rho j : R) := by
    symm
    refine Finset.sum_of_injOn (fun j ↦ (n - j * (j + 1), j * (j + 1))) ?_ ?_ ?_ ?_
    · intro j₁ _ j₂ _ h
      exact gammaArg_injective (congrArg Prod.snd h)
    · intro j hj
      rw [Finset.mem_coe, Finset.mem_filter] at hj
      rw [Finset.mem_coe, Finset.mem_antidiagonal]
      exact Nat.sub_add_cancel hj.2
    · intro ab hab hnot
      rw [Finset.mem_antidiagonal] at hab
      by_cases hex : ∃ j : ℕ, j * (j + 1) = ab.2
      · obtain ⟨j, hj⟩ := hex
        exfalso; apply hnot
        have hj_le : j ≤ n := by
          have : j ≤ j * (j + 1) := Nat.le_mul_of_pos_right j (Nat.succ_pos j)
          omega
        refine ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hj_le), by omega⟩,
          Prod.ext (by dsimp only; omega) (by dsimp only; omega)⟩
      · push Not at hex
        rw [coeff_rhoOblongSeries_eq_zero R hex, mul_zero]
    · intro j _
      rw [coeff_rhoOblongSeries_oblong]
  rw [hS, ← Finset.sum_subset (Finset.filter_subset (fun j ↦ j * (j + 1) ≤ n)
    (Finset.range (n + 1)))]
  · refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hle : j * (j + 1) ≤ n := (Finset.mem_filter.mp hj).2
    have hcast : (n : ℤ) - (j : ℤ) * ((j : ℤ) + 1) = ((n - j * (j + 1) : ℕ) : ℤ) := by
      rw [Nat.cast_sub hle]; push_cast; rfl
    rw [hcast, Int.extendZero_natCast, mul_comm]
  · intro j hj1 hj2
    rw [Finset.mem_filter, not_and, not_le] at hj2
    have hlt := hj2 hj1
    have hneg : (n : ℤ) - (j : ℤ) * ((j : ℤ) + 1) < 0 := by
      have hlt' : (n : ℤ) < (j : ℤ) * ((j : ℤ) + 1) := by exact_mod_cast hlt
      linarith
    rw [Int.extendZero_of_neg _ hneg, mul_zero]

/-- Paper-notation rewrite for `Nat.Partition.truncatedOblongPartitionSum`. -/
theorem truncatedOblongPartitionSum_eq_paper (m n : ℕ) :
    Nat.Partition.truncatedOblongPartitionSum m n =
      ∑ j ∈ Finset.Iic m, rho j * (pInt ((n : ℤ) - (j : ℤ) * ((j : ℤ) + 1)) : ℤ) := by
  rw [Nat.Partition.truncatedOblongPartitionSum_def]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  split_ifs with h
  · have hcast : (n : ℤ) - (j : ℤ) * ((j : ℤ) + 1) = ((n - j * (j + 1) : ℕ) : ℤ) := by
      rw [Nat.cast_sub h]; push_cast; rfl
    rw [hcast, pInt_natCast, ← partitionCount_def, ← rho_eq_triangularRho]
  · have hneg : (n : ℤ) - (j : ℤ) * ((j : ℤ) + 1) < 0 := by
      have hlt : (n : ℤ) < (j : ℤ) * ((j : ℤ) + 1) := by exact_mod_cast Nat.lt_of_not_le h
      linarith
    rw [pInt_of_neg hneg, Nat.cast_zero, mul_zero]

/-- Paper-notation rewrite for `Nat.Partition.truncatedTriangularRegularSum 6`. -/
theorem truncatedTriangularRegularSum_six_eq_paper (m n : ℕ) :
    Nat.Partition.truncatedTriangularRegularSum 6 m n =
      ∑ j ∈ Finset.Iic m, rho j * (b6Int ((n : ℤ) - (j * (j + 1) / 2 : ℕ)) : ℤ) := by
  rw [Nat.Partition.truncatedTriangularRegularSum_def]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  split_ifs with h
  · have hcast : (n : ℤ) - (j * (j + 1) / 2 : ℕ) = ((n - j * (j + 1) / 2 : ℕ) : ℤ) := by omega
    rw [hcast, b6Int_natCast, b6_eq_regularCount, ← rho_eq_triangularRho]
  · rw [b6Int_of_neg (by omega), Nat.cast_zero, mul_zero]

/-- Paper-notation rewrite for `Nat.Partition.truncatedPentagonalRegularDiff`. -/
theorem truncatedPentagonalRegularDiff_eq_paper (k n : ℕ) :
    Nat.Partition.truncatedPentagonalRegularDiff k n =
      (-1 : ℤ) ^ k *
        (alphaSeq n -
          ∑ j ∈ Finset.Icc (-((k : ℤ) - 1)) (k : ℤ),
            j.negOnePow * (b6Int ((n : ℤ) - (pentagonal j : ℤ)) : ℤ)) := by
  rw [Nat.Partition.truncatedPentagonalRegularDiff_def, alphaSeq_eq_sixPentagonalIndicator]
  congr 2
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  split_ifs with h
  · rw [show (n : ℤ) - (pentagonal j : ℤ) = ((n - pentagonal j : ℕ) : ℤ) by omega,
      b6Int_natCast, b6_eq_regularCount]
  · rw [b6Int_of_neg (by omega), Nat.cast_zero, mul_zero]

/-- Paper-notation rewrite for `Nat.Partition.truncatedSymPentagonalRegularDiff`. -/
theorem truncatedSymPentagonalRegularDiff_eq_paper (k n : ℕ) :
    Nat.Partition.truncatedSymPentagonalRegularDiff k n =
      (-1 : ℤ) ^ (k - 1) *
        (alphaSeq n -
          ∑ j ∈ Finset.Icc (-(k : ℤ)) (k : ℤ),
            j.negOnePow * (b6Int ((n : ℤ) - (pentagonal j : ℤ)) : ℤ)) := by
  rw [Nat.Partition.truncatedSymPentagonalRegularDiff_def, alphaSeq_eq_sixPentagonalIndicator]
  congr 2
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  split_ifs with h
  · rw [show (n : ℤ) - (pentagonal j : ℤ) = ((n - pentagonal j : ℕ) : ℤ) by omega,
      b6Int_natCast, b6_eq_regularCount]
  · rw [b6Int_of_neg (by omega), Nat.cast_zero, mul_zero]

/-- Paper-notation rewrite for `Nat.Partition.truncatedPentagonalDistinctDiff`. -/
theorem truncatedPentagonalDistinctDiff_eq_paper (k n : ℕ) :
    Nat.Partition.truncatedPentagonalDistinctDiff k n =
      (-1 : ℤ) ^ k *
        (gammaSeq n -
          ∑ j ∈ Finset.Icc (-((k : ℤ) - 1)) (k : ℤ),
            j.negOnePow * (q2Int ((n : ℤ) - (pentagonal j : ℤ)) : ℤ)) := by
  rw [Nat.Partition.truncatedPentagonalDistinctDiff_def, gammaSeq_eq_oblongRhoIndicator]
  congr 2
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  split_ifs with h
  · rw [show (n : ℤ) - (pentagonal j : ℤ) = ((n - pentagonal j : ℕ) : ℤ) by omega,
      q2Int_natCast, q2_eq_distinctAvoidingTwoModSixCount]
  · rw [q2Int_of_neg (by omega), Nat.cast_zero, mul_zero]

/-- Paper-notation rewrite for `Nat.Partition.truncatedSymPentagonalDistinctDiff`. -/
theorem truncatedSymPentagonalDistinctDiff_eq_paper (k n : ℕ) :
    Nat.Partition.truncatedSymPentagonalDistinctDiff k n =
      (-1 : ℤ) ^ (k - 1) *
        (gammaSeq n -
          ∑ j ∈ Finset.Icc (-(k : ℤ)) (k : ℤ),
            j.negOnePow * (q2Int ((n : ℤ) - (pentagonal j : ℤ)) : ℤ)) := by
  rw [Nat.Partition.truncatedSymPentagonalDistinctDiff_def, gammaSeq_eq_oblongRhoIndicator]
  congr 2
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  split_ifs with h
  · rw [show (n : ℤ) - (pentagonal j : ℤ) = ((n - pentagonal j : ℕ) : ℤ) by omega,
      q2Int_natCast, q2_eq_distinctAvoidingTwoModSixCount]
  · rw [q2Int_of_neg (by omega), Nat.cast_zero, mul_zero]

end CarrierBridges

/-! ### 2. Section 8.1 — Euler's Partition Function $p(n)$ (`main.tex:927-955`) -/

section SectionEightOne

/-- Coefficient of $X^n$ in the Section 8.1 truncated generating series (`main.tex:932`) over any
commutative ring $R$:
`q2Series R - partitionSeries R * ∑_{j=0}^m ρ_j X^{j(j+1)}`. -/
theorem coeff_q2Series_sub_partitionSeries_mul_truncOblong (R : Type*) [CommRing R] (m n : ℕ) :
    (q2Series R -
        Nat.Partition.partitionSeries R *
          ∑ j ∈ Finset.Iic m, (rho j : R) • (PowerSeries.X : R⟦X⟧) ^ (j * (j + 1))).coeff n =
      (q2 n : R) -
        ∑ j ∈ Finset.Iic m,
          (rho j : R) * (pInt ((n : ℤ) - (j : ℤ) * ((j : ℤ) + 1)) : R) := by
  rw [map_sub, coeff_q2Series, Finset.mul_sum, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [mul_smul_comm, map_smul, smul_eq_mul, coeff_mul_X_pow_eq_extendZero]
  congr 1
  have hp : (fun r : ℕ ↦ (Nat.Partition.partitionSeries R).coeff r) =
      fun r : ℕ ↦ (partitionCount r : R) := funext fun r ↦ coeff_partitionSeries_eq R r
  rw [hp]
  have hmul_cast : ((j * (j + 1) : ℕ) : ℤ) = (j : ℤ) * ((j : ℤ) + 1) := by push_cast; rfl
  by_cases hle : j * (j + 1) ≤ n
  · have hcast' : (n : ℤ) - (j : ℤ) * ((j : ℤ) + 1) = ((n - j * (j + 1) : ℕ) : ℤ) := by
      rw [← hmul_cast]; omega
    rw [Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    rw [hcast', Int.extendZero_natCast, pInt_natCast]
  · have hneg : (n : ℤ) - (j : ℤ) * ((j : ℤ) + 1) < 0 := by rw [← hmul_cast]; omega
    rw [Nat.cast_mul, Nat.cast_add, Nat.cast_one, Int.extendZero_of_neg _ hneg,
      pInt_of_neg hneg, Nat.cast_zero]

/-- Integer specialization of `coeff_q2Series_sub_partitionSeries_mul_truncOblong` matching
`Q_2(n) - truncatedOblongPartitionSum m n`. -/
theorem coeff_q2Series_sub_partitionSeries_mul_truncOblong_int (m n : ℕ) :
    (q2Series ℤ -
        Nat.Partition.partitionSeries ℤ *
          ∑ j ∈ Finset.Iic m, rho j • (PowerSeries.X : ℤ⟦X⟧) ^ (j * (j + 1))).coeff n =
      (q2 n : ℤ) - Nat.Partition.truncatedOblongPartitionSum m n := by
  have h := coeff_q2Series_sub_partitionSeries_mul_truncOblong ℤ m n
  have hC : ∀ r : ℤ, PowerSeries.C r = (r : ℤ⟦X⟧) := fun r ↦ by
    simpa only [Int.cast_id] using map_intCast (PowerSeries.C : ℤ →+* ℤ⟦X⟧) r
  simp only [Algebra.smul_def, PowerSeries.algebraMap_eq, Int.cast_id, hC] at h
  simp only [zsmul_eq_mul]
  rw [truncatedOblongPartitionSum_eq_paper]
  exact h

/-- For $n < (m + 1)(m + 2)$, the coefficient of $X^n$ in
`q2Series R - partitionSeries R * ∑_{j=0}^m ρ_j X^{j(j+1)}` vanishes (`main.tex:936`). -/
theorem coeff_q2Series_sub_partitionSeries_mul_truncOblong_eq_zero_of_lt (R : Type*) [CommRing R]
    {m n : ℕ} (hn : n < (m + 1) * (m + 2)) :
    (q2Series R -
        Nat.Partition.partitionSeries R *
          ∑ j ∈ Finset.Iic m, (rho j : R) • (PowerSeries.X : R⟦X⟧) ^ (j * (j + 1))).coeff n =
      0 := by
  have hint :
      (q2Series ℤ -
          Nat.Partition.partitionSeries ℤ *
            ∑ j ∈ Finset.Iic m, rho j • (PowerSeries.X : ℤ⟦X⟧) ^ (j * (j + 1))).coeff n = 0 := by
    rw [coeff_q2Series_sub_partitionSeries_mul_truncOblong_int,
      truncatedOblongPartitionSum_eq_paper]
    have hq := q2_eq_sum_range_rho_mul_pInt n
    have hsub : Finset.range (n + 1) ⊆ Finset.Iic m ∪ Finset.range (n + 1) :=
      Finset.subset_union_right
    have hIic_sub : Finset.Iic m ⊆ Finset.Iic m ∪ Finset.range (n + 1) := Finset.subset_union_left
    have hzero1 : ∀ j ∈ Finset.Iic m ∪ Finset.range (n + 1), j ∉ Finset.range (n + 1) →
        rho j * (pInt ((n : ℤ) - (j : ℤ) * ((j : ℤ) + 1)) : ℤ) = 0 := by
      intro j _ hj
      rw [Finset.mem_range, not_lt] at hj
      have hneg : (n : ℤ) - (j : ℤ) * ((j : ℤ) + 1) < 0 := by nlinarith
      rw [pInt_of_neg hneg, Nat.cast_zero, mul_zero]
    have hzero2 : ∀ j ∈ Finset.Iic m ∪ Finset.range (n + 1), j ∉ Finset.Iic m →
        rho j * (pInt ((n : ℤ) - (j : ℤ) * ((j : ℤ) + 1)) : ℤ) = 0 := by
      intro j _ hj
      rw [Finset.mem_Iic, not_le] at hj
      have hlt : n < j * (j + 1) := lt_of_lt_of_le hn (by nlinarith)
      have hmul_cast : ((j * (j + 1) : ℕ) : ℤ) = (j : ℤ) * ((j : ℤ) + 1) := by push_cast; rfl
      have hneg : (n : ℤ) - (j : ℤ) * ((j : ℤ) + 1) < 0 := by rw [← hmul_cast]; omega
      rw [pInt_of_neg hneg, Nat.cast_zero, mul_zero]
    rw [Finset.sum_subset hsub hzero1] at hq
    rw [Finset.sum_subset hIic_sub hzero2, ← hq, sub_self]
  have hmap := congrArg (Int.castRingHom R) hint
  rw [map_zero, ← PowerSeries.coeff_map, map_sub, map_mul, map_q2Series,
    Nat.Partition.map_partitionSeries (Int.castRingHom R), map_sum] at hmap
  have hsum_map :
      ∑ j ∈ Finset.Iic m,
          PowerSeries.map (Int.castRingHom R)
            (rho j • (PowerSeries.X : ℤ⟦X⟧) ^ (j * (j + 1))) =
        ∑ j ∈ Finset.Iic m, (rho j : R) • (PowerSeries.X : R⟦X⟧) ^ (j * (j + 1)) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [zsmul_eq_mul, ← map_intCast (PowerSeries.C : ℤ →+* ℤ⟦X⟧) (rho j), map_mul,
      PowerSeries.map_C, map_intCast, map_pow, PowerSeries.map_X, PowerSeries.C_eq_algebraMap,
      ← Algebra.smul_def]
  rwa [hsum_map] at hmap

/-- Divisibility of `q2Series R - partitionSeries R * ∑_{j=0}^m ρ_j X^{j(j+1)}` by
`X^((m+1)*(m+2))`. -/
theorem X_pow_dvd_q2Series_sub_partitionSeries_mul_truncOblong (R : Type*) [CommRing R] (m : ℕ) :
    (PowerSeries.X : R⟦X⟧) ^ ((m + 1) * (m + 2)) ∣
      q2Series R -
        Nat.Partition.partitionSeries R *
          ∑ j ∈ Finset.Iic m, (rho j : R) • (PowerSeries.X : R⟦X⟧) ^ (j * (j + 1)) :=
  PowerSeries.X_pow_dvd_iff.mpr fun _ hn ↦
    coeff_q2Series_sub_partitionSeries_mul_truncOblong_eq_zero_of_lt R hn

/-- Paper-notation equivalence for Conjecture 1 (`main.tex:938-946`). -/
theorem ballantineMercaEulerConjecture_iff_paper :
    Nat.Partition.BallantineMercaEulerConjecture ↔
      ∀ n k : ℕ,
        ((q2 n : ℤ) ≤
            ∑ j ∈ Finset.Iic (3 * k),
              rho j * (pInt ((n : ℤ) - (j : ℤ) * ((j : ℤ) + 1)) : ℤ) ∧
          ((3 * k + 1) * (3 * k + 2) ≤ n →
            (q2 n : ℤ) <
              ∑ j ∈ Finset.Iic (3 * k),
                rho j * (pInt ((n : ℤ) - (j : ℤ) * ((j : ℤ) + 1)) : ℤ))) ∧
        (∑ j ∈ Finset.Iic (3 * k + 1),
              rho j * (pInt ((n : ℤ) - (j : ℤ) * ((j : ℤ) + 1)) : ℤ) ≤
            (q2 n : ℤ) ∧
          ((3 * k + 2) * (3 * k + 3) ≤ n →
            ∑ j ∈ Finset.Iic (3 * k + 1),
                rho j * (pInt ((n : ℤ) - (j : ℤ) * ((j : ℤ) + 1)) : ℤ) <
              (q2 n : ℤ))) := by
  rw [Nat.Partition.ballantineMercaEulerConjecture_iff]
  simp only [← q2_eq_distinctAvoidingTwoModSixCount, truncatedOblongPartitionSum_eq_paper]

/-- Paper-notation equivalence for the full modulo-$3$ Section 8.1 series conjecture
(`main.tex:931-936`). -/
theorem ballantineMercaEulerModThreeConjecture_iff_paper :
    Nat.Partition.BallantineMercaEulerModThreeConjecture ↔
      ∀ n m : ℕ,
        (m % 3 = 0 →
          (q2 n : ℤ) ≤
              ∑ j ∈ Finset.Iic m,
                rho j * (pInt ((n : ℤ) - (j : ℤ) * ((j : ℤ) + 1)) : ℤ) ∧
            ((m + 1) * (m + 2) ≤ n →
              (q2 n : ℤ) <
                ∑ j ∈ Finset.Iic m,
                  rho j * (pInt ((n : ℤ) - (j : ℤ) * ((j : ℤ) + 1)) : ℤ))) ∧
        (m % 3 ≠ 0 →
          ∑ j ∈ Finset.Iic m,
                rho j * (pInt ((n : ℤ) - (j : ℤ) * ((j : ℤ) + 1)) : ℤ) ≤
              (q2 n : ℤ) ∧
            ((m + 1) * (m + 2) ≤ n →
              ∑ j ∈ Finset.Iic m,
                  rho j * (pInt ((n : ℤ) - (j : ℤ) * ((j : ℤ) + 1)) : ℤ) <
                (q2 n : ℤ))) := by
  rw [Nat.Partition.ballantineMercaEulerModThreeConjecture_iff]
  simp only [← q2_eq_distinctAvoidingTwoModSixCount, truncatedOblongPartitionSum_eq_paper]

/-- Unconditional $k = 0$ weak bound of Conjecture 1 (i): $Q_2(n) \le p(n)$ for all $n \ge 0$. -/
theorem q2_le_pInt (n : ℕ) : (q2 n : ℤ) ≤ (pInt n : ℤ) := by
  rw [pInt_natCast, partitionCount_def, q2_eq_distinctAvoidingTwoModSixCount]
  exact_mod_cast Nat.Partition.distinctAvoidingTwoModSixCount_le_card_partition n

/-- Unconditional $k = 0$ strict bound of Conjecture 1 (i): $Q_2(n) < p(n)$ for $n \ge 2$. -/
theorem q2_lt_pInt_of_two_le {n : ℕ} (hn : 2 ≤ n) : (q2 n : ℤ) < (pInt n : ℤ) := by
  rw [pInt_natCast, partitionCount_def, q2_eq_distinctAvoidingTwoModSixCount]
  exact_mod_cast Nat.Partition.distinctAvoidingTwoModSixCount_lt_card_partition hn

/-- Conditional double inequality `\eqref{conj2_1}` (`main.tex:951`) from
`Nat.Partition.BallantineMercaEulerModThreeConjecture`:
$p(n) - 2 p(n - 2) + p(n - 6) \le Q_2(n) \le p(n) - 2 p(n - 2) + p(n - 6) + p(n - 12)$. -/
theorem conj2_1_pInt_of_modThree (h : Nat.Partition.BallantineMercaEulerModThreeConjecture)
    (n : ℕ) :
    (pInt n : ℤ) - 2 * (pInt ((n : ℤ) - 2) : ℤ) + (pInt ((n : ℤ) - 6) : ℤ) ≤ (q2 n : ℤ) ∧
      (q2 n : ℤ) ≤
        (pInt n : ℤ) - 2 * (pInt ((n : ℤ) - 2) : ℤ) + (pInt ((n : ℤ) - 6) : ℤ) +
          (pInt ((n : ℤ) - 12) : ℤ) := by
  have hb := Nat.Partition.truncatedOblongPartitionSum_two_le_and_le_three_of_modThree h n
  rw [← q2_eq_distinctAvoidingTwoModSixCount, truncatedOblongPartitionSum_eq_paper,
    truncatedOblongPartitionSum_eq_paper] at hb
  have hIic2 : Finset.Iic (2 : ℕ) = {0, 1, 2} := by decide
  have hIic3 : Finset.Iic (3 : ℕ) = {0, 1, 2, 3} := by decide
  rw [hIic2, Finset.sum_insert (by decide), Finset.sum_pair (by decide)] at hb
  rw [hIic3, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_pair (by decide)] at hb
  norm_num [rho_zero, rho_one, rho_two, rho_three_mul] at hb
  rw [show (3 : ℤ) = 3 * 1 by decide, rho_three_mul] at hb
  rw [pInt_natCast]
  exact ⟨by linarith, by linarith⟩

/-- Even minimal excludant ($\mathrm{mex}_{2,2}$) form of `\eqref{conj2_1}` (`main.tex:954`):
$pm_2(n) - pm_4(n) \le Q_2(n) \le pm_2(n) - pm_4(n) + pm_{> 6}(n)$. -/
theorem conj2_1_mexEven_of_modThree (h : Nat.Partition.BallantineMercaEulerModThreeConjecture)
    (n : ℕ) :
    (pmEven 1 n : ℤ) - (pmEven 2 n : ℤ) ≤ (q2 n : ℤ) ∧
      (q2 n : ℤ) ≤ (pmEven 1 n : ℤ) - (pmEven 2 n : ℤ) + (pmEvenGt 3 n : ℤ) := by
  obtain ⟨hlo, hhi⟩ := conj2_1_pInt_of_modThree h n
  rw [pInt_natCast] at hlo hhi
  have h1 := pmEven_succ_eq_pInt_sub 0 n
  have h2 := pmEven_succ_eq_pInt_sub 1 n
  have hgt := pmEvenGt_eq_pInt_sub 3 n
  simp only [Nat.cast_zero, zero_add, zero_mul, sub_zero, pInt_natCast, Nat.cast_one,
    Nat.cast_ofNat] at h1 h2 hgt
  norm_num at h1 h2 hgt
  exact ⟨by linarith, by linarith⟩

/-- Weaker conditional double inequality directly from
`Nat.Partition.BallantineMercaEulerConjecture` ($m = 1$ and $m = 3$):
$p(n) - 2 p(n - 2) \le Q_2(n) \le p(n) - 2 p(n - 2) + p(n - 6) + p(n - 12)$. -/
theorem conj2_1_weak_pInt_of_euler (h : Nat.Partition.BallantineMercaEulerConjecture) (n : ℕ) :
    (pInt n : ℤ) - 2 * (pInt ((n : ℤ) - 2) : ℤ) ≤ (q2 n : ℤ) ∧
      (q2 n : ℤ) ≤
        (pInt n : ℤ) - 2 * (pInt ((n : ℤ) - 2) : ℤ) + (pInt ((n : ℤ) - 6) : ℤ) +
          (pInt ((n : ℤ) - 12) : ℤ) := by
  have hb := Nat.Partition.truncatedOblongPartitionSum_one_le_and_le_three_of_euler h n
  rw [← q2_eq_distinctAvoidingTwoModSixCount, truncatedOblongPartitionSum_eq_paper,
    truncatedOblongPartitionSum_eq_paper] at hb
  have hIic1 : Finset.Iic (1 : ℕ) = {0, 1} := by decide
  have hIic3 : Finset.Iic (3 : ℕ) = {0, 1, 2, 3} := by decide
  rw [hIic1, Finset.sum_pair (by decide)] at hb
  rw [hIic3, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_pair (by decide)] at hb
  norm_num [rho_zero, rho_one, rho_two] at hb
  rw [show (3 : ℤ) = 3 * 1 by decide, rho_three_mul] at hb
  rw [pInt_natCast]
  exact ⟨by linarith, by linarith⟩

end SectionEightOne

/-! ### 3. Section 8.2 — $6$-Regular Partitions (`main.tex:956-1035`) -/

section SectionEightTwo

/-- Generating-series identity for Conjecture `\ref{CJ2}` and `\eqref{eq:12}` (`1 ≤ k`):
$(-1)^k \left((X^6; X^6)_\infty - b_6(X) \sum_{j = -(k - 1)}^k (-1)^j X^{j(3j - 1)/2}\right)
= (X^6; X^6)_\infty \sum_{n \ge 0} M_k(n) X^n$. -/
theorem expand_six_pentagonalSeries_mul_mkSeries (R : Type*) [CommRing R] {k : ℕ}
    (hk : 1 ≤ k) :
    (-1 : R) ^ k •
        (PowerSeries.expand 6 (NeZero.ne 6) (PowerSeries.pentagonalSeries R) -
          bRegularSeries R 6 * truncAMSeries R k) =
      PowerSeries.expand 6 (NeZero.ne 6) (PowerSeries.pentagonalSeries R) * mkSeries R k := by
  have hbase := congrArg (bRegularSeries R 6 * ·) (pentagonalSeries_mul_mkSeries_eq R hk)
  have hpow : (-1 : R) ^ (k - 1) = -((-1 : R) ^ k) := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
    rw [Nat.add_sub_cancel, pow_succ', neg_one_mul, neg_neg]
  rw [← mul_assoc, bRegularSeries_six_mul_pentagonalSeries, mul_smul_comm, mul_sub,
    bRegularSeries_six_mul_pentagonalSeries, hpow, neg_smul, ← smul_neg, neg_sub] at hbase
  exact hbase.symm

/-- Finite-sum form of `\eqref{eq:12}` (`1 ≤ k`). -/
theorem truncatedPentagonalRegularDiff_eq_sum_Icc_mInt (n : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    Nat.Partition.truncatedPentagonalRegularDiff k n =
      ∑ j ∈ Finset.Icc (-(n : ℤ)) n,
        j.negOnePow * (mInt k ((n : ℤ) - 3 * j * (3 * j - 1)) : ℤ) := by
  have h := congrArg (PowerSeries.coeff n) (expand_six_pentagonalSeries_mul_mkSeries ℤ hk)
  rw [map_smul, smul_eq_mul, map_sub, mul_comm (PowerSeries.expand 6 _ _),
    coeff_mul_expand_six_pentagonal_finitary (mkSeries ℤ k) n, coeff_mul_truncAMSeries] at h
  have hpent : (PowerSeries.expand 6 (NeZero.ne 6) (PowerSeries.pentagonalSeries ℤ)).coeff n =
      alphaSeq n := by
    by_cases hd : 6 ∣ n
    · obtain ⟨q, rfl⟩ := hd; rw [PowerSeries.coeff_expand_mul]
      by_cases hq : q ∈ Set.range pentagonal
      · obtain ⟨m, hm⟩ := hq
        rw [← hm, PowerSeries.coeff_pentagonalSeries_pentagonal, Int.cast_id,
          show ((6 * pentagonal m : ℕ) : ℤ) = 3 * m * (3 * m - 1) by
            rw [Nat.cast_mul, Nat.cast_ofNat, three_mul_sub_one_eq_six_mul_pentagonal],
          alphaSeq_eval]
      · rw [PowerSeries.coeff_pentagonalSeries_eq_zero ℤ hq, alphaSeq_eq_zero_of_forall_ne]
        intro m heq; rw [three_mul_sub_one_eq_six_mul_pentagonal] at heq
        exact hq ⟨m, Nat.mul_left_cancel (by decide : 0 < 6) (by exact_mod_cast heq.symm)⟩
    · rw [PowerSeries.coeff_expand_of_not_dvd 6 (NeZero.ne 6) _ hd, alphaSeq_eq_zero_of_forall_ne]
      intro m heq; rw [three_mul_sub_one_eq_six_mul_pentagonal] at heq
      exact hd ⟨pentagonal m, by exact_mod_cast heq⟩
  have hb_fun : (fun r : ℕ ↦ (bRegularSeries ℤ 6).coeff r) = fun r : ℕ ↦ (b6 r : ℤ) :=
    funext fun r ↦ by rw [coeff_bRegularSeries, b6_def]
  have hm_fun : (fun r : ℕ ↦ (mkSeries ℤ k).coeff r) = fun r : ℕ ↦ (mCount k r : ℤ) :=
    funext fun r ↦ coeff_mkSeries ℤ k r
  simp only [hpent, Int.cast_id, hb_fun, hm_fun, ← Int.natCast_extendZero b6,
    ← Int.natCast_extendZero (mCount k), ← b6Int_def, ← mInt_def] at h
  rw [truncatedPentagonalRegularDiff_eq_paper]
  exact h

/-- Bilateral `finsum` form of `\eqref{eq:12}` (`1 ≤ k`). -/
theorem truncatedPentagonalRegularDiff_eq_finsum_mInt (n : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    Nat.Partition.truncatedPentagonalRegularDiff k n =
      ∑ᶠ j : ℤ, j.negOnePow * (mInt k ((n : ℤ) - 3 * j * (3 * j - 1)) : ℤ) := by
  rw [truncatedPentagonalRegularDiff_eq_sum_Icc_mInt n hk, ← Int.finsum_eq_sum_Icc_symm]
  intro j hj
  rw [three_mul_sub_one_eq_six_mul_pentagonal,
    mInt_of_neg k (by have := nat_lt_six_mul_pentagonal hj; omega), Nat.cast_zero, mul_zero]

/-- Bilateral `tsum` identity `\eqref{eq:12}` (`main.tex:983`, `1 ≤ k`):
`truncatedPentagonalRegularDiff k n = ∑' j : ℤ, (-1)^j M_k(n - 3j(3j - 1))`. -/
theorem truncatedPentagonalRegularDiff_eq_tsum_mInt (n : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    Nat.Partition.truncatedPentagonalRegularDiff k n =
      ∑' j : ℤ, j.negOnePow * (mInt k ((n : ℤ) - 3 * j * (3 * j - 1)) : ℤ) := by
  rw [tsum_eq_finsum (hasFiniteSupport_Icc n fun j hj ↦ by
    rw [three_mul_sub_one_eq_six_mul_pentagonal,
      mInt_of_neg k (by have := nat_lt_six_mul_pentagonal hj; omega), Nat.cast_zero, mul_zero])]
  exact truncatedPentagonalRegularDiff_eq_finsum_mInt n hk

/-- Generating-series identity for Conjecture `\ref{CJ2a}` and `\eqref{eq:12a}` (`1 ≤ k`):
$(-1)^{k - 1} \left((X^6; X^6)_\infty - b_6(X) \sum_{j = -k}^k (-1)^j X^{j(3j - 1)/2}\right)
= (X^6; X^6)_\infty \sum_{n \ge 0} \widetilde{P}_k(n) X^n$. -/
theorem expand_six_pentagonalSeries_mul_pTildeSeries (R : Type*) [CommRing R] {k : ℕ}
    (hk : 1 ≤ k) :
    (-1 : R) ^ (k - 1) •
        (PowerSeries.expand 6 (NeZero.ne 6) (PowerSeries.pentagonalSeries R) -
          bRegularSeries R 6 * truncXZSeries R k) =
      PowerSeries.expand 6 (NeZero.ne 6) (PowerSeries.pentagonalSeries R) *
        pTildeSeries R k := by
  have hbase := congrArg (bRegularSeries R 6 * ·) (pentagonalSeries_mul_pTildeSeries_eq R k)
  have hpow : (-1 : R) ^ k = -((-1 : R) ^ (k - 1)) := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
    rw [Nat.add_sub_cancel, pow_succ', neg_one_mul]
  rw [← mul_assoc, bRegularSeries_six_mul_pentagonalSeries, mul_smul_comm, mul_sub,
    bRegularSeries_six_mul_pentagonalSeries, hpow, neg_smul, ← smul_neg, neg_sub] at hbase
  exact hbase.symm

/-- Finite-sum form of `\eqref{eq:12a}` (`1 ≤ k`). -/
theorem truncatedSymPentagonalRegularDiff_eq_sum_Icc_pTildeInt (n : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    Nat.Partition.truncatedSymPentagonalRegularDiff k n =
      ∑ j ∈ Finset.Icc (-(n : ℤ)) n,
        j.negOnePow * (pTildeInt k ((n : ℤ) - 3 * j * (3 * j - 1)) : ℤ) := by
  have h := congrArg (PowerSeries.coeff n) (expand_six_pentagonalSeries_mul_pTildeSeries ℤ hk)
  rw [map_smul, smul_eq_mul, map_sub, mul_comm (PowerSeries.expand 6 _ _),
    coeff_mul_expand_six_pentagonal_finitary (pTildeSeries ℤ k) n, coeff_mul_truncXZSeries] at h
  have hpent : (PowerSeries.expand 6 (NeZero.ne 6) (PowerSeries.pentagonalSeries ℤ)).coeff n =
      alphaSeq n := by
    by_cases hd : 6 ∣ n
    · obtain ⟨q, rfl⟩ := hd; rw [PowerSeries.coeff_expand_mul]
      by_cases hq : q ∈ Set.range pentagonal
      · obtain ⟨m, hm⟩ := hq
        rw [← hm, PowerSeries.coeff_pentagonalSeries_pentagonal, Int.cast_id,
          show ((6 * pentagonal m : ℕ) : ℤ) = 3 * m * (3 * m - 1) by
            rw [Nat.cast_mul, Nat.cast_ofNat, three_mul_sub_one_eq_six_mul_pentagonal],
          alphaSeq_eval]
      · rw [PowerSeries.coeff_pentagonalSeries_eq_zero ℤ hq, alphaSeq_eq_zero_of_forall_ne]
        intro m heq; rw [three_mul_sub_one_eq_six_mul_pentagonal] at heq
        exact hq ⟨m, Nat.mul_left_cancel (by decide : 0 < 6) (by exact_mod_cast heq.symm)⟩
    · rw [PowerSeries.coeff_expand_of_not_dvd 6 (NeZero.ne 6) _ hd, alphaSeq_eq_zero_of_forall_ne]
      intro m heq; rw [three_mul_sub_one_eq_six_mul_pentagonal] at heq
      exact hd ⟨pentagonal m, by exact_mod_cast heq⟩
  have hb_fun : (fun r : ℕ ↦ (bRegularSeries ℤ 6).coeff r) = fun r : ℕ ↦ (b6 r : ℤ) :=
    funext fun r ↦ by rw [coeff_bRegularSeries, b6_def]
  have hp_fun : (fun r : ℕ ↦ (pTildeSeries ℤ k).coeff r) = fun r : ℕ ↦ (pTildeCount k r : ℤ) :=
    funext fun r ↦ coeff_pTildeSeries ℤ k r
  simp only [hpent, Int.cast_id, hb_fun, hp_fun, ← Int.natCast_extendZero b6,
    ← Int.natCast_extendZero (pTildeCount k), ← b6Int_def, ← pTildeInt_def] at h
  rw [truncatedSymPentagonalRegularDiff_eq_paper]
  exact h

/-- Bilateral `finsum` form of `\eqref{eq:12a}` (`1 ≤ k`). -/
theorem truncatedSymPentagonalRegularDiff_eq_finsum_pTildeInt (n : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    Nat.Partition.truncatedSymPentagonalRegularDiff k n =
      ∑ᶠ j : ℤ, j.negOnePow * (pTildeInt k ((n : ℤ) - 3 * j * (3 * j - 1)) : ℤ) := by
  rw [truncatedSymPentagonalRegularDiff_eq_sum_Icc_pTildeInt n hk, ← Int.finsum_eq_sum_Icc_symm]
  intro j hj
  rw [three_mul_sub_one_eq_six_mul_pentagonal,
    pTildeInt_of_neg k (by have := nat_lt_six_mul_pentagonal hj; omega), Nat.cast_zero, mul_zero]

/-- Bilateral `tsum` identity `\eqref{eq:12a}` (`main.tex:1002`, `1 ≤ k`):
`truncatedSymPentagonalRegularDiff k n = ∑' j : ℤ, (-1)^j \widetilde{P}_k(n - 3j(3j - 1))`. -/
theorem truncatedSymPentagonalRegularDiff_eq_tsum_pTildeInt (n : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    Nat.Partition.truncatedSymPentagonalRegularDiff k n =
      ∑' j : ℤ, j.negOnePow * (pTildeInt k ((n : ℤ) - 3 * j * (3 * j - 1)) : ℤ) := by
  rw [tsum_eq_finsum (hasFiniteSupport_Icc n fun j hj ↦ by
    rw [three_mul_sub_one_eq_six_mul_pentagonal,
      pTildeInt_of_neg k (by have := nat_lt_six_mul_pentagonal hj; omega), Nat.cast_zero,
      mul_zero])]
  exact truncatedSymPentagonalRegularDiff_eq_finsum_pTildeInt n hk

/-- Paper-notation equivalence for Conjecture `\ref{CJ2}` (`main.tex:972-978`). -/
theorem ballantineMercaRegularPentagonalConjecture_iff_paper :
    Nat.Partition.BallantineMercaRegularPentagonalConjecture ↔
      ∀ n k : ℕ, 0 < k →
        0 ≤
            (-1 : ℤ) ^ k *
              (alphaSeq n -
                ∑ j ∈ Finset.Icc (-((k : ℤ) - 1)) (k : ℤ),
                  j.negOnePow * (b6Int ((n : ℤ) - (pentagonal j : ℤ)) : ℤ)) ∧
          (k * (3 * k + 1) / 2 ≤ n →
            0 <
              (-1 : ℤ) ^ k *
                (alphaSeq n -
                  ∑ j ∈ Finset.Icc (-((k : ℤ) - 1)) (k : ℤ),
                    j.negOnePow * (b6Int ((n : ℤ) - (pentagonal j : ℤ)) : ℤ))) := by
  rw [Nat.Partition.ballantineMercaRegularPentagonalConjecture_iff]
  simp only [truncatedPentagonalRegularDiff_eq_paper]

/-- Equivalence between Conjecture `\ref{CJ2}` and `\eqref{eq:12}` (`main.tex:983-985`). -/
theorem ballantineMercaRegularPentagonalConjecture_iff_eq12 :
    Nat.Partition.BallantineMercaRegularPentagonalConjecture ↔
      ∀ n k : ℕ, 0 < k →
        0 ≤ ∑' j : ℤ, j.negOnePow * (mInt k ((n : ℤ) - 3 * j * (3 * j - 1)) : ℤ) ∧
          (k * (3 * k + 1) / 2 ≤ n →
            0 < ∑' j : ℤ, j.negOnePow * (mInt k ((n : ℤ) - 3 * j * (3 * j - 1)) : ℤ)) := by
  rw [Nat.Partition.ballantineMercaRegularPentagonalConjecture_iff]
  refine forall_congr' fun n ↦ forall_congr' fun k ↦ forall_congr' fun hk ↦ ?_
  rw [truncatedPentagonalRegularDiff_eq_tsum_mInt n hk]

/-- Paper-notation equivalence for sharp Conjecture `\ref{CJ2a}` (`main.tex:990-996`, with
sharp threshold `n ≥ (k + 1)(3k + 2)/2`). -/
theorem ballantineMercaRegularSymPentagonalConjecture_iff_paper :
    Nat.Partition.BallantineMercaRegularSymPentagonalConjecture ↔
      ∀ n k : ℕ, 0 < k →
        0 ≤
            (-1 : ℤ) ^ (k - 1) *
              (alphaSeq n -
                ∑ j ∈ Finset.Icc (-(k : ℤ)) (k : ℤ),
                  j.negOnePow * (b6Int ((n : ℤ) - (pentagonal j : ℤ)) : ℤ)) ∧
          ((k + 1) * (3 * k + 2) / 2 ≤ n →
            0 <
              (-1 : ℤ) ^ (k - 1) *
                (alphaSeq n -
                  ∑ j ∈ Finset.Icc (-(k : ℤ)) (k : ℤ),
                    j.negOnePow * (b6Int ((n : ℤ) - (pentagonal j : ℤ)) : ℤ))) := by
  rw [Nat.Partition.ballantineMercaRegularSymPentagonalConjecture_iff]
  simp only [truncatedSymPentagonalRegularDiff_eq_paper]

/-- Equivalence between sharp Conjecture `\ref{CJ2a}` and sharp `\eqref{eq:12a}`
(`main.tex:1002-1004`). -/
theorem ballantineMercaRegularSymPentagonalConjecture_iff_eq12a :
    Nat.Partition.BallantineMercaRegularSymPentagonalConjecture ↔
      ∀ n k : ℕ, 0 < k →
        0 ≤ ∑' j : ℤ, j.negOnePow * (pTildeInt k ((n : ℤ) - 3 * j * (3 * j - 1)) : ℤ) ∧
          ((k + 1) * (3 * k + 2) / 2 ≤ n →
            0 < ∑' j : ℤ, j.negOnePow * (pTildeInt k ((n : ℤ) - 3 * j * (3 * j - 1)) : ℤ)) := by
  rw [Nat.Partition.ballantineMercaRegularSymPentagonalConjecture_iff]
  refine forall_congr' fun n ↦ forall_congr' fun k ↦ forall_congr' fun hk ↦ ?_
  rw [truncatedSymPentagonalRegularDiff_eq_tsum_pTildeInt n hk]

/-- Implication `\ref{CJ2} → \ref{CJ2a}` (sharp threshold) in paper notation. -/
theorem ballantineMercaRegularSymPentagonalConjecture_of_pentagonal_paper
    (h : Nat.Partition.BallantineMercaRegularPentagonalConjecture) :
    Nat.Partition.BallantineMercaRegularSymPentagonalConjecture :=
  Nat.Partition.ballantineMercaRegularSymPentagonalConjecture_of_pentagonal h

/-- Implication `\eqref{eq:12} → \eqref{eq:12a}` (`main.tex:1004`, with sharp strictness threshold
`n ≥ (k + 1)(3k + 2)/2`). -/
theorem eq12a_of_eq12
    (h :
      ∀ n k : ℕ, 0 < k →
        0 ≤ ∑' j : ℤ, j.negOnePow * (mInt k ((n : ℤ) - 3 * j * (3 * j - 1)) : ℤ) ∧
          (k * (3 * k + 1) / 2 ≤ n →
            0 < ∑' j : ℤ, j.negOnePow * (mInt k ((n : ℤ) - 3 * j * (3 * j - 1)) : ℤ))) :
    ∀ n k : ℕ, 0 < k →
      0 ≤ ∑' j : ℤ, j.negOnePow * (pTildeInt k ((n : ℤ) - 3 * j * (3 * j - 1)) : ℤ) ∧
        ((k + 1) * (3 * k + 2) / 2 ≤ n →
          0 < ∑' j : ℤ, j.negOnePow * (pTildeInt k ((n : ℤ) - 3 * j * (3 * j - 1)) : ℤ)) :=
  ballantineMercaRegularSymPentagonalConjecture_iff_eq12a.mp
    (Nat.Partition.ballantineMercaRegularSymPentagonalConjecture_of_pentagonal
      (ballantineMercaRegularPentagonalConjecture_iff_eq12.mpr h))

/-- Explicit paper-notation witness for the `\ref{CJ2a}` raw-threshold erratum (`k = 1, n = 2`
yields `0`, while strict positivity first occurs at `n = 5`). -/
theorem cj2a_raw_counterexample_one_two :
    ((-1 : ℤ) ^ (1 - 1) *
        (alphaSeq 2 -
          ∑ j ∈ Finset.Icc (-1 : ℤ) 1, j.negOnePow * (b6Int (2 - (pentagonal j : ℤ)) : ℤ)) =
        0) ∧
      ((-1 : ℤ) ^ (1 - 1) *
        (alphaSeq 5 -
          ∑ j ∈ Finset.Icc (-1 : ℤ) 1, j.negOnePow * (b6Int (5 - (pentagonal j : ℤ)) : ℤ)) =
        1) := by
  have h2 := Nat.Partition.truncatedSymPentagonalRegularDiff_one_two
  have h5 := Nat.Partition.truncatedSymPentagonalRegularDiff_one_five
  rw [truncatedSymPentagonalRegularDiff_eq_paper] at h2 h5
  exact ⟨by simpa using h2, by simpa using h5⟩

/-- Disproof of the literal `\ref{CJ2a}` strictness threshold `n ≥ k(3k + 1)/2`
(`main.tex:995`, witnessed at `k = 1, n = 2`). -/
theorem not_ballantineMercaRegularSymPentagonalRawConjecture_paper :
    ¬ Nat.Partition.BallantineMercaRegularSymPentagonalRawConjecture :=
  Nat.Partition.not_ballantineMercaRegularSymPentagonalRawConjecture

/-- Infinite-product match for the Section 8.2 series (`main.tex:1009`):
`(X, X^5, X^6; X^6)_∞ = ∑_{n \ge 0} \beta_n X^n`. -/
theorem tprod_one_sub_six_eq_betaSeries (R : Type*) [CommRing R] [TopologicalSpace R]
    [T2Space R] :
    (∏' k : ℕ, (1 - (PowerSeries.X : R⟦X⟧) ^ (6 * k + 1))) *
        (∏' k : ℕ, (1 - (PowerSeries.X : R⟦X⟧) ^ (6 * k + 5))) *
        (∏' k : ℕ, (1 - (PowerSeries.X : R⟦X⟧) ^ (6 * (k + 1)))) =
      PowerSeries.mk fun n ↦ (betaSeq n : R) := by
  calc
    (∏' k : ℕ, (1 - (PowerSeries.X : R⟦X⟧) ^ (6 * k + 1))) *
        (∏' k : ℕ, (1 - (PowerSeries.X : R⟦X⟧) ^ (6 * k + 5))) *
        (∏' k : ℕ, (1 - (PowerSeries.X : R⟦X⟧) ^ (6 * (k + 1))))
      = (∏' k : ℕ, (1 - (PowerSeries.X : R⟦X⟧) ^ (6 * k + 1))) *
          (∏' k : ℕ, (1 - (PowerSeries.X : R⟦X⟧) ^ (6 * k + 5))) *
          (bRegularSeries R 6 * PowerSeries.pentagonalSeries R) := by
          rw [← bRegularSeries_mul_tprod_one_sub_X_pow R (by decide : 0 < 6),
            PowerSeries.WithPiTopology.tprod_one_sub_X_pow R]
    _ = bRegularSeries R 6 *
          (PowerSeries.pentagonalSeries R *
            (∏' k : ℕ, (1 - (PowerSeries.X : R⟦X⟧) ^ (6 * k + 1))) *
            (∏' k : ℕ, (1 - (PowerSeries.X : R⟦X⟧) ^ (6 * k + 5)))) := by ring
    _ = bRegularSeries R 6 * rhoTriSeries R := by
          rw [pentagonalSeries_mul_tprod_one_sub_six_eq_rhoTriSeries]
    _ = PowerSeries.mk fun n ↦ (betaSeq n : R) := bRegularSeries_six_mul_rhoTriSeries R

/-- Coefficient of $X^n$ in the Section 8.2 triangular truncated series (`main.tex:1009`) over
any commutative ring $R$. -/
theorem coeff_betaSeries_sub_bRegularSeries_mul_truncTriangular (R : Type*) [CommRing R]
    (m n : ℕ) :
    ((PowerSeries.mk fun r ↦ (betaSeq r : R)) -
        bRegularSeries R 6 *
          ∑ j ∈ Finset.Iic m, (rho j : R) • (PowerSeries.X : R⟦X⟧) ^ (j * (j + 1) / 2)).coeff
        n =
      (betaSeq n : R) -
        ∑ j ∈ Finset.Iic m,
          (rho j : R) * (b6Int ((n : ℤ) - (j * (j + 1) / 2 : ℕ)) : R) := by
  rw [map_sub, PowerSeries.coeff_mk, Finset.mul_sum, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [mul_smul_comm, map_smul, smul_eq_mul, coeff_mul_X_pow_eq_extendZero]
  congr 1
  have hb : (fun r : ℕ ↦ (bRegularSeries R 6).coeff r) = fun r : ℕ ↦ (b6 r : R) :=
    funext fun r ↦ by rw [coeff_bRegularSeries, b6_def]
  rw [hb]
  by_cases hle : j * (j + 1) / 2 ≤ n
  · have hcast : (n : ℤ) - (j * (j + 1) / 2 : ℕ) = ((n - j * (j + 1) / 2 : ℕ) : ℤ) := by omega
    rw [hcast, Int.extendZero_natCast, b6Int_natCast]
  · have hneg : (n : ℤ) - (j * (j + 1) / 2 : ℕ) < 0 := by omega
    rw [Int.extendZero_of_neg _ hneg, b6Int_of_neg hneg, Nat.cast_zero]

/-- Integer specialization of `coeff_betaSeries_sub_bRegularSeries_mul_truncTriangular` matching
`betaSeq n - truncatedTriangularRegularSum 6 m n`. -/
theorem coeff_betaSeries_sub_bRegularSeries_mul_truncTriangular_int (m n : ℕ) :
    ((PowerSeries.mk fun r ↦ (betaSeq r : ℤ)) -
        bRegularSeries ℤ 6 *
          ∑ j ∈ Finset.Iic m, rho j • (PowerSeries.X : ℤ⟦X⟧) ^ (j * (j + 1) / 2)).coeff n =
      betaSeq n - Nat.Partition.truncatedTriangularRegularSum 6 m n := by
  have h := coeff_betaSeries_sub_bRegularSeries_mul_truncTriangular ℤ m n
  have hC : ∀ r : ℤ, PowerSeries.C r = (r : ℤ⟦X⟧) := fun r ↦ by
    simpa only [Int.cast_id] using map_intCast (PowerSeries.C : ℤ →+* ℤ⟦X⟧) r
  simp only [Algebra.smul_def, PowerSeries.algebraMap_eq, Int.cast_id, hC] at h
  simp only [zsmul_eq_mul]
  rw [truncatedTriangularRegularSum_six_eq_paper]
  exact h

/-- For $n < (m + 1)(m + 2)/2$, the coefficient of $X^n$ in
`β(X) - b_6(X) ∑_{j=0}^m ρ_j X^{j(j+1)/2}` vanishes (`main.tex:1013`). -/
theorem coeff_betaSeries_sub_bRegularSeries_mul_truncTriangular_eq_zero_of_lt (R : Type*)
    [CommRing R] {m n : ℕ} (hn : n < (m + 1) * (m + 2) / 2) :
    ((PowerSeries.mk fun r ↦ (betaSeq r : R)) -
        bRegularSeries R 6 *
          ∑ j ∈ Finset.Iic m, (rho j : R) • (PowerSeries.X : R⟦X⟧) ^ (j * (j + 1) / 2)).coeff
        n = 0 := by
  have hint :
      ((PowerSeries.mk fun r ↦ (betaSeq r : ℤ)) -
          bRegularSeries ℤ 6 *
            ∑ j ∈ Finset.Iic m, rho j • (PowerSeries.X : ℤ⟦X⟧) ^ (j * (j + 1) / 2)).coeff n =
        0 := by
    rw [coeff_betaSeries_sub_bRegularSeries_mul_truncTriangular_int,
      truncatedTriangularRegularSum_six_eq_paper]
    have hb := (sum_range_rho_mul_b6Int n).symm
    have hsub : Finset.range (n + 1) ⊆ Finset.Iic m ∪ Finset.range (n + 1) :=
      Finset.subset_union_right
    have hIic_sub : Finset.Iic m ⊆ Finset.Iic m ∪ Finset.range (n + 1) := Finset.subset_union_left
    have hzero1 : ∀ j ∈ Finset.Iic m ∪ Finset.range (n + 1), j ∉ Finset.range (n + 1) →
        rho j * (b6Int ((n : ℤ) - (j * (j + 1) / 2 : ℕ)) : ℤ) = 0 := by
      intro j _ hj
      rw [Finset.mem_range, not_lt] at hj
      have := le_tri j
      rw [b6Int_of_neg (by omega), Nat.cast_zero, mul_zero]
    have hzero2 : ∀ j ∈ Finset.Iic m ∪ Finset.range (n + 1), j ∉ Finset.Iic m →
        rho j * (b6Int ((n : ℤ) - (j * (j + 1) / 2 : ℕ)) : ℤ) = 0 := by
      intro j _ hj
      rw [Finset.mem_Iic, not_le] at hj
      have hlt : n < j * (j + 1) / 2 := lt_of_lt_of_le hn (tri_mono hj)
      rw [b6Int_of_neg (by omega), Nat.cast_zero, mul_zero]
    rw [Finset.sum_subset hsub hzero1] at hb
    rw [Finset.sum_subset hIic_sub hzero2, ← hb, sub_self]
  have hmap := congrArg (Int.castRingHom R) hint
  rw [map_zero, ← PowerSeries.coeff_map, map_sub, map_mul, map_bRegularSeries, map_sum] at hmap
  have hbeta_map :
      PowerSeries.map (Int.castRingHom R) (PowerSeries.mk fun r ↦ (betaSeq r : ℤ)) =
        PowerSeries.mk fun r ↦ (betaSeq r : R) := by
    ext r; simp
  have hsum_map :
      ∑ j ∈ Finset.Iic m,
          PowerSeries.map (Int.castRingHom R)
            (rho j • (PowerSeries.X : ℤ⟦X⟧) ^ (j * (j + 1) / 2)) =
        ∑ j ∈ Finset.Iic m, (rho j : R) • (PowerSeries.X : R⟦X⟧) ^ (j * (j + 1) / 2) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [zsmul_eq_mul, ← map_intCast (PowerSeries.C : ℤ →+* ℤ⟦X⟧) (rho j), map_mul,
      PowerSeries.map_C, map_intCast, map_pow, PowerSeries.map_X, PowerSeries.C_eq_algebraMap,
      ← Algebra.smul_def]
  rwa [hbeta_map, hsum_map] at hmap

/-- Divisibility of `β(X) - b_6(X) ∑_{j=0}^m ρ_j X^{j(j+1)/2}` by `X^((m+1)(m+2)/2)`. -/
theorem X_pow_dvd_betaSeries_sub_bRegularSeries_mul_truncTriangular (R : Type*) [CommRing R]
    (m : ℕ) :
    (PowerSeries.X : R⟦X⟧) ^ ((m + 1) * (m + 2) / 2) ∣
      (PowerSeries.mk fun r ↦ (betaSeq r : R)) -
        bRegularSeries R 6 *
          ∑ j ∈ Finset.Iic m, (rho j : R) • (PowerSeries.X : R⟦X⟧) ^ (j * (j + 1) / 2) :=
  PowerSeries.X_pow_dvd_iff.mpr fun _ hn ↦
    coeff_betaSeries_sub_bRegularSeries_mul_truncTriangular_eq_zero_of_lt R hn

/-- Paper-notation equivalence for sharp Conjecture 4 (`main.tex:1021-1029`, with sharp
threshold `n ≥ (3k + 3)(3k + 4)/2` in `(ii)`). -/
theorem ballantineMercaRegularTriangularConjecture_iff_paper :
    Nat.Partition.BallantineMercaRegularTriangularConjecture ↔
      ∀ n k : ℕ,
        (betaSeq n ≤
            ∑ j ∈ Finset.Iic (3 * k),
              rho j * (b6Int ((n : ℤ) - (j * (j + 1) / 2 : ℕ)) : ℤ) ∧
          ((3 * k + 1) * (3 * k + 2) / 2 ≤ n →
            betaSeq n <
              ∑ j ∈ Finset.Iic (3 * k),
                rho j * (b6Int ((n : ℤ) - (j * (j + 1) / 2 : ℕ)) : ℤ))) ∧
        (∑ j ∈ Finset.Iic (3 * k + 2),
              rho j * (b6Int ((n : ℤ) - (j * (j + 1) / 2 : ℕ)) : ℤ) ≤
            betaSeq n ∧
          ((3 * k + 3) * (3 * k + 4) / 2 ≤ n →
            ∑ j ∈ Finset.Iic (3 * k + 2),
                rho j * (b6Int ((n : ℤ) - (j * (j + 1) / 2 : ℕ)) : ℤ) <
              betaSeq n)) := by
  rw [Nat.Partition.ballantineMercaRegularTriangularConjecture_iff]
  simp only [← betaSeq_eq_octagonalSignedIndicator, truncatedTriangularRegularSum_six_eq_paper]

/-- Paper-notation equivalence for raw Conjecture 4 (`main.tex:1021-1029`, refuted at
`k = 0, n = 3`). -/
theorem ballantineMercaRegularTriangularRawConjecture_iff_paper :
    Nat.Partition.BallantineMercaRegularTriangularRawConjecture ↔
      ∀ n k : ℕ,
        (betaSeq n ≤
            ∑ j ∈ Finset.Iic (3 * k),
              rho j * (b6Int ((n : ℤ) - (j * (j + 1) / 2 : ℕ)) : ℤ) ∧
          ((3 * k + 1) * (3 * k + 2) / 2 ≤ n →
            betaSeq n <
              ∑ j ∈ Finset.Iic (3 * k),
                rho j * (b6Int ((n : ℤ) - (j * (j + 1) / 2 : ℕ)) : ℤ))) ∧
        (∑ j ∈ Finset.Iic (3 * k + 2),
              rho j * (b6Int ((n : ℤ) - (j * (j + 1) / 2 : ℕ)) : ℤ) ≤
            betaSeq n ∧
          ((3 * k + 2) * (3 * k + 3) / 2 ≤ n →
            ∑ j ∈ Finset.Iic (3 * k + 2),
                rho j * (b6Int ((n : ℤ) - (j * (j + 1) / 2 : ℕ)) : ℤ) <
              betaSeq n)) := by
  rw [Nat.Partition.ballantineMercaRegularTriangularRawConjecture_iff]
  simp only [← betaSeq_eq_octagonalSignedIndicator, truncatedTriangularRegularSum_six_eq_paper]

/-- Explicit paper-notation witness for the Conjecture 4 (ii) raw-threshold erratum at
`k = 0, n = 3`: `b_6(3) - 2 b_6(2) + b_6(0) = 0 = \beta_3`. -/
theorem conj4_raw_counterexample_zero_three :
    ∑ j ∈ Finset.Iic (2 : ℕ), rho j * (b6Int ((3 : ℤ) - (j * (j + 1) / 2 : ℕ)) : ℤ) =
      betaSeq 3 := by
  have h := Nat.Partition.truncatedTriangularRegularSum_six_two_three
  rwa [truncatedTriangularRegularSum_six_eq_paper, ← betaSeq_eq_octagonalSignedIndicator] at h

/-- Disproof of the raw strictness threshold `n ≥ (3k + 2)(3k + 3)/2` in Conjecture 4 (ii)
(`main.tex:1027`, witnessed at `k = 0, n = 3`). -/
theorem not_ballantineMercaRegularTriangularRawConjecture_paper :
    ¬ Nat.Partition.BallantineMercaRegularTriangularRawConjecture :=
  Nat.Partition.not_ballantineMercaRegularTriangularRawConjecture

/-- Unconditional $k = 0$ weak bound of Conjecture 4 (i): $\beta_n \le b_6(n)$ for all $n \ge 0$.
-/
theorem betaSeq_le_b6 (n : ℕ) : betaSeq n ≤ (b6 n : ℤ) := by
  have h := Nat.Partition.octagonalSignedIndicator_le_truncatedTriangularRegularSum_zero n
  rw [Nat.Partition.truncatedTriangularRegularSum_zero, ← betaSeq_eq_octagonalSignedIndicator,
    ← b6_eq_regularCount] at h
  exact h

/-- Unconditional $k = 0$ strict bound of Conjecture 4 (i): $\beta_n < b_6(n)$ for $n \ge 1$. -/
theorem betaSeq_lt_b6_of_pos {n : ℕ} (hn : 1 ≤ n) : betaSeq n < (b6 n : ℤ) := by
  have h := Nat.Partition.octagonalSignedIndicator_lt_truncatedTriangularRegularSum_zero hn
  rw [Nat.Partition.truncatedTriangularRegularSum_zero, ← betaSeq_eq_octagonalSignedIndicator,
    ← b6_eq_regularCount] at h
  exact h

/-- Conditional double inequality (`main.tex:1033`) from Conjecture 4:
$b_6(n) - 2 b_6(n - 1) + b_6(n - 3) \le \beta_n \le b_6(n) - 2 b_6(n - 1) + b_6(n - 3) +
b_6(n - 6)$. -/
theorem regular_triangular_double_ineq_of_conjecture
    (h : Nat.Partition.BallantineMercaRegularTriangularConjecture) (n : ℕ) :
    (b6 n : ℤ) - 2 * (b6Int ((n : ℤ) - 1) : ℤ) + (b6Int ((n : ℤ) - 3) : ℤ) ≤ betaSeq n ∧
      betaSeq n ≤
        (b6 n : ℤ) - 2 * (b6Int ((n : ℤ) - 1) : ℤ) + (b6Int ((n : ℤ) - 3) : ℤ) +
          (b6Int ((n : ℤ) - 6) : ℤ) := by
  have hb := Nat.Partition.truncatedTriangularRegularSum_two_le_and_le_three h n
  rw [← betaSeq_eq_octagonalSignedIndicator, truncatedTriangularRegularSum_six_eq_paper,
    truncatedTriangularRegularSum_six_eq_paper] at hb
  have hIic2 : Finset.Iic (2 : ℕ) = {0, 1, 2} := by decide
  have hIic3 : Finset.Iic (3 : ℕ) = {0, 1, 2, 3} := by decide
  rw [hIic2, Finset.sum_insert (by decide), Finset.sum_pair (by decide)] at hb
  rw [hIic3, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_pair (by decide)] at hb
  have hrho3 : rho 3 = 1 := by simpa using rho_three_mul 1
  norm_num [rho_zero, rho_one, rho_two, hrho3] at hb
  exact ⟨by linarith, by linarith⟩

end SectionEightTwo

/-! ### 4. Section 8.3 — Distinct Partitions Avoiding $\pm 2 \pmod{6}$ (`main.tex:1037-1097`) -/

section SectionEightThree

private lemma multipliable_one_sub_X_pow {R : Type*} [CommRing R] [TopologicalSpace R]
    {a b : ℕ} (ha : a ≠ 0) :
    Multipliable fun k : ℕ ↦ 1 - (PowerSeries.X : R⟦X⟧) ^ (a * k + b) := by
  have hq : PowerSeries.constantCoeff ((PowerSeries.X : R⟦X⟧) ^ a) = 0 := by
    rw [map_pow, PowerSeries.constantCoeff_X, zero_pow ha]
  simpa only [← pow_mul, ← pow_add, add_comm b (a * _)] using
    PowerSeries.multipliable_one_sub_mul_pow ((PowerSeries.X : R⟦X⟧) ^ b) hq

/-- Infinite-product representation of `rhoOblongSeries R` (`main.tex:1048`):
$(X^2, X^{10}; X^{12})_\infty (X^2; X^2)_\infty = \sum_{k \ge 0} \rho_k X^{k(k+1)}$. -/
theorem tprod_rhoOblongSeries (R : Type*) [CommRing R] [TopologicalSpace R] [T2Space R] :
    (∏' k : ℕ, (1 - (PowerSeries.X : R⟦X⟧) ^ (12 * k + 2))) *
        (∏' k : ℕ, (1 - (PowerSeries.X : R⟦X⟧) ^ (12 * k + 10))) *
        (∏' k : ℕ, (1 - (PowerSeries.X : R⟦X⟧) ^ (2 * (k + 1)))) =
      rhoOblongSeries R := by
  have hm1 : Multipliable fun k : ℕ ↦ 1 - (PowerSeries.X : R⟦X⟧) ^ (6 * k + 1) :=
    multipliable_one_sub_X_pow (by decide : 6 ≠ 0)
  have hm5 : Multipliable fun k : ℕ ↦ 1 - (PowerSeries.X : R⟦X⟧) ^ (6 * k + 5) :=
    multipliable_one_sub_X_pow (by decide : 6 ≠ 0)
  have h := congrArg (PowerSeries.expand 2 (NeZero.ne 2))
    (pentagonalSeries_mul_tprod_one_sub_six_eq_rhoTriSeries R)
  rw [map_mul, map_mul, PowerSeries.expand_tprod hm1, PowerSeries.expand_tprod hm5,
    PowerSeries.expand_pentagonalSeries_eq_tprod (NeZero.ne 2), ← rhoOblongSeries_def] at h
  rw [← h]
  have h1 : (∏' k : ℕ, (1 - (PowerSeries.X : R⟦X⟧) ^ (12 * k + 2))) =
      ∏' k : ℕ, PowerSeries.expand 2 (NeZero.ne 2) (1 - (PowerSeries.X : R⟦X⟧) ^ (6 * k + 1)) :=
    tprod_congr fun k ↦ by
      rw [map_sub, map_one, map_pow, PowerSeries.expand_X, ← pow_mul,
        show 2 * (6 * k + 1) = 12 * k + 2 by omega]
  have h5 : (∏' k : ℕ, (1 - (PowerSeries.X : R⟦X⟧) ^ (12 * k + 10))) =
      ∏' k : ℕ, PowerSeries.expand 2 (NeZero.ne 2) (1 - (PowerSeries.X : R⟦X⟧) ^ (6 * k + 5)) :=
    tprod_congr fun k ↦ by
      rw [map_sub, map_one, map_pow, PowerSeries.expand_X, ← pow_mul,
        show 2 * (6 * k + 5) = 12 * k + 10 by omega]
  rw [h1, h5]
  ring

/-- Generating-series identity for Conjecture `\ref{CJ5}` and `\eqref{eq:13}` (`1 ≤ k`):
`rhoOblongSeries R * mkSeries R k = (-1)^k • (rhoOblongSeries R - q2Series R * truncAMSeries R k)`.
-/
theorem rhoOblongSeries_mul_mkSeries (R : Type*) [CommRing R] {k : ℕ} (hk : 1 ≤ k) :
    rhoOblongSeries R * mkSeries R k =
      (-1 : R) ^ k • (rhoOblongSeries R - q2Series R * truncAMSeries R k) := by
  have hbase := congrArg (q2Series R * ·) (pentagonalSeries_mul_mkSeries_eq R hk)
  have hpow : (-1 : R) ^ (k - 1) = -((-1 : R) ^ k) := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
    rw [Nat.add_sub_cancel, pow_succ', neg_one_mul, neg_neg]
  rw [← mul_assoc, q2Series_mul_pentagonalSeries, mul_smul_comm, mul_sub,
    q2Series_mul_pentagonalSeries, hpow, neg_smul, ← smul_neg, neg_sub] at hbase
  exact hbase

/-- Finite-sum form of `\eqref{eq:13}` (`1 ≤ k`). -/
theorem truncatedPentagonalDistinctDiff_eq_sum_range_mInt (n : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    Nat.Partition.truncatedPentagonalDistinctDiff k n =
      ∑ j ∈ Finset.range (n + 1), rho j * (mInt k ((n : ℤ) - (j : ℤ) * ((j : ℤ) + 1)) : ℤ) := by
  have h := congrArg (PowerSeries.coeff n) (rhoOblongSeries_mul_mkSeries ℤ hk)
  rw [mul_comm (rhoOblongSeries ℤ), coeff_mul_rhoOblongSeries_finitary (mkSeries ℤ k) n,
    map_smul, smul_eq_mul, map_sub, coeff_mul_truncAMSeries] at h
  have hgamma : (rhoOblongSeries ℤ).coeff n = gammaSeq n := by
    by_cases hmem : ∃ m : ℕ, m * (m + 1) = n
    · obtain ⟨m, rfl⟩ := hmem
      rw [coeff_rhoOblongSeries_oblong, Int.cast_id, gammaSeq_eval]
    · push Not at hmem
      rw [coeff_rhoOblongSeries_eq_zero ℤ hmem,
        gammaSeq_eq_zero_of_forall_ne fun m hm ↦ hmem m hm.symm]
  have hq_fun : (fun r : ℕ ↦ (q2Series ℤ).coeff r) = fun r : ℕ ↦ (q2 r : ℤ) :=
    funext fun r ↦ coeff_q2Series ℤ r
  have hm_fun : (fun r : ℕ ↦ (mkSeries ℤ k).coeff r) = fun r : ℕ ↦ (mCount k r : ℤ) :=
    funext fun r ↦ coeff_mkSeries ℤ k r
  simp only [hgamma, Int.cast_id, hq_fun, hm_fun, ← Int.natCast_extendZero q2,
    ← Int.natCast_extendZero (mCount k), ← q2Int_def, ← mInt_def] at h
  rw [truncatedPentagonalDistinctDiff_eq_paper]
  exact h.symm

/-- `finsum` form of `\eqref{eq:13}` (`1 ≤ k`). -/
theorem truncatedPentagonalDistinctDiff_eq_finsum_mInt (n : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    Nat.Partition.truncatedPentagonalDistinctDiff k n =
      ∑ᶠ j : ℕ, rho j * (mInt k ((n : ℤ) - (j : ℤ) * ((j : ℤ) + 1)) : ℤ) := by
  rw [truncatedPentagonalDistinctDiff_eq_sum_range_mInt n hk, ← Int.finsum_eq_sum_range]
  intro j hj
  rw [mInt_of_neg k (by nlinarith), Nat.cast_zero, mul_zero]

/-- `tsum` identity `\eqref{eq:13}` (`main.tex:1078`, `1 ≤ k`):
`truncatedPentagonalDistinctDiff k n = ∑' j : ℕ, ρ_j M_k(n - j(j + 1))`. -/
theorem truncatedPentagonalDistinctDiff_eq_tsum_mInt (n : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    Nat.Partition.truncatedPentagonalDistinctDiff k n =
      ∑' j : ℕ, rho j * (mInt k ((n : ℤ) - (j : ℤ) * ((j : ℤ) + 1)) : ℤ) := by
  rw [tsum_eq_finsum (hasFiniteSupport_range (n + 1) fun j hj ↦ by
    rw [mInt_of_neg k (by nlinarith), Nat.cast_zero, mul_zero])]
  exact truncatedPentagonalDistinctDiff_eq_finsum_mInt n hk

/-- Generating-series identity for Conjecture `\ref{CJ5a}` and `\eqref{eq:13a}` (`1 ≤ k`):
`rhoOblongSeries R * pTildeSeries R k =
(-1)^(k-1) • (rhoOblongSeries R - q2Series R * truncXZSeries R k)`. -/
theorem rhoOblongSeries_mul_pTildeSeries (R : Type*) [CommRing R] {k : ℕ} (hk : 1 ≤ k) :
    rhoOblongSeries R * pTildeSeries R k =
      (-1 : R) ^ (k - 1) • (rhoOblongSeries R - q2Series R * truncXZSeries R k) := by
  have hbase := congrArg (q2Series R * ·) (pentagonalSeries_mul_pTildeSeries_eq R k)
  have hpow : (-1 : R) ^ k = -((-1 : R) ^ (k - 1)) := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
    rw [Nat.add_sub_cancel, pow_succ', neg_one_mul]
  rw [← mul_assoc, q2Series_mul_pentagonalSeries, mul_smul_comm, mul_sub,
    q2Series_mul_pentagonalSeries, hpow, neg_smul, ← smul_neg, neg_sub] at hbase
  exact hbase

/-- Finite-sum form of `\eqref{eq:13a}` (`1 ≤ k`). -/
theorem truncatedSymPentagonalDistinctDiff_eq_sum_range_pTildeInt (n : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    Nat.Partition.truncatedSymPentagonalDistinctDiff k n =
      ∑ j ∈ Finset.range (n + 1),
        rho j * (pTildeInt k ((n : ℤ) - (j : ℤ) * ((j : ℤ) + 1)) : ℤ) := by
  have h := congrArg (PowerSeries.coeff n) (rhoOblongSeries_mul_pTildeSeries ℤ hk)
  rw [mul_comm (rhoOblongSeries ℤ), coeff_mul_rhoOblongSeries_finitary (pTildeSeries ℤ k) n,
    map_smul, smul_eq_mul, map_sub, coeff_mul_truncXZSeries] at h
  have hgamma : (rhoOblongSeries ℤ).coeff n = gammaSeq n := by
    by_cases hmem : ∃ m : ℕ, m * (m + 1) = n
    · obtain ⟨m, rfl⟩ := hmem
      rw [coeff_rhoOblongSeries_oblong, Int.cast_id, gammaSeq_eval]
    · push Not at hmem
      rw [coeff_rhoOblongSeries_eq_zero ℤ hmem,
        gammaSeq_eq_zero_of_forall_ne fun m hm ↦ hmem m hm.symm]
  have hq_fun : (fun r : ℕ ↦ (q2Series ℤ).coeff r) = fun r : ℕ ↦ (q2 r : ℤ) :=
    funext fun r ↦ coeff_q2Series ℤ r
  have hp_fun : (fun r : ℕ ↦ (pTildeSeries ℤ k).coeff r) = fun r : ℕ ↦ (pTildeCount k r : ℤ) :=
    funext fun r ↦ coeff_pTildeSeries ℤ k r
  simp only [hgamma, Int.cast_id, hq_fun, hp_fun, ← Int.natCast_extendZero q2,
    ← Int.natCast_extendZero (pTildeCount k), ← q2Int_def, ← pTildeInt_def] at h
  rw [truncatedSymPentagonalDistinctDiff_eq_paper]
  exact h.symm

/-- `finsum` form of `\eqref{eq:13a}` (`1 ≤ k`). -/
theorem truncatedSymPentagonalDistinctDiff_eq_finsum_pTildeInt (n : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    Nat.Partition.truncatedSymPentagonalDistinctDiff k n =
      ∑ᶠ j : ℕ, rho j * (pTildeInt k ((n : ℤ) - (j : ℤ) * ((j : ℤ) + 1)) : ℤ) := by
  rw [truncatedSymPentagonalDistinctDiff_eq_sum_range_pTildeInt n hk, ← Int.finsum_eq_sum_range]
  intro j hj
  rw [pTildeInt_of_neg k (by nlinarith), Nat.cast_zero, mul_zero]

/-- `tsum` identity `\eqref{eq:13a}` (`main.tex:1094`, `1 ≤ k`):
`truncatedSymPentagonalDistinctDiff k n = ∑' j : ℕ, ρ_j \widetilde{P}_k(n - j(j + 1))`. -/
theorem truncatedSymPentagonalDistinctDiff_eq_tsum_pTildeInt (n : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    Nat.Partition.truncatedSymPentagonalDistinctDiff k n =
      ∑' j : ℕ, rho j * (pTildeInt k ((n : ℤ) - (j : ℤ) * ((j : ℤ) + 1)) : ℤ) := by
  rw [tsum_eq_finsum (hasFiniteSupport_range (n + 1) fun j hj ↦ by
    rw [pTildeInt_of_neg k (by nlinarith), Nat.cast_zero, mul_zero])]
  exact truncatedSymPentagonalDistinctDiff_eq_finsum_pTildeInt n hk

/-- Paper-notation equivalence for Conjecture `\ref{CJ5}` (`main.tex:1068-1073`). -/
theorem ballantineMercaDistinctPentagonalConjecture_iff_paper :
    Nat.Partition.BallantineMercaDistinctPentagonalConjecture ↔
      ∀ n k : ℕ, 0 < k →
        0 ≤
          (-1 : ℤ) ^ k *
            (gammaSeq n -
              ∑ j ∈ Finset.Icc (-((k : ℤ) - 1)) (k : ℤ),
                j.negOnePow * (q2Int ((n : ℤ) - (pentagonal j : ℤ)) : ℤ)) := by
  rw [Nat.Partition.ballantineMercaDistinctPentagonalConjecture_iff]
  simp only [truncatedPentagonalDistinctDiff_eq_paper]

/-- Equivalence between Conjecture `\ref{CJ5}` and `\eqref{eq:13}` (`main.tex:1078`). -/
theorem ballantineMercaDistinctPentagonalConjecture_iff_eq13 :
    Nat.Partition.BallantineMercaDistinctPentagonalConjecture ↔
      ∀ n k : ℕ, 0 < k →
        0 ≤ ∑' j : ℕ, rho j * (mInt k ((n : ℤ) - (j : ℤ) * ((j : ℤ) + 1)) : ℤ) := by
  rw [Nat.Partition.ballantineMercaDistinctPentagonalConjecture_iff]
  refine forall_congr' fun n ↦ forall_congr' fun k ↦ forall_congr' fun hk ↦ ?_
  rw [truncatedPentagonalDistinctDiff_eq_tsum_mInt n hk]

/-- Paper-notation equivalence for Conjecture `\ref{CJ5a}` (`main.tex:1084-1089`). -/
theorem ballantineMercaDistinctSymPentagonalConjecture_iff_paper :
    Nat.Partition.BallantineMercaDistinctSymPentagonalConjecture ↔
      ∀ n k : ℕ, 0 < k →
        0 ≤
          (-1 : ℤ) ^ (k - 1) *
            (gammaSeq n -
              ∑ j ∈ Finset.Icc (-(k : ℤ)) (k : ℤ),
                j.negOnePow * (q2Int ((n : ℤ) - (pentagonal j : ℤ)) : ℤ)) := by
  rw [Nat.Partition.ballantineMercaDistinctSymPentagonalConjecture_iff]
  simp only [truncatedSymPentagonalDistinctDiff_eq_paper]

/-- Equivalence between Conjecture `\ref{CJ5a}` and `\eqref{eq:13a}` (`main.tex:1094`). -/
theorem ballantineMercaDistinctSymPentagonalConjecture_iff_eq13a :
    Nat.Partition.BallantineMercaDistinctSymPentagonalConjecture ↔
      ∀ n k : ℕ, 0 < k →
        0 ≤ ∑' j : ℕ, rho j * (pTildeInt k ((n : ℤ) - (j : ℤ) * ((j : ℤ) + 1)) : ℤ) := by
  rw [Nat.Partition.ballantineMercaDistinctSymPentagonalConjecture_iff]
  refine forall_congr' fun n ↦ forall_congr' fun k ↦ forall_congr' fun hk ↦ ?_
  rw [truncatedSymPentagonalDistinctDiff_eq_tsum_pTildeInt n hk]

/-- Implication `\ref{CJ5} → \ref{CJ5a}` (`main.tex:1081-1082`) in paper notation. -/
theorem ballantineMercaDistinctSymPentagonalConjecture_of_pentagonal_paper
    (h : Nat.Partition.BallantineMercaDistinctPentagonalConjecture) :
    Nat.Partition.BallantineMercaDistinctSymPentagonalConjecture :=
  Nat.Partition.ballantineMercaDistinctSymPentagonalConjecture_of_pentagonal h

/-- Implication `\eqref{eq:13} → \eqref{eq:13a}` (`main.tex:1096`). -/
theorem eq13a_of_eq13
    (h : ∀ n k : ℕ, 0 < k →
      0 ≤ ∑' j : ℕ, rho j * (mInt k ((n : ℤ) - (j : ℤ) * ((j : ℤ) + 1)) : ℤ)) :
    ∀ n k : ℕ, 0 < k →
      0 ≤ ∑' j : ℕ, rho j * (pTildeInt k ((n : ℤ) - (j : ℤ) * ((j : ℤ) + 1)) : ℤ) :=
  ballantineMercaDistinctSymPentagonalConjecture_iff_eq13a.mp
    (Nat.Partition.ballantineMercaDistinctSymPentagonalConjecture_of_pentagonal
      (ballantineMercaDistinctPentagonalConjecture_iff_eq13.mpr h))

end SectionEightThree

/-! ### 5. Concrete Non-Vacuity Checks -/

section ConcreteWitnesses

/-- Concrete non-vacuity checks for Section 8 conjectures, identities `\eqref{eq:12}` and
`\eqref{eq:13}`, unconditional bounds, and the two raw-threshold disproofs:
- `Q_2(2) = 0 < 2 = p(2)` and `betaSeq 1 = -1 < b6 1` witness the unconditional strict bounds;
- `\ref{CJ2a}` at `k = 1, n = 2` evaluates to `0` (`= 1` at `n = 5`);
- Conjecture 4 (ii) at `k = 0, n = 3` equals `betaSeq 3 = 0`;
- `\eqref{eq:13}` at `k = 1, n = 2` matches `truncatedPentagonalDistinctDiff 1 2 = 1`. -/
theorem open_conjectures_concrete_witnesses :
    ((q2 2 : ℤ) < (pInt 2 : ℤ)) ∧
      (betaSeq 1 < (b6 1 : ℤ)) ∧
      (Nat.Partition.truncatedSymPentagonalRegularDiff 1 2 = 0) ∧
      (Nat.Partition.truncatedSymPentagonalRegularDiff 1 5 = 1) ∧
      (Nat.Partition.truncatedTriangularRegularSum 6 2 3 = betaSeq 3) ∧
      (∑' j : ℕ, rho j * (mInt 1 ((2 : ℤ) - (j : ℤ) * ((j : ℤ) + 1)) : ℤ) = 1) := by
  have hq2 := q2_lt_pInt_of_two_le (n := 2) (by decide)
  have hb1 := betaSeq_lt_b6_of_pos (n := 1) (by decide)
  have hc12 := Nat.Partition.truncatedSymPentagonalRegularDiff_one_two
  have hc15 := Nat.Partition.truncatedSymPentagonalRegularDiff_one_five
  have hc43 : Nat.Partition.truncatedTriangularRegularSum 6 2 3 = betaSeq 3 := by
    rw [Nat.Partition.truncatedTriangularRegularSum_six_two_three,
      ← betaSeq_eq_octagonalSignedIndicator]
  have heq13 : ∑' j : ℕ, rho j * (mInt 1 ((2 : ℤ) - (j : ℤ) * ((j : ℤ) + 1)) : ℤ) = 1 := by
    have hdiff := truncatedPentagonalDistinctDiff_eq_tsum_mInt 2 (k := 1) (by decide)
    rw [truncatedPentagonalDistinctDiff_eq_paper] at hdiff
    simp only [Nat.cast_ofNat] at hdiff
    rw [← hdiff]
    have hIcc : Finset.Icc (-(((1 : ℕ) : ℤ) - 1)) ((1 : ℕ) : ℤ) = {0, 1} := by decide
    rw [hIcc, Finset.sum_pair (by decide)]
    have h2 : (2 : ℕ) = 1 * (1 + 1) := by decide
    have hq2_1 : q2 1 = 1 := by
      rw [q2_eq_distinctAvoidingTwoModSixCount, Nat.Partition.distinctAvoidingTwoModSixCount_one]
    have hq2_2 : q2 2 = 0 := by
      rw [q2_eq_distinctAvoidingTwoModSixCount, Nat.Partition.distinctAvoidingTwoModSixCount_two]
    have hp0 : pentagonal 0 = 0 := by rw [pentagonal_def]; decide
    have hp1 : pentagonal 1 = 1 := by rw [pentagonal_def]; decide
    have h0 : ((0 : ℤ).negOnePow : ℤ) = 1 := by decide
    have h1 : ((1 : ℤ).negOnePow : ℤ) = -1 := by decide
    rw [h2, gammaSeq_eval, Nat.cast_one, rho_one, hp0, hp1, h0, h1]
    simp only [q2Int_def]
    iterate 2 rw [Int.extendZero_of_nonneg _ (by decide)]
    norm_num [hq2_1, hq2_2]
  exact ⟨hq2, hb1, hc12, hc15, hc43, heq13⟩

end ConcreteWitnesses

end Papers.arxiv_2302_01253
