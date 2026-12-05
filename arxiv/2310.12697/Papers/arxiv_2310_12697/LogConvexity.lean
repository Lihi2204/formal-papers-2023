module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Yan-Fang Li, Dongkyu Lim, and Feng Qi, "Closed-form formulas, determinantal expressions, recursive
relations, power series, and special values of several functions used in Clark--Ismail's two
conjectures", arXiv:2310.12697 (v1), https://arxiv.org/abs/2310.12697 (DOI:
10.30546/1683-6154.22.4.2023.443). Original paper copyright (c) 2023 Yan-Fang Li, Dongkyu Lim,
and Feng Qi, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import PaperLib.Combinatorics.Enumerative.LogConcaveSeq
public import Papers.arxiv_2310_12697.Defs

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Calculus.IteratedDeriv.Analytic
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.NumberTheory.ZetaValues
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Logarithmic Convexity of $|f_j^{(k)}(0)|$, Bernoulli Bounds, and Clark--Ismail's Conjectures

This module formalizes Section 9 (derivative values of $f_j$ at $0$ and logarithmic convexity of
$|f_j^{(2k-1)}(0)|$ and its extended sequence), Section 1 (the formal statements of
Clark--Ismail's two conjectures, their Musallam--Bustoz $\mathfrak{g}_j$-reformulation, and their
logical implications on $(0, 2\pi)$), and the Alzer lower bound for $(-1)^{j+1} B_{2j}$ discussed
in Section 10 of `main.tex` (`arXiv:2310.12697v1`).

The Shuang--Guo--Qi logarithmic convexity inequality for $(2k + \ell)! \frac{|B_{2k}|}{(2k)!}$ is
proved in full under standard Lean axioms via Euler's even zeta-value formula (`hasSum_zeta_nat`)
and the Cauchy--Schwarz inequality on partial sums.

## Main declarations

- `Papers.arxiv_2310_12697.iteratedDeriv_f_odd_zero`,
  `Papers.arxiv_2310_12697.iteratedDeriv_f_even_zero`: exact odd and even derivative values
  $f_j^{(2k-1)}(0) = (2k + j - 1)! \frac{B_{2k}}{(2k)!}$ and $f_j^{(2k)}(0) = 0$ for $j, k \ge 1$
- `Papers.arxiv_2310_12697.logConvex_factorial_mul_abs_bernoulli_div_factorial`,
  `Papers.arxiv_2310_12697.isLogConvexAt_factorial_mul_abs_bernoulli_div_factorial`:
  Shuang--Guo--Qi logarithmic convexity of $k \mapsto (2k + \ell)! \frac{|B_{2k}|}{(2k)!}$
- `Papers.arxiv_2310_12697.abs_iteratedDeriv_f_odd_zero_sq_le`,
  `Papers.arxiv_2310_12697.isLogConvexAt_abs_iteratedDeriv_f_odd_zero`: logarithmic convexity
  of the odd-derivative magnitude sequence $|f_j'(0)|, |f_j^{(3)}(0)|, |f_j^{(5)}(0)|, \dots$
- `Papers.arxiv_2310_12697.extendedDerivSeq`,
  `Papers.arxiv_2310_12697.isLogConvexAt_extendedDerivSeq`,
  `Papers.arxiv_2310_12697.not_isLogConvexAt_extendedDerivSeq_one_of_le_five`: the extended
  sequence $|f_j(0)|, |f_j'(0)|, |f_j^{(3)}(0)|, \dots$, its logarithmic convexity for $j \ge 6$,
  and sharpness of $j \ge 6$ at index $n = 1$ for $1 \le j \le 5$
- `Papers.arxiv_2310_12697.ClarkIsmailConjecture1`,
  `Papers.arxiv_2310_12697.ClarkIsmailConjecture2`,
  `Papers.arxiv_2310_12697.ClarkIsmailConjecture2FrakG`: canonical `Prop` definitions of
  Clark--Ismail's two conjectures and the Musallam--Bustoz $\mathfrak{g}_j$-reformulation
- `Papers.arxiv_2310_12697.f_pos_iff_g_pos`,
  `Papers.arxiv_2310_12697.clarkIsmailConjecture2_implies_clarkIsmailConjecture2FrakG`,
  `Papers.arxiv_2310_12697.clarkIsmailConjecture2_implies_pos_on_Ioo`: positivity equivalence
  $0 < f_j(v) \leftrightarrow 0 < g_j(v)$, coefficient transfer from $g_j$ to $\mathfrak{g}_j$,
  and positivity of $f_j$ and $g_j$ on $(0, 2\pi)$ under `ClarkIsmailConjecture2`
- `Papers.arxiv_2310_12697.bernoulli_even_lower_bound`: Alzer's sharp lower bound
  $\frac{2(2j)!}{(2\pi)^{2j}} \frac{1}{1 - 2^{-2j}} \le (-1)^{j+1} B_{2j}$ for $j \ge 1$

## Source correspondence

- `main.tex` (`arXiv:2310.12697v1`), Section 9, Theorem, Equations:
  `Papers.arxiv_2310_12697.iteratedDeriv_f_odd_zero`,
  `Papers.arxiv_2310_12697.iteratedDeriv_f_even_zero`,
  `Papers.arxiv_2310_12697.logConvex_factorial_mul_abs_bernoulli_div_factorial`,
  `Papers.arxiv_2310_12697.isLogConvexAt_factorial_mul_abs_bernoulli_div_factorial`,
  `Papers.arxiv_2310_12697.abs_iteratedDeriv_f_odd_zero_sq_le`,
  `Papers.arxiv_2310_12697.isLogConvexAt_abs_iteratedDeriv_f_odd_zero`,
  `Papers.arxiv_2310_12697.extendedDerivSeq`,
  `Papers.arxiv_2310_12697.extendedDerivSeq_def`,
  `Papers.arxiv_2310_12697.extendedDerivSeq_zero`,
  `Papers.arxiv_2310_12697.extendedDerivSeq_succ`,
  `Papers.arxiv_2310_12697.isLogConvexAt_extendedDerivSeq`,
  `Papers.arxiv_2310_12697.not_isLogConvexAt_extendedDerivSeq_one_of_le_five`
- `main.tex` (`arXiv:2310.12697v1`), Section 1, Conjectures, Equations: `ClarkIsmailConjecture1`,
  `Papers.arxiv_2310_12697.clarkIsmailConjecture1_def`,
  `Papers.arxiv_2310_12697.clarkIsmailConjecture1_iff`,
  `Papers.arxiv_2310_12697.ClarkIsmailConjecture2`,
  `Papers.arxiv_2310_12697.clarkIsmailConjecture2_def`,
  `Papers.arxiv_2310_12697.clarkIsmailConjecture2_iff`,
  `Papers.arxiv_2310_12697.ClarkIsmailConjecture2FrakG`,
  `Papers.arxiv_2310_12697.clarkIsmailConjecture2FrakG_def`,
  `Papers.arxiv_2310_12697.clarkIsmailConjecture2FrakG_iff`,
  `Papers.arxiv_2310_12697.f_pos_iff_g_pos`, `Papers.arxiv_2310_12697.gammaCoeff_zero`,
  `Papers.arxiv_2310_12697.iteratedDeriv_frakG_zero_div_factorial`,
  `Papers.arxiv_2310_12697.clarkIsmailConjecture2_implies_clarkIsmailConjecture2FrakG`,
  `Papers.arxiv_2310_12697.clarkIsmailConjecture2_implies_g_pos_on_Ioo`,
  `Papers.arxiv_2310_12697.clarkIsmailConjecture2_implies_pos_on_Ioo`
- `main.tex` (`arXiv:2310.12697v1`), Section 10, Equation: `bernoulli_even_lower_bound`

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2310_12697

open Filter Topology
open scoped ContDiff Nat

/-! ### 1. Higher Derivatives of $f_j$ at $0$ -/

section DerivAtZero

/-- For $j \ge 1$ and $k \ge 1$, the $(2k - 1)$-th derivative of $f_j$ at $0$ is given by
$f_j^{(2k - 1)}(0) = (2k + j - 1)! \frac{B_{2k}}{(2k)!}$. -/
theorem iteratedDeriv_f_odd_zero {j k : ℕ} (hj : 1 ≤ j) (hk : 1 ≤ k) :
    iteratedDeriv (2 * k - 1) (f j) 0 =
      ((2 * k + j - 1).factorial : ℝ) * (bernoulli (2 * k) : ℝ) /
        ((2 * k).factorial : ℝ) := by
  rw [iteratedDeriv_f hj (2 * k - 1) 0, iteratedDeriv_G_zero_eq_bernoulli hj (j + (2 * k - 1))]
  have hnot : ¬ (j + (2 * k - 1) < j - 1) := by omega
  have hsub : j + (2 * k - 1) - (j - 1) = 2 * k := by omega
  have hidx : j + (2 * k - 1) = 2 * k + j - 1 := by omega
  have heven : (-1 : ℝ) ^ (2 * k) = 1 := Even.neg_one_pow ⟨k, by ring⟩
  rw [ite_eq_right (fun h ↦ absurd h hnot), hsub, hidx, heven]
  ring

/-- For $j \ge 1$ and $k \ge 1$, the $(2k)$-th derivative of $f_j$ at $0$ vanishes:
$f_j^{(2k)}(0) = 0$. -/
theorem iteratedDeriv_f_even_zero {j k : ℕ} (hj : 1 ≤ j) (hk : 1 ≤ k) :
    iteratedDeriv (2 * k) (f j) 0 = 0 := by
  rw [iteratedDeriv_f hj (2 * k) 0, iteratedDeriv_G_zero_eq_bernoulli hj (j + 2 * k)]
  have hnot : ¬ (j + 2 * k < j - 1) := by omega
  have hsub : j + 2 * k - (j - 1) = 2 * k + 1 := by omega
  rw [ite_eq_right (fun h ↦ absurd h hnot), hsub,
    bernoulli_eq_zero_of_odd ⟨k, rfl⟩ (by omega)]
  simp

end DerivAtZero

/-! ### 2. Logarithmic Convexity of $(2k + \ell)! \frac{|B_{2k}|}{(2k)!}$ -/

section BernoulliLogConvexity

private noncomputable def zetaEven (k : ℕ) : ℝ :=
  ∑' n : ℕ, (1 : ℝ) / (n : ℝ) ^ (2 * k)

private lemma summable_zetaEven {k : ℕ} (hk : 1 ≤ k) :
    Summable (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ) ^ (2 * k)) :=
  (hasSum_zeta_nat (by omega : k ≠ 0)).summable

private lemma zetaEven_nonneg (k : ℕ) : 0 ≤ zetaEven k :=
  tsum_nonneg fun _ ↦ by positivity

private lemma neg_one_pow_mul_bernoulli_even_eq_zetaEven {k : ℕ} (hk : 1 ≤ k) :
    (-1 : ℝ) ^ (k + 1) * (bernoulli (2 * k) : ℝ) / ((2 * k).factorial : ℝ) =
      2 / (2 * Real.pi) ^ (2 * k) * zetaEven k := by
  have hz := (hasSum_zeta_nat (by omega : k ≠ 0)).tsum_eq
  have hpow2 : (2 : ℝ) ^ (2 * k - 1) * 2 = (2 : ℝ) ^ (2 * k) := by
    rw [← pow_succ, Nat.sub_add_cancel (by omega)]
  have hpi_ne : (2 * Real.pi) ^ (2 * k) ≠ 0 := by positivity
  rw [zetaEven, hz]
  field_simp [hpi_ne]
  rw [mul_pow, ← hpow2]
  ring

private lemma neg_one_pow_mul_bernoulli_even_pos {k : ℕ} (hk : 1 ≤ k) :
    0 < (-1 : ℝ) ^ (k + 1) * (bernoulli (2 * k) : ℝ) := by
  have hterm1 : 0 < ∑' n : ℕ, (1 : ℝ) / (n : ℝ) ^ (2 * k) := by
    have hle := Summable.le_tsum (summable_zetaEven hk) 1
      (fun n _ ↦ by positivity)
    have h1 : (0 : ℝ) < 1 / ((1 : ℕ) : ℝ) ^ (2 * k) := by norm_num
    exact lt_of_lt_of_le h1 hle
  have hpos_rhs : 0 < 2 / (2 * Real.pi) ^ (2 * k) * zetaEven k :=
    mul_pos (by positivity) hterm1
  rw [← neg_one_pow_mul_bernoulli_even_eq_zetaEven hk] at hpos_rhs
  have hfac_pos : (0 : ℝ) < ((2 * k).factorial : ℝ) :=
    Nat.cast_pos.mpr (Nat.factorial_pos _)
  exact (div_pos_iff_of_pos_right hfac_pos).mp hpos_rhs

private lemma abs_bernoulli_even_div_factorial_eq {k : ℕ} (hk : 1 ≤ k) :
    |(bernoulli (2 * k) : ℝ)| / ((2 * k).factorial : ℝ) =
      2 / (2 * Real.pi) ^ (2 * k) * zetaEven k := by
  have hpos := neg_one_pow_mul_bernoulli_even_pos hk
  have habs : |(bernoulli (2 * k) : ℝ)| = (-1 : ℝ) ^ (k + 1) * (bernoulli (2 * k) : ℝ) := by
    calc |(bernoulli (2 * k) : ℝ)|
      _ = |(-1 : ℝ) ^ (k + 1) * (bernoulli (2 * k) : ℝ)| := by
          rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
      _ = (-1 : ℝ) ^ (k + 1) * (bernoulli (2 * k) : ℝ) := abs_of_pos hpos
  rw [habs, neg_one_pow_mul_bernoulli_even_eq_zetaEven hk]

private lemma zetaEven_sq_le_mul {k : ℕ} (hk : 1 ≤ k) :
    zetaEven (k + 1) ^ 2 ≤ zetaEven k * zetaEven (k + 2) := by
  let a : ℕ → ℝ := fun n ↦ 1 / (n : ℝ) ^ k
  let b : ℕ → ℝ := fun n ↦ 1 / (n : ℝ) ^ (k + 2)
  have hab : ∀ n : ℕ, a n * b n = (1 : ℝ) / (n : ℝ) ^ (2 * (k + 1)) := fun n ↦ by
    simp only [a, b, one_div, ← mul_inv, ← pow_add]
    congr 2
    omega
  have ha2 : ∀ n : ℕ, a n ^ 2 = (1 : ℝ) / (n : ℝ) ^ (2 * k) := fun n ↦ by
    simp only [a, one_div, inv_pow, ← pow_mul]
    congr 2
    omega
  have hb2 : ∀ n : ℕ, b n ^ 2 = (1 : ℝ) / (n : ℝ) ^ (2 * (k + 2)) := fun n ↦ by
    simp only [b, one_div, inv_pow, ← pow_mul]
    congr 2
    omega
  have ht_mid : Tendsto (fun N : ℕ ↦ (∑ n ∈ Finset.range N, a n * b n) ^ 2)
      atTop (𝓝 (zetaEven (k + 1) ^ 2)) := by
    simp_rw [hab]
    exact ((summable_zetaEven (by omega : 1 ≤ k + 1)).hasSum.tendsto_sum_nat).pow 2
  have ht_rhs : Tendsto (fun N : ℕ ↦
      (∑ n ∈ Finset.range N, a n ^ 2) * (∑ n ∈ Finset.range N, b n ^ 2))
      atTop (𝓝 (zetaEven k * zetaEven (k + 2))) := by
    simp_rw [ha2, hb2]
    exact ((summable_zetaEven hk).hasSum.tendsto_sum_nat).mul
      ((summable_zetaEven (by omega : 1 ≤ k + 2)).hasSum.tendsto_sum_nat)
  refine le_of_tendsto_of_tendsto' ht_mid ht_rhs fun N ↦ ?_
  exact Finset.sum_mul_sq_le_sq_mul_sq (Finset.range N) a b

private lemma two_div_two_pi_pow_sq (k : ℕ) :
    (2 / (2 * Real.pi) ^ (2 * (k + 1))) ^ 2 =
      (2 / (2 * Real.pi) ^ (2 * k)) * (2 / (2 * Real.pi) ^ (2 * (k + 2))) := by
  have hpi : 2 * Real.pi ≠ 0 := by positivity
  rw [div_pow, div_mul_div_comm, ← pow_mul, ← pow_add]
  norm_num
  congr 2
  omega

private lemma factorial_shift_sq_le_mul (l k : ℕ) :
    (((2 * (k + 1) + l).factorial : ℝ)) ^ 2 ≤
      ((2 * k + l).factorial : ℝ) * ((2 * (k + 2) + l).factorial : ℝ) := by
  have h1 : 2 * (k + 1) + l = (2 * k + l) + 2 := by omega
  have h2 : 2 * (k + 2) + l = (2 * k + l) + 4 := by omega
  rw [h1, h2]
  set m := 2 * k + l
  have hm2 : (m + 2).factorial = (m + 2) * (m + 1) * m.factorial := by
    rw [Nat.factorial_succ (m + 1), Nat.factorial_succ m, mul_assoc]
  have hm4 : (m + 4).factorial =
      (m + 4) * (m + 3) * (m + 2) * (m + 1) * m.factorial := by
    rw [Nat.factorial_succ (m + 3), Nat.factorial_succ (m + 2), hm2]
    ring
  exact_mod_cast (show ((m + 2).factorial) ^ 2 ≤ m.factorial * (m + 4).factorial by
    rw [hm2, hm4]
    have hle : (m + 2) * (m + 1) ≤ (m + 4) * (m + 3) := by nlinarith
    calc ((m + 2) * (m + 1) * m.factorial) ^ 2
      _ = ((m + 2) * (m + 1)) * ((m + 2) * (m + 1) * m.factorial * m.factorial) := by ring
      _ ≤ ((m + 4) * (m + 3)) * ((m + 2) * (m + 1) * m.factorial * m.factorial) :=
          Nat.mul_le_mul_right _ hle
      _ = m.factorial * ((m + 4) * (m + 3) * (m + 2) * (m + 1) * m.factorial) := by ring)

/-- Shuang--Guo--Qi logarithmic convexity inequality: for every $\ell \in \mathbb{N}$ and
$k \ge 1$, the sequence $k \mapsto (2k + \ell)! \frac{|B_{2k}|}{(2k)!}$ satisfies
$\left((2(k+1)+\ell)! \frac{|B_{2(k+1)}|}{(2(k+1))!}\right)^2 \le
  \left((2k+\ell)! \frac{|B_{2k}|}{(2k)!}\right)
  \left((2(k+2)+\ell)! \frac{|B_{2(k+2)}|}{(2(k+2))!}\right)$. -/
theorem logConvex_factorial_mul_abs_bernoulli_div_factorial (l : ℕ) :
    ∀ k : ℕ, 1 ≤ k →
      (((2 * (k + 1) + l).factorial : ℝ) * |(bernoulli (2 * (k + 1)) : ℝ)| /
        ((2 * (k + 1)).factorial : ℝ)) ^ 2 ≤
        (((2 * k + l).factorial : ℝ) * |(bernoulli (2 * k) : ℝ)| /
          ((2 * k).factorial : ℝ)) *
        (((2 * (k + 2) + l).factorial : ℝ) * |(bernoulli (2 * (k + 2)) : ℝ)| /
          ((2 * (k + 2)).factorial : ℝ)) := by
  intro k hk
  have hrew : ∀ m : ℕ, 1 ≤ m →
      ((2 * m + l).factorial : ℝ) * |(bernoulli (2 * m) : ℝ)| / ((2 * m).factorial : ℝ) =
        ((2 * m + l).factorial : ℝ) * ((2 / (2 * Real.pi) ^ (2 * m)) * zetaEven m) := by
    intro m hm
    rw [mul_div_assoc, abs_bernoulli_even_div_factorial_eq hm]
  rw [hrew (k + 1) (by omega), hrew k hk, hrew (k + 2) (by omega)]
  have hfac := factorial_shift_sq_le_mul l k
  have hgeom := two_div_two_pi_pow_sq k
  have hzeta := zetaEven_sq_le_mul hk
  have hc_nonneg : ∀ m : ℕ, 0 ≤ (2 / (2 * Real.pi) ^ (2 * m)) * zetaEven m :=
    fun m ↦ mul_nonneg (by positivity) (zetaEven_nonneg m)
  have hcz : ((2 / (2 * Real.pi) ^ (2 * (k + 1))) * zetaEven (k + 1)) ^ 2 ≤
      ((2 / (2 * Real.pi) ^ (2 * k)) * zetaEven k) *
        ((2 / (2 * Real.pi) ^ (2 * (k + 2))) * zetaEven (k + 2)) := by
    calc ((2 / (2 * Real.pi) ^ (2 * (k + 1))) * zetaEven (k + 1)) ^ 2
      _ = (2 / (2 * Real.pi) ^ (2 * (k + 1))) ^ 2 * zetaEven (k + 1) ^ 2 := by ring
      _ = ((2 / (2 * Real.pi) ^ (2 * k)) * (2 / (2 * Real.pi) ^ (2 * (k + 2)))) *
            zetaEven (k + 1) ^ 2 := by rw [hgeom]
      _ ≤ ((2 / (2 * Real.pi) ^ (2 * k)) * (2 / (2 * Real.pi) ^ (2 * (k + 2)))) *
            (zetaEven k * zetaEven (k + 2)) :=
          mul_le_mul_of_nonneg_left hzeta (by positivity)
      _ = ((2 / (2 * Real.pi) ^ (2 * k)) * zetaEven k) *
            ((2 / (2 * Real.pi) ^ (2 * (k + 2))) * zetaEven (k + 2)) := by ring
  calc (((2 * (k + 1) + l).factorial : ℝ) *
          ((2 / (2 * Real.pi) ^ (2 * (k + 1))) * zetaEven (k + 1))) ^ 2
    _ = (((2 * (k + 1) + l).factorial : ℝ)) ^ 2 *
          ((2 / (2 * Real.pi) ^ (2 * (k + 1))) * zetaEven (k + 1)) ^ 2 := by ring
    _ ≤ (((2 * k + l).factorial : ℝ) * ((2 * (k + 2) + l).factorial : ℝ)) *
          (((2 / (2 * Real.pi) ^ (2 * k)) * zetaEven k) *
            ((2 / (2 * Real.pi) ^ (2 * (k + 2))) * zetaEven (k + 2))) :=
        mul_le_mul hfac hcz (sq_nonneg _) (by positivity)
    _ = (((2 * k + l).factorial : ℝ) * ((2 / (2 * Real.pi) ^ (2 * k)) * zetaEven k)) *
          (((2 * (k + 2) + l).factorial : ℝ) *
            ((2 / (2 * Real.pi) ^ (2 * (k + 2))) * zetaEven (k + 2))) := by ring

/-- Pointwise `IsLogConvexAt` formulation of Shuang--Guo--Qi's theorem for the shifted sequence
$m \mapsto (2(m + 1) + \ell)! \frac{|B_{2(m + 1)}|}{(2(m + 1))!}$ at every $n \ge 1$. -/
theorem isLogConvexAt_factorial_mul_abs_bernoulli_div_factorial (l : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    IsLogConvexAt
      (fun m : ℕ ↦ ((2 * (m + 1) + l).factorial : ℝ) * |(bernoulli (2 * (m + 1)) : ℝ)| /
        ((2 * (m + 1)).factorial : ℝ)) n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [isLogConvexAt_succ_iff]
  simpa only [Nat.add_assoc] using
    logConvex_factorial_mul_abs_bernoulli_div_factorial l (k + 1) (by omega)

end BernoulliLogConvexity

/-! ### 3. Logarithmic Convexity of $|f_j^{(2k-1)}(0)|$ and the Extended Sequence -/

section OddDerivAndExtendedLogConvexity

private lemma abs_iteratedDeriv_f_odd_zero_eq {j m : ℕ} (hj : 1 ≤ j) :
    |iteratedDeriv (2 * m + 1) (f j) 0| =
      ((2 * (m + 1) + (j - 1)).factorial : ℝ) * |(bernoulli (2 * (m + 1)) : ℝ)| /
        ((2 * (m + 1)).factorial : ℝ) := by
  have h1 : 2 * m + 1 = 2 * (m + 1) - 1 := by omega
  have h2 : 2 * (m + 1) + j - 1 = 2 * (m + 1) + (j - 1) := by omega
  rw [h1, iteratedDeriv_f_odd_zero hj (by omega : 1 ≤ m + 1), h2, abs_div, abs_mul]
  congr 1
  · rw [abs_of_nonneg (Nat.cast_nonneg _)]
  · exact abs_of_nonneg (Nat.cast_nonneg _)

/-- Direct inequality form of logarithmic convexity for $|f_j^{(2k-1)}(0)|$: for $j \ge 1$ and
$k \ge 1$, $|f_j^{(2k+1)}(0)|^2 \le |f_j^{(2k-1)}(0)| \, |f_j^{(2k+3)}(0)|$. -/
theorem abs_iteratedDeriv_f_odd_zero_sq_le {j k : ℕ} (hj : 1 ≤ j) (hk : 1 ≤ k) :
    |iteratedDeriv (2 * k + 1) (f j) 0| ^ 2 ≤
      |iteratedDeriv (2 * k - 1) (f j) 0| * |iteratedDeriv (2 * k + 3) (f j) 0| := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  have hprev : 2 * (m + 1) - 1 = 2 * m + 1 := by omega
  have hnext : 2 * (m + 1) + 3 = 2 * (m + 2) + 1 := by omega
  rw [hprev, hnext, abs_iteratedDeriv_f_odd_zero_eq hj,
    abs_iteratedDeriv_f_odd_zero_eq hj, abs_iteratedDeriv_f_odd_zero_eq hj]
  simpa only [Nat.add_assoc] using
    logConvex_factorial_mul_abs_bernoulli_div_factorial (j - 1) (m + 1) (by omega)

/-- For fixed $j \ge 1$, the odd-derivative magnitude sequence
$m \mapsto |f_j^{(2m + 1)}(0)|$ is logarithmically convex at every index $n \ge 1$. -/
theorem isLogConvexAt_abs_iteratedDeriv_f_odd_zero {j : ℕ} (hj : 1 ≤ j) {n : ℕ} (hn : 1 ≤ n) :
    IsLogConvexAt (fun m : ℕ ↦ |iteratedDeriv (2 * m + 1) (f j) 0|) n := by
  have heq : (fun m : ℕ ↦ |iteratedDeriv (2 * m + 1) (f j) 0|) =
      fun m : ℕ ↦ ((2 * (m + 1) + (j - 1)).factorial : ℝ) * |(bernoulli (2 * (m + 1)) : ℝ)| /
        ((2 * (m + 1)).factorial : ℝ) :=
    funext fun _ ↦ abs_iteratedDeriv_f_odd_zero_eq hj
  rw [heq]
  exact isLogConvexAt_factorial_mul_abs_bernoulli_div_factorial (j - 1) hn

/-- The extended sequence $|f_j(0)|, |f_j'(0)|, |f_j^{(3)}(0)|, |f_j^{(5)}(0)|, \dots$, sending
$0 \mapsto |f_j(0)|$ and $n + 1 \mapsto |f_j^{(2n + 1)}(0)|$. -/
noncomputable def extendedDerivSeq (j : ℕ) : ℕ → ℝ
  | 0 => |f j 0|
  | n + 1 => |iteratedDeriv (2 * n + 1) (f j) 0|

/-- Definitional equation for `Papers.arxiv_2310_12697.extendedDerivSeq`. -/
theorem extendedDerivSeq_def (j n : ℕ) :
    extendedDerivSeq j n =
      match n with
      | 0 => |f j 0|
      | m + 1 => |iteratedDeriv (2 * m + 1) (f j) 0| := by
  cases n <;> rfl

/-- At index $0$, `Papers.arxiv_2310_12697.extendedDerivSeq` evaluates to $|f_j(0)|$. -/
@[simp, grind =]
theorem extendedDerivSeq_zero (j : ℕ) : extendedDerivSeq j 0 = |f j 0| := rfl

/-- At index $n + 1$, `Papers.arxiv_2310_12697.extendedDerivSeq` evaluates to
$|f_j^{(2n + 1)}(0)|$. -/
@[simp, grind =]
theorem extendedDerivSeq_succ (j n : ℕ) :
    extendedDerivSeq j (n + 1) = |iteratedDeriv (2 * n + 1) (f j) 0| := rfl

private lemma abs_f_zero_eq {j : ℕ} (hj : 1 ≤ j) :
    |f j 0| = (j.factorial : ℝ) / 2 := by
  rw [f_zero hj, abs_of_nonneg (by positivity)]

private lemma abs_iteratedDeriv_one_f_zero_eq {j : ℕ} (hj : 1 ≤ j) :
    |iteratedDeriv 1 (f j) 0| = ((j + 1).factorial : ℝ) / 12 := by
  rw [iteratedDeriv_one, deriv_f_zero hj, abs_of_nonneg (by positivity)]

private lemma abs_iteratedDeriv_three_f_zero_eq {j : ℕ} (hj : 1 ≤ j) :
    |iteratedDeriv 3 (f j) 0| = ((j + 3).factorial : ℝ) / 720 := by
  have h3 : (3 : ℕ) = 2 * 2 - 1 := rfl
  rw [h3, iteratedDeriv_f_odd_zero hj (by decide : 1 ≤ 2)]
  have hidx : 2 * 2 + j - 1 = j + 3 := by omega
  have hb4 : (bernoulli 4 : ℝ) = -1 / 30 := by
    rw [bernoulli_eq_bernoulli'_of_ne_one (by decide : 4 ≠ 1), bernoulli'_four]
    norm_num
  rw [hidx, show (2 * 2 : ℕ) = 4 from rfl, hb4, show ((4 : ℕ).factorial : ℝ) = 24 by norm_num]
  have hfac_nonneg : (0 : ℝ) ≤ ((j + 3).factorial : ℝ) := Nat.cast_nonneg _
  rw [show ((j + 3).factorial : ℝ) * (-1 / 30) / 24 = -(((j + 3).factorial : ℝ) / 720) by ring,
    abs_neg, abs_of_nonneg (div_nonneg hfac_nonneg (by norm_num))]

private lemma extendedDerivSeq_one_discriminant {j : ℕ} (hj : 1 ≤ j) :
    extendedDerivSeq j 0 * extendedDerivSeq j 2 - extendedDerivSeq j 1 ^ 2 =
      (((j.factorial : ℝ) * ((j + 1).factorial : ℝ)) / 1440) *
        ((j : ℝ) ^ 2 - 5 * (j : ℝ) - 4) := by
  simp only [extendedDerivSeq_zero, extendedDerivSeq_succ, Nat.mul_zero, Nat.zero_add,
    Nat.mul_one, show 2 * 1 + 1 = 3 from rfl]
  rw [abs_f_zero_eq hj, abs_iteratedDeriv_one_f_zero_eq hj, abs_iteratedDeriv_three_f_zero_eq hj]
  have hj1 : ((j + 1).factorial : ℝ) = ((j : ℝ) + 1) * (j.factorial : ℝ) := by
    exact_mod_cast Nat.factorial_succ j
  have hj3 : ((j + 3).factorial : ℝ) =
      ((j : ℝ) + 3) * ((j : ℝ) + 2) * ((j + 1).factorial : ℝ) := by
    have hstep : (j + 3).factorial = (j + 3) * ((j + 2) * (j + 1).factorial) := by
      rw [Nat.factorial_succ (j + 2), Nat.factorial_succ (j + 1)]
    rw [show (j + 3).factorial = (j + 3) * (j + 2) * (j + 1).factorial by linarith [hstep]]
    push_cast
    ring
  rw [hj3, hj1]
  ring

/-- For fixed $j \ge 6$, the extended sequence
$|f_j(0)|, |f_j'(0)|, |f_j^{(3)}(0)|, |f_j^{(5)}(0)|, \dots$ (`extendedDerivSeq j`) is
logarithmically convex at every index $n \ge 1$. -/
theorem isLogConvexAt_extendedDerivSeq {j : ℕ} (hj : 6 ≤ j) {n : ℕ} (hn : 1 ≤ n) :
    IsLogConvexAt (extendedDerivSeq j) n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  cases m with
  | zero =>
    rw [isLogConvexAt_succ_iff, ← sub_nonneg, extendedDerivSeq_one_discriminant (by omega)]
    have hquad : 0 ≤ (j : ℝ) ^ 2 - 5 * (j : ℝ) - 4 := by
      have hjR : (6 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
      nlinarith
    exact mul_nonneg (by positivity) hquad
  | succ k =>
    rw [isLogConvexAt_succ_iff]
    simp only [extendedDerivSeq_succ]
    exact isLogConvexAt_succ_iff.mp
      (isLogConvexAt_abs_iteratedDeriv_f_odd_zero (by omega : 1 ≤ j)
        (n := k + 1) (by omega))

/-- Sharpness of the threshold $j \ge 6$: for $1 \le j \le 5$, the extended sequence
`extendedDerivSeq j` fails to be logarithmically convex at $n = 1$ since
$j^2 - 5j - 4 < 0$. -/
theorem not_isLogConvexAt_extendedDerivSeq_one_of_le_five {j : ℕ} (hj1 : 1 ≤ j) (hj5 : j ≤ 5) :
    ¬ IsLogConvexAt (extendedDerivSeq j) 1 := by
  rw [show (1 : ℕ) = 0 + 1 from rfl, isLogConvexAt_succ_iff, not_le, ← sub_neg,
    extendedDerivSeq_one_discriminant hj1]
  have hpos : 0 < ((j.factorial : ℝ) * ((j + 1).factorial : ℝ)) / 1440 := by
    have hf1 : (0 : ℝ) < (j.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
    have hf2 : (0 : ℝ) < ((j + 1).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
    positivity
  have hquad : (j : ℝ) ^ 2 - 5 * (j : ℝ) - 4 < 0 := by
    have hj1R : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj1
    have hj5R : (j : ℝ) ≤ 5 := by exact_mod_cast hj5
    nlinarith
  exact mul_neg_of_pos_of_neg hpos hquad

end OddDerivAndExtendedLogConvexity

/-! ### 4. Clark--Ismail's Two Conjectures and Their Implications -/

section ClarkIsmailConjectures

/-- Clark--Ismail's first conjecture (2003): for all integers $j > 1$ and all real $v > 0$,
$f_j(v) > 0$. -/
def ClarkIsmailConjecture1 : Prop :=
  ∀ j : ℕ, 1 < j → ∀ v : ℝ, 0 < v → 0 < f j v

/-- Definitional equation for `Papers.arxiv_2310_12697.ClarkIsmailConjecture1`. -/
theorem clarkIsmailConjecture1_def :
    ClarkIsmailConjecture1 = (∀ j : ℕ, 1 < j → ∀ v : ℝ, 0 < v → 0 < f j v) := rfl

@[simp, grind =]
theorem clarkIsmailConjecture1_iff :
    ClarkIsmailConjecture1 ↔ ∀ j : ℕ, 1 < j → ∀ v : ℝ, 0 < v → 0 < f j v := Iff.rfl

/-- Clark--Ismail's second conjecture (2003): in the Maclaurin expansion
$g_j(v) = \sum_{k=0}^{\infty} \gamma(j, k) v^k$, all coefficients satisfy $\gamma(j, k) \ge 0$
for every integer $j > 1$ and every $k \in \mathbb{N}$. -/
def ClarkIsmailConjecture2 : Prop :=
  ∀ j : ℕ, 1 < j → ∀ k : ℕ, 0 ≤ gammaCoeff j k

/-- Definitional equation for `Papers.arxiv_2310_12697.ClarkIsmailConjecture2`. -/
theorem clarkIsmailConjecture2_def :
    ClarkIsmailConjecture2 = (∀ j : ℕ, 1 < j → ∀ k : ℕ, 0 ≤ gammaCoeff j k) := rfl

@[simp, grind =]
theorem clarkIsmailConjecture2_iff :
    ClarkIsmailConjecture2 ↔ ∀ j : ℕ, 1 < j → ∀ k : ℕ, 0 ≤ gammaCoeff j k := Iff.rfl

/-- Musallam--Bustoz reformulation of Clark--Ismail's second conjecture in terms of the Maclaurin
coefficients of $\mathfrak{g}_j(v) = (e^v - 1)^{j + 1} f_j(v)$ for $j > 1$. -/
def ClarkIsmailConjecture2FrakG : Prop :=
  ∀ j : ℕ, 1 < j → ∀ k : ℕ, 0 ≤ iteratedDeriv k (frakG j) 0 / (k.factorial : ℝ)

/-- Definitional equation for `Papers.arxiv_2310_12697.ClarkIsmailConjecture2FrakG`. -/
theorem clarkIsmailConjecture2FrakG_def :
    ClarkIsmailConjecture2FrakG =
      (∀ j : ℕ, 1 < j → ∀ k : ℕ, 0 ≤ iteratedDeriv k (frakG j) 0 / (k.factorial : ℝ)) := rfl

@[simp, grind =]
theorem clarkIsmailConjecture2FrakG_iff :
    ClarkIsmailConjecture2FrakG ↔
      ∀ j : ℕ, 1 < j → ∀ k : ℕ, 0 ≤ iteratedDeriv k (frakG j) 0 / (k.factorial : ℝ) := Iff.rfl

/-- Equivalence of positivity of $f_j(v)$ and $g_j(v)$: since $F_1(v) > 0$ and $e^{j v} > 0$ for
every $v \in \mathbb{R}$, $0 < f_j(v) \leftrightarrow 0 < g_j(v)$. -/
theorem f_pos_iff_g_pos (j : ℕ) (v : ℝ) : 0 < f j v ↔ 0 < g j v := by
  rw [g_def]
  have hfactor : 0 < F1 v ^ (j + 1) * Real.exp ((j : ℝ) * v) :=
    mul_pos (pow_pos (F1_pos v) (j + 1)) (Real.exp_pos _)
  exact (mul_pos_iff_of_pos_left hfactor).symm

/-- For $j \ge 1$, the constant Maclaurin coefficient of $g_j$ equals $\gamma(j, 0) = \frac{j!}{2}$.
-/
theorem gammaCoeff_zero {j : ℕ} (hj : 1 ≤ j) :
    gammaCoeff j 0 = (j.factorial : ℝ) / 2 := by
  rw [gammaCoeff_def, iteratedDeriv_zero, Nat.factorial_zero, Nat.cast_one, div_one, g_def,
    F1_zero, one_pow, one_mul, mul_zero, Real.exp_zero, one_mul, f_zero hj]

/-- Exact convolution identity expressing the $k$-th Maclaurin coefficient of $\mathfrak{g}_j$ in
terms of the Maclaurin coefficients $\gamma(j, i)$ of $g_j$ via
$\mathfrak{g}_j(v) = v^{j + 1} e^v g_j(v)$: it vanishes for $k < j + 1$, and for $k \ge j + 1$
equals $\sum_{i=0}^{k - (j + 1)} \frac{\gamma(j, i)}{(k - (j + 1) - i)!}$. -/
theorem iteratedDeriv_frakG_zero_div_factorial {j : ℕ} (hj : 1 ≤ j) (k : ℕ) :
    iteratedDeriv k (frakG j) 0 / (k.factorial : ℝ) =
      if k < j + 1 then 0
      else ∑ i ∈ Finset.range (k - (j + 1) + 1),
        gammaCoeff j i / ((k - (j + 1) - i).factorial : ℝ) := by
  let h : ℝ → ℝ := fun v ↦ Real.exp v * g j v
  have hh_anal : ∀ v : ℝ, AnalyticAt ℝ h v :=
    fun v ↦ analyticAt_rexp.mul (analyticAt_g hj v)
  have hfrak : ∀ v : ℝ, frakG j v = (v - 0) ^ (j + 1) * h v := by
    intro v
    rw [sub_zero, frakG_eq_pow_mul_exp_mul_g hj v, mul_assoc]
  split_ifs with hlt
  · have hk_t : j + 1 = k + (j + 1 - k) := by omega
    obtain ⟨R₂, _, hR₂⟩ := iteratedDeriv_mul_pow_sub_of_analytic (k := k) (t := j + 1 - k)
      (z₀ := (0 : ℝ)) (R := frakG j) hh_anal
      (fun v ↦ by rw [← hk_t]; exact hfrak v)
    rw [hR₂ 0, sub_self, zero_pow (by omega : j + 1 - k ≠ 0), zero_mul, zero_div]
  · set m := k - (j + 1)
    have hk_eq : k = m + (j + 1) := by omega
    have hpow_leib : iteratedDeriv k (frakG j) 0 =
        ((k.descFactorial (j + 1) : ℝ)) * iteratedDeriv m h 0 := by
      have hf_eq : frakG j = (fun v : ℝ ↦ v ^ (j + 1)) * h := by
        ext v
        simp only [Pi.mul_apply, h]
        rw [frakG_eq_pow_mul_exp_mul_g hj v, mul_assoc]
      have hcd_pow : ContDiffAt ℝ k (fun v : ℝ ↦ v ^ (j + 1)) 0 :=
        (contDiff_id.pow (j + 1)).contDiffAt
      rw [hf_eq, iteratedDeriv_mul hcd_pow (((hh_anal 0).contDiffAt).of_le le_top)]
      have hsum_single : ∑ i ∈ Finset.range (k + 1),
          (k.choose i : ℝ) * iteratedDeriv i (fun v : ℝ ↦ v ^ (j + 1)) 0 *
            iteratedDeriv (k - i) h 0 =
          (k.choose (j + 1) : ℝ) * iteratedDeriv (j + 1) (fun v : ℝ ↦ v ^ (j + 1)) 0 *
            iteratedDeriv m h 0 := by
        refine Finset.sum_eq_single (j + 1) (fun i _ hi_ne ↦ ?_) (fun hmem ↦ ?_)
        · rw [iteratedDeriv_fun_pow_zero, ite_eq_right hi_ne, Nat.cast_zero, mul_zero, zero_mul]
        · exact absurd (Finset.mem_range.mpr (by omega)) hmem
      rw [hsum_single, iteratedDeriv_fun_pow_zero, ite_eq_left rfl]
      have hdesc : (k.choose (j + 1) : ℝ) * ((j + 1).factorial : ℝ) =
          (k.descFactorial (j + 1) : ℝ) := by
        exact_mod_cast (by
          rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose])
      rw [hdesc]
    have hh_leib : iteratedDeriv m h 0 =
        ∑ i ∈ Finset.range (m + 1),
          (m.choose i : ℝ) * iteratedDeriv (m - i) Real.exp 0 * iteratedDeriv i (g j) 0 := by
      have hswap := iteratedDeriv_mul (((analyticAt_g hj 0).contDiffAt).of_le le_top)
        (Real.contDiff_exp.contDiffAt (x := 0) (n := m))
      have hcomm : h = g j * Real.exp := by ext v; exact mul_comm _ _
      rw [hcomm, hswap]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      ring
    have hexp_iter : ∀ n : ℕ, iteratedDeriv n Real.exp 0 = 1 := fun n ↦ by
      rw [iteratedDeriv_eq_iterate, Real.iter_deriv_exp, Real.exp_zero]
    rw [hpow_leib, hh_leib]
    simp_rw [hexp_iter, mul_one]
    have hfac_split : (k.factorial : ℝ) =
        (m.factorial : ℝ) * (k.descFactorial (j + 1) : ℝ) := by
      have hnat := Nat.factorial_mul_descFactorial (by omega : j + 1 ≤ k)
      have hsub : k - (j + 1) = m := rfl
      rw [hsub] at hnat
      exact_mod_cast hnat.symm
    have hdesc_ne : (k.descFactorial (j + 1) : ℝ) ≠ 0 := by
      rw [Nat.cast_ne_zero]
      exact (Nat.pos_iff_ne_zero.mp (Nat.descFactorial_pos.mpr (by omega)))
    have hm_ne : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    rw [hfac_split, mul_comm (m.factorial : ℝ), mul_div_mul_left _ _ hdesc_ne, Finset.sum_div]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi_le : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hchoose : (m.choose i : ℝ) / (m.factorial : ℝ) =
        1 / ((i.factorial : ℝ) * ((m - i).factorial : ℝ)) := by
      have hnat := Nat.choose_mul_factorial_mul_factorial hi_le
      have hcast : (m.choose i : ℝ) * (i.factorial : ℝ) * ((m - i).factorial : ℝ) =
          (m.factorial : ℝ) := by exact_mod_cast hnat
      have hi_ne : (i.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i)
      have hmi_ne : ((m - i).factorial : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (m - i))
      field_simp [hm_ne, hi_ne, hmi_ne]
      linarith
    rw [gammaCoeff_def, mul_div_right_comm, hchoose]
    ring

/-- `ClarkIsmailConjecture2` implies the Musallam--Bustoz $\mathfrak{g}_j$-coefficient
reformulation `ClarkIsmailConjecture2FrakG`. -/
theorem clarkIsmailConjecture2_implies_clarkIsmailConjecture2FrakG
    (h2 : ClarkIsmailConjecture2) : ClarkIsmailConjecture2FrakG := by
  intro j hj k
  rw [iteratedDeriv_frakG_zero_div_factorial (by omega : 1 ≤ j)]
  split_ifs
  · exact le_rfl
  · exact Finset.sum_nonneg fun i _ ↦
      div_nonneg (h2 j hj i) (Nat.cast_nonneg _)

/-- Under `ClarkIsmailConjecture2`, for every $j > 1$ and $v \in (0, 2\pi)$ (within the disk of
convergence $|v| < 2\pi$ of the Maclaurin series of $g_j$), one has $g_j(v) > 0$. -/
theorem clarkIsmailConjecture2_implies_g_pos_on_Ioo {j : ℕ} (hj : 1 < j)
    (h2 : ClarkIsmailConjecture2) {v : ℝ} (hv0 : 0 < v) (hv2pi : v < 2 * Real.pi) :
    0 < g j v := by
  have habs : |v| < 2 * Real.pi := by rwa [abs_of_pos hv0]
  have hsum := hasSum_g (by omega : 1 ≤ j) habs
  have h0_pos : 0 < gammaCoeff j 0 * v ^ 0 := by
    rw [pow_zero, mul_one, gammaCoeff_zero (by omega)]
    have hfac : (0 : ℝ) < (j.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos j)
    positivity
  have hle : gammaCoeff j 0 * v ^ 0 ≤ g j v :=
    le_hasSum hsum 0 fun k _ ↦ mul_nonneg (h2 j hj k) (pow_nonneg hv0.le k)
  exact lt_of_lt_of_le h0_pos hle

/-- Under `ClarkIsmailConjecture2`, for every $j > 1$ and $v \in (0, 2\pi)$ (covering in particular
$(0, 2 \ln 2] \subset (0, 2\pi)$), one has $f_j(v) > 0$. -/
theorem clarkIsmailConjecture2_implies_pos_on_Ioo {j : ℕ} (hj : 1 < j)
    (h2 : ClarkIsmailConjecture2) {v : ℝ} (hv0 : 0 < v) (hv2pi : v < 2 * Real.pi) :
    0 < f j v :=
  (f_pos_iff_g_pos j v).mpr (clarkIsmailConjecture2_implies_g_pos_on_Ioo hj h2 hv0 hv2pi)

end ClarkIsmailConjectures

/-! ### 5. Alzer's Lower Bound for Even Bernoulli Numbers -/

section AlzerBernoulliBound

/-- Alzer's sharp lower bound (at $\alpha = 0$) for even-indexed Bernoulli numbers: for every
$j \ge 1$,
$\frac{2(2j)!}{(2\pi)^{2j}} \frac{1}{1 - (2^{2j})^{-1}} \le (-1)^{j + 1} B_{2j}$. -/
theorem bernoulli_even_lower_bound {j : ℕ} (hj : 1 ≤ j) :
    2 * ((2 * j).factorial : ℝ) / (2 * Real.pi) ^ (2 * j) *
        (1 / (1 - ((2 : ℝ) ^ (2 * j))⁻¹)) ≤
      (-1 : ℝ) ^ (j + 1) * (bernoulli (2 * j) : ℝ) := by
  let r : ℝ := ((2 : ℝ) ^ (2 * j))⁻¹
  have hr0 : 0 ≤ r := by positivity
  have hr1 : r < 1 := by
    have hpow : (1 : ℝ) < (2 : ℝ) ^ (2 * j) :=
      one_lt_pow₀ (by norm_num : (1 : ℝ) < 2) (by omega)
    exact inv_lt_one_of_one_lt₀ hpow
  have hgeom : HasSum (fun m : ℕ ↦ r ^ m) ((1 - r)⁻¹) :=
    hasSum_geometric_of_lt_one hr0 hr1
  have hinj : Function.Injective (fun m : ℕ ↦ 2 ^ m) :=
    Nat.pow_right_injective (by decide : 1 < 2)
  have hterm_eq : ∀ m : ℕ, r ^ m = (1 : ℝ) / ((2 ^ m : ℕ) : ℝ) ^ (2 * j) := fun m ↦ by
    simp only [r, one_div, Nat.cast_pow, Nat.cast_ofNat, ← pow_mul]
    rw [inv_pow, ← pow_mul, Nat.mul_comm (2 * j) m]
  have hzeta_ge : (1 - r)⁻¹ ≤ zetaEven j := by
    refine hasSum_le_inj (fun m : ℕ ↦ 2 ^ m) hinj
      (fun _ _ ↦ by positivity) (fun m ↦ le_of_eq (hterm_eq m)) hgeom
      (summable_zetaEven hj).hasSum
  have hfac_pos : (0 : ℝ) < ((2 * j).factorial : ℝ) :=
    Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hid := neg_one_pow_mul_bernoulli_even_eq_zetaEven hj
  have hber : (-1 : ℝ) ^ (j + 1) * (bernoulli (2 * j) : ℝ) =
      2 * ((2 * j).factorial : ℝ) / (2 * Real.pi) ^ (2 * j) * zetaEven j := by
    rw [div_eq_iff hfac_pos.ne'] at hid
    linear_combination hid
  rw [hber, one_div]
  exact mul_le_mul_of_nonneg_left hzeta_ge (by positivity)

end AlzerBernoulliBound

end Papers.arxiv_2310_12697
