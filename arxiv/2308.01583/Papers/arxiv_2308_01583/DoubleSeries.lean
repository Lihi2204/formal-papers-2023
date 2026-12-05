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
public import Papers.arxiv_2308_01583.Defs
public import Papers.arxiv_2308_01583.StructureTheorems

import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Double-Series Representations and Rational-Polynomial-in-$\pi$ Evaluations

Double-series representations of $I(a, p, q, r)$ and polynomial-in-$\pi$ double-series
evaluations from Xiaoyu Liu and Xinhua Xiong, *Values and recurrence relations for integrals of
powers of arctan and logarithm and associated Euler-like sums*
(`1-6.05.tex`, `arXiv:2308.01583v1`, lines 183–210 and
1370–1411; public-domain dedication `CC0 1.0`):

* `doubleSeriesTerm`: the $(k, n)$ term
  $$\frac{(-1)^q q! \, \Gamma(p + 1)}{2^p} \cdot \frac{(-1)^k \Gamma(r + k)}{k! \, \Gamma(r)}
  \cdot \frac{(-1)^n t_n(p - 1)}{(n + p/2)(a + 2k + 2n + 1)^{q + 1}}.$$
* Radial/Abel convergence (`summable_doubleSeriesTerm_mul_pow`,
  `hasSum_doubleSeriesTerm_mul_pow_eq_integral`, `theorem_CX1_1_abel`): for $1 \le p \le a$,
  $1 \le r$, $q \in \mathbb{N}$, and $0 < x < 1$, the double power series with $x^{a + 2k + 2n + 1}$
  is summable on $\mathbb{N} \times \mathbb{N}$ and tends to $I(a, p, q, r)$ as $x \to 1^-$.
* Unregularized convergence (`summable_doubleSeriesTerm_of_le`, `theorem_CX1_1_of_le`,
  `hasSum_doubleSeriesTerm_of_r_eq_one`, `theorem_CX1_1_of_r_eq_one`): unconditional
  $\mathbb{N} \times \mathbb{N}$ `HasSum` to $I(a, p, q, r)$ whenever $r \le q$ (in particular,
  at $r = 1$ with $q \ge 1$), and iterated convergence
  $\lim_{K \to \infty} \sum_{k < K} \sum'_{n} \mathrm{doubleSeriesTerm}(a, p, q, 1, k, n) =
  I(a, p, q, 1)$ at $r = 1$ for all $q \in \mathbb{N}$.
* Polynomial-in-$\pi$ double series (`theorem_DTTH_abel`, `theorem_DTTH_of_r_eq_one`) and the four
  explicit evaluations at $(4, 2, 0, 2)$, $(5, 3, 0, 3)$, $(6, 4, 0, 2)$, and $(7, 5, 0, 2)$
  (`paperI_4_2_0_2`, `paperI_5_3_0_3`, `paperI_6_4_0_2`, `paperI_7_5_0_2`,
  `example_DTTH_4_2_2`, `example_DTTH_5_3_3`, `example_DTTH_6_4_2`, `example_DTTH_7_5_2`).

## Main declarations

- `Papers.arxiv_2308_01583.doubleSeriesTerm`, `Papers.arxiv_2308_01583.doubleSeriesTerm_def`
- `Papers.arxiv_2308_01583.summable_doubleSeriesTerm_mul_pow`,
  `Papers.arxiv_2308_01583.hasSum_doubleSeriesTerm_mul_pow_eq_integral`,
  `Papers.arxiv_2308_01583.theorem_CX1_1_abel`
- `Papers.arxiv_2308_01583.summable_doubleSeriesTerm_of_le`,
  `Papers.arxiv_2308_01583.theorem_CX1_1_of_le`,
  `Papers.arxiv_2308_01583.hasSum_doubleSeriesTerm_of_r_eq_one`,
  `Papers.arxiv_2308_01583.theorem_CX1_1_of_r_eq_one`
- `Papers.arxiv_2308_01583.theorem_DTTH_abel`,
  `Papers.arxiv_2308_01583.theorem_DTTH_of_r_eq_one`
- `Papers.arxiv_2308_01583.paperI_4_2_0_2`, `Papers.arxiv_2308_01583.paperI_5_3_0_3`,
  `Papers.arxiv_2308_01583.paperI_6_4_0_2`, `Papers.arxiv_2308_01583.paperI_7_5_0_2`,
  `Papers.arxiv_2308_01583.example_DTTH_4_2_2`,
  `Papers.arxiv_2308_01583.example_DTTH_5_3_3`,
  `Papers.arxiv_2308_01583.example_DTTH_6_4_2`,
  `Papers.arxiv_2308_01583.example_DTTH_7_5_2`

## Source correspondence

- `1-6.05.tex` (`arXiv:2308.01583v1`):
  - Theorem `\label{CX1.1}` (lines 183–191): `doubleSeriesTerm`,
    `summable_doubleSeriesTerm_mul_pow`, `hasSum_doubleSeriesTerm_mul_pow_eq_integral`,
    `theorem_CX1_1_abel`, `summable_doubleSeriesTerm_of_le`, `theorem_CX1_1_of_le`,
    `hasSum_doubleSeriesTerm_of_r_eq_one`, `theorem_CX1_1_of_r_eq_one`.
  - Theorem `\label{DTTH}` (lines 1370–1379): `theorem_DTTH_abel`, `theorem_DTTH_of_r_eq_one`.
  - Examples (lines 1391–1411): `paperI_4_2_0_2`, `paperI_5_3_0_3`, `paperI_6_4_0_2`,
    `paperI_7_5_0_2`, `example_DTTH_4_2_2`, `example_DTTH_5_3_3`, `example_DTTH_6_4_2`,
    `example_DTTH_7_5_2`.

## Formalization Notes

- In Theorem `\label{CX1.1}` (lines 183–190 of `1-6.05.tex`), the double series is written
  unconditionally at $x = 1$ for all $a, p, q, r \in \mathbb{N}$ with $a \ge 1$. However, the
  proof uses $(\arctan x / x)^p$ and $t_n(p - 1)$ (requiring $1 \le p \le a$) and $\Gamma(r)$ in
  the denominator (requiring $1 \le r$), and the $(k, n)$ summand behaves like
  $k^{r - 1} n^{-1/2} (2n + 2k + a + 1)^{-(q + 1)}$, so the unregularized double series is
  summable on $\mathbb{N} \times \mathbb{N}$ when $r \le q$ (and conditionally convergent as an
  iterated series when $r = 1$ for all $q \in \mathbb{N}$), while for general $r \ge 1$ and
  $q \ge 0$ the identity holds as the radial Abel limit $x \to 1^-$ of the power series with
  $x^{a + 2k + 2n + 1}$.
- Similarly, in Theorem `\label{DTTH}` (lines 1370–1379) and the four examples on lines
  1391–1411 (all having $q = 0$, and $r \in \{2, 3\}$ in the examples), the unregularized terms at
  $x = 1$ do not tend to $0$ as $k \to \infty$ when $r \ge 2$; the evaluations hold as the radial
  Abel limit $x \to 1^-$ (and as an iterated series when $r = 1$).
-/

@[expose] public section

namespace Papers.arxiv_2308_01583

open Filter MeasureTheory Set
open scoped Interval Topology

/-! ### Double-Series Summand and Binomial/Gamma Helpers -/

/-- The $(k, n)$ term of the double-series expansion of $I(a, p, q, r)$:
$$\frac{(-1)^q q! \, \Gamma(p + 1)}{2^p} \cdot \frac{(-1)^k \Gamma(r + k)}{k! \, \Gamma(r)}
\cdot \frac{(-1)^n t_n(p - 1)}{(n + p/2)(a + 2k + 2n + 1)^{q + 1}}.$$ -/
noncomputable def doubleSeriesTerm (a p q r k n : ℕ) : ℝ :=
  (-1 : ℝ) ^ q * (q.factorial : ℝ) * Real.Gamma ((p : ℝ) + 1) / (2 : ℝ) ^ p *
    (((-1 : ℝ) ^ k * Real.Gamma ((r : ℝ) + (k : ℝ)) / ((k.factorial : ℝ) * Real.Gamma (r : ℝ))) *
      ((-1 : ℝ) ^ n * Real.milgramConst n (p - 1) /
        (((n : ℝ) + (p : ℝ) / 2) * ((a : ℝ) + 2 * (k : ℝ) + 2 * (n : ℝ) + 1) ^ (q + 1))))

/-- Definitional unfolding of `Papers.arxiv_2308_01583.doubleSeriesTerm`. -/
theorem doubleSeriesTerm_def (a p q r k n : ℕ) :
    doubleSeriesTerm a p q r k n =
      (-1 : ℝ) ^ q * (q.factorial : ℝ) * Real.Gamma ((p : ℝ) + 1) / (2 : ℝ) ^ p *
        (((-1 : ℝ) ^ k * Real.Gamma ((r : ℝ) + (k : ℝ)) /
            ((k.factorial : ℝ) * Real.Gamma (r : ℝ))) *
          ((-1 : ℝ) ^ n * Real.milgramConst n (p - 1) /
            (((n : ℝ) + (p : ℝ) / 2) *
              ((a : ℝ) + 2 * (k : ℝ) + 2 * (n : ℝ) + 1) ^ (q + 1)))) :=
  rfl

private lemma milgramConst_le_const_mul_sqrt (q : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, Real.milgramConst k q ≤ C * ((k : ℝ) + 1) ^ (1 / 2 : ℝ) := by
  let ε : ℝ := 1 / (2 * ((q : ℝ) + 1))
  have hε_pos : 0 < ε := by positivity
  refine ⟨(2 * (1 + 1 / ε)) ^ q, by positivity, fun k ↦ ?_⟩
  have hk1 : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
  have hlog : Real.log ((k : ℝ) + 1) ≤ ((k : ℝ) + 1) ^ ε / ε :=
    Real.log_le_rpow_div (by positivity) hε_pos
  have hrpow1 : (1 : ℝ) ≤ ((k : ℝ) + 1) ^ ε := Real.one_le_rpow hk1 hε_pos.le
  have hinner : 2 * (1 + Real.log ((k : ℝ) + 1)) ≤ 2 * (1 + 1 / ε) * ((k : ℝ) + 1) ^ ε := by
    have : 2 * (1 + 1 / ε) * ((k : ℝ) + 1) ^ ε =
        2 * (((k : ℝ) + 1) ^ ε + ((k : ℝ) + 1) ^ ε / ε) := by ring
    linarith
  have hpow : (2 * (1 + Real.log ((k : ℝ) + 1))) ^ q ≤
      (2 * (1 + 1 / ε)) ^ q * (((k : ℝ) + 1) ^ ε) ^ q := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (by linarith [Real.log_nonneg hk1]) hinner q
  have hpow_rpow : (((k : ℝ) + 1) ^ ε) ^ q ≤ ((k : ℝ) + 1) ^ (1 / 2 : ℝ) := by
    rw [← Real.rpow_natCast (((k : ℝ) + 1) ^ ε) q, ← Real.rpow_mul (by positivity)]
    refine Real.rpow_le_rpow_of_exponent_le hk1 ?_
    have hq_le : (q : ℝ) ≤ (q : ℝ) + 1 := by linarith
    have hq1 : (q : ℝ) + 1 ≠ 0 := by positivity
    calc
      ε * (q : ℝ) = (q : ℝ) / (2 * ((q : ℝ) + 1)) := by dsimp [ε]; ring
      _ ≤ ((q : ℝ) + 1) / (2 * ((q : ℝ) + 1)) := by gcongr
      _ = 1 / 2 := by field_simp
  exact (Real.milgramConst_le_pow_log k q).trans
    (hpow.trans (mul_le_mul_of_nonneg_left hpow_rpow (by positivity)))

private lemma gamma_add_div_factorial_mul_gamma {r : ℕ} (hr : 1 ≤ r) (k : ℕ) :
    Real.Gamma ((r : ℝ) + (k : ℝ)) / ((k.factorial : ℝ) * Real.Gamma (r : ℝ)) =
      (Nat.choose (r + k - 1) k : ℝ) := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, r = m + 1 := ⟨r - 1, by omega⟩
  have h1 : Real.Gamma (((m + 1 : ℕ) : ℝ) + (k : ℝ)) = ((m + k).factorial : ℝ) := by
    rw [show (((m + 1 : ℕ) : ℝ) + (k : ℝ)) = ((m + k : ℕ) : ℝ) + 1 by push_cast; ring,
      Real.Gamma_nat_eq_factorial]
  have h2 : Real.Gamma ((m + 1 : ℕ) : ℝ) = (m.factorial : ℝ) := by
    rw [Nat.cast_add, Nat.cast_one, Real.Gamma_nat_eq_factorial]
  have hch_nat := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_left k m)
  rw [Nat.add_sub_cancel] at hch_nat
  have hch : ((Nat.choose (m + k) k * k.factorial * m.factorial : ℕ) : ℝ) =
      ((m + k).factorial : ℝ) := congrArg Nat.cast hch_nat
  push_cast at hch
  rw [h1, h2, show m + 1 + k - 1 = m + k by omega]
  have hk : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hm : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  field_simp [hk, hm]
  linarith

private lemma choose_add_sub_one_le {r : ℕ} (hr : 1 ≤ r) (k : ℕ) :
    (Nat.choose (r + k - 1) k : ℝ) ≤ ((k : ℝ) + 1) ^ (r - 1) := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, r = m + 1 := ⟨r - 1, by omega⟩
  clear hr
  rw [show m + 1 + k - 1 = m + k by omega, Nat.add_sub_cancel]
  induction m with
  | zero => simp
  | succ m ih =>
    have hstep_nat : Nat.choose (m + 1 + k) k ≤ Nat.choose (m + k) k * (k + 1) := by
      have h1 := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_left k (m + 1))
      have h2 := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_left k m)
      rw [Nat.add_sub_cancel] at h1 h2
      have hfac : (m + 1 + k).factorial = (m + 1 + k) * (m + k).factorial := by
        rw [show m + 1 + k = (m + k) + 1 by omega, Nat.factorial_succ]
      have hrel' : Nat.choose (m + 1 + k) k * (m + 1) = Nat.choose (m + k) k * (m + 1 + k) := by
        refine Nat.eq_of_mul_eq_mul_right
          (Nat.mul_pos (Nat.factorial_pos k) (Nat.factorial_pos m)) ?_
        calc
          Nat.choose (m + 1 + k) k * (m + 1) * (k.factorial * m.factorial)
            = Nat.choose (m + 1 + k) k * k.factorial * (m + 1).factorial := by
              rw [Nat.factorial_succ]; ring
          _ = (m + 1 + k) * (Nat.choose (m + k) k * k.factorial * m.factorial) := by
              rw [h1, hfac, h2]
          _ = Nat.choose (m + k) k * (m + 1 + k) * (k.factorial * m.factorial) := by ring
      have hmul : Nat.choose (m + 1 + k) k * (m + 1) ≤
          Nat.choose (m + k) k * (k + 1) * (m + 1) := by
        rw [hrel', show Nat.choose (m + k) k * (k + 1) * (m + 1) =
          Nat.choose (m + k) k * ((m + 1) * (k + 1)) by ring]
        exact Nat.mul_le_mul_left _ (by nlinarith)
      exact Nat.le_of_mul_le_mul_right hmul (Nat.succ_pos m)
    have hstep : (Nat.choose (m + 1 + k) k : ℝ) ≤ (Nat.choose (m + k) k : ℝ) * ((k : ℝ) + 1) := by
      exact_mod_cast hstep_nat
    exact hstep.trans ((mul_le_mul_of_nonneg_right ih (by positivity)).trans_eq (pow_succ _ _).symm)

private lemma sum_range_choose_add (m k : ℕ) :
    (∑ j ∈ Finset.range (k + 1), Nat.choose (m + j) j) = Nat.choose (m + 1 + k) k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih, show m + 1 + (k + 1) = (m + 1 + k) + 1 by omega,
      show m + (k + 1) = m + 1 + k by omega, Nat.choose_succ_succ, add_comm]

private lemma summable_norm_neg_binomial {r : ℕ} (hr : 1 ≤ r) {y : ℝ} (hy : |y| < 1) :
    Summable fun k : ℕ ↦ ‖(-1 : ℝ) ^ k * (Nat.choose (r + k - 1) k : ℝ) * y ^ k‖ := by
  have hy_nonneg : 0 ≤ |y| := abs_nonneg y
  have hsum : Summable fun k : ℕ ↦ ((k : ℝ) + 1) ^ (r - 1) * |y| ^ k := by
    rcases eq_or_lt_of_le hy_nonneg with h0 | hpos
    · have hy0 : y = 0 := abs_eq_zero.mp h0.symm
      subst hy0
      refine (summable_nat_add_iff 1).mp ?_
      simp only [abs_zero]
      exact (summable_zero : Summable fun _ : ℕ ↦ (0 : ℝ)).congr fun k ↦ by
        rw [zero_pow (Nat.succ_ne_zero k), mul_zero]
    · have h1 := (summable_pow_mul_geometric_of_norm_lt_one (R := ℝ) (r - 1)
        (by rwa [Real.norm_of_nonneg hy_nonneg])).comp_injective (add_left_injective 1)
      have h2 : Summable fun k : ℕ ↦ ((k : ℝ) + 1) ^ (r - 1) * |y| ^ (k + 1) :=
        h1.congr fun k ↦ by simp [Nat.cast_add, Nat.cast_one]
      refine (h2.mul_right |y|⁻¹).congr fun k ↦ ?_
      rw [pow_succ]; field_simp [hpos.ne']
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) hsum
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
    Nat.abs_cast, abs_pow]
  exact mul_le_mul_of_nonneg_right (choose_add_sub_one_le hr k) (pow_nonneg hy_nonneg k)

private lemma hasSum_one_add_inv_pow {r : ℕ} (hr : 1 ≤ r) {y : ℝ} (hy : |y| < 1) :
    HasSum (fun k : ℕ ↦ (-1 : ℝ) ^ k * (Nat.choose (r + k - 1) k : ℝ) * y ^ k)
      ((1 + y) ^ r)⁻¹ := by
  induction r, hr using Nat.le_induction with
  | base =>
    have hy' : ‖-y‖ < 1 := by rwa [norm_neg, Real.norm_eq_abs]
    have hg := hasSum_geometric_of_norm_lt_one hy'
    rw [sub_neg_eq_add] at hg; rw [pow_one]
    exact hg.congr_fun fun k ↦ by
      rw [Nat.add_sub_cancel_left, Nat.choose_self, Nat.cast_one, mul_one, neg_pow y k]
  | succ r hr ih =>
    let G : ℕ → ℝ := fun j ↦ (-y) ^ j
    have hy' : ‖-y‖ < 1 := by rwa [norm_neg, Real.norm_eq_abs]
    have hG_norm : Summable fun j ↦ ‖G j‖ := by
      simpa [G, norm_pow] using summable_geometric_of_lt_one (norm_nonneg _) hy'
    have hcauchy := tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm
      (summable_norm_neg_binomial hr hy) hG_norm
    have hG_val : ∑' j, G j = (1 + y)⁻¹ := by
      simpa [G, sub_neg_eq_add] using tsum_geometric_of_norm_lt_one hy'
    obtain ⟨m, rfl⟩ : ∃ m : ℕ, r = m + 1 := ⟨r - 1, by omega⟩
    have hterm (k : ℕ) : (∑ j ∈ Finset.range (k + 1),
        (-1 : ℝ) ^ j * (Nat.choose (m + 1 + j - 1) j : ℝ) * y ^ j * G (k - j)) =
        (-1 : ℝ) ^ k * (Nat.choose (m + 1 + 1 + k - 1) k : ℝ) * y ^ k := by
      have hfac : ∀ j ∈ Finset.range (k + 1),
          (-1 : ℝ) ^ j * (Nat.choose (m + 1 + j - 1) j : ℝ) * y ^ j * G (k - j) =
            (-1 : ℝ) ^ k * y ^ k * (Nat.choose (m + j) j : ℝ) := by
        intro j hj
        have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        dsimp [G]
        rw [show m + 1 + j - 1 = m + j by omega, neg_pow y (k - j),
          show (-1 : ℝ) ^ j * (Nat.choose (m + j) j : ℝ) * y ^ j *
              ((-1 : ℝ) ^ (k - j) * y ^ (k - j)) =
            ((-1 : ℝ) ^ j * (-1 : ℝ) ^ (k - j)) * (y ^ j * y ^ (k - j)) *
              (Nat.choose (m + j) j : ℝ) by ring,
          ← pow_add (-1 : ℝ) j (k - j), ← pow_add y j (k - j), Nat.add_sub_of_le hjk]
      rw [Finset.sum_congr rfl hfac, ← Finset.mul_sum, ← Nat.cast_sum, sum_range_choose_add,
        show m + 1 + 1 + k - 1 = m + 1 + k by omega]
      ring
    simp_rw [hterm] at hcauchy
    rw [ih.tsum_eq, hG_val, ← mul_inv, ← pow_succ] at hcauchy
    rw [hcauchy]
    exact (summable_norm_neg_binomial (by omega : 1 ≤ m + 1 + 1) hy).of_norm.hasSum

/-! ### Abel-Limit Evaluation (`theorem_CX1_1_abel`) -/

private lemma doubleSeriesTerm_eq_factor {r : ℕ} (hr : 1 ≤ r) (a p q k n : ℕ) :
    doubleSeriesTerm a p q r k n =
      (-1 : ℝ) ^ q * (q.factorial : ℝ) * (((p.factorial : ℝ) / (2 : ℝ) ^ p) *
        ((-1 : ℝ) ^ k * (Nat.choose (r + k - 1) k : ℝ)) *
        ((-1 : ℝ) ^ n * Real.milgramConst n (p - 1) / ((n : ℝ) + (p : ℝ) / 2)) /
        ((a : ℝ) + 2 * (k : ℝ) + 2 * (n : ℝ) + 1) ^ (q + 1)) := by
  rw [doubleSeriesTerm_def, Real.Gamma_nat_eq_factorial p,
    show (-1 : ℝ) ^ k * Real.Gamma ((r : ℝ) + (k : ℝ)) / ((k.factorial : ℝ) * Real.Gamma (r : ℝ)) =
      (-1 : ℝ) ^ k * (Real.Gamma ((r : ℝ) + (k : ℝ)) / ((k.factorial : ℝ) * Real.Gamma (r : ℝ))) by
      ring,
    gamma_add_div_factorial_mul_gamma hr k]
  simp only [div_eq_mul_inv, mul_inv]
  ring

private lemma hasSum_doubleSeriesTerm_integrand {a p q r : ℕ} (hp : 1 ≤ p) (hpa : p ≤ a)
    (hr : 1 ≤ r) {x t : ℝ} (hx0 : 0 < x) (hx1 : x < 1) (ht0 : 0 < t) (ht1 : t < 1) :
    HasSum
      (fun z : ℕ × ℕ ↦
        ((p.factorial : ℝ) / (2 : ℝ) ^ p) *
          ((-1 : ℝ) ^ z.1 * (Nat.choose (r + z.1 - 1) z.1 : ℝ)) *
          ((-1 : ℝ) ^ z.2 * Real.milgramConst z.2 (p - 1) / ((z.2 : ℝ) + (p : ℝ) / 2)) *
          x ^ (a + 2 * z.1 + 2 * z.2 + 1) * t ^ (a + 2 * z.1 + 2 * z.2) * (Real.log t) ^ q)
      (x * ((x * t) ^ (a - p) * (Real.log t) ^ q * (Real.arctan (x * t)) ^ p /
        (1 + (x * t) ^ 2) ^ r)) := by
  let u : ℝ := x * t
  have hu0 : 0 < u := mul_pos hx0 ht0
  have hu1 : u < 1 := by nlinarith
  have hu_abs : |u| < 1 := by rwa [abs_of_pos hu0]
  have hu2_abs : |u ^ 2| < 1 := by
    rw [abs_sq, ← sq_abs]; nlinarith [abs_nonneg u]
  let f₁ : ℕ → ℝ := fun k ↦ (-1 : ℝ) ^ k * (Nat.choose (r + k - 1) k : ℝ) * (u ^ 2) ^ k
  let f₂ : ℕ → ℝ := fun n ↦
    ((p.factorial : ℝ) / (2 : ℝ) ^ p) *
      ((-1 : ℝ) ^ n * Real.milgramConst n (p - 1) * u ^ (2 * n + p) / ((n : ℝ) + (p : ℝ) / 2))
  have hf₁_norm : Summable fun k ↦ ‖f₁ k‖ := summable_norm_neg_binomial hr hu2_abs
  have hf₂_norm : Summable fun n ↦ ‖f₂ n‖ := by
    have hsm := (Real.summable_milgram_series hp hu_abs).norm.mul_left
      (((p.factorial : ℝ) / (2 : ℝ) ^ p) * |u| ^ p)
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hsm
    dsimp [f₂]
    simp only [abs_mul, abs_div, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_nonneg (Real.milgramConst_nonneg n (p - 1)),
      abs_of_pos (by positivity : (0 : ℝ) < (p.factorial : ℝ) / (2 : ℝ) ^ p),
      abs_of_pos (by positivity : (0 : ℝ) < (n : ℝ) + (p : ℝ) / 2),
      pow_add, pow_mul]
    refine le_of_eq ?_; ring
  have hprod_norm : Summable fun z : ℕ × ℕ ↦ f₁ z.1 * f₂ z.2 :=
    ((hf₁_norm.mul_of_nonneg hf₂_norm (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _)).congr
      fun z ↦ (norm_mul (f₁ z.1) (f₂ z.2)).symm).of_norm
  have hprod := (hasSum_one_add_inv_pow hr hu2_abs).mul (Real.hasSum_arctan_pow_milgram hp hu_abs)
    hprod_norm
  have hscale := hprod.mul_left (x * u ^ (a - p) * (Real.log t) ^ q)
  have hlim : x * u ^ (a - p) * (Real.log t) ^ q * (((1 + u ^ 2) ^ r)⁻¹ * Real.arctan u ^ p) =
      x * ((x * t) ^ (a - p) * (Real.log t) ^ q * (Real.arctan (x * t)) ^ p /
        (1 + (x * t) ^ 2) ^ r) := by
    dsimp [u]; field_simp [show (1 + (x * t) ^ 2) ^ r ≠ 0 by positivity]
  rw [hlim] at hscale
  refine hscale.congr_fun fun z ↦ ?_
  dsimp [f₁, f₂, u]
  simp only [mul_pow, ← pow_mul]
  rw [show a + 2 * z.1 + 2 * z.2 + 1 = 1 + (a - p + (2 * z.1 + (2 * z.2 + p))) by omega,
    show a + 2 * z.1 + 2 * z.2 = a - p + (2 * z.1 + (2 * z.2 + p)) by omega,
    pow_add, pow_one]
  ring

private lemma summable_doubleSeriesTerm_bound_coeff {p r : ℕ} (hp : 1 ≤ p) (hr : 1 ≤ r)
    (a : ℕ) {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    Summable fun z : ℕ × ℕ ↦
      ((p.factorial : ℝ) / (2 : ℝ) ^ p) * (Nat.choose (r + z.1 - 1) z.1 : ℝ) *
        (Real.milgramConst z.2 (p - 1) / ((z.2 : ℝ) + (p : ℝ) / 2)) *
        x ^ (a + 2 * z.1 + 2 * z.2 + 1) := by
  have hx2_abs : |x ^ 2| < 1 := by
    rw [abs_sq, ← sq_abs, abs_of_pos hx0]; nlinarith
  have hx_abs : |x| < 1 := by rwa [abs_of_pos hx0]
  have hk_sum : Summable fun k : ℕ ↦
      ((p.factorial : ℝ) / (2 : ℝ) ^ p) * x ^ (a + 1) *
        ((Nat.choose (r + k - 1) k : ℝ) * (x ^ 2) ^ k) := by
    refine ((summable_norm_neg_binomial hr hx2_abs).congr fun k ↦ ?_).mul_left _
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      Nat.abs_cast, abs_pow, abs_of_nonneg (sq_nonneg x)]
  have hn_sum : Summable fun n : ℕ ↦
      (Real.milgramConst n (p - 1) / ((n : ℝ) + (p : ℝ) / 2)) * (x ^ 2) ^ n := by
    refine (Real.summable_milgram_series hp hx_abs).norm.congr fun n ↦ ?_
    rw [Real.norm_eq_abs, abs_div, abs_mul, abs_pow, abs_neg, abs_sq,
      abs_of_nonneg (Real.milgramConst_nonneg n (p - 1)),
      abs_of_pos (by positivity : (0 : ℝ) < (n : ℝ) + (p : ℝ) / 2)]
    ring
  refine (Summable.mul_of_nonneg hk_sum hn_sum (fun _ ↦ by positivity)
    (fun n ↦ by positivity [Real.milgramConst_nonneg n (p - 1)])).congr fun z ↦ ?_
  rw [← pow_mul, ← pow_mul, show a + 2 * z.1 + 2 * z.2 + 1 = (a + 1) + 2 * z.1 + 2 * z.2 by omega,
    pow_add, pow_add]
  ring

private lemma intervalIntegrable_abs_log_pow (q : ℕ) :
    IntervalIntegrable (fun t : ℝ ↦ |Real.log t| ^ q) volume 0 1 := by
  have h := (intervalIntegrable_paperI_integrand 0 0 q 0).norm
  refine h.congr_ae ((ae_restrict_iff' measurableSet_uIoc).mpr (Eventually.of_forall fun t _ ↦ ?_))
  simp [Real.norm_eq_abs]

private lemma hasSum_integral_Ioc_zero_one {ι : Type*} [Countable ι]
    (F : ι → ℝ → ℝ) (B : ι → ℝ) (q : ℕ) (f : ℝ → ℝ) (hB : Summable B)
    (hmeas : ∀ i, AEStronglyMeasurable (F i) (volume.restrict (Ι (0 : ℝ) 1)))
    (hbound : ∀ i, ∀ᵐ t ∂volume, t ∈ Ι (0 : ℝ) 1 → ‖F i t‖ ≤ B i * |Real.log t| ^ q)
    (hlim : ∀ᵐ t ∂volume, t ∈ Ι (0 : ℝ) 1 → HasSum (fun i ↦ F i t) (f t)) :
    HasSum (fun i ↦ ∫ t in (0 : ℝ)..1, F i t) (∫ t in (0 : ℝ)..1, f t) :=
  intervalIntegral.hasSum_integral_of_dominated_convergence (fun i t ↦ B i * |Real.log t| ^ q)
    hmeas hbound (Eventually.of_forall fun _ _ ↦ hB.mul_right _)
    (((intervalIntegrable_abs_log_pow q).const_mul (∑' i, B i)).congr fun _ _ ↦ by
      rw [tsum_mul_right, mul_comm]) hlim

private lemma tendsto_integral_Ioc_zero_one (G : ℝ → ℝ → ℝ) (C : ℝ) (q : ℕ) (L : ℝ)
    (hmeas : ∀ᶠ x in 𝓝[Ioo (0 : ℝ) 1] 1,
      AEStronglyMeasurable (G x) (volume.restrict (Ι (0 : ℝ) 1)))
    (hbound : ∀ᶠ x in 𝓝[Ioo (0 : ℝ) 1] 1,
      ∀ᵐ t ∂volume, t ∈ Ι (0 : ℝ) 1 → ‖G x t‖ ≤ C * |Real.log t| ^ q)
    (hcont : ∀ᵐ t ∂volume, t ∈ Ι (0 : ℝ) 1 →
      ContinuousWithinAt (fun x : ℝ ↦ G x t) (Ioo 0 1) 1)
    (hG1 : (∫ t in (0 : ℝ)..1, G 1 t) = L) :
    Tendsto (fun x : ℝ ↦ ∫ t in (0 : ℝ)..1, G x t) (𝓝[<] 1) (𝓝 L) := by
  have hdct := intervalIntegral.continuousWithinAt_of_dominated_interval
    hmeas hbound ((intervalIntegrable_abs_log_pow q).const_mul C) hcont
  unfold ContinuousWithinAt at hdct
  dsimp only at hdct
  rw [hG1] at hdct
  exact hdct.mono_left (nhdsWithin_le_iff.mpr (Ioo_mem_nhdsLT zero_lt_one))

/-- For $1 \le p \le a$, $1 \le r$, $q \in \mathbb{N}$, and $0 < x < 1$, the double power series
$\sum_{(k, n)} \mathrm{doubleSeriesTerm}(a, p, q, r, k, n) \, x^{a + 2k + 2n + 1}$ has sum
$x \int_0^1 \frac{(xt)^{a-p} (\log t)^q (\arctan(xt))^p}{(1 + (xt)^2)^r}\,dt$. -/
theorem hasSum_doubleSeriesTerm_mul_pow_eq_integral {a p q r : ℕ} (hp : 1 ≤ p) (hpa : p ≤ a)
    (hr : 1 ≤ r) {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    HasSum
      (fun z : ℕ × ℕ ↦ doubleSeriesTerm a p q r z.1 z.2 * x ^ (a + 2 * z.1 + 2 * z.2 + 1))
      (x * ∫ t in (0 : ℝ)..1,
        (x * t) ^ (a - p) * (Real.log t) ^ q * (Real.arctan (x * t)) ^ p /
          (1 + (x * t) ^ 2) ^ r) := by
  let B : ℕ × ℕ → ℝ := fun z ↦
    ((p.factorial : ℝ) / (2 : ℝ) ^ p) * (Nat.choose (r + z.1 - 1) z.1 : ℝ) *
      (Real.milgramConst z.2 (p - 1) / ((z.2 : ℝ) + (p : ℝ) / 2)) *
      x ^ (a + 2 * z.1 + 2 * z.2 + 1)
  let F : ℕ × ℕ → ℝ → ℝ := fun z t ↦
    ((p.factorial : ℝ) / (2 : ℝ) ^ p) *
      ((-1 : ℝ) ^ z.1 * (Nat.choose (r + z.1 - 1) z.1 : ℝ)) *
      ((-1 : ℝ) ^ z.2 * Real.milgramConst z.2 (p - 1) / ((z.2 : ℝ) + (p : ℝ) / 2)) *
      x ^ (a + 2 * z.1 + 2 * z.2 + 1) * t ^ (a + 2 * z.1 + 2 * z.2) * (Real.log t) ^ q
  have hmeas : ∀ z : ℕ × ℕ, AEStronglyMeasurable (F z) (volume.restrict (Ι (0 : ℝ) 1)) := by
    intro z
    rw [uIoc_of_le zero_le_one]
    have hi := ((intervalIntegrable_paperI_integrand (a + 2 * z.1 + 2 * z.2) 0 q 0).const_mul
      (((p.factorial : ℝ) / (2 : ℝ) ^ p) *
        ((-1 : ℝ) ^ z.1 * (Nat.choose (r + z.1 - 1) z.1 : ℝ)) *
        ((-1 : ℝ) ^ z.2 * Real.milgramConst z.2 (p - 1) / ((z.2 : ℝ) + (p : ℝ) / 2)) *
        x ^ (a + 2 * z.1 + 2 * z.2 + 1))).aestronglyMeasurable
    refine hi.congr (Eventually.of_forall fun t ↦ ?_)
    dsimp [F]; simp only [pow_zero, mul_one, div_one]; ring
  have hbound : ∀ z : ℕ × ℕ, ∀ᵐ t ∂volume, t ∈ Ι (0 : ℝ) 1 → ‖F z t‖ ≤ B z * |Real.log t| ^ q := by
    intro z
    refine Eventually.of_forall fun t ht ↦ ?_
    rw [uIoc_of_le zero_le_one] at ht
    dsimp [F, B]
    simp only [abs_mul, abs_div, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      Nat.abs_cast, abs_of_nonneg (Real.milgramConst_nonneg z.2 (p - 1)),
      abs_of_pos (by positivity : (0 : ℝ) < (p.factorial : ℝ) / (2 : ℝ) ^ p),
      abs_of_pos (by positivity : (0 : ℝ) < (z.2 : ℝ) + (p : ℝ) / 2),
      abs_of_pos (pow_pos hx0 _), abs_of_pos (pow_pos ht.1 _)]
    have ht_pow : t ^ (a + 2 * z.1 + 2 * z.2) ≤ 1 := pow_le_one₀ ht.1.le ht.2
    have hcoeff_nonneg : 0 ≤ (p.factorial : ℝ) / (2 : ℝ) ^ p *
        (Nat.choose (r + z.1 - 1) z.1 : ℝ) *
        (Real.milgramConst z.2 (p - 1) / ((z.2 : ℝ) + (p : ℝ) / 2)) *
        x ^ (a + 2 * z.1 + 2 * z.2 + 1) := by
      positivity [Real.milgramConst_nonneg z.2 (p - 1)]
    exact mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_right hcoeff_nonneg ht_pow) (by positivity)
  have hlim : ∀ᵐ t ∂volume, t ∈ Ι (0 : ℝ) 1 →
      HasSum (fun z : ℕ × ℕ ↦ F z t)
        (x * ((x * t) ^ (a - p) * (Real.log t) ^ q * (Real.arctan (x * t)) ^ p /
          (1 + (x * t) ^ 2) ^ r)) := by
    have hne : ∀ᵐ t ∂volume, t ≠ (1 : ℝ) := by
      rw [ae_iff]; simp only [ne_eq, not_not]; exact measure_singleton 1
    filter_upwards [hne] with t ht1 ht
    rw [uIoc_of_le zero_le_one] at ht
    exact hasSum_doubleSeriesTerm_integrand hp hpa hr hx0 hx1 ht.1 (lt_of_le_of_ne ht.2 ht1)
  have hdct := hasSum_integral_Ioc_zero_one F B q _
    (summable_doubleSeriesTerm_bound_coeff hp hr a hx0 hx1) hmeas hbound hlim
  rw [← intervalIntegral.integral_const_mul]
  refine hdct.congr_fun fun z ↦ ?_
  have hF_int : (∫ t in (0 : ℝ)..1, F z t) =
      ((p.factorial : ℝ) / (2 : ℝ) ^ p) *
        ((-1 : ℝ) ^ z.1 * (Nat.choose (r + z.1 - 1) z.1 : ℝ)) *
        ((-1 : ℝ) ^ z.2 * Real.milgramConst z.2 (p - 1) / ((z.2 : ℝ) + (p : ℝ) / 2)) *
        x ^ (a + 2 * z.1 + 2 * z.2 + 1) *
        (∫ t in (0 : ℝ)..1, t ^ (a + 2 * z.1 + 2 * z.2) * (Real.log t) ^ q) := by
    dsimp [F]
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun _ _ ↦ by ring
  rw [hF_int, doubleSeriesTerm_eq_factor hr a p q z.1 z.2, integral_pow_mul_log_pow]
  push_cast
  ring

/-- For $1 \le p \le a$, $1 \le r$, $q \in \mathbb{N}$, and $0 < x < 1$, the double power series
$\sum_{(k, n)} \mathrm{doubleSeriesTerm}(a, p, q, r, k, n) \, x^{a + 2k + 2n + 1}$ is summable
on $\mathbb{N} \times \mathbb{N}$. -/
theorem summable_doubleSeriesTerm_mul_pow {a p q r : ℕ} (hp : 1 ≤ p) (hpa : p ≤ a) (hr : 1 ≤ r)
    {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    Summable fun z : ℕ × ℕ ↦
      doubleSeriesTerm a p q r z.1 z.2 * x ^ (a + 2 * z.1 + 2 * z.2 + 1) :=
  (hasSum_doubleSeriesTerm_mul_pow_eq_integral hp hpa hr hx0 hx1).summable

/-- Radial Abel limit of Theorem `\label{CX1.1}`: for $1 \le p \le a$, $1 \le r$, and
$q \in \mathbb{N}$,
$$\lim_{x \to 1^-} \sum_{(k, n) \in \mathbb{N} \times \mathbb{N}}
\mathrm{doubleSeriesTerm}(a, p, q, r, k, n) \, x^{a + 2k + 2n + 1} = I(a, p, q, r).$$ -/
theorem theorem_CX1_1_abel {a p r : ℕ} (hp : 1 ≤ p) (hpa : p ≤ a) (hr : 1 ≤ r) (q : ℕ) :
    Tendsto
      (fun x : ℝ ↦ ∑' z : ℕ × ℕ,
        doubleSeriesTerm a p q r z.1 z.2 * x ^ (a + 2 * z.1 + 2 * z.2 + 1))
      (𝓝[<] 1) (𝓝 (paperI a p q r)) := by
  let G : ℝ → ℝ → ℝ := fun x t ↦
    x * ((x * t) ^ (a - p) * (Real.log t) ^ q * (Real.arctan (x * t)) ^ p /
      (1 + (x * t) ^ 2) ^ r)
  have hmeas : ∀ᶠ x in 𝓝[Ioo (0 : ℝ) 1] 1,
      AEStronglyMeasurable (G x) (volume.restrict (Ι (0 : ℝ) 1)) := by
    filter_upwards [self_mem_nhdsWithin] with x _
    have hcont : ContinuousOn (G x) (Ioc 0 1) := by
      dsimp [G]
      refine continuousOn_const.mul ((((continuousOn_const.mul continuousOn_id).pow (a - p)).mul
        ((Real.continuousOn_log.mono fun t (ht : t ∈ Ioc (0 : ℝ) 1) ↦ ht.1.ne').pow q)).mul
          ((Real.continuous_arctan.comp (continuous_const.mul continuous_id)).continuousOn.pow
            p) |>.div
        ((continuousOn_const.add ((continuousOn_const.mul continuousOn_id).pow 2)).pow r)
        fun t _ ↦ by positivity)
    rw [uIoc_of_le zero_le_one]
    exact hcont.aestronglyMeasurable measurableSet_Ioc
  have hbound : ∀ᶠ x in 𝓝[Ioo (0 : ℝ) 1] 1,
      ∀ᵐ t ∂volume, t ∈ Ι (0 : ℝ) 1 → ‖G x t‖ ≤ (Real.pi / 2) ^ p * |Real.log t| ^ q := by
    filter_upwards [self_mem_nhdsWithin] with x hx
    refine Eventually.of_forall fun t ht ↦ ?_
    rw [uIoc_of_le zero_le_one] at ht
    dsimp [G]
    have hxt0 : 0 ≤ x * t := mul_nonneg hx.1.le ht.1.le
    simp only [abs_mul, abs_div, abs_pow, abs_of_pos hx.1, abs_of_nonneg hxt0,
      abs_of_pos (by positivity : (0 : ℝ) < (1 + (x * t) ^ 2) ^ r)]
    have hx1 : x ≤ 1 := hx.2.le
    have hxt : x * t ≤ 1 := by nlinarith [hx.1, hx.2, ht.1, ht.2]
    have hpow : (x * t) ^ (a - p) ≤ 1 := pow_le_one₀ hxt0 hxt
    have harc : |Real.arctan (x * t)| ≤ Real.pi / 2 :=
      (abs_lt.mpr (Real.arctan_mem_Ioo (x * t))).le
    have hden : (1 : ℝ) ≤ (1 + (x * t) ^ 2) ^ r := one_le_pow₀ (by linarith [sq_nonneg (x * t)])
    refine (mul_le_mul_of_nonneg_left (div_le_self (by positivity) hden) hx.1.le).trans ?_
    calc
      x * ((x * t) ^ (a - p) * |Real.log t| ^ q * |Real.arctan (x * t)| ^ p)
        ≤ 1 * (1 * |Real.log t| ^ q * (Real.pi / 2) ^ p) := by gcongr
      _ = (Real.pi / 2) ^ p * |Real.log t| ^ q := by ring
  have hcont : ∀ᵐ t ∂volume, t ∈ Ι (0 : ℝ) 1 →
      ContinuousWithinAt (fun x : ℝ ↦ G x t) (Ioo 0 1) 1 :=
    Eventually.of_forall fun _ _ ↦ ContinuousAt.continuousWithinAt (by
      dsimp [G]; fun_prop (disch := positivity))
  refine (tendsto_integral_Ioc_zero_one G ((Real.pi / 2) ^ p) q (paperI a p q r)
    hmeas hbound hcont (by
      rw [paperI_def]
      exact intervalIntegral.integral_congr fun _ _ ↦ by dsimp [G]; simp)).congr' ?_
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with x hx
  dsimp [G]
  rw [intervalIntegral.integral_const_mul]
  exact (hasSum_doubleSeriesTerm_mul_pow_eq_integral (q := q) hp hpa hr hx.1 hx.2).tsum_eq.symm

/-! ### Absolute Convergence When `r ≤ q` (`theorem_CX1_1_of_le`) -/

private lemma rpow_five_fourths_mul_three_fourths_le {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    u ^ (5 / 4 : ℝ) * v ^ (3 / 4 : ℝ) ≤ (u + v) ^ 2 := by
  have hpow4 : (u ^ (5 / 4 : ℝ) * v ^ (3 / 4 : ℝ)) ^ 4 ≤ ((u + v) ^ 2) ^ 4 := by
    rw [mul_pow, ← Real.rpow_natCast (u ^ (5 / 4 : ℝ)) 4, ← Real.rpow_mul hu,
      ← Real.rpow_natCast (v ^ (3 / 4 : ℝ)) 4, ← Real.rpow_mul hv]
    norm_num
    have hdiff : (u + v) ^ 8 - u ^ 5 * v ^ 3 =
        u ^ 8 + 8 * u ^ 7 * v + 28 * u ^ 6 * v ^ 2 + 55 * u ^ 5 * v ^ 3 +
          70 * u ^ 4 * v ^ 4 + 56 * u ^ 3 * v ^ 5 + 28 * u ^ 2 * v ^ 6 +
          8 * u * v ^ 7 + v ^ 8 := by ring
    have hnonneg : 0 ≤ (u + v) ^ 8 - u ^ 5 * v ^ 3 := by rw [hdiff]; positivity
    linarith
  exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : 4 ≠ 0)).mp hpow4

private lemma norm_doubleSeriesTerm_le_of_le {a p q r : ℕ} (hp : 1 ≤ p) (hpa : p ≤ a)
    (hr : 1 ≤ r) (hrq : r ≤ q) :
    ∃ M : ℝ, 0 < M ∧ ∀ k n : ℕ,
      ‖doubleSeriesTerm a p q r k n‖ ≤
        M * (((k : ℝ) + 1) ^ (-(5 / 4 : ℝ)) * ((n : ℝ) + 1) ^ (-(5 / 4 : ℝ))) := by
  obtain ⟨C, hC_pos, hC⟩ := milgramConst_le_const_mul_sqrt (p - 1)
  let M : ℝ := (q.factorial : ℝ) * ((p.factorial : ℝ) / (2 : ℝ) ^ p) * (2 * C)
  refine ⟨M, by positivity, fun k n ↦ ?_⟩
  rw [doubleSeriesTerm_eq_factor hr a p q k n]
  simp only [Real.norm_eq_abs, abs_mul, abs_div, abs_pow, abs_neg, abs_one, one_pow, one_mul,
    Nat.abs_cast, abs_of_nonneg (Real.milgramConst_nonneg n (p - 1)),
    abs_of_pos (by positivity : (0 : ℝ) < (p.factorial : ℝ) / (2 : ℝ) ^ p),
    abs_of_pos (by positivity : (0 : ℝ) < (n : ℝ) + (p : ℝ) / 2),
    abs_of_pos (by positivity : (0 : ℝ) < ((a : ℝ) + 2 * (k : ℝ) + 2 * (n : ℝ) + 1) ^ (q + 1))]
  let A : ℝ := (a : ℝ) + 2 * (k : ℝ) + 2 * (n : ℝ) + 1
  have hA1 : 1 ≤ A := by
    dsimp [A]
    linarith [Nat.cast_nonneg (α := ℝ) a, Nat.cast_nonneg (α := ℝ) k, Nat.cast_nonneg (α := ℝ) n]
  have hkA : (k : ℝ) + 1 ≤ A := by
    have ha1 : (1 : ℝ) ≤ (a : ℝ) := Nat.one_le_cast.mpr (le_trans hp hpa)
    dsimp [A]; linarith [Nat.cast_nonneg (α := ℝ) k, Nat.cast_nonneg (α := ℝ) n]
  have hknA : ((k : ℝ) + 1) + ((n : ℝ) + 1) ≤ A := by
    have ha1 : (1 : ℝ) ≤ (a : ℝ) := Nat.one_le_cast.mpr (le_trans hp hpa)
    dsimp [A]; linarith [Nat.cast_nonneg (α := ℝ) k, Nat.cast_nonneg (α := ℝ) n]
  have hden_pow :
      ((k : ℝ) + 1) ^ (r - 1) * (((k : ℝ) + 1) ^ (5 / 4 : ℝ) * ((n : ℝ) + 1) ^ (3 / 4 : ℝ)) ≤
        A ^ (q + 1) := by
    have h1 : ((k : ℝ) + 1) ^ (r - 1) ≤ A ^ (r - 1) := pow_le_pow_left₀ (by positivity) hkA _
    have h2 : ((k : ℝ) + 1) ^ (5 / 4 : ℝ) * ((n : ℝ) + 1) ^ (3 / 4 : ℝ) ≤ A ^ 2 :=
      (rpow_five_fourths_mul_three_fourths_le (by positivity) (by positivity)).trans
        (pow_le_pow_left₀ (by positivity) hknA 2)
    have h3 : A ^ (r + 1) ≤ A ^ (q + 1) := pow_le_pow_right₀ hA1 (by omega)
    calc
      ((k : ℝ) + 1) ^ (r - 1) * (((k : ℝ) + 1) ^ (5 / 4 : ℝ) * ((n : ℝ) + 1) ^ (3 / 4 : ℝ))
        ≤ A ^ (r - 1) * A ^ 2 := mul_le_mul h1 h2 (by positivity) (by positivity)
      _ = A ^ (r + 1) := by rw [← pow_add, show r - 1 + 2 = r + 1 by omega]
      _ ≤ A ^ (q + 1) := h3
  have hmil : Real.milgramConst n (p - 1) / ((n : ℝ) + (p : ℝ) / 2) ≤
      2 * C * ((n : ℝ) + 1) ^ (-(1 / 2 : ℝ)) := by
    have hden_ge : ((n : ℝ) + 1) / 2 ≤ (n : ℝ) + (p : ℝ) / 2 := by
      have hp1 : (1 : ℝ) ≤ (p : ℝ) := Nat.one_le_cast.mpr hp
      linarith [Nat.cast_nonneg (α := ℝ) n]
    refine (div_le_div₀ (by positivity) (hC n) (by positivity) hden_ge).trans_eq ?_
    calc
      C * ((n : ℝ) + 1) ^ (1 / 2 : ℝ) / (((n : ℝ) + 1) / 2)
        = 2 * C * (((n : ℝ) + 1) ^ (1 / 2 : ℝ) / ((n : ℝ) + 1)) := by field_simp
      _ = 2 * C * ((n : ℝ) + 1) ^ (-(1 / 2 : ℝ)) := by
          congr 1; rw [← Real.rpow_sub_one (by positivity)]; norm_num
  have hnum : (Nat.choose (r + k - 1) k : ℝ) *
      (Real.milgramConst n (p - 1) / ((n : ℝ) + (p : ℝ) / 2)) ≤
      ((k : ℝ) + 1) ^ (r - 1) * (2 * C * ((n : ℝ) + 1) ^ (-(1 / 2 : ℝ))) :=
    mul_le_mul (choose_add_sub_one_le hr k) hmil
      (by positivity [Real.milgramConst_nonneg n (p - 1)]) (by positivity)
  have hfrac : ((Nat.choose (r + k - 1) k : ℝ) *
      (Real.milgramConst n (p - 1) / ((n : ℝ) + (p : ℝ) / 2))) / A ^ (q + 1) ≤
      (2 * C) * (((k : ℝ) + 1) ^ (-(5 / 4 : ℝ)) * ((n : ℝ) + 1) ^ (-(5 / 4 : ℝ))) := by
    refine (div_le_div₀ (by positivity) hnum (by positivity) hden_pow).trans_eq ?_
    have hk_ne : ((k : ℝ) + 1) ^ (r - 1) ≠ 0 := by positivity
    calc
      (((k : ℝ) + 1) ^ (r - 1) * (2 * C * ((n : ℝ) + 1) ^ (-(1 / 2 : ℝ)))) /
          (((k : ℝ) + 1) ^ (r - 1) *
            (((k : ℝ) + 1) ^ (5 / 4 : ℝ) * ((n : ℝ) + 1) ^ (3 / 4 : ℝ)))
        = (2 * C) * (((k : ℝ) + 1) ^ (5 / 4 : ℝ))⁻¹ *
            (((n : ℝ) + 1) ^ (-(1 / 2 : ℝ)) * (((n : ℝ) + 1) ^ (3 / 4 : ℝ))⁻¹) := by
          field_simp [hk_ne]
      _ = (2 * C) * (((k : ℝ) + 1) ^ (-(5 / 4 : ℝ)) * ((n : ℝ) + 1) ^ (-(5 / 4 : ℝ))) := by
          rw [← Real.rpow_neg (by positivity), ← Real.rpow_neg (by positivity),
            ← Real.rpow_add (by positivity)]
          norm_num; ring
  exact (show (q.factorial : ℝ) * ((p.factorial : ℝ) / (2 : ℝ) ^ p *
      (Nat.choose (r + k - 1) k : ℝ) *
      (Real.milgramConst n (p - 1) / ((n : ℝ) + (p : ℝ) / 2)) / A ^ (q + 1)) =
    (q.factorial : ℝ) * ((p.factorial : ℝ) / (2 : ℝ) ^ p) *
      (((Nat.choose (r + k - 1) k : ℝ) *
        (Real.milgramConst n (p - 1) / ((n : ℝ) + (p : ℝ) / 2))) / A ^ (q + 1)) by ring).trans_le
    ((mul_le_mul_of_nonneg_left hfrac (by positivity)).trans_eq (by dsimp [M]; ring))

private lemma summable_rpow_neg_five_fourths :
    Summable fun k : ℕ ↦ ((k : ℝ) + 1) ^ (-(5 / 4 : ℝ)) := by
  have h := (Real.summable_nat_rpow_inv.mpr (by norm_num : 1 < (5 / 4 : ℝ))).comp_injective
    (add_left_injective 1)
  refine h.congr fun k ↦ ?_
  rw [Function.comp_apply, Nat.cast_add, Nat.cast_one, Real.rpow_neg (by positivity)]

/-- Unconditional summability on $\mathbb{N} \times \mathbb{N}$ of `doubleSeriesTerm a p q r`
whenever $1 \le p \le a$ and $1 \le r \le q$. -/
theorem summable_doubleSeriesTerm_of_le {a p q r : ℕ} (hp : 1 ≤ p) (hpa : p ≤ a) (hr : 1 ≤ r)
    (hrq : r ≤ q) :
    Summable fun z : ℕ × ℕ ↦ doubleSeriesTerm a p q r z.1 z.2 := by
  obtain ⟨M, _, hM⟩ := norm_doubleSeriesTerm_le_of_le hp hpa hr hrq
  have hprod : Summable fun z : ℕ × ℕ ↦
      M * (((z.1 : ℝ) + 1) ^ (-(5 / 4 : ℝ)) * ((z.2 : ℝ) + 1) ^ (-(5 / 4 : ℝ))) :=
    (Summable.mul_of_nonneg summable_rpow_neg_five_fourths summable_rpow_neg_five_fourths
      (fun _ ↦ by positivity) (fun _ ↦ by positivity)).mul_left M
  have hnorm : Summable fun z : ℕ × ℕ ↦ ‖doubleSeriesTerm a p q r z.1 z.2‖ :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun z ↦ hM z.1 z.2) hprod
  exact hnorm.of_norm

/-- Unconditional double-series identity of Theorem `\label{CX1.1}` whenever $1 \le p \le a$ and
$1 \le r \le q$:
$$\sum_{(k, n) \in \mathbb{N} \times \mathbb{N}} \mathrm{doubleSeriesTerm}(a, p, q, r, k, n)
= I(a, p, q, r).$$ -/
theorem theorem_CX1_1_of_le {a p q r : ℕ} (hp : 1 ≤ p) (hpa : p ≤ a) (hr : 1 ≤ r) (hrq : r ≤ q) :
    HasSum (fun z : ℕ × ℕ ↦ doubleSeriesTerm a p q r z.1 z.2) (paperI a p q r) := by
  have hsum := summable_doubleSeriesTerm_of_le hp hpa hr hrq
  have hdct : Tendsto
      (fun x : ℝ ↦ ∑' z : ℕ × ℕ,
        doubleSeriesTerm a p q r z.1 z.2 * x ^ (a + 2 * z.1 + 2 * z.2 + 1))
      (𝓝[<] 1) (𝓝 (∑' z : ℕ × ℕ, doubleSeriesTerm a p q r z.1 z.2)) := by
    refine tendsto_tsum_of_dominated_convergence hsum.norm (fun z ↦ ?_) ?_
    · have hcont : ContinuousAt
          (fun x : ℝ ↦ doubleSeriesTerm a p q r z.1 z.2 * x ^ (a + 2 * z.1 + 2 * z.2 + 1)) 1 :=
        continuousAt_const.mul ((continuous_pow _).continuousAt)
      simpa only [one_pow, mul_one] using hcont.tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with x hx z
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_pow, abs_of_pos hx.1]
      exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ hx.1.le hx.2.le)
  have heq : (∑' z : ℕ × ℕ, doubleSeriesTerm a p q r z.1 z.2) = paperI a p q r :=
    tendsto_nhds_unique hdct (theorem_CX1_1_abel hp hpa hr q)
  rw [← heq]
  exact hsum.hasSum

/-- At $r = 1$ and $1 \le q$ (with $1 \le p \le a$), `doubleSeriesTerm a p q 1` is unconditionally
summable on $\mathbb{N} \times \mathbb{N}$ with sum `paperI a p q 1`. -/
theorem hasSum_doubleSeriesTerm_of_r_eq_one {a p q : ℕ} (hp : 1 ≤ p) (hpa : p ≤ a) (hq : 1 ≤ q) :
    HasSum (fun z : ℕ × ℕ ↦ doubleSeriesTerm a p q 1 z.1 z.2) (paperI a p q 1) :=
  theorem_CX1_1_of_le hp hpa le_rfl hq

/-! ### Iterated Convergence at `r = 1` for All `q : ℕ` (`theorem_CX1_1_of_r_eq_one`) -/

private lemma rpow_one_fourth_mul_three_fourths_le {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    u ^ (1 / 4 : ℝ) * v ^ (3 / 4 : ℝ) ≤ u + v := by
  have hpow4 : (u ^ (1 / 4 : ℝ) * v ^ (3 / 4 : ℝ)) ^ 4 ≤ (u + v) ^ 4 := by
    rw [mul_pow, ← Real.rpow_natCast (u ^ (1 / 4 : ℝ)) 4, ← Real.rpow_mul hu,
      ← Real.rpow_natCast (v ^ (3 / 4 : ℝ)) 4, ← Real.rpow_mul hv]
    norm_num
    have hdiff : (u + v) ^ 4 - u * v ^ 3 =
        u ^ 4 + 4 * u ^ 3 * v + 6 * u ^ 2 * v ^ 2 + 3 * u * v ^ 3 + v ^ 4 := by ring
    have hnonneg : 0 ≤ (u + v) ^ 4 - u * v ^ 3 := by rw [hdiff]; positivity
    linarith
  exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : 4 ≠ 0)).mp hpow4

private lemma inv_pow_sub_inv_pow_le {A B : ℝ} (hA : 1 ≤ A) (hAB : A ≤ B) (q : ℕ) :
    1 / A ^ (q + 1) - 1 / B ^ (q + 1) ≤ ((q : ℝ) + 1) * (B - A) / A ^ 2 := by
  have hA_pos : 0 < A := by linarith
  have hB_pos : 0 < B := by linarith
  have hgeom : B ^ (q + 1) - A ^ (q + 1) =
      (B - A) * ∑ j ∈ Finset.range (q + 1), B ^ j * A ^ (q - j) := by
    rw [mul_comm, ← geom_sum₂_mul]; simp only [Nat.add_sub_cancel]
  have hsum_le : (∑ j ∈ Finset.range (q + 1), B ^ j * A ^ (q - j)) ≤ ((q : ℝ) + 1) * B ^ q := by
    refine (Finset.sum_le_sum fun j hj ↦ ?_).trans_eq
      (by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one])
    have hjq : j ≤ q := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hA_pos.le hAB _) (by positivity)).trans_eq
      (by rw [← pow_add, Nat.add_sub_of_le hjq])
  have hnum_le : B ^ (q + 1) - A ^ (q + 1) ≤ ((q : ℝ) + 1) * (B - A) * B ^ q := by
    rw [hgeom]
    have := mul_le_mul_of_nonneg_left hsum_le (sub_nonneg.mpr hAB)
    linarith
  have hden_ge : A ^ 2 * B ^ q ≤ A ^ (q + 1) * B ^ (q + 1) := by
    have h2 : A * B ^ q ≤ B ^ (q + 1) := by
      rw [pow_succ']; exact mul_le_mul_of_nonneg_right hAB (by positivity)
    exact (show A ^ 2 * B ^ q = A * (A * B ^ q) by ring).trans_le
      (mul_le_mul (le_self_pow₀ hA (Nat.succ_ne_zero q)) h2 (by positivity) (by positivity))
  calc
    1 / A ^ (q + 1) - 1 / B ^ (q + 1)
      = (B ^ (q + 1) - A ^ (q + 1)) / (A ^ (q + 1) * B ^ (q + 1)) := by
        field_simp [hA_pos.ne', hB_pos.ne']
    _ ≤ (((q : ℝ) + 1) * (B - A) * B ^ q) / (A ^ 2 * B ^ q) :=
        div_le_div₀ (by positivity) hnum_le (by positivity) hden_ge
    _ = ((q : ℝ) + 1) * (B - A) / A ^ 2 := by
        have hBq : B ^ q ≠ 0 := by positivity
        field_simp [hBq]

/-- Iterated convergence of Theorem `\label{CX1.1}` at $r = 1$ for every $q \in \mathbb{N}$
(including $q = 0$, where the double series is only conditionally convergent):
$$\lim_{K \to \infty} \sum_{k = 0}^{K - 1} \sum_{n = 0}^\infty
\mathrm{doubleSeriesTerm}(a, p, q, 1, k, n) = I(a, p, q, 1).$$ -/
theorem theorem_CX1_1_of_r_eq_one {a p : ℕ} (hp : 1 ≤ p) (hpa : p ≤ a) (q : ℕ) :
    Tendsto
      (fun K : ℕ ↦ ∑ k ∈ Finset.range K, ∑' n : ℕ, doubleSeriesTerm a p q 1 k n)
      atTop (𝓝 (paperI a p q 1)) := by
  obtain ⟨C, hC_pos, hC⟩ := milgramConst_le_const_mul_sqrt (p - 1)
  let c₀ : ℝ := (-1 : ℝ) ^ q * (q.factorial : ℝ) * ((p.factorial : ℝ) / (2 : ℝ) ^ p)
  let term : ℕ → ℕ → ℝ := fun k n ↦
    (-1 : ℝ) ^ n * Real.milgramConst n (p - 1) /
      (((n : ℝ) + (p : ℝ) / 2) * ((a : ℝ) + 2 * (k : ℝ) + 2 * (n : ℝ) + 1) ^ (q + 1))
  let u : ℕ → ℝ := fun k ↦ c₀ * ∑' n : ℕ, term k n
  have hterm_eq (k n : ℕ) : doubleSeriesTerm a p q 1 k n = (-1 : ℝ) ^ k * (c₀ * term k n) := by
    rw [doubleSeriesTerm_eq_factor le_rfl a p q k n, show 1 + k - 1 = k by omega]
    dsimp [c₀, term]
    simp only [Nat.choose_self, Nat.cast_one, mul_one, div_eq_mul_inv, mul_inv]
    ring
  have hterm_norm (k n : ℕ) :
      ‖term k n‖ ≤
        (2 * C) * (((k : ℝ) + 1) ^ (-(1 / 4 : ℝ)) * ((n : ℝ) + 1) ^ (-(5 / 4 : ℝ))) := by
    dsimp [term]
    simp only [abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_nonneg (Real.milgramConst_nonneg n (p - 1)),
      abs_of_pos (by positivity : (0 : ℝ) < (n : ℝ) + (p : ℝ) / 2),
      abs_of_pos (by positivity : (0 : ℝ) < ((a : ℝ) + 2 * (k : ℝ) + 2 * (n : ℝ) + 1) ^ (q + 1))]
    let A : ℝ := (a : ℝ) + 2 * (k : ℝ) + 2 * (n : ℝ) + 1
    have ha1 : (1 : ℝ) ≤ (a : ℝ) := Nat.one_le_cast.mpr (le_trans hp hpa)
    have hA1 : 1 ≤ A := by
      dsimp [A]; linarith [Nat.cast_nonneg (α := ℝ) k, Nat.cast_nonneg (α := ℝ) n]
    have hknA : ((k : ℝ) + 1) + ((n : ℝ) + 1) ≤ A := by
      dsimp [A]; linarith [Nat.cast_nonneg (α := ℝ) k, Nat.cast_nonneg (α := ℝ) n]
    have hden_ge : ((k : ℝ) + 1) ^ (1 / 4 : ℝ) * ((n : ℝ) + 1) ^ (3 / 4 : ℝ) ≤ A ^ (q + 1) :=
      (rpow_one_fourth_mul_three_fourths_le (by positivity) (by positivity)).trans
        (hknA.trans (le_self_pow₀ hA1 (Nat.succ_ne_zero q)))
    have hden_n : ((n : ℝ) + 1) / 2 ≤ (n : ℝ) + (p : ℝ) / 2 := by
      have hp1 : (1 : ℝ) ≤ (p : ℝ) := Nat.one_le_cast.mpr hp
      linarith [Nat.cast_nonneg (α := ℝ) n]
    refine (div_le_div₀ (by positivity) (hC n) (by positivity)
      (mul_le_mul hden_n hden_ge (by positivity) (by positivity))).trans_eq ?_
    calc
      (C * ((n : ℝ) + 1) ^ (1 / 2 : ℝ)) /
          ((((n : ℝ) + 1) / 2) * (((k : ℝ) + 1) ^ (1 / 4 : ℝ) * ((n : ℝ) + 1) ^ (3 / 4 : ℝ)))
        = (2 * C) * (((k : ℝ) + 1) ^ (1 / 4 : ℝ))⁻¹ *
            (((n : ℝ) + 1) ^ (1 / 2 : ℝ) * (((n : ℝ) + 1) ^ (3 / 4 : ℝ))⁻¹ * ((n : ℝ) + 1)⁻¹) := by
          field_simp
      _ = (2 * C) * (((k : ℝ) + 1) ^ (-(1 / 4 : ℝ)) * ((n : ℝ) + 1) ^ (-(5 / 4 : ℝ))) := by
          rw [← Real.rpow_neg (by positivity), ← Real.rpow_neg (by positivity),
            ← Real.rpow_neg_one, ← Real.rpow_add (by positivity), ← Real.rpow_add (by positivity)]
          norm_num; ring
  have hterm_sum (k : ℕ) : Summable fun n : ℕ ↦ ‖term k n‖ := by
    refine (summable_rpow_neg_five_fourths.mul_left
      ((2 * C) * ((k : ℝ) + 1) ^ (-(1 / 4 : ℝ)))).of_nonneg_of_le (fun _ ↦ norm_nonneg _)
      fun n ↦ (hterm_norm k n).trans_eq (by ring)
  let S_n : ℝ := ∑' n : ℕ, ((n : ℝ) + 1) ^ (-(5 / 4 : ℝ))
  have hS_n_nonneg : 0 ≤ S_n := tsum_nonneg fun _ ↦ by positivity
  have hu_lim : Tendsto u atTop (𝓝 0) := by
    have h0 : Tendsto (fun k : ℕ ↦ |c₀| * (2 * C * S_n) * ((k : ℝ) + 1) ^ (-(1 / 4 : ℝ)))
        atTop (𝓝 0) := by
      have hadd : Tendsto (fun k : ℕ ↦ (k : ℝ) + 1) atTop atTop :=
        tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ)))
      simpa using ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp hadd).const_mul
        (|c₀| * (2 * C * S_n))
    refine squeeze_zero_norm (fun k ↦ ?_) h0
    dsimp [u]; rw [abs_mul]
    have htsum_le : ‖∑' n : ℕ, term k n‖ ≤
        ∑' n : ℕ, (2 * C) * (((k : ℝ) + 1) ^ (-(1 / 4 : ℝ)) * ((n : ℝ) + 1) ^ (-(5 / 4 : ℝ))) :=
      (norm_tsum_le_tsum_norm (hterm_sum k)).trans
        (Summable.tsum_le_tsum (hterm_norm k) (hterm_sum k)
          ((summable_rpow_neg_five_fourths.mul_left
            ((2 * C) * ((k : ℝ) + 1) ^ (-(1 / 4 : ℝ)))).congr fun _ ↦ by ring))
    rw [tsum_mul_left, tsum_mul_left] at htsum_le
    exact (mul_le_mul_of_nonneg_left htsum_le (abs_nonneg _)).trans_eq (by dsimp [S_n]; ring)
  have hu_diff : Summable fun k : ℕ ↦ |u k - u (k + 1)| := by
    let K₀ : ℝ := |c₀| * (4 * ((q : ℝ) + 1) * C * S_n)
    refine (summable_rpow_neg_five_fourths.mul_left K₀).of_nonneg_of_le (fun _ ↦ abs_nonneg _)
      fun k ↦ ?_
    dsimp [u]
    rw [← mul_sub, abs_mul, ← (hterm_sum k).of_norm.tsum_sub (hterm_sum (k + 1)).of_norm]
    let diffTerm : ℕ → ℝ := fun n ↦
      (2 * C) * (2 * ((q : ℝ) + 1)) *
        (((k : ℝ) + 1) ^ (-(5 / 4 : ℝ)) * ((n : ℝ) + 1) ^ (-(5 / 4 : ℝ)))
    have hdiff_sum : Summable diffTerm :=
      (summable_rpow_neg_five_fourths.mul_left
        ((2 * C) * (2 * ((q : ℝ) + 1)) * ((k : ℝ) + 1) ^ (-(5 / 4 : ℝ)))).congr
        fun _ ↦ by dsimp [diffTerm]; ring
    have hdiff_le : ∀ n : ℕ, ‖term k n - term (k + 1) n‖ ≤ diffTerm n := by
      intro n
      let A : ℝ := (a : ℝ) + 2 * (k : ℝ) + 2 * (n : ℝ) + 1
      let B : ℝ := (a : ℝ) + 2 * ((k + 1 : ℕ) : ℝ) + 2 * (n : ℝ) + 1
      have ha1 : (1 : ℝ) ≤ (a : ℝ) := Nat.one_le_cast.mpr (le_trans hp hpa)
      have hA1 : 1 ≤ A := by
        dsimp [A]; linarith [Nat.cast_nonneg (α := ℝ) k, Nat.cast_nonneg (α := ℝ) n]
      have hBA : B - A = 2 := by dsimp [A, B]; push_cast; ring
      have hAB : A ≤ B := by linarith
      have hknA : ((k : ℝ) + 1) + ((n : ℝ) + 1) ≤ A := by
        dsimp [A]; linarith [Nat.cast_nonneg (α := ℝ) k, Nat.cast_nonneg (α := ℝ) n]
      have hA2 : ((k : ℝ) + 1) ^ (5 / 4 : ℝ) * ((n : ℝ) + 1) ^ (3 / 4 : ℝ) ≤ A ^ 2 :=
        (rpow_five_fourths_mul_three_fourths_le (by positivity) (by positivity)).trans
          (pow_le_pow_left₀ (by positivity) hknA 2)
      have hden_n : ((n : ℝ) + 1) / 2 ≤ (n : ℝ) + (p : ℝ) / 2 := by
        have hp1 : (1 : ℝ) ≤ (p : ℝ) := Nat.one_le_cast.mpr hp
        linarith [Nat.cast_nonneg (α := ℝ) n]
      have hsub_eq : term k n - term (k + 1) n =
          (-1 : ℝ) ^ n * Real.milgramConst n (p - 1) / ((n : ℝ) + (p : ℝ) / 2) *
            (1 / A ^ (q + 1) - 1 / B ^ (q + 1)) := by
        dsimp [term, A, B]
        simp only [div_eq_mul_inv, mul_inv]
        push_cast
        ring
      have hsub_nonneg : 0 ≤ 1 / A ^ (q + 1) - 1 / B ^ (q + 1) :=
        sub_nonneg.mpr (one_div_le_one_div_of_le (by positivity)
          (pow_le_pow_left₀ (by positivity) hAB _))
      rw [hsub_eq, Real.norm_eq_abs, abs_mul, abs_div, abs_mul, abs_pow, abs_neg, abs_one,
        one_pow, one_mul, abs_of_nonneg (Real.milgramConst_nonneg n (p - 1)),
        abs_of_pos (by positivity : (0 : ℝ) < (n : ℝ) + (p : ℝ) / 2),
        abs_of_nonneg hsub_nonneg]
      have hinv : 1 / A ^ (q + 1) - 1 / B ^ (q + 1) ≤
          2 * ((q : ℝ) + 1) *
            (((k : ℝ) + 1) ^ (-(5 / 4 : ℝ)) * ((n : ℝ) + 1) ^ (-(3 / 4 : ℝ))) := by
        refine (inv_pow_sub_inv_pow_le hA1 hAB q).trans ?_
        rw [hBA]
        have hden_pos :
            0 < ((k : ℝ) + 1) ^ (5 / 4 : ℝ) * ((n : ℝ) + 1) ^ (3 / 4 : ℝ) :=
          mul_pos (Real.rpow_pos_of_pos (by positivity) _) (Real.rpow_pos_of_pos (by positivity) _)
        calc
          ((q : ℝ) + 1) * 2 / A ^ 2
            ≤ (2 * ((q : ℝ) + 1)) /
                (((k : ℝ) + 1) ^ (5 / 4 : ℝ) * ((n : ℝ) + 1) ^ (3 / 4 : ℝ)) :=
              div_le_div₀ (by positivity) (by linarith) hden_pos hA2
          _ = 2 * ((q : ℝ) + 1) *
                (((k : ℝ) + 1) ^ (-(5 / 4 : ℝ)) * ((n : ℝ) + 1) ^ (-(3 / 4 : ℝ))) := by
              rw [Real.rpow_neg (by positivity), Real.rpow_neg (by positivity)]; field_simp
      have hmil : Real.milgramConst n (p - 1) / ((n : ℝ) + (p : ℝ) / 2) ≤
          (2 * C) * ((n : ℝ) + 1) ^ (-(1 / 2 : ℝ)) := by
        calc
          Real.milgramConst n (p - 1) / ((n : ℝ) + (p : ℝ) / 2)
            ≤ (C * ((n : ℝ) + 1) ^ (1 / 2 : ℝ)) / (((n : ℝ) + 1) / 2) :=
              div_le_div₀ (by positivity) (hC n) (by positivity) hden_n
          _ = (2 * C) * ((n : ℝ) + 1) ^ (-(1 / 2 : ℝ)) := by
              have hk1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
              calc
                C * ((n : ℝ) + 1) ^ (1 / 2 : ℝ) / (((n : ℝ) + 1) / 2)
                  = (2 * C) * (((n : ℝ) + 1) ^ (1 / 2 : ℝ) / ((n : ℝ) + 1)) := by field_simp
                _ = (2 * C) * ((n : ℝ) + 1) ^ (-(1 / 2 : ℝ)) := by
                    congr 1; rw [← Real.rpow_sub_one hk1.ne']; norm_num
      calc
        Real.milgramConst n (p - 1) / ((n : ℝ) + (p : ℝ) / 2) *
            (1 / A ^ (q + 1) - 1 / B ^ (q + 1))
          ≤ ((2 * C) * ((n : ℝ) + 1) ^ (-(1 / 2 : ℝ))) *
              (2 * ((q : ℝ) + 1) * (((k : ℝ) + 1) ^ (-(5 / 4 : ℝ)) *
                ((n : ℝ) + 1) ^ (-(3 / 4 : ℝ)))) :=
            mul_le_mul hmil hinv hsub_nonneg (by positivity)
        _ = (2 * C) * (2 * ((q : ℝ) + 1)) *
              (((k : ℝ) + 1) ^ (-(5 / 4 : ℝ)) *
                (((n : ℝ) + 1) ^ (-(1 / 2 : ℝ)) * ((n : ℝ) + 1) ^ (-(3 / 4 : ℝ)))) := by ring
        _ = diffTerm n := by
            dsimp [diffTerm]; rw [← Real.rpow_add (by positivity)]; norm_num
    have htsum_diff := (norm_tsum_le_tsum_norm
      ((hterm_sum k).of_norm.sub (hterm_sum (k + 1)).of_norm).norm).trans
      (Summable.tsum_le_tsum hdiff_le
        ((hterm_sum k).of_norm.sub (hterm_sum (k + 1)).of_norm).norm hdiff_sum)
    have hdiff_val : (∑' n : ℕ, diffTerm n) =
        (4 * ((q : ℝ) + 1) * C * S_n) * ((k : ℝ) + 1) ^ (-(5 / 4 : ℝ)) := by
      dsimp [diffTerm, S_n]; rw [tsum_mul_left, tsum_mul_left]; ring
    rw [hdiff_val] at htsum_diff
    calc
      |c₀| * |∑' n : ℕ, (term k n - term (k + 1) n)|
        ≤ |c₀| * ((4 * ((q : ℝ) + 1) * C * S_n) * ((k : ℝ) + 1) ^ (-(5 / 4 : ℝ))) :=
          mul_le_mul_of_nonneg_left htsum_diff (abs_nonneg _)
      _ = K₀ * ((k : ℝ) + 1) ^ (-(5 / 4 : ℝ)) := by dsimp [K₀]; ring
  have hu_int (k : ℕ) :
      u k = ∫ t in (0 : ℝ)..1, t ^ (a - p + 2 * k) * (Real.log t) ^ q * (Real.arctan t) ^ p := by
    let w : ℕ → ℝ := fun n ↦
      c₀ * (Real.milgramConst n (p - 1) /
        (((n : ℝ) + (p : ℝ) / 2) * ((a : ℝ) + 2 * (k : ℝ) + 2 * (n : ℝ) + 1) ^ (q + 1)))
    have hw_term (n : ℕ) : (-1 : ℝ) ^ n * w n = c₀ * term k n := by dsimp [w, term]; ring
    have habs_w (n : ℕ) : |w n| = |c₀| * ‖term k n‖ := by
      calc
        |w n| = |(-1 : ℝ) ^ n * w n| := by simp
        _ = |c₀ * term k n| := by rw [hw_term]
        _ = |c₀| * ‖term k n‖ := by rw [abs_mul, Real.norm_eq_abs]
    have hw_lim : Tendsto w atTop (𝓝 0) :=
      squeeze_zero_norm (fun n ↦ by rw [Real.norm_eq_abs, habs_w])
        (by simpa using (hterm_sum k).tendsto_atTop_zero.const_mul |c₀|)
    have hw_diff : Summable fun n : ℕ ↦ |w n - w (n + 1)| :=
      (((hterm_sum k).add ((hterm_sum k).comp_injective
        (add_left_injective 1))).mul_left |c₀|).of_nonneg_of_le (fun _ ↦ abs_nonneg _) fun n ↦
        (abs_sub _ _).trans_eq (by
          dsimp [Function.comp_apply]
          rw [habs_w, habs_w, Real.norm_eq_abs, Real.norm_eq_abs]
          ring)
    let g : ℝ → ℝ := fun y ↦
      ∫ t in (0 : ℝ)..1,
        t ^ (a - p + 2 * k) * (Real.log t) ^ q * (Real.arctan (Real.sqrt y * t) / Real.sqrt y) ^ p
    have hg_sum : ∀ y ∈ Set.Ioo (0 : ℝ) 1,
        HasSum (fun n : ℕ ↦ (-1 : ℝ) ^ n * w n * y ^ n) (g y) := by
      intro y hy
      let x : ℝ := Real.sqrt y
      have hx0 : 0 < x := Real.sqrt_pos.mpr hy.1
      have hx1 : x < 1 := by
        rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt hy.1.le hy.2
      have hsq : x ^ 2 = y := Real.sq_sqrt hy.1.le
      let B_n : ℕ → ℝ := fun n ↦
        ((p.factorial : ℝ) / (2 : ℝ) ^ p) * (2 * C) * (x ^ 2) ^ n
      let Fn : ℕ → ℝ → ℝ := fun n t ↦
        ((p.factorial : ℝ) / (2 : ℝ) ^ p) *
          ((-1 : ℝ) ^ n * Real.milgramConst n (p - 1) / ((n : ℝ) + (p : ℝ) / 2)) *
          (x ^ 2) ^ n * t ^ (a + 2 * k + 2 * n) * (Real.log t) ^ q
      have hmeas : ∀ n : ℕ, AEStronglyMeasurable (Fn n) (volume.restrict (Ι (0 : ℝ) 1)) := by
        intro n
        rw [uIoc_of_le zero_le_one]
        have hi := ((intervalIntegrable_paperI_integrand (a + 2 * k + 2 * n) 0 q 0).const_mul
          (((p.factorial : ℝ) / (2 : ℝ) ^ p) *
            ((-1 : ℝ) ^ n * Real.milgramConst n (p - 1) / ((n : ℝ) + (p : ℝ) / 2)) *
            (x ^ 2) ^ n)).aestronglyMeasurable
        refine hi.congr (Eventually.of_forall fun t ↦ ?_)
        dsimp [Fn]; simp only [pow_zero, mul_one, div_one]; ring
      have hbound : ∀ n : ℕ, ∀ᵐ t ∂volume,
          t ∈ Ι (0 : ℝ) 1 → ‖Fn n t‖ ≤ B_n n * |Real.log t| ^ q := by
        intro n
        refine Eventually.of_forall fun t ht ↦ ?_
        rw [uIoc_of_le zero_le_one] at ht
        dsimp [Fn, B_n]
        simp only [abs_mul, abs_div, abs_pow, abs_neg, abs_one, one_pow, one_mul,
          abs_of_nonneg (Real.milgramConst_nonneg n (p - 1)),
          abs_of_pos (by positivity : (0 : ℝ) < (p.factorial : ℝ) / (2 : ℝ) ^ p),
          abs_of_pos (by positivity : (0 : ℝ) < (n : ℝ) + (p : ℝ) / 2),
          abs_of_nonneg (sq_nonneg x), abs_of_pos (pow_pos ht.1 _)]
        have hmil : Real.milgramConst n (p - 1) / ((n : ℝ) + (p : ℝ) / 2) ≤ 2 * C := by
          have hden_ge : ((n : ℝ) + 1) / 2 ≤ (n : ℝ) + (p : ℝ) / 2 := by
            have hp1 : (1 : ℝ) ≤ (p : ℝ) := Nat.one_le_cast.mpr hp
            linarith [Nat.cast_nonneg (α := ℝ) n]
          have hrpow1 : ((n : ℝ) + 1) ^ (1 / 2 : ℝ) ≤ (n : ℝ) + 1 :=
            (Real.rpow_le_rpow_of_exponent_le
              (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by norm_num : (1 / 2 : ℝ) ≤ 1)).trans_eq
              (Real.rpow_one _)
          calc
            Real.milgramConst n (p - 1) / ((n : ℝ) + (p : ℝ) / 2)
              ≤ (C * ((n : ℝ) + 1) ^ (1 / 2 : ℝ)) / (((n : ℝ) + 1) / 2) :=
                div_le_div₀ (by positivity) (hC n) (by positivity) hden_ge
            _ = 2 * C * (((n : ℝ) + 1) ^ (1 / 2 : ℝ) / ((n : ℝ) + 1)) := by field_simp
            _ ≤ 2 * C * 1 :=
                mul_le_mul_of_nonneg_left ((div_le_one (by positivity)).mpr hrpow1) (by positivity)
            _ = 2 * C := mul_one _
        have ht_pow : t ^ (a + 2 * k + 2 * n) ≤ 1 := pow_le_one₀ ht.1.le ht.2
        have h1 : (p.factorial : ℝ) / (2 : ℝ) ^ p *
            (Real.milgramConst n (p - 1) / ((n : ℝ) + (p : ℝ) / 2)) * (x ^ 2) ^ n *
            t ^ (a + 2 * k + 2 * n) ≤
            (p.factorial : ℝ) / (2 : ℝ) ^ p * (2 * C) * (x ^ 2) ^ n :=
          (mul_le_of_le_one_right
            (by positivity [Real.milgramConst_nonneg n (p - 1)]) ht_pow).trans
            (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hmil (by positivity)) (by positivity))
        exact mul_le_mul_of_nonneg_right h1 (by positivity)
      have hlim : ∀ᵐ t ∂volume, t ∈ Ι (0 : ℝ) 1 →
          HasSum (fun n : ℕ ↦ Fn n t)
            (t ^ (a - p + 2 * k) * (Real.log t) ^ q * (Real.arctan (x * t) / x) ^ p) := by
        refine Eventually.of_forall fun t ht ↦ ?_
        rw [uIoc_of_le zero_le_one] at ht
        have hxt_abs : |x * t| < 1 := by
          rw [abs_of_pos (mul_pos hx0 ht.1)]; nlinarith [hx0, hx1, ht.1, ht.2]
        have hscale := (Real.hasSum_arctan_pow_milgram hp hxt_abs).mul_left
          (t ^ (a - p + 2 * k) * (Real.log t) ^ q * (x ^ p)⁻¹)
        have hval : t ^ (a - p + 2 * k) * (Real.log t) ^ q * (x ^ p)⁻¹ * Real.arctan (x * t) ^ p =
            t ^ (a - p + 2 * k) * (Real.log t) ^ q * (Real.arctan (x * t) / x) ^ p := by
          rw [div_pow]; ring
        rw [hval] at hscale
        refine hscale.congr_fun fun n ↦ ?_
        dsimp [Fn]
        have hpow_t : t ^ (a + 2 * k + 2 * n) = t ^ (a - p + 2 * k) * t ^ (2 * n + p) := by
          rw [← pow_add]; congr 1; omega
        rw [hpow_t, mul_pow, pow_add (x : ℝ) (2 * n) p, ← pow_mul]
        have hxp : x ^ p ≠ 0 := pow_ne_zero p hx0.ne'
        field_simp [hxp]
      have hdct := hasSum_integral_Ioc_zero_one Fn B_n q _
        ((summable_geometric_of_lt_one (sq_nonneg x) (by nlinarith [sq_nonneg x])).mul_left _)
        hmeas hbound hlim
      refine hdct.congr_fun fun n ↦ ?_
      have hFn_int : (∫ t in (0 : ℝ)..1, Fn n t) =
          ((p.factorial : ℝ) / (2 : ℝ) ^ p) *
            ((-1 : ℝ) ^ n * Real.milgramConst n (p - 1) / ((n : ℝ) + (p : ℝ) / 2)) *
            (x ^ 2) ^ n * (∫ t in (0 : ℝ)..1, t ^ (a + 2 * k + 2 * n) * (Real.log t) ^ q) := by
        dsimp [Fn]
        rw [← intervalIntegral.integral_const_mul]
        exact intervalIntegral.integral_congr fun _ _ ↦ by ring
      rw [hFn_int, integral_pow_mul_log_pow, hsq]
      dsimp [w, c₀]
      simp only [div_eq_mul_inv, mul_inv]
      push_cast
      ring
    have hg_cont : Tendsto g (𝓝[<] 1)
        (𝓝 (∫ t in (0 : ℝ)..1, t ^ (a - p + 2 * k) * (Real.log t) ^ q * (Real.arctan t) ^ p)) := by
      let G : ℝ → ℝ → ℝ := fun y t ↦
        t ^ (a - p + 2 * k) * (Real.log t) ^ q * (Real.arctan (Real.sqrt y * t) / Real.sqrt y) ^ p
      have hmeas : ∀ᶠ y in 𝓝[Ioo (0 : ℝ) 1] 1,
          AEStronglyMeasurable (G y) (volume.restrict (Ι (0 : ℝ) 1)) := by
        filter_upwards [self_mem_nhdsWithin] with y hy
        have hcont : ContinuousOn (G y) (Ioc 0 1) := by
          dsimp [G]
          refine ((continuousOn_id.pow (a - p + 2 * k)).mul
            ((Real.continuousOn_log.mono fun t (ht : t ∈ Ioc (0 : ℝ) 1) ↦ ht.1.ne').pow q)).mul
            (((Real.continuous_arctan.comp (continuous_const.mul continuous_id)).div_const
              (Real.sqrt y)).continuousOn.pow p)
        rw [uIoc_of_le zero_le_one]
        exact hcont.aestronglyMeasurable measurableSet_Ioc
      have hbound : ∀ᶠ y in 𝓝[Ioo (0 : ℝ) 1] 1,
          ∀ᵐ t ∂volume, t ∈ Ι (0 : ℝ) 1 → ‖G y t‖ ≤ 1 * |Real.log t| ^ q := by
        filter_upwards [self_mem_nhdsWithin] with y hy
        refine Eventually.of_forall fun t ht ↦ ?_
        rw [uIoc_of_le zero_le_one] at ht
        dsimp [G]
        have hsq_pos : 0 < Real.sqrt y := Real.sqrt_pos.mpr hy.1
        simp only [abs_mul, abs_div, abs_pow, abs_of_pos ht.1, abs_of_pos hsq_pos, one_mul]
        have htp : t ^ (a - p + 2 * k) ≤ 1 := pow_le_one₀ ht.1.le ht.2
        have harc_div : |Real.arctan (Real.sqrt y * t)| / Real.sqrt y ≤ 1 := by
          have h1 : |Real.arctan (Real.sqrt y * t)| ≤ Real.sqrt y * t := by
            have := Real.abs_arctan_le_abs (x := Real.sqrt y * t)
            rwa [abs_of_pos (mul_pos hsq_pos ht.1)] at this
          calc
            |Real.arctan (Real.sqrt y * t)| / Real.sqrt y
              ≤ (Real.sqrt y * t) / Real.sqrt y := div_le_div_of_nonneg_right h1 hsq_pos.le
            _ = t := mul_div_cancel_left₀ t hsq_pos.ne'
            _ ≤ 1 := ht.2
        calc
          t ^ (a - p + 2 * k) * |Real.log t| ^ q *
              (|Real.arctan (Real.sqrt y * t)| / Real.sqrt y) ^ p
            ≤ 1 * |Real.log t| ^ q * 1 :=
              mul_le_mul (mul_le_mul_of_nonneg_right htp (by positivity))
                (pow_le_one₀ (by positivity) harc_div) (by positivity) (by positivity)
          _ = |Real.log t| ^ q := by ring
      have hcont : ∀ᵐ t ∂volume, t ∈ Ι (0 : ℝ) 1 →
          ContinuousWithinAt (fun y : ℝ ↦ G y t) (Ioo 0 1) 1 := by
        refine Eventually.of_forall fun t _ ↦ ContinuousAt.continuousWithinAt ?_
        dsimp [G]
        fun_prop (disch := norm_num)
      have hG1 : (∫ t in (0 : ℝ)..1, G 1 t) =
          ∫ t in (0 : ℝ)..1, t ^ (a - p + 2 * k) * (Real.log t) ^ q * (Real.arctan t) ^ p :=
        intervalIntegral.integral_congr fun _ _ ↦ by dsimp [G]; simp
      exact tendsto_integral_Ioc_zero_one G 1 q _ hmeas hbound hcont hG1
    have hlim_n := Real.tendsto_sum_powerSeries_neg_one_of_summable_diff
      hw_lim hw_diff hg_sum hg_cont
    have hlim_n' : Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.range N, c₀ * term k n) atTop (𝓝 (u k)) := by
      simpa [u, Finset.mul_sum, tsum_mul_left] using
        ((hterm_sum k).of_norm.mul_left c₀).hasSum.tendsto_sum_nat
    simp_rw [hw_term] at hlim_n
    exact tendsto_nhds_unique hlim_n' hlim_n
  let f : ℝ → ℝ := fun s ↦
    ∫ t in (0 : ℝ)..1, t ^ (a - p) * (Real.log t) ^ q * (Real.arctan t) ^ p / (1 + s * t ^ 2)
  have hf_sum : ∀ s ∈ Set.Ioo (0 : ℝ) 1,
      HasSum (fun k : ℕ ↦ (-1 : ℝ) ^ k * u k * s ^ k) (f s) := by
    intro s hs
    let Bk : ℕ → ℝ := fun k ↦ (Real.pi / 2) ^ p * s ^ k
    let Fk : ℕ → ℝ → ℝ := fun k t ↦
      (-1 : ℝ) ^ k * s ^ k * (t ^ (a - p + 2 * k) * (Real.log t) ^ q * (Real.arctan t) ^ p)
    have hmeas : ∀ k : ℕ, AEStronglyMeasurable (Fk k) (volume.restrict (Ι (0 : ℝ) 1)) := by
      intro k
      rw [uIoc_of_le zero_le_one]
      have hi := ((intervalIntegrable_paperI_integrand (a + 2 * k) p q 0).const_mul
        ((-1 : ℝ) ^ k * s ^ k)).aestronglyMeasurable
      refine hi.congr (Eventually.of_forall fun t ↦ ?_)
      dsimp [Fk]
      simp only [pow_zero, div_one]
      rw [show a + 2 * k - p = a - p + 2 * k by omega]
    have hbound : ∀ k : ℕ, ∀ᵐ t ∂volume, t ∈ Ι (0 : ℝ) 1 → ‖Fk k t‖ ≤ Bk k * |Real.log t| ^ q := by
      intro k
      refine Eventually.of_forall fun t ht ↦ ?_
      rw [uIoc_of_le zero_le_one] at ht
      dsimp [Fk, Bk]
      simp only [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
        abs_of_pos hs.1, abs_of_pos ht.1]
      have htp : t ^ (a - p + 2 * k) ≤ 1 := pow_le_one₀ ht.1.le ht.2
      have harc : |Real.arctan t| ≤ Real.pi / 2 := (abs_lt.mpr (Real.arctan_mem_Ioo t)).le
      have h1 : s ^ k * (t ^ (a - p + 2 * k) * |Real.log t| ^ q * |Real.arctan t| ^ p) ≤
          s ^ k * (1 * |Real.log t| ^ q * (Real.pi / 2) ^ p) :=
        mul_le_mul_of_nonneg_left (mul_le_mul (mul_le_mul_of_nonneg_right htp (by positivity))
          (pow_le_pow_left₀ (abs_nonneg _) harc p) (pow_nonneg (abs_nonneg _) p) (by positivity))
          (pow_nonneg hs.1.le k)
      exact h1.trans_eq (by ring)
    have hlim : ∀ᵐ t ∂volume, t ∈ Ι (0 : ℝ) 1 →
        HasSum (fun k : ℕ ↦ Fk k t)
          (t ^ (a - p) * (Real.log t) ^ q * (Real.arctan t) ^ p / (1 + s * t ^ 2)) := by
      refine Eventually.of_forall fun t ht ↦ ?_
      rw [uIoc_of_le zero_le_one] at ht
      have hst : |s * t ^ 2| < 1 := by
        rw [abs_of_pos (mul_pos hs.1 (sq_pos_of_pos ht.1))]
        have ht2 : t ^ 2 ≤ 1 := pow_le_one₀ ht.1.le ht.2
        nlinarith [hs.1, hs.2, sq_nonneg t]
      have hg := (hasSum_one_add_inv_pow le_rfl hst).mul_left
        (t ^ (a - p) * (Real.log t) ^ q * (Real.arctan t) ^ p)
      rw [pow_one, ← div_eq_mul_inv] at hg
      refine hg.congr_fun fun k ↦ ?_
      dsimp [Fk]
      rw [Nat.add_sub_cancel_left, Nat.choose_self, Nat.cast_one, mul_one, mul_pow, ← pow_mul,
        pow_add t (a - p) (2 * k)]
      ring
    exact (hasSum_integral_Ioc_zero_one Fk Bk q _
      ((summable_geometric_of_lt_one hs.1.le hs.2).mul_left _) hmeas hbound hlim).congr_fun
      fun k ↦ by dsimp [Fk]; rw [intervalIntegral.integral_const_mul, ← hu_int k]; ring
  have hf_cont : Tendsto f (𝓝[<] 1) (𝓝 (paperI a p q 1)) := by
    let G : ℝ → ℝ → ℝ := fun s t ↦
      t ^ (a - p) * (Real.log t) ^ q * (Real.arctan t) ^ p / (1 + s * t ^ 2)
    have hmeas : ∀ᶠ s in 𝓝[Ioo (0 : ℝ) 1] 1,
        AEStronglyMeasurable (G s) (volume.restrict (Ι (0 : ℝ) 1)) := by
      filter_upwards [self_mem_nhdsWithin] with s hs
      have hcont : ContinuousOn (G s) (Ioc 0 1) := by
        dsimp [G]
        refine (((continuousOn_id.pow (a - p)).mul
          ((Real.continuousOn_log.mono fun t (ht : t ∈ Ioc (0 : ℝ) 1) ↦ ht.1.ne').pow q)).mul
          (Real.continuous_arctan.continuousOn.pow p)).div
          (continuousOn_const.add (continuousOn_const.mul (continuousOn_id.pow 2)))
          fun t _ ↦ by positivity [hs.1]
      rw [uIoc_of_le zero_le_one]
      exact hcont.aestronglyMeasurable measurableSet_Ioc
    have hbound : ∀ᶠ s in 𝓝[Ioo (0 : ℝ) 1] 1,
        ∀ᵐ t ∂volume, t ∈ Ι (0 : ℝ) 1 → ‖G s t‖ ≤ (Real.pi / 2) ^ p * |Real.log t| ^ q := by
      filter_upwards [self_mem_nhdsWithin] with s hs
      refine Eventually.of_forall fun t ht ↦ ?_
      rw [uIoc_of_le zero_le_one] at ht
      dsimp [G]
      have hden : (1 : ℝ) ≤ 1 + s * t ^ 2 := by nlinarith [hs.1, sq_nonneg t]
      simp only [abs_div, abs_mul, abs_pow, abs_of_pos ht.1,
        abs_of_pos (by linarith : (0 : ℝ) < 1 + s * t ^ 2)]
      have htp : t ^ (a - p) ≤ 1 := pow_le_one₀ ht.1.le ht.2
      have harc : |Real.arctan t| ≤ Real.pi / 2 := (abs_lt.mpr (Real.arctan_mem_Ioo t)).le
      have hnum_nonneg : 0 ≤ t ^ (a - p) * |Real.log t| ^ q * |Real.arctan t| ^ p :=
        mul_nonneg (mul_nonneg (pow_nonneg ht.1.le _) (by positivity)) (by positivity)
      refine (div_le_self hnum_nonneg hden).trans ?_
      exact (mul_le_mul (mul_le_mul_of_nonneg_right htp (by positivity))
        (pow_le_pow_left₀ (abs_nonneg _) harc p) (pow_nonneg (abs_nonneg _) p)
        (by positivity)).trans_eq (by ring)
    have hcont : ∀ᵐ t ∂volume, t ∈ Ι (0 : ℝ) 1 →
        ContinuousWithinAt (fun s : ℝ ↦ G s t) (Ioo 0 1) 1 :=
      Eventually.of_forall fun _ _ ↦ ContinuousAt.continuousWithinAt (by
        dsimp [G]; fun_prop (disch := positivity))
    exact tendsto_integral_Ioc_zero_one G ((Real.pi / 2) ^ p) q (paperI a p q 1)
      hmeas hbound hcont (by
        rw [paperI_def]
        exact intervalIntegral.integral_congr fun _ _ ↦ by dsimp [G]; simp)
  exact (Real.tendsto_sum_powerSeries_neg_one_of_summable_diff
    hu_lim hu_diff hf_sum hf_cont).congr fun K ↦ Finset.sum_congr rfl fun k _ ↦ by
      dsimp [u]; simp_rw [hterm_eq k, tsum_mul_left]

/-! ### Polynomial-in-$\pi$ Double Series (`theorem_DTTH`) and Explicit Examples -/

/-- Radial Abel-limit form of Theorem `\label{DTTH}`: for $1 \le p \le a$, $1 \le r$, and
$\lfloor (a - p) / 2 \rfloor + ((a - p) \bmod 2) < r$, the $q = 0$ double power series tends as
$x \to 1^-$ to a $\mathbb{Q}$-polynomial in $\pi$ of degree at most $p + 1$. -/
theorem theorem_DTTH_abel {a p r : ℕ} (hp : 1 ≤ p) (hpa : p ≤ a) (hr : 1 ≤ r)
    (har : (a - p) / 2 + (a - p) % 2 < r) :
    ∃ c : ℕ → ℚ,
      Tendsto
        (fun x : ℝ ↦ ∑' z : ℕ × ℕ,
          doubleSeriesTerm a p 0 r z.1 z.2 * x ^ (a + 2 * z.1 + 2 * z.2 + 1))
        (𝓝[<] 1) (𝓝 (∑ i ∈ Finset.range (p + 2), (c i : ℝ) * Real.pi ^ i)) := by
  obtain ⟨c, hc⟩ := theorem_MT4 hpa har
  exact ⟨c, hc ▸ theorem_CX1_1_abel hp hpa hr 0⟩

/-- Iterated-series form of Theorem `\label{DTTH}` at $r = 1$: for $1 \le p \le a$ and
$\lfloor (a - p) / 2 \rfloor + ((a - p) \bmod 2) < 1$ (i.e., $a = p$), the $q = 0$ iterated
series converges to a $\mathbb{Q}$-polynomial in $\pi$ of degree at most $p + 1$. -/
theorem theorem_DTTH_of_r_eq_one {a p : ℕ} (hp : 1 ≤ p) (hpa : p ≤ a)
    (har : (a - p) / 2 + (a - p) % 2 < 1) :
    ∃ c : ℕ → ℚ,
      Tendsto
        (fun K : ℕ ↦ ∑ k ∈ Finset.range K, ∑' n : ℕ, doubleSeriesTerm a p 0 1 k n)
        atTop (𝓝 (∑ i ∈ Finset.range (p + 2), (c i : ℝ) * Real.pi ^ i)) := by
  obtain ⟨c, hc⟩ := theorem_MT4 hpa har
  exact ⟨c, hc ▸ theorem_CX1_1_of_r_eq_one hp hpa 0⟩

private lemma mem_Ioo_pi_div_two_of_mem_uIcc_pi_div_four
    {θ : ℝ} (hθ : θ ∈ uIcc (0 : ℝ) (Real.pi / 4)) :
    θ ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) := by
  rw [uIcc_of_le (by positivity)] at hθ
  exact ⟨by linarith [Real.pi_pos, hθ.1], by linarith [Real.pi_pos, hθ.2]⟩

private lemma paperI_add_two_p_zero_two (p : ℕ) :
    paperI (p + 2) p 0 2 =
      1 / 2 * (∫ θ in (0 : ℝ)..(Real.pi / 4), θ ^ p) -
        1 / 2 * (∫ θ in (0 : ℝ)..(Real.pi / 4), θ ^ p * Real.cos (2 * θ)) := by
  rw [show p + 2 = 2 + p by omega, paperI_add_eq_integral]
  simp only [pow_zero, mul_one]
  have hsub := intervalIntegral.integral_comp_mul_deriv
    (fun θ hθ ↦ Real.hasDerivAt_tan_of_mem_Ioo (mem_Ioo_pi_div_two_of_mem_uIcc_pi_div_four hθ))
    (fun θ hθ ↦ ContinuousAt.continuousWithinAt (by
      have hcos := (Real.cos_pos_of_mem_Ioo (mem_Ioo_pi_div_two_of_mem_uIcc_pi_div_four hθ)).ne'
      fun_prop (disch := exact pow_ne_zero 2 hcos)))
    (show Continuous fun x : ℝ ↦ x ^ 2 * (Real.arctan x) ^ p / (1 + x ^ 2) ^ 2 by
      fun_prop (disch := intro x; positivity))
  rw [Real.tan_zero, Real.tan_pi_div_four] at hsub
  rw [← hsub]
  have heq : ∀ᵐ θ ∂volume, θ ∈ uIoc (0 : ℝ) (Real.pi / 4) →
      ((fun x : ℝ ↦ x ^ 2 * (Real.arctan x) ^ p / (1 + x ^ 2) ^ 2) ∘ Real.tan) θ *
        (1 / Real.cos θ ^ 2) =
      1 / 2 * θ ^ p - 1 / 2 * (θ ^ p * Real.cos (2 * θ)) := by
    refine Eventually.of_forall fun θ hθ ↦ ?_
    rw [uIoc_of_le (by positivity)] at hθ
    have hI : θ ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
      ⟨by linarith [Real.pi_pos, hθ.1], by linarith [Real.pi_pos, hθ.2]⟩
    have hcos : Real.cos θ ≠ 0 := (Real.cos_pos_of_mem_Ioo hI).ne'
    have hsec : 1 + Real.sin θ ^ 2 / Real.cos θ ^ 2 = (Real.cos θ ^ 2)⁻¹ := by
      field_simp [hcos]; linarith [Real.sin_sq_add_cos_sq θ]
    dsimp only [Function.comp_apply]
    rw [Real.arctan_tan hI.1 hI.2, Real.tan_eq_sin_div_cos, div_pow, hsec, Real.cos_two_mul']
    field_simp [hcos]
    linear_combination θ ^ p * Real.sin_sq_add_cos_sq θ
  rw [intervalIntegral.integral_congr_ae heq,
    intervalIntegral.integral_sub
      (Continuous.intervalIntegrable (by fun_prop) 0 (Real.pi / 4))
      (Continuous.intervalIntegrable (by fun_prop) 0 (Real.pi / 4)),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]

private lemma integral_poly_trig_pi_div_four (P Q P' Q' : ℝ → ℝ) (m : ℝ)
    (hP : ∀ θ, HasDerivAt P (P' θ) θ) (hQ : ∀ θ, HasDerivAt Q (Q' θ) θ)
    {f : ℝ → ℝ} (hf_cont : Continuous f)
    (hmatch : ∀ θ,
      (P' θ - m * Q θ) * Real.sin (m * θ) + (Q' θ + m * P θ) * Real.cos (m * θ) = f θ) :
    (∫ θ in (0 : ℝ)..(Real.pi / 4), f θ) =
      (P (Real.pi / 4) * Real.sin (m * (Real.pi / 4)) +
        Q (Real.pi / 4) * Real.cos (m * (Real.pi / 4))) - Q 0 := by
  have hderiv : ∀ θ ∈ uIcc (0 : ℝ) (Real.pi / 4),
      HasDerivAt (fun t : ℝ ↦ P t * Real.sin (m * t) + Q t * Real.cos (m * t)) (f θ) θ := by
    intro θ _
    have hs : HasDerivAt (fun t : ℝ ↦ Real.sin (m * t)) (Real.cos (m * θ) * (m * 1)) θ :=
      (Real.hasDerivAt_sin (m * θ)).comp θ ((hasDerivAt_id θ).const_mul m)
    have hc : HasDerivAt (fun t : ℝ ↦ Real.cos (m * t)) (-Real.sin (m * θ) * (m * 1)) θ :=
      (Real.hasDerivAt_cos (m * θ)).comp θ ((hasDerivAt_id θ).const_mul m)
    exact (((hP θ).mul hs).add ((hQ θ).mul hc)).congr_deriv (by linear_combination hmatch θ)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hf_cont.intervalIntegrable 0 _)]
  simp only [mul_zero, Real.sin_zero, Real.cos_zero, mul_one]
  ring

/-- Exact evaluation $I(4, 2, 0, 2) = \frac{1}{384}(48 - 6\pi^2 + \pi^3)$. -/
theorem paperI_4_2_0_2 :
    paperI 4 2 0 2 = (48 - 6 * Real.pi ^ 2 + Real.pi ^ 3) / 384 := by
  rw [paperI_add_two_p_zero_two 2, _root_.integral_pow,
    integral_poly_trig_pi_div_four (fun t ↦ t ^ 2 / 2 - 1 / 4) (fun t ↦ t / 2)
      (fun θ ↦ θ) (fun _ ↦ 1 / 2) 2
      (fun θ ↦ by convert ((hasDerivAt_pow 2 θ).div_const 2).sub_const (1 / 4 : ℝ) using 1; ring)
      (fun θ ↦ by convert (hasDerivAt_id' θ).div_const 2 using 1)
      (by fun_prop) (fun θ ↦ by ring),
    show 2 * (Real.pi / 4) = Real.pi / 2 by ring, Real.sin_pi_div_two, Real.cos_pi_div_two]
  norm_num; ring

/-- Exact evaluation $I(5, 3, 0, 3) = \frac{1}{8192}(-48 + 12\pi^2 + \pi^4)$. -/
theorem paperI_5_3_0_3 :
    paperI 5 3 0 3 = (-48 + 12 * Real.pi ^ 2 + Real.pi ^ 4) / 8192 := by
  rw [show (5 : ℕ) = 2 + 3 by decide, paperI_add_eq_integral]
  simp only [pow_zero, mul_one]
  have hsub := intervalIntegral.integral_comp_mul_deriv
    (fun θ hθ ↦ Real.hasDerivAt_tan_of_mem_Ioo (mem_Ioo_pi_div_two_of_mem_uIcc_pi_div_four hθ))
    (fun θ hθ ↦ ContinuousAt.continuousWithinAt (by
      have hcos := (Real.cos_pos_of_mem_Ioo (mem_Ioo_pi_div_two_of_mem_uIcc_pi_div_four hθ)).ne'
      fun_prop (disch := exact pow_ne_zero 2 hcos)))
    (show Continuous fun x : ℝ ↦ x ^ 2 * (Real.arctan x) ^ 3 / (1 + x ^ 2) ^ 3 by
      fun_prop (disch := intro x; positivity))
  rw [Real.tan_zero, Real.tan_pi_div_four] at hsub
  rw [← hsub]
  have heq : ∀ᵐ θ ∂volume, θ ∈ uIoc (0 : ℝ) (Real.pi / 4) →
      ((fun x : ℝ ↦ x ^ 2 * (Real.arctan x) ^ 3 / (1 + x ^ 2) ^ 3) ∘ Real.tan) θ *
        (1 / Real.cos θ ^ 2) =
      1 / 8 * θ ^ 3 - 1 / 8 * (θ ^ 3 * Real.cos (4 * θ)) := by
    refine Eventually.of_forall fun θ hθ ↦ ?_
    rw [uIoc_of_le (by positivity)] at hθ
    have hI : θ ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
      ⟨by linarith [Real.pi_pos, hθ.1], by linarith [Real.pi_pos, hθ.2]⟩
    have hcos : Real.cos θ ≠ 0 := (Real.cos_pos_of_mem_Ioo hI).ne'
    have hsec : 1 + Real.sin θ ^ 2 / Real.cos θ ^ 2 = (Real.cos θ ^ 2)⁻¹ := by
      field_simp [hcos]; linarith [Real.sin_sq_add_cos_sq θ]
    dsimp only [Function.comp_apply]
    rw [Real.arctan_tan hI.1 hI.2, Real.tan_eq_sin_div_cos, div_pow, hsec,
      show (4 : ℝ) * θ = 2 * (2 * θ) by ring, Real.cos_two_mul', Real.sin_two_mul,
      Real.cos_two_mul']
    field_simp [hcos]
    linear_combination (θ ^ 3 * (Real.sin θ ^ 2 + Real.cos θ ^ 2 + 1)) * Real.sin_sq_add_cos_sq θ
  rw [intervalIntegral.integral_congr_ae heq,
    intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) 0 (Real.pi / 4))
      (Continuous.intervalIntegrable (by fun_prop) 0 (Real.pi / 4)),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, _root_.integral_pow,
    integral_poly_trig_pi_div_four
      (fun t ↦ t ^ 3 / 4 - 3 * t / 32) (fun t ↦ 3 * t ^ 2 / 16 - 3 / 128)
      (fun θ ↦ 3 * θ ^ 2 / 4 - 3 / 32) (fun θ ↦ 3 * θ / 8) 4
      (fun θ ↦ by
        convert ((hasDerivAt_pow 3 θ).div_const 4).sub
          ((hasDerivAt_id' θ).const_mul (3 / 32 : ℝ)) using 1
        · funext t; simp; ring
        · push_cast; ring)
      (fun θ ↦ by
        convert (((hasDerivAt_pow 2 θ).const_mul 3).div_const 16).sub_const
          (3 / 128 : ℝ) using 1
        push_cast; ring)
      (by fun_prop) (fun θ ↦ by ring),
    show 4 * (Real.pi / 4) = Real.pi by ring, Real.sin_pi, Real.cos_pi]
  norm_num; ring

/-- Exact evaluation $I(6, 4, 0, 2) = \frac{1}{10240}(-3840 + 480\pi^2 - 10\pi^4 + \pi^5)$. -/
theorem paperI_6_4_0_2 :
    paperI 6 4 0 2 = (-3840 + 480 * Real.pi ^ 2 - 10 * Real.pi ^ 4 + Real.pi ^ 5) / 10240 := by
  rw [paperI_add_two_p_zero_two 4, _root_.integral_pow,
    integral_poly_trig_pi_div_four
      (fun t ↦ t ^ 4 / 2 - 3 * t ^ 2 / 2 + 3 / 4) (fun t ↦ t ^ 3 - 3 * t / 2)
      (fun θ ↦ 2 * θ ^ 3 - 3 * θ) (fun θ ↦ 3 * θ ^ 2 - 3 / 2) 2
      (fun θ ↦ by
        convert (((hasDerivAt_pow 4 θ).div_const 2).sub
          (((hasDerivAt_pow 2 θ).const_mul 3).div_const 2)).add_const (3 / 4 : ℝ) using 1
        push_cast; ring)
      (fun θ ↦ by
        convert (hasDerivAt_pow 3 θ).sub ((hasDerivAt_id' θ).const_mul (3 / 2 : ℝ)) using 1
        · funext t; simp; ring
        · push_cast; ring)
      (by fun_prop) (fun θ ↦ by ring),
    show 2 * (Real.pi / 4) = Real.pi / 2 by ring, Real.sin_pi_div_two, Real.cos_pi_div_two]
  norm_num; ring

/-- Exact evaluation
$I(7, 5, 0, 2) = \frac{1}{49152}(46080 - 23040\pi + 960\pi^3 - 12\pi^5 + \pi^6)$. -/
theorem paperI_7_5_0_2 :
    paperI 7 5 0 2 =
      (46080 - 23040 * Real.pi + 960 * Real.pi ^ 3 - 12 * Real.pi ^ 5 + Real.pi ^ 6) / 49152 := by
  rw [paperI_add_two_p_zero_two 5, _root_.integral_pow,
    integral_poly_trig_pi_div_four
      (fun t ↦ t ^ 5 / 2 - 5 * t ^ 3 / 2 + 15 * t / 4)
      (fun t ↦ 5 * t ^ 4 / 4 - 15 * t ^ 2 / 4 + 15 / 8)
      (fun θ ↦ 5 * θ ^ 4 / 2 - 15 * θ ^ 2 / 2 + 15 / 4) (fun θ ↦ 5 * θ ^ 3 - 15 * θ / 2) 2
      (fun θ ↦ by
        convert (((hasDerivAt_pow 5 θ).div_const 2).sub
          (((hasDerivAt_pow 3 θ).const_mul 5).div_const 2)).add
            ((hasDerivAt_id' θ).const_mul (15 / 4 : ℝ)) using 1
        · funext t; simp; ring
        · push_cast; ring)
      (fun θ ↦ by
        convert ((((hasDerivAt_pow 4 θ).const_mul 5).div_const 4).sub
          (((hasDerivAt_pow 2 θ).const_mul 15).div_const 4)).add_const (15 / 8 : ℝ) using 1
        push_cast; ring)
      (by fun_prop) (fun θ ↦ by ring),
    show 2 * (Real.pi / 4) = Real.pi / 2 by ring, Real.sin_pi_div_two, Real.cos_pi_div_two]
  norm_num; ring

/-- Simplified $(k, n)$ summand for $(a, p, q, r) = (4, 2, 0, 2)$:
$\frac{1}{2} \frac{(-1)^n t_n(1)}{n + 1} \frac{(-1)^k (1 + k)}{2k + 2n + 5}$. -/
theorem doubleSeriesTerm_4_2_0_2 (k n : ℕ) :
    doubleSeriesTerm 4 2 0 2 k n =
      (1 / 2 : ℝ) * ((-1 : ℝ) ^ n * Real.milgramConst n 1 / ((n : ℝ) + 1)) *
        ((-1 : ℝ) ^ k * (1 + (k : ℝ)) / (2 * (k : ℝ) + 2 * (n : ℝ) + 5)) := by
  rw [doubleSeriesTerm_eq_factor (by decide) 4 2 0 k n, show 2 + k - 1 = k + 1 by omega,
    Nat.choose_succ_self_right]
  push_cast; norm_num; ring

/-- Simplified $(k, n)$ summand for $(a, p, q, r) = (5, 3, 0, 3)$:
$\frac{3}{16} \frac{(-1)^n t_n(2)}{n + 3/2} \frac{(-1)^k (1 + k)(k + 2)}{k + n + 3}$. -/
theorem doubleSeriesTerm_5_3_0_3 (k n : ℕ) :
    doubleSeriesTerm 5 3 0 3 k n =
      (3 / 16 : ℝ) * ((-1 : ℝ) ^ n * Real.milgramConst n 2 / ((n : ℝ) + 3 / 2)) *
        ((-1 : ℝ) ^ k * (1 + (k : ℝ)) * ((k : ℝ) + 2) / ((k : ℝ) + (n : ℝ) + 3)) := by
  rw [doubleSeriesTerm_eq_factor (by decide) 5 3 0 k n, show 3 + k - 1 = k + 2 by omega]
  have hch : (Nat.choose (k + 2) k : ℝ) = ((k : ℝ) + 1) * ((k : ℝ) + 2) / 2 := by
    have h1 := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right k 2)
    rw [Nat.add_sub_cancel_left, Nat.factorial_two,
      show (k + 2).factorial = (k + 2) * (k + 1) * k.factorial by
        rw [Nat.factorial_succ, Nat.factorial_succ]; ring] at h1
    have h2 : ((Nat.choose (k + 2) k * 2 : ℕ) : ℝ) = (((k + 2) * (k + 1) : ℕ) : ℝ) :=
      congrArg Nat.cast (Nat.eq_of_mul_eq_mul_right (Nat.factorial_pos k) (by linarith))
    push_cast at h2; linarith
  rw [hch]; push_cast
  rw [show (5 : ℝ) + 2 * (k : ℝ) + 2 * (n : ℝ) + 1 = 2 * ((k : ℝ) + (n : ℝ) + 3) by ring]
  norm_num
  field_simp [show (k : ℝ) + (n : ℝ) + 3 ≠ 0 by positivity,
    show (n : ℝ) + 3 / 2 ≠ 0 by positivity]
  ring

/-- Simplified $(k, n)$ summand for $(a, p, q, r) = (6, 4, 0, 2)$:
$\frac{3}{2} \frac{(-1)^n t_n(3)}{n + 2} \frac{(-1)^k (k + 1)}{2k + 2n + 7}$. -/
theorem doubleSeriesTerm_6_4_0_2 (k n : ℕ) :
    doubleSeriesTerm 6 4 0 2 k n =
      (3 / 2 : ℝ) * ((-1 : ℝ) ^ n * Real.milgramConst n 3 / ((n : ℝ) + 2)) *
        ((-1 : ℝ) ^ k * ((k : ℝ) + 1) / (2 * (k : ℝ) + 2 * (n : ℝ) + 7)) := by
  rw [doubleSeriesTerm_eq_factor (by decide) 6 4 0 k n, show 2 + k - 1 = k + 1 by omega,
    Nat.choose_succ_self_right]
  push_cast; norm_num; ring

/-- Simplified $(k, n)$ summand for $(a, p, q, r) = (7, 5, 0, 2)$:
$\frac{15}{8} \frac{(-1)^n t_n(4)}{n + 5/2} \frac{(-1)^k (k + 1)}{k + n + 4}$. -/
theorem doubleSeriesTerm_7_5_0_2 (k n : ℕ) :
    doubleSeriesTerm 7 5 0 2 k n =
      (15 / 8 : ℝ) * ((-1 : ℝ) ^ n * Real.milgramConst n 4 / ((n : ℝ) + 5 / 2)) *
        ((-1 : ℝ) ^ k * ((k : ℝ) + 1) / ((k : ℝ) + (n : ℝ) + 4)) := by
  rw [doubleSeriesTerm_eq_factor (by decide) 7 5 0 k n, show 2 + k - 1 = k + 1 by omega,
    Nat.choose_succ_self_right]
  push_cast
  rw [show (7 : ℝ) + 2 * (k : ℝ) + 2 * (n : ℝ) + 1 = 2 * ((k : ℝ) + (n : ℝ) + 4) by ring]
  norm_num
  field_simp [show (k : ℝ) + (n : ℝ) + 4 ≠ 0 by positivity,
    show (n : ℝ) + 5 / 2 ≠ 0 by positivity]
  ring

private lemma example_DTTH_of_paperI {a p r c : ℕ} {val : ℝ} (hp : 1 ≤ p) (hpa : p ≤ a)
    (hr : 1 ≤ r) (hval : paperI a p 0 r = val) (hc : a + 1 = c) :
    Tendsto
      (fun x : ℝ ↦ ∑' z : ℕ × ℕ, doubleSeriesTerm a p 0 r z.1 z.2 * x ^ (2 * z.1 + 2 * z.2 + c))
      (𝓝[<] 1) (𝓝 val) := by
  rw [← hval]
  simpa only [show ∀ z : ℕ × ℕ, a + 2 * z.1 + 2 * z.2 + 1 = 2 * z.1 + 2 * z.2 + c from
    fun _ ↦ by omega] using theorem_CX1_1_abel (a := a) (p := p) (r := r) hp hpa hr 0

/-- First example of Theorem `\label{DTTH}` ($a = 4, p = 2, r = 2$):
$$\lim_{x \to 1^-} \sum_{(k, n) \in \mathbb{N} \times \mathbb{N}}
\mathrm{doubleSeriesTerm}(4, 2, 0, 2, k, n) \, x^{2k + 2n + 5}
= \frac{1}{384}(48 - 6\pi^2 + \pi^3).$$ -/
theorem example_DTTH_4_2_2 :
    Tendsto
      (fun x : ℝ ↦ ∑' z : ℕ × ℕ, doubleSeriesTerm 4 2 0 2 z.1 z.2 * x ^ (2 * z.1 + 2 * z.2 + 5))
      (𝓝[<] 1) (𝓝 ((48 - 6 * Real.pi ^ 2 + Real.pi ^ 3) / 384)) :=
  example_DTTH_of_paperI (by decide) (by decide) (by decide) paperI_4_2_0_2 rfl

/-- Second example of Theorem `\label{DTTH}` ($a = 5, p = 3, r = 3$):
$$\lim_{x \to 1^-} \sum_{(k, n) \in \mathbb{N} \times \mathbb{N}}
\mathrm{doubleSeriesTerm}(5, 3, 0, 3, k, n) \, x^{2k + 2n + 6}
= \frac{1}{8192}(-48 + 12\pi^2 + \pi^4).$$ -/
theorem example_DTTH_5_3_3 :
    Tendsto
      (fun x : ℝ ↦ ∑' z : ℕ × ℕ, doubleSeriesTerm 5 3 0 3 z.1 z.2 * x ^ (2 * z.1 + 2 * z.2 + 6))
      (𝓝[<] 1) (𝓝 ((-48 + 12 * Real.pi ^ 2 + Real.pi ^ 4) / 8192)) :=
  example_DTTH_of_paperI (by decide) (by decide) (by decide) paperI_5_3_0_3 rfl

/-- Third example of Theorem `\label{DTTH}` ($a = 6, p = 4, r = 2$):
$$\lim_{x \to 1^-} \sum_{(k, n) \in \mathbb{N} \times \mathbb{N}}
\mathrm{doubleSeriesTerm}(6, 4, 0, 2, k, n) \, x^{2k + 2n + 7}
= \frac{1}{10240}(-3840 + 480\pi^2 - 10\pi^4 + \pi^5).$$ -/
theorem example_DTTH_6_4_2 :
    Tendsto
      (fun x : ℝ ↦ ∑' z : ℕ × ℕ, doubleSeriesTerm 6 4 0 2 z.1 z.2 * x ^ (2 * z.1 + 2 * z.2 + 7))
      (𝓝[<] 1) (𝓝 ((-3840 + 480 * Real.pi ^ 2 - 10 * Real.pi ^ 4 + Real.pi ^ 5) / 10240)) :=
  example_DTTH_of_paperI (by decide) (by decide) (by decide) paperI_6_4_0_2 rfl

/-- Fourth example of Theorem `\label{DTTH}` ($a = 7, p = 5, r = 2$):
$$\lim_{x \to 1^-} \sum_{(k, n) \in \mathbb{N} \times \mathbb{N}}
\mathrm{doubleSeriesTerm}(7, 5, 0, 2, k, n) \, x^{2k + 2n + 8}
= \frac{1}{49152}(46080 - 23040\pi + 960\pi^3 - 12\pi^5 + \pi^6).$$ -/
theorem example_DTTH_7_5_2 :
    Tendsto
      (fun x : ℝ ↦ ∑' z : ℕ × ℕ, doubleSeriesTerm 7 5 0 2 z.1 z.2 * x ^ (2 * z.1 + 2 * z.2 + 8))
      (𝓝[<] 1)
      (𝓝 ((46080 - 23040 * Real.pi + 960 * Real.pi ^ 3 - 12 * Real.pi ^ 5 + Real.pi ^ 6) /
        49152)) :=
  example_DTTH_of_paperI (by decide) (by decide) (by decide) paperI_7_5_0_2 rfl

end Papers.arxiv_2308_01583
