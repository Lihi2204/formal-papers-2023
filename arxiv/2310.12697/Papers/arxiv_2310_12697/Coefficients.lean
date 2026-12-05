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

public import Mathlib.Combinatorics.Enumerative.Stirling
public import Papers.arxiv_2310_12697.Defs

import PaperLib.Combinatorics.Enumerative.FaaDiBruno
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Closed-Form Coefficients and Power Series for Clark--Ismail's Functions

This module establishes closed-form Stirling and Bernoulli formulas for the Maclaurin coefficients
$\gamma(j, k)$ of $g_j(v)$ and $C(j, k)$ of $\mathfrak{g}_j(v)$, derives the corresponding
convergent Maclaurin expansion of $\mathfrak{g}_j(v)$ on $|v| < 2\pi$, evaluates small concrete
entries matching Tables 2 and 3, and provides explicit counterexamples documenting the missing
$1 / k!$ cancellation in two printed formulas of `main.tex`
(`arXiv:2310.12697v1`).

## Main declarations

- `Papers.arxiv_2310_12697.iteratedDeriv_F1_pow_zero`: iterated derivatives of
  $F_1(t)^{j+1}$ at $t = 0$ via Faà di Bruno's formula and the reciprocal-shifted partial Bell
  polynomial evaluation.
- `Papers.arxiv_2310_12697.iteratedDeriv_exp_sub_one_pow_zero`: iterated derivatives of
  $(e^t - 1)^{j+1}$ at $t = 0$ in terms of Stirling numbers of the second kind.
- `Papers.arxiv_2310_12697.iteratedDeriv_g_zero_eq_stirling`,
  `Papers.arxiv_2310_12697.gammaCoeff_eq_stirling`,
  `Papers.arxiv_2310_12697.gammaCoeff_div_factorial_eq_bernoulli`: closed-form expressions for
  $g_j^{(k)}(0)$, $\gamma(j, k)$, and $\gamma(j, k) / j!$ in terms of Stirling numbers of the
  second kind and Bernoulli numbers.
- `Papers.arxiv_2310_12697.C`, `Papers.arxiv_2310_12697.C_def`,
  `Papers.arxiv_2310_12697.C_zero`, `Papers.arxiv_2310_12697.C_eq_zero_of_le`,
  `Papers.arxiv_2310_12697.iteratedDeriv_frakG_zero`,
  `Papers.arxiv_2310_12697.hasSum_frakG_stirling`,
  `Papers.arxiv_2310_12697.C_div_factorial_eq_bernoulli`: the coefficients $C(j, k)$,
  iterated derivatives and convergent Maclaurin series of $\mathfrak{g}_j(v)$ on $|v| < 2\pi$, and
  the Bernoulli--Stirling formula for $C(j, k) / (j!\, k!)$.
- `Papers.arxiv_2310_12697.gammaCoeff_one_zero`,
  `Papers.arxiv_2310_12697.gammaCoeff_one_one`,
  `Papers.arxiv_2310_12697.gammaCoeff_one_two`,
  `Papers.arxiv_2310_12697.gammaCoeff_two_zero`,
  `Papers.arxiv_2310_12697.gammaCoeff_two_one`,
  `Papers.arxiv_2310_12697.C_one_two`, `Papers.arxiv_2310_12697.C_one_three`,
  `Papers.arxiv_2310_12697.C_two_three`: concrete evaluations matching Tables 2 and 3.
- `Papers.arxiv_2310_12697.erratum_thm5_gammaCoeff_counterexample`,
  `Papers.arxiv_2310_12697.erratum_thm9_gammaCoeff_counterexample`: counterexamples at
  $j = 1, k = 2$ to the printed `k!`-scaled statements.

## Source correspondence

- `main.tex` (`arXiv:2310.12697v1`), Section 6, Theorem, Equation (`\label{gamma(n-k)-Eq}`,
  repaired):
  `Papers.arxiv_2310_12697.iteratedDeriv_g_zero_eq_stirling`,
  `Papers.arxiv_2310_12697.gammaCoeff_eq_stirling`,
  `Papers.arxiv_2310_12697.erratum_thm5_gammaCoeff_counterexample`.
- `main.tex` (`arXiv:2310.12697v1`), Section 7, Theorem, Equations: `Papers.arxiv_2310_12697.C`,
  `Papers.arxiv_2310_12697.C_def`, `Papers.arxiv_2310_12697.iteratedDeriv_frakG_zero`,
  `Papers.arxiv_2310_12697.hasSum_frakG_stirling`.
- `main.tex` (`arXiv:2310.12697v1`), Section 9, Theorem, Equations
  (`\label{gamma(n-k)-Brnn-Eq}`, repaired;
  `\label{coef-Bernoul-frak(g(t))}`):
  `Papers.arxiv_2310_12697.gammaCoeff_div_factorial_eq_bernoulli`,
  `Papers.arxiv_2310_12697.erratum_thm9_gammaCoeff_counterexample`,
  `Papers.arxiv_2310_12697.C_div_factorial_eq_bernoulli`.
- `main.tex` (`arXiv:2310.12697v1`), Section 11, Tables: concrete value theorems for
  `gammaCoeff` and
  `C`.

## Formalization Notes

In `main.tex` (`arXiv:2310.12697v1`), the proof of the closed-form
formula for $\gamma(j, k)$ correctly computes $k!\, \gamma(j, k)$ as
$k!$ times the Stirling sum, but the final statement and its Bernoulli
reformulation (`\label{gamma(n-k)-Brnn-Eq}` in `\label{Maclaurin-f(n)(t)-Bern-thm}`) retain the
extraneous $k!$ factor: the right-hand side of `\label{gamma(n-k)-Eq}` equals $\gamma(j, k)$
rather than $\gamma(j, k) / k!$ (so multiplying by $k!$ yields $g_j^{(k)}(0) = k!\, \gamma(j, k)$
rather than $\gamma(j, k)$), and the right-hand side of `\label{gamma(n-k)-Brnn-Eq}` equals
$\gamma(j, k) / j!$ rather than $\gamma(j, k) / (j!\, k!)$. Both discrepancies are witnessed at
$j = 1, k = 2$ (`erratum_thm5_gammaCoeff_counterexample` and
`erratum_thm9_gammaCoeff_counterexample`), while `gammaCoeff_eq_stirling` and
`gammaCoeff_div_factorial_eq_bernoulli` formalize the repaired identities.
-/

@[expose] public section

namespace Papers.arxiv_2310_12697

open scoped ContDiff Nat

section IteratedDerivHelpers

private lemma nat_factorial_cast_ne_zero (n : ℕ) : (n.factorial : ℝ) ≠ 0 :=
  Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)

private lemma nat_choose_mul_factorial_real {a b : ℕ} (h : b ≤ a) :
    (a.choose b : ℝ) * (b.factorial : ℝ) * ((a - b).factorial : ℝ) = (a.factorial : ℝ) := by
  exact_mod_cast Nat.choose_mul_factorial_mul_factorial h

private lemma neg_one_pow_sub {p q : ℕ} (h : q ≤ p) :
    (-1 : ℝ) ^ (p - q) = (-1 : ℝ) ^ p * (-1 : ℝ) ^ q := by
  calc (-1 : ℝ) ^ (p - q)
    _ = (-1 : ℝ) ^ (p - q) * ((-1 : ℝ) ^ q * (-1 : ℝ) ^ q) := by
        rw [← mul_pow]
        norm_num
    _ = ((-1 : ℝ) ^ (p - q) * (-1 : ℝ) ^ q) * (-1 : ℝ) ^ q := by ring
    _ = (-1 : ℝ) ^ p * (-1 : ℝ) ^ q := by rw [← pow_add, Nat.sub_add_cancel h]

/-- Iterated derivatives of $F_1(t)^{j + 1}$ at $t = 0$, computed via Faà di Bruno's formula
and the reciprocal-shifted evaluation of exponential partial Bell polynomials. -/
theorem iteratedDeriv_F1_pow_zero (j m : ℕ) :
    iteratedDeriv m (fun t ↦ F1 t ^ (j + 1)) 0 =
      (-1 : ℝ) ^ m * (m.factorial : ℝ) *
        ∑ p ∈ Finset.range (m + 1),
          (-1 : ℝ) ^ p * ((j + 1).descFactorial p : ℝ) / ((m + p).factorial : ℝ) *
            ∑ q ∈ Finset.range (p + 1),
              (-1 : ℝ) ^ q *
                (((m + p).choose (p - q) : ℝ) * (Nat.stirlingSecond (m + q) q : ℝ)) := by
  have hcomp : (fun t : ℝ ↦ F1 t ^ (j + 1)) = (fun x : ℝ ↦ x ^ (j + 1)) ∘ F1 := rfl
  have hf : ContDiffAt ℝ m (fun x : ℝ ↦ x ^ (j + 1)) (F1 0) :=
    (contDiff_id.pow (j + 1)).contDiffAt
  have hg : ContDiffAt ℝ m F1 0 := contDiff_F1.contDiffAt.of_le (by simp)
  rw [hcomp, Combinatorics.iteratedDeriv_comp_eq_sum_incompleteBellPoly hf hg, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  have hpow : iteratedDeriv p (fun x : ℝ ↦ x ^ (j + 1)) (F1 0) =
      ((j + 1).descFactorial p : ℝ) := by
    rw [F1_zero, iteratedDeriv_pow, one_pow, mul_one]
  have hbell_congr :
      Combinatorics.incompleteBellPoly m p (fun l ↦ iteratedDeriv l F1 0) =
        Combinatorics.incompleteBellPoly m p
          (fun l ↦ (1 : ℝ) * (-1 : ℝ) ^ l * (1 / ((l : ℝ) + 1))) := by
    refine Combinatorics.incompleteBellPoly_congr fun l _ _ ↦ ?_
    rw [iteratedDeriv_F1_zero]
    ring
  have hbell_inv :
      Combinatorics.incompleteBellPoly m p (fun l ↦ (1 : ℝ) / ((l : ℝ) + 1)) =
        (m.factorial : ℝ) / ((m + p).factorial : ℝ) *
          ∑ q ∈ Finset.range (p + 1),
            (-1 : ℝ) ^ (p - q) *
              (((m + p).choose (p - q) : ℝ) * (Nat.stirlingSecond (m + q) q : ℝ)) := by
    have hfun : (fun l : ℕ ↦ (1 : ℝ) / ((l : ℝ) + 1)) =
        fun l : ℕ ↦ algebraMap ℚ ℝ (1 / ((l : ℚ) + 1)) := by
      ext l
      simp
    rw [hfun, Combinatorics.incompleteBellPoly_inv_add_one]
    simp [eq_ratCast]
  have hbell_sign :
      (∑ q ∈ Finset.range (p + 1),
          (-1 : ℝ) ^ (p - q) *
            (((m + p).choose (p - q) : ℝ) * (Nat.stirlingSecond (m + q) q : ℝ))) =
        (-1 : ℝ) ^ p * ∑ q ∈ Finset.range (p + 1),
          (-1 : ℝ) ^ q *
            (((m + p).choose (p - q) : ℝ) * (Nat.stirlingSecond (m + q) q : ℝ)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun q hq ↦ ?_
    rw [neg_one_pow_sub (Nat.lt_succ_iff.mp (Finset.mem_range.mp hq)), mul_assoc]
  rw [hpow, hbell_congr, Combinatorics.incompleteBellPoly_mul_pow_mul, one_pow, one_mul, hbell_inv,
    hbell_sign]
  ring

/-- Iterated derivatives of $(e^t - 1)^{j + 1}$ at $t = 0$ in terms of Stirling numbers of the
second kind. -/
theorem iteratedDeriv_exp_sub_one_pow_zero (j l : ℕ) :
    iteratedDeriv l (fun t ↦ (Real.exp t - 1) ^ (j + 1)) 0 =
      ((j + 1).factorial : ℝ) * (Nat.stirlingSecond l (j + 1) : ℝ) := by
  have hcomp : (fun t : ℝ ↦ (Real.exp t - 1) ^ (j + 1)) =
      (fun x : ℝ ↦ x ^ (j + 1)) ∘ (fun t : ℝ ↦ Real.exp t - 1) := rfl
  have hf : ContDiffAt ℝ l (fun x : ℝ ↦ x ^ (j + 1)) (Real.exp 0 - 1) :=
    (contDiff_id.pow (j + 1)).contDiffAt
  have hg : ContDiffAt ℝ l (fun t : ℝ ↦ Real.exp t - 1) 0 :=
    (Real.contDiff_exp.sub contDiff_const).contDiffAt
  rw [hcomp, Combinatorics.iteratedDeriv_comp_eq_sum_incompleteBellPoly
    (f := fun x : ℝ ↦ x ^ (j + 1)) (g := fun t : ℝ ↦ Real.exp t - 1) hf hg]
  have hderiv_sub : ∀ m : ℕ, 1 ≤ m → iteratedDeriv m (fun t : ℝ ↦ Real.exp t - 1) 0 = 1 := by
    intro m hm
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hm
    have hd : deriv (fun t : ℝ ↦ Real.exp t - 1) = Real.exp := by
      ext t
      simp
    have hexp : iteratedDeriv n Real.exp 0 = 1 := by
      simpa using congrFun (iteratedDeriv_exp_const_mul n 1) 0
    rw [iteratedDeriv_succ', hd, hexp]
  have hbell : ∀ k : ℕ,
      Combinatorics.incompleteBellPoly l k
          (fun m ↦ iteratedDeriv m (fun t : ℝ ↦ Real.exp t - 1) 0) =
        (Nat.stirlingSecond l k : ℝ) := fun k ↦ by
    rw [Combinatorics.incompleteBellPoly_congr (y := fun _ ↦ (1 : ℝ)) fun m hm _ ↦
        hderiv_sub m hm,
      Combinatorics.incompleteBellPoly_const_one]
  simp_rw [Real.exp_zero, sub_self, iteratedDeriv_fun_pow_zero, hbell, Nat.cast_ite, Nat.cast_zero,
    ite_mul, zero_mul]
  rw [Finset.sum_ite_eq']
  split_ifs with hmem
  · rfl
  · have hlt : l < j + 1 := by
      rw [Finset.mem_range] at hmem
      omega
    rw [Nat.stirlingSecond_eq_zero_of_lt hlt, Nat.cast_zero, mul_zero]

end IteratedDerivHelpers

section BernoulliStirlingHelpers

private lemma iteratedDeriv_f_zero_eq_bernoulli {j : ℕ} (hj : 1 ≤ j) (r : ℕ) :
    iteratedDeriv r (f j) 0 =
      ((j + r).factorial : ℝ) *
        ((-1 : ℝ) ^ (r + 1) * (bernoulli (r + 1) : ℝ) / ((r + 1).factorial : ℝ)) := by
  rw [iteratedDeriv_f hj r 0, iteratedDeriv_G_zero_eq_bernoulli hj (j + r)]
  have hnot : ¬ (j + r < j - 1) := by omega
  have hsub : j + r - (j - 1) = r + 1 := by omega
  rw [ite_eq_right (fun h ↦ absurd h hnot), hsub]

private lemma bernoulli_succ_div_factorial_real (r : ℕ) :
    (bernoulli (r + 1) : ℝ) / ((r + 1).factorial : ℝ) =
      ((r + 2).factorial : ℝ) *
        ∑ q ∈ Finset.range (r + 2),
          (-1 : ℝ) ^ q / ((q : ℝ) + 1) *
            (Nat.stirlingSecond (r + q + 1) q : ℝ) /
              (((r + 1 - q).factorial : ℝ) * ((r + q + 1).factorial : ℝ)) := by
  have hq :
      ((bernoulli (r + 1) : ℚ) : ℝ) =
        ((((r + 1).factorial : ℚ) * ((r + 2).factorial : ℚ) *
          ∑ q ∈ Finset.range (r + 2),
            (-1 : ℚ) ^ q / ((q : ℚ) + 1) *
              (Nat.stirlingSecond (r + q + 1) q : ℚ) /
                (((r + 1 - q).factorial : ℚ) * ((r + q + 1).factorial : ℚ))) : ℝ) := by
    exact_mod_cast Combinatorics.bernoulli_succ_eq_factorial_mul_sum_stirlingSecond r
  push_cast at hq
  rw [hq]
  have hrf : ((r + 1).factorial : ℝ) ≠ 0 := nat_factorial_cast_ne_zero (r + 1)
  field_simp [hrf]

private lemma choose_mul_bernoulli_succ_eq_stirling (j r : ℕ) :
    (j.factorial : ℝ) *
        (((j + r).choose j : ℝ) *
          ((-1 : ℝ) ^ (r + 1) * (bernoulli (r + 1) : ℝ) / ((r + 1).factorial : ℝ))) =
      (-1 : ℝ) ^ (r + 1) * ((r : ℝ) + 1) * ((r : ℝ) + 2) * ((r + j).factorial : ℝ) *
        ∑ q ∈ Finset.range (r + 2),
          (-1 : ℝ) ^ q / ((q : ℝ) + 1) *
            (Nat.stirlingSecond (r + q + 1) q : ℝ) /
              (((r + 1 - q).factorial : ℝ) * ((r + q + 1).factorial : ℝ)) := by
  have hch := nat_choose_mul_factorial_real (Nat.le_add_right j r)
  rw [Nat.add_sub_cancel_left] at hch
  have hfac2 : ((r + 2).factorial : ℝ) = ((r : ℝ) + 2) * ((r : ℝ) + 1) * (r.factorial : ℝ) := by
    rw [Nat.factorial_succ (r + 1), Nat.factorial_succ r]
    push_cast
    ring
  have hrf : (r.factorial : ℝ) ≠ 0 := nat_factorial_cast_ne_zero r
  have hB :
      (-1 : ℝ) ^ (r + 1) * (bernoulli (r + 1) : ℝ) / ((r + 1).factorial : ℝ) =
        (-1 : ℝ) ^ (r + 1) * ((bernoulli (r + 1) : ℝ) / ((r + 1).factorial : ℝ)) := by
    ring
  rw [hB, bernoulli_succ_div_factorial_real r, hfac2]
  rw [show (j.factorial : ℝ) * (((j + r).choose j : ℝ) *
        ((-1 : ℝ) ^ (r + 1) * (((r : ℝ) + 2) * ((r : ℝ) + 1) * (r.factorial : ℝ) *
          ∑ q ∈ Finset.range (r + 2),
            (-1 : ℝ) ^ q / ((q : ℝ) + 1) *
              (Nat.stirlingSecond (r + q + 1) q : ℝ) /
                (((r + 1 - q).factorial : ℝ) * ((r + q + 1).factorial : ℝ))))) =
      (((j + r).choose j : ℝ) * (j.factorial : ℝ) * (r.factorial : ℝ)) *
        ((-1 : ℝ) ^ (r + 1) * ((r : ℝ) + 1) * ((r : ℝ) + 2) *
          ∑ q ∈ Finset.range (r + 2),
            (-1 : ℝ) ^ q / ((q : ℝ) + 1) *
              (Nat.stirlingSecond (r + q + 1) q : ℝ) /
                (((r + 1 - q).factorial : ℝ) * ((r + q + 1).factorial : ℝ))) by ring]
  rw [hch, add_comm j r]
  ring

end BernoulliStirlingHelpers

section GammaCoeffSection

/-- Closed-form Bernoulli--Stirling formula for $\gamma(j, k) / j!$ ($j \ge 1$, $k \ge 0$),
correcting the extraneous $1 / k!$ on the left-hand side of the printed equation. -/
theorem gammaCoeff_div_factorial_eq_bernoulli {j : ℕ} (hj : 1 ≤ j) (k : ℕ) :
    gammaCoeff j k / (j.factorial : ℝ) =
      ∑ r ∈ Finset.range (k + 1),
        ((j + r).choose j : ℝ) *
          ((-1 : ℝ) ^ (r + 1) * (bernoulli (r + 1) : ℝ) / ((r + 1).factorial : ℝ)) *
          (∑ m ∈ Finset.range (k - r + 1),
            (-1 : ℝ) ^ m * ((j : ℝ) ^ (k - r - m) / ((k - r - m).factorial : ℝ)) *
              ∑ p ∈ Finset.range (m + 1),
                (-1 : ℝ) ^ p * (((j + 1).descFactorial p : ℝ) / ((m + p).factorial : ℝ)) *
                  ∑ q ∈ Finset.range (p + 1),
                    (-1 : ℝ) ^ q * (((m + p).choose (p - q) : ℝ) *
                      (Nat.stirlingSecond (m + q) q : ℝ))) := by
  let u : ℝ → ℝ := fun t ↦ F1 t ^ (j + 1) * Real.exp ((j : ℝ) * t)
  have hF1pow : ContDiff ℝ ∞ (fun t : ℝ ↦ F1 t ^ (j + 1)) := contDiff_F1.pow (j + 1)
  have hexp : ContDiff ℝ ∞ (fun t : ℝ ↦ Real.exp ((j : ℝ) * t)) :=
    Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)
  have hg_mul : g j = u * f j := by
    ext t
    simp only [Pi.mul_apply, g_def, u]
  have hderiv_g :
      iteratedDeriv k (g j) 0 =
        ((k.factorial : ℝ) * (j.factorial : ℝ)) *
          ∑ r ∈ Finset.range (k + 1),
            ((j + r).choose j : ℝ) *
              ((-1 : ℝ) ^ (r + 1) * (bernoulli (r + 1) : ℝ) / ((r + 1).factorial : ℝ)) *
              (∑ m ∈ Finset.range (k - r + 1),
                (-1 : ℝ) ^ m * ((j : ℝ) ^ (k - r - m) / ((k - r - m).factorial : ℝ)) *
                  ∑ p ∈ Finset.range (m + 1),
                    (-1 : ℝ) ^ p * (((j + 1).descFactorial p : ℝ) / ((m + p).factorial : ℝ)) *
                      ∑ q ∈ Finset.range (p + 1),
                        (-1 : ℝ) ^ q * (((m + p).choose (p - q) : ℝ) *
                          (Nat.stirlingSecond (m + q) q : ℝ))) := by
    rw [hg_mul, iteratedDeriv_mul ((hF1pow.mul hexp).contDiffAt.of_le (by simp))
      ((contDiff_f hj).contDiffAt.of_le (by simp))]
    rw [← Finset.sum_range_reflect _ (k + 1), Finset.mul_sum]
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    have hrle : r ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    have hsub : k + 1 - 1 - r = k - r := by omega
    have hsub2 : k - (k - r) = r := by omega
    rw [hsub, hsub2, Nat.choose_symm hrle]
    have hu_deriv :
        iteratedDeriv (k - r) u 0 =
          ((k - r).factorial : ℝ) *
            ∑ m ∈ Finset.range (k - r + 1),
              (-1 : ℝ) ^ m * ((j : ℝ) ^ (k - r - m) / ((k - r - m).factorial : ℝ)) *
                ∑ p ∈ Finset.range (m + 1),
                  (-1 : ℝ) ^ p * (((j + 1).descFactorial p : ℝ) / ((m + p).factorial : ℝ)) *
                    ∑ q ∈ Finset.range (p + 1),
                      (-1 : ℝ) ^ q * (((m + p).choose (p - q) : ℝ) *
                        (Nat.stirlingSecond (m + q) q : ℝ)) := by
      rw [show u = (fun t : ℝ ↦ F1 t ^ (j + 1)) * (fun t : ℝ ↦ Real.exp ((j : ℝ) * t)) from rfl,
        iteratedDeriv_mul (hF1pow.contDiffAt.of_le (by simp)) (hexp.contDiffAt.of_le (by simp)),
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      have hmle : m ≤ k - r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
      have hch_m := nat_choose_mul_factorial_real hmle
      have hexp_m : iteratedDeriv (k - r - m) (fun t : ℝ ↦ Real.exp ((j : ℝ) * t)) 0 =
          (j : ℝ) ^ (k - r - m) := by
        simp [iteratedDeriv_exp_const_mul]
      have hmf : (m.factorial : ℝ) ≠ 0 := nat_factorial_cast_ne_zero m
      have hkmf : ((k - r - m).factorial : ℝ) ≠ 0 := nat_factorial_cast_ne_zero (k - r - m)
      have hch_div : ((k - r).choose m : ℝ) * (m.factorial : ℝ) =
          ((k - r).factorial : ℝ) / ((k - r - m).factorial : ℝ) := by
        field_simp [hkmf]
        linarith [hch_m]
      rw [iteratedDeriv_F1_pow_zero, hexp_m]
      calc ((k - r).choose m : ℝ) *
            ((-1 : ℝ) ^ m * (m.factorial : ℝ) *
              ∑ p ∈ Finset.range (m + 1),
                (-1 : ℝ) ^ p * ((j + 1).descFactorial p : ℝ) / ((m + p).factorial : ℝ) *
                  ∑ q ∈ Finset.range (p + 1),
                    (-1 : ℝ) ^ q *
                      (((m + p).choose (p - q) : ℝ) * (Nat.stirlingSecond (m + q) q : ℝ))) *
            (j : ℝ) ^ (k - r - m)
        _ = (-1 : ℝ) ^ m * (((k - r).choose m : ℝ) * (m.factorial : ℝ)) *
              (j : ℝ) ^ (k - r - m) *
              ∑ p ∈ Finset.range (m + 1),
                (-1 : ℝ) ^ p * (((j + 1).descFactorial p : ℝ) / ((m + p).factorial : ℝ)) *
                  ∑ q ∈ Finset.range (p + 1),
                    (-1 : ℝ) ^ q *
                      (((m + p).choose (p - q) : ℝ) * (Nat.stirlingSecond (m + q) q : ℝ)) := by
            simp_rw [mul_div_assoc]
            ring
        _ = ((k - r).factorial : ℝ) *
              ((-1 : ℝ) ^ m * ((j : ℝ) ^ (k - r - m) / ((k - r - m).factorial : ℝ)) *
                ∑ p ∈ Finset.range (m + 1),
                  (-1 : ℝ) ^ p * (((j + 1).descFactorial p : ℝ) / ((m + p).factorial : ℝ)) *
                    ∑ q ∈ Finset.range (p + 1),
                      (-1 : ℝ) ^ q *
                        (((m + p).choose (p - q) : ℝ) * (Nat.stirlingSecond (m + q) q : ℝ))) := by
            rw [hch_div]
            ring
    have hch_r := nat_choose_mul_factorial_real hrle
    have hch_jr := nat_choose_mul_factorial_real (Nat.le_add_right j r)
    rw [Nat.add_sub_cancel_left] at hch_jr
    have hrf : (r.factorial : ℝ) ≠ 0 := nat_factorial_cast_ne_zero r
    have hkrf : ((k - r).factorial : ℝ) ≠ 0 := nat_factorial_cast_ne_zero (k - r)
    have hfac_eq :
        (k.choose r : ℝ) * ((k - r).factorial : ℝ) * ((j + r).factorial : ℝ) =
          (k.factorial : ℝ) * (j.factorial : ℝ) * ((j + r).choose j : ℝ) := by
      calc (k.choose r : ℝ) * ((k - r).factorial : ℝ) * ((j + r).factorial : ℝ)
        _ = ((k.choose r : ℝ) * (r.factorial : ℝ) * ((k - r).factorial : ℝ)) *
              (((j + r).factorial : ℝ) / (r.factorial : ℝ)) := by
            field_simp [hrf]
        _ = (k.factorial : ℝ) * (((j + r).choose j : ℝ) * (j.factorial : ℝ)) := by
            rw [hch_r, ← hch_jr]
            field_simp [hrf]
        _ = (k.factorial : ℝ) * (j.factorial : ℝ) * ((j + r).choose j : ℝ) := by ring
    rw [hu_deriv, iteratedDeriv_f_zero_eq_bernoulli hj r]
    calc (k.choose r : ℝ) *
          (((k - r).factorial : ℝ) *
            ∑ m ∈ Finset.range (k - r + 1),
              (-1 : ℝ) ^ m * ((j : ℝ) ^ (k - r - m) / ((k - r - m).factorial : ℝ)) *
                ∑ p ∈ Finset.range (m + 1),
                  (-1 : ℝ) ^ p * (((j + 1).descFactorial p : ℝ) / ((m + p).factorial : ℝ)) *
                    ∑ q ∈ Finset.range (p + 1),
                      (-1 : ℝ) ^ q *
                        (((m + p).choose (p - q) : ℝ) * (Nat.stirlingSecond (m + q) q : ℝ))) *
          (((j + r).factorial : ℝ) *
            ((-1 : ℝ) ^ (r + 1) * (bernoulli (r + 1) : ℝ) / ((r + 1).factorial : ℝ)))
      _ = ((k.choose r : ℝ) * ((k - r).factorial : ℝ) * ((j + r).factorial : ℝ)) *
            ((-1 : ℝ) ^ (r + 1) * (bernoulli (r + 1) : ℝ) / ((r + 1).factorial : ℝ)) *
            ∑ m ∈ Finset.range (k - r + 1),
              (-1 : ℝ) ^ m * ((j : ℝ) ^ (k - r - m) / ((k - r - m).factorial : ℝ)) *
                ∑ p ∈ Finset.range (m + 1),
                  (-1 : ℝ) ^ p * (((j + 1).descFactorial p : ℝ) / ((m + p).factorial : ℝ)) *
                    ∑ q ∈ Finset.range (p + 1),
                      (-1 : ℝ) ^ q *
                        (((m + p).choose (p - q) : ℝ) * (Nat.stirlingSecond (m + q) q : ℝ)) := by
          ring
      _ = ((k.factorial : ℝ) * (j.factorial : ℝ)) *
            (((j + r).choose j : ℝ) *
              ((-1 : ℝ) ^ (r + 1) * (bernoulli (r + 1) : ℝ) / ((r + 1).factorial : ℝ)) *
              ∑ m ∈ Finset.range (k - r + 1),
                (-1 : ℝ) ^ m * ((j : ℝ) ^ (k - r - m) / ((k - r - m).factorial : ℝ)) *
                  ∑ p ∈ Finset.range (m + 1),
                    (-1 : ℝ) ^ p * (((j + 1).descFactorial p : ℝ) / ((m + p).factorial : ℝ)) *
                      ∑ q ∈ Finset.range (p + 1),
                        (-1 : ℝ) ^ q *
                          (((m + p).choose (p - q) : ℝ) * (Nat.stirlingSecond (m + q) q : ℝ))) := by
          rw [hfac_eq]
          ring
  have hkjf : (k.factorial : ℝ) * (j.factorial : ℝ) ≠ 0 :=
    mul_ne_zero (nat_factorial_cast_ne_zero k) (nat_factorial_cast_ne_zero j)
  rw [gammaCoeff_def, div_div, hderiv_g, mul_div_cancel_left₀ _ hkjf]

/-- Repaired closed-form Stirling formula for $\gamma(j, k)$ ($j \ge 1$, $k \ge 0$), removing the
extraneous $k!$ factor present in the printed source equation. -/
theorem gammaCoeff_eq_stirling {j : ℕ} (hj : 1 ≤ j) (k : ℕ) :
    gammaCoeff j k =
      ∑ r ∈ Finset.range (k + 1),
        (-1 : ℝ) ^ (r + 1) * ((r : ℝ) + 1) * ((r : ℝ) + 2) * ((r + j).factorial : ℝ) *
          (∑ q ∈ Finset.range (r + 2),
            (-1 : ℝ) ^ q / ((q : ℝ) + 1) *
              (Nat.stirlingSecond (r + q + 1) q : ℝ) /
                (((r + 1 - q).factorial : ℝ) * ((r + q + 1).factorial : ℝ))) *
          (∑ m ∈ Finset.range (k - r + 1),
            (-1 : ℝ) ^ m * ((j : ℝ) ^ (k - r - m) / ((k - r - m).factorial : ℝ)) *
              ∑ p ∈ Finset.range (m + 1),
                (-1 : ℝ) ^ p * (((j + 1).descFactorial p : ℝ) / ((m + p).factorial : ℝ)) *
                  ∑ q ∈ Finset.range (p + 1),
                    (-1 : ℝ) ^ q * (((m + p).choose (p - q) : ℝ) *
                      (Nat.stirlingSecond (m + q) q : ℝ))) := by
  have hjf : (j.factorial : ℝ) ≠ 0 := nat_factorial_cast_ne_zero j
  have hmul := congrArg (fun x : ℝ ↦ (j.factorial : ℝ) * x)
    (gammaCoeff_div_factorial_eq_bernoulli hj k)
  rw [mul_div_cancel₀ _ hjf, Finset.mul_sum] at hmul
  rw [hmul]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [← mul_assoc (j.factorial : ℝ), choose_mul_bernoulli_succ_eq_stirling j r]

/-- Closed-form Stirling expression for $g_j^{(k)}(0) = k!\, \gamma(j, k)$ ($j \ge 1$, $k \ge 0$),
corresponding to the intermediate identity proved in the source paper. -/
theorem iteratedDeriv_g_zero_eq_stirling {j : ℕ} (hj : 1 ≤ j) (k : ℕ) :
    iteratedDeriv k (g j) 0 =
      (k.factorial : ℝ) *
        ∑ r ∈ Finset.range (k + 1),
          (-1 : ℝ) ^ (r + 1) * ((r : ℝ) + 1) * ((r : ℝ) + 2) * ((r + j).factorial : ℝ) *
            (∑ q ∈ Finset.range (r + 2),
              (-1 : ℝ) ^ q / ((q : ℝ) + 1) *
                (Nat.stirlingSecond (r + q + 1) q : ℝ) /
                  (((r + 1 - q).factorial : ℝ) * ((r + q + 1).factorial : ℝ))) *
            (∑ m ∈ Finset.range (k - r + 1),
              (-1 : ℝ) ^ m * ((j : ℝ) ^ (k - r - m) / ((k - r - m).factorial : ℝ)) *
                ∑ p ∈ Finset.range (m + 1),
                  (-1 : ℝ) ^ p * (((j + 1).descFactorial p : ℝ) / ((m + p).factorial : ℝ)) *
                    ∑ q ∈ Finset.range (p + 1),
                      (-1 : ℝ) ^ q * (((m + p).choose (p - q) : ℝ) *
                        (Nat.stirlingSecond (m + q) q : ℝ))) := by
  have hkf : (k.factorial : ℝ) ≠ 0 := nat_factorial_cast_ne_zero k
  rw [← gammaCoeff_eq_stirling hj k, gammaCoeff_def, mul_div_cancel₀ _ hkf]

end GammaCoeffSection

section FrakGCoefficientsSection

/-- The closed-form coefficient $C(j, k)$ appearing in the Maclaurin series
$\mathfrak{g}_j(v) = (j + 1)! \sum_{k = 0}^{\infty} C(j, k) \frac{v^k}{k!}$. -/
noncomputable def C (j k : ℕ) : ℝ :=
  (k.factorial : ℝ) *
    ∑ r ∈ Finset.range (k + 1),
      (-1 : ℝ) ^ (r + 1) * ((r : ℝ) + 1) * ((r : ℝ) + 2) * ((r + j).factorial : ℝ) *
        ((Nat.stirlingSecond (k - r) (j + 1) : ℝ) / ((k - r).factorial : ℝ)) *
        ∑ q ∈ Finset.range (r + 2),
          (-1 : ℝ) ^ q / ((q : ℝ) + 1) *
            (Nat.stirlingSecond (r + q + 1) q : ℝ) /
              (((r + 1 - q).factorial : ℝ) * ((r + q + 1).factorial : ℝ))

/-- Definitional formula for `Papers.arxiv_2310_12697.C`. -/
theorem C_def (j k : ℕ) :
    C j k =
      (k.factorial : ℝ) *
        ∑ r ∈ Finset.range (k + 1),
          (-1 : ℝ) ^ (r + 1) * ((r : ℝ) + 1) * ((r : ℝ) + 2) * ((r + j).factorial : ℝ) *
            ((Nat.stirlingSecond (k - r) (j + 1) : ℝ) / ((k - r).factorial : ℝ)) *
            ∑ q ∈ Finset.range (r + 2),
              (-1 : ℝ) ^ q / ((q : ℝ) + 1) *
                (Nat.stirlingSecond (r + q + 1) q : ℝ) /
                  (((r + 1 - q).factorial : ℝ) * ((r + q + 1).factorial : ℝ)) :=
  rfl

/-- Vanishing of `Papers.arxiv_2310_12697.C` whenever $k \le j$. -/
theorem C_eq_zero_of_le {j k : ℕ} (hk : k ≤ j) : C j k = 0 := by
  rw [C_def]
  have hzero :
      ∑ r ∈ Finset.range (k + 1),
        (-1 : ℝ) ^ (r + 1) * ((r : ℝ) + 1) * ((r : ℝ) + 2) * ((r + j).factorial : ℝ) *
          ((Nat.stirlingSecond (k - r) (j + 1) : ℝ) / ((k - r).factorial : ℝ)) *
          ∑ q ∈ Finset.range (r + 2),
            (-1 : ℝ) ^ q / ((q : ℝ) + 1) *
              (Nat.stirlingSecond (r + q + 1) q : ℝ) /
                (((r + 1 - q).factorial : ℝ) * ((r + q + 1).factorial : ℝ)) = 0 := by
    refine Finset.sum_eq_zero fun r _ ↦ ?_
    have hlt : k - r < j + 1 := by omega
    simp [Nat.stirlingSecond_eq_zero_of_lt hlt]
  rw [hzero, mul_zero]

/-- At $k = 0$, `Papers.arxiv_2310_12697.C j 0 = 0`. -/
@[simp, grind =]
theorem C_zero (j : ℕ) : C j 0 = 0 :=
  C_eq_zero_of_le (Nat.zero_le j)

private lemma iteratedDeriv_frakG_zero_eq_bernoulli {j : ℕ} (hj : 1 ≤ j) (k : ℕ) :
    iteratedDeriv k (frakG j) 0 =
      ((j + 1).factorial : ℝ) * ((j.factorial : ℝ) * (k.factorial : ℝ)) *
        ∑ r ∈ Finset.range (k + 1),
          ((j + r).choose j : ℝ) *
            ((-1 : ℝ) ^ (r + 1) * (bernoulli (r + 1) : ℝ) / ((r + 1).factorial : ℝ)) *
            ((Nat.stirlingSecond (k - r) (j + 1) : ℝ) / ((k - r).factorial : ℝ)) := by
  have hfrak : frakG j = (fun t : ℝ ↦ (Real.exp t - 1) ^ (j + 1)) * f j := by
    ext t
    exact frakG_def j t
  have hexp_pow : ContDiff ℝ ∞ (fun t : ℝ ↦ (Real.exp t - 1) ^ (j + 1)) :=
    (Real.contDiff_exp.sub contDiff_const).pow (j + 1)
  rw [hfrak, iteratedDeriv_mul (hexp_pow.contDiffAt.of_le (by simp))
    ((contDiff_f hj).contDiffAt.of_le (by simp))]
  rw [← Finset.sum_range_reflect _ (k + 1), Finset.mul_sum]
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  have hrle : r ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
  have hsub : k + 1 - 1 - r = k - r := by omega
  have hsub2 : k - (k - r) = r := by omega
  rw [hsub, hsub2, Nat.choose_symm hrle, iteratedDeriv_exp_sub_one_pow_zero,
    iteratedDeriv_f_zero_eq_bernoulli hj r]
  have hch_r := nat_choose_mul_factorial_real hrle
  have hch_jr := nat_choose_mul_factorial_real (Nat.le_add_right j r)
  rw [Nat.add_sub_cancel_left] at hch_jr
  have hrf : (r.factorial : ℝ) ≠ 0 := nat_factorial_cast_ne_zero r
  have hkrf : ((k - r).factorial : ℝ) ≠ 0 := nat_factorial_cast_ne_zero (k - r)
  have hfac_eq :
      (k.choose r : ℝ) * ((j + r).factorial : ℝ) =
        (j.factorial : ℝ) * (k.factorial : ℝ) * ((j + r).choose j : ℝ) /
          ((k - r).factorial : ℝ) := by
    field_simp [hkrf]
    calc (k.choose r : ℝ) * ((j + r).factorial : ℝ) * ((k - r).factorial : ℝ)
      _ = ((k.choose r : ℝ) * (r.factorial : ℝ) * ((k - r).factorial : ℝ)) *
            (((j + r).factorial : ℝ) / (r.factorial : ℝ)) := by
          field_simp [hrf]
      _ = (k.factorial : ℝ) * (((j + r).choose j : ℝ) * (j.factorial : ℝ)) := by
          rw [hch_r, ← hch_jr]
          field_simp [hrf]
      _ = (j.factorial : ℝ) * (k.factorial : ℝ) * ((j + r).choose j : ℝ) := by ring
  calc (k.choose r : ℝ) *
        (((j + 1).factorial : ℝ) * (Nat.stirlingSecond (k - r) (j + 1) : ℝ)) *
        (((j + r).factorial : ℝ) *
          ((-1 : ℝ) ^ (r + 1) * (bernoulli (r + 1) : ℝ) / ((r + 1).factorial : ℝ)))
    _ = ((j + 1).factorial : ℝ) * ((k.choose r : ℝ) * ((j + r).factorial : ℝ)) *
          ((-1 : ℝ) ^ (r + 1) * (bernoulli (r + 1) : ℝ) / ((r + 1).factorial : ℝ)) *
          (Nat.stirlingSecond (k - r) (j + 1) : ℝ) := by ring
    _ = ((j + 1).factorial : ℝ) * ((j.factorial : ℝ) * (k.factorial : ℝ)) *
          (((j + r).choose j : ℝ) *
            ((-1 : ℝ) ^ (r + 1) * (bernoulli (r + 1) : ℝ) / ((r + 1).factorial : ℝ)) *
            ((Nat.stirlingSecond (k - r) (j + 1) : ℝ) / ((k - r).factorial : ℝ))) := by
        rw [hfac_eq]
        ring

/-- For $j \ge 1$ and $k \ge 0$, $\mathfrak{g}_j^{(k)}(0) = (j + 1)!\, C(j, k)$. -/
theorem iteratedDeriv_frakG_zero {j : ℕ} (hj : 1 ≤ j) (k : ℕ) :
    iteratedDeriv k (frakG j) 0 = ((j + 1).factorial : ℝ) * C j k := by
  rw [iteratedDeriv_frakG_zero_eq_bernoulli hj k, C_def, mul_assoc,
    show ((j.factorial : ℝ) * (k.factorial : ℝ)) *
        ∑ r ∈ Finset.range (k + 1),
          ((j + r).choose j : ℝ) *
            ((-1 : ℝ) ^ (r + 1) * (bernoulli (r + 1) : ℝ) / ((r + 1).factorial : ℝ)) *
            ((Nat.stirlingSecond (k - r) (j + 1) : ℝ) / ((k - r).factorial : ℝ)) =
      (k.factorial : ℝ) *
        ∑ r ∈ Finset.range (k + 1),
          (j.factorial : ℝ) *
            (((j + r).choose j : ℝ) *
              ((-1 : ℝ) ^ (r + 1) * (bernoulli (r + 1) : ℝ) / ((r + 1).factorial : ℝ))) *
            ((Nat.stirlingSecond (k - r) (j + 1) : ℝ) / ((k - r).factorial : ℝ)) by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ ↦ by ring]
  congr 2
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [choose_mul_bernoulli_succ_eq_stirling j r]
  ring

/-- Closed-form Bernoulli--Stirling formula for $C(j, k) / (j!\, k!)$ ($j \ge 1$, $k \ge 0$). -/
theorem C_div_factorial_eq_bernoulli {j : ℕ} (hj : 1 ≤ j) (k : ℕ) :
    C j k / ((j.factorial : ℝ) * (k.factorial : ℝ)) =
      ∑ r ∈ Finset.range (k + 1),
        ((j + r).choose j : ℝ) *
          ((-1 : ℝ) ^ (r + 1) * (bernoulli (r + 1) : ℝ) / ((r + 1).factorial : ℝ)) *
          ((Nat.stirlingSecond (k - r) (j + 1) : ℝ) / ((k - r).factorial : ℝ)) := by
  have h1 := iteratedDeriv_frakG_zero hj k
  have h2 := iteratedDeriv_frakG_zero_eq_bernoulli hj k
  rw [h1, mul_assoc] at h2
  have hC := mul_left_cancel₀ (nat_factorial_cast_ne_zero (j + 1)) h2
  have hjkf : (j.factorial : ℝ) * (k.factorial : ℝ) ≠ 0 :=
    mul_ne_zero (nat_factorial_cast_ne_zero j) (nat_factorial_cast_ne_zero k)
  rw [hC, mul_div_cancel_left₀ _ hjkf]

/-- Convergent Maclaurin series of $\mathfrak{g}_j(v)$ on $|v| < 2\pi$ for every $j \ge 1$:
$(j + 1)! \sum_{k = 0}^{\infty} C(j, k) \frac{v^k}{k!} = \mathfrak{g}_j(v)$. -/
theorem hasSum_frakG_stirling {j : ℕ} (hj : 1 ≤ j) {v : ℝ} (hv : |v| < 2 * Real.pi) :
    HasSum (fun k : ℕ ↦ ((j + 1).factorial : ℝ) * (C j k * (v ^ k / (k.factorial : ℝ))))
      (frakG j v) := by
  refine (hasSum_frakG_maclaurin hj hv).congr_fun fun k ↦ ?_
  rw [iteratedDeriv_frakG_zero hj k]
  ring

end FrakGCoefficientsSection

section SpecialValuesAndErrata

private lemma eval_gammaCoeff_div (j k : ℕ) (hj : 1 ≤ j) :
    gammaCoeff j k / (j.factorial : ℝ) =
      ∑ r ∈ Finset.range (k + 1),
        ((j + r).choose j : ℝ) *
          ((-1 : ℝ) ^ (r + 1) * (bernoulli (r + 1) : ℝ) / ((r + 1).factorial : ℝ)) *
          (∑ m ∈ Finset.range (k - r + 1),
            (-1 : ℝ) ^ m * ((j : ℝ) ^ (k - r - m) / ((k - r - m).factorial : ℝ)) *
              ∑ p ∈ Finset.range (m + 1),
                (-1 : ℝ) ^ p * (((j + 1).descFactorial p : ℝ) / ((m + p).factorial : ℝ)) *
                  ∑ q ∈ Finset.range (p + 1),
                    (-1 : ℝ) ^ q * (((m + p).choose (p - q) : ℝ) *
                      (Nat.stirlingSecond (m + q) q : ℝ))) :=
  gammaCoeff_div_factorial_eq_bernoulli hj k

/-- Special value $\gamma(1, 0) = \frac{1}{2}$ (matching Table 2). -/
theorem gammaCoeff_one_zero : gammaCoeff 1 0 = 1 / 2 := by
  have h := eval_gammaCoeff_div 1 0 (by decide)
  norm_num [Finset.sum_range_succ, Nat.stirlingSecond, Nat.choose, Nat.descFactorial,
    Nat.factorial, bernoulli_one] at h
  exact h

/-- Special value $\gamma(1, 1) = \frac{1}{6}$ (matching Table 2). -/
theorem gammaCoeff_one_one : gammaCoeff 1 1 = 1 / 6 := by
  have h := eval_gammaCoeff_div 1 1 (by decide)
  norm_num [Finset.sum_range_succ, Nat.stirlingSecond, Nat.choose, Nat.descFactorial,
    Nat.factorial, bernoulli_one, bernoulli_two] at h
  exact h

/-- Special value $\gamma(1, 2) = \frac{1}{24}$ (matching Table 2). -/
theorem gammaCoeff_one_two : gammaCoeff 1 2 = 1 / 24 := by
  have h := eval_gammaCoeff_div 1 2 (by decide)
  have hb3 : bernoulli 3 = 0 :=
    bernoulli_eq_zero_of_odd (by decide : Odd 3) (by decide : 1 < 3)
  norm_num [Finset.sum_range_succ, Nat.stirlingSecond, Nat.choose, Nat.descFactorial,
    Nat.factorial, bernoulli_one, bernoulli_two, hb3] at h
  exact h

/-- Special value $\gamma(2, 0) = 1$ (matching Table 2). -/
theorem gammaCoeff_two_zero : gammaCoeff 2 0 = 1 := by
  have h := eval_gammaCoeff_div 2 0 (by decide)
  norm_num [Finset.sum_range_succ, Nat.stirlingSecond, Nat.choose, Nat.descFactorial,
    Nat.factorial, bernoulli_one] at h
  linarith

/-- Special value $\gamma(2, 1) = 1$ (matching Table 2). -/
theorem gammaCoeff_two_one : gammaCoeff 2 1 = 1 := by
  have h := eval_gammaCoeff_div 2 1 (by decide)
  norm_num [Finset.sum_range_succ, Nat.stirlingSecond, Nat.choose, Nat.descFactorial,
    Nat.factorial, bernoulli_one, bernoulli_two] at h
  linarith

/-- Special value $C(1, 2) = \frac{1}{2}$ (matching Table 3). -/
theorem C_one_two : C 1 2 = 1 / 2 := by
  have h := C_div_factorial_eq_bernoulli (by decide : 1 ≤ 1) 2
  have hb3 : bernoulli 3 = 0 :=
    bernoulli_eq_zero_of_odd (by decide : Odd 3) (by decide : 1 < 3)
  norm_num [Finset.sum_range_succ, Nat.stirlingSecond, Nat.choose, Nat.factorial,
    bernoulli_one, bernoulli_two, hb3] at h
  linarith

/-- Special value $C(1, 3) = 2$ (matching Table 3). -/
theorem C_one_three : C 1 3 = 2 := by
  have h := C_div_factorial_eq_bernoulli (by decide : 1 ≤ 1) 3
  norm_num [Finset.sum_range_succ, Nat.stirlingSecond, Nat.choose, Nat.factorial,
    bernoulli_one, bernoulli_two] at h
  linarith

/-- Special value $C(2, 3) = 1$ (matching Table 3). -/
theorem C_two_three : C 2 3 = 1 := by
  have h := C_div_factorial_eq_bernoulli (by decide : 1 ≤ 2) 3
  norm_num [Finset.sum_range_succ, Nat.stirlingSecond, Nat.choose, Nat.factorial,
    bernoulli_one] at h
  linarith

/-- Counterexample at $j = 1, k = 2$ to the printed `k!`-scaled formula for $\gamma(j, k)$:
while $\gamma(1, 2) = \frac{1}{24}$, the printed right-hand side evaluates to
$2! \cdot \frac{1}{24} = \frac{1}{12} \ne \frac{1}{24}$. -/
theorem erratum_thm5_gammaCoeff_counterexample :
    gammaCoeff 1 2 = 1 / 24 ∧
      ((2 : ℕ).factorial : ℝ) *
        ∑ r ∈ Finset.range (2 + 1),
          (-1 : ℝ) ^ (r + 1) * ((r : ℝ) + 1) * ((r : ℝ) + 2) * ((r + 1).factorial : ℝ) *
            (∑ q ∈ Finset.range (r + 2),
              (-1 : ℝ) ^ q / ((q : ℝ) + 1) *
                (Nat.stirlingSecond (r + q + 1) q : ℝ) /
                  (((r + 1 - q).factorial : ℝ) * ((r + q + 1).factorial : ℝ))) *
            (∑ m ∈ Finset.range (2 - r + 1),
              (-1 : ℝ) ^ m * ((1 : ℝ) ^ (2 - r - m) / ((2 - r - m).factorial : ℝ)) *
                ∑ p ∈ Finset.range (m + 1),
                  (-1 : ℝ) ^ p * (((1 + 1).descFactorial p : ℝ) / ((m + p).factorial : ℝ)) *
                    ∑ q ∈ Finset.range (p + 1),
                      (-1 : ℝ) ^ q * (((m + p).choose (p - q) : ℝ) *
                        (Nat.stirlingSecond (m + q) q : ℝ))) = 1 / 12 ∧
      gammaCoeff 1 2 ≠
        ((2 : ℕ).factorial : ℝ) *
          ∑ r ∈ Finset.range (2 + 1),
            (-1 : ℝ) ^ (r + 1) * ((r : ℝ) + 1) * ((r : ℝ) + 2) * ((r + 1).factorial : ℝ) *
              (∑ q ∈ Finset.range (r + 2),
                (-1 : ℝ) ^ q / ((q : ℝ) + 1) *
                  (Nat.stirlingSecond (r + q + 1) q : ℝ) /
                    (((r + 1 - q).factorial : ℝ) * ((r + q + 1).factorial : ℝ))) *
              (∑ m ∈ Finset.range (2 - r + 1),
                (-1 : ℝ) ^ m * ((1 : ℝ) ^ (2 - r - m) / ((2 - r - m).factorial : ℝ)) *
                  ∑ p ∈ Finset.range (m + 1),
                    (-1 : ℝ) ^ p * (((1 + 1).descFactorial p : ℝ) / ((m + p).factorial : ℝ)) *
                      ∑ q ∈ Finset.range (p + 1),
                        (-1 : ℝ) ^ q * (((m + p).choose (p - q) : ℝ) *
                          (Nat.stirlingSecond (m + q) q : ℝ))) := by
  have hsum :
      (∑ r ∈ Finset.range (2 + 1),
          (-1 : ℝ) ^ (r + 1) * ((r : ℝ) + 1) * ((r : ℝ) + 2) * ((r + 1).factorial : ℝ) *
            (∑ q ∈ Finset.range (r + 2),
              (-1 : ℝ) ^ q / ((q : ℝ) + 1) *
                (Nat.stirlingSecond (r + q + 1) q : ℝ) /
                  (((r + 1 - q).factorial : ℝ) * ((r + q + 1).factorial : ℝ))) *
            (∑ m ∈ Finset.range (2 - r + 1),
              (-1 : ℝ) ^ m * ((1 : ℝ) ^ (2 - r - m) / ((2 - r - m).factorial : ℝ)) *
                ∑ p ∈ Finset.range (m + 1),
                  (-1 : ℝ) ^ p * (((1 + 1).descFactorial p : ℝ) / ((m + p).factorial : ℝ)) *
                    ∑ q ∈ Finset.range (p + 1),
                      (-1 : ℝ) ^ q * (((m + p).choose (p - q) : ℝ) *
                        (Nat.stirlingSecond (m + q) q : ℝ)))) = gammaCoeff 1 2 := by
    simpa using (gammaCoeff_eq_stirling (by decide : 1 ≤ 1) 2).symm
  have hrhs : ((2 : ℕ).factorial : ℝ) * gammaCoeff 1 2 = 1 / 12 := by
    rw [gammaCoeff_one_two]
    norm_num
  refine ⟨gammaCoeff_one_two, ?_, ?_⟩
  · rw [hsum, hrhs]
  · rw [hsum, hrhs, gammaCoeff_one_two]
    norm_num

/-- Counterexample at $j = 1, k = 2$ to the printed Bernoulli formula for
$\gamma(j, k) / (j!\, k!)$: while $\gamma(1, 2) / (1!\, 2!) = \frac{1}{48}$, the printed
right-hand side equals $\gamma(1, 2) / 1! = \frac{1}{24} \ne \frac{1}{48}$. -/
theorem erratum_thm9_gammaCoeff_counterexample :
    gammaCoeff 1 2 / (((1 : ℕ).factorial : ℝ) * ((2 : ℕ).factorial : ℝ)) = 1 / 48 ∧
      (∑ r ∈ Finset.range (2 + 1),
        ((1 + r).choose 1 : ℝ) *
          ((-1 : ℝ) ^ (r + 1) * (bernoulli (r + 1) : ℝ) / ((r + 1).factorial : ℝ)) *
          (∑ m ∈ Finset.range (2 - r + 1),
            (-1 : ℝ) ^ m * ((1 : ℝ) ^ (2 - r - m) / ((2 - r - m).factorial : ℝ)) *
              ∑ p ∈ Finset.range (m + 1),
                (-1 : ℝ) ^ p * (((1 + 1).descFactorial p : ℝ) / ((m + p).factorial : ℝ)) *
                  ∑ q ∈ Finset.range (p + 1),
                    (-1 : ℝ) ^ q * (((m + p).choose (p - q) : ℝ) *
                      (Nat.stirlingSecond (m + q) q : ℝ)))) = 1 / 24 ∧
      gammaCoeff 1 2 / (((1 : ℕ).factorial : ℝ) * ((2 : ℕ).factorial : ℝ)) ≠
        ∑ r ∈ Finset.range (2 + 1),
          ((1 + r).choose 1 : ℝ) *
            ((-1 : ℝ) ^ (r + 1) * (bernoulli (r + 1) : ℝ) / ((r + 1).factorial : ℝ)) *
            (∑ m ∈ Finset.range (2 - r + 1),
              (-1 : ℝ) ^ m * ((1 : ℝ) ^ (2 - r - m) / ((2 - r - m).factorial : ℝ)) *
                ∑ p ∈ Finset.range (m + 1),
                  (-1 : ℝ) ^ p * (((1 + 1).descFactorial p : ℝ) / ((m + p).factorial : ℝ)) *
                    ∑ q ∈ Finset.range (p + 1),
                      (-1 : ℝ) ^ q * (((m + p).choose (p - q) : ℝ) *
                        (Nat.stirlingSecond (m + q) q : ℝ))) := by
  have hlhs :
      gammaCoeff 1 2 / (((1 : ℕ).factorial : ℝ) * ((2 : ℕ).factorial : ℝ)) = 1 / 48 := by
    rw [gammaCoeff_one_two]
    norm_num
  have hsum :
      (∑ r ∈ Finset.range (2 + 1),
        ((1 + r).choose 1 : ℝ) *
          ((-1 : ℝ) ^ (r + 1) * (bernoulli (r + 1) : ℝ) / ((r + 1).factorial : ℝ)) *
          (∑ m ∈ Finset.range (2 - r + 1),
            (-1 : ℝ) ^ m * ((1 : ℝ) ^ (2 - r - m) / ((2 - r - m).factorial : ℝ)) *
              ∑ p ∈ Finset.range (m + 1),
                (-1 : ℝ) ^ p * (((1 + 1).descFactorial p : ℝ) / ((m + p).factorial : ℝ)) *
                  ∑ q ∈ Finset.range (p + 1),
                    (-1 : ℝ) ^ q * (((m + p).choose (p - q) : ℝ) *
                      (Nat.stirlingSecond (m + q) q : ℝ)))) =
        gammaCoeff 1 2 / ((1 : ℕ).factorial : ℝ) := by
    simpa using (gammaCoeff_div_factorial_eq_bernoulli (by decide : 1 ≤ 1) 2).symm
  have hrhs : gammaCoeff 1 2 / ((1 : ℕ).factorial : ℝ) = 1 / 24 := by
    rw [gammaCoeff_one_two]
    norm_num
  refine ⟨hlhs, ?_, ?_⟩
  · rw [hsum, hrhs]
  · rw [hlhs, hsum, hrhs]
    norm_num

end SpecialValuesAndErrata

end Papers.arxiv_2310_12697
