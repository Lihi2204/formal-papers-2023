module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Mohamed Amine Boutiche, Mohamed Mechacha, and
Mourad Rahmani, "Recurrences for values of the Hurwitz type poly-Bernoulli numbers and
polynomials", arXiv:2310.02762 (v1, 2023-10-04), https://arxiv.org/abs/2310.02762v1.
Original paper copyright (c) 2023 Mohamed Amine Boutiche, Mohamed Mechacha, and Mourad Rahmani,
licensed under Creative Commons Attribution 4.0 International (CC BY 4.0,
https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors or licensor is
implied. See README.md. -/

public import PaperLib.Combinatorics.Enumerative.WeightedStirling
public import PaperLib.Combinatorics.SimpleGraph.StanleyReciprocity
public import PaperLib.NumberTheory.LSeries.HurwitzLerchZeta

/-!
# The $m$-Stirling Numbers of the Second Kind

This module formalizes Section 3 of Boutiche, Mechacha, and Rahmani (`arXiv:2310.02762v1`),
developing the $m$-Stirling numbers of the second kind $\mathcal{R}_n^k(m)$, their rising
Pochhammer and exponential generating series representations, explicit connection formulas with
Carlitz's weighted Stirling numbers and classical Stirling numbers of both kinds, special values
and triangular recurrences, weighted $m$-Stirling numbers $\mathcal{R}_n^k(x; m)$, and the
graph-theoretic formula via Stanley's compatible-pair polynomial on $O_n + K_m$.

## Main declarations

- `Papers.arxiv_2310_02762.mStirlingSecond`, `Papers.arxiv_2310_02762.mStirlingSecond_def`,
  `Papers.arxiv_2310_02762.map_mStirlingSecond`,
  `Papers.arxiv_2310_02762.factorial_mul_choose_add_sub_one_eq_ascPochhammer`,
  `Papers.arxiv_2310_02762.mStirlingSecond_eq_sum_ascPochhammer`,
  `Papers.arxiv_2310_02762.mStirlingSecond_zero_right`:
  alternating generalized-binomial definition of $\mathcal{R}_n^k(m)$, rising-Pochhammer sum
  formula, and reduction to classical Stirling numbers of the second kind at $m = 0$.
- `Papers.arxiv_2310_02762.mStirlingSecondSeries_eq`,
  `Papers.arxiv_2310_02762.hasSum_mStirlingSecond_div_factorial`,
  `Papers.arxiv_2310_02762.hasSum_mStirlingSecond_zero_add_div_factorial`,
  `Papers.arxiv_2310_02762.mStirlingSecond_egf_from_k_discrepancy`,
  `Papers.arxiv_2310_02762.mStirlingSecond_egf_from_k_discrepancy_one`: formal and entire complex
  exponential
  generating series summed over $n \ge 0$, validity of the $n \ge k$ truncation at $m = 0$, and
  disproof of the $n \ge k$ lower summation bound at $m = 1, k = 1$.
- `Papers.arxiv_2310_02762.mStirlingSecond_eq_sum_weightedStirlingSecond`,
  `Papers.arxiv_2310_02762.mStirlingSecond_eq_sum_signedStirlingFirst_mul_stirlingSecond`,
  `Papers.arxiv_2310_02762.mStirlingSecondNat`,
  `Papers.arxiv_2310_02762.mStirlingSecond_eq_natCast`: explicit expansions in
  terms of Carlitz's weighted Stirling numbers and classical Stirling numbers, together with
  nonnegative integer valuation.
- `Papers.arxiv_2310_02762.mStirlingSecond_zero_zero_zero`,
  `Papers.arxiv_2310_02762.mStirlingSecond_zero_zero_of_one_le`,
  `Papers.arxiv_2310_02762.mStirlingSecond_zero_of_pos`,
  `Papers.arxiv_2310_02762.lahNumber_cast_eq_div_factorial_mul_choose`,
  `Papers.arxiv_2310_02762.mStirlingSecond_one_of_pos`,
  `Papers.arxiv_2310_02762.mStirlingSecond_one_right`,
  `Papers.arxiv_2310_02762.mStirlingSecond_add_self`,
  `Papers.arxiv_2310_02762.mStirlingSecond_eq_zero_of_gt`,
  `Papers.arxiv_2310_02762.mStirlingSecond_succ_left`,
  `Papers.arxiv_2310_02762.mStirlingSecond_zero_middle`,
  `Papers.arxiv_2310_02762.mStirlingSecond_zero_left`,
  `Papers.arxiv_2310_02762.mStirlingSecondNat_tables_sample`,
  `Papers.arxiv_2310_02762.mStirlingSecondNat_five_five_three_ne`: boundary evaluations,
  Lah-number initial
  values, triangular recurrence, sample table checks, and concrete table-entry disproof.
- `Papers.arxiv_2310_02762.weightedMStirlingSecond`,
  `Papers.arxiv_2310_02762.weightedMStirlingSecond_def`,
  `Papers.arxiv_2310_02762.map_weightedMStirlingSecond`,
  `Papers.arxiv_2310_02762.weightedMStirlingSecond_succ_left`,
  `Papers.arxiv_2310_02762.weightedMStirlingSecond_zero_var`,
  `Papers.arxiv_2310_02762.weightedMStirlingSecond_zero_m`,
  `Papers.arxiv_2310_02762.weightedMStirlingSecond_zero_var_ne_weightedStirlingSecond`: weighted
  $m$-Stirling
  numbers $\mathcal{R}_n^k(x; m)$, triangular recurrence, specializations at $x = 0$ and $m = 0$,
  and non-collapse to $\mathcal{S}_n^k(x)$ at $x = 0$ for $m \ge 1$.
- `Papers.arxiv_2310_02762.mStirlingSecond_eq_sum_stanleyCompatCount`: graph-theoretic
  representation via
  Stanley's compatible-pair counts on `(⊥ : SimpleGraph (Fin n)) ⊕g (⊤ : SimpleGraph (Fin m))`.

## Source correspondence

Source file: `main.tex` (Section 3, lines 305–711):

- Definition 3.1 (`\label{F1}`, lines 311–320) and Equation `(3.2)` (`\label{Amn}`, lines 322–336):
  `Papers.arxiv_2310_02762.mStirlingSecond`, `Papers.arxiv_2310_02762.mStirlingSecond_def`,
  `Papers.arxiv_2310_02762.map_mStirlingSecond`,
  `Papers.arxiv_2310_02762.factorial_mul_choose_add_sub_one_eq_ascPochhammer`,
  `Papers.arxiv_2310_02762.mStirlingSecond_eq_sum_ascPochhammer`,
  `Papers.arxiv_2310_02762.mStirlingSecond_zero_right`.
- Theorem 3.2 (`\label{F2}`, lines 339–383): `Papers.arxiv_2310_02762.mStirlingSecondSeries_eq`,
  `Papers.arxiv_2310_02762.hasSum_mStirlingSecond_div_factorial`,
  `Papers.arxiv_2310_02762.hasSum_mStirlingSecond_zero_add_div_factorial`,
  `Papers.arxiv_2310_02762.mStirlingSecond_egf_from_k_discrepancy`,
  `Papers.arxiv_2310_02762.mStirlingSecond_egf_from_k_discrepancy_one`.
- Theorem 3.3 (`\label{F3}`, lines 389–456):
  `Papers.arxiv_2310_02762.mStirlingSecond_eq_sum_weightedStirlingSecond`.
- Theorem 3.4 (`\label{EXX}`, lines 458–498):
  `Papers.arxiv_2310_02762.mStirlingSecond_eq_sum_signedStirlingFirst_mul_stirlingSecond`,
  `Papers.arxiv_2310_02762.mStirlingSecondNat`,
  `Papers.arxiv_2310_02762.mStirlingSecondNat_def`,
  `Papers.arxiv_2310_02762.mStirlingSecond_eq_natCast`.
- Remark 3.5 (lines 500–522): `Papers.arxiv_2310_02762.mStirlingSecond_zero_zero_zero`,
  `Papers.arxiv_2310_02762.mStirlingSecond_zero_zero_of_one_le`,
  `Papers.arxiv_2310_02762.mStirlingSecond_zero_of_pos`,
  `Papers.arxiv_2310_02762.lahNumber_cast_eq_div_factorial_mul_choose`,
  `Papers.arxiv_2310_02762.mStirlingSecond_one_of_pos`,
  `Papers.arxiv_2310_02762.mStirlingSecond_one_right`,
  `Papers.arxiv_2310_02762.mStirlingSecond_add_self`,
  `Papers.arxiv_2310_02762.mStirlingSecond_eq_zero_of_gt`.
- Theorem 3.6 (`\label{F5}`, lines 524–630): `Papers.arxiv_2310_02762.mStirlingSecond_succ_left`,
  `Papers.arxiv_2310_02762.mStirlingSecond_zero_middle`,
  `Papers.arxiv_2310_02762.mStirlingSecond_zero_left`,
  `Papers.arxiv_2310_02762.mStirlingSecondNat_tables_sample`,
  `Papers.arxiv_2310_02762.mStirlingSecondNat_five_five_three_ne`.
- Equation `(3.7)` (`\label{xstirling}`, lines 632–647):
  `Papers.arxiv_2310_02762.weightedMStirlingSecond`,
  `Papers.arxiv_2310_02762.weightedMStirlingSecond_def`,
  `Papers.arxiv_2310_02762.map_weightedMStirlingSecond`,
  `Papers.arxiv_2310_02762.weightedMStirlingSecond_succ_left`,
  `Papers.arxiv_2310_02762.weightedMStirlingSecond_zero_var`,
  `Papers.arxiv_2310_02762.weightedMStirlingSecond_zero_m`,
  `Papers.arxiv_2310_02762.weightedMStirlingSecond_zero_var_ne_weightedStirlingSecond`.
- Remark 3.7 (lines 650–680): realized by
  `SimpleGraph.stanleyCompatCount_eq_neg_one_pow_mul_eval_chromaticPoly`,
  `SimpleGraph.stanleyCompatCount_of_unique`, `SimpleGraph.stanleyCompatCount_sum`, and
  `SimpleGraph.stanleyCompatCount_eq_deleteEdges_add_contractEdge`.
- Theorem 3.8 (lines 682–711):
  `Papers.arxiv_2310_02762.mStirlingSecond_eq_sum_stanleyCompatCount`.

## Formalization Notes

1. **Lower summation index in Equation `(3.3)`**: Equation `(3.3)` writes the
   right-hand side as $\sum_{n \ge k} \mathcal{R}_n^k(m) z^n / n!$, whereas the proof on line 358
   expands $\sum_{n \ge 0} j^n z^n / n! = e^{jz}$. Because $\mathcal{R}_n^k(m)$ vanishes only for
   $k > n + m$ rather than $k > n$ when $m \ge 1$ (for instance $\mathcal{R}_0^1(1) = 1$), the
   generating identity holds when summed over $n \ge 0$
   (`Papers.arxiv_2310_02762.mStirlingSecondSeries_eq` and
   `Papers.arxiv_2310_02762.hasSum_mStirlingSecond_div_factorial`, as already written in the paper
   on line 416).
   At $m = 1, k = 1$, the $n \ge 1$ sum equals $e^z - 1$ whereas the differential-operator
   left-hand side equals $e^z$ (`Papers.arxiv_2310_02762.mStirlingSecond_egf_from_k_discrepancy`).
   When $m = 0$,
   the $n \ge k$ sum holds
   (`Papers.arxiv_2310_02762.hasSum_mStirlingSecond_zero_add_div_factorial`).
2. **Table 3 entry at $(n, k) = (5, 5)$ (line 618)**: Table 3 prints `1550` at $(n, k) = (5, 5)$
   for $m = 3$, whereas $\mathcal{R}_5^5(3) = \mathcal{R}_4^4(3) + 5 \mathcal{R}_4^5(3) =
   565 + 5 \cdot 187 = 1500$ (consistent with Table 3's next row entry
   $\mathcal{R}_6^5(3) = 2881 + 5 \cdot 1500 = 10381$); verified in
   `Papers.arxiv_2310_02762.mStirlingSecondNat_tables_sample` and disproved against `1550` in
   `Papers.arxiv_2310_02762.mStirlingSecondNat_five_five_three_ne`.
3. **Specialization note after Equation `(3.7)` (line 646)**: Line 646 states that setting $x = 0$
   in `(3.7)` yields `(1.2)` ($\mathcal{S}_n^k(x)$). In fact, setting $x = 0$ in
   $\mathcal{R}_n^k(x; m)$ yields $\mathcal{R}_n^k(m)$
   (`Papers.arxiv_2310_02762.weightedMStirlingSecond_zero_var`, witnessed not to equal
   $\mathcal{S}_n^k(x)$ at
   $n = 0, k = 1, m = 2, x = 0$ by
   `Papers.arxiv_2310_02762.weightedMStirlingSecond_zero_var_ne_weightedStirlingSecond`), while
   setting $m = 0$
   yields Carlitz's weighted Stirling numbers $\mathcal{S}_n^k(x)$
   (`Papers.arxiv_2310_02762.weightedMStirlingSecond_zero_m`).
-/

@[expose] public section

open Finset Polynomial
open scoped PowerSeries SimpleGraph

namespace Papers.arxiv_2310_02762

private lemma weightedStirlingSecond_eq_alternating_sum_local {K : Type*} [Field K] [CharZero K]
    (n i : ℕ) (x : K) :
    weightedStirlingSecond n i x = (1 / (i.factorial : K)) *
      ∑ j ∈ Finset.range (i + 1), (-1 : K) ^ (i - j) * (i.choose j : K) * (x + (j : K)) ^ n := by
  rw [← factorial_mul_weightedStirlingSecond_eq_alternating_sum, ← mul_assoc,
    one_div_mul_cancel (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i)), one_mul]

/-! ### Definition and rising-Pochhammer representation -/

/-- The $m$-Stirling number of the second kind
$\mathcal{R}_n^k(m) = \frac{m!}{k!} \sum_{j=0}^{k} (-1)^{k - j} \binom{k}{j}
\binom{j + m - 1}{m} j^n \in K$ over a characteristic-zero field `K`. -/
noncomputable def mStirlingSecond {K : Type*} [Field K] [CharZero K] (n k m : ℕ) : K :=
  ((m.factorial : K) / (k.factorial : K)) *
    ∑ j ∈ Finset.range (k + 1),
      (-1 : K) ^ (k - j) * (k.choose j : K) * Ring.choose ((j : K) + (m : K) - 1) m * (j : K) ^ n

/-- Definitional unfolding of `Papers.arxiv_2310_02762.mStirlingSecond`. -/
theorem mStirlingSecond_def {K : Type*} [Field K] [CharZero K] (n k m : ℕ) :
    mStirlingSecond (K := K) n k m =
      ((m.factorial : K) / (k.factorial : K)) *
        ∑ j ∈ Finset.range (k + 1),
          (-1 : K) ^ (k - j) * (k.choose j : K) *
            Ring.choose ((j : K) + (m : K) - 1) m * (j : K) ^ n :=
  rfl

/-- Field homomorphisms between characteristic-zero fields preserve
`Papers.arxiv_2310_02762.mStirlingSecond`. -/
theorem map_mStirlingSecond {K L : Type*} [Field K] [CharZero K] [Field L]
    [CharZero L] (f : K →+* L) (n k m : ℕ) :
    f (mStirlingSecond n k m) = mStirlingSecond n k m := by
  simp only [mStirlingSecond_def, map_mul, map_div₀, map_natCast, map_sum, map_pow, map_neg,
    map_one, Ring.map_choose, map_sub, map_add]

private lemma eval_descPochhammer_eq_ascPochhammer {R : Type*} [CommRing R] (x : R) (m : ℕ) :
    (descPochhammer R m).eval x = (ascPochhammer R m).eval (x - (m : R) + 1) := by
  have hsmeval : (descPochhammer ℤ m).smeval x = (descPochhammer R m).eval x := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [descPochhammer_succ_right, descPochhammer_succ_right, Polynomial.smeval_mul,
        Polynomial.eval_mul, ih, Polynomial.smeval_sub, Polynomial.smeval_X,
        Polynomial.smeval_natCast]
      simp
  rw [← hsmeval, Polynomial.descPochhammer_smeval_eq_ascPochhammer,
    Polynomial.ascPochhammer_smeval_eq_eval]

section BasicProperties

variable {K : Type*} [Field K] [CharZero K]

/-- Rising-Pochhammer identity $m! \binom{x + m - 1}{m} = (x)_m$ over a characteristic-zero field
`K`. -/
theorem factorial_mul_choose_add_sub_one_eq_ascPochhammer (x : K) (m : ℕ) :
    (m.factorial : K) * Ring.choose (x + (m : K) - 1) m = (ascPochhammer K m).eval x := by
  rw [← Ring.multichoose_eq, ← nsmul_eq_mul, Ring.factorial_nsmul_multichoose_eq_ascPochhammer,
    Polynomial.ascPochhammer_smeval_eq_eval]

/-- Rising-Pochhammer alternating-sum representation
$\mathcal{R}_n^k(m) = \frac{1}{k!} \sum_{j=0}^{k} (-1)^{k - j} \binom{k}{j} j^n (j)_m$ over a
characteristic-zero field `K`. -/
theorem mStirlingSecond_eq_sum_ascPochhammer (n k m : ℕ) :
    mStirlingSecond (K := K) n k m =
      (1 / (k.factorial : K)) *
        ∑ j ∈ Finset.range (k + 1),
          (-1 : K) ^ (k - j) * (k.choose j : K) * (j : K) ^ n *
            (ascPochhammer K m).eval (j : K) := by
  rw [mStirlingSecond_def, show ((m.factorial : K) / (k.factorial : K)) =
      (1 / (k.factorial : K)) * (m.factorial : K) by ring, mul_assoc, Finset.mul_sum]
  refine congrArg ((1 / (k.factorial : K)) * ·) (Finset.sum_congr rfl fun j _ ↦ ?_)
  have hpoch := factorial_mul_choose_add_sub_one_eq_ascPochhammer (j : K) m
  calc
    (m.factorial : K) *
        ((-1 : K) ^ (k - j) * (k.choose j : K) * Ring.choose ((j : K) + (m : K) - 1) m *
          (j : K) ^ n)
        = (-1 : K) ^ (k - j) * (k.choose j : K) * (j : K) ^ n *
            ((m.factorial : K) * Ring.choose ((j : K) + (m : K) - 1) m) := by ring
    _ = (-1 : K) ^ (k - j) * (k.choose j : K) * (j : K) ^ n *
          (ascPochhammer K m).eval (j : K) := by rw [hpoch]

/-- At $m = 0$, the $m$-Stirling numbers of the second kind reduce to the classical Stirling numbers
of the second kind $S(n, k)$. -/
@[simp, grind =]
theorem mStirlingSecond_zero_right (n k : ℕ) :
    mStirlingSecond (K := K) n k 0 = (Nat.stirlingSecond n k : K) := by
  rw [mStirlingSecond_eq_sum_ascPochhammer, ← weightedStirlingSecond_zero_eval (R := K),
    weightedStirlingSecond_eq_alternating_sum_local]
  simp

/-! ### Exponential generating functions and lower-index sharpness -/

private lemma derivative_rescale_exp_field (a : K) :
    d⁄dX (PowerSeries.rescale a (PowerSeries.exp K)) =
      a • PowerSeries.rescale a (PowerSeries.exp K) := by
  ext n
  have hexp : PowerSeries.coeff (n + 1) (PowerSeries.exp K) * ((n : K) + 1) =
      PowerSeries.coeff n (PowerSeries.exp K) := by
    rw [← PowerSeries.coeff_derivative, PowerSeries.derivative_exp K]
  rw [PowerSeries.coeff_derivative, PowerSeries.coeff_smul, PowerSeries.coeff_rescale,
    PowerSeries.coeff_rescale, pow_succ', smul_eq_mul]
  calc
    a * a ^ n * PowerSeries.coeff (n + 1) (PowerSeries.exp K) * ((n : K) + 1)
        = a * a ^ n * (PowerSeries.coeff (n + 1) (PowerSeries.exp K) * ((n : K) + 1)) := by ring
    _ = a * (a ^ n * PowerSeries.coeff n (PowerSeries.exp K)) := by rw [hexp]; ring

private lemma iterate_expNegMulDerivOp_rescale_exp (m : ℕ) (a : K) :
    (PowerSeries.expNegMulDerivOp K)^[m] (PowerSeries.rescale a (PowerSeries.exp K)) =
      ((descPochhammer K m).eval a) •
        PowerSeries.rescale (a - (m : K)) (PowerSeries.exp K) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply', ih, map_smul, PowerSeries.expNegMulDerivOp_apply,
      derivative_rescale_exp_field]
    have hexp : PowerSeries.rescale (-1 : K) (PowerSeries.exp K) *
        PowerSeries.rescale (a - (m : K)) (PowerSeries.exp K) =
          PowerSeries.rescale (a - ((m + 1 : ℕ) : K)) (PowerSeries.exp K) := by
      rw [PowerSeries.exp_mul_exp_eq_exp_add]
      congr 2
      push_cast
      ring
    rw [mul_smul_comm, hexp, smul_smul, descPochhammer_succ_right, Polynomial.eval_mul,
      Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast]

/-- Formal exponential generating series identity
$e^X \left(e^{-X} \frac{d}{dX}\right)^m \left(\frac{1}{k!} e^{(m - 1) X} (e^X - 1)^k\right) =
\sum_{n=0}^{\infty} \mathcal{R}_n^k(m) \frac{X^n}{n!}$ in $K\llbracket X \rrbracket$ over any
characteristic-zero field `K`. -/
theorem mStirlingSecondSeries_eq (k m : ℕ) :
    PowerSeries.exp K *
        ((PowerSeries.expNegMulDerivOp K)^[m]
          ((1 / (k.factorial : K)) •
            (PowerSeries.rescale ((m : K) - 1) (PowerSeries.exp K) *
              (PowerSeries.exp K - 1) ^ k))) =
      PowerSeries.mk fun n ↦ mStirlingSecond (K := K) n k m / (n.factorial : K) := by
  have hiter_linear : ∀ (r : ℕ),
      ∃ L : K⟦X⟧ →ₗ[K] K⟦X⟧, ⇑L = (PowerSeries.expNegMulDerivOp K)^[r] := fun r ↦
    ⟨(PowerSeries.expNegMulDerivOp K) ^ r,
      funext (pow_apply_eq_iterate (PowerSeries.expNegMulDerivOp K) r)⟩
  obtain ⟨L, hL⟩ := hiter_linear m
  have hexpand : PowerSeries.rescale ((m : K) - 1) (PowerSeries.exp K) *
        (PowerSeries.exp K - 1) ^ k =
      ∑ j ∈ Finset.range (k + 1),
        ((-1 : K) ^ (k - j) * (k.choose j : K)) •
          PowerSeries.rescale ((j : K) + (m : K) - 1) (PowerSeries.exp K) := by
    have hj_pow :
        ∀ j : ℕ, (PowerSeries.exp K) ^ j = PowerSeries.rescale (j : K) (PowerSeries.exp K) := by
      intro j
      induction j with
      | zero => simp
      | succ j ihj =>
        have h1 := PowerSeries.exp_mul_exp_eq_exp_add (j : K) (1 : K)
        rw [PowerSeries.rescale_one, RingHom.id_apply] at h1
        rw [pow_succ, ihj, h1, Nat.cast_add, Nat.cast_one]
    rw [sub_eq_add_neg (PowerSeries.exp K) 1, add_pow, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hj_pow j, Algebra.smul_def, map_mul, map_pow, map_neg, map_one, map_natCast]
    calc
      PowerSeries.rescale ((m : K) - 1) (PowerSeries.exp K) *
          (PowerSeries.rescale (j : K) (PowerSeries.exp K) *
            (-1 : K⟦X⟧) ^ (k - j) * (k.choose j : K⟦X⟧))
          = ((-1 : K⟦X⟧) ^ (k - j) * (k.choose j : K⟦X⟧)) *
              (PowerSeries.rescale ((m : K) - 1) (PowerSeries.exp K) *
                PowerSeries.rescale (j : K) (PowerSeries.exp K)) := by ring
      _ = ((-1 : K⟦X⟧) ^ (k - j) * (k.choose j : K⟦X⟧)) *
            PowerSeries.rescale ((j : K) + (m : K) - 1) (PowerSeries.exp K) := by
          rw [PowerSeries.exp_mul_exp_eq_exp_add]
          congr 3
          ring
  rw [← hL, map_smul, hexpand, map_sum]
  simp_rw [map_smul, hL, iterate_expNegMulDerivOp_rescale_exp, smul_smul]
  rw [mul_smul_comm, Finset.mul_sum]
  ext n
  rw [PowerSeries.coeff_mk, PowerSeries.coeff_smul, map_sum, smul_eq_mul,
    mStirlingSecond_eq_sum_ascPochhammer, mul_div_assoc, Finset.sum_div]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hexp_j : PowerSeries.exp K *
      PowerSeries.rescale (((j : K) + (m : K) - 1) - (m : K)) (PowerSeries.exp K) =
        PowerSeries.rescale (j : K) (PowerSeries.exp K) := by
    have h1 := PowerSeries.exp_mul_exp_eq_exp_add (1 : K) (((j : K) + (m : K) - 1) - (m : K))
    rw [PowerSeries.rescale_one, RingHom.id_apply] at h1
    rw [h1]
    congr 2
    ring
  have hpoch : (descPochhammer K m).eval ((j : K) + (m : K) - 1) =
      (ascPochhammer K m).eval (j : K) := by
    rw [eval_descPochhammer_eq_ascPochhammer]
    congr 1
    ring
  rw [mul_smul_comm, hexp_j, hpoch, PowerSeries.coeff_smul, PowerSeries.coeff_rescale,
    PowerSeries.coeff_exp, smul_eq_mul, eq_ratCast, Rat.cast_div, Rat.cast_one, Rat.cast_natCast,
    one_div, div_eq_mul_inv]
  ring

end BasicProperties

section ComplexGenerating

private lemma exp_neg_mul_deriv_sum_exp (s : Finset ℕ) (c a : ℕ → ℂ) :
    (fun w : ℂ ↦ Complex.exp (-w) * deriv (fun u : ℂ ↦ ∑ j ∈ s, c j * Complex.exp (a j * u)) w) =
      fun w : ℂ ↦ ∑ j ∈ s, (c j * a j) * Complex.exp ((a j - 1) * w) := by
  ext w
  have hdiff : ∀ j ∈ s, DifferentiableAt ℂ (fun u : ℂ ↦ c j * Complex.exp (a j * u)) w :=
    fun j _ ↦ (differentiableAt_const (c j)).mul
      (Complex.differentiableAt_exp.comp w ((differentiableAt_const (a j)).mul differentiableAt_id))
  have hd : deriv (fun u : ℂ ↦ ∑ j ∈ s, c j * Complex.exp (a j * u)) w =
      ∑ j ∈ s, deriv (fun u : ℂ ↦ c j * Complex.exp (a j * u)) w := by
    simpa only [Finset.sum_fn] using deriv_sum hdiff
  rw [hd, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hdj : deriv (fun u : ℂ ↦ c j * Complex.exp (a j * u)) w =
      c j * (Complex.exp (a j * w) * (a j * 1)) :=
    (((hasDerivAt_id w).const_mul (a j)).cexp.const_mul (c j)).deriv
  rw [hdj, mul_one]
  calc
    Complex.exp (-w) * (c j * (Complex.exp (a j * w) * a j))
        = (c j * a j) * (Complex.exp (-w) * Complex.exp (a j * w)) := by ring
    _ = (c j * a j) * Complex.exp ((a j - 1) * w) := by
        rw [← Complex.exp_add]
        congr 2
        ring

private lemma iterate_exp_neg_mul_deriv_sum_exp (m : ℕ) (s : Finset ℕ) (c a : ℕ → ℂ) :
    ((fun f w ↦ Complex.exp (-w) * deriv f w)^[m])
        (fun w : ℂ ↦ ∑ j ∈ s, c j * Complex.exp (a j * w)) =
      fun w : ℂ ↦
        ∑ j ∈ s, (c j * (descPochhammer ℂ m).eval (a j)) * Complex.exp ((a j - (m : ℂ)) * w) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply', ih, exp_neg_mul_deriv_sum_exp]
    ext w
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [descPochhammer_succ_right, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_natCast]
    congr 1
    · ring
    · congr 1
      push_cast
      ring

private lemma exp_mul_iterate_exp_neg_mul_deriv_eq_sum (k m : ℕ) (z : ℂ) :
    Complex.exp z *
        (((fun f w ↦ Complex.exp (-w) * deriv f w)^[m])
          (fun w ↦
            (1 / (k.factorial : ℂ)) * Complex.exp (((m : ℂ) - 1) * w) *
              (Complex.exp w - 1) ^ k)
          z) =
      (1 / (k.factorial : ℂ)) *
        ∑ j ∈ Finset.range (k + 1),
          (-1 : ℂ) ^ (k - j) * (k.choose j : ℂ) * (ascPochhammer ℂ m).eval (j : ℂ) *
            Complex.exp ((j : ℂ) * z) := by
  have hfun :
      (fun w : ℂ ↦
        (1 / (k.factorial : ℂ)) * Complex.exp (((m : ℂ) - 1) * w) * (Complex.exp w - 1) ^ k) =
      fun w : ℂ ↦
        ∑ j ∈ Finset.range (k + 1),
          ((1 / (k.factorial : ℂ)) * (-1 : ℂ) ^ (k - j) * (k.choose j : ℂ)) *
            Complex.exp (((j : ℂ) + (m : ℂ) - 1) * w) := by
    ext w
    rw [mul_assoc, sub_eq_add_neg (Complex.exp w) 1, add_pow, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Complex.exp_nat_mul]
    calc
      (1 / (k.factorial : ℂ)) *
          (Complex.exp (((m : ℂ) - 1) * w) *
            (Complex.exp ((j : ℂ) * w) * (-1 : ℂ) ^ (k - j) * (k.choose j : ℂ)))
          = ((1 / (k.factorial : ℂ)) * (-1 : ℂ) ^ (k - j) * (k.choose j : ℂ)) *
              (Complex.exp (((m : ℂ) - 1) * w) * Complex.exp ((j : ℂ) * w)) := by ring
      _ = ((1 / (k.factorial : ℂ)) * (-1 : ℂ) ^ (k - j) * (k.choose j : ℂ)) *
            Complex.exp (((j : ℂ) + (m : ℂ) - 1) * w) := by
          rw [← Complex.exp_add]
          congr 2
          ring
  rw [hfun, iterate_exp_neg_mul_deriv_sum_exp, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hpoch : (descPochhammer ℂ m).eval ((j : ℂ) + (m : ℂ) - 1) =
      (ascPochhammer ℂ m).eval (j : ℂ) := by
    rw [eval_descPochhammer_eq_ascPochhammer]
    congr 1
    ring
  have hexp : Complex.exp z * Complex.exp ((((j : ℂ) + (m : ℂ) - 1) - (m : ℂ)) * z) =
      Complex.exp ((j : ℂ) * z) := by
    rw [← Complex.exp_add]
    congr 1
    ring
  rw [hpoch]
  calc
    Complex.exp z *
        (((1 / (k.factorial : ℂ)) * (-1 : ℂ) ^ (k - j) * (k.choose j : ℂ) *
            (ascPochhammer ℂ m).eval (j : ℂ)) *
          Complex.exp ((((j : ℂ) + (m : ℂ) - 1) - (m : ℂ)) * z))
        = (1 / (k.factorial : ℂ)) *
            ((-1 : ℂ) ^ (k - j) * (k.choose j : ℂ) * (ascPochhammer ℂ m).eval (j : ℂ) *
              (Complex.exp z * Complex.exp ((((j : ℂ) + (m : ℂ) - 1) - (m : ℂ)) * z))) := by ring
    _ = (1 / (k.factorial : ℂ)) *
          ((-1 : ℂ) ^ (k - j) * (k.choose j : ℂ) * (ascPochhammer ℂ m).eval (j : ℂ) *
            Complex.exp ((j : ℂ) * z)) := by rw [hexp]

/-- Complex analytic exponential generating series identity: for all $k, m \in \mathbb{N}$ and
$z \in \mathbb{C}$, $\sum_{n=0}^{\infty} \mathcal{R}_n^k(m) \frac{z^n}{n!}$ converges to
$e^z \left(e^{-w} \frac{d}{dw}\right)^m \left(\frac{1}{k!} e^{(m - 1) w} (e^w - 1)^k\right)(z)$. -/
theorem hasSum_mStirlingSecond_div_factorial (k m : ℕ) (z : ℂ) :
    HasSum
      (fun n : ℕ ↦ mStirlingSecond (K := ℂ) n k m * z ^ n / (n.factorial : ℂ))
      (Complex.exp z *
        (((fun f w ↦ Complex.exp (-w) * deriv f w)^[m])
          (fun w ↦
            (1 / (k.factorial : ℂ)) * Complex.exp (((m : ℂ) - 1) * w) *
              (Complex.exp w - 1) ^ k)
          z)) := by
  rw [exp_mul_iterate_exp_neg_mul_deriv_eq_sum]
  have hj_sum : ∀ j ∈ Finset.range (k + 1),
      HasSum
        (fun n : ℕ ↦
          (-1 : ℂ) ^ (k - j) * (k.choose j : ℂ) * (ascPochhammer ℂ m).eval (j : ℂ) *
            (((j : ℂ) * z) ^ n / (n.factorial : ℂ)))
        ((-1 : ℂ) ^ (k - j) * (k.choose j : ℂ) * (ascPochhammer ℂ m).eval (j : ℂ) *
          Complex.exp ((j : ℂ) * z)) := fun j _ ↦ by
    have hexp : HasSum (fun n : ℕ ↦ ((j : ℂ) * z) ^ n / (n.factorial : ℂ))
        (Complex.exp ((j : ℂ) * z)) := by
      rw [Complex.exp_eq_exp_ℂ]
      exact NormedSpace.expSeries_div_hasSum_exp ((j : ℂ) * z)
    exact hexp.mul_left _
  refine ((hasSum_sum hj_sum).mul_left (1 / (k.factorial : ℂ))).congr_fun fun n ↦ ?_
  rw [mStirlingSecond_eq_sum_ascPochhammer, mul_assoc, mul_div_assoc, Finset.sum_mul,
    Finset.sum_div]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [mul_pow]
  ring

/-- At $m = 0$, the complex exponential generating series identity holds when summed from $n = k$
onward because $\mathcal{R}_n^k(0) = S(n, k) = 0$ for all $n < k$. -/
theorem hasSum_mStirlingSecond_zero_add_div_factorial (k : ℕ) (z : ℂ) :
    HasSum
      (fun n : ℕ ↦
        mStirlingSecond (K := ℂ) (n + k) k 0 * z ^ (n + k) / ((n + k).factorial : ℂ))
      (Complex.exp z *
        (((fun f w ↦ Complex.exp (-w) * deriv f w)^[0])
          (fun w ↦
            (1 / (k.factorial : ℂ)) * Complex.exp (((0 : ℂ) - 1) * w) *
              (Complex.exp w - 1) ^ k)
          z)) := by
  have h0 : ∑ n ∈ Finset.range k,
      mStirlingSecond (K := ℂ) n k 0 * z ^ n / (n.factorial : ℂ) = 0 :=
    Finset.sum_eq_zero fun n hn ↦ by
      simp [Nat.stirlingSecond_eq_zero_of_lt (Finset.mem_range.mp hn)]
  have hs := (hasSum_nat_add_iff' k).2 (hasSum_mStirlingSecond_div_factorial k 0 z)
  rw [h0, sub_zero] at hs
  simpa using hs

/-- Sharpness counterexample for the lower summation bound $n \ge k$ when $m \ge 1$: at $m = 1$ and
$k = 1$, for every $z \in \mathbb{C}$, the differential-operator expression equals $e^z$, whereas
the series summed over $n \ge 1$ converges to $e^z - 1$, differing from the differential-operator
value by $1$ (and hence never equal to it). -/
theorem mStirlingSecond_egf_from_k_discrepancy (z : ℂ) :
    Complex.exp z *
        (((fun f w ↦ Complex.exp (-w) * deriv f w)^[1])
          (fun w ↦
            (1 / ((1 : ℕ).factorial : ℂ)) * Complex.exp (((1 : ℂ) - 1) * w) *
              (Complex.exp w - 1) ^ 1)
          z) =
      Complex.exp z ∧
    HasSum
      (fun n : ℕ ↦
        mStirlingSecond (K := ℂ) (n + 1) 1 1 * z ^ (n + 1) / ((n + 1).factorial : ℂ))
      (Complex.exp z - 1) ∧
    (∑' n : ℕ,
        mStirlingSecond (K := ℂ) (n + 1) 1 1 * z ^ (n + 1) / ((n + 1).factorial : ℂ)) ≠
      Complex.exp z *
        (((fun f w ↦ Complex.exp (-w) * deriv f w)^[1])
          (fun w ↦
            (1 / ((1 : ℕ).factorial : ℂ)) * Complex.exp (((1 : ℂ) - 1) * w) *
              (Complex.exp w - 1) ^ 1)
          z) := by
  have hlhs_raw := exp_mul_iterate_exp_neg_mul_deriv_eq_sum 1 1 z
  simp only [Nat.cast_one] at hlhs_raw
  have hlhs :
      Complex.exp z *
          (((fun f w ↦ Complex.exp (-w) * deriv f w)^[1])
            (fun w ↦
              (1 / ((1 : ℕ).factorial : ℂ)) * Complex.exp (((1 : ℂ) - 1) * w) *
                (Complex.exp w - 1) ^ 1)
            z) =
        Complex.exp z := by
    rw [hlhs_raw, Finset.sum_range_succ, Finset.sum_range_one]
    simp [ascPochhammer_one]
  have hr0 : mStirlingSecond (K := ℂ) 0 1 1 = 1 := by
    rw [mStirlingSecond_eq_sum_ascPochhammer, Finset.sum_range_succ, Finset.sum_range_one]
    simp [ascPochhammer_one]
  have hfull := hasSum_mStirlingSecond_div_factorial 1 1 z
  simp only [Nat.cast_one] at hfull
  rw [hlhs] at hfull
  have hshift :
      HasSum
        (fun n : ℕ ↦
          mStirlingSecond (K := ℂ) (n + 1) 1 1 * z ^ (n + 1) / ((n + 1).factorial : ℂ))
        (Complex.exp z - 1) := by
    have hs := (hasSum_nat_add_iff' 1).2 hfull
    simpa [Finset.sum_range_one, hr0] using hs
  refine ⟨hlhs, hshift, ?_⟩
  rw [hshift.tsum_eq, hlhs]
  intro heq
  have h1 : (-1 : ℂ) = 0 := by linear_combination heq
  norm_num at h1

/-- Concrete evaluation at $z = 1$ showing that at $m = 1, k = 1$, the differential-operator
left-hand side equals $e$ while the $n \ge 1$ series sums to $e - 1 \ne e$. -/
theorem mStirlingSecond_egf_from_k_discrepancy_one :
    Complex.exp 1 *
        (((fun f w ↦ Complex.exp (-w) * deriv f w)^[1])
          (fun w ↦
            (1 / ((1 : ℕ).factorial : ℂ)) * Complex.exp (((1 : ℂ) - 1) * w) *
              (Complex.exp w - 1) ^ 1)
          1) =
      Complex.exp 1 ∧
    HasSum
      (fun n : ℕ ↦ mStirlingSecond (K := ℂ) (n + 1) 1 1 / ((n + 1).factorial : ℂ))
      (Complex.exp 1 - 1) ∧
    (∑' n : ℕ, mStirlingSecond (K := ℂ) (n + 1) 1 1 / ((n + 1).factorial : ℂ)) ≠
      Complex.exp 1 := by
  obtain ⟨h1, h2, h3⟩ := mStirlingSecond_egf_from_k_discrepancy 1
  rw [h1] at h3
  exact ⟨h1, by simpa using h2, by simpa using h3⟩

end ComplexGenerating

/-! ### Explicit formulas via weighted and classical Stirling numbers -/

section ConnectionFormulas

variable {K : Type*} [Field K] [CharZero K]

/-- Explicit expansion of $\mathcal{R}_n^k(m)$ in terms of signed Stirling numbers of the first kind
and Carlitz's weighted Stirling numbers of the second kind evaluated at $m - 1$. -/
theorem mStirlingSecond_eq_sum_weightedStirlingSecond (n k m : ℕ) :
    mStirlingSecond (K := K) n k m =
      ∑ j ∈ Finset.range (n + 1),
        (n.choose j : K) * (1 - (m : K)) ^ (n - j) *
          ∑ i ∈ Finset.range (m + 1),
            (Nat.signedStirlingFirst m i : K) *
              weightedStirlingSecond (j + i) k ((m : K) - 1) := by
  have hinter (j : ℕ) :
      ∑ i ∈ Finset.range (m + 1),
          (Nat.signedStirlingFirst m i : K) * weightedStirlingSecond (j + i) k ((m : K) - 1) =
        (1 / (k.factorial : K)) *
          ∑ r ∈ Finset.range (k + 1),
            (-1 : K) ^ (k - r) * (k.choose r : K) * (((m : K) - 1 + (r : K)) ^ j *
              (ascPochhammer K m).eval (r : K)) := by
    simp_rw [weightedStirlingSecond_eq_alternating_sum_local]
    have hpull :
        ∑ i ∈ Finset.range (m + 1),
            (Nat.signedStirlingFirst m i : K) *
              ((1 / (k.factorial : K)) *
                ∑ r ∈ Finset.range (k + 1),
                  (-1 : K) ^ (k - r) * (k.choose r : K) * ((m : K) - 1 + (r : K)) ^ (j + i)) =
          (1 / (k.factorial : K)) *
            ∑ r ∈ Finset.range (k + 1),
              (-1 : K) ^ (k - r) * (k.choose r : K) * (((m : K) - 1 + (r : K)) ^ j *
                ∑ i ∈ Finset.range (m + 1),
                  (Nat.signedStirlingFirst m i : K) * ((m : K) - 1 + (r : K)) ^ i) := by
      simp_rw [Finset.mul_sum, pow_add]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
      ring
    rw [hpull]
    congr 1
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    have hdesc :
        ∑ i ∈ Finset.range (m + 1),
            (Nat.signedStirlingFirst m i : K) * ((m : K) - 1 + (r : K)) ^ i =
          (ascPochhammer K m).eval (r : K) := by
      have heval := congrArg (Polynomial.eval ((m : K) - 1 + (r : K)))
        (descPochhammer_eq_sum_C_signedStirlingFirst K m)
      rw [eval_descPochhammer_eq_ascPochhammer, show ((m : K) - 1 + (r : K)) - (m : K) + 1 =
          (r : K) by ring] at heval
      simpa [Polynomial.eval_finsetSum] using heval.symm
    rw [hdesc]
  symm
  simp_rw [hinter]
  calc
    ∑ j ∈ Finset.range (n + 1),
        (n.choose j : K) * (1 - (m : K)) ^ (n - j) *
          ((1 / (k.factorial : K)) *
            ∑ r ∈ Finset.range (k + 1),
              (-1 : K) ^ (k - r) * (k.choose r : K) *
                (((m : K) - 1 + (r : K)) ^ j * (ascPochhammer K m).eval (r : K)))
        = (1 / (k.factorial : K)) *
            ∑ r ∈ Finset.range (k + 1),
              (-1 : K) ^ (k - r) * (k.choose r : K) *
                (∑ j ∈ Finset.range (n + 1),
                  ((m : K) - 1 + (r : K)) ^ j * (1 - (m : K)) ^ (n - j) * (n.choose j : K)) *
                (ascPochhammer K m).eval (r : K) := by
          rw [Finset.mul_sum]
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          simp_rw [Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          ring
    _ = mStirlingSecond (K := K) n k m := by
          rw [mStirlingSecond_eq_sum_ascPochhammer]
          congr 1
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          rw [← add_pow ((m : K) - 1 + (r : K)) (1 - (m : K)) n,
            show ((m : K) - 1 + (r : K)) + (1 - (m : K)) = (r : K) by ring]

/-- Explicit expansion
$\mathcal{R}_n^k(m) = \sum_{i=0}^{m} (-1)^{m - i} s(m, i) S(n + i, k)$ in terms of signed Stirling
numbers of the first kind and Stirling numbers of the second kind. -/
theorem mStirlingSecond_eq_sum_signedStirlingFirst_mul_stirlingSecond (n k m : ℕ) :
    mStirlingSecond (K := K) n k m =
      ∑ i ∈ Finset.range (m + 1),
        (-1 : K) ^ (m - i) * (Nat.signedStirlingFirst m i : K) *
          (Nat.stirlingSecond (n + i) k : K) := by
  rw [mStirlingSecond_eq_sum_ascPochhammer]
  have hpoch (j : ℕ) :
      (ascPochhammer K m).eval (j : K) =
        ∑ i ∈ Finset.range (m + 1),
          (-1 : K) ^ (m - i) * (Nat.signedStirlingFirst m i : K) * (j : K) ^ i := by
    have heval := congrArg (Polynomial.eval (j : K)) (ascPochhammer_eq_sum_C_stirlingFirst K m)
    rw [Polynomial.eval_finsetSum] at heval
    refine heval.trans (Finset.sum_congr rfl fun i _ ↦ ?_)
    rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
      Nat.signedStirlingFirst_def, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one,
      Int.cast_natCast, ← mul_assoc, ← mul_pow]
    simp
  simp_rw [hpoch, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hstirl :
      (Nat.stirlingSecond (n + i) k : K) =
        (1 / (k.factorial : K)) *
          ∑ j ∈ Finset.range (k + 1),
            (-1 : K) ^ (k - j) * (k.choose j : K) * (j : K) ^ (n + i) := by
    simpa using (weightedStirlingSecond_zero_eval (R := K) (n + i) k).symm.trans
      (weightedStirlingSecond_eq_alternating_sum_local (n + i) k (0 : K))
  rw [hstirl, ← mul_assoc, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [pow_add]
  ring

end ConnectionFormulas

/-- Nonnegative integer valuation
$\mathcal{R}_n^k(m) = \sum_{i=0}^{m} \genfrac{[}{]}{0pt}{}{m}{i} \genfrac{\{}{\}}{0pt}{}{n + i}{k}
\in \mathbb{N}$ of the $m$-Stirling numbers of the second kind. -/
def mStirlingSecondNat (n k m : ℕ) : ℕ :=
  ∑ i ∈ Finset.range (m + 1), Nat.stirlingFirst m i * Nat.stirlingSecond (n + i) k

/-- Definitional unfolding of `Papers.arxiv_2310_02762.mStirlingSecondNat`. -/
theorem mStirlingSecondNat_def (n k m : ℕ) :
    mStirlingSecondNat n k m =
      ∑ i ∈ Finset.range (m + 1), Nat.stirlingFirst m i * Nat.stirlingSecond (n + i) k :=
  rfl

/-- Over any characteristic-zero field `K`, `Papers.arxiv_2310_02762.mStirlingSecond` equals the
natural-number
cast of `Papers.arxiv_2310_02762.mStirlingSecondNat`. -/
theorem mStirlingSecond_eq_natCast {K : Type*} [Field K] [CharZero K] (n k m : ℕ) :
    mStirlingSecond (K := K) n k m = (mStirlingSecondNat n k m : K) := by
  rw [mStirlingSecond_eq_sum_signedStirlingFirst_mul_stirlingSecond, mStirlingSecondNat_def,
    Nat.cast_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Nat.signedStirlingFirst_def, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one,
    Int.cast_natCast, ← mul_assoc, ← mul_pow]
  simp

/-! ### Special values, triangular recurrence, and table checks -/

section SpecialValuesAndRecurrence

variable {K : Type*} [Field K] [CharZero K]

/-- Base evaluation $\mathcal{R}_0^0(0) = 1$. -/
theorem mStirlingSecond_zero_zero_zero : mStirlingSecond (K := K) 0 0 0 = 1 := by
  simp

/-- Vanishing $\mathcal{R}_0^0(m) = 0$ for $1 \le m$. -/
theorem mStirlingSecond_zero_zero_of_one_le {m : ℕ} (hm : 1 ≤ m) :
    mStirlingSecond (K := K) 0 0 m = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hm
  rw [mStirlingSecond_eq_natCast, mStirlingSecondNat_def, Finset.sum_range_succ']
  simp

/-- Closed factorial-binomial formula
$L(m, k) = \frac{m!}{k!} \binom{m - 1}{k - 1}$ for unsigned Lah numbers cast into a
characteristic-zero field `K` when $0 < k$ and $0 < m$. -/
theorem lahNumber_cast_eq_div_factorial_mul_choose {k m : ℕ} (hk : 0 < k) (hm : 0 < m) :
    (Nat.lahNumber m k : K) = ((m.factorial : K) / (k.factorial : K)) *
      ((m - 1).choose (k - 1) : K) := by
  have hnat := congrArg (Nat.cast (R := K)) (Nat.factorial_mul_lahNumber hm hk)
  push_cast at hnat
  have hk0 : (k.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  field_simp [hk0]
  linear_combination hnat

/-- For $0 < k$ and $0 < m$, $\mathcal{R}_0^k(m)$ equals the unsigned Lah number $L(m, k)$. -/
theorem mStirlingSecond_zero_of_pos {k m : ℕ} (hk : 0 < k) (hm : 0 < m) :
    mStirlingSecond (K := K) 0 k m = (Nat.lahNumber m k : K) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hm
  rw [mStirlingSecond_eq_natCast, mStirlingSecondNat_def,
    Nat.lahNumber_eq_sum_stirlingFirst_mul_stirlingSecond]
  nth_rw 1 [Finset.sum_range_succ']
  nth_rw 2 [Finset.sum_range_succ']
  simp [Nat.stirlingSecond_eq_zero_of_lt hk]

/-- First-column evaluation $\mathcal{R}_n^1(m) = m!$ for $0 < n$ and all $m \in \mathbb{N}$. -/
theorem mStirlingSecond_one_of_pos {n : ℕ} (hn : 0 < n) (m : ℕ) :
    mStirlingSecond (K := K) n 1 m = (m.factorial : K) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [mStirlingSecond_eq_natCast, mStirlingSecondNat_def, ← Nat.sum_stirlingFirst m]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [show n + 1 + i = (n + i) + 1 by omega, Nat.stirlingSecond_one_right, mul_one]

/-- At $m = 1$, $\mathcal{R}_n^k(1) = S(n + 1, k)$ for all $n, k \in \mathbb{N}$. -/
theorem mStirlingSecond_one_right (n k : ℕ) :
    mStirlingSecond (K := K) n k 1 = (Nat.stirlingSecond (n + 1) k : K) := by
  rw [mStirlingSecond_eq_natCast, mStirlingSecondNat_def, Finset.sum_range_succ,
    Finset.sum_range_one]
  simp [Nat.stirlingFirst_self]

/-- Upper-diagonal evaluation $\mathcal{R}_n^{n + m}(m) = 1$ for all $n, m \in \mathbb{N}$. -/
theorem mStirlingSecond_add_self (n m : ℕ) :
    mStirlingSecond (K := K) n (n + m) m = 1 := by
  rw [mStirlingSecond_eq_natCast, mStirlingSecondNat_def, Finset.sum_range_succ,
    Finset.sum_eq_zero fun i hi ↦ by
      rw [Nat.stirlingSecond_eq_zero_of_lt
        (Nat.add_lt_add_left (Finset.mem_range.mp hi) n), mul_zero]]
  simp [Nat.stirlingFirst_self, Nat.stirlingSecond_self]

/-- Vanishing $\mathcal{R}_n^k(m) = 0$ strictly above the shifted diagonal ($n + m < k$). -/
theorem mStirlingSecond_eq_zero_of_gt {n k m : ℕ} (h : n + m < k) :
    mStirlingSecond (K := K) n k m = 0 := by
  rw [mStirlingSecond_eq_natCast, mStirlingSecondNat_def]
  suffices h0 : ∑ i ∈ Finset.range (m + 1), Nat.stirlingFirst m i * Nat.stirlingSecond (n + i) k = 0
    by simp [h0]
  refine Finset.sum_eq_zero fun i hi ↦ ?_
  have hik : n + i < k := by
    have him := Finset.mem_range_succ_iff.mp hi
    omega
  rw [Nat.stirlingSecond_eq_zero_of_lt hik, mul_zero]

/-- Triangular recurrence $\mathcal{R}_{n + 1}^k(m) = \mathcal{R}_n^{k - 1}(m) +
k\, \mathcal{R}_n^k(m)$ for $1 \le k$ and all $n, m \in \mathbb{N}$. -/
theorem mStirlingSecond_succ_left {n k : ℕ} (hk : 1 ≤ k) (m : ℕ) :
    mStirlingSecond (K := K) (n + 1) k m =
      mStirlingSecond (K := K) n (k - 1) m + (k : K) * mStirlingSecond (K := K) n k m := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hk
  simp only [Nat.add_sub_cancel_right, mStirlingSecond_eq_natCast]
  have hnat : mStirlingSecondNat (n + 1) (r + 1) m =
      mStirlingSecondNat n r m + (r + 1) * mStirlingSecondNat n (r + 1) m := by
    rw [mStirlingSecondNat_def, mStirlingSecondNat_def, mStirlingSecondNat_def, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [show n + 1 + i = (n + i) + 1 by omega, Nat.stirlingSecond_succ_succ]
    ring
  exact_mod_cast hnat

/-- Zero-column initial condition $\mathcal{R}_n^0(m) = \delta_{0, n + m}$ for all
$n, m \in \mathbb{N}$. -/
theorem mStirlingSecond_zero_middle (n m : ℕ) :
    mStirlingSecond (K := K) n 0 m = if 0 = n + m then 1 else 0 := by
  rcases n with _ | n
  · rcases m with _ | m
    · simp
    · rw [ite_eq_right (by omega), mStirlingSecond_zero_zero_of_one_le (by omega)]
  · rw [ite_eq_right (by omega), mStirlingSecond_eq_natCast, mStirlingSecondNat_def]
    suffices h0 : ∑ i ∈ Finset.range (m + 1),
        Nat.stirlingFirst m i * Nat.stirlingSecond (n + 1 + i) 0 = 0 by simp [h0]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [show n + 1 + i = (n + i) + 1 by omega, Nat.stirlingSecond_succ_zero, mul_zero]

/-- Initial-row evaluation $\mathcal{R}_0^k(m) = L(m, k)$ for $0 < k$ and all $m \in \mathbb{N}$. -/
theorem mStirlingSecond_zero_left {k : ℕ} (hk : 0 < k) (m : ℕ) :
    mStirlingSecond (K := K) 0 k m = (Nat.lahNumber m k : K) := by
  rcases m with _ | m
  · obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_lt hk
    simp
  · exact mStirlingSecond_zero_of_pos hk (Nat.succ_pos m)

/-- Sample numerical checks for $m = 1, 2, 3$, including bottom-row entries and the corrected
$(n, k, m) = (5, 5, 3)$ value $1500$. -/
theorem mStirlingSecondNat_tables_sample :
    mStirlingSecondNat 7 4 1 = 1701 ∧
      mStirlingSecondNat 7 4 2 = 9471 ∧
      mStirlingSecondNat 7 4 3 = 60817 ∧
      mStirlingSecondNat 5 5 3 = 1500 ∧
      mStirlingSecondNat 6 5 3 = 10381 := by
  decide

/-- Non-equality witness $\mathcal{R}_5^5(3) \ne 1550$ (since $\mathcal{R}_5^5(3) = 1500$). -/
theorem mStirlingSecondNat_five_five_three_ne : mStirlingSecondNat 5 5 3 ≠ 1550 := by
  rw [mStirlingSecondNat_tables_sample.2.2.2.1]; decide

end SpecialValuesAndRecurrence

/-! ### Weighted $m$-Stirling numbers of the second kind -/

/-- The weighted $m$-Stirling number of the second kind
$\mathcal{R}_n^k(x; m) = \frac{1}{k!} \sum_{j=0}^{k} (-1)^{k - j} \binom{k}{j} (j + x)^n (j)_m
\in K$ over a field `K`. -/
noncomputable def weightedMStirlingSecond {K : Type*} [Field K]
    (n k : ℕ) (x : K) (m : ℕ) : K :=
  (1 / (k.factorial : K)) *
    ∑ j ∈ Finset.range (k + 1),
      (-1 : K) ^ (k - j) * (k.choose j : K) * ((j : K) + x) ^ n * (ascPochhammer K m).eval (j : K)

/-- Definitional unfolding of `Papers.arxiv_2310_02762.weightedMStirlingSecond`. -/
theorem weightedMStirlingSecond_def {K : Type*} [Field K]
    (n k : ℕ) (x : K) (m : ℕ) :
    weightedMStirlingSecond n k x m =
      (1 / (k.factorial : K)) *
        ∑ j ∈ Finset.range (k + 1),
          (-1 : K) ^ (k - j) * (k.choose j : K) * ((j : K) + x) ^ n *
            (ascPochhammer K m).eval (j : K) :=
  rfl

/-- Field homomorphisms preserve `Papers.arxiv_2310_02762.weightedMStirlingSecond`. -/
theorem map_weightedMStirlingSecond {K L : Type*} [Field K] [Field L]
    (f : K →+* L) (n k : ℕ) (x : K) (m : ℕ) :
    f (weightedMStirlingSecond n k x m) = weightedMStirlingSecond n k (f x) m := by
  have hpoch : ∀ j : ℕ, f ((ascPochhammer K m).eval (j : K)) =
      (ascPochhammer L m).eval (j : L) := fun j ↦ by
    simpa [ascPochhammer_map] using
      (Polynomial.eval_map_apply f (j : K) (p := ascPochhammer K m)).symm
  simp only [weightedMStirlingSecond_def, map_mul, map_div₀, map_one, map_natCast, map_sum,
    map_pow, map_neg, map_add, hpoch]

section WeightedMStirling

variable {K : Type*} [Field K] [CharZero K]

/-- Triangular recurrence
$\mathcal{R}_{n + 1}^k(x; m) = \mathcal{R}_n^{k - 1}(x; m) + (x + k)\, \mathcal{R}_n^k(x; m)$
for $1 \le k$ over a characteristic-zero field `K`. -/
theorem weightedMStirlingSecond_succ_left {n k : ℕ} (hk : 1 ≤ k) (x : K) (m : ℕ) :
    weightedMStirlingSecond (n + 1) k x m =
      weightedMStirlingSecond n (k - 1) x m + (x + (k : K)) * weightedMStirlingSecond n k x m := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hk
  simp only [Nat.add_sub_cancel_right]
  suffices hdiff :
      weightedMStirlingSecond (n + 1) (r + 1) x m -
          (x + ((r + 1 : ℕ) : K)) * weightedMStirlingSecond n (r + 1) x m =
        weightedMStirlingSecond n r x m by
    linear_combination hdiff
  rw [weightedMStirlingSecond_def, weightedMStirlingSecond_def, weightedMStirlingSecond_def,
    mul_left_comm (x + ((r + 1 : ℕ) : K)) (1 / ((r + 1).factorial : K)), ← mul_sub,
    Finset.mul_sum (Finset.range (r + 1 + 1)) _ (x + ((r + 1 : ℕ) : K)),
    ← Finset.sum_sub_distrib, Finset.sum_range_succ _ (r + 1)]
  have htop :
      (-1 : K) ^ (r + 1 - (r + 1)) * ((r + 1).choose (r + 1) : K) *
          (((r + 1 : ℕ) : K) + x) ^ (n + 1) * (ascPochhammer K m).eval ((r + 1 : ℕ) : K) -
        (x + ((r + 1 : ℕ) : K)) *
          ((-1 : K) ^ (r + 1 - (r + 1)) * ((r + 1).choose (r + 1) : K) *
            (((r + 1 : ℕ) : K) + x) ^ n * (ascPochhammer K m).eval ((r + 1 : ℕ) : K)) = 0 := by
    rw [pow_succ]
    ring
  rw [htop, add_zero]
  have hterm :
      ∑ j ∈ Finset.range (r + 1),
          ((-1 : K) ^ (r + 1 - j) * ((r + 1).choose j : K) * ((j : K) + x) ^ (n + 1) *
              (ascPochhammer K m).eval (j : K) -
            (x + ((r + 1 : ℕ) : K)) *
              ((-1 : K) ^ (r + 1 - j) * ((r + 1).choose j : K) * ((j : K) + x) ^ n *
                (ascPochhammer K m).eval (j : K))) =
        ((r + 1 : ℕ) : K) *
          ∑ j ∈ Finset.range (r + 1),
            (-1 : K) ^ (r - j) * (r.choose j : K) * ((j : K) + x) ^ n *
              (ascPochhammer K m).eval (j : K) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjr : j ≤ r := Finset.mem_range_succ_iff.mp hj
    have hpow : (-1 : K) ^ (r + 1 - j) = -((-1 : K) ^ (r - j)) := by
      rw [show r + 1 - j = (r - j) + 1 by omega, pow_succ]
      ring
    have habs_nat : (r + 1).choose j * (r + 1 - j) = (r + 1) * r.choose j := by
      rw [← Nat.choose_symm hjr, ← Nat.choose_symm (by omega : j ≤ r + 1),
        show r + 1 - j = r - j + 1 by omega]
      exact (Nat.add_one_mul_choose_eq r (r - j)).symm
    have habs : ((r + 1).choose j : K) * (((r + 1 : ℕ) : K) - (j : K)) =
        ((r + 1 : ℕ) : K) * (r.choose j : K) := by
      have hcast := congrArg (Nat.cast (R := K)) habs_nat
      rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega : j ≤ r + 1)] at hcast
      exact hcast
    rw [hpow, pow_succ]
    calc
      -((-1 : K) ^ (r - j)) * ((r + 1).choose j : K) * (((j : K) + x) ^ n * ((j : K) + x)) *
            (ascPochhammer K m).eval (j : K) -
          (x + ((r + 1 : ℕ) : K)) *
            (-((-1 : K) ^ (r - j)) * ((r + 1).choose j : K) * ((j : K) + x) ^ n *
              (ascPochhammer K m).eval (j : K))
          = (((r + 1).choose j : K) * (((r + 1 : ℕ) : K) - (j : K))) *
              ((-1 : K) ^ (r - j) * ((j : K) + x) ^ n * (ascPochhammer K m).eval (j : K)) := by
            ring
      _ = ((r + 1 : ℕ) : K) *
            ((-1 : K) ^ (r - j) * (r.choose j : K) * ((j : K) + x) ^ n *
              (ascPochhammer K m).eval (j : K)) := by
            rw [habs]
            ring
  rw [hterm, ← mul_assoc]
  congr 1
  rw [Nat.factorial_succ, Nat.cast_mul]
  have hr1 : ((r + 1 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero r)
  have hrf : (r.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r)
  field_simp [hr1, hrf]

/-- At $x = 0$, the weighted $m$-Stirling numbers recover the $m$-Stirling numbers
$\mathcal{R}_n^k(m)$. -/
@[simp, grind =]
theorem weightedMStirlingSecond_zero_var (n k m : ℕ) :
    weightedMStirlingSecond n k (0 : K) m = mStirlingSecond (K := K) n k m := by
  simp [weightedMStirlingSecond_def, mStirlingSecond_eq_sum_ascPochhammer]

/-- At $m = 0$, the weighted $m$-Stirling numbers recover Carlitz's weighted Stirling numbers of
the second kind $\mathcal{S}_n^k(x)$. -/
@[simp, grind =]
theorem weightedMStirlingSecond_zero_m (n k : ℕ) (x : K) :
    weightedMStirlingSecond n k x 0 = weightedStirlingSecond n k x := by
  rw [weightedMStirlingSecond_def, weightedStirlingSecond_eq_alternating_sum_local]
  simp [add_comm]

/-- Non-equality witness $\mathcal{R}_0^1(0; 2) \ne \mathcal{S}_0^1(0)$ showing that setting
$x = 0$ in $\mathcal{R}_n^k(x; m)$ does not specialize to Carlitz's weighted Stirling numbers
$\mathcal{S}_n^k(x)$ when $m \ge 1$ ($\mathcal{R}_0^1(0; 2) = 2 \ne 0 = \mathcal{S}_0^1(0)$). -/
theorem weightedMStirlingSecond_zero_var_ne_weightedStirlingSecond :
    weightedMStirlingSecond 0 1 (0 : ℚ) 2 ≠ weightedStirlingSecond 0 1 (0 : ℚ) := by
  rw [weightedMStirlingSecond_zero_var, mStirlingSecond_eq_natCast,
    weightedStirlingSecond_zero_eval]
  exact_mod_cast (by decide : mStirlingSecondNat 0 1 2 ≠ Nat.stirlingSecond 0 1)

end WeightedMStirling

/-! ### Graph-theory connection via Stanley's compatible-pair polynomial -/

/-- Graph-theoretic alternating-sum formula
$\mathcal{R}_n^k(m) = \frac{1}{k!} \sum_{j=0}^{k} (-1)^{k - j} \binom{k}{j}
\overline{P}(O_n + K_m, j)$ expressing $\mathcal{R}_n^k(m)$ in terms of Stanley's compatible-pair
counting function `SimpleGraph.stanleyCompatCount` on the disjoint union of the edgeless graph on
`Fin n` and the complete graph on `Fin m`. -/
theorem mStirlingSecond_eq_sum_stanleyCompatCount {K : Type*} [Field K] [CharZero K]
    (n k m : ℕ) :
    mStirlingSecond (K := K) n k m =
      (1 / (k.factorial : K)) *
        ∑ j ∈ Finset.range (k + 1),
          (-1 : K) ^ (k - j) * (k.choose j : K) *
            (SimpleGraph.stanleyCompatCount
              ((⊥ : SimpleGraph (Fin n)) ⊕g (⊤ : SimpleGraph (Fin m))) j : K) := by
  rw [mStirlingSecond_eq_sum_ascPochhammer]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [SimpleGraph.stanleyCompatCount_bot_sum_top, Nat.cast_mul, Nat.cast_pow,
    ← ascPochhammer_nat_eq_natCast_ascFactorial, mul_assoc]

end Papers.arxiv_2310_02762
