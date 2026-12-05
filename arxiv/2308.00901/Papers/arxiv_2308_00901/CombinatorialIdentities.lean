module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Taekyun Kim, Dae San Kim, "Higher-order
   degenerate harmonic numbers related to degenerate Riemann zeta function", arXiv:2308.00901,
   https://arxiv.org/abs/2308.00901v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_00901.Defs

import Mathlib.Data.Nat.Choose.Sum

/-!
# Combinatorial Identities for Higher-Order Degenerate Harmonic and Hyperharmonic Numbers

This module formalizes the finite-sum binomial, inversion, recurrence, and closed-form identities
for degenerate harmonic numbers, higher-order degenerate harmonic numbers, alternating degenerate
harmonic numbers, and degenerate hyperharmonic numbers from Taekyun Kim and Dae San Kim,
*Higher-order degenerate harmonic numbers related to degenerate Riemann zeta function*
(`arXiv:2308.00901v1`), under standard Lean axioms:

- Binomial expansion of $H_{n,-\lambda}$ in terms of the degenerate logarithm kernel and its
  binomial-inversion partner, together with exact $1/\lambda$ falling-factorial forms for
  $\lambda \neq 0$, the order-$1$ identity $\overline{H}_{n,\lambda}(1) = H_{n,-\lambda}$, and
  the classical $\lambda = 0$ alternating binomial sum for $H_n$.
- Finite-sum binomial reciprocity between $\frac{H_{n+1,-\lambda}}{n+1}$ and
  $\frac{(1)_{n+1,1/\lambda}\lambda^n}{(n+1)^2 n!}$ in both division-free polynomial kernel form
  for all $\lambda \in \mathbb{R}$ and verbatim $1/\lambda$ form for $\lambda \neq 0$.
- Order-step recurrences and weight-zero multichoose evaluation
  $\overline{H}_{n,\lambda}(0) = \left(\!\binom{\lambda+1}{n-1}\!\right)$ for alternating
  degenerate harmonic numbers.
- Binomial reciprocity between $\frac{1}{n}\overline{H}_{n,\lambda}(\alpha - 1)$ and
  $H_{m,\lambda}(\alpha)$ for all orders $\alpha \ge 1$, specialized at $\alpha = 2$ to relate
  $\frac{1}{n}H_{n,-\lambda}$ and $H_{m,\lambda}(2)$.
- Closed-form evaluations of the degenerate hyperharmonic numbers $H_{n,\lambda}^{(r)}$ in terms
  of generalized binomial coefficients and differences $H_{n+r-1,\lambda} - H_{r-1,\lambda}$ away
  from the integer poles $\lambda \in \{1, \dots, r - 1\}$, together with pole-sharpness and
  non-vacuity witnesses.

## Main declarations

- `Papers.arxiv_2308_00901.degHarmonic_neg_eq_sum_degLogKernel`,
  `Papers.arxiv_2308_00901.degLogKernel_div_factorial_eq_sum_degHarmonic_neg`,
  `Papers.arxiv_2308_00901.altDegHarmonicOrder_one_left`,
  `Papers.arxiv_2308_00901.harmonic_eq_sum_choose_neg_one_pow`:
  binomial expansion and inversion for $H_{n,-\lambda}$, order-$1$ bridge for
  $\overline{H}_{n,\lambda}(1)$, and classical alternating binomial sum for $H_n$.
- `Papers.arxiv_2308_00901.degHarmonic_neg_succ_div_eq_sum_degLogKernel`,
  `Papers.arxiv_2308_00901.degLogKernel_succ_div_sq_mul_factorial_eq_sum`,
  `Papers.arxiv_2308_00901.degHarmonic_neg_succ_div_eq_sum_descFactorial_of_ne_zero`,
  `Papers.arxiv_2308_00901.descFactorial_succ_div_sq_mul_factorial_mul_pow_eq_sum`:
  binomial reciprocity for $\frac{H_{n+1,-\lambda}}{n+1}$.
- `Papers.arxiv_2308_00901.mul_altDegHarmonicOrder_sub_pred`,
  `Papers.arxiv_2308_00901.altDegHarmonicOrder_succ_eq_sum_div`,
  `Papers.arxiv_2308_00901.altDegHarmonicOrder_zero_order`:
  order-step recurrence and weight-zero multichoose evaluation of
  $\overline{H}_{n,\lambda}(\alpha)$.
- `Papers.arxiv_2308_00901.neg_one_pow_mul_altDegHarmonicOrder_div_eq_sum`,
  `Papers.arxiv_2308_00901.one_div_mul_altDegHarmonicOrder_pred_eq_sum`,
  `Papers.arxiv_2308_00901.degHarmonicOrder_eq_sum_altDegHarmonicOrder_pred_div`,
  `Papers.arxiv_2308_00901.neg_one_pow_div_mul_degHarmonic_neg_eq_sum`,
  `Papers.arxiv_2308_00901.one_div_mul_degHarmonic_neg_eq_sum_degHarmonicOrder_two`,
  `Papers.arxiv_2308_00901.degHarmonicOrder_two_eq_sum_degHarmonic_neg_div`:
  general-order and order-$2$ binomial reciprocity between $\overline{H}_{n,\lambda}(\alpha - 1)$
  and $H_{m,\lambda}(\alpha)$.
- `Papers.arxiv_2308_00901.degHyperharmonic_succ_eq_sub_choose_div`,
  `Papers.arxiv_2308_00901.degHyperharmonic_succ_eq_neg_one_pow_div_choose`,
  `Papers.arxiv_2308_00901.degHyperharmonic_succ_eq_choose_div_choose`,
  `Papers.arxiv_2308_00901.degHyperharmonic_eq_neg_one_pow_div_choose`:
  closed-form identities for $H_{n,\lambda}^{(r)}$ via generalized binomial coefficients and
  harmonic differences.

## Source correspondence

Source file: `main.tex` (`arXiv:2308.00901v1`):

- Equations (14), (15), (15-1) and lines 151--162, 272, 289:
  `degHarmonic_neg_eq_sum_degLogKernel`, `altDegHarmonicOrder_one_left`,
  `degLogKernel_div_factorial_eq_sum_degHarmonic_neg`,
  `descFactorial_div_factorial_mul_pow_eq_sum_degHarmonic_neg`,
  `degHarmonic_neg_eq_sum_descFactorial_of_ne_zero`, `tendsto_degHarmonic_neg_zero`,
  `harmonic_cast_real_eq_sum_choose_neg_one_pow`, `harmonic_eq_sum_choose_neg_one_pow`.
- Equation (18) and Theorem 2 (lines 174--186):
  `degHarmonic_neg_succ_div_eq_sum_degLogKernel`,
  `degLogKernel_succ_div_sq_mul_factorial_eq_sum`,
  `degHarmonic_neg_succ_div_eq_sum_descFactorial_of_ne_zero`,
  `descFactorial_succ_div_sq_mul_factorial_mul_pow_eq_sum`.
- Order-step recurrences and $\alpha = 0$ specialization of Equation (31) (lines 270--273):
  `mul_altDegHarmonicOrder_sub_pred`, `altDegHarmonicOrder_succ_eq_sum_div`,
  `altDegHarmonicOrder_zero_order`.
- Equations (35)--(36) and Theorem 7 (lines 304--321):
  `neg_one_pow_mul_altDegHarmonicOrder_div_eq_sum`,
  `one_div_mul_altDegHarmonicOrder_pred_eq_sum`,
  `degHarmonicOrder_eq_sum_altDegHarmonicOrder_pred_div`.
- Equations (27)--(28) and Theorem 5 (lines 243--260):
  `neg_one_pow_div_mul_degHarmonic_neg_eq_sum`,
  `one_div_mul_degHarmonic_neg_eq_sum_degHarmonicOrder_two`,
  `degHarmonicOrder_two_eq_sum_degHarmonic_neg_div`.
- Line 126 and Equation (39) (lines 126, 340--343):
  `degHarmonic_eq_one_sub_choose_div`, `degHyperharmonic_succ_eq_sub_choose_div`,
  `choose_natCast_sub_self_eq`, `choose_sub_one_ne_zero_iff`,
  `choose_natCast_sub_self_ne_zero_iff`, `choose_mul_degHyperharmonic_succ_eq`,
  `degHyperharmonic_succ_eq_neg_one_pow_div_choose`,
  `degHyperharmonic_succ_eq_choose_div_choose`,
  `degHyperharmonic_eq_neg_one_pow_div_choose`.

## Formalization Notes

None.
-/

public section

open Filter Finset
open scoped Topology

namespace Papers.arxiv_2308_00901

/-! ### Private Combinatorial and Continuity Helpers -/

private lemma eq_of_continuous_of_ne_zero {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (h : ∀ lam : ℝ, lam ≠ 0 → f lam = g lam) (lam : ℝ) : f lam = g lam := by
  by_cases hlam : lam = 0
  · subst hlam
    have hseq : Tendsto (fun m : ℕ ↦ (1 : ℝ) / ((m : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    exact tendsto_nhds_unique ((hf.tendsto 0).comp hseq)
      (((hg.tendsto 0).comp hseq).congr fun m ↦ (h _ (by positivity)).symm)
  · exact h lam hlam

private lemma sum_Icc_one_eq_sum_range_of_zero {M : Type*} [AddCommMonoid M] (f : ℕ → M)
    (hf0 : f 0 = 0) (n : ℕ) :
    ∑ k ∈ Finset.Icc 1 n, f k = ∑ k ∈ Finset.range (n + 1), f k := by
  induction n with
  | zero => simp [hf0]
  | succ n ih => rw [Finset.sum_Icc_succ_top (Nat.succ_pos n), Finset.sum_range_succ, ih]

private lemma sum_Icc_one_succ_eq_sum_range {M : Type*} [AddCommMonoid M] (f : ℕ → M) (n : ℕ) :
    ∑ k ∈ Finset.Icc 1 (n + 1), f k = ∑ j ∈ Finset.range (n + 1), f (j + 1) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_Icc_succ_top (Nat.succ_pos (n + 1)), Finset.sum_range_succ, ih]

private lemma binomial_inversion_Icc_one_iff {R : Type*} [CommRing R] {a b : ℕ → R}
    (ha0 : a 0 = 0) (hb0 : b 0 = 0) :
    (∀ n, a n = ∑ k ∈ Finset.Icc 1 n, (-1 : R) ^ (n - k) * (n.choose k : R) * b k) ↔
      (∀ n, b n = ∑ k ∈ Finset.Icc 1 n, (n.choose k : R) * a k) := by
  have hL : ∀ n, (∑ k ∈ Finset.Icc 1 n, (-1 : R) ^ (n - k) * (n.choose k : R) * b k) =
      ∑ k ∈ Finset.range (n + 1), (-1 : R) ^ (n - k) * (n.choose k : R) * b k :=
    fun n ↦ sum_Icc_one_eq_sum_range_of_zero _ (by simp [hb0]) n
  have hR : ∀ n, (∑ k ∈ Finset.Icc 1 n, (n.choose k : R) * a k) =
      ∑ k ∈ Finset.range (n + 1), (n.choose k : R) * a k :=
    fun n ↦ sum_Icc_one_eq_sum_range_of_zero _ (by simp [ha0]) n
  simp_rw [hL, hR]
  exact binomial_inversion_ring_iff a b

private lemma degenerateDescFactorial_one_add_one (x : ℝ) (m : ℕ) :
    degenerateDescFactorial 1 (x + 1) (m + 1) = (x + 1) * degenerateDescFactorial 1 x m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [degenerateDescFactorial_succ 1 (x + 1) (m + 1), ih, degenerateDescFactorial_succ 1 x m]
    push_cast; ring

private lemma degenerateDescFactorial_add_natCast_eq_mul_degPolylogKernel (lam : ℝ) (n : ℕ) :
    degenerateDescFactorial 1 (lam + (n : ℝ)) (n + 1) =
      lam * degPolylogKernel (-lam) (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have harg : lam + ((n + 1 : ℕ) : ℝ) = (lam + (n : ℝ)) + 1 := by push_cast; ring
    rw [harg, degenerateDescFactorial_one_add_one, ih, degPolylogKernel_succ_succ (-lam) n]
    ring

private lemma degenerateDescFactorial_one_natCast (n k : ℕ) :
    degenerateDescFactorial (1 : ℝ) (n : ℝ) k = (n.descFactorial k : ℝ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [degenerateDescFactorial_succ, ih, Nat.descFactorial_succ]
    by_cases hkn : k ≤ n
    · rw [Nat.cast_mul, Nat.cast_sub hkn]; ring
    · have hlt : n < k := Nat.lt_of_not_ge hkn
      have hzero : n.descFactorial k = 0 := Nat.descFactorial_eq_zero_iff_lt.mpr hlt
      simp [hzero]

private lemma choose_succ_mul_descFactorial_eq (n j : ℕ) (hjn : j ≤ n) :
    (n + 1).choose (j + 1) * n.descFactorial (n - j) * (j + 1).factorial =
      (n + 1).factorial * n.choose j := by
  have h1 : n.descFactorial (n - j) = (n - j).factorial * n.choose j := by
    rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.choose_symm hjn]
  have h2 : (n + 1).choose (j + 1) * (j + 1).factorial * (n - j).factorial =
      (n + 1).factorial := by
    simpa only [Nat.succ_sub_succ_eq_sub] using
      Nat.choose_mul_factorial_mul_factorial (Nat.succ_le_succ hjn)
  calc
    (n + 1).choose (j + 1) * n.descFactorial (n - j) * (j + 1).factorial
      = ((n + 1).choose (j + 1) * (j + 1).factorial * (n - j).factorial) * n.choose j := by
          rw [h1]; ring
    _ = (n + 1).factorial * n.choose j := by rw [h2]

/-! ### 1. Binomial Expansion of `H_{n,-λ}`, Order-1 Alternating Bridge, and Classical Limit -/

private lemma continuous_sum_range_real (n : ℕ) {g : ℕ → ℝ → ℝ} (hg : ∀ j, Continuous (g j)) :
    Continuous fun x : ℝ ↦ ∑ j ∈ Finset.range n, g j x := by
  induction n with
  | zero => simp [continuous_const]
  | succ n ih => simp_rw [Finset.sum_range_succ]; exact ih.add (hg n)

private lemma sum_choose_degLogKernel_succ_eq (lam : ℝ) (n : ℕ) :
    (∑ j ∈ Finset.range (n + 1),
        (n.choose j : ℝ) * (degLogKernel lam (j + 1) / ((j + 1).factorial : ℝ))) =
      degPolylogKernel (-lam) (n + 1) / ((n + 1).factorial : ℝ) := by
  have hcontL : Continuous fun x : ℝ ↦
      ∑ j ∈ Finset.range (n + 1),
        (n.choose j : ℝ) * (degLogKernel x (j + 1) / ((j + 1).factorial : ℝ)) :=
    continuous_sum_range_real (n + 1) fun j ↦
      continuous_const.mul ((continuous_degLogKernel (j + 1)).div_const _)
  have hcontR : Continuous fun x : ℝ ↦
      degPolylogKernel (-x) (n + 1) / ((n + 1).factorial : ℝ) :=
    ((continuous_degPolylogKernel (n + 1)).comp continuous_neg).div_const _
  refine eq_of_continuous_of_ne_zero hcontL hcontR (fun x hx ↦ ?_) lam
  have hnf : ((n + 1).factorial : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n + 1))
  have hmul : x * ((n + 1).factorial : ℝ) ≠ 0 := mul_ne_zero hx hnf
  apply mul_left_cancel₀ hmul
  have hRHS : x * ((n + 1).factorial : ℝ) *
      (degPolylogKernel (-x) (n + 1) / ((n + 1).factorial : ℝ)) =
      degenerateDescFactorial 1 (x + (n : ℝ)) (n + 1) := by
    rw [mul_assoc, mul_div_cancel₀ _ hnf,
      degenerateDescFactorial_add_natCast_eq_mul_degPolylogKernel]
  rw [hRHS, degenerateDescFactorial_add 1 x (n : ℝ) (n + 1), Finset.sum_range_succ' _ (n + 1),
    Nat.sub_zero, degenerateDescFactorial_one_natCast n (n + 1),
    Nat.descFactorial_eq_zero_iff_lt.mpr (Nat.lt_succ_self n), Nat.cast_zero, mul_zero, add_zero,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hjf : ((j + 1).factorial : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (j + 1))
  have hnat : (((n + 1).choose (j + 1) : ℝ) * (n.descFactorial (n - j) : ℝ)) *
      ((j + 1).factorial : ℝ) = ((n + 1).factorial : ℝ) * (n.choose j : ℝ) := by
    exact_mod_cast choose_succ_mul_descFactorial_eq n j hjn
  rw [Nat.succ_sub_succ_eq_sub, degenerateDescFactorial_one_natCast, ← mul_degLogKernel_succ]
  field_simp [hjf]
  linear_combination -degLogKernel x (j + 1) * hnat

/-- Division-free binomial expansion of $H_{n,-\lambda}$ in terms of `degLogKernel`, valid for
all $\lambda \in \mathbb{R}$ and $n \in \mathbb{N}$:
$H_{n,-\lambda} = \sum_{k=1}^n \binom{n}{k} \frac{\mathrm{degLogKernel}(\lambda, k)}{k!}$. -/
theorem degHarmonic_neg_eq_sum_degLogKernel (lam : ℝ) (n : ℕ) :
    degHarmonic (-lam) n =
      ∑ k ∈ Finset.Icc 1 n, (n.choose k : ℝ) * (degLogKernel lam k / (k.factorial : ℝ)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hpad : (∑ k ∈ Finset.Icc 1 n,
        (n.choose k : ℝ) * (degLogKernel lam k / (k.factorial : ℝ))) =
        ∑ k ∈ Finset.Icc 1 (n + 1),
          (n.choose k : ℝ) * (degLogKernel lam k / (k.factorial : ℝ)) := by
      rw [Finset.sum_Icc_succ_top (Nat.succ_pos n), Nat.choose_succ_self, Nat.cast_zero, zero_mul,
        add_zero]
    have hdiff :
        (∑ k ∈ Finset.Icc 1 (n + 1),
            ((n + 1).choose k : ℝ) * (degLogKernel lam k / (k.factorial : ℝ))) -
          (∑ k ∈ Finset.Icc 1 (n + 1),
            (n.choose k : ℝ) * (degLogKernel lam k / (k.factorial : ℝ))) =
          ∑ j ∈ Finset.range (n + 1),
            (n.choose j : ℝ) * (degLogKernel lam (j + 1) / ((j + 1).factorial : ℝ)) := by
      rw [← Finset.sum_sub_distrib, sum_Icc_one_succ_eq_sum_range]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Nat.choose_succ_succ n j, Nat.cast_add]; ring
    rw [degHarmonic_succ, ih, hpad, ← sum_choose_degLogKernel_succ_eq, ← hdiff]; ring

/-- At order $\alpha = 1$, the alternating degenerate harmonic number $\overline{H}_{n,\lambda}(1)$
coincides with $H_{n,-\lambda}$ for all $\lambda \in \mathbb{R}$ and $n \in \mathbb{N}$. -/
@[simp, grind =] theorem altDegHarmonicOrder_one_left (lam : ℝ) (n : ℕ) :
    altDegHarmonicOrder lam 1 n = degHarmonic (-lam) n := by
  rw [altDegHarmonicOrder_def, degHarmonic_neg_eq_sum_degLogKernel]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (Finset.mem_Icc.mp hk).1
  rw [pow_one, Nat.add_sub_cancel, Nat.factorial_succ, Nat.cast_mul]

/-- Division-free binomial inversion expressing $\frac{\mathrm{degLogKernel}(\lambda, n)}{n!}$ as
an alternating binomial sum of $H_{k,-\lambda}$ for all $\lambda \in \mathbb{R}$ and $n \ge 1$. -/
theorem degLogKernel_div_factorial_eq_sum_degHarmonic_neg (lam : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    degLogKernel lam n / (n.factorial : ℝ) =
      ∑ k ∈ Finset.Icc 1 n, (-1 : ℝ) ^ (n - k) * (n.choose k : ℝ) * degHarmonic (-lam) k := by
  let a : ℕ → ℝ := fun k ↦ if k = 0 then 0 else degLogKernel lam k / (k.factorial : ℝ)
  let b : ℕ → ℝ := fun k ↦ degHarmonic (-lam) k
  have hb : ∀ m, b m = ∑ k ∈ Finset.Icc 1 m, (m.choose k : ℝ) * a k := fun m ↦ by
    dsimp [a, b]
    rw [degHarmonic_neg_eq_sum_degLogKernel]
    exact Finset.sum_congr rfl fun k hk ↦ by
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.ne_of_gt (Finset.mem_Icc.mp hk).1)]
  have ha := (binomial_inversion_Icc_one_iff (a := a) (b := b) rfl (degHarmonic_zero _)).mpr hb n
  simpa only [a, b, ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.ne_of_gt hn)] using ha

/-- Exact $1/\lambda$ form of the alternating binomial sum for
$\frac{(1)_{n,1/\lambda}}{n!}\lambda^{n-1}$ when $\lambda \neq 0$ and $n \ge 1$. -/
theorem descFactorial_div_factorial_mul_pow_eq_sum_degHarmonic_neg {lam : ℝ} (hlam : lam ≠ 0)
    {n : ℕ} (hn : 1 ≤ n) :
    degenerateDescFactorial (1 / lam) 1 n / (n.factorial : ℝ) * lam ^ (n - 1) =
      ∑ k ∈ Finset.Icc 1 n, (-1 : ℝ) ^ (n - k) * (n.choose k : ℝ) * degHarmonic (-lam) k := by
  rw [← degLogKernel_div_factorial_eq_sum_degHarmonic_neg lam hn,
    degLogKernel_eq_of_ne_zero hlam hn, mul_div_right_comm]

/-- Exact $1/\lambda$ binomial expansion of $H_{n,-\lambda}$ when $\lambda \neq 0$:
$H_{n,-\lambda} = \sum_{k=1}^n \binom{n}{k} \frac{(1)_{k,1/\lambda}}{k!} \lambda^{k-1}$. -/
theorem degHarmonic_neg_eq_sum_descFactorial_of_ne_zero {lam : ℝ} (hlam : lam ≠ 0) (n : ℕ) :
    degHarmonic (-lam) n =
      ∑ k ∈ Finset.Icc 1 n, (n.choose k : ℝ) *
        (degenerateDescFactorial (1 / lam) 1 k / (k.factorial : ℝ) * lam ^ (k - 1)) := by
  rw [degHarmonic_neg_eq_sum_degLogKernel]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [degLogKernel_eq_of_ne_zero hlam (Finset.mem_Icc.mp hk).1, mul_div_right_comm]

/-- Classical limit $\lim_{\lambda \to 0} H_{n,-\lambda} = H_n$ for all $n \in \mathbb{N}$. -/
theorem tendsto_degHarmonic_neg_zero (n : ℕ) :
    Tendsto (fun lam : ℝ ↦ degHarmonic (-lam) n) (𝓝 0) (𝓝 (harmonic n : ℝ)) := by
  have hcont : Continuous fun lam : ℝ ↦ degHarmonic (-lam) n :=
    (continuous_degHarmonic n).comp continuous_neg
  simpa only [neg_zero, degHarmonic_zero_left] using hcont.tendsto 0

/-- Real-valued classical binomial identity
$H_n = \sum_{k=1}^n \binom{n}{k} \frac{(-1)^{k-1}}{k}$ obtained at $\lambda = 0$. -/
theorem harmonic_cast_real_eq_sum_choose_neg_one_pow (n : ℕ) :
    (harmonic n : ℝ) =
      ∑ k ∈ Finset.Icc 1 n, (n.choose k : ℝ) * ((-1 : ℝ) ^ (k - 1) / (k : ℝ)) := by
  have h := degHarmonic_neg_eq_sum_degLogKernel 0 n
  rw [neg_zero, degHarmonic_zero_left] at h
  rw [h]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (Finset.mem_Icc.mp hk).1
  have hmf : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  rw [Nat.add_sub_cancel, degLogKernel_zero_succ, Nat.factorial_succ, Nat.cast_mul]
  field_simp [hmf]

/-- Rational classical binomial identity
$H_n = \sum_{k=1}^n \binom{n}{k} \frac{(-1)^{k-1}}{k}$ for all $n \in \mathbb{N}$. -/
theorem harmonic_eq_sum_choose_neg_one_pow (n : ℕ) :
    (harmonic n : ℚ) =
      ∑ k ∈ Finset.Icc 1 n, (n.choose k : ℚ) * ((-1 : ℚ) ^ (k - 1) / (k : ℚ)) := by
  apply Rat.cast_injective (α := ℝ)
  rw [harmonic_cast_real_eq_sum_choose_neg_one_pow]
  push_cast
  rfl

/-! ### 2. Binomial Reciprocity for `H_{n+1,-λ} / (n + 1)` -/

/-- Division-free finite-sum expression for $\frac{H_{n+1,-\lambda}}{n + 1}$, valid for all
$\lambda \in \mathbb{R}$ and $n \in \mathbb{N}$:
$\frac{H_{n+1,-\lambda}}{n + 1} = \sum_{m=0}^n \binom{n}{m}
\frac{\mathrm{degLogKernel}(\lambda, m + 1)}{(m + 1)^2 m!}$. -/
theorem degHarmonic_neg_succ_div_eq_sum_degLogKernel (lam : ℝ) (n : ℕ) :
    degHarmonic (-lam) (n + 1) / (n + 1 : ℝ) =
      ∑ m ∈ Finset.range (n + 1), (n.choose m : ℝ) *
        (degLogKernel lam (m + 1) / (((m + 1 : ℝ) ^ 2) * (m.factorial : ℝ))) := by
  rw [degHarmonic_neg_eq_sum_degLogKernel lam (n + 1), sum_Icc_one_succ_eq_sum_range,
    Finset.sum_div]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  have hn1 : (n + 1 : ℝ) ≠ 0 := by positivity
  have hm1 : (m + 1 : ℝ) ≠ 0 := by positivity
  have hmf : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  have hch : (n + 1 : ℝ) * (n.choose m : ℝ) = ((n + 1).choose (m + 1) : ℝ) * (m + 1 : ℝ) := by
    exact_mod_cast Nat.add_one_mul_choose_eq n m
  rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  field_simp [hn1, hm1, hmf]
  linear_combination -degLogKernel lam (m + 1) * hch

/-- Division-free binomial inversion expressing
$\frac{\mathrm{degLogKernel}(\lambda, n + 1)}{(n + 1)^2 n!}$ in terms of
$\frac{H_{m+1,-\lambda}}{m + 1}$ for all $\lambda \in \mathbb{R}$ and $n \in \mathbb{N}$. -/
theorem degLogKernel_succ_div_sq_mul_factorial_eq_sum (lam : ℝ) (n : ℕ) :
    degLogKernel lam (n + 1) / (((n + 1 : ℝ) ^ 2) * (n.factorial : ℝ)) =
      ∑ m ∈ Finset.range (n + 1),
        (-1 : ℝ) ^ (n - m) * (n.choose m : ℝ) * (degHarmonic (-lam) (m + 1) / (m + 1 : ℝ)) :=
  (binomial_inversion_ring_iff _ _).mpr (degHarmonic_neg_succ_div_eq_sum_degLogKernel lam) n

/-- Exact $1/\lambda$ finite-sum expression for $\frac{H_{n+1,-\lambda}}{n + 1}$ when
$\lambda \neq 0$:
$\frac{H_{n+1,-\lambda}}{n + 1} = \sum_{m=0}^n \binom{n}{m}
\frac{(1)_{m+1,1/\lambda}}{(m + 1)^2 m!} \lambda^m$. -/
theorem degHarmonic_neg_succ_div_eq_sum_descFactorial_of_ne_zero {lam : ℝ} (hlam : lam ≠ 0)
    (n : ℕ) :
    degHarmonic (-lam) (n + 1) / (n + 1 : ℝ) =
      ∑ m ∈ Finset.range (n + 1), (n.choose m : ℝ) *
        (degenerateDescFactorial (1 / lam) 1 (m + 1) /
          (((m + 1 : ℝ) ^ 2) * (m.factorial : ℝ)) * lam ^ m) := by
  rw [degHarmonic_neg_succ_div_eq_sum_degLogKernel]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [degLogKernel_eq_of_ne_zero hlam (by omega : 1 ≤ m + 1), Nat.add_sub_cancel,
    mul_div_right_comm]

/-- Exact $1/\lambda$ binomial-inversion identity for
$\frac{(1)_{n+1,1/\lambda}}{(n + 1)^2 n!} \lambda^n$ in terms of
$\frac{H_{m+1,-\lambda}}{m + 1}$ when $\lambda \neq 0$. -/
theorem descFactorial_succ_div_sq_mul_factorial_mul_pow_eq_sum {lam : ℝ} (hlam : lam ≠ 0) (n : ℕ) :
    degenerateDescFactorial (1 / lam) 1 (n + 1) /
        (((n + 1 : ℝ) ^ 2) * (n.factorial : ℝ)) * lam ^ n =
      ∑ m ∈ Finset.range (n + 1),
        (-1 : ℝ) ^ (n - m) * (n.choose m : ℝ) * (degHarmonic (-lam) (m + 1) / (m + 1 : ℝ)) := by
  rw [← degLogKernel_succ_div_sq_mul_factorial_eq_sum lam n,
    degLogKernel_eq_of_ne_zero hlam (by omega : 1 ≤ n + 1), Nat.add_sub_cancel, mul_div_right_comm]

/-! ### 3. Order-Step Recurrence and Weight-Zero Evaluation of `altDegHarmonicOrder` -/

/-- Difference-order recurrence
$(n + 1)\bigl(\overline{H}_{n+1,\lambda}(\alpha + 1) - \overline{H}_{n,\lambda}(\alpha + 1)\bigr)
= \overline{H}_{n+1,\lambda}(\alpha)$ for all $\lambda \in \mathbb{R}$ and
$\alpha, n \in \mathbb{N}$. -/
theorem mul_altDegHarmonicOrder_sub_pred (lam : ℝ) (α n : ℕ) :
    (n + 1 : ℝ) * (altDegHarmonicOrder lam (α + 1) (n + 1) - altDegHarmonicOrder lam (α + 1) n) =
      altDegHarmonicOrder lam α (n + 1) := by
  have hpad : altDegHarmonicOrder lam (α + 1) n =
      ∑ k ∈ Finset.Icc 1 (n + 1), (n.choose k : ℝ) *
        (degLogKernel lam k / (((k : ℝ) ^ (α + 1)) * ((k - 1).factorial : ℝ))) := by
    rw [Finset.sum_Icc_succ_top (Nat.succ_pos n), Nat.choose_succ_self, Nat.cast_zero, zero_mul,
      add_zero, ← altDegHarmonicOrder_def]
  rw [altDegHarmonicOrder_def lam (α + 1) (n + 1), hpad, altDegHarmonicOrder_def lam α (n + 1),
    ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' (Finset.mem_Icc.mp hk).1
  have hj1 : ((j + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have hjf : (j.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
  have hja : (((j + 1 : ℕ) : ℝ) ^ α) ≠ 0 := pow_ne_zero α hj1
  have hch : (n + 1 : ℝ) * (n.choose j : ℝ) =
      ((n + 1).choose (j + 1) : ℝ) * ((j + 1 : ℕ) : ℝ) := by
    exact_mod_cast Nat.add_one_mul_choose_eq n j
  have hsub : ((n + 1).choose (j + 1) : ℝ) - (n.choose (j + 1) : ℝ) = (n.choose j : ℝ) := by
    rw [Nat.choose_succ_succ n j, Nat.cast_add]; ring
  rw [Nat.add_sub_cancel, ← sub_mul, hsub, pow_succ]
  field_simp [hj1, hjf, hja]
  linear_combination degLogKernel lam (j + 1) * hch

/-- Summation recurrence $\overline{H}_{n,\lambda}(\alpha + 1) =
\sum_{m=1}^n \frac{\overline{H}_{m,\lambda}(\alpha)}{m}$ across orders $\alpha \in \mathbb{N}$. -/
theorem altDegHarmonicOrder_succ_eq_sum_div (lam : ℝ) (α n : ℕ) :
    altDegHarmonicOrder lam (α + 1) n =
      ∑ m ∈ Finset.Icc 1 n, altDegHarmonicOrder lam α m / (m : ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hn1 : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hstep : altDegHarmonicOrder lam (α + 1) (n + 1) - altDegHarmonicOrder lam (α + 1) n =
        altDegHarmonicOrder lam α (n + 1) / ((n + 1 : ℕ) : ℝ) := by
      rw [eq_div_iff hn1, mul_comm]
      simpa only [Nat.cast_add, Nat.cast_one] using mul_altDegHarmonicOrder_sub_pred lam α n
    rw [Finset.sum_Icc_succ_top (Nat.succ_pos n), ← ih]
    linarith

/-- Weight-zero evaluation $\overline{H}_{n,\lambda}(0) =
\left(\!\binom{\lambda + 1}{n - 1}\!\right)$ (`Ring.multichoose (lam + 1) (n - 1)`) for all
$\lambda \in \mathbb{R}$ and $n \ge 1$. -/
theorem altDegHarmonicOrder_zero_order (lam : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    altDegHarmonicOrder lam 0 n = Ring.multichoose (lam + 1) (n - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hm1 : (m + 1 : ℝ) ≠ 0 := by positivity
  rw [Nat.add_sub_cancel, ← mul_altDegHarmonicOrder_sub_pred lam 0 m, altDegHarmonicOrder_one_left,
    altDegHarmonicOrder_one_left, degHarmonic_succ (-lam) m, add_sub_cancel_left,
    Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, ← mul_div_assoc,
    mul_div_mul_left _ _ hm1, degPolylogKernel_div_factorial_eq_multichoose, sub_neg_eq_add,
    add_comm]

/-! ### 4. Binomial Reciprocity Between `altDegHarmonicOrder` and `degHarmonicOrder` -/

private lemma sum_Icc_sum_Icc_swap {M : Type*} [AddCommMonoid M] (n : ℕ) (F : ℕ → ℕ → M) :
    (∑ m ∈ Finset.Icc 1 n, ∑ k ∈ Finset.Icc 1 m, F m k) =
      ∑ k ∈ Finset.Icc 1 n, ∑ m ∈ Finset.Icc k n, F m k := by
  have hL : ∀ m ∈ Finset.Icc 1 n,
      (∑ k ∈ Finset.Icc 1 m, F m k) =
        ∑ k ∈ Finset.Icc 1 n, if k ≤ m then F m k else 0 := fun m hm ↦ by
    rw [Finset.mem_Icc] at hm; rw [← Finset.sum_filter]
    exact Finset.sum_congr
      (by ext k; simp only [Finset.mem_Icc, Finset.mem_filter]; omega) fun _ _ ↦ rfl
  have hR : ∀ k ∈ Finset.Icc 1 n,
      (∑ m ∈ Finset.Icc k n, F m k) =
        ∑ m ∈ Finset.Icc 1 n, if k ≤ m then F m k else 0 := fun k hk ↦ by
    rw [Finset.mem_Icc] at hk; rw [← Finset.sum_filter]
    exact Finset.sum_congr
      (by ext m; simp only [Finset.mem_Icc, Finset.mem_filter]; omega) fun _ _ ↦ rfl
  rw [Finset.sum_congr rfl hL, Finset.sum_comm]
  exact Finset.sum_congr rfl fun k hk ↦ (hR k hk).symm

private lemma sum_Icc_succ_choose_mul_neg_one_pow (n' k' : ℕ) (hk' : k' ≤ n') :
    (∑ m ∈ Finset.Icc (k' + 1) (n' + 1), ((n' + 1).choose m : ℤ) * (-1 : ℤ) ^ (m - 1)) =
      (-1 : ℤ) ^ k' * (n'.choose k' : ℤ) := by
  have hfull := Finset.sum_range_add_sum_Ico
    (fun m ↦ ((-1 : ℤ) ^ m * ((n' + 1).choose m : ℤ))) (by omega : k' + 1 ≤ n' + 2)
  rw [Int.alternating_sum_range_choose_eq_choose,
    Int.alternating_sum_range_choose_of_ne (Nat.succ_ne_zero n')] at hfull
  have hset : Finset.Icc (k' + 1) (n' + 1) = Finset.Ico (k' + 1) (n' + 2) := by
    ext m; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
  have hneg : ∑ m ∈ Finset.Icc (k' + 1) (n' + 1), ((n' + 1).choose m : ℤ) * (-1 : ℤ) ^ (m - 1) =
      -(∑ m ∈ Finset.Ico (k' + 1) (n' + 2), (-1 : ℤ) ^ m * ((n' + 1).choose m : ℤ)) := by
    rw [hset, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' ((Finset.mem_Ico.mp hm).1.trans' (Nat.succ_pos k'))
    rw [Nat.add_sub_cancel, pow_succ]; ring
  omega

/-- Finite-sum identity expressing $\frac{1}{n}\overline{H}_{n,\lambda}(\alpha - 1)$ as an
alternating binomial sum of $H_{m,\lambda}(\alpha)$ for all $\lambda \in \mathbb{R}$,
$\alpha \ge 1$, and $n \ge 1$:
$\frac{1}{n}\overline{H}_{n,\lambda}(\alpha - 1) =
\sum_{m=1}^n \binom{n}{m} (-1)^{m-1} H_{m,\lambda}(\alpha)$. -/
theorem one_div_mul_altDegHarmonicOrder_pred_eq_sum (lam : ℝ) {α n : ℕ}
    (hα : 1 ≤ α) (hn : 1 ≤ n) :
    (1 / (n : ℝ)) * altDegHarmonicOrder lam (α - 1) n =
      ∑ m ∈ Finset.Icc 1 n, (n.choose m : ℝ) * (-1 : ℝ) ^ (m - 1) * degHarmonicOrder lam α m := by
  obtain ⟨n', rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hexp :
      (∑ m ∈ Finset.Icc 1 (n' + 1),
          ((n' + 1).choose m : ℝ) * (-1 : ℝ) ^ (m - 1) * degHarmonicOrder lam α m) =
        ∑ m ∈ Finset.Icc 1 (n' + 1), ∑ k ∈ Finset.Icc 1 m,
          (((n' + 1).choose m : ℝ) * (-1 : ℝ) ^ (m - 1)) *
            (degPolylogKernel lam k / (((k : ℝ) ^ α) * ((k - 1).factorial : ℝ))) := by
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [degHarmonicOrder_def, Finset.mul_sum]
  rw [hexp, sum_Icc_sum_Icc_swap, altDegHarmonicOrder_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  obtain ⟨k', rfl⟩ := Nat.exists_eq_add_of_le' (Finset.mem_Icc.mp hk).1
  have hk' : k' ≤ n' := Nat.le_of_succ_le_succ (Finset.mem_Icc.mp hk).2
  have hsum : (∑ m ∈ Finset.Icc (k' + 1) (n' + 1),
      ((n' + 1).choose m : ℝ) * (-1 : ℝ) ^ (m - 1)) = (-1 : ℝ) ^ k' * (n'.choose k' : ℝ) := by
    exact_mod_cast sum_Icc_succ_choose_mul_neg_one_pow n' k' hk'
  have hch : (((n' + 1 : ℕ) : ℝ) * (n'.choose k' : ℝ)) =
      ((n' + 1).choose (k' + 1) : ℝ) * ((k' + 1 : ℕ) : ℝ) := by
    exact_mod_cast Nat.add_one_mul_choose_eq n' k'
  have hn1 : ((n' + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have hk1 : ((k' + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have hkf : (k'.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k')
  have hpow : (((k' + 1 : ℕ) : ℝ) ^ α) = (((k' + 1 : ℕ) : ℝ) ^ (α - 1)) * ((k' + 1 : ℕ) : ℝ) := by
    conv_lhs => rw [← Nat.sub_add_cancel hα, pow_succ]
  have hka : (((k' + 1 : ℕ) : ℝ) ^ (α - 1)) ≠ 0 := pow_ne_zero _ hk1
  have hsq : (-1 : ℝ) ^ k' * (-1 : ℝ) ^ k' = 1 := by rw [← mul_pow]; norm_num
  rw [← Finset.sum_mul, hsum, Nat.add_sub_cancel,
    degLogKernel_eq_neg_one_pow_mul_degPolylogKernel lam (by omega : 1 ≤ k' + 1),
    Nat.add_sub_cancel, hpow]
  field_simp [hn1, hk1, hkf, hka, hsq]
  linear_combination degPolylogKernel lam (k' + 1) * hch.symm

/-- Sign-multiplied form $(-1)^{n-1}\frac{\overline{H}_{n,\lambda}(\alpha - 1)}{n} =
\sum_{m=1}^n H_{m,\lambda}(\alpha) (-1)^{n-m} \binom{n}{m}$ for all $\lambda \in \mathbb{R}$,
$\alpha \ge 1$, and $n \ge 1$. -/
theorem neg_one_pow_mul_altDegHarmonicOrder_div_eq_sum (lam : ℝ) {α n : ℕ}
    (hα : 1 ≤ α) (hn : 1 ≤ n) :
    (-1 : ℝ) ^ (n - 1) * (altDegHarmonicOrder lam (α - 1) n / (n : ℝ)) =
      ∑ m ∈ Finset.Icc 1 n, degHarmonicOrder lam α m * (-1 : ℝ) ^ (n - m) * (n.choose m : ℝ) := by
  have hLHS : (-1 : ℝ) ^ (n - 1) * (altDegHarmonicOrder lam (α - 1) n / (n : ℝ)) =
      (-1 : ℝ) ^ (n - 1) * ((1 / (n : ℝ)) * altDegHarmonicOrder lam (α - 1) n) := by ring
  rw [hLHS, one_div_mul_altDegHarmonicOrder_pred_eq_sum lam hα hn, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  obtain ⟨hm1, hmn⟩ := Finset.mem_Icc.mp hm
  have hpow : (-1 : ℝ) ^ (n - 1) * (-1 : ℝ) ^ (m - 1) = (-1 : ℝ) ^ (n - m) := by
    have hsplit : n - 1 = (n - m) + (m - 1) := by omega
    have hsq : (-1 : ℝ) ^ (m - 1) * (-1 : ℝ) ^ (m - 1) = 1 := by rw [← mul_pow]; norm_num
    rw [hsplit, pow_add, mul_assoc, hsq, mul_one]
  calc
    (-1 : ℝ) ^ (n - 1) * ((n.choose m : ℝ) * (-1 : ℝ) ^ (m - 1) * degHarmonicOrder lam α m)
      = degHarmonicOrder lam α m * ((-1 : ℝ) ^ (n - 1) * (-1 : ℝ) ^ (m - 1)) *
          (n.choose m : ℝ) := by ring
    _ = degHarmonicOrder lam α m * (-1 : ℝ) ^ (n - m) * (n.choose m : ℝ) := by rw [hpow]

/-- Binomial-inversion identity expressing $H_{n,\lambda}(\alpha)$ in terms of
$\frac{\overline{H}_{m,\lambda}(\alpha - 1)}{m}$ for all $\lambda \in \mathbb{R}$, $\alpha \ge 1$,
and $n \in \mathbb{N}$:
$H_{n,\lambda}(\alpha) =
\sum_{m=1}^n \frac{\overline{H}_{m,\lambda}(\alpha - 1)}{m} \binom{n}{m} (-1)^{m-1}$. -/
theorem degHarmonicOrder_eq_sum_altDegHarmonicOrder_pred_div (lam : ℝ) {α : ℕ}
    (hα : 1 ≤ α) (n : ℕ) :
    degHarmonicOrder lam α n =
      ∑ m ∈ Finset.Icc 1 n,
        (altDegHarmonicOrder lam (α - 1) m / (m : ℝ)) * (n.choose m : ℝ) * (-1 : ℝ) ^ (m - 1) := by
  let a : ℕ → ℝ := fun m ↦ (-1 : ℝ) ^ (m - 1) * (altDegHarmonicOrder lam (α - 1) m / (m : ℝ))
  let b : ℕ → ℝ := fun m ↦ degHarmonicOrder lam α m
  have ha : ∀ k, a k = ∑ m ∈ Finset.Icc 1 k, (-1 : ℝ) ^ (k - m) * (k.choose m : ℝ) * b m := by
    intro k
    cases k with
    | zero => simp [a]
    | succ k =>
      change (-1 : ℝ) ^ ((k + 1) - 1) *
          (altDegHarmonicOrder lam (α - 1) (k + 1) / ((k + 1 : ℕ) : ℝ)) =
        ∑ m ∈ Finset.Icc 1 (k + 1),
          (-1 : ℝ) ^ (k + 1 - m) * ((k + 1).choose m : ℝ) * degHarmonicOrder lam α m
      rw [neg_one_pow_mul_altDegHarmonicOrder_div_eq_sum lam hα (by omega : 1 ≤ k + 1)]
      exact Finset.sum_congr rfl fun m _ ↦ by ring
  have hb : degHarmonicOrder lam α n = ∑ m ∈ Finset.Icc 1 n, (n.choose m : ℝ) * a m :=
    (binomial_inversion_Icc_one_iff (a := a) (b := b)
      (by simp [a]) (degHarmonicOrder_zero _ _)).mp ha n
  rw [hb]
  exact Finset.sum_congr rfl fun m _ ↦ by dsimp [a]; ring

/-- Order-$2$ sign-multiplied identity
$(-1)^{n-1} \frac{1}{n} H_{n,-\lambda} = \sum_{m=1}^n (-1)^{n-m} \binom{n}{m} H_{m,\lambda}(2)$
for all $\lambda \in \mathbb{R}$ and $n \ge 1$. -/
theorem neg_one_pow_div_mul_degHarmonic_neg_eq_sum (lam : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    (-1 : ℝ) ^ (n - 1) * (1 / (n : ℝ)) * degHarmonic (-lam) n =
      ∑ m ∈ Finset.Icc 1 n, (-1 : ℝ) ^ (n - m) * (n.choose m : ℝ) * degHarmonicOrder lam 2 m := by
  have h := neg_one_pow_mul_altDegHarmonicOrder_div_eq_sum lam (by decide : 1 ≤ 2) hn
  simp only [Nat.reduceSub, altDegHarmonicOrder_one_left] at h
  calc
    (-1 : ℝ) ^ (n - 1) * (1 / (n : ℝ)) * degHarmonic (-lam) n
      = (-1 : ℝ) ^ (n - 1) * (degHarmonic (-lam) n / (n : ℝ)) := by ring
    _ = ∑ m ∈ Finset.Icc 1 n,
          degHarmonicOrder lam 2 m * (-1 : ℝ) ^ (n - m) * (n.choose m : ℝ) := h
    _ = ∑ m ∈ Finset.Icc 1 n,
          (-1 : ℝ) ^ (n - m) * (n.choose m : ℝ) * degHarmonicOrder lam 2 m :=
        Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Order-$2$ finite-sum identity $\frac{1}{n} H_{n,-\lambda} =
\sum_{m=1}^n \binom{n}{m} (-1)^{m-1} H_{m,\lambda}(2)$ for all $\lambda \in \mathbb{R}$ and
$n \ge 1$. -/
theorem one_div_mul_degHarmonic_neg_eq_sum_degHarmonicOrder_two (lam : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    (1 / (n : ℝ)) * degHarmonic (-lam) n =
      ∑ m ∈ Finset.Icc 1 n, (n.choose m : ℝ) * (-1 : ℝ) ^ (m - 1) * degHarmonicOrder lam 2 m := by
  simpa only [Nat.reduceSub, altDegHarmonicOrder_one_left] using
    one_div_mul_altDegHarmonicOrder_pred_eq_sum lam (by decide : 1 ≤ 2) hn

/-- Order-$2$ binomial-inversion identity
$H_{n,\lambda}(2) = \sum_{m=1}^n \binom{n}{m} (-1)^{m-1} \frac{H_{m,-\lambda}}{m}$ for all
$\lambda \in \mathbb{R}$ and $n \in \mathbb{N}$. -/
theorem degHarmonicOrder_two_eq_sum_degHarmonic_neg_div (lam : ℝ) (n : ℕ) :
    degHarmonicOrder lam 2 n =
      ∑ m ∈ Finset.Icc 1 n,
        (n.choose m : ℝ) * (-1 : ℝ) ^ (m - 1) * (degHarmonic (-lam) m / (m : ℝ)) := by
  have h := degHarmonicOrder_eq_sum_altDegHarmonicOrder_pred_div lam (by decide : 1 ≤ 2) n
  simp only [Nat.reduceSub, altDegHarmonicOrder_one_left] at h
  rw [h]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-! ### 5. Closed-Form Identities for `degHyperharmonic` via Generalized Binomial Coefficients -/

private lemma factorial_mul_choose_eq_degenerateDescFactorial (x : ℝ) (k : ℕ) :
    (k.factorial : ℝ) * Ring.choose x k = degenerateDescFactorial 1 x k := by
  rw [← nsmul_eq_mul, ← Ring.descPochhammer_eq_factorial_smul_choose,
    degenerateDescFactorial_one_left]
  induction k with
  | zero => simp
  | succ k ih =>
    rw [descPochhammer_succ_right, descPochhammer_succ_right, Polynomial.smeval_mul,
      Polynomial.eval_mul, ih, Polynomial.smeval_sub, Polynomial.smeval_X,
      Polynomial.smeval_natCast]
    simp

private lemma continuous_degenerateDescFactorial_one (m : ℕ) :
    Continuous fun x : ℝ ↦ degenerateDescFactorial 1 x m := by
  induction m with
  | zero => simp [continuous_const]
  | succ m ih =>
    simp_rw [degenerateDescFactorial_succ]
    exact ih.mul (continuous_id.sub continuous_const)

private lemma continuous_ring_choose (k : ℕ) : Continuous fun x : ℝ ↦ Ring.choose x k := by
  have hkf : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have heq : (fun x : ℝ ↦ Ring.choose x k) =
      fun x : ℝ ↦ degenerateDescFactorial 1 x k / (k.factorial : ℝ) := funext fun x ↦ by
    rw [← factorial_mul_choose_eq_degenerateDescFactorial x k, mul_div_cancel_left₀ _ hkf]
  rw [heq]
  exact (continuous_degenerateDescFactorial_one k).div_const _

/-- Closed-form evaluation of $H_{n,\lambda}$ for $\lambda \neq 0$ in terms of the generalized
binomial coefficient $\binom{\lambda - 1}{n}$:
$H_{n,\lambda} = \frac{1 - (-1)^n \binom{\lambda - 1}{n}}{\lambda}$. -/
theorem degHarmonic_eq_one_sub_choose_div {lam : ℝ} (hlam : lam ≠ 0) (n : ℕ) :
    degHarmonic lam n = (1 - (-1 : ℝ) ^ n * Ring.choose (lam - 1) n) / lam := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hstep : Ring.choose lam (n + 1) =
        Ring.choose (lam - 1) n + Ring.choose (lam - 1) (n + 1) := by
      simpa only [sub_add_cancel] using Ring.choose_succ_succ (lam - 1) n
    rw [degHarmonic_succ, ih,
      degPolylogKernel_eq_neg_one_pow_mul_degLogKernel lam (by omega : 1 ≤ n + 1),
      Nat.add_sub_cancel, mul_div_assoc, degLogKernel_div_factorial_eq_choose hlam n, hstep,
      pow_succ]
    field_simp [hlam]
    ring

/-- Closed-form evaluation of $H_{n,\lambda}^{(k + 1)}$ for $\lambda \neq 0$ and all
$k, n \in \mathbb{N}$:
$H_{n,\lambda}^{(k + 1)} =
\frac{\binom{n + k}{n} - (-1)^n \binom{\lambda - (k + 1)}{n}}{\lambda}$. -/
theorem degHyperharmonic_succ_eq_sub_choose_div {lam : ℝ} (hlam : lam ≠ 0) (k n : ℕ) :
    degHyperharmonic (k + 1) lam n =
      (((n + k).choose n : ℝ) - (-1 : ℝ) ^ n * Ring.choose (lam - (k + 1 : ℝ)) n) / lam := by
  induction k generalizing n with
  | zero =>
    simpa only [Nat.add_zero, Nat.choose_self, Nat.cast_one, Nat.cast_zero, zero_add,
      degHyperharmonic_one_left] using degHarmonic_eq_one_sub_choose_div hlam n
  | succ k ih_k =>
    induction n with
    | zero => simp
    | succ n ih_n =>
      have h1 : n + (k + 1) = n + k + 1 := by omega
      have h2 : n + 1 + k = n + k + 1 := by omega
      have h3 : n + 1 + (k + 1) = n + k + 2 := by omega
      have hch_nat : (((n + k + 1).choose n : ℝ) + ((n + k + 1).choose (n + 1) : ℝ)) =
          ((n + k + 2).choose (n + 1) : ℝ) := by
        rw [← Nat.cast_add, Nat.choose_succ_succ (n + k + 1) n]
      have hch_ring : Ring.choose (lam - (k + 1 : ℝ)) (n + 1) =
          Ring.choose (lam - ((k + 1 : ℕ) + 1 : ℝ)) n +
            Ring.choose (lam - ((k + 1 : ℕ) + 1 : ℝ)) (n + 1) := by
        have harg : (lam - ((k + 1 : ℕ) + 1 : ℝ)) + 1 = lam - (k + 1 : ℝ) := by push_cast; ring
        simpa only [harg] using Ring.choose_succ_succ (lam - ((k + 1 : ℕ) + 1 : ℝ)) n
      rw [degHyperharmonic_succ_right (k + 1) lam n, ih_n, ih_k (n + 1), h1, h2, h3, hch_ring,
        pow_succ]
      field_simp [hlam]
      linear_combination hch_nat

/-- Upper-negation reflection $\binom{k - \lambda}{k} = (-1)^k \binom{\lambda - 1}{k}$ for all
$\lambda \in \mathbb{R}$ and $k \in \mathbb{N}$. -/
theorem choose_natCast_sub_self_eq (lam : ℝ) (k : ℕ) :
    Ring.choose ((k : ℝ) - lam) k = (-1 : ℝ) ^ k * Ring.choose (lam - 1) k := by
  have hkf : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  apply mul_left_cancel₀ hkf
  rw [factorial_mul_choose_eq_degenerateDescFactorial, ← mul_assoc,
    mul_comm (k.factorial : ℝ) ((-1 : ℝ) ^ k), mul_assoc,
    factorial_mul_choose_eq_degenerateDescFactorial, pow_mul_degenerateDescFactorial]
  have h1 : (-1 : ℝ) * 1 = -1 := by ring
  have h2 : (-1 : ℝ) * (lam - 1) = 1 - lam := by ring
  rw [h1, h2, degenerateDescFactorial_def, degenerateDescFactorial_def,
    ← Finset.prod_range_reflect]
  refine Finset.prod_congr rfl fun j hj ↦ ?_
  have hlt : j < k := Finset.mem_range.mp hj
  have hsub : ((k - 1 - j : ℕ) : ℝ) = (k : ℝ) - 1 - (j : ℝ) := by
    rw [Nat.cast_sub (by omega : j ≤ k - 1), Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
  rw [hsub]; ring

/-- Nonvanishing characterization for $\binom{\lambda - 1}{k}$:
$\binom{\lambda - 1}{k} \neq 0$ if and only if $\lambda \notin \{1, \dots, k\}$. -/
theorem choose_sub_one_ne_zero_iff (lam : ℝ) (k : ℕ) :
    Ring.choose (lam - 1) k ≠ 0 ↔ ∀ j ∈ Finset.Icc 1 k, lam ≠ (j : ℝ) := by
  have hkf : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  rw [← mul_ne_zero_iff_left hkf, factorial_mul_choose_eq_degenerateDescFactorial,
    degenerateDescFactorial_def, Finset.prod_ne_zero_iff]
  constructor
  · intro h j hj
    obtain ⟨hj1, hjk⟩ := Finset.mem_Icc.mp hj
    have hmem : j - 1 ∈ Finset.range k := Finset.mem_range.mpr (by omega)
    have hne := h (j - 1) hmem
    have hcast : ((j - 1 : ℕ) : ℝ) = (j : ℝ) - 1 := by rw [Nat.cast_sub hj1, Nat.cast_one]
    intro hEq
    apply hne
    rw [hcast, hEq]; ring
  · intro h i hi
    have hik : i < k := Finset.mem_range.mp hi
    have hmem : i + 1 ∈ Finset.Icc 1 k := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have hne := h (i + 1) hmem
    intro hEq
    apply hne
    push_cast
    linarith

/-- Nonvanishing characterization for $\binom{k - \lambda}{k}$:
$\binom{k - \lambda}{k} \neq 0$ if and only if $\lambda \notin \{1, \dots, k\}$. -/
theorem choose_natCast_sub_self_ne_zero_iff (lam : ℝ) (k : ℕ) :
    Ring.choose ((k : ℝ) - lam) k ≠ 0 ↔ ∀ j ∈ Finset.Icc 1 k, lam ≠ (j : ℝ) := by
  have hsign : (-1 : ℝ) ^ k ≠ 0 := pow_ne_zero k (by norm_num)
  rw [choose_natCast_sub_self_eq, mul_ne_zero_iff_left hsign, choose_sub_one_ne_zero_iff]

/-- Unconditional polynomial-form identity
$\binom{k - \lambda}{k} H_{n,\lambda}^{(k + 1)} =
\binom{n + k}{k} (H_{n + k, \lambda} - H_{k, \lambda})$, valid for all $\lambda \in \mathbb{R}$
and $k, n \in \mathbb{N}$ (including $\lambda = 0$ and the integer zeros
$\lambda \in \{1, \dots, k\}$). -/
theorem choose_mul_degHyperharmonic_succ_eq (k : ℕ) (lam : ℝ) (n : ℕ) :
    Ring.choose ((k : ℝ) - lam) k * degHyperharmonic (k + 1) lam n =
      ((n + k).choose k : ℝ) * (degHarmonic lam (n + k) - degHarmonic lam k) := by
  have hcontL : Continuous fun x : ℝ ↦
      Ring.choose ((k : ℝ) - x) k * degHyperharmonic (k + 1) x n :=
    ((continuous_ring_choose k).comp (continuous_const.sub continuous_id)).mul
      (continuous_degHyperharmonic (k + 1) n)
  have hcontR : Continuous fun x : ℝ ↦
      ((n + k).choose k : ℝ) * (degHarmonic x (n + k) - degHarmonic x k) :=
    continuous_const.mul ((continuous_degHarmonic (n + k)).sub (continuous_degHarmonic k))
  refine eq_of_continuous_of_ne_zero hcontL hcontR (fun x hx ↦ ?_) lam
  have habs : ((n + k).choose k : ℝ) * Ring.choose (x - 1) (n + k) =
      Ring.choose (x - 1) k * Ring.choose (x - (k + 1 : ℝ)) n := by
    have harg : (x - (k + 1 : ℝ)) + (k : ℝ) = x - 1 := by ring
    simpa only [nsmul_eq_mul, harg] using Ring.choose_add_smul_choose (x - (k + 1 : ℝ)) n k
  have hsymm : ((n + k).choose n : ℝ) = ((n + k).choose k : ℝ) := by
    rw [Nat.choose_symm_add]
  rw [choose_natCast_sub_self_eq, degHyperharmonic_succ_eq_sub_choose_div hx k n, hsymm,
    degHarmonic_eq_one_sub_choose_div hx (n + k), degHarmonic_eq_one_sub_choose_div hx k,
    pow_add]
  field_simp [hx]
  linear_combination (-1 : ℝ) ^ k * (-1 : ℝ) ^ n * habs

/-- Closed-form expression for $H_{n,\lambda}^{(k + 1)}$ via $\binom{\lambda - 1}{k}$ away from
$\lambda \in \{1, \dots, k\}$:
$H_{n,\lambda}^{(k + 1)} = \frac{(-1)^k}{\binom{\lambda - 1}{k}} \binom{n + k}{k}
(H_{n + k, \lambda} - H_{k, \lambda})$. -/
theorem degHyperharmonic_succ_eq_neg_one_pow_div_choose (k : ℕ) {lam : ℝ}
    (hlam : ∀ j ∈ Finset.Icc 1 k, lam ≠ (j : ℝ)) (n : ℕ) :
    degHyperharmonic (k + 1) lam n =
      (-1 : ℝ) ^ k / Ring.choose (lam - 1) k * ((n + k).choose k : ℝ) *
        (degHarmonic lam (n + k) - degHarmonic lam k) := by
  have hch_ne : Ring.choose (lam - 1) k ≠ 0 := (choose_sub_one_ne_zero_iff lam k).mpr hlam
  have hsign : (-1 : ℝ) ^ k * (-1 : ℝ) ^ k = 1 := by rw [← mul_pow]; norm_num
  have hmul := choose_mul_degHyperharmonic_succ_eq k lam n
  rw [choose_natCast_sub_self_eq] at hmul
  field_simp [hch_ne]
  linear_combination (-1 : ℝ) ^ k * hmul -
    Ring.choose (lam - 1) k * degHyperharmonic (k + 1) lam n * hsign

/-- Closed-form expression for $H_{n,\lambda}^{(k + 1)}$ via $\binom{k - \lambda}{k}$ away from
$\lambda \in \{1, \dots, k\}$:
$H_{n,\lambda}^{(k + 1)} = \frac{\binom{n + k}{k}}{\binom{k - \lambda}{k}}
(H_{n + k, \lambda} - H_{k, \lambda})$. -/
theorem degHyperharmonic_succ_eq_choose_div_choose (k : ℕ) {lam : ℝ}
    (hlam : ∀ j ∈ Finset.Icc 1 k, lam ≠ (j : ℝ)) (n : ℕ) :
    degHyperharmonic (k + 1) lam n =
      ((n + k).choose k : ℝ) / Ring.choose ((k : ℝ) - lam) k *
        (degHarmonic lam (n + k) - degHarmonic lam k) := by
  have hch_ne : Ring.choose ((k : ℝ) - lam) k ≠ 0 :=
    (choose_natCast_sub_self_ne_zero_iff lam k).mpr hlam
  have hmul := choose_mul_degHyperharmonic_succ_eq k lam n
  field_simp [hch_ne]
  linear_combination hmul

/-- Closed-form expression for $H_{n,\lambda}^{(r)}$ ($r \ge 1$) away from
$\lambda \in \{1, \dots, r - 1\}$:
$H_{n,\lambda}^{(r)} = \frac{(-1)^{r - 1}}{\binom{\lambda - 1}{r - 1}} \binom{n + r - 1}{n}
(H_{n + r - 1, \lambda} - H_{r - 1, \lambda})$. -/
theorem degHyperharmonic_eq_neg_one_pow_div_choose {r : ℕ} (hr : 1 ≤ r) {lam : ℝ}
    (hlam : ∀ j ∈ Finset.Icc 1 (r - 1), lam ≠ (j : ℝ)) (n : ℕ) :
    degHyperharmonic r lam n =
      (-1 : ℝ) ^ (r - 1) / Ring.choose (lam - 1) (r - 1) * ((n + r - 1).choose n : ℝ) *
        (degHarmonic lam (n + r - 1) - degHarmonic lam (r - 1)) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hr
  have hadd : n + (k + 1) - 1 = n + k := by omega
  rw [Nat.add_sub_cancel, hadd, Nat.choose_symm_add]
  exact degHyperharmonic_succ_eq_neg_one_pow_div_choose k hlam n

/-- Pole-sharpness witness at $k = 1$, $\lambda = 1$, $n = 1$: when $\lambda = 1 \in \{1\}$, both
$\binom{\lambda - 1}{1}$ and $H_{2,1} - H_{1,1}$ vanish, whereas $H_{1,1}^{(2)} = 1 \neq 0$. -/
theorem degHyperharmonic_pole_witness :
    Ring.choose ((1 : ℝ) - 1) 1 = 0 ∧
    degHarmonic 1 2 - degHarmonic 1 1 = 0 ∧
    degHyperharmonic 2 1 1 = 1 := by
  refine ⟨by simp, ?_, ?_⟩
  · rw [degHarmonic_succ 1 1, degPolylogKernel_succ_succ 1 0, degPolylogKernel_one]
    norm_num
  · rw [degHyperharmonic_succ_left, Finset.Icc_self, Finset.sum_singleton,
      degHyperharmonic_one_left, degHarmonic_one]

/-- Non-vacuity witness instantiating the combinatorial identities at the non-degenerate parameter
$\lambda = 3$ (avoiding the poles $\{1, 2\}$ for $r = 3$) and $n = 2$. -/
theorem combinatorialIdentities_witness :
    degHarmonic (-3) 2 = 3 ∧
    altDegHarmonicOrder 3 0 2 = 4 ∧
    degHarmonicOrder 3 2 2 = 1 / 2 ∧
    degHyperharmonic 3 3 2 = 2 ∧
    (∀ j ∈ Finset.Icc (1 : ℕ) 2, (3 : ℝ) ≠ (j : ℝ)) := by
  have hp2 : degPolylogKernel (-3) 2 = 4 := by
    rw [degPolylogKernel_succ_succ (-3) 0, degPolylogKernel_one]; norm_num
  have hp3_2 : degPolylogKernel 3 2 = -2 := by
    rw [degPolylogKernel_succ_succ 3 0, degPolylogKernel_one]; norm_num
  have hp3_3 : degPolylogKernel 3 3 = 2 := by
    rw [degPolylogKernel_succ_succ 3 1, hp3_2]; norm_num
  have hne : ∀ j ∈ Finset.Icc (1 : ℕ) 2, (3 : ℝ) ≠ (j : ℝ) := by
    intro j hj
    have hj_lt : j < 3 := Nat.lt_succ_of_le (Finset.mem_Icc.mp hj).2
    exact ne_of_gt (by exact_mod_cast hj_lt)
  refine ⟨?_, ?_, ?_, ?_, hne⟩
  · rw [degHarmonic_succ (-3) 1, degHarmonic_one, hp2]; norm_num
  · rw [altDegHarmonicOrder_zero_order 3 (by decide : 1 ≤ 2), show 2 - 1 = 1 from rfl,
      Ring.multichoose_one_right]; norm_num
  · rw [degHarmonicOrder_succ 3 2 1, degHarmonicOrder_one_right, hp3_2]; norm_num
  · have hh2 : degHarmonic 3 2 = 0 := by
      rw [degHarmonic_succ 3 1, degHarmonic_one, hp3_2]; norm_num
    have hh3 : degHarmonic 3 3 = 1 / 3 := by
      rw [degHarmonic_succ 3 2, hh2, hp3_3]; norm_num
    have hh4 : degHarmonic 3 4 = 1 / 3 := by
      have hp3_4 : degPolylogKernel 3 4 = 0 := by
        rw [degPolylogKernel_succ_succ 3 2, hp3_3]; norm_num
      rw [degHarmonic_succ 3 3, hh3, hp3_4]; norm_num
    have hch2 : Ring.choose ((3 : ℝ) - 1) 2 = 1 := by
      have h31 : (3 : ℝ) - 1 = ((2 : ℕ) : ℝ) := by norm_num
      rw [h31, Ring.choose_natCast]; norm_num
    have hch4 : Nat.choose (2 + 2) 2 = 6 := by decide
    rw [degHyperharmonic_succ_eq_neg_one_pow_div_choose 2 hne 2, hh4, hh2, hch2, hch4]
    norm_num

end Papers.arxiv_2308_00901

end
