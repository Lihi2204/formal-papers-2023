module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ahmet Daşdemir and Ahmet Emin, "Fibonacci or Lucas numbers that are products of two Lucas numbers
or two Fibonacci numbers", arXiv:2312.02577 (v1), https://arxiv.org/abs/2312.02577. Original paper
copyright (c) 2023 Ahmet Daşdemir and Ahmet Emin, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.NumberTheory.DiophantineApproximation.MatveevLaurent
public import Papers.arxiv_2312_02577.BakerDavenport
public import Papers.arxiv_2312_02577.LucasNumber
public import TauCeti.NumberTheory.Height.MahlerMeasure

import PaperLib.NumberTheory.Transcendental.ApproximationLattice
import PaperLib.NumberTheory.Zsqrtd.PellUnitHeight
import TauCeti.NumberTheory.Height.Absolute

/-!
# Sections 1–2: Binet Formulas, Matveev's Theorem, Dujella–Pethö Lemma, and Exponential Bounds

This module formalizes Sections 1 and 2 of Ahmet Daşdemir and Ahmet Emin, *Fibonacci or Lucas
numbers that are products of two Lucas numbers or two Fibonacci numbers* (`arXiv:2312.02577v1`),
together with concrete counterexamples on genuine carriers for every statement discrepancy in
Section 2 and the quadratic field and logarithmic-height evaluations over $\mathbb{Q}(\sqrt{5})$
used in Section 3:

* **Section 1 (Binet formulas and characteristic roots)**: characteristic polynomial identities
  $\alpha^2 - \alpha - 1 = 0$ and $\beta^2 - \beta - 1 = 0$ for $\alpha = (1 + \sqrt{5}) / 2$
  (`Real.goldenRatio`) and $\beta = (1 - \sqrt{5}) / 2$ (`Real.goldenConj`), together with Binet's
  formulas $F_n = (\alpha^n - \beta^n) / (\alpha - \beta)$ and $L_n = \alpha^n + \beta^n$ for all
  $n \in \mathbb{N}$.
* **Section 2 (Absolute logarithmic height and Matveev's lower bound)**: exact identification of
  `NumberField.absLogHeight₁` with the conjugate-sum formula
  $h(\eta) = \frac{1}{d}(\log |a_0| + \sum_{i=1}^d \log \max\{|\eta^{(i)}|, 1\})$ via the
  primitive integer minimal polynomial, Matveev's explicit lower bound for real multiplicative
  linear forms with integer exponents, and an explicit counterexample over $\mathbb{Q}$ showing
  that rational exponents $b_j \in \mathbb{Q} \setminus \{0\}$ with $B = \max_j |b_j|$ violate
  the fixed lower bound.
* **Section 2 (Dujella–Pethö reduction lemma)**: refutation of the inconsistent simultaneous
  irrationality/rationality hypothesis on $\tau$, concrete quadratic counterexample at
  $\tau = \sqrt{2}$ when $0 \le m$ (or $|m| \le M$) is omitted, and sharp repaired one-sided and
  two-sided convergent reduction lemmas.
* **Section 2 (Golden-ratio and conjugate-power bounds for $F_n$ and $L_n$)**: global validity of
  $\alpha^{n-1} \le L_n \le 2\alpha^n$ (and the three valid half-bounds) for all $n \in \mathbb{N}$,
  explicit $n = 0$ counterexamples to $\alpha^{n-2} \le F_n$, $|\beta|^{-(n-2)} \le F_n$, and
  $L_n \le |\beta|^{-(n+1)}$, and the full four-part inequality bundle for all $n \ge 1$.
* **Section 2 (Exponential proximity lemma)**: explicit $x = 0$ counterexample to the strict
  inequality $|x| < 2|e^x - 1|$ on $(-1/2, 1/2)$, the non-strict bound $|x| \le 2|e^x - 1|$ on all
  of $(-1/2, 1/2)$, and the sharp strict inequality $|x| < 2|e^x - 1|$ for all nonzero
  $x \in (-1/2, 1/2)$.
* **Quadratic field $\mathbb{Q}(\sqrt{5})$ and height evaluations**: degree
  $[\mathbb{Q}(\sqrt{5}) : \mathbb{Q}] = 2$, membership of $\sqrt{5}$, $\alpha$, $\beta$, $|\beta|$,
  $\sqrt{5} n$, and $n / \sqrt{5}$, exact heights $h(\alpha) = h(|\beta|) = \frac{1}{2}\log\alpha$,
  $h(\sqrt{5}) = \log\sqrt{5}$, and $h(\sqrt{5} L_m) = \log(\sqrt{5} L_m)$, height upper bound for
  $c / \sqrt{5}$, and specialization of Matveev's lower bound to $\mathbb{Q}(\sqrt{5})$.

## Main declarations

* `Papers.arxiv_2312_02577.goldenRatio_sq_sub_self_sub_one`,
  `Papers.arxiv_2312_02577.goldenConj_sq_sub_self_sub_one`,
  `Papers.arxiv_2312_02577.binet_fib_eq`,
  `Papers.arxiv_2312_02577.binet_lucas_eq`: characteristic polynomial roots and Binet's
  formulas.
* `Papers.arxiv_2312_02577.absLogHeight₁_eq_primitiveMinpoly_sum_aroots`,
  `Papers.arxiv_2312_02577.isAlgebraic_rat_coe_intermediateField`,
  `Papers.arxiv_2312_02577.matveev_theorem_real_field`,
  `Papers.arxiv_2312_02577.matveev_theorem_real_field_of_ne_zero`,
  `Papers.arxiv_2312_02577.exists_rat_exp_matveev_counterexample`: conjugate-sum formula for
  `NumberField.absLogHeight₁`, Matveev's lower bound over real number fields, and rational-exponent
  counterexample.
* `Papers.arxiv_2312_02577.irrational_and_mem_range_ratCast_false`,
  `Papers.arxiv_2312_02577.dujella_petho_missing_nonneg_counterexample`,
  `Papers.arxiv_2312_02577.exists_neg_int_dujella_petho_solution`,
  `Papers.arxiv_2312_02577.dujella_petho_lemma_repaired`,
  `Papers.arxiv_2312_02577.dujella_petho_abs_lemma_repaired`,
  `Papers.arxiv_2312_02577.dujella_petho_lt_log_div`: Dujella–Pethö discrepancies and sharp
  repaired convergent reduction lemmas.
* `Papers.arxiv_2312_02577.goldenRatio_bounds_lucas_all`,
  `Papers.arxiv_2312_02577.fib_le_goldenRatio_zpow_sub_one_all`,
  `Papers.arxiv_2312_02577.fib_le_abs_goldenConj_zpow_all`,
  `Papers.arxiv_2312_02577.abs_goldenConj_zpow_le_lucas_all`,
  `Papers.arxiv_2312_02577.not_fib_zero_ge_goldenRatio_zpow_neg_two`,
  `Papers.arxiv_2312_02577.not_fib_zero_ge_abs_goldenConj_zpow_two`,
  `Papers.arxiv_2312_02577.not_lucas_zero_le_abs_goldenConj_zpow_neg_one`,
  `Papers.arxiv_2312_02577.fib_goldenRatio_bounds`,
  `Papers.arxiv_2312_02577.fib_abs_goldenConj_bounds`,
  `Papers.arxiv_2312_02577.lucas_abs_goldenConj_bounds`,
  `Papers.arxiv_2312_02577.fib_lucas_binet_bounds`: Fibonacci and Lucas power bounds and
  $n = 0$ counterexamples.
* `Papers.arxiv_2312_02577.zero_mem_Ioo_half_and_not_abs_lt_two_mul_abs_exp_sub_one`,
  `Papers.arxiv_2312_02577.abs_lt_two_mul_abs_exp_sub_one`,
  `Papers.arxiv_2312_02577.abs_le_two_mul_abs_exp_sub_one`,
  `Papers.arxiv_2312_02577.mem_Ioo_half_of_abs_exp_sub_one_lt_one_third`: exponential
  proximity inequalities and $x = 0$ counterexample.
* `Papers.arxiv_2312_02577.isIntegral_rat_sqrt_five`,
  `Papers.arxiv_2312_02577.instFiniteDimensionalAdjoinSqrtFive`,
  `Papers.arxiv_2312_02577.finrank_adjoin_sqrt_five`,
  `Papers.arxiv_2312_02577.sqrt_five_mem_adjoin_sqrt_five`,
  `Papers.arxiv_2312_02577.goldenRatio_mem_adjoin_sqrt_five`,
  `Papers.arxiv_2312_02577.goldenConj_mem_adjoin_sqrt_five`,
  `Papers.arxiv_2312_02577.abs_goldenConj_mem_adjoin_sqrt_five`,
  `Papers.arxiv_2312_02577.sqrt_five_mul_natCast_mem_adjoin_sqrt_five`,
  `Papers.arxiv_2312_02577.natCast_div_sqrt_five_mem_adjoin_sqrt_five`,
  `Papers.arxiv_2312_02577.adjoin_goldenRatio_eq_adjoin_sqrt_five`,
  `Papers.arxiv_2312_02577.absLogHeight₁_goldenRatio_eq`,
  `Papers.arxiv_2312_02577.absLogHeight₁_abs_goldenConj_eq`,
  `Papers.arxiv_2312_02577.absLogHeight₁_sqrt_five_eq`,
  `Papers.arxiv_2312_02577.absLogHeight₁_sqrt_five_mul_natCast`,
  `Papers.arxiv_2312_02577.absLogHeight₁_sqrt_five_mul_lucas`,
  `Papers.arxiv_2312_02577.two_mul_absLogHeight₁_natCast_div_sqrt_five_le`,
  `Papers.arxiv_2312_02577.matveev_theorem_adjoin_sqrt_five`: arithmetic and Weil heights in
  $\mathbb{Q}(\sqrt{5})$.

## Source correspondence

* `main.tex`, Section 1 (Introduction), Equation (1)
  (`lines 56–60`): `goldenRatio_sq_sub_self_sub_one`, `goldenConj_sq_sub_self_sub_one`,
  `binet_fib_eq`, `binet_lucas_eq`.
* `main.tex`, Section 2 (Basic Tools), logarithmic height formula
  (`lines 92–99`) and Theorem 1 (`lines 103–123`):
  `absLogHeight₁_eq_primitiveMinpoly_sum_aroots`, `isAlgebraic_rat_coe_intermediateField`,
  `matveev_theorem_real_field`, `matveev_theorem_real_field_of_ne_zero`,
  `exists_rat_exp_matveev_counterexample`.
* `main.tex`, Section 2, Lemma 1 (`lines 127–136`):
  `irrational_and_mem_range_ratCast_false`, `dujella_petho_missing_nonneg_counterexample`,
  `exists_neg_int_dujella_petho_solution`, `dujella_petho_lemma_repaired`,
  `dujella_petho_abs_lemma_repaired`, `dujella_petho_lt_log_div`.
* `main.tex`, Section 2, Lemma 2 and Equations
  (4)–(7) (`lines 144–162`): `goldenRatio_bounds_lucas_all`,
  `fib_le_goldenRatio_zpow_sub_one_all`, `fib_le_abs_goldenConj_zpow_all`,
  `abs_goldenConj_zpow_le_lucas_all`, `not_fib_zero_ge_goldenRatio_zpow_neg_two`,
  `not_fib_zero_ge_abs_goldenConj_zpow_two`, `not_lucas_zero_le_abs_goldenConj_zpow_neg_one`,
  `fib_goldenRatio_bounds`, `fib_abs_goldenConj_bounds`, `lucas_abs_goldenConj_bounds`,
  `fib_lucas_binet_bounds`.
* `main.tex`, Section 2, Lemma 3 (`lines 166–168`):
  `zero_mem_Ioo_half_and_not_abs_lt_two_mul_abs_exp_sub_one`, `abs_lt_two_mul_abs_exp_sub_one`,
  `abs_le_two_mul_abs_exp_sub_one`, `mem_Ioo_half_of_abs_exp_sub_one_lt_one_third`.
* `main.tex`, Section 3 (Main Results, `lines 214–245`):
  `isIntegral_rat_sqrt_five`, `instFiniteDimensionalAdjoinSqrtFive`, `finrank_adjoin_sqrt_five`,
  `sqrt_five_mem_adjoin_sqrt_five`, `goldenRatio_mem_adjoin_sqrt_five`,
  `goldenConj_mem_adjoin_sqrt_five`, `abs_goldenConj_mem_adjoin_sqrt_five`,
  `sqrt_five_mul_natCast_mem_adjoin_sqrt_five`, `natCast_div_sqrt_five_mem_adjoin_sqrt_five`,
  `adjoin_goldenRatio_eq_adjoin_sqrt_five`, `absLogHeight₁_goldenRatio_eq`,
  `absLogHeight₁_abs_goldenConj_eq`, `absLogHeight₁_sqrt_five_eq`,
  `absLogHeight₁_sqrt_five_mul_natCast`, `absLogHeight₁_sqrt_five_mul_lucas`,
  `two_mul_absLogHeight₁_natCast_div_sqrt_five_le`, `matveev_theorem_adjoin_sqrt_five`.

## Formalization notes

Four statement discrepancies occur in Section 2 of `arXiv:2312.02577v1` (none of which affects the
main Diophantine classification in Section 3, where the authors evaluate all bounds only on integer
exponents $b_j \in \mathbb{Z}$, positive indices $k, m, n \ge 1$, and nonzero linear forms
$\Gamma_i \ne 0$):
1. Line 103 preceding Theorem 1 states that $b_1, \dots, b_s$ are nonzero rational numbers with
   $B = \max_j |b_j|$, whereas Matveev's lower bound requires integer exponents
   $b_j \in \mathbb{Z}$ (`exists_rat_exp_matveev_counterexample`).
2. Line 128 of Lemma 1 simultaneously assumes $\tau$ is irrational and lists $\tau$ (in place
   of the inhomogeneous shift $\mu$) among positive rational parameters, and lines 133–135 omit
   $0 \le m$ (or $|m| \le M$) in the one-sided inequality
   (`irrational_and_mem_range_ratCast_false`, `dujella_petho_missing_nonneg_counterexample`).
3. Line 145 of Lemma 2 states Equations (4)–(7) for all non-negative
   integers $n \ge 0$; while Equation (5) holds for every $n \in \mathbb{N}$, the lower bounds of
   Equations (4) and (6) and the upper bound of Equation (7) fail at $n = 0$ and hold
   sharply for all $n \ge 1$ (`not_fib_zero_ge_goldenRatio_zpow_neg_two`,
   `not_fib_zero_ge_abs_goldenConj_zpow_two`, `not_lucas_zero_le_abs_goldenConj_zpow_neg_one`,
   `fib_lucas_binet_bounds`).
4. Line 167 of Lemma 3 states the strict inequality $|x| < 2|e^x - 1|$ for all
   $x \in (-1/2, 1/2)$, which fails at $x = 0$ (`0 < 0`) and holds strictly for all nonzero
   $x \in (-1/2, 1/2)$ (`zero_mem_Ioo_half_and_not_abs_lt_two_mul_abs_exp_sub_one`,
   `abs_lt_two_mul_abs_exp_sub_one`).
-/

@[expose] public section

namespace Papers.arxiv_2312_02577

open Polynomial

/-! ### Section 1: Characteristic Roots and Binet's Formulas -/

/-- The golden ratio $\alpha = (1 + \sqrt{5}) / 2$ satisfies the characteristic equation
$\alpha^2 - \alpha - 1 = 0$. -/
theorem goldenRatio_sq_sub_self_sub_one :
    Real.goldenRatio ^ 2 - Real.goldenRatio - 1 = 0 := by
  linarith [Real.goldenRatio_sq]

/-- The golden conjugate $\beta = (1 - \sqrt{5}) / 2$ satisfies the characteristic equation
$\beta^2 - \beta - 1 = 0$. -/
theorem goldenConj_sq_sub_self_sub_one :
    Real.goldenConj ^ 2 - Real.goldenConj - 1 = 0 := by
  linarith [Real.goldenConj_sq]

/-- Binet's formula expressing the $n$-th Fibonacci number as
$F_n = (\alpha^n - \beta^n) / (\alpha - \beta)$ for every $n \in \mathbb{N}$. -/
theorem binet_fib_eq (n : ℕ) :
    (Nat.fib n : ℝ) =
      (Real.goldenRatio ^ n - Real.goldenConj ^ n) / (Real.goldenRatio - Real.goldenConj) :=
  coe_fib_eq_div_sub n

/-- Binet's formula expressing the $n$-th Lucas number as $L_n = \alpha^n + \beta^n$ for every
$n \in \mathbb{N}$. -/
theorem binet_lucas_eq (n : ℕ) :
    (lucas n : ℝ) = Real.goldenRatio ^ n + Real.goldenConj ^ n :=
  coe_lucas_eq n

/-! ### Section 2: Absolute Logarithmic Height and Matveev's Theorem -/

private lemma log_multiset_prod_max_norm_one (s : Multiset ℂ) :
    Real.log ((s.map fun z : ℂ ↦ max 1 ‖z‖).prod) =
      (s.map fun z : ℂ ↦ Real.log (max ‖z‖ 1)).sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a t ih =>
    have ha : (0 : ℝ) < max 1 ‖a‖ := lt_of_lt_of_le zero_lt_one (le_max_left 1 ‖a‖)
    have ht : (0 : ℝ) < (t.map fun z : ℂ ↦ max 1 ‖z‖).prod := by
      refine lt_of_lt_of_le zero_lt_one (Multiset.one_le_prod fun x hx ↦ ?_)
      rcases Multiset.mem_map.mp hx with ⟨z, _, rfl⟩
      exact le_max_left 1 ‖z‖
    rw [Multiset.map_cons, Multiset.prod_cons, Real.log_mul ha.ne' ht.ne', ih,
      Multiset.map_cons, Multiset.sum_cons, max_comm 1 ‖a‖]

/-- For every real number $\eta$ that is algebraic over $\mathbb{Q}$, the canonical absolute
logarithmic Weil height `NumberField.absLogHeight₁ η` equals
$\frac{1}{d}\bigl(\log |a_0| + \sum_{i=1}^d \log \max\{|\eta^{(i)}|, 1\}\bigr)$, where
$d = \deg_{\mathbb{Q}}(\eta) > 0$, $a_0 > 0$ is the leading coefficient of the primitive integer
minimal polynomial `TauCeti.primitiveMinpoly η`, and the sum runs over the complex roots of
`minpoly ℚ η` counted with multiplicity. -/
theorem absLogHeight₁_eq_primitiveMinpoly_sum_aroots {η : ℝ} (hη : IsAlgebraic ℚ η) :
    NumberField.absLogHeight₁ η =
      (1 / ((minpoly ℚ η).natDegree : ℝ)) *
        (Real.log |((TauCeti.primitiveMinpoly η).leadingCoeff : ℝ)| +
          (((minpoly ℚ η).aroots ℂ).map fun z ↦ Real.log (max ‖z‖ 1)).sum) := by
  have hint : IsIntegral ℚ η := isAlgebraic_iff_isIntegral.mp hη
  have hd_pos : 0 < (minpoly ℚ η).natDegree := minpoly.natDegree_pos hint
  have hd_ne : ((minpoly ℚ η).natDegree : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd_pos.ne'
  have ha0_pos : 0 < (TauCeti.primitiveMinpoly η).leadingCoeff :=
    TauCeti.leadingCoeff_primitiveMinpoly_pos η
  have ha0_real_pos : (0 : ℝ) < (TauCeti.primitiveMinpoly η).leadingCoeff := by
    exact_mod_cast ha0_pos
  have hprod_pos : (0 : ℝ) < (((minpoly ℚ η).aroots ℂ).map fun z ↦ max 1 ‖z‖).prod := by
    refine lt_of_lt_of_le zero_lt_one (Multiset.one_le_prod fun x hx ↦ ?_)
    rcases Multiset.mem_map.mp hx with ⟨z, _, rfl⟩
    exact le_max_left 1 ‖z‖
  have hlog_eq := TauCeti.log_mahlerMeasure_eq_mul_absLogHeight₁ η
  rw [TauCeti.mahlerMeasure_eq_leadingCoeff_mul_prod,
    Real.log_mul ha0_real_pos.ne' hprod_pos.ne', log_multiset_prod_max_norm_one,
    ← abs_of_pos ha0_real_pos] at hlog_eq
  field_simp [hd_ne]
  linarith

/-- Every element $\eta$ of a finite-dimensional intermediate field $E \subseteq \mathbb{R}$ over
$\mathbb{Q}$ is algebraic over $\mathbb{Q}$ when coerced to $\mathbb{R}$. -/
theorem isAlgebraic_rat_coe_intermediateField (E : IntermediateField ℚ ℝ)
    [FiniteDimensional ℚ E] (η : E) : IsAlgebraic ℚ (η : ℝ) :=
  ((Algebra.IsIntegral.isIntegral (R := ℚ) η).map E.val).isAlgebraic

/-- Matveev's explicit lower bound for a nonzero multiplicative linear form
$\Lambda = \prod_{j=1}^s \eta_j^{b_j} - 1 \ne 0$ in positive elements $\eta_j$ of a
finite-dimensional intermediate field $E \subseteq \mathbb{R}$ of degree
$D = [E : \mathbb{Q}]$ with nonzero integer exponents $b_j \in \mathbb{Z} \setminus \{0\}$
bounded by $|b_j| \le B$ and height bounds
$\max\{D h(\eta_j), |\log \eta_j|, 0.16\} \le A_j$. -/
theorem matveev_theorem_real_field {s : ℕ} (hs : 1 ≤ s)
    (E : IntermediateField ℚ ℝ) [FiniteDimensional ℚ E]
    (η : Fin s → E) (b : Fin s → ℤ) (B : ℝ) (A : Fin s → ℝ)
    (hη_pos : ∀ j : Fin s, 0 < (η j : ℝ))
    (hb_ne : ∀ j : Fin s, b j ≠ 0)
    (hΛ : PaperLib.Real.mulLinearFormSubOne b (fun j ↦ (η j : ℝ)) ≠ 0)
    (hB : ∀ j : Fin s, |(b j : ℝ)| ≤ B)
    (hA : ∀ j : Fin s,
      max ((Module.finrank ℚ E : ℝ) * NumberField.absLogHeight₁ (η j : ℝ))
        (max |Real.log (η j : ℝ)| 0.16) ≤ A j) :
    -PaperLib.Real.matveevLowerBoundRHS s (Module.finrank ℚ E) B A <
      Real.log |PaperLib.Real.mulLinearFormSubOne b (fun j ↦ (η j : ℝ))| :=
  PaperLib.Real.matveev_linearForm_log hs E η b B A hη_pos hb_ne hΛ hB hA

/-- Support-reduced form of Matveev's explicit lower bound over a finite-dimensional real
intermediate field $E \subseteq \mathbb{R}$ for arbitrary integer exponents
$b : \mathrm{Fin}\,s \to \mathbb{Z}$ (possibly containing zero entries) whenever
$\prod_{j=1}^s \eta_j^{b_j} - 1 \ne 0$. -/
theorem matveev_theorem_real_field_of_ne_zero {s : ℕ}
    (E : IntermediateField ℚ ℝ) [FiniteDimensional ℚ E]
    {η : Fin s → E} {b : Fin s → ℤ} {B : ℝ} {A : Fin s → ℝ}
    (hη_pos : ∀ j : Fin s, 0 < (η j : ℝ))
    (hΛ : PaperLib.Real.mulLinearFormSubOne b (fun j ↦ (η j : ℝ)) ≠ 0)
    (hB : ∀ j : Fin s, |(b j : ℝ)| ≤ B)
    (hA : ∀ j : Fin s,
      max ((Module.finrank ℚ E : ℝ) * NumberField.absLogHeight₁ (η j : ℝ))
        (max |Real.log (η j : ℝ)| 0.16) ≤ A j) :
    -PaperLib.Real.matveevLowerBoundRHS s (Module.finrank ℚ E) B A <
      Real.log |PaperLib.Real.mulLinearFormSubOne b (fun j ↦ (η j : ℝ))| :=
  (PaperLib.Real.satisfiesMatveevBound_iff _ _ _ _ _ _).mp
    (PaperLib.Real.satisfiesMatveevBound_of_ne_zero E hη_pos hΛ hB hA)

private lemma coe_bot_two : ((2 : (⊥ : IntermediateField ℚ ℝ)) : ℝ) = 2 :=
  map_ofNat (⊥ : IntermediateField ℚ ℝ).val 2

private lemma coe_bot_three : ((3 : (⊥ : IntermediateField ℚ ℝ)) : ℝ) = 3 :=
  map_ofNat (⊥ : IntermediateField ℚ ℝ).val 3

private lemma two_pow_ne_three_pow_of_pos {N p : ℕ} (hN : 1 ≤ N) :
    (2 : ℕ) ^ N ≠ 3 ^ p := by
  intro heq
  have heven : Even ((2 : ℕ) ^ N) := Even.pow_of_ne_zero (by decide) (by omega)
  have hodd : Odd ((3 : ℕ) ^ p) := Odd.pow (by decide)
  rw [heq] at heven
  exact ( Nat.not_odd_iff_even.mpr heven ) hodd

/-- Counterexample showing that Matveev's lower bound with $B = \max_j |b_j|$ fails if the
exponents $b_j$ are allowed to be nonzero rational numbers rather than nonzero integers: over
$E = \mathbb{Q} \subseteq \mathbb{R}$ ($D = 1$) with $s = 2$, multiplicatively independent positive
bases $\eta = (2, 3)$, $B = 1$, and admissible height bounds $A = (2, 2)$, there exist nonzero
rational numbers $b_1, b_2 \in \mathbb{Q} \setminus \{0\}$ with $\max\{|b_1|, |b_2|\} = 1$ and
$2^{b_1} 3^{b_2} - 1 \ne 0$ violating $\log |2^{b_1} 3^{b_2} - 1| > -M(2, 1, 1, A)$. -/
theorem exists_rat_exp_matveev_counterexample :
    ∃ b : Fin 2 → ℚ,
      (∀ j : Fin 2, b j ≠ 0) ∧
      Finset.univ.sup' Finset.univ_nonempty (fun j : Fin 2 ↦ |(b j : ℝ)|) = 1 ∧
      (∀ j : Fin 2, 0 < (![(2 : (⊥ : IntermediateField ℚ ℝ)), 3] j : ℝ)) ∧
      (∀ j : Fin 2,
        max ((Module.finrank ℚ (⊥ : IntermediateField ℚ ℝ) : ℝ) *
            NumberField.absLogHeight₁ (![(2 : (⊥ : IntermediateField ℚ ℝ)), 3] j : ℝ))
          (max |Real.log (![(2 : (⊥ : IntermediateField ℚ ℝ)), 3] j : ℝ)| 0.16) ≤
            ![(2 : ℝ), 2] j) ∧
      (∏ j : Fin 2, (![(2 : (⊥ : IntermediateField ℚ ℝ)), 3] j : ℝ) ^ (b j : ℝ)) - 1 ≠ 0 ∧
      ¬(-PaperLib.Real.matveevLowerBoundRHS 2
            (Module.finrank ℚ (⊥ : IntermediateField ℚ ℝ)) 1 ![2, 2] <
          Real.log |(∏ j : Fin 2,
            (![(2 : (⊥ : IntermediateField ℚ ℝ)), 3] j : ℝ) ^ (b j : ℝ)) - 1|) := by
  let E : IntermediateField ℚ ℝ := ⊥
  set M : ℝ := PaperLib.Real.matveevLowerBoundRHS 2 (Module.finrank ℚ E) 1 ![2, 2]
  let N : ℕ := Nat.ceil (4 * Real.exp (M + 1)) + 4
  have hN4 : 4 ≤ N := Nat.le_add_left 4 _
  have hN1 : 1 ≤ N := by omega
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hN_gt : 4 * Real.exp (M + 1) < (N : ℝ) := by
    have hceil : 4 * Real.exp (M + 1) ≤ (Nat.ceil (4 * Real.exp (M + 1)) : ℝ) := Nat.le_ceil _
    have hcast : (N : ℝ) = (Nat.ceil (4 * Real.exp (M + 1)) : ℝ) + 4 := by
      simp only [N, Nat.cast_add, Nat.cast_ofNat]
    linarith
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlog3_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hlog3_le2 : Real.log 3 ≤ 2 := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3)]
  have hlog2_lt_log3 : Real.log 2 < Real.log 3 := Real.log_lt_log zero_lt_two (by norm_num)
  have hlog3_lt_2log2 : Real.log 3 < 2 * Real.log 2 := by
    have hlt : Real.log 3 < Real.log ((2 : ℝ) ^ 2) :=
      Real.log_lt_log (by norm_num) (by norm_num)
    rwa [Real.log_pow, Nat.cast_ofNat] at hlt
  set α : ℝ := (N : ℝ) * (Real.log 2 / Real.log 3)
  have hα_pos : 0 ≤ α := by positivity
  have hα_gt1 : 1 ≤ α := by
    have hhalf : (1 / 2 : ℝ) < Real.log 2 / Real.log 3 := by
      rw [div_lt_div_iff₀ (by norm_num : (0 : ℝ) < 2) hlog3_pos]
      linarith
    have hN4R : (4 : ℝ) ≤ N := by exact_mod_cast hN4
    nlinarith
  let p : ℕ := Nat.floor α
  have hp1 : 1 ≤ p := Nat.le_floor (by simpa using hα_gt1)
  have hp_le : (p : ℝ) ≤ α := Nat.floor_le hα_pos
  have hα_lt_p1 : α < (p : ℝ) + 1 := Nat.lt_floor_add_one α
  have hp_lt_N : (p : ℝ) < N := by
    have hdiv_lt1 : Real.log 2 / Real.log 3 < 1 := (div_lt_one hlog3_pos).mpr hlog2_lt_log3
    have hαN : α < N := by
      calc α = (N : ℝ) * (Real.log 2 / Real.log 3) := rfl
        _ < (N : ℝ) * 1 := mul_lt_mul_of_pos_left hdiv_lt1 hN_pos
        _ = N := mul_one _
    exact hp_le.trans_lt hαN
  let b : Fin 2 → ℚ := ![(1 : ℚ), -(p : ℚ) / (N : ℚ)]
  have hb0_cast : ((b 0 : ℚ) : ℝ) = 1 := by simp [b]
  have hb1_cast : ((b 1 : ℚ) : ℝ) = -(p : ℝ) / (N : ℝ) := by simp [b]
  set x : ℝ := Real.log 2 - ((p : ℝ) / (N : ℝ)) * Real.log 3
  have hx_nonneg : 0 ≤ x := by
    have hmul : (p : ℝ) * Real.log 3 ≤ (N : ℝ) * Real.log 2 := by
      have h1 := mul_le_mul_of_nonneg_right hp_le hlog3_pos.le
      have h2 : α * Real.log 3 = (N : ℝ) * Real.log 2 := by
        dsimp [α]; field_simp [hlog3_pos.ne']
      linarith
    have hdiv : ((p : ℝ) / (N : ℝ)) * Real.log 3 ≤ Real.log 2 := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hN_pos]
      linarith
    linarith
  have hx_ne : x ≠ 0 := by
    intro hx0
    have hmul : (N : ℝ) * Real.log 2 = (p : ℝ) * Real.log 3 := by
      have hsub : Real.log 2 = ((p : ℝ) / (N : ℝ)) * Real.log 3 := sub_eq_zero.mp hx0
      calc (N : ℝ) * Real.log 2 = (N : ℝ) * (((p : ℝ) / (N : ℝ)) * Real.log 3) := by rw [hsub]
        _ = (p : ℝ) * Real.log 3 := by field_simp [hN_pos.ne']
    have hexp : Real.exp ((N : ℝ) * Real.log 2) = Real.exp ((p : ℝ) * Real.log 3) :=
      congr_arg Real.exp hmul
    rw [Real.exp_nat_mul, Real.exp_log zero_lt_two, Real.exp_nat_mul,
      Real.exp_log (by norm_num : (0 : ℝ) < 3)] at hexp
    exact two_pow_ne_three_pow_of_pos hN1 (by exact_mod_cast hexp)
  have hx_pos : 0 < x := lt_of_le_of_ne hx_nonneg hx_ne.symm
  have hx_lt : x < Real.log 3 / (N : ℝ) := by
    have hmul : (N : ℝ) * Real.log 2 < ((p : ℝ) + 1) * Real.log 3 := by
      have h1 := mul_lt_mul_of_pos_right hα_lt_p1 hlog3_pos
      have h2 : α * Real.log 3 = (N : ℝ) * Real.log 2 := by
        dsimp [α]; field_simp [hlog3_pos.ne']
      linarith
    have hdiv : Real.log 2 - ((p : ℝ) / (N : ℝ)) * Real.log 3 < Real.log 3 / (N : ℝ) := by
      rw [lt_div_iff₀ hN_pos]
      have hcalc : (Real.log 2 - ((p : ℝ) / (N : ℝ)) * Real.log 3) * (N : ℝ) =
          (N : ℝ) * Real.log 2 - (p : ℝ) * Real.log 3 := by field_simp [hN_pos.ne']
      linarith
    exact hdiv
  have hx_le_half : |x| ≤ 1 / 2 := by
    rw [abs_of_pos hx_pos]
    have hN4R : (4 : ℝ) ≤ N := by exact_mod_cast hN4
    have h2N : Real.log 3 / (N : ℝ) ≤ 2 / 4 := by
      calc Real.log 3 / (N : ℝ) ≤ 2 / (N : ℝ) :=
            div_le_div_of_nonneg_right hlog3_le2 hN_pos.le
        _ ≤ 2 / 4 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hN4R
    linarith
  have hprod_eq :
      (∏ j : Fin 2, (![(2 : E), 3] j : ℝ) ^ (b j : ℝ)) - 1 = Real.exp x - 1 := by
    rw [Fin.prod_univ_two]
    simp only [E, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      coe_bot_two, coe_bot_three, hb0_cast, hb1_cast]
    rw [Real.rpow_one, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 3),
      ← Real.exp_log zero_lt_two, ← Real.exp_add]
    congr 2
    dsimp [x]
    ring
  refine ⟨b, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro j
    fin_cases j
    · simp [b]
    · change -(p : ℚ) / (N : ℚ) ≠ 0
      exact div_ne_zero (neg_ne_zero.mpr (Nat.cast_ne_zero.mpr (by omega)))
        (Nat.cast_ne_zero.mpr (by omega))
  · refine le_antisymm (Finset.sup'_le _ _ fun j _ ↦ ?_) ?_
    · fin_cases j
      · simp [hb0_cast]
      · simp only [Fin.mk_one, hb1_cast, neg_div, abs_neg,
          abs_of_nonneg (div_nonneg (Nat.cast_nonneg p) hN_pos.le)]
        exact (div_le_one hN_pos).mpr hp_lt_N.le
    · have hle0 := Finset.le_sup' (fun j : Fin 2 ↦ |(b j : ℝ)|) (Finset.mem_univ 0)
      rwa [hb0_cast, abs_one] at hle0
  · intro j
    fin_cases j
    · simp [coe_bot_two]
    · simp [coe_bot_three]
  · intro j
    have hfin : (Module.finrank ℚ E : ℝ) = 1 := by simp [E, IntermediateField.finrank_bot]
    rw [hfin, one_mul]
    fin_cases j
    · simp only [Fin.zero_eta, Matrix.cons_val_zero, coe_bot_two]
      have hht : NumberField.absLogHeight₁ (2 : ℝ) ≤ 2 := by
        rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, NumberField.absLogHeight₁_natCast]
        norm_num
        linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
      refine max_le hht (max_le ?_ (by norm_num))
      rw [abs_of_pos hlog2_pos]
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
    · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_fin_one, coe_bot_three]
      have hht : NumberField.absLogHeight₁ (3 : ℝ) ≤ 2 := by
        rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, NumberField.absLogHeight₁_natCast]
        norm_num
        exact hlog3_le2
      refine max_le hht (max_le ?_ (by norm_num))
      rw [abs_of_pos hlog3_pos]
      exact hlog3_le2
  · rw [hprod_eq]
    have hexp_gt : 1 < Real.exp x := Real.one_lt_exp_iff.mpr hx_pos
    linarith
  · rw [hprod_eq, not_lt]
    have habs_pos : 0 < |Real.exp x - 1| :=
      abs_pos.mpr (sub_ne_zero.mpr (Real.one_lt_exp_iff.mpr hx_pos).ne')
    have habs_le : |Real.exp x - 1| ≤ 4 / (N : ℝ) := by
      calc |Real.exp x - 1| ≤ 2 * |x| := Real.abs_exp_sub_one_le_two_mul_abs hx_le_half
        _ = 2 * x := by rw [abs_of_pos hx_pos]
        _ ≤ 2 * (Real.log 3 / (N : ℝ)) := by linarith
        _ ≤ 2 * (2 / (N : ℝ)) :=
            mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hlog3_le2 hN_pos.le)
              (by norm_num)
        _ = 4 / (N : ℝ) := by ring
    have h4N_lt : 4 / (N : ℝ) < Real.exp (-(M + 1)) := by
      rw [div_lt_iff₀ hN_pos, Real.exp_neg]
      exact (lt_inv_mul_iff₀ (Real.exp_pos (M + 1))).mpr (by linarith)
    have hlog_lt : Real.log |Real.exp x - 1| < -(M + 1) := by
      calc Real.log |Real.exp x - 1|
          < Real.log (Real.exp (-(M + 1))) := Real.log_lt_log habs_pos (habs_le.trans_lt h4N_lt)
        _ = -(M + 1) := Real.log_exp _
    linarith

/-! ### Section 2: Dujella–Pethö Reduction Lemma and Discrepancies -/

/-- No real number $\tau$ is simultaneously irrational and in the image of $\mathbb{Q} \to
\mathbb{R}$, refuting the literal hypothesis pairing on $\tau$ when $\tau$ is listed among both
irrational and rational parameters. -/
theorem irrational_and_mem_range_ratCast_false (τ : ℝ) :
    ¬(Irrational τ ∧ τ ∈ Set.range ((↑) : ℚ → ℝ)) := by
  rintro ⟨hτ, r, rfl⟩
  exact hτ ⟨r, rfl⟩

/-- Concrete counterexample at $M = 1$, $\tau = \sqrt{2} > 0$, $3$-rd convergent $17 / 12$
($q = 12 > 6 \cdot 1$), and positive rationals $\mu = 1 / 24$, $A = 1$, $B = 2$: the Dujella–Pethö
residual $\varepsilon = \|\mu q\|_{\mathbb{Z}} - M \|\tau q\|_{\mathbb{Z}}$ is strictly positive,
yet $(m, n, k) = (-17, -24, 6)$ satisfies $m \le M$, $\log(A q / \varepsilon) / \log B \le k$, and
$0 < m \tau - n + \mu < A B^{-k}$ when $0 \le m$ is omitted. -/
theorem dujella_petho_missing_nonneg_counterexample :
    Irrational (Real.sqrt 2) ∧
      0 < Real.sqrt 2 ∧
      (Real.sqrt 2).convergent 3 = 17 / 12 ∧
      ((Real.sqrt 2).convergent 3).den = 12 ∧
      6 * 1 < ((Real.sqrt 2).convergent 3).den ∧
      (0 : ℚ) < (1 / 24 : ℚ) ∧
      (0 : ℚ) < (1 : ℚ) ∧
      (1 : ℚ) < (2 : ℚ) ∧
      0 < dujellaPethoEps 1 (Real.sqrt 2) ((1 / 24 : ℚ) : ℝ) 12 ∧
      (-17 : ℤ) ≤ (1 : ℤ) ∧
      Real.log (((1 : ℚ) : ℝ) * (12 : ℕ) /
        dujellaPethoEps 1 (Real.sqrt 2) ((1 / 24 : ℚ) : ℝ) 12) /
          Real.log ((2 : ℚ) : ℝ) ≤ (6 : ℝ) ∧
      0 < ((-17 : ℤ) : ℝ) * Real.sqrt 2 - (-24 : ℤ) + ((1 / 24 : ℚ) : ℝ) ∧
      ((-17 : ℤ) : ℝ) * Real.sqrt 2 - (-24 : ℤ) + ((1 / 24 : ℚ) : ℝ) <
        ((1 : ℚ) : ℝ) * ((2 : ℚ) : ℝ) ^ (-(6 : ℤ)) := by
  obtain ⟨hirr, hden, hq6, hε0, hm, hlog, hpos, hlt⟩ := neg_int_dujellaPetho_sqrt_two_witness
  refine ⟨hirr, Real.sqrt_pos.mpr zero_lt_two, convergent_sqrt_two_three, hden, hq6,
    by norm_num, by norm_num, by norm_num, ?_, hm, ?_, ?_, ?_⟩
  · simpa using hε0
  · simpa using hlog
  · simpa using hpos
  · simpa using hlt

/-- Existential summary showing that omitting $0 \le m$ (or $|m| \le M$) allows integer solutions
$(m, n, k)$ to $0 < m \tau - n + \mu < A B^{-k}$ with $m \le M$ and
$\log(A q / \varepsilon) / \log B \le k$ even for $M \ge 1$, irrational $\tau > 0$, convergent
denominator $q > 6 M$, positive rational $\mu, A, B$ ($A > 0$, $B > 1$), and $\varepsilon > 0$. -/
theorem exists_neg_int_dujella_petho_solution :
    ∃ (M j : ℕ) (τ : ℝ) (μ A B : ℚ) (m n k : ℤ),
      1 ≤ M ∧ Irrational τ ∧ 0 < τ ∧ 6 * M < (τ.convergent j).den ∧
      0 < μ ∧ 0 < A ∧ 1 < B ∧
      0 < dujellaPethoEps M τ μ (τ.convergent j).den ∧
      m ≤ (M : ℤ) ∧
      Real.log ((A : ℝ) * (τ.convergent j).den /
        dujellaPethoEps M τ μ (τ.convergent j).den) / Real.log B ≤ (k : ℝ) ∧
      0 < (m : ℝ) * τ - n + μ ∧
      (m : ℝ) * τ - n + μ < (A : ℝ) * (B : ℝ) ^ (-k) := by
  obtain ⟨hirr, hτ_pos, _, hden, hq6, hμ, hA, hB, hε, hm, hlog, hpos, hlt⟩ :=
    dujella_petho_missing_nonneg_counterexample
  refine ⟨1, 3, Real.sqrt 2, 1 / 24, 1, 2, -17, -24, 6, le_rfl, hirr, hτ_pos, hq6,
    hμ, hA, hB, ?_, hm, ?_, hpos, hlt⟩
  · rwa [hden]
  · rwa [hden]

/-- Repaired one-sided Dujella–Pethö convergent reduction lemma: for irrational $\tau$,
$M, j \in \mathbb{N}$ with $6 M < q_j(\tau)$, real $\mu, A, B$ with $0 < A$ and $1 < B$, and
$\varepsilon = \|\mu q_j(\tau)\|_{\mathbb{Z}} - M \|\tau q_j(\tau)\|_{\mathbb{Z}} > 0$, there is
no integer triple $(m, n, k)$ satisfying $0 \le m \le M$,
$\log(A q_j(\tau) / \varepsilon) / \log B \le k$, and $0 < m \tau - n + \mu < A B^{-k}$. -/
theorem dujella_petho_lemma_repaired {τ : ℝ} (hτ : Irrational τ) {M j : ℕ}
    (hq : 6 * M < (τ.convergent j).den) {μ A B : ℝ} (hA : 0 < A) (hB : 1 < B)
    (hε : 0 < dujellaPethoEps M τ μ (τ.convergent j).den)
    {m n k : ℤ} (hm0 : 0 ≤ m) (hmM : m ≤ M)
    (hk : Real.log (A * (τ.convergent j).den /
      dujellaPethoEps M τ μ (τ.convergent j).den) / Real.log B ≤ (k : ℝ)) :
    ¬(0 < (m : ℝ) * τ - n + μ ∧ (m : ℝ) * τ - n + μ < A * B ^ (-k)) :=
  not_dujellaPetho_pos_of_convergent hτ hq hA hB hε hm0 hmM hk

/-- Repaired two-sided Dujella–Pethö convergent reduction lemma: for irrational $\tau$,
$M, j \in \mathbb{N}$ with $6 M < q_j(\tau)$, real $\mu, A, B$ with $0 < A$ and $1 < B$, and
$\varepsilon = \|\mu q_j(\tau)\|_{\mathbb{Z}} - M \|\tau q_j(\tau)\|_{\mathbb{Z}} > 0$, there is
no integer triple $(m, n, k)$ satisfying $|m| \le M$,
$\log(A q_j(\tau) / \varepsilon) / \log B \le k$, and $|m \tau - n + \mu| < A B^{-k}$. -/
theorem dujella_petho_abs_lemma_repaired {τ : ℝ} (hτ : Irrational τ) {M j : ℕ}
    (hq : 6 * M < (τ.convergent j).den) {μ A B : ℝ} (hA : 0 < A) (hB : 1 < B)
    (hε : 0 < dujellaPethoEps M τ μ (τ.convergent j).den)
    {m n k : ℤ} (hm : m.natAbs ≤ M)
    (hk : Real.log (A * (τ.convergent j).den /
      dujellaPethoEps M τ μ (τ.convergent j).den) / Real.log B ≤ (k : ℝ)) :
    ¬(|(m : ℝ) * τ - n + μ| < A * B ^ (-k)) :=
  not_dujellaPetho_of_convergent hτ hq hA hB hε hm hk

/-- Direct exponent upper bound from Dujella–Pethö convergent reduction: under $6 M < q_j(\tau)$,
$0 < A$, $1 < B$, $\varepsilon > 0$, $|m| \le M$, and $|m \tau - n + \mu| < A B^{-k}$, the integer
exponent $k$ satisfies $k < \log(A q_j(\tau) / \varepsilon) / \log B$. -/
theorem dujella_petho_lt_log_div {τ : ℝ} (hτ : Irrational τ) {M j : ℕ}
    (hq : 6 * M < (τ.convergent j).den) {μ A B : ℝ} (hA : 0 < A) (hB : 1 < B)
    (hε : 0 < dujellaPethoEps M τ μ (τ.convergent j).den)
    {m n k : ℤ} (hm : m.natAbs ≤ M)
    (hineq : |(m : ℝ) * τ - n + μ| < A * B ^ (-k)) :
    (k : ℝ) < Real.log (A * (τ.convergent j).den /
      dujellaPethoEps M τ μ (τ.convergent j).den) / Real.log B :=
  dujellaPetho_lt_log_div_of_convergent hτ hq hA hB hε hm hineq

/-! ### Section 2: Golden-Ratio and Conjugate-Power Bounds for Fibonacci and Lucas Numbers -/

/-- For every natural number $n \in \mathbb{N}$ (including $n = 0$), the $n$-th Lucas number
satisfies $\alpha^{n - 1} \le L_n \le 2 \alpha^n$. -/
theorem goldenRatio_bounds_lucas_all (n : ℕ) :
    Real.goldenRatio ^ ((n : ℤ) - 1) ≤ (lucas n : ℝ) ∧
      (lucas n : ℝ) ≤ 2 * Real.goldenRatio ^ n :=
  ⟨goldenRatio_zpow_sub_one_le_lucas n, lucas_le_two_mul_goldenRatio_pow n⟩

/-- For every natural number $n \in \mathbb{N}$ (including $n = 0$), the $n$-th Fibonacci number
satisfies the upper bound $F_n \le \alpha^{n - 1}$. -/
theorem fib_le_goldenRatio_zpow_sub_one_all (n : ℕ) :
    (Nat.fib n : ℝ) ≤ Real.goldenRatio ^ ((n : ℤ) - 1) := by
  have h := fib_le_abs_goldenConj_zpow n
  rwa [abs_goldenConj_zpow_neg] at h

/-- For every natural number $n \in \mathbb{N}$ (including $n = 0$), the $n$-th Fibonacci number
satisfies the conjugate-power upper bound $F_n \le |\beta|^{-(n - 1)}$. -/
theorem fib_le_abs_goldenConj_zpow_all (n : ℕ) :
    (Nat.fib n : ℝ) ≤ |Real.goldenConj| ^ (-((n : ℤ) - 1)) :=
  fib_le_abs_goldenConj_zpow n

/-- For every natural number $n \in \mathbb{N}$ (including $n = 0$), the $n$-th Lucas number
satisfies the conjugate-power lower bound $|\beta|^{-(n - 1)} \le L_n$. -/
theorem abs_goldenConj_zpow_le_lucas_all (n : ℕ) :
    |Real.goldenConj| ^ (-((n : ℤ) - 1)) ≤ (lucas n : ℝ) :=
  abs_goldenConj_zpow_le_lucas n

/-- At $n = 0$, the lower bound $\alpha^{n - 2} \le F_n$ fails because $\alpha^{-2} > 0 = F_0$. -/
theorem not_fib_zero_ge_goldenRatio_zpow_neg_two :
    ¬(Real.goldenRatio ^ (((0 : ℕ) : ℤ) - 2) ≤ (Nat.fib 0 : ℝ)) := by
  simp only [Nat.fib_zero, Nat.cast_zero, zero_sub, not_le]
  exact zpow_pos Real.goldenRatio_pos (-2)

/-- At $n = 0$, the conjugate-power lower bound $|\beta|^{-(n - 2)} \le F_n$ fails because
$|\beta|^2 > 0 = F_0$. -/
theorem not_fib_zero_ge_abs_goldenConj_zpow_two :
    ¬(|Real.goldenConj| ^ (-(((0 : ℕ) : ℤ) - 2)) ≤ (Nat.fib 0 : ℝ)) := by
  simp only [Nat.fib_zero, Nat.cast_zero, zero_sub, neg_neg, not_le]
  exact zpow_pos (abs_pos.mpr Real.goldenConj_ne_zero) 2

/-- At $n = 0$, the conjugate-power upper bound $L_n \le |\beta|^{-(n + 1)}$ fails because
$L_0 = 2 > \alpha = |\beta|^{-1}$. -/
theorem not_lucas_zero_le_abs_goldenConj_zpow_neg_one :
    ¬((lucas 0 : ℝ) ≤ |Real.goldenConj| ^ (-(((0 : ℕ) : ℤ) + 1))) := by
  rw [lucas_zero, Nat.cast_ofNat, Nat.cast_zero, zero_add,
    abs_goldenConj_zpow_neg 1, zpow_one, not_le]
  exact Real.goldenRatio_lt_two

/-- For every positive integer $n \ge 1$, the $n$-th Fibonacci number satisfies
$\alpha^{n - 2} \le F_n \le \alpha^{n - 1}$. -/
theorem fib_goldenRatio_bounds {n : ℕ} (hn : 1 ≤ n) :
    Real.goldenRatio ^ ((n : ℤ) - 2) ≤ (Nat.fib n : ℝ) ∧
      (Nat.fib n : ℝ) ≤ Real.goldenRatio ^ ((n : ℤ) - 1) :=
  ⟨goldenRatio_zpow_sub_two_le_fib hn, fib_le_goldenRatio_zpow_sub_one_all n⟩

/-- For every positive integer $n \ge 1$, the $n$-th Fibonacci number satisfies
$|\beta|^{-(n - 2)} \le F_n \le |\beta|^{-(n - 1)}$. -/
theorem fib_abs_goldenConj_bounds {n : ℕ} (hn : 1 ≤ n) :
    |Real.goldenConj| ^ (-((n : ℤ) - 2)) ≤ (Nat.fib n : ℝ) ∧
      (Nat.fib n : ℝ) ≤ |Real.goldenConj| ^ (-((n : ℤ) - 1)) :=
  ⟨abs_goldenConj_zpow_le_fib hn, fib_le_abs_goldenConj_zpow n⟩

/-- For every positive integer $n \ge 1$, the $n$-th Lucas number satisfies
$|\beta|^{-(n - 1)} \le L_n \le |\beta|^{-(n + 1)}$. -/
theorem lucas_abs_goldenConj_bounds {n : ℕ} (hn : 1 ≤ n) :
    |Real.goldenConj| ^ (-((n : ℤ) - 1)) ≤ (lucas n : ℝ) ∧
      (lucas n : ℝ) ≤ |Real.goldenConj| ^ (-((n : ℤ) + 1)) :=
  ⟨abs_goldenConj_zpow_le_lucas n, lucas_le_abs_goldenConj_zpow hn⟩

/-- Complete four-part exponential bound bundle for all $n \ge 1$:
$\alpha^{n - 2} \le F_n \le \alpha^{n - 1}$, $\alpha^{n - 1} \le L_n \le 2\alpha^n$,
$|\beta|^{-(n - 2)} \le F_n \le |\beta|^{-(n - 1)}$, and
$|\beta|^{-(n - 1)} \le L_n \le |\beta|^{-(n + 1)}$. -/
theorem fib_lucas_binet_bounds {n : ℕ} (hn : 1 ≤ n) :
    (Real.goldenRatio ^ ((n : ℤ) - 2) ≤ (Nat.fib n : ℝ) ∧
        (Nat.fib n : ℝ) ≤ Real.goldenRatio ^ ((n : ℤ) - 1)) ∧
      (Real.goldenRatio ^ ((n : ℤ) - 1) ≤ (lucas n : ℝ) ∧
        (lucas n : ℝ) ≤ 2 * Real.goldenRatio ^ n) ∧
      (|Real.goldenConj| ^ (-((n : ℤ) - 2)) ≤ (Nat.fib n : ℝ) ∧
        (Nat.fib n : ℝ) ≤ |Real.goldenConj| ^ (-((n : ℤ) - 1))) ∧
      (|Real.goldenConj| ^ (-((n : ℤ) - 1)) ≤ (lucas n : ℝ) ∧
        (lucas n : ℝ) ≤ |Real.goldenConj| ^ (-((n : ℤ) + 1))) :=
  ⟨fib_goldenRatio_bounds hn, goldenRatio_bounds_lucas_all n,
    fib_abs_goldenConj_bounds hn, lucas_abs_goldenConj_bounds hn⟩

/-! ### Section 2: Exponential Proximity Lemma -/

/-- Counterexample at $x = 0$ to the strict inequality $|x| < 2 |e^x - 1|$ on $(-1/2, 1/2)$:
$0 \in (-1/2, 1/2)$, yet $|0| = 2 |e^0 - 1| = 0$. -/
theorem zero_mem_Ioo_half_and_not_abs_lt_two_mul_abs_exp_sub_one :
    (0 : ℝ) ∈ Set.Ioo (-1 / 2) (1 / 2) ∧ ¬(|(0 : ℝ)| < 2 * |Real.exp 0 - 1|) :=
  ⟨by norm_num, by simp⟩

/-- Sharp strict exponential proximity inequality: for every nonzero real number
$x \in (-1/2, 1/2)$, $|x| < 2 |e^x - 1|$. -/
theorem abs_lt_two_mul_abs_exp_sub_one {x : ℝ} (hx : x ∈ Set.Ioo (-1 / 2) (1 / 2))
    (hx0 : x ≠ 0) : |x| < 2 * |Real.exp x - 1| := by
  rcases lt_trichotomy x 0 with hx_neg | rfl | hx_pos
  · have hexp_lt1 : Real.exp x < 1 := Real.exp_lt_one_iff.mpr hx_neg
    have h1 : 1 - x ≤ Real.exp (-x) := by linarith [Real.add_one_le_exp (-x)]
    have hprod : (1 - x) * Real.exp x ≤ 1 := by
      calc (1 - x) * Real.exp x
          ≤ Real.exp (-x) * Real.exp x :=
            mul_le_mul_of_nonneg_right h1 (Real.exp_pos x).le
        _ = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    rw [abs_of_neg hx_neg, abs_of_neg (by linarith : Real.exp x - 1 < 0)]
    have hlo : -1 / 2 < x := hx.1
    nlinarith
  · exact absurd rfl hx0
  · have hexp_ge : 1 + x ≤ Real.exp x := by linarith [Real.add_one_le_exp x]
    rw [abs_of_pos hx_pos, abs_of_pos (by linarith : 0 < Real.exp x - 1)]
    linarith

/-- Non-strict exponential proximity inequality: for every $x \in (-1/2, 1/2)$ (including
$x = 0$), $|x| \le 2 |e^x - 1|$. -/
theorem abs_le_two_mul_abs_exp_sub_one {x : ℝ} (hx : x ∈ Set.Ioo (-1 / 2) (1 / 2)) :
    |x| ≤ 2 * |Real.exp x - 1| := by
  rcases eq_or_ne x 0 with rfl | hx0
  · simp
  · exact (abs_lt_two_mul_abs_exp_sub_one hx hx0).le

/-- Whenever $|e^x - 1| < 1 / 3$, the exponent $x$ lies in the open interval $(-1/2, 1/2)$. -/
theorem mem_Ioo_half_of_abs_exp_sub_one_lt_one_third {x : ℝ}
    (h : |Real.exp x - 1| < 1 / 3) : x ∈ Set.Ioo (-1 / 2) (1 / 2) := by
  obtain ⟨hlo, hhi⟩ := abs_lt.mp h
  refine ⟨?_, ?_⟩
  · by_contra! hx_le
    have h1 : (3 / 2 : ℝ) ≤ Real.exp (-x) := by linarith [Real.add_one_le_exp (-x)]
    have hprod : (3 / 2 : ℝ) * Real.exp x ≤ 1 := by
      calc (3 / 2 : ℝ) * Real.exp x
          ≤ Real.exp (-x) * Real.exp x :=
            mul_le_mul_of_nonneg_right h1 (Real.exp_pos x).le
        _ = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    linarith
  · by_contra! hx_ge
    linarith [Real.add_one_le_exp x]

/-! ### Quadratic Number Field $\mathbb{Q}(\sqrt{5})$ and Logarithmic Heights for Section 3 -/

private lemma sqrt_five_poly_intCast :
    (Real.sqrt 5) ^ 2 - ((0 : ℤ) : ℝ) * Real.sqrt 5 + ((-5 : ℤ) : ℝ) = 0 := by
  push_cast
  rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]
  ring

/-- The real square root $\sqrt{5}$ is integral over $\mathbb{Q}$. -/
theorem isIntegral_rat_sqrt_five : IsIntegral ℚ (Real.sqrt 5) :=
  (Pell.isIntegral_int_of_quadratic_unit sqrt_five_poly_intCast).tower_top

/-- The quadratic intermediate field $\mathbb{Q}(\sqrt{5}) \subseteq \mathbb{R}$ is
finite-dimensional over $\mathbb{Q}$. -/
local instance instFiniteDimensionalAdjoinSqrtFive :
    FiniteDimensional ℚ (IntermediateField.adjoin ℚ {(Real.sqrt 5 : ℝ)}) :=
  IntermediateField.adjoin.finiteDimensional isIntegral_rat_sqrt_five

/-- The quadratic intermediate field $\mathbb{Q}(\sqrt{5}) \subseteq \mathbb{R}$ has degree
$[\mathbb{Q}(\sqrt{5}) : \mathbb{Q}] = 2$. -/
theorem finrank_adjoin_sqrt_five :
    Module.finrank ℚ (IntermediateField.adjoin ℚ {(Real.sqrt 5 : ℝ)}) = 2 :=
  Pell.finrank_adjoin_of_quadratic_unit sqrt_five_poly_intCast
    (Nat.Prime.irrational_sqrt (by norm_num : Nat.Prime 5))

/-- The generator $\sqrt{5}$ belongs to $\mathbb{Q}(\sqrt{5})$. -/
theorem sqrt_five_mem_adjoin_sqrt_five :
    Real.sqrt 5 ∈ IntermediateField.adjoin ℚ {(Real.sqrt 5 : ℝ)} :=
  IntermediateField.mem_adjoin_simple_self ℚ (Real.sqrt 5)

/-- The golden ratio $\alpha = (1 + \sqrt{5}) / 2$ belongs to $\mathbb{Q}(\sqrt{5})$. -/
theorem goldenRatio_mem_adjoin_sqrt_five :
    Real.goldenRatio ∈ IntermediateField.adjoin ℚ {(Real.sqrt 5 : ℝ)} := by
  let F := IntermediateField.adjoin ℚ {(Real.sqrt 5 : ℝ)}
  exact F.div_mem (F.add_mem F.one_mem sqrt_five_mem_adjoin_sqrt_five) (F.natCast_mem 2)

/-- The golden conjugate $\beta = (1 - \sqrt{5}) / 2$ belongs to $\mathbb{Q}(\sqrt{5})$. -/
theorem goldenConj_mem_adjoin_sqrt_five :
    Real.goldenConj ∈ IntermediateField.adjoin ℚ {(Real.sqrt 5 : ℝ)} := by
  let F := IntermediateField.adjoin ℚ {(Real.sqrt 5 : ℝ)}
  exact F.div_mem (F.sub_mem F.one_mem sqrt_five_mem_adjoin_sqrt_five) (F.natCast_mem 2)

/-- The absolute golden conjugate $|\beta| = (\sqrt{5} - 1) / 2 = \alpha^{-1}$ belongs to
$\mathbb{Q}(\sqrt{5})$. -/
theorem abs_goldenConj_mem_adjoin_sqrt_five :
    |Real.goldenConj| ∈ IntermediateField.adjoin ℚ {(Real.sqrt 5 : ℝ)} := by
  rw [abs_goldenConj_eq_inv_goldenRatio]
  exact (IntermediateField.adjoin ℚ {(Real.sqrt 5 : ℝ)}).inv_mem goldenRatio_mem_adjoin_sqrt_five

/-- For every natural number $n \in \mathbb{N}$, $\sqrt{5} n$ belongs to $\mathbb{Q}(\sqrt{5})$. -/
theorem sqrt_five_mul_natCast_mem_adjoin_sqrt_five (n : ℕ) :
    Real.sqrt 5 * (n : ℝ) ∈ IntermediateField.adjoin ℚ {(Real.sqrt 5 : ℝ)} :=
  (IntermediateField.adjoin ℚ {(Real.sqrt 5 : ℝ)}).mul_mem sqrt_five_mem_adjoin_sqrt_five
    ((IntermediateField.adjoin ℚ {(Real.sqrt 5 : ℝ)}).natCast_mem n)

/-- For every natural number $n \in \mathbb{N}$, $n / \sqrt{5}$ belongs to
$\mathbb{Q}(\sqrt{5})$. -/
theorem natCast_div_sqrt_five_mem_adjoin_sqrt_five (n : ℕ) :
    (n : ℝ) / Real.sqrt 5 ∈ IntermediateField.adjoin ℚ {(Real.sqrt 5 : ℝ)} :=
  (IntermediateField.adjoin ℚ {(Real.sqrt 5 : ℝ)}).div_mem
    ((IntermediateField.adjoin ℚ {(Real.sqrt 5 : ℝ)}).natCast_mem n) sqrt_five_mem_adjoin_sqrt_five

/-- As intermediate fields of $\mathbb{R}$ over $\mathbb{Q}$, $\mathbb{Q}(\alpha)$ coincides with
$\mathbb{Q}(\sqrt{5})$. -/
theorem adjoin_goldenRatio_eq_adjoin_sqrt_five :
    IntermediateField.adjoin ℚ {Real.goldenRatio} =
      IntermediateField.adjoin ℚ {(Real.sqrt 5 : ℝ)} := by
  refine le_antisymm ?_ ?_
  · rw [IntermediateField.adjoin_le_iff, Set.singleton_subset_iff]
    exact goldenRatio_mem_adjoin_sqrt_five
  · rw [IntermediateField.adjoin_le_iff, Set.singleton_subset_iff]
    let K := IntermediateField.adjoin ℚ {Real.goldenRatio}
    have hphi : Real.goldenRatio ∈ K := IntermediateField.mem_adjoin_simple_self ℚ Real.goldenRatio
    have h5 : Real.sqrt 5 = 2 * Real.goldenRatio - 1 := by
      rw [Real.goldenRatio]
      ring
    rw [h5]
    exact K.sub_mem (K.mul_mem (K.natCast_mem 2) hphi) K.one_mem

/-- The absolute logarithmic Weil height of $\alpha = (1 + \sqrt{5}) / 2$ equals
$\frac{1}{2} \log \alpha$. -/
theorem absLogHeight₁_goldenRatio_eq :
    NumberField.absLogHeight₁ Real.goldenRatio = (1 / 2) * Real.log Real.goldenRatio := by
  rw [Pell.absLogHeight₁_goldenRatio]
  ring

/-- The absolute logarithmic Weil height of $|\beta| = \alpha^{-1}$ equals
$\frac{1}{2} \log \alpha$. -/
theorem absLogHeight₁_abs_goldenConj_eq :
    NumberField.absLogHeight₁ |Real.goldenConj| = (1 / 2) * Real.log Real.goldenRatio := by
  rw [abs_goldenConj_eq_inv_goldenRatio, NumberField.absLogHeight₁_inv,
    absLogHeight₁_goldenRatio_eq]

/-- For every positive natural number $c \ge 1$, the absolute logarithmic Weil height of
$\sqrt{5} c$ equals $\log(\sqrt{5} c)$. -/
theorem absLogHeight₁_sqrt_five_mul_natCast {c : ℕ} (hc : 0 < c) :
    NumberField.absLogHeight₁ (Real.sqrt 5 * (c : ℝ)) =
      Real.log (Real.sqrt 5 * (c : ℝ)) := by
  have hc_pos : (0 : ℝ) < c := Nat.cast_pos.mpr hc
  have h5_pos : (0 : ℝ) < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
  have hprod_pos : 0 < Real.sqrt 5 * (c : ℝ) := mul_pos h5_pos hc_pos
  have hpow := NumberField.absLogHeight₁_pow (Real.sqrt 5 * (c : ℝ)) 2
  have hsq : (Real.sqrt 5 * (c : ℝ)) ^ 2 = ((5 * c ^ 2 : ℕ) : ℝ) := by
    rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]
    push_cast
    ring
  rw [hsq, NumberField.absLogHeight₁_natCast, ← hsq, Real.log_pow] at hpow
  push_cast at hpow
  linarith

/-- The absolute logarithmic Weil height of $\sqrt{5}$ equals $\log \sqrt{5}$. -/
theorem absLogHeight₁_sqrt_five_eq :
    NumberField.absLogHeight₁ (Real.sqrt 5) = Real.log (Real.sqrt 5) := by
  simpa using absLogHeight₁_sqrt_five_mul_natCast zero_lt_one

/-- For every natural number $m \in \mathbb{N}$, the absolute logarithmic Weil height of
$\sqrt{5} L_m$ equals $\log(\sqrt{5} L_m)$. -/
theorem absLogHeight₁_sqrt_five_mul_lucas (m : ℕ) :
    NumberField.absLogHeight₁ (Real.sqrt 5 * (lucas m : ℝ)) =
      Real.log (Real.sqrt 5 * (lucas m : ℝ)) :=
  absLogHeight₁_sqrt_five_mul_natCast (lucas_pos m)

/-- For every positive natural number $c \ge 1$, twice the absolute logarithmic Weil height of
$c / \sqrt{5}$ is at most $\log \max(c^2, 5)$. -/
theorem two_mul_absLogHeight₁_natCast_div_sqrt_five_le {c : ℕ} (hc : 0 < c) :
    2 * NumberField.absLogHeight₁ ((c : ℝ) / Real.sqrt 5) ≤
      Real.log (max ((c : ℝ) ^ 2) 5) := by
  let q : ℚ := (c ^ 2 : ℚ) / 5
  have hpow := NumberField.absLogHeight₁_pow ((c : ℝ) / Real.sqrt 5) 2
  have hsq : ((c : ℝ) / Real.sqrt 5) ^ 2 = (q : ℝ) := by
    dsimp [q]
    rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]
    push_cast
    rfl
  rw [hsq, NumberField.absLogHeight₁_ratCast, Height.logHeight₁_eq_log_mulHeight₁,
    Rat.mulHeight₁_eq_max] at hpow
  have hq_pos : 0 < q := by
    have hc_pos : (0 : ℚ) < c := Nat.cast_pos.mpr hc
    dsimp [q]
    positivity
  have hq_eq : (q.num : ℚ) / (q.den : ℚ) = ((c ^ 2 : ℕ) : ℚ) / (5 : ℕ) := by
    rw [Rat.num_div_den]
    dsimp [q]
    norm_num
  have hcross : q.num.natAbs * 5 = c ^ 2 * q.den := by
    have hnum_nonneg : 0 ≤ q.num := Rat.num_nonneg.mpr hq_pos.le
    have h1 : (q.num : ℚ) * 5 = ((c ^ 2 : ℕ) : ℚ) * q.den := by
      have hd1 : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
      exact (div_eq_div_iff hd1 (by norm_num)).mp (by simpa using hq_eq)
    have hZ : q.num * 5 = (c ^ 2 : ℤ) * q.den := by exact_mod_cast h1
    have habs : (q.num.natAbs : ℤ) = q.num := Int.ofNat_natAbs_of_nonneg hnum_nonneg
    rw [← habs] at hZ
    exact_mod_cast hZ
  have hdvd_den : q.den ∣ 5 := by
    refine q.reduced.symm.dvd_of_dvd_mul_left ?_
    exact ⟨c ^ 2, by rw [hcross, mul_comm]⟩
  have hden_le : q.den ≤ 5 := Nat.le_of_dvd (by decide) hdvd_den
  have hnum_le : q.num.natAbs ≤ c ^ 2 := by
    have hle5 : q.num.natAbs * 5 ≤ c ^ 2 * 5 := by
      rw [hcross]
      exact Nat.mul_le_mul_left (c ^ 2) hden_le
    exact Nat.le_of_mul_le_mul_right hle5 (by decide)
  have hmax_pos : (0 : ℝ) < (max q.num.natAbs q.den : ℕ) :=
    Nat.cast_pos.mpr (lt_of_lt_of_le q.pos (le_max_right _ _))
  have hmax_le : ((max q.num.natAbs q.den : ℕ) : ℝ) ≤ max ((c : ℝ) ^ 2) 5 := by
    rw [Nat.cast_max]
    exact max_le_max (by exact_mod_cast hnum_le) (by exact_mod_cast hden_le)
  have hlog_le := Real.log_le_log hmax_pos hmax_le
  push_cast at hpow hlog_le
  linarith

/-- Specialization of Matveev's lower bound to the quadratic field
$\mathcal{F} = \mathbb{Q}(\sqrt{5}) \subseteq \mathbb{R}$ of degree $D = 2$: for $s \ge 1$,
positive elements $\eta_j \in \mathbb{Q}(\sqrt{5})$, nonzero integer exponents
$b_j \in \mathbb{Z} \setminus \{0\}$ with $\prod_{j=1}^s \eta_j^{b_j} - 1 \ne 0$, $|b_j| \le B$,
and $\max\{2 h(\eta_j), |\log \eta_j|, 0.16\} \le A_j$, one has
$\log \lvert \prod_{j=1}^s \eta_j^{b_j} - 1 \rvert > -M(s, 2, B, A)$. -/
theorem matveev_theorem_adjoin_sqrt_five {s : ℕ} (hs : 1 ≤ s)
    (η : Fin s → IntermediateField.adjoin ℚ {(Real.sqrt 5 : ℝ)})
    (b : Fin s → ℤ) (B : ℝ) (A : Fin s → ℝ)
    (hη_pos : ∀ j : Fin s, 0 < (η j : ℝ))
    (hb_ne : ∀ j : Fin s, b j ≠ 0)
    (hΛ : PaperLib.Real.mulLinearFormSubOne b (fun j ↦ (η j : ℝ)) ≠ 0)
    (hB : ∀ j : Fin s, |(b j : ℝ)| ≤ B)
    (hA : ∀ j : Fin s,
      max (2 * NumberField.absLogHeight₁ (η j : ℝ)) (max |Real.log (η j : ℝ)| 0.16) ≤ A j) :
    -PaperLib.Real.matveevLowerBoundRHS s 2 B A <
      Real.log |PaperLib.Real.mulLinearFormSubOne b (fun j ↦ (η j : ℝ))| := by
  have h := matveev_theorem_real_field hs
    (IntermediateField.adjoin ℚ {(Real.sqrt 5 : ℝ)}) η b B A hη_pos hb_ne hΛ hB
    (by simpa only [finrank_adjoin_sqrt_five, Nat.cast_ofNat] using hA)
  rwa [finrank_adjoin_sqrt_five] at h

end Papers.arxiv_2312_02577
