module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bibekananda Maji, Tithi Sarkar,
   "Zeros of Ramanujan-type Polynomials", arXiv:2306.10283 (v1),
   https://arxiv.org/abs/2306.10283. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.BernoulliPolynomial.EvenBounds
public import Papers.arxiv_2306_10283.Defs

/-!
# Auxiliary Extremal Lemmas, Coefficient Monotonicity, and Dominance Analysis

This module formalizes the Section 3 auxiliary real-analytic lemmas, shifted Bernoulli-product
coefficient bounds, Dilcher convolution upper bounds, sieved-zeta U-shaped monotonicity,
unconditional unit-circle root simplicity of the reduced polynomials $H(z)$ and $\widetilde{H}(w)$,
and the dominance analysis (including counterexamples and positive regimes) from Bibekananda Maji
and Tithi Sarkar, *"Zeros of Ramanujan-type Polynomials"*, `arXiv:2306.10283v1`.

## Main declarations

- `Papers.«arxiv-2306.10283».auxFunF`, `Papers.«arxiv-2306.10283».auxFunF_two_mul_sub_two`,
  `Papers.«arxiv-2306.10283».auxFunF_zero`, `Papers.«arxiv-2306.10283».auxFunF_right_endpoint`,
  `Papers.«arxiv-2306.10283».auxFunF_midpoint`, `Papers.«arxiv-2306.10283».hasDerivAt_auxFunF`,
  `Papers.«arxiv-2306.10283».isMaxOn_auxFunF_Icc`,
  `Papers.«arxiv-2306.10283».auxFunF_lt_midpoint_of_ne`,
  `Papers.«arxiv-2306.10283».isMinOn_auxFunF_zero`,
  `Papers.«arxiv-2306.10283».isMinOn_auxFunF_right_endpoint`,
  `Papers.«arxiv-2306.10283».auxFunF_zero_lt_of_mem_Ioo`,
  `Papers.«arxiv-2306.10283».auxFunF_extrema_on_Icc`: auxiliary product
  $f_n(x) = (n^{x+2} - 1)(n^{2k-x} - 1)$, its derivative, global maximum at $x = k - 1$, and
  global minima at $x = 0$ and $x = 2k - 2$ on $[0, 2k - 2]$.
- `Papers.«arxiv-2306.10283».auxFunG`, `Papers.«arxiv-2306.10283».auxFunG_eq_div_auxFunF`,
  `Papers.«arxiv-2306.10283».auxFunG_two`, `Papers.«arxiv-2306.10283».auxFunG_le`: auxiliary ratio
  $g_n(x) = f_n(x) / f_2(x)$ and its sharp upper bound $(n^{k+1} - 1)^2 / (3(2^{2k} - 1))$ on
  $[0, 2k - 2]$.
- `Papers.«arxiv-2306.10283».lower_bound_abs_ramanujanTypeCoeff`,
  `Papers.«arxiv-2306.10283».upper_bound_abs_ramanujanTypeCoeff_last`,
  `Papers.«arxiv-2306.10283».sum_abs_ramanujanTypeCoeff_two`,
  `Papers.«arxiv-2306.10283».sum_mul_abs_ramanujanTypeCoeff_le`: Abramowitz–Stegun bounds on
  $|A_j|$ and $|A_{k-1}|$, exact evaluation of $\sum_{j=0}^{k-1} |A_j|$ at $n = 2$, and the
  general upper bound on $\sum_{j=0}^{k-1} c |A_j|$.
- `Papers.«arxiv-2306.10283».abs_ramanujanTypeCoeff_eq_sievedEvenZeta`,
  `Papers.«arxiv-2306.10283».abs_ramanujanTypeCoeff_strictAnti_half`,
  `Papers.«arxiv-2306.10283».abs_ramanujanTypeCoeff_mid_le`,
  `Papers.«arxiv-2306.10283».abs_ramanujanTypeCoeff_le_last`,
  `Papers.«arxiv-2306.10283».halfRamanujanTypePoly_roots_unit_circle_simple`,
  `Papers.«arxiv-2306.10283».reducedRamanujanTypePoly_roots_nonreal_unit_circle_simple`: sieved
  even zeta factorization of $|A_j|$, strict decrease toward the middle index, and unconditional
  separability and nonreal unit-circle root simplicity of $H(z)$ and $\widetilde{H}(w)$ for all
  $k \ge 1$ and $n \ge 2$.
- `Papers.«arxiv-2306.10283».prop33ConstInf`, `Papers.«arxiv-2306.10283».prop33SchinzelInf`,
  `Papers.«arxiv-2306.10283».prop33ConstInf_eq_real_sInf`,
  `Papers.«arxiv-2306.10283».prop33SchinzelInf_eq_real_sInf`,
  `Papers.«arxiv-2306.10283».prop33ConstInf_eq_prop33SchinzelInf`,
  `Papers.«arxiv-2306.10283».erratum_prop3_3_counterexample_prime`,
  `Papers.«arxiv-2306.10283».erratum_prop3_3_counterexample_ten`,
  `Papers.«arxiv-2306.10283».prop33_refuted`,
  `Papers.«arxiv-2306.10283».prop33_strict_of_n_eq_two`,
  `Papers.«arxiv-2306.10283».prop33_strict_of_k_le_four`: reduction of both complex dominance
  infima to a one-parameter real infimum, counterexamples at $(k, n) = (5, 7)$ and
  $(k, n) = (5, 10)$, literal refutation `Papers.«arxiv-2306.10283».prop33_refuted`, and strict
  dominance in the Lalin–Rogers $n = 2$ regime ($k \ge 1$) and the low-degree regime
  $1 \le k \le 4$ ($n \ge 2$).

## Source correspondence

- `main.tex`, Section 3, Lemma 3.1 (`\label{lemma3.2}`,
  eq. `\label{defn_f_p(x)}`): `Papers.«arxiv-2306.10283».auxFunF`,
  `Papers.«arxiv-2306.10283».auxFunF_def`, `Papers.«arxiv-2306.10283».auxFunF_two_mul_sub_two`,
  `Papers.«arxiv-2306.10283».auxFunF_zero`, `Papers.«arxiv-2306.10283».auxFunF_right_endpoint`,
  `Papers.«arxiv-2306.10283».auxFunF_midpoint`, `Papers.«arxiv-2306.10283».hasDerivAt_auxFunF`,
  `Papers.«arxiv-2306.10283».isMaxOn_auxFunF_Icc`,
  `Papers.«arxiv-2306.10283».auxFunF_lt_midpoint_of_ne`,
  `Papers.«arxiv-2306.10283».isMinOn_auxFunF_zero`,
  `Papers.«arxiv-2306.10283».isMinOn_auxFunF_right_endpoint`,
  `Papers.«arxiv-2306.10283».auxFunF_zero_lt_of_mem_Ioo`,
  `Papers.«arxiv-2306.10283».auxFunF_extrema_on_Icc`.
- `main.tex`, Section 3, Lemma 3.2 (`\label{lemma3.3}`,
  eqs. `\label{defn_g(x)}`, `\label{max}`, `\label{min}`): `Papers.«arxiv-2306.10283».auxFunG`,
  `Papers.«arxiv-2306.10283».auxFunG_def`, `Papers.«arxiv-2306.10283».auxFunG_eq_div_auxFunF`,
  `Papers.«arxiv-2306.10283».auxFunG_two`, `Papers.«arxiv-2306.10283».auxFunG_le`.
- `main.tex`, Section 3, eqs. `\label{lower bound Aj}`,
  `\label{upper bound A_{k-1}}`, `\label{5.9}`–`\label{5.15}`, and `\label{upp}`:
  `Papers.«arxiv-2306.10283».lower_bound_abs_ramanujanTypeCoeff`,
  `Papers.«arxiv-2306.10283».upper_bound_abs_ramanujanTypeCoeff_last`,
  `Papers.«arxiv-2306.10283».sum_abs_ramanujanTypeCoeff_two`,
  `Papers.«arxiv-2306.10283».sum_mul_abs_ramanujanTypeCoeff_le`.
- `main.tex`, Section 3, Proposition 3.3
  (`\label{Schinzel's criteria for Rama_type}`, eqs. `\label{5.4}`, `\label{0.3}`, `\label{5.16}`):
  `Papers.«arxiv-2306.10283».prop33ConstInf`, `Papers.«arxiv-2306.10283».prop33SchinzelInf`,
  `Papers.«arxiv-2306.10283».prop33ConstInf_eq_real_sInf`,
  `Papers.«arxiv-2306.10283».prop33SchinzelInf_eq_real_sInf`,
  `Papers.«arxiv-2306.10283».prop33ConstInf_eq_prop33SchinzelInf`,
  `Papers.«arxiv-2306.10283».erratum_prop3_3_counterexample_prime`,
  `Papers.«arxiv-2306.10283».erratum_prop3_3_counterexample_ten`,
  `Papers.«arxiv-2306.10283».prop33_refuted`,
  `Papers.«arxiv-2306.10283».prop33_strict_of_n_eq_two`,
  `Papers.«arxiv-2306.10283».prop33_strict_of_k_le_four`.
- `main.tex`, Section 3, proof of Theorem 1.2 (`\label{5.18}`,
  `\label{H(1)}`, unit-circle location and simplicity of zeros of $H(z)$):
  `Papers.«arxiv-2306.10283».abs_ramanujanTypeCoeff_eq_sievedEvenZeta`,
  `Papers.«arxiv-2306.10283».abs_ramanujanTypeCoeff_strictAnti_half`,
  `Papers.«arxiv-2306.10283».abs_ramanujanTypeCoeff_mid_le`,
  `Papers.«arxiv-2306.10283».abs_ramanujanTypeCoeff_le_last`,
  `Papers.«arxiv-2306.10283».halfRamanujanTypePoly_roots_unit_circle_simple`,
  `Papers.«arxiv-2306.10283».reducedRamanujanTypePoly_roots_nonreal_unit_circle_simple`.

## Formalization notes

1. **Section 3, Proposition 3.3 (`\label{Schinzel's criteria for Rama_type}`)**: For general
   $k \ge 1$ and $n \ge 2$, the proof in `arXiv:2306.10283v1` (lines 364–370 and 423–446) rewrites
   $|c A_j - A_{k-1}|$ as $(-1)^{k+1}(c A_j - A_{k-1}) = c |A_j| - |A_{k-1}|$, which requires
   $c |A_j| \ge |A_{k-1}|$ for all $0 \le j \le k - 1$, i.e., $c \ge |A_{k-1}| / \min_j |A_j|$.
   When $n \ge 3$, $|A_{k-1}| / \min_j |A_j|$ grows like $n^{k-1}$, whereas the upper bound
   $c_{n, k}$ in line 443 decays like $n^0 \cdot (1 + k) / (2k + 1)$ once $n^{2k+2} / n^{2k+2}$
   cancels; for $k = 5$ and $n \ge 7$, no positive $c$ satisfies both inequalities, and the claimed
   inequality $|A_{k-1}| \ge \inf_{|d|=1} \sum_{j=0}^{k-1} |c A_j - d A_{k-1}|$ (as well as the
   $d^{k-1-j}$ Schinzel infimum in eq. `\label{5.4}`) fails unconditionally across all
   $c, d \in \mathbb{C}$ with $|d| = 1$. Specifically,
   `Papers.«arxiv-2306.10283».erratum_prop3_3_counterexample_prime`,
   `Papers.«arxiv-2306.10283».erratum_prop3_3_counterexample_ten`, and
   `Papers.«arxiv-2306.10283».prop33_refuted` prove strict reversal at the prime base
   $(k, n) = (5, 7)$ and at $(k, n) = (5, 10)$, refuting both universally quantified Proposition 3.3
   inequalities. Meanwhile, `Papers.«arxiv-2306.10283».prop33_strict_of_n_eq_two` and
   `Papers.«arxiv-2306.10283».prop33_strict_of_k_le_four` establish strict dominance ($< |A_{k-1}|$)
   for $n = 2$ and all $k \ge 1$, and for $1 \le k \le 4$ and all $n \ge 2$. Crucially, Theorem 1.2
   itself holds unconditionally for all $k \ge 1$ and $n \ge 2$:
   `Papers.«arxiv-2306.10283».reducedRamanujanTypePoly_roots_nonreal_unit_circle_simple` proves that
   all complex roots of $H(z)$ are nonreal, simple, and lie on the unit circle via strict U-shaped
   monotonicity of $|A_j|$ and the trigonometric total-variation criterion.
-/

public section

open Polynomial
open scoped Nat

namespace Papers.arxiv_2306_10283

section AuxFunF

/-- The auxiliary product function
$f_n(x) = (n^{x+2} - 1)(n^{2k-x} - 1)$ on $\mathbb{R}$. -/
@[expose] noncomputable def auxFunF (k n : ℕ) (x : ℝ) : ℝ :=
  ((n : ℝ) ^ (x + 2) - 1) * ((n : ℝ) ^ (2 * (k : ℝ) - x) - 1)

/-- Definitional formula for `Papers.«arxiv-2306.10283».auxFunF`. -/
theorem auxFunF_def (k n : ℕ) (x : ℝ) :
    auxFunF k n x = ((n : ℝ) ^ (x + 2) - 1) * ((n : ℝ) ^ (2 * (k : ℝ) - x) - 1) :=
  rfl

/-- Reflection symmetry $f_n(2k - 2 - x) = f_n(x)$ about $x = k - 1$. -/
theorem auxFunF_two_mul_sub_two (k n : ℕ) (x : ℝ) :
    auxFunF k n (2 * (k : ℝ) - 2 - x) = auxFunF k n x := by
  rw [auxFunF_def, auxFunF_def,
    show 2 * (k : ℝ) - 2 - x + 2 = 2 * (k : ℝ) - x by ring,
    show 2 * (k : ℝ) - (2 * (k : ℝ) - 2 - x) = x + 2 by ring, mul_comm]

/-- Left-endpoint value $f_n(0) = (n^2 - 1)(n^{2k} - 1)$. -/
theorem auxFunF_zero (k n : ℕ) :
    auxFunF k n 0 = ((n : ℝ) ^ 2 - 1) * ((n : ℝ) ^ (2 * k) - 1) := by
  rw [auxFunF_def, zero_add, sub_zero,
    show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
    show ((2 : ℕ) : ℝ) * (k : ℝ) = ((2 * k : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]

/-- Right-endpoint value $f_n(2k - 2) = (n^2 - 1)(n^{2k} - 1)$. -/
theorem auxFunF_right_endpoint (k n : ℕ) :
    auxFunF k n (2 * (k : ℝ) - 2) = ((n : ℝ) ^ 2 - 1) * ((n : ℝ) ^ (2 * k) - 1) := by
  rw [show 2 * (k : ℝ) - 2 = 2 * (k : ℝ) - 2 - 0 by ring, auxFunF_two_mul_sub_two, auxFunF_zero]

/-- Midpoint value $f_n(k - 1) = (n^{k+1} - 1)^2$. -/
theorem auxFunF_midpoint (k n : ℕ) :
    auxFunF k n ((k : ℝ) - 1) = ((n : ℝ) ^ (k + 1) - 1) ^ 2 := by
  rw [auxFunF_def, show (k : ℝ) - 1 + 2 = ((k + 1 : ℕ) : ℝ) by push_cast; ring,
    show 2 * (k : ℝ) - ((k : ℝ) - 1) = ((k + 1 : ℕ) : ℝ) by push_cast; ring,
    Real.rpow_natCast, sq]

/-- Derivative of `Papers.«arxiv-2306.10283».auxFunF` for $1 \le n$:
$f_n'(x) = -n^{x+2} \log n + n^{2k-x} \log n$. -/
theorem hasDerivAt_auxFunF {k n : ℕ} (hn : 1 ≤ n) (x : ℝ) :
    HasDerivAt (auxFunF k n)
      (-((n : ℝ) ^ (x + 2)) * Real.log n + (n : ℝ) ^ (2 * (k : ℝ) - x) * Real.log n) x := by
  have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hd1 : HasDerivAt (fun t : ℝ ↦ (n : ℝ) ^ (t + 2) - 1)
      (Real.log n * 1 * (n : ℝ) ^ (x + 2)) x :=
    (((hasDerivAt_id x).add_const (2 : ℝ)).const_rpow hn0).sub_const 1
  have hd2 : HasDerivAt (fun t : ℝ ↦ (n : ℝ) ^ (2 * (k : ℝ) - t) - 1)
      (Real.log n * (-1) * (n : ℝ) ^ (2 * (k : ℝ) - x)) x :=
    (((hasDerivAt_id x).const_sub (2 * (k : ℝ))).const_rpow hn0).sub_const 1
  have hmul := (hd1.mul hd2).congr_deriv (show
    Real.log n * 1 * (n : ℝ) ^ (x + 2) * ((n : ℝ) ^ (2 * (k : ℝ) - x) - 1) +
      ((n : ℝ) ^ (x + 2) - 1) * (Real.log n * (-1) * (n : ℝ) ^ (2 * (k : ℝ) - x)) =
    -((n : ℝ) ^ (x + 2)) * Real.log n + (n : ℝ) ^ (2 * (k : ℝ) - x) * Real.log n by ring)
  exact hmul

/-- Strict uniqueness of the global maximum of `Papers.«arxiv-2306.10283».auxFunF` at $x = k - 1$
for $2 \le n$: whenever $x \ne k - 1$, $f_n(x) < f_n(k - 1)$. -/
theorem auxFunF_lt_midpoint_of_ne {k n : ℕ} (hn : 2 ≤ n) {x : ℝ} (hx : x ≠ (k : ℝ) - 1) :
    auxFunF k n x < auxFunF k n ((k : ℝ) - 1) := by
  have hn1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
  have hn0 : (0 : ℝ) < (n : ℝ) := zero_lt_one.trans hn1
  set u : ℝ := (n : ℝ) ^ (x + 2)
  set v : ℝ := (n : ℝ) ^ (2 * (k : ℝ) - x)
  set m : ℝ := (n : ℝ) ^ (k + 1)
  have hu : 0 < u := Real.rpow_pos_of_pos hn0 _
  have huv : u * v = m ^ 2 := by
    dsimp only [u, v, m]
    rw [← Real.rpow_add hn0,
      show x + 2 + (2 * (k : ℝ) - x) = ((2 * (k + 1) : ℕ) : ℝ) by push_cast; ring,
      Real.rpow_natCast, pow_mul']
  have hum : u ≠ m := by
    intro heq
    have hm_rpow : m = (n : ℝ) ^ (((k + 1 : ℕ) : ℝ)) := (Real.rpow_natCast _ _).symm
    have hinj := (Real.strictMono_rpow_of_base_gt_one hn1).injective (heq.trans hm_rpow)
    apply hx
    push_cast at hinj
    linarith
  have hid : u * (auxFunF k n ((k : ℝ) - 1) - auxFunF k n x) = (u - m) ^ 2 := by
    rw [auxFunF_midpoint, auxFunF_def]
    dsimp only [u, v, m]
    linear_combination -(u - 1) * huv
  have hsq_pos : 0 < (u - m) ^ 2 := sq_pos_iff.mpr (sub_ne_zero.mpr hum)
  have hsub_pos : 0 < auxFunF k n ((k : ℝ) - 1) - auxFunF k n x :=
    pos_of_mul_pos_right (hid.symm ▸ hsq_pos) hu.le
  linarith

/-- For $2 \le n$, `Papers.«arxiv-2306.10283».auxFunF k n` attains its maximum on $[0, 2k - 2]$ at
$x = k - 1$. -/
theorem isMaxOn_auxFunF_Icc {k n : ℕ} (hn : 2 ≤ n) :
    IsMaxOn (auxFunF k n) (Set.Icc 0 (2 * (k : ℝ) - 2)) ((k : ℝ) - 1) := by
  rw [isMaxOn_iff]
  intro x _
  by_cases hx : x = (k : ℝ) - 1
  · rw [hx]
  · exact (auxFunF_lt_midpoint_of_ne hn hx).le

/-- Strict interior lower bound for `Papers.«arxiv-2306.10283».auxFunF`: for $2 \le n$ and
$x \in (0, 2k - 2)$, $f_n(0) < f_n(x)$. -/
theorem auxFunF_zero_lt_of_mem_Ioo {k n : ℕ} (hn : 2 ≤ n) {x : ℝ}
    (hx : x ∈ Set.Ioo 0 (2 * (k : ℝ) - 2)) :
    auxFunF k n 0 < auxFunF k n x := by
  have hn1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
  have hn0 : (0 : ℝ) < (n : ℝ) := zero_lt_one.trans hn1
  set u : ℝ := (n : ℝ) ^ (x + 2)
  set v : ℝ := (n : ℝ) ^ (2 * (k : ℝ) - x)
  set a : ℝ := (n : ℝ) ^ 2
  set b : ℝ := (n : ℝ) ^ (2 * k)
  have hu : 0 < u := Real.rpow_pos_of_pos hn0 _
  have huv : u * v = a * b := by
    dsimp only [u, v, a, b]
    rw [← Real.rpow_add hn0,
      show x + 2 + (2 * (k : ℝ) - x) = ((2 + 2 * k : ℕ) : ℝ) by push_cast; ring,
      Real.rpow_natCast, pow_add]
  have hau : a < u := by
    dsimp only [a, u]
    rw [← Real.rpow_natCast]
    exact Real.strictMono_rpow_of_base_gt_one hn1 (by push_cast; linarith [hx.1])
  have hub : u < b := by
    dsimp only [u, b]
    rw [← Real.rpow_natCast]
    exact Real.strictMono_rpow_of_base_gt_one hn1 (by push_cast; linarith [hx.2])
  have hid : u * (auxFunF k n x - auxFunF k n 0) = (u - a) * (b - u) := by
    rw [auxFunF_def, auxFunF_zero]
    dsimp only [u, v, a, b]
    linear_combination (u - 1) * huv
  have hpos : 0 < (u - a) * (b - u) := mul_pos (sub_pos.mpr hau) (sub_pos.mpr hub)
  have hsub_pos : 0 < auxFunF k n x - auxFunF k n 0 :=
    pos_of_mul_pos_right (hid.symm ▸ hpos) hu.le
  linarith

/-- For $2 \le n$, `Papers.«arxiv-2306.10283».auxFunF k n` attains its minimum on $[0, 2k - 2]$ at
$x = 0$. -/
theorem isMinOn_auxFunF_zero {k n : ℕ} (hn : 2 ≤ n) :
    IsMinOn (auxFunF k n) (Set.Icc 0 (2 * (k : ℝ) - 2)) 0 := by
  rw [isMinOn_iff]
  intro x hx
  rcases eq_or_lt_of_le hx.1 with rfl | hx1
  · exact le_rfl
  · rcases eq_or_lt_of_le hx.2 with rfl | hx2
    · rw [auxFunF_right_endpoint, auxFunF_zero]
    · exact (auxFunF_zero_lt_of_mem_Ioo hn ⟨hx1, hx2⟩).le

/-- For $2 \le n$, `Papers.«arxiv-2306.10283».auxFunF k n` attains its minimum on $[0, 2k - 2]$ at
$x = 2k - 2$. -/
theorem isMinOn_auxFunF_right_endpoint {k n : ℕ} (hn : 2 ≤ n) :
    IsMinOn (auxFunF k n) (Set.Icc 0 (2 * (k : ℝ) - 2)) (2 * (k : ℝ) - 2) := by
  rw [isMinOn_iff]
  intro x hx
  rw [auxFunF_right_endpoint, ← auxFunF_zero]
  exact isMinOn_auxFunF_zero hn hx

/-- Complete extrema summary for `Papers.«arxiv-2306.10283».auxFunF` on $[0, 2k - 2]$ for
$1 \le k$ and $2 \le n$: the midpoint $k - 1 \in [0, 2k - 2]$ is the unique global maximizer on
$[0, 2k - 2]$ with value $(n^{k+1} - 1)^2$, and the endpoints $0, 2k - 2 \in [0, 2k - 2]$ are
the global minimizers with common value $(n^2 - 1)(n^{2k} - 1)$. -/
theorem auxFunF_extrema_on_Icc {k n : ℕ} (hk : 1 ≤ k) (hn : 2 ≤ n) :
    ((k : ℝ) - 1) ∈ Set.Icc (0 : ℝ) (2 * (k : ℝ) - 2) ∧
      (0 : ℝ) ∈ Set.Icc (0 : ℝ) (2 * (k : ℝ) - 2) ∧
      (2 * (k : ℝ) - 2) ∈ Set.Icc (0 : ℝ) (2 * (k : ℝ) - 2) ∧
      IsMaxOn (auxFunF k n) (Set.Icc 0 (2 * (k : ℝ) - 2)) ((k : ℝ) - 1) ∧
      (∀ x ∈ Set.Icc (0 : ℝ) (2 * (k : ℝ) - 2),
        x ≠ (k : ℝ) - 1 → auxFunF k n x < auxFunF k n ((k : ℝ) - 1)) ∧
      IsMinOn (auxFunF k n) (Set.Icc 0 (2 * (k : ℝ) - 2)) 0 ∧
      IsMinOn (auxFunF k n) (Set.Icc 0 (2 * (k : ℝ) - 2)) (2 * (k : ℝ) - 2) ∧
      auxFunF k n 0 = ((n : ℝ) ^ 2 - 1) * ((n : ℝ) ^ (2 * k) - 1) ∧
      auxFunF k n (2 * (k : ℝ) - 2) = ((n : ℝ) ^ 2 - 1) * ((n : ℝ) ^ (2 * k) - 1) := by
  have hkR : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  refine ⟨⟨by linarith, by linarith⟩, ⟨le_rfl, by linarith⟩, ⟨by linarith, le_rfl⟩,
    isMaxOn_auxFunF_Icc hn, fun _ _ hne ↦ auxFunF_lt_midpoint_of_ne hn hne,
    isMinOn_auxFunF_zero hn, isMinOn_auxFunF_right_endpoint hn,
    auxFunF_zero k n, auxFunF_right_endpoint k n⟩

end AuxFunF

section AuxFunG

/-- The auxiliary ratio function
$g_n(x) = \frac{n^{x+2} - 1}{2^{x+2} - 1} \cdot \frac{n^{2k-x} - 1}{2^{2k-x} - 1}$
on $\mathbb{R}$. -/
@[expose] noncomputable def auxFunG (k n : ℕ) (x : ℝ) : ℝ :=
  (((n : ℝ) ^ (x + 2) - 1) / ((2 : ℝ) ^ (x + 2) - 1)) *
    (((n : ℝ) ^ (2 * (k : ℝ) - x) - 1) / ((2 : ℝ) ^ (2 * (k : ℝ) - x) - 1))

/-- Definitional formula for `Papers.«arxiv-2306.10283».auxFunG`. -/
theorem auxFunG_def (k n : ℕ) (x : ℝ) :
    auxFunG k n x =
      (((n : ℝ) ^ (x + 2) - 1) / ((2 : ℝ) ^ (x + 2) - 1)) *
        (((n : ℝ) ^ (2 * (k : ℝ) - x) - 1) / ((2 : ℝ) ^ (2 * (k : ℝ) - x) - 1)) :=
  rfl

/-- Representation of `Papers.«arxiv-2306.10283».auxFunG` as the ratio $f_n(x) / f_2(x)$. -/
theorem auxFunG_eq_div_auxFunF (k n : ℕ) (x : ℝ) :
    auxFunG k n x = auxFunF k n x / auxFunF k 2 x := by
  rw [auxFunG_def, auxFunF_def, auxFunF_def, Nat.cast_ofNat, div_mul_div_comm]

/-- At $n = 2$, `Papers.«arxiv-2306.10283».auxFunG k 2 x = 1` for every $x \in [0, 2k - 2]$. -/
@[simp]
theorem auxFunG_two {k : ℕ} {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) (2 * (k : ℝ) - 2)) :
    auxFunG k 2 x = 1 := by
  have h1 : 1 < (2 : ℝ) ^ (x + 2) :=
    Real.one_lt_rpow (by norm_num) (by linarith [hx.1])
  have h2 : 1 < (2 : ℝ) ^ (2 * (k : ℝ) - x) :=
    Real.one_lt_rpow (by norm_num) (by linarith [hx.2])
  rw [auxFunG_def, Nat.cast_ofNat, div_self (by linarith), div_self (by linarith), mul_one]

/-- Upper bound $g_n(x) \le \frac{(n^{k+1} - 1)^2}{3(2^{2k} - 1)}$ for $1 \le k$, $2 \le n$, and
$x \in [0, 2k - 2]$. -/
theorem auxFunG_le {k n : ℕ} (hk : 1 ≤ k) (hn : 2 ≤ n) {x : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) (2 * (k : ℝ) - 2)) :
    auxFunG k n x ≤ ((n : ℝ) ^ (k + 1) - 1) ^ 2 / (3 * ((2 : ℝ) ^ (2 * k) - 1)) := by
  rw [auxFunG_eq_div_auxFunF]
  have hmax : auxFunF k n x ≤ ((n : ℝ) ^ (k + 1) - 1) ^ 2 :=
    auxFunF_midpoint k n ▸ isMaxOn_auxFunF_Icc hn hx
  have hmin : 3 * ((2 : ℝ) ^ (2 * k) - 1) ≤ auxFunF k 2 x := by
    have h0 := isMinOn_auxFunF_zero (k := k) (n := 2) le_rfl hx
    rw [auxFunF_zero] at h0
    norm_num at h0
    exact h0
  have h2k : 1 < (2 : ℝ) ^ (2 * k) := one_lt_pow₀ one_lt_two (by omega)
  have hden_pos : 0 < 3 * ((2 : ℝ) ^ (2 * k) - 1) := by linarith
  calc auxFunF k n x / auxFunF k 2 x
      ≤ ((n : ℝ) ^ (k + 1) - 1) ^ 2 / auxFunF k 2 x :=
        div_le_div_of_nonneg_right hmax (hden_pos.trans_le hmin).le
    _ ≤ ((n : ℝ) ^ (k + 1) - 1) ^ 2 / (3 * ((2 : ℝ) ^ (2 * k) - 1)) :=
        div_le_div_of_nonneg_left (sq_nonneg _) hden_pos hmin

end AuxFunG

section CoeffBoundsAndDilcherSum

/-- Strict lower bound
$\frac{4(n^{2j+2} - 1)(n^{2k-2j} - 1)}{(2\pi)^{2k+2}} < |A_j|$ for $2 \le n$ and $j < k$. -/
theorem lower_bound_abs_ramanujanTypeCoeff {k n j : ℕ} (hn : 2 ≤ n) (hj : j < k) :
    4 * ((n : ℝ) ^ (2 * j + 2) - 1) * ((n : ℝ) ^ (2 * k - 2 * j) - 1) /
        (2 * Real.pi) ^ (2 * k + 2) <
      |ramanujanTypeCoeff k n j| := by
  have hn1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
  have hp1 : 0 < (n : ℝ) ^ (2 * j + 2) - 1 := sub_pos.mpr (one_lt_pow₀ hn1 (by omega))
  have hp2 : 0 < (n : ℝ) ^ (2 * k - 2 * j) - 1 := sub_pos.mpr (one_lt_pow₀ hn1 (by omega))
  have hb1 := (bernoulli_even_abs_bounds (n := j + 1) (by omega)).1
  have hb2 := (bernoulli_even_abs_bounds (n := k - j) (by omega)).1
  rw [show 2 * (j + 1) = 2 * j + 2 by omega] at hb1
  rw [show 2 * (k - j) = 2 * k - 2 * j by omega] at hb2
  have hfac1 : (0 : ℝ) < ((2 * j + 2)! : ℝ) := by positivity
  have hfac2 : (0 : ℝ) < ((2 * k - 2 * j)! : ℝ) := by positivity
  have hmul_b :
      (2 * ((2 * j + 2)! : ℝ) / (2 * Real.pi) ^ (2 * j + 2)) *
        (2 * ((2 * k - 2 * j)! : ℝ) / (2 * Real.pi) ^ (2 * k - 2 * j)) <
      |(_root_.bernoulli (2 * j + 2) : ℝ)| * |(_root_.bernoulli (2 * k - 2 * j) : ℝ)| :=
    mul_lt_mul'' hb1 hb2 (by positivity) (by positivity)
  have hrew : |ramanujanTypeCoeff k n j| =
      ((n : ℝ) ^ (2 * j + 2) - 1) * ((n : ℝ) ^ (2 * k - 2 * j) - 1) *
        (|(_root_.bernoulli (2 * j + 2) : ℝ)| * |(_root_.bernoulli (2 * k - 2 * j) : ℝ)|) /
        (((2 * j + 2)! : ℝ) * ((2 * k - 2 * j)! : ℝ)) := by
    rw [ramanujanTypeCoeff_def, abs_mul, abs_mul, abs_div, abs_mul, abs_mul,
      abs_of_pos hp1, abs_of_pos hp2, abs_of_pos hfac1, abs_of_pos hfac2]
    ring
  rw [hrew]
  have hdiv_lt :
      ((n : ℝ) ^ (2 * j + 2) - 1) * ((n : ℝ) ^ (2 * k - 2 * j) - 1) *
          ((2 * ((2 * j + 2)! : ℝ) / (2 * Real.pi) ^ (2 * j + 2)) *
            (2 * ((2 * k - 2 * j)! : ℝ) / (2 * Real.pi) ^ (2 * k - 2 * j))) /
          (((2 * j + 2)! : ℝ) * ((2 * k - 2 * j)! : ℝ)) <
        ((n : ℝ) ^ (2 * j + 2) - 1) * ((n : ℝ) ^ (2 * k - 2 * j) - 1) *
          (|(_root_.bernoulli (2 * j + 2) : ℝ)| * |(_root_.bernoulli (2 * k - 2 * j) : ℝ)|) /
          (((2 * j + 2)! : ℝ) * ((2 * k - 2 * j)! : ℝ)) :=
    div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hmul_b (mul_pos hp1 hp2))
      (mul_pos hfac1 hfac2)
  refine lt_of_eq_of_lt ?_ hdiv_lt
  have hpi_add : (2 * Real.pi) ^ (2 * j + 2) * (2 * Real.pi) ^ (2 * k - 2 * j) =
      (2 * Real.pi) ^ (2 * k + 2) := by
    rw [← pow_add, show 2 * j + 2 + (2 * k - 2 * j) = 2 * k + 2 by omega]
  rw [← hpi_add]
  field_simp [hfac1.ne', hfac2.ne']
  norm_num

/-- Strict upper bound
$|A_{k-1}| < \frac{8(n^{2k} - 1)(n^2 - 1)}{(2\pi)^{2k+2}(1 - 2^{1-2k})}$ for $1 \le k$ and
$2 \le n$. -/
theorem upper_bound_abs_ramanujanTypeCoeff_last {k n : ℕ} (hk : 1 ≤ k) (hn : 2 ≤ n) :
    |ramanujanTypeCoeff k n (k - 1)| <
      8 * ((n : ℝ) ^ (2 * k) - 1) * ((n : ℝ) ^ 2 - 1) /
        ((2 * Real.pi) ^ (2 * k + 2) * (1 - (2 : ℝ) ^ (1 - (2 * (k : ℤ))))) := by
  have hn1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
  have hp1 : 0 < (n : ℝ) ^ (2 * k) - 1 := sub_pos.mpr (one_lt_pow₀ hn1 (by omega))
  have hp2 : 0 < (n : ℝ) ^ 2 - 1 := sub_pos.mpr (one_lt_pow₀ hn1 two_ne_zero)
  have hb1 := (bernoulli_even_abs_bounds hk).2
  have hb2 := (bernoulli_even_abs_bounds (n := 1) le_rfl).2
  rw [Nat.mul_one] at hb2
  have hfac1 : (0 : ℝ) < ((2 * k)! : ℝ) := by positivity
  have hfac2 : (0 : ℝ) < (2! : ℝ) := by positivity
  have hmul_b :
      |(_root_.bernoulli (2 * k) : ℝ)| * |(_root_.bernoulli 2 : ℝ)| <
        (2 * ((2 * k)! : ℝ) / ((2 * Real.pi) ^ (2 * k) * (1 - (2 : ℝ) ^ (1 - (2 * (k : ℤ)))))) *
          (2 * (2! : ℝ) / ((2 * Real.pi) ^ 2 * (1 - (2 : ℝ) ^ (1 - (2 * (1 : ℤ)))))) :=
    mul_lt_mul'' hb1 hb2 (abs_nonneg _) (abs_nonneg _)
  have hrew : |ramanujanTypeCoeff k n (k - 1)| =
      ((n : ℝ) ^ (2 * k) - 1) * ((n : ℝ) ^ 2 - 1) *
        (|(_root_.bernoulli (2 * k) : ℝ)| * |(_root_.bernoulli 2 : ℝ)|) /
        (((2 * k)! : ℝ) * (2! : ℝ)) := by
    rw [ramanujanTypeCoeff_def, show 2 * (k - 1) + 2 = 2 * k by omega,
      show 2 * k - 2 * (k - 1) = 2 by omega, abs_mul, abs_mul, abs_div, abs_mul, abs_mul,
      abs_of_pos hp1, abs_of_pos hp2, abs_of_pos hfac1, abs_of_pos hfac2]
    ring
  rw [hrew]
  refine (div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hmul_b (mul_pos hp1 hp2))
    (mul_pos hfac1 hfac2)).trans_eq ?_
  have hz1 : 1 - (2 : ℝ) ^ (1 - (2 * (1 : ℤ))) = 1 / 2 := by
    rw [show (1 : ℤ) - 2 * (1 : ℤ) = -1 by norm_num, zpow_neg_one]; norm_num
  have hlt_pow : (2 : ℝ) ^ (1 - (2 * (k : ℤ))) < 1 := by
    simpa using zpow_lt_zpow_right₀ (by norm_num : (1 : ℝ) < 2) (by omega : 1 - 2 * (k : ℤ) < 0)
  have h1m_ne : 1 - (2 : ℝ) ^ (1 - (2 * (k : ℤ))) ≠ 0 := sub_ne_zero.mpr hlt_pow.ne'
  rw [hz1, pow_add (2 * Real.pi) (2 * k) 2]
  field_simp [hfac1.ne', hfac2.ne', h1m_ne]
  ring

private lemma abs_ramanujanTypeCoeff_eq_auxFunG_mul_choose {k n j : ℕ} (hn : 1 ≤ n) (hj : j < k) :
    |ramanujanTypeCoeff k n j| =
      ((2 : ℝ) ^ (2 * k) / ((2 * k + 2)! : ℝ)) * auxFunG k n (2 * (j : ℝ)) *
        (((2 * k + 2).choose (2 * j + 2) : ℝ) *
          |(bernoulliFun (2 * j + 2) (1 / 2) - bernoulliFun (2 * j + 2) 0) *
            (bernoulliFun (2 * k - 2 * j) (1 / 2) - bernoulliFun (2 * k - 2 * j) 0)|) := by
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hp1 : 0 ≤ (n : ℝ) ^ (2 * j + 2) - 1 := sub_nonneg.mpr (one_le_pow₀ hn1)
  have hp2 : 0 ≤ (n : ℝ) ^ (2 * k - 2 * j) - 1 := sub_nonneg.mpr (one_le_pow₀ hn1)
  have hb_half : ∀ r : ℕ, 1 ≤ r →
      |(_root_.bernoulli (2 * r) : ℝ)| =
        |bernoulliFun (2 * r) (1 / 2) - bernoulliFun (2 * r) 0| *
          (2 : ℝ) ^ (2 * r) / (2 * ((2 : ℝ) ^ (2 * r) - 1)) := by
    intro r hr
    rw [Bernoulli.bernoulli_two_mul_eq_bernoulliFun_half_sub_zero_div hr, abs_div, abs_mul,
      abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hz : (2 : ℝ) ^ (-(2 * (r : ℤ))) = 1 / (2 : ℝ) ^ (2 * r) := by
      rw [show -(2 * (r : ℤ)) = -((2 * r : ℕ) : ℤ) by omega, zpow_neg, zpow_natCast, one_div]
    have h2r : 1 < (2 : ℝ) ^ (2 * r) := one_lt_pow₀ one_lt_two (by omega)
    have hsub : |(2 : ℝ) ^ (-(2 * (r : ℤ))) - 1| =
        ((2 : ℝ) ^ (2 * r) - 1) / (2 : ℝ) ^ (2 * r) := by
      rw [hz, abs_of_neg (sub_neg.mpr (by rw [div_lt_one (by positivity)]; exact h2r))]
      field_simp
      ring
    rw [hsub]
    field_simp [(sub_pos.mpr h2r).ne']
  have hb1 := hb_half (j + 1) (by omega)
  have hb2 := hb_half (k - j) (by omega)
  rw [show 2 * (j + 1) = 2 * j + 2 by omega] at hb1
  rw [show 2 * (k - j) = 2 * k - 2 * j by omega] at hb2
  have hchoose_nat := Nat.choose_mul_factorial_mul_factorial (by omega : 2 * j + 2 ≤ 2 * k + 2)
  rw [show 2 * k + 2 - (2 * j + 2) = 2 * k - 2 * j by omega] at hchoose_nat
  have hchoose : ((2 * k + 2).choose (2 * j + 2) : ℝ) *
      ((2 * j + 2)! : ℝ) * ((2 * k - 2 * j)! : ℝ) = ((2 * k + 2)! : ℝ) := by
    exact_mod_cast hchoose_nat
  have hauxG : auxFunG k n (2 * (j : ℝ)) =
      (((n : ℝ) ^ (2 * j + 2) - 1) / ((2 : ℝ) ^ (2 * j + 2) - 1)) *
        (((n : ℝ) ^ (2 * k - 2 * j) - 1) / ((2 : ℝ) ^ (2 * k - 2 * j) - 1)) := by
    rw [auxFunG_def,
      show 2 * (j : ℝ) + 2 = ((2 * j + 2 : ℕ) : ℝ) by push_cast; ring,
      show 2 * (k : ℝ) - 2 * (j : ℝ) = ((2 * k - 2 * j : ℕ) : ℝ) by
        rw [Nat.cast_sub (by omega : 2 * j ≤ 2 * k)]; push_cast; ring,
      Real.rpow_natCast, Real.rpow_natCast, Real.rpow_natCast, Real.rpow_natCast]
  have h2a : 0 < (2 : ℝ) ^ (2 * j + 2) - 1 :=
    sub_pos.mpr (one_lt_pow₀ one_lt_two (by omega))
  have h2b : 0 < (2 : ℝ) ^ (2 * k - 2 * j) - 1 :=
    sub_pos.mpr (one_lt_pow₀ one_lt_two (by omega))
  have hfac1 : (0 : ℝ) < ((2 * j + 2)! : ℝ) := by positivity
  have hfac2 : (0 : ℝ) < ((2 * k - 2 * j)! : ℝ) := by positivity
  have hpow2 : (2 : ℝ) ^ (2 * j + 2) * (2 : ℝ) ^ (2 * k - 2 * j) = 4 * (2 : ℝ) ^ (2 * k) := by
    rw [← pow_add, show 2 * j + 2 + (2 * k - 2 * j) = 2 * k + 2 by omega, pow_add]
    norm_num
    ring
  rw [ramanujanTypeCoeff_def, abs_mul, abs_mul, abs_div, abs_mul, abs_mul,
    abs_of_nonneg hp1, abs_of_nonneg hp2, abs_of_pos hfac1, abs_of_pos hfac2,
    hb1, hb2, hauxG, abs_mul]
  rw [← hchoose]
  field_simp [h2a.ne', h2b.ne', hfac1.ne', hfac2.ne',
    (Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega : 2 * j + 2 ≤ 2 * k + 2)).ne' :
      ((2 * k + 2).choose (2 * j + 2) : ℝ) ≠ 0)]
  linear_combination ((n : ℝ) ^ (2 * j + 2) - 1) * ((n : ℝ) ^ (2 * k - 2 * j) - 1) *
    |bernoulliFun (2 * j + 2) (1 / 2) - bernoulliFun (2 * j + 2) 0| *
    |bernoulliFun (2 * k - 2 * j) (1 / 2) - bernoulliFun (2 * k - 2 * j) 0| * hpow2

/-- Exact evaluation of $\sum_{j=0}^{k-1} |A_j|$ at $n = 2$ for $1 \le k$:
$\sum_{j=0}^{k-1} |A_j| = \frac{(2^{2k+2} - 1)(2k + 1)}{(2k + 2)!} |B_{2k+2}|$. -/
theorem sum_abs_ramanujanTypeCoeff_two {k : ℕ} (hk : 1 ≤ k) :
    ∑ j ∈ Finset.range k, |ramanujanTypeCoeff k 2 j| =
      ((2 : ℝ) ^ (2 * k + 2) - 1) * (2 * (k : ℝ) + 1) / ((2 * k + 2)! : ℝ) *
        |(_root_.bernoulli (2 * k + 2) : ℝ)| := by
  have hcongr : ∀ j ∈ Finset.range k,
      |ramanujanTypeCoeff k 2 j| =
        ((2 : ℝ) ^ (2 * k) / ((2 * k + 2)! : ℝ)) *
          (((2 * k + 2).choose (2 * j + 2) : ℝ) *
            |(bernoulliFun (2 * j + 2) (1 / 2) - bernoulliFun (2 * j + 2) 0) *
              (bernoulliFun (2 * k - 2 * j) (1 / 2) - bernoulliFun (2 * k - 2 * j) 0)|) := by
    intro j hj
    have hjlt : j < k := Finset.mem_range.mp hj
    have hmem : (2 * (j : ℝ)) ∈ Set.Icc (0 : ℝ) (2 * (k : ℝ) - 2) := by
      have hle : (j : ℝ) ≤ (k : ℝ) - 1 := by
        have h1 : j ≤ k - 1 := by omega
        have h2 : (j : ℝ) ≤ ((k - 1 : ℕ) : ℝ) := by exact_mod_cast h1
        rwa [Nat.cast_sub hk, Nat.cast_one] at h2
      exact ⟨by positivity, by linarith⟩
    rw [abs_ramanujanTypeCoeff_eq_auxFunG_mul_choose (by decide) hjlt, auxFunG_two hmem, mul_one]
  rw [Finset.sum_congr rfl hcongr, ← Finset.mul_sum,
    Bernoulli.sum_choose_abs_bernoulliFun_half_sub_zero_eq_abs hk]
  have hzpow : 4 * (2 : ℝ) ^ (2 * k) * (1 - (2 : ℝ) ^ (-(2 * (k : ℤ) + 2))) =
      (2 : ℝ) ^ (2 * k + 2) - 1 := by
    have h4 : 4 * (2 : ℝ) ^ (2 * k) = (2 : ℝ) ^ (2 * k + 2) := by rw [pow_add]; norm_num; ring
    rw [h4, show -(2 * (k : ℤ) + 2) = -((2 * k + 2 : ℕ) : ℤ) by push_cast; ring,
      zpow_neg, zpow_natCast, mul_sub, mul_one, mul_inv_cancel₀ (by positivity)]
  calc ((2 : ℝ) ^ (2 * k) / ((2 * k + 2)! : ℝ)) *
          (4 * (2 * (k : ℝ) + 1) * (1 - (2 : ℝ) ^ (-(2 * (k : ℤ) + 2))) *
            |(_root_.bernoulli (2 * k + 2) : ℝ)|)
      = (4 * (2 : ℝ) ^ (2 * k) * (1 - (2 : ℝ) ^ (-(2 * (k : ℤ) + 2)))) *
          (2 * (k : ℝ) + 1) / ((2 * k + 2)! : ℝ) * |(_root_.bernoulli (2 * k + 2) : ℝ)| := by ring
    _ = ((2 : ℝ) ^ (2 * k + 2) - 1) * (2 * (k : ℝ) + 1) / ((2 * k + 2)! : ℝ) *
          |(_root_.bernoulli (2 * k + 2) : ℝ)| := by rw [hzpow]

/-- Upper bound on the weighted coefficient sum $\sum_{j=0}^{k-1} c |A_j|$ for $1 \le k$,
$2 \le n$, and $0 \le c$. -/
theorem sum_mul_abs_ramanujanTypeCoeff_le {k n : ℕ} (hk : 1 ≤ k) (hn : 2 ≤ n) {c : ℝ}
    (hc : 0 ≤ c) :
    ∑ j ∈ Finset.range k, c * |ramanujanTypeCoeff k n j| ≤
      ((2 : ℝ) ^ (2 * k + 2) * c / ((2 * k + 2)! : ℝ)) *
        (((n : ℝ) ^ (k + 1) - 1) ^ 2 / (3 * ((2 : ℝ) ^ (2 * k) - 1))) *
        (2 * (k : ℝ) + 1) * (1 - (2 : ℝ) ^ (-(2 * (k : ℤ) + 2))) *
        |(_root_.bernoulli (2 * k + 2) : ℝ)| := by
  set U : ℝ := ((n : ℝ) ^ (k + 1) - 1) ^ 2 / (3 * ((2 : ℝ) ^ (2 * k) - 1))
  have hterm : ∀ j ∈ Finset.range k,
      c * |ramanujanTypeCoeff k n j| ≤
        c * ((2 : ℝ) ^ (2 * k) / ((2 * k + 2)! : ℝ)) * U *
          (((2 * k + 2).choose (2 * j + 2) : ℝ) *
            |(bernoulliFun (2 * j + 2) (1 / 2) - bernoulliFun (2 * j + 2) 0) *
              (bernoulliFun (2 * k - 2 * j) (1 / 2) - bernoulliFun (2 * k - 2 * j) 0)|) := by
    intro j hj
    have hjlt : j < k := Finset.mem_range.mp hj
    have hmem : (2 * (j : ℝ)) ∈ Set.Icc (0 : ℝ) (2 * (k : ℝ) - 2) := by
      have hle : (j : ℝ) ≤ (k : ℝ) - 1 := by
        have h1 : j ≤ k - 1 := by omega
        have h2 : (j : ℝ) ≤ ((k - 1 : ℕ) : ℝ) := by exact_mod_cast h1
        rwa [Nat.cast_sub hk, Nat.cast_one] at h2
      exact ⟨by positivity, by linarith⟩
    rw [abs_ramanujanTypeCoeff_eq_auxFunG_mul_choose (by omega) hjlt]
    have hg : auxFunG k n (2 * (j : ℝ)) ≤ U := auxFunG_le hk hn hmem
    have hnonneg_r : 0 ≤ ((2 * k + 2).choose (2 * j + 2) : ℝ) *
        |(bernoulliFun (2 * j + 2) (1 / 2) - bernoulliFun (2 * j + 2) 0) *
          (bernoulliFun (2 * k - 2 * j) (1 / 2) - bernoulliFun (2 * k - 2 * j) 0)| := by positivity
    have hnonneg_l : 0 ≤ c * ((2 : ℝ) ^ (2 * k) / ((2 * k + 2)! : ℝ)) := by positivity
    calc c * (((2 : ℝ) ^ (2 * k) / ((2 * k + 2)! : ℝ)) * auxFunG k n (2 * (j : ℝ)) *
            (((2 * k + 2).choose (2 * j + 2) : ℝ) *
              |(bernoulliFun (2 * j + 2) (1 / 2) - bernoulliFun (2 * j + 2) 0) *
                (bernoulliFun (2 * k - 2 * j) (1 / 2) - bernoulliFun (2 * k - 2 * j) 0)|))
        = (c * ((2 : ℝ) ^ (2 * k) / ((2 * k + 2)! : ℝ))) * auxFunG k n (2 * (j : ℝ)) *
            (((2 * k + 2).choose (2 * j + 2) : ℝ) *
              |(bernoulliFun (2 * j + 2) (1 / 2) - bernoulliFun (2 * j + 2) 0) *
                (bernoulliFun (2 * k - 2 * j) (1 / 2) - bernoulliFun (2 * k - 2 * j) 0)|) := by
          ring
      _ ≤ (c * ((2 : ℝ) ^ (2 * k) / ((2 * k + 2)! : ℝ))) * U *
            (((2 * k + 2).choose (2 * j + 2) : ℝ) *
              |(bernoulliFun (2 * j + 2) (1 / 2) - bernoulliFun (2 * j + 2) 0) *
                (bernoulliFun (2 * k - 2 * j) (1 / 2) - bernoulliFun (2 * k - 2 * j) 0)|) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hg hnonneg_l) hnonneg_r
  refine (Finset.sum_le_sum hterm).trans_eq ?_
  rw [← Finset.mul_sum, Bernoulli.sum_choose_abs_bernoulliFun_half_sub_zero_eq_abs hk]
  have h4 : (2 : ℝ) ^ (2 * k) * 4 = (2 : ℝ) ^ (2 * k + 2) := by rw [pow_add]; norm_num
  calc c * ((2 : ℝ) ^ (2 * k) / ((2 * k + 2)! : ℝ)) * U *
          (4 * (2 * (k : ℝ) + 1) * (1 - (2 : ℝ) ^ (-(2 * (k : ℤ) + 2))) *
            |(_root_.bernoulli (2 * k + 2) : ℝ)|)
      = (((2 : ℝ) ^ (2 * k) * 4) * c / ((2 * k + 2)! : ℝ)) * U *
          (2 * (k : ℝ) + 1) * (1 - (2 : ℝ) ^ (-(2 * (k : ℤ) + 2))) *
          |(_root_.bernoulli (2 * k + 2) : ℝ)| := by ring
    _ = _ := by rw [h4]

end CoeffBoundsAndDilcherSum

section SievedZetaAndUnitCircleSimplicity

/-- Factorization of `|ramanujanTypeCoeff k n j|` in terms of `Bernoulli.sievedEvenZeta` for
$1 \le n$ and $j < k$:
$|A_j| = \frac{4 n^{2k+2}}{(2\pi)^{2k+2}} S_n(j + 1) S_n(k - j)$. -/
theorem abs_ramanujanTypeCoeff_eq_sievedEvenZeta {k n j : ℕ} (hn : 1 ≤ n) (hj : j < k) :
    |ramanujanTypeCoeff k n j| =
      4 * (n : ℝ) ^ (2 * k + 2) / (2 * Real.pi) ^ (2 * k + 2) *
        (Bernoulli.sievedEvenZeta n (j + 1) * Bernoulli.sievedEvenZeta n (k - j)) := by
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hp1 : 0 ≤ (n : ℝ) ^ (2 * j + 2) - 1 := sub_nonneg.mpr (one_le_pow₀ hn1)
  have hp2 : 0 ≤ (n : ℝ) ^ (2 * k - 2 * j) - 1 := sub_nonneg.mpr (one_le_pow₀ hn1)
  have hfac1 : (0 : ℝ) < ((2 * j + 2)! : ℝ) := by positivity
  have hfac2 : (0 : ℝ) < ((2 * k - 2 * j)! : ℝ) := by positivity
  have hs1 := Bernoulli.pow_sub_one_mul_abs_bernoulli_div_factorial hn (by omega : 1 ≤ j + 1)
  have hs2 := Bernoulli.pow_sub_one_mul_abs_bernoulli_div_factorial hn (by omega : 1 ≤ k - j)
  rw [show 2 * (j + 1) = 2 * j + 2 by omega] at hs1
  rw [show 2 * (k - j) = 2 * k - 2 * j by omega] at hs2
  have hrew : |ramanujanTypeCoeff k n j| =
      (((n : ℝ) ^ (2 * j + 2) - 1) *
          (|(_root_.bernoulli (2 * j + 2) : ℝ)| / ((2 * j + 2)! : ℝ))) *
        (((n : ℝ) ^ (2 * k - 2 * j) - 1) *
          (|(_root_.bernoulli (2 * k - 2 * j) : ℝ)| / ((2 * k - 2 * j)! : ℝ))) := by
    rw [ramanujanTypeCoeff_def, abs_mul, abs_mul, abs_div, abs_mul, abs_mul,
      abs_of_nonneg hp1, abs_of_nonneg hp2, abs_of_pos hfac1, abs_of_pos hfac2]
    ring
  rw [hrew, hs1, hs2]
  have hpow_n : (n : ℝ) ^ (2 * j + 2) * (n : ℝ) ^ (2 * k - 2 * j) = (n : ℝ) ^ (2 * k + 2) := by
    rw [← pow_add, show 2 * j + 2 + (2 * k - 2 * j) = 2 * k + 2 by omega]
  have hpow_pi : (2 * Real.pi) ^ (2 * j + 2) * (2 * Real.pi) ^ (2 * k - 2 * j) =
      (2 * Real.pi) ^ (2 * k + 2) := by
    rw [← pow_add, show 2 * j + 2 + (2 * k - 2 * j) = 2 * k + 2 by omega]
  rw [← hpow_n, ← hpow_pi]
  ring

/-- Strict decrease of `|ramanujanTypeCoeff k n j|` on the first half of the coefficient profile:
for $2 \le n$, $1 \le j$, and $2j \le k - 1$, $|A_j| < |A_{j-1}|$. -/
theorem abs_ramanujanTypeCoeff_strictAnti_half {k n j : ℕ} (hn : 2 ≤ n) (hj1 : 1 ≤ j)
    (hjk : 2 * j ≤ k - 1) :
    |ramanujanTypeCoeff k n j| < |ramanujanTypeCoeff k n (j - 1)| := by
  rw [abs_ramanujanTypeCoeff_eq_sievedEvenZeta (by omega) (by omega),
    abs_ramanujanTypeCoeff_eq_sievedEvenZeta (by omega) (by omega),
    show j - 1 + 1 = j by omega, show k - (j - 1) = k - j + 1 by omega]
  exact mul_lt_mul_of_pos_left (Bernoulli.sievedEvenZeta_mul_lt hn hj1 hjk) (by positivity)

private lemma abs_ramanujanTypeCoeff_antitone_first_half {k n a b : ℕ} (hn : 2 ≤ n) (hab : a ≤ b)
    (hb : b ≤ (k - 1) / 2) :
    |ramanujanTypeCoeff k n b| ≤ |ramanujanTypeCoeff k n a| := by
  revert hb
  refine Nat.le_induction (fun _ ↦ le_rfl) (fun m _ ih hm_le ↦ ?_) b hab
  exact (abs_ramanujanTypeCoeff_strictAnti_half hn (by omega) (by omega)).le.trans
    (ih (by omega))

/-- Minimum coefficient magnitude at the middle index $\lfloor (k - 1) / 2 \rfloor$: for $2 \le n$
and $j < k$, $|A_{\lfloor (k-1)/2 \rfloor}| \le |A_j|$. -/
theorem abs_ramanujanTypeCoeff_mid_le {k n j : ℕ} (hn : 2 ≤ n) (hj : j < k) :
    |ramanujanTypeCoeff k n ((k - 1) / 2)| ≤ |ramanujanTypeCoeff k n j| := by
  by_cases hj_half : j ≤ (k - 1) / 2
  · exact abs_ramanujanTypeCoeff_antitone_first_half hn hj_half le_rfl
  · rw [← ramanujanTypeCoeff_sub hj]
    exact abs_ramanujanTypeCoeff_antitone_first_half hn (by omega) le_rfl

/-- Maximum coefficient magnitude at the outer index $k - 1$: for $2 \le n$ and $j < k$,
$|A_j| \le |A_{k-1}|$. -/
theorem abs_ramanujanTypeCoeff_le_last {k n j : ℕ} (hn : 2 ≤ n) (hj : j < k) :
    |ramanujanTypeCoeff k n j| ≤ |ramanujanTypeCoeff k n (k - 1)| := by
  rw [← ramanujanTypeCoeff_zero_eq_last (by omega)]
  by_cases hj_half : j ≤ (k - 1) / 2
  · exact abs_ramanujanTypeCoeff_antitone_first_half hn (Nat.zero_le j) hj_half
  · rw [← ramanujanTypeCoeff_sub hj]
    exact abs_ramanujanTypeCoeff_antitone_first_half hn (Nat.zero_le _) (by omega)

private lemma abs_ramanujanTypeCoeff_total_variation_lt {k n : ℕ} (hk : 1 ≤ k) (hn : 2 ≤ n) :
    (∀ j ≤ k - 1, |ramanujanTypeCoeff k n (k - 1 - j)| = |ramanujanTypeCoeff k n j|) ∧
      0 < |ramanujanTypeCoeff k n 0| ∧
      ∑ j ∈ Finset.Icc 1 (k - 1),
        |(|ramanujanTypeCoeff k n j|) - (|ramanujanTypeCoeff k n (j - 1)|)| <
        2 * |ramanujanTypeCoeff k n 0| := by
  have hsym : ∀ j ≤ k - 1, |ramanujanTypeCoeff k n (k - 1 - j)| = |ramanujanTypeCoeff k n j| :=
    fun j _ ↦ by rw [ramanujanTypeCoeff_sub (by omega)]
  have hanti : ∀ j, 1 ≤ j → j ≤ (k - 1) / 2 →
      |ramanujanTypeCoeff k n j| ≤ |ramanujanTypeCoeff k n (j - 1)| :=
    fun j hj1 _ ↦ (abs_ramanujanTypeCoeff_strictAnti_half hn hj1 (by omega)).le
  exact ⟨hsym, abs_ramanujanTypeCoeff_pos hn hk,
    Polynomial.sum_Icc_abs_sub_lt_two_mul_of_antitone_half hsym
      (abs_ramanujanTypeCoeff_pos hn (by omega)) hanti⟩

/-- Unconditional unit-circle root location and simplicity for `halfRamanujanTypePoly k n` for all
$1 \le k$ and $2 \le n$: $\widetilde{H}(w)$ is separable, and every complex root $w$ satisfies
$\|w\| = 1$, $w \ne 1$, and multiplicity $1$. -/
theorem halfRamanujanTypePoly_roots_unit_circle_simple {k n : ℕ} (hk : 1 ≤ k) (hn : 2 ≤ n) :
    (halfRamanujanTypePoly k n).Separable ∧
      ∀ w : ℂ, (halfRamanujanTypePoly k n).aeval w = 0 →
        ‖w‖ = 1 ∧ w ≠ 1 ∧
          ((halfRamanujanTypePoly k n).map (algebraMap ℝ ℂ)).rootMultiplicity w = 1 := by
  obtain ⟨hsym, ha0, htv⟩ := abs_ramanujanTypeCoeff_total_variation_lt hk hn
  obtain ⟨_, _, _, hq_sep, hq_roots⟩ :=
    Polynomial.trig_variation_unit_circle_roots_simple hsym ha0 htv
  set q : ℝ[X] := ∑ j ∈ Finset.range (k - 1 + 1),
    C |ramanujanTypeCoeff k n j| * X ^ (k - 1 - j)
  have hq_eq : q = C ((-1 : ℝ) ^ (k + 1)) * halfRamanujanTypePoly k n := by
    dsimp only [q]
    rw [halfRamanujanTypePoly_def, Finset.mul_sum, show k - 1 + 1 = k by omega]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [abs_ramanujanTypeCoeff_eq_mul hn (Finset.mem_range.mp hj), C_mul, mul_assoc]
  have hsep : (halfRamanujanTypePoly k n).Separable :=
    hq_sep.of_dvd ⟨C ((-1 : ℝ) ^ (k + 1)), by rw [hq_eq, mul_comm]⟩
  refine ⟨hsep, fun w hw ↦ ?_⟩
  have hqw : q.aeval w = 0 := by rw [hq_eq, map_mul, hw, mul_zero]
  obtain ⟨hnorm, hne1, _⟩ := hq_roots w hqw
  have hmap_ne : (halfRamanujanTypePoly k n).map (algebraMap ℝ ℂ) ≠ 0 :=
    Polynomial.map_ne_zero (halfRamanujanTypePoly_ne_zero hk hn)
  have hrm : ((halfRamanujanTypePoly k n).map (algebraMap ℝ ℂ)).rootMultiplicity w = 1 :=
    le_antisymm (rootMultiplicity_le_one_of_separable hsep.map w)
      ((rootMultiplicity_pos hmap_ne).mpr (by rwa [IsRoot.def, eval_map_algebraMap]))
  exact ⟨hnorm, hne1, hrm⟩

/-- Unconditional nonreal unit-circle root location and simplicity for
`reducedRamanujanTypePoly k n` for all $1 \le k$ and $2 \le n$: the complexification of $H(z)$ is
separable, $H$ has no real roots, and every complex root $z$ satisfies $\mathrm{Im}(z) \ne 0$,
$\|z\| = 1$, and multiplicity $1$. -/
theorem reducedRamanujanTypePoly_roots_nonreal_unit_circle_simple {k n : ℕ} (hk : 1 ≤ k)
    (hn : 2 ≤ n) :
    ((reducedRamanujanTypePoly k n).map (algebraMap ℝ ℂ)).Separable ∧
      (∀ x : ℝ, ¬ (reducedRamanujanTypePoly k n).IsRoot x) ∧
      ∀ z : ℂ, (reducedRamanujanTypePoly k n).aeval z = 0 →
        z.im ≠ 0 ∧ ‖z‖ = 1 ∧
          ((reducedRamanujanTypePoly k n).map (algebraMap ℝ ℂ)).rootMultiplicity z = 1 := by
  obtain ⟨hsym, ha0, htv⟩ := abs_ramanujanTypeCoeff_total_variation_lt hk hn
  obtain ⟨_, _, hH_sep, hH_noreal, hH_roots⟩ :=
    Polynomial.trig_variation_even_poly_roots_nonreal_unit_circle_simple hsym ha0 htv
  set Hpos : ℝ[X] := ∑ j ∈ Finset.range (k - 1 + 1),
    C |ramanujanTypeCoeff k n j| * X ^ (2 * (k - 1 - j))
  have hH_eq : Hpos = C ((-1 : ℝ) ^ (k + 1)) * reducedRamanujanTypePoly k n := by
    dsimp only [Hpos]
    rw [reducedRamanujanTypePoly_def, Finset.mul_sum, show k - 1 + 1 = k by omega]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjlt : j < k := Finset.mem_range.mp hj
    rw [abs_ramanujanTypeCoeff_eq_mul hn hjlt, C_mul, mul_assoc,
      show 2 * (k - 1 - j) = 2 * k - 2 - 2 * j by omega]
  have hsep : ((reducedRamanujanTypePoly k n).map (algebraMap ℝ ℂ)).Separable :=
    hH_sep.of_dvd ⟨(C ((-1 : ℝ) ^ (k + 1))).map (algebraMap ℝ ℂ), by
      rw [hH_eq, Polynomial.map_mul, mul_comm]⟩
  have hno_real : ∀ x : ℝ, ¬ (reducedRamanujanTypePoly k n).IsRoot x := fun x hx ↦
    hH_noreal x (by rw [IsRoot.def, hH_eq, eval_mul, hx.eq_zero, mul_zero])
  refine ⟨hsep, hno_real, fun z hz ↦ ?_⟩
  have hHz : Hpos.aeval z = 0 := by rw [hH_eq, map_mul, hz, mul_zero]
  obtain ⟨him, hnorm, _⟩ := hH_roots z hHz
  have hmap_ne : (reducedRamanujanTypePoly k n).map (algebraMap ℝ ℂ) ≠ 0 :=
    Polynomial.map_ne_zero (reducedRamanujanTypePoly_ne_zero hk hn)
  have hrm : ((reducedRamanujanTypePoly k n).map (algebraMap ℝ ℂ)).rootMultiplicity z = 1 :=
    le_antisymm (rootMultiplicity_le_one_of_separable hsep z)
      ((rootMultiplicity_pos hmap_ne).mpr (by rwa [IsRoot.def, eval_map_algebraMap]))
  exact ⟨him, hnorm, hrm⟩

end SievedZetaAndUnitCircleSimplicity

section Prop33ErrataAndRepairs

/-- The constant-$d$ dominance infimum
$\inf_{c, d \in \mathbb{C},\, |d| = 1} \sum_{j=0}^{k-1} |c A_j - d A_{k-1}|$. -/
@[expose] noncomputable def prop33ConstInf (k n : ℕ) : ℝ :=
  sInf {r : ℝ | ∃ c d : ℂ, ‖d‖ = 1 ∧
    r = ∑ j ∈ Finset.range k,
      ‖c * (ramanujanTypeCoeff k n j : ℂ) - d * (ramanujanTypeCoeff k n (k - 1) : ℂ)‖}

/-- Definitional formula for `Papers.«arxiv-2306.10283».prop33ConstInf`. -/
theorem prop33ConstInf_def (k n : ℕ) :
    prop33ConstInf k n =
      sInf {r : ℝ | ∃ c d : ℂ, ‖d‖ = 1 ∧
        r = ∑ j ∈ Finset.range k,
          ‖c * (ramanujanTypeCoeff k n j : ℂ) - d * (ramanujanTypeCoeff k n (k - 1) : ℂ)‖} :=
  rfl

/-- Schinzel's dominance infimum for the complexified half-degree polynomial
$\widetilde{H}(w) = \sum_{j=0}^{k-1} A_j w^{k-1-j}$. -/
@[expose] noncomputable def prop33SchinzelInf (k n : ℕ) : ℝ :=
  ((halfRamanujanTypePoly k n).map (algebraMap ℝ ℂ)).schinzelInf

/-- Definitional formula for `Papers.«arxiv-2306.10283».prop33SchinzelInf`. -/
theorem prop33SchinzelInf_def (k n : ℕ) :
    prop33SchinzelInf k n = ((halfRamanujanTypePoly k n).map (algebraMap ℝ ℂ)).schinzelInf :=
  rfl

private lemma sInf_complex_coeff_sum_eq_real_sInf {k n : ℕ} (hk : 1 ≤ k) (hn : 2 ≤ n)
    (e : ℕ → ℕ) :
    sInf {r : ℝ | ∃ c d : ℂ, ‖d‖ = 1 ∧
        r = ∑ j ∈ Finset.range k,
          ‖c * (ramanujanTypeCoeff k n j : ℂ) -
            d ^ (e j) * (ramanujanTypeCoeff k n (k - 1) : ℂ)‖} =
      sInf {r : ℝ | ∃ t : ℝ, 0 ≤ t ∧
        r = ∑ j ∈ Finset.range k,
          |t * |ramanujanTypeCoeff k n j| - (|ramanujanTypeCoeff k n (k - 1)|)|} := by
  let Sc : Set ℝ := {r : ℝ | ∃ c d : ℂ, ‖d‖ = 1 ∧
    r = ∑ j ∈ Finset.range k,
      ‖c * (ramanujanTypeCoeff k n j : ℂ) -
        d ^ (e j) * (ramanujanTypeCoeff k n (k - 1) : ℂ)‖}
  let Sr : Set ℝ := {r : ℝ | ∃ t : ℝ, 0 ≤ t ∧
    r = ∑ j ∈ Finset.range k,
      |t * |ramanujanTypeCoeff k n j| - (|ramanujanTypeCoeff k n (k - 1)|)|}
  have hSc_bdd : BddBelow Sc := ⟨0, fun _ ⟨_, _, _, hr⟩ ↦
    hr ▸ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _⟩
  have hSr_bdd : BddBelow Sr := ⟨0, fun _ ⟨_, _, hr⟩ ↦
    hr ▸ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _⟩
  have hSc_ne : Sc.Nonempty := ⟨_, 0, 1, norm_one, rfl⟩
  have hSr_ne : Sr.Nonempty := ⟨_, 0, le_rfl, rfl⟩
  refine le_antisymm ?_ ?_
  · refine le_csInf hSr_ne ?_
    rintro _ ⟨t, _, rfl⟩
    refine (csInf_le hSc_bdd ⟨(t : ℂ), 1, norm_one, rfl⟩).trans_eq ?_
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjlt : j < k := Finset.mem_range.mp hj
    have hsign_sq : (-1 : ℝ) ^ (k + 1) * (-1 : ℝ) ^ (k + 1) = 1 := by
      rw [← mul_pow, mul_neg_one, neg_neg, one_pow]
    have hAj : ramanujanTypeCoeff k n j = (-1 : ℝ) ^ (k + 1) * |ramanujanTypeCoeff k n j| := by
      rw [abs_ramanujanTypeCoeff_eq_mul hn hjlt, ← mul_assoc, hsign_sq, one_mul]
    have hAlast : ramanujanTypeCoeff k n (k - 1) =
        (-1 : ℝ) ^ (k + 1) * |ramanujanTypeCoeff k n (k - 1)| := by
      rw [abs_ramanujanTypeCoeff_eq_mul hn (by omega), ← mul_assoc, hsign_sq, one_mul]
    rw [one_pow, one_mul, ← Complex.ofReal_mul, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_eq_abs]
    conv_lhs =>
      rw [hAj, hAlast,
        show t * ((-1 : ℝ) ^ (k + 1) * |ramanujanTypeCoeff k n j|) -
            (-1 : ℝ) ^ (k + 1) * |ramanujanTypeCoeff k n (k - 1)| =
          (-1 : ℝ) ^ (k + 1) *
            (t * |ramanujanTypeCoeff k n j| - |ramanujanTypeCoeff k n (k - 1)|) by ring,
        abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  · refine le_csInf hSc_ne ?_
    rintro _ ⟨c, d, hd, rfl⟩
    refine (csInf_le hSr_bdd ⟨‖c‖, norm_nonneg c, rfl⟩).trans ?_
    refine Finset.sum_le_sum fun j _ ↦ ?_
    have htri := abs_norm_sub_norm_le (c * (ramanujanTypeCoeff k n j : ℂ))
      (d ^ (e j) * (ramanujanTypeCoeff k n (k - 1) : ℂ))
    rwa [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_mul, norm_pow, hd, one_pow, one_mul,
      Complex.norm_real, Real.norm_eq_abs] at htri

/-- Reduction of `Papers.«arxiv-2306.10283».prop33ConstInf` to a real one-parameter infimum for
$1 \le k$ and $2 \le n$. -/
theorem prop33ConstInf_eq_real_sInf {k n : ℕ} (hk : 1 ≤ k) (hn : 2 ≤ n) :
    prop33ConstInf k n =
      sInf {r : ℝ | ∃ t : ℝ, 0 ≤ t ∧
        r = ∑ j ∈ Finset.range k,
          |t * |ramanujanTypeCoeff k n j| - (|ramanujanTypeCoeff k n (k - 1)|)|} := by
  rw [prop33ConstInf_def, ← sInf_complex_coeff_sum_eq_real_sInf hk hn (fun _ ↦ 1)]
  simp only [pow_one]

/-- Reduction of `Papers.«arxiv-2306.10283».prop33SchinzelInf` to the same real one-parameter
infimum for $1 \le k$ and $2 \le n$. -/
theorem prop33SchinzelInf_eq_real_sInf {k n : ℕ} (hk : 1 ≤ k) (hn : 2 ≤ n) :
    prop33SchinzelInf k n =
      sInf {r : ℝ | ∃ t : ℝ, 0 ≤ t ∧
        r = ∑ j ∈ Finset.range k,
          |t * |ramanujanTypeCoeff k n j| - (|ramanujanTypeCoeff k n (k - 1)|)|} := by
  rw [prop33SchinzelInf_def, schinzelInf_def,
    ← sInf_complex_coeff_sum_eq_real_sInf hk hn (fun j ↦ j)]
  congr 1
  ext r
  refine exists_congr fun c ↦ exists_congr fun d ↦ and_congr_right fun _ ↦ ?_
  rw [schinzelSum_def, natDegree_map_eq_of_injective (algebraMap ℝ ℂ).injective,
    natDegree_halfRamanujanTypePoly hk hn, show k - 1 + 1 = k by omega,
    leadingCoeff_map_of_injective (algebraMap ℝ ℂ).injective, leadingCoeff,
    natDegree_halfRamanujanTypePoly hk hn]
  have hlc : (halfRamanujanTypePoly k n).coeff (k - 1) = ramanujanTypeCoeff k n (k - 1) := by
    have hc := coeff_halfRamanujanTypePoly (k := k) (n := n) (j := 0) hk
    rw [Nat.sub_zero] at hc
    exact hc.trans (ramanujanTypeCoeff_zero_eq_last hk)
  rw [hlc]
  conv_lhs =>
    rhs
    rw [← Finset.sum_range_reflect
      (fun j ↦ ‖c * ((halfRamanujanTypePoly k n).map (algebraMap ℝ ℂ)).coeff j -
        d ^ (k - 1 - j) * (algebraMap ℝ ℂ) (ramanujanTypeCoeff k n (k - 1))‖) k]
  refine Iff.of_eq (congrArg (r = ·) (Finset.sum_congr rfl fun j hj ↦ ?_))
  have hjlt : j < k := Finset.mem_range.mp hj
  rw [coeff_map, coeff_halfRamanujanTypePoly hjlt, show k - 1 - (k - 1 - j) = j by omega]
  rfl

/-- Equality of `Papers.«arxiv-2306.10283».prop33ConstInf` and
`Papers.«arxiv-2306.10283».prop33SchinzelInf` for $1 \le k$ and $2 \le n$. -/
theorem prop33ConstInf_eq_prop33SchinzelInf {k n : ℕ} (hk : 1 ≤ k) (hn : 2 ≤ n) :
    prop33ConstInf k n = prop33SchinzelInf k n :=
  (prop33ConstInf_eq_real_sInf hk hn).trans (prop33SchinzelInf_eq_real_sInf hk hn).symm

private lemma bernoulli_four_eq : _root_.bernoulli 4 = -1 / 30 := by
  rw [bernoulli_eq_bernoulli'_of_ne_one (by decide), bernoulli'_four]

private lemma bernoulli_six_eq : _root_.bernoulli 6 = 1 / 42 := by
  have h := _root_.sum_bernoulli 7
  have hb3 : _root_.bernoulli 3 = 0 := bernoulli_eq_zero_of_odd ⟨1, rfl⟩ (by decide)
  have hb5 : _root_.bernoulli 5 = 0 := bernoulli_eq_zero_of_odd ⟨2, rfl⟩ (by decide)
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add] at h
  rw [_root_.bernoulli_zero, _root_.bernoulli_one, bernoulli_two, hb3, bernoulli_four_eq, hb5] at h
  norm_num [Nat.choose] at h
  linarith

private lemma bernoulli_eight_eq : _root_.bernoulli 8 = -1 / 30 := by
  have h := _root_.sum_bernoulli 9
  have hb3 : _root_.bernoulli 3 = 0 := bernoulli_eq_zero_of_odd ⟨1, rfl⟩ (by decide)
  have hb5 : _root_.bernoulli 5 = 0 := bernoulli_eq_zero_of_odd ⟨2, rfl⟩ (by decide)
  have hb7 : _root_.bernoulli 7 = 0 := bernoulli_eq_zero_of_odd ⟨3, rfl⟩ (by decide)
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add] at h
  rw [_root_.bernoulli_zero, _root_.bernoulli_one, bernoulli_two, hb3, bernoulli_four_eq, hb5,
    bernoulli_six_eq, hb7] at h
  norm_num [Nat.choose] at h
  linarith

private lemma bernoulli_ten_eq : _root_.bernoulli 10 = 5 / 66 := by
  have h := _root_.sum_bernoulli 11
  have hb3 : _root_.bernoulli 3 = 0 := bernoulli_eq_zero_of_odd ⟨1, rfl⟩ (by decide)
  have hb5 : _root_.bernoulli 5 = 0 := bernoulli_eq_zero_of_odd ⟨2, rfl⟩ (by decide)
  have hb7 : _root_.bernoulli 7 = 0 := bernoulli_eq_zero_of_odd ⟨3, rfl⟩ (by decide)
  have hb9 : _root_.bernoulli 9 = 0 := bernoulli_eq_zero_of_odd ⟨4, rfl⟩ (by decide)
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add] at h
  rw [_root_.bernoulli_zero, _root_.bernoulli_one, bernoulli_two, hb3, bernoulli_four_eq, hb5,
    bernoulli_six_eq, hb7, bernoulli_eight_eq, hb9] at h
  norm_num [Nat.choose] at h
  linarith

private lemma abs_ramanujanTypeCoeff_lt_prop33_of_k_eq_five {n : ℕ} (hn : 2 ≤ n)
    (hΔ : 0 < 2 * |ramanujanTypeCoeff 5 n 4| - 2 * |ramanujanTypeCoeff 5 n 1| -
      |ramanujanTypeCoeff 5 n 2|) :
    |ramanujanTypeCoeff 5 n 4| < prop33ConstInf 5 n ∧
      |ramanujanTypeCoeff 5 n 4| < prop33SchinzelInf 5 n := by
  have hlt : |ramanujanTypeCoeff 5 n 4| < prop33ConstInf 5 n := by
    rw [prop33ConstInf_eq_real_sInf (by decide) hn]
    set a0 := |ramanujanTypeCoeff 5 n 4|
    set a1 := |ramanujanTypeCoeff 5 n 1|
    set a2 := |ramanujanTypeCoeff 5 n 2|
    set Δ := 2 * a0 - 2 * a1 - a2
    have ha0_pos : 0 < a0 := abs_ramanujanTypeCoeff_pos hn (by decide)
    have ha1_pos : 0 < a1 := abs_ramanujanTypeCoeff_pos hn (by decide)
    have ha2_pos : 0 < a2 := abs_ramanujanTypeCoeff_pos hn (by decide)
    have hsym0 : |ramanujanTypeCoeff 5 n 0| = a0 := by
      dsimp only [a0]; rw [ramanujanTypeCoeff_zero_eq_last (by decide)]
    have hsym3 : |ramanujanTypeCoeff 5 n 3| = a1 := by
      dsimp only [a1]; exact congrArg abs (ramanujanTypeCoeff_sub (k := 5) (n := n) (j := 1)
        (by decide))
    have hbound : a0 + Δ ≤ sInf {r : ℝ | ∃ t : ℝ, 0 ≤ t ∧
        r = ∑ j ∈ Finset.range 5, |t * |ramanujanTypeCoeff 5 n j| - a0|} := by
      refine le_csInf ⟨_, 0, le_rfl, rfl⟩ ?_
      rintro _ ⟨t, ht, rfl⟩
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
      rw [hsym0, hsym3]
      change a0 + Δ ≤ |t * a0 - a0| + |t * a1 - a0| + |t * a2 - a0| + |t * a1 - a0| +
        |t * a0 - a0|
      rcases le_total t 1 with ht1 | ht1
      · have h0 : a0 - t * a0 ≤ |t * a0 - a0| := by
          simpa [neg_sub] using neg_le_abs (t * a0 - a0)
        have h1 : a0 - t * a1 ≤ |t * a1 - a0| := by
          simpa [neg_sub] using neg_le_abs (t * a1 - a0)
        have h2 : a0 - t * a2 ≤ |t * a2 - a0| := by
          simpa [neg_sub] using neg_le_abs (t * a2 - a0)
        have hmul : t * (2 * a0 + 2 * a1 + a2) ≤ 2 * a0 + 2 * a1 + a2 :=
          mul_le_of_le_one_left (by positivity) ht1
        dsimp only [Δ]
        linarith
      · have h0 : t * a0 - a0 ≤ |t * a0 - a0| := le_abs_self _
        have h1 : a0 - t * a1 ≤ |t * a1 - a0| := by
          simpa [neg_sub] using neg_le_abs (t * a1 - a0)
        have h2 : a0 - t * a2 ≤ |t * a2 - a0| := by
          simpa [neg_sub] using neg_le_abs (t * a2 - a0)
        have hmul : Δ ≤ t * Δ := le_mul_of_one_le_left hΔ.le ht1
        dsimp only [Δ] at hmul ⊢
        linarith
    linarith
  exact ⟨hlt, (prop33ConstInf_eq_prop33SchinzelInf (k := 5) (n := n) (by decide) hn) ▸ hlt⟩

/-- Prime counterexample at $(k, n) = (5, 7)$: $7$ is prime, yet $|A_4|$ is strictly smaller than
both `prop33ConstInf 5 7` and `prop33SchinzelInf 5 7`. -/
theorem erratum_prop3_3_counterexample_prime :
    Nat.Prime 7 ∧
      |ramanujanTypeCoeff 5 7 4| < prop33ConstInf 5 7 ∧
      |ramanujanTypeCoeff 5 7 4| < prop33SchinzelInf 5 7 := by
  refine ⟨by decide, abs_ramanujanTypeCoeff_lt_prop33_of_k_eq_five (by decide) ?_⟩
  rw [ramanujanTypeCoeff_def, ramanujanTypeCoeff_def, ramanujanTypeCoeff_def]
  simp only [Nat.reduceAdd, Nat.reduceMul, Nat.reduceSub, Nat.factorial]
  rw [bernoulli_two, bernoulli_four_eq, bernoulli_six_eq, bernoulli_eight_eq, bernoulli_ten_eq]
  norm_num

/-- Counterexample at $(k, n) = (5, 10)$: $|A_4|$ is strictly smaller than both
`prop33ConstInf 5 10` and `prop33SchinzelInf 5 10`. -/
theorem erratum_prop3_3_counterexample_ten :
    |ramanujanTypeCoeff 5 10 4| < prop33ConstInf 5 10 ∧
      |ramanujanTypeCoeff 5 10 4| < prop33SchinzelInf 5 10 := by
  refine abs_ramanujanTypeCoeff_lt_prop33_of_k_eq_five (by decide) ?_
  rw [ramanujanTypeCoeff_def, ramanujanTypeCoeff_def, ramanujanTypeCoeff_def]
  simp only [Nat.reduceAdd, Nat.reduceMul, Nat.reduceSub, Nat.factorial]
  rw [bernoulli_two, bernoulli_four_eq, bernoulli_six_eq, bernoulli_eight_eq, bernoulli_ten_eq]
  norm_num

/-- Literal-statement refutation of Proposition 3.3 for general $k \ge 1$ and $n \ge 2$: neither
the constant-$d$ infimum nor Schinzel's infimum is universally bounded above by $|A_{k-1}|$. -/
theorem prop33_refuted :
    (¬ ∀ (k n : ℕ), 1 ≤ k → 2 ≤ n → prop33ConstInf k n ≤ |ramanujanTypeCoeff k n (k - 1)|) ∧
      (¬ ∀ (k n : ℕ), 1 ≤ k → 2 ≤ n →
        prop33SchinzelInf k n ≤ |ramanujanTypeCoeff k n (k - 1)|) := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · exact not_le_of_gt erratum_prop3_3_counterexample_prime.2.1 (h 5 7 (by decide) (by decide))
  · exact not_le_of_gt erratum_prop3_3_counterexample_prime.2.2 (h 5 7 (by decide) (by decide))

/-- Strict dominance in the low-degree regime $1 \le k \le 4$ for every $n \ge 2$: both
`prop33ConstInf k n` and `prop33SchinzelInf k n` are strictly smaller than $|A_{k-1}|$. -/
theorem prop33_strict_of_k_le_four {k n : ℕ} (hk1 : 1 ≤ k) (hk4 : k ≤ 4) (hn : 2 ≤ n) :
    prop33ConstInf k n < |ramanujanTypeCoeff k n (k - 1)| ∧
      prop33SchinzelInf k n < |ramanujanTypeCoeff k n (k - 1)| := by
  have hlt : prop33ConstInf k n < |ramanujanTypeCoeff k n (k - 1)| := by
    rw [prop33ConstInf_eq_real_sInf hk1 hn]
    have hbdd : BddBelow {r : ℝ | ∃ t : ℝ, 0 ≤ t ∧
        r = ∑ j ∈ Finset.range k,
          |t * |ramanujanTypeCoeff k n j| - (|ramanujanTypeCoeff k n (k - 1)|)|} :=
      ⟨0, fun _ ⟨_, _, hr⟩ ↦ hr ▸ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _⟩
    refine (csInf_le hbdd ⟨1, zero_le_one, rfl⟩).trans_lt ?_
    have hcongr : ∀ j ∈ Finset.range k,
        |1 * |ramanujanTypeCoeff k n j| - (|ramanujanTypeCoeff k n (k - 1)|)| =
          |ramanujanTypeCoeff k n (k - 1)| - |ramanujanTypeCoeff k n j| := fun j hj ↦ by
      rw [one_mul, abs_of_nonpos (sub_nonpos.mpr
        (abs_ramanujanTypeCoeff_le_last hn (Finset.mem_range.mp hj))), neg_sub]
    rw [Finset.sum_congr rfl hcongr]
    interval_cases k
    · simp only [Nat.sub_self, Finset.range_one, Finset.sum_singleton, sub_self]
      exact abs_ramanujanTypeCoeff_pos hn (by decide)
    · simp only [show 2 - 1 = 1 by rfl, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
        ramanujanTypeCoeff_zero_eq_last (by decide : 1 ≤ 2), sub_self, add_zero]
      exact abs_ramanujanTypeCoeff_pos hn (by decide)
    · simp only [show 3 - 1 = 2 by rfl, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
        zero_add, ramanujanTypeCoeff_zero_eq_last (by decide : 1 ≤ 3), sub_self, add_zero]
      linarith [abs_ramanujanTypeCoeff_pos (k := 3) (j := 1) hn (by decide)]
    · have hsym2 : ramanujanTypeCoeff 4 n 2 = ramanujanTypeCoeff 4 n 1 :=
        ramanujanTypeCoeff_sub (k := 4) (n := n) (j := 1) (by decide)
      simp only [show 4 - 1 = 3 by rfl, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
        zero_add, ramanujanTypeCoeff_zero_eq_last (by decide : 1 ≤ 4), hsym2, sub_self, add_zero]
      suffices |ramanujanTypeCoeff 4 n 3| < 2 * |ramanujanTypeCoeff 4 n 1| by linarith
      have hnR : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      have hp2 : 0 < (n : ℝ) ^ 2 - 1 := by nlinarith
      have hp4 : 0 < (n : ℝ) ^ 4 - 1 := by nlinarith
      have hp6 : 0 < (n : ℝ) ^ 6 - 1 := by nlinarith
      have hp8 : 0 < (n : ℝ) ^ 8 - 1 := by nlinarith
      have hA3 : |ramanujanTypeCoeff 4 n 3| =
          ((n : ℝ) ^ 8 - 1) * ((n : ℝ) ^ 2 - 1) / 14515200 := by
        rw [ramanujanTypeCoeff_def]
        simp only [Nat.reduceMul, Nat.reduceAdd, Nat.reduceSub, Nat.factorial]
        rw [bernoulli_eight_eq, bernoulli_two]
        rw [abs_mul, abs_mul, abs_of_pos hp8, abs_of_pos hp2]
        norm_num
        ring
      have hA1 : |ramanujanTypeCoeff 4 n 1| =
          ((n : ℝ) ^ 4 - 1) * ((n : ℝ) ^ 6 - 1) / 21772800 := by
        rw [ramanujanTypeCoeff_def]
        simp only [Nat.reduceMul, Nat.reduceAdd, Nat.reduceSub, Nat.factorial]
        rw [bernoulli_four_eq, bernoulli_six_eq]
        rw [abs_mul, abs_mul, abs_of_pos hp4, abs_of_pos hp6]
        norm_num
        ring
      have hpoly_diff : ((n : ℝ) ^ 8 - 1) * ((n : ℝ) ^ 2 - 1) <
          ((n : ℝ) ^ 4 - 1) * ((n : ℝ) ^ 6 - 1) := by
        have hpos : 0 < (n : ℝ) ^ 2 * ((n : ℝ) ^ 2 - 1) * ((n : ℝ) ^ 4 - 1) := by positivity
        nlinarith
      have hp46 : 0 < ((n : ℝ) ^ 4 - 1) * ((n : ℝ) ^ 6 - 1) := mul_pos hp4 hp6
      rw [hA3, hA1]
      linarith
  exact ⟨hlt, (prop33ConstInf_eq_prop33SchinzelInf hk1 hn) ▸ hlt⟩

private lemma three_mul_add_seventeen_le_two_pow {k : ℕ} (hk : 5 ≤ k) :
    3 * k + 17 ≤ 2 ^ k := by
  refine Nat.le_induction (by decide) (fun m hm ih ↦ ?_) k hk
  rw [pow_succ]
  omega

/-- Strict dominance in the Lalin–Rogers $n = 2$ regime for every $k \ge 1$: both
`prop33ConstInf k 2` and `prop33SchinzelInf k 2` are strictly smaller than $|A_{k-1}|$. -/
theorem prop33_strict_of_n_eq_two {k : ℕ} (hk : 1 ≤ k) :
    prop33ConstInf k 2 < |ramanujanTypeCoeff k 2 (k - 1)| ∧
      prop33SchinzelInf k 2 < |ramanujanTypeCoeff k 2 (k - 1)| := by
  by_cases hk4 : k ≤ 4
  · exact prop33_strict_of_k_le_four hk hk4 le_rfl
  · have hk5 : 5 ≤ k := by omega
    have hlt : prop33ConstInf k 2 < |ramanujanTypeCoeff k 2 (k - 1)| := by
      rw [prop33ConstInf_eq_real_sInf hk le_rfl]
      set j := (k - 1) / 2
      have hj_lt : j < k := by omega
      have hAj_pos : 0 < |ramanujanTypeCoeff k 2 j| :=
        abs_ramanujanTypeCoeff_pos le_rfl hj_lt
      have hAlast_pos : 0 < |ramanujanTypeCoeff k 2 (k - 1)| :=
        abs_ramanujanTypeCoeff_pos le_rfl (by omega)
      set t : ℝ := |ramanujanTypeCoeff k 2 (k - 1)| / |ramanujanTypeCoeff k 2 j|
      have ht_pos : 0 < t := div_pos hAlast_pos hAj_pos
      have hbdd : BddBelow {r : ℝ | ∃ s : ℝ, 0 ≤ s ∧
          r = ∑ i ∈ Finset.range k,
            |s * |ramanujanTypeCoeff k 2 i| - (|ramanujanTypeCoeff k 2 (k - 1)|)|} :=
        ⟨0, fun _ ⟨_, _, hr⟩ ↦ hr ▸ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _⟩
      refine (csInf_le hbdd ⟨t, ht_pos.le, rfl⟩).trans_lt ?_
      have hcongr : ∀ i ∈ Finset.range k,
          |t * |ramanujanTypeCoeff k 2 i| - (|ramanujanTypeCoeff k 2 (k - 1)|)| =
            t * |ramanujanTypeCoeff k 2 i| - |ramanujanTypeCoeff k 2 (k - 1)| := fun i hi ↦ by
        have hmid_le := abs_ramanujanTypeCoeff_mid_le (n := 2) le_rfl (Finset.mem_range.mp hi)
        have hge : |ramanujanTypeCoeff k 2 (k - 1)| ≤ t * |ramanujanTypeCoeff k 2 i| := by
          calc |ramanujanTypeCoeff k 2 (k - 1)|
              = t * |ramanujanTypeCoeff k 2 j| := (div_mul_cancel₀ _ hAj_pos.ne').symm
            _ ≤ t * |ramanujanTypeCoeff k 2 i| := mul_le_mul_of_nonneg_left hmid_le ht_pos.le
        exact abs_of_nonneg (sub_nonneg.mpr hge)
      rw [Finset.sum_congr rfl hcongr, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
        Finset.card_range, nsmul_eq_mul]
      suffices hsum_lt :
          ∑ i ∈ Finset.range k, |ramanujanTypeCoeff k 2 i| <
            ((k : ℝ) + 1) * |ramanujanTypeCoeff k 2 j| by
        have hmul := mul_lt_mul_of_pos_left hsum_lt ht_pos
        have hcancel : t * (((k : ℝ) + 1) * |ramanujanTypeCoeff k 2 j|) =
            ((k : ℝ) + 1) * |ramanujanTypeCoeff k 2 (k - 1)| := by
          dsimp only [t]
          field_simp [hAj_pos.ne']
        linarith
      have hsum_ub :
          ∑ i ∈ Finset.range k, |ramanujanTypeCoeff k 2 i| <
            (2 : ℝ) ^ (2 * k + 2) * ((2 : ℝ) ^ (2 * k + 2) - 1) * (2 * (k : ℝ) + 1) /
              ((2 * Real.pi) ^ (2 * k + 2) * ((2 : ℝ) ^ (2 * k + 1) - 1)) := by
        rw [sum_abs_ramanujanTypeCoeff_two hk]
        have hb := (bernoulli_even_abs_bounds (n := k + 1) (by omega)).2
        rw [show 2 * (k + 1) = 2 * k + 2 by omega] at hb
        have hfac : (0 : ℝ) < ((2 * k + 2)! : ℝ) := by positivity
        have hnum_pos : 0 < ((2 : ℝ) ^ (2 * k + 2) - 1) * (2 * (k : ℝ) + 1) := by
          have : (1 : ℝ) < (2 : ℝ) ^ (2 * k + 2) := one_lt_pow₀ one_lt_two (by omega)
          positivity
        refine (mul_lt_mul_of_pos_left hb (div_pos hnum_pos hfac)).trans_eq ?_
        have h1m : 1 - (2 : ℝ) ^ (1 - 2 * ((k + 1 : ℕ) : ℤ)) =
            ((2 : ℝ) ^ (2 * k + 1) - 1) / (2 : ℝ) ^ (2 * k + 1) := by
          rw [show 1 - 2 * ((k + 1 : ℕ) : ℤ) = -((2 * k + 1 : ℕ) : ℤ) by push_cast; ring,
            zpow_neg, zpow_natCast]
          field_simp
        have h2k1 : 0 < (2 : ℝ) ^ (2 * k + 1) - 1 :=
          sub_pos.mpr (one_lt_pow₀ one_lt_two (by omega))
        rw [h1m]
        field_simp [hfac.ne', h2k1.ne']
        rw [show (2 : ℝ) ^ (2 * k + 2) = 2 * (2 : ℝ) ^ (2 * k + 1) by
          rw [show 2 * k + 2 = (2 * k + 1) + 1 by omega, pow_succ, mul_comm]]
        ring
      have hAj_lb :
          4 * ((2 : ℝ) ^ (2 * k + 2) - 5 * (2 : ℝ) ^ k) / (2 * Real.pi) ^ (2 * k + 2) <
            |ramanujanTypeCoeff k 2 j| := by
        refine lt_trans ?_ (lower_bound_abs_ramanujanTypeCoeff (k := k) (n := 2) (j := j)
          le_rfl hj_lt)
        rw [Nat.cast_ofNat]
        refine div_lt_div_of_pos_right ?_ (by positivity)
        have hmid_prod :
            (2 : ℝ) ^ (2 * k + 2) - 5 * (2 : ℝ) ^ k <
              ((2 : ℝ) ^ (2 * j + 2) - 1) * ((2 : ℝ) ^ (2 * k - 2 * j) - 1) := by
          have hk_pow : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
          rcases Nat.even_or_odd' k with ⟨m, rfl | rfl⟩
          · have hj_eq : j = m - 1 := by dsimp only [j]; omega
            rw [hj_eq, show 2 * (m - 1) + 2 = 2 * m by omega,
              show 2 * (2 * m) - 2 * (m - 1) = 2 * m + 2 by omega,
              show 2 * (2 * m) + 2 = 2 * m + (2 * m + 2) by omega,
              pow_add (2 : ℝ) (2 * m) (2 * m + 2),
              show (2 : ℝ) ^ (2 * m + 2) = 4 * (2 : ℝ) ^ (2 * m) by rw [pow_add]; norm_num; ring]
            linarith
          · have hj_eq : j = m := by dsimp only [j]; omega
            rw [hj_eq, show 2 * (2 * m + 1) - 2 * m = 2 * m + 2 by omega,
              show 2 * (2 * m + 1) + 2 = (2 * m + 2) + (2 * m + 2) by omega,
              pow_add (2 : ℝ) (2 * m + 2) (2 * m + 2),
              show (2 : ℝ) ^ (2 * m + 2) = 2 * (2 : ℝ) ^ (2 * m + 1) by
                rw [show 2 * m + 2 = (2 * m + 1) + 1 by omega, pow_succ, mul_comm]]
            linarith [hk_pow]
        linarith
      refine hsum_ub.trans (lt_trans ?_ (mul_lt_mul_of_pos_left hAj_lb (by positivity)))
      set u : ℝ := (2 : ℝ) ^ k
      have hu_ge : 3 * (k : ℝ) + 17 ≤ u := by
        dsimp only [u]
        have hnat := three_mul_add_seventeen_le_two_pow hk5
        exact_mod_cast hnat
      have h2k1_eq : (2 : ℝ) ^ (2 * k + 1) = 2 * u ^ 2 := by
        dsimp only [u]; rw [pow_add, pow_mul']; norm_num; ring
      have h2k2_eq : (2 : ℝ) ^ (2 * k + 2) = 4 * u ^ 2 := by
        dsimp only [u]; rw [pow_add, pow_mul']; norm_num; ring
      have hden1 : 0 < (2 * Real.pi) ^ (2 * k + 2) := by positivity
      have hden2 : 0 < (2 : ℝ) ^ (2 * k + 1) - 1 := by rw [h2k1_eq]; nlinarith
      rw [mul_div_assoc', div_lt_div_iff₀ (mul_pos hden1 hden2) hden1, h2k1_eq, h2k2_eq]
      have hpoly : 4 * u ^ 2 * (4 * u ^ 2 - 1) * (2 * (k : ℝ) + 1) <
          ((k : ℝ) + 1) * (4 * (4 * u ^ 2 - 5 * u)) * (2 * u ^ 2 - 1) := by
        have hk_nn : (0 : ℝ) ≤ (k : ℝ) := by positivity
        have hu_pos : 0 < u := by linarith
        have hlead : 8 * (k : ℝ) + 232 ≤ 16 * u - (40 * (k : ℝ) + 40) := by linarith
        have hu2 : 0 ≤ u ^ 2 := sq_nonneg u
        have hstep1 : (8 * (k : ℝ) + 232) * u ≤ (16 * u - (40 * (k : ℝ) + 40)) * u :=
          mul_le_mul_of_nonneg_right hlead hu_pos.le
        have hstep2 : (8 * (k : ℝ) + 12) * u ^ 2 < (16 * u - (40 * (k : ℝ) + 40)) * u ^ 3 := by
          have : 8 * (k : ℝ) + 12 < (8 * (k : ℝ) + 232) * u := by nlinarith
          nlinarith
        nlinarith
      calc 4 * u ^ 2 * (4 * u ^ 2 - 1) * (2 * (k : ℝ) + 1) * (2 * Real.pi) ^ (2 * k + 2)
          < (((k : ℝ) + 1) * (4 * (4 * u ^ 2 - 5 * u)) * (2 * u ^ 2 - 1)) *
              (2 * Real.pi) ^ (2 * k + 2) := mul_lt_mul_of_pos_right hpoly hden1
        _ = ((k : ℝ) + 1) * (4 * (4 * u ^ 2 - 5 * u)) *
              ((2 * Real.pi) ^ (2 * k + 2) * (2 * u ^ 2 - 1)) := by ring
    exact ⟨hlt, (prop33ConstInf_eq_prop33SchinzelInf hk le_rfl) ▸ hlt⟩

end Prop33ErrataAndRepairs

end Papers.arxiv_2306_10283
