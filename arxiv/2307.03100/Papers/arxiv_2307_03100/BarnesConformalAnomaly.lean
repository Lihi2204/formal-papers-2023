module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. S. Dowker, "Note on a numerical equality
   regarding the eta invariant on Berger spheres", arXiv:2307.03100 (v2),
   https://arxiv.org/abs/2307.03100. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.MellinTransform.Asymptotics
public import PaperLib.NumberTheory.BernoulliPolynomial.GeneratingKernel
public import PaperLib.NumberTheory.BernoulliPolynomial.HigherOrderBernoulli
public import Mathlib.NumberTheory.LSeries.HurwitzZeta

import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.PSeriesComplex
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.NumberTheory.LSeries.HurwitzZetaValues
import TauCeti.Analysis.Complex.VerticalStrip.Basic
import TauCeti.Analysis.MellinTransform
import TauCeti.Analysis.MellinTransform.Basic

/-!
# Barnes Spectral Zeta Function and Dirac Conformal Anomaly on Round Even Spheres

This module formalizes under standard Lean axioms the analytic spectral zeta-function theory
underlying the round even-sphere Dirac conformal anomaly and its higher-order Bernoulli (Nörlund)
polynomial representation in J. S. Dowker, *"Note on a numerical equality regarding the eta
invariant on Berger spheres"*, `arXiv:2307.03100v2`.

1. **Holomorphic Barnes generating kernel and Mellin kernel**:
   We construct the removable-singularity holomorphic Barnes generating kernel
   `barnesGenKernel n a z = (Bernoulli.bernoulliGenKernel 0 z) ^ n * exp ((n - a) * z)` on the open
   disk `{z : ℂ | ‖z‖ < 2 * π}`, prove its complex analyticity and exact $j$-th Taylor derivative
   `B_j^{(n)}(n - a)` at `z = 0`, and relate it on `(0, ∞)` to the real-line Barnes Mellin kernel
   `barnesMellinKernel n a t = e^{-a t} / (1 - e^{-t}) ^ n`.
2. **Unit-parameter Barnes zeta function via Gamma-normalized Mellin continuation**:
   Using Flajolet--Gourdon--Dumas leftward Mellin continuation (`mellinSingularRemZero`) normalized
   by `(Γ(s + 1))⁻¹ * s = (Γ(s))⁻¹` without any removable `0 / 0` singularity at `s = 0`, we define
   `barnesZeta n a s`, establish complex analyticity (`AnalyticOnNhd ℂ`) on the connected punctured
   half-plane `{s : ℂ | -1 < s.re} \ {1, …, n}` (which contains both `s = 0` and the convergence
   half-plane `{s : ℂ | n < s.re}`), prove unconditional Dirichlet series convergence
   `∑_{k=0}^∞ C(k + n - 1, n - 1) (k + a)^{-s}` for `n < s.re`, evaluate `barnesZeta n a 0` in
   terms of `Polynomial.higherOrderBernoulli n n`, and establish the Hurwitz and Riemann zeta
   finite-sum decompositions for `a ∈ (0, 1]` and positive integer `a = m`.
3. **Round even-sphere Dirac squared-operator spectral zeta function and benchmark anomalies**:
   We define the spinor eigenvalue multiplicities `diracEigenMultEvenSphere n k` and the spectral
   zeta function `diracZetaEvenSphere n s = 2 * 2 ^ (n / 2) * barnesZeta n (n / 2) (2 * s)`, prove
   complex analyticity across `{s : ℂ | -1 / 2 < s.re} \ {1 / 2, …, n / 2}`, prove unconditional
   spectral Dirichlet series convergence `∑_{k=0}^∞ d_k ((k + n / 2)^2)^{-s}` for `n / 2 < s.re`,
   prove the closed formula `2 ^ (n / 2) * (2 / n!) * B_n^{(n)}(n / 2)` at `s = 0` for all even `n`,
   and verify all concrete rational values on `S^2, S^4, S^6, S^8, S^10, S^12, S^14`.

## Main declarations

- `Papers.«arxiv-2307.03100».barnesGenKernel`,
  `Papers.«arxiv-2307.03100».analyticOnNhd_barnesGenKernel`,
  `Papers.«arxiv-2307.03100».iteratedDeriv_barnesGenKernel_zero`,
  `Papers.«arxiv-2307.03100».barnesMellinKernel`,
  `Papers.«arxiv-2307.03100».barnesMellinKernel_of_pos`: holomorphic Barnes generating kernel,
  Taylor derivatives via `Polynomial.higherOrderBernoulli`, and real-line Mellin kernel.
- `Papers.«arxiv-2307.03100».barnesTaylorCoeff`, `Papers.«arxiv-2307.03100».barnesZeta`,
  `Papers.«arxiv-2307.03100».analyticOnNhd_barnesZeta`,
  `Papers.«arxiv-2307.03100».isConnected_barnesZetaDomain`,
  `Papers.«arxiv-2307.03100».analyticAt_barnesZeta_zero`,
  `Papers.«arxiv-2307.03100».hasSum_barnesZeta`, `Papers.«arxiv-2307.03100».barnesZeta_eq_tsum`,
  `Papers.«arxiv-2307.03100».barnesZeta_zero_eq_sub`, `Papers.«arxiv-2307.03100».barnesZeta_zero`,
  `Papers.«arxiv-2307.03100».barnesZeta_zero_rat`,
  `Papers.«arxiv-2307.03100».barnesZeta_eq_sum_hurwitzZeta`,
  `Papers.«arxiv-2307.03100».barnesZeta_nat_eq_sum_riemannZeta`: unit-parameter Barnes zeta
  function, punctured-half-plane analyticity and uniqueness domain, Dirichlet series, `s = 0`
  evaluation, and Hurwitz/Riemann zeta finite-sum decompositions.
- `Papers.«arxiv-2307.03100».diracEigenMultEvenSphere`,
  `Papers.«arxiv-2307.03100».diracZetaEvenSphere`,
  `Papers.«arxiv-2307.03100».analyticOnNhd_diracZetaEvenSphere`,
  `Papers.«arxiv-2307.03100».analyticAt_diracZetaEvenSphere_zero`,
  `Papers.«arxiv-2307.03100».hasSum_diracZetaEvenSphere`,
  `Papers.«arxiv-2307.03100».diracZetaEvenSphere_eq_tsum`,
  `Papers.«arxiv-2307.03100».diracZetaEvenSphere_zero_even`,
  `Papers.«arxiv-2307.03100».diracZetaEvenSphere_two_zero`,
  `Papers.«arxiv-2307.03100».diracZetaEvenSphere_four_zero`,
  `Papers.«arxiv-2307.03100».diracZetaEvenSphere_six_zero`,
  `Papers.«arxiv-2307.03100».diracZetaEvenSphere_eight_zero`,
  `Papers.«arxiv-2307.03100».diracZetaEvenSphere_ten_zero`,
  `Papers.«arxiv-2307.03100».diracZetaEvenSphere_twelve_zero`,
  `Papers.«arxiv-2307.03100».diracZetaEvenSphere_fourteen_zero`: round even-sphere Dirac spectral
  zeta function, `s = 0` higher-order Bernoulli formula, and Cappelli--D'Appollonio values.

## Source correspondence

- `main.tex`, Section 3 (`\bf3. A numerical identity`,
  lines 2417--2438):
  - Barnes spectral zeta representation and `s = 0` evaluation in terms of $B_n^{(n)}(n/2)$
    (lines 2431--2438): `barnesGenKernel`, `barnesMellinKernel`, `barnesZeta`,
    `analyticOnNhd_barnesZeta`, `hasSum_barnesZeta`, `barnesZeta_zero`, `barnesZeta_zero_rat`,
    `diracEigenMultEvenSphere`, `diracZetaEvenSphere`, `hasSum_diracZetaEvenSphere`,
    `diracZetaEvenSphere_zero_even`.
  - Footnote 5 Hurwitz/Riemann zeta decomposition (line 2431): `barnesZeta_eq_sum_hurwitzZeta`,
    `barnesZeta_nat_eq_sum_riemannZeta`.
  - Cappelli--D'Appollonio round even-sphere $\zeta(0)$ table on $\mathrm{S}^2$ through
    $\mathrm{S}^{14}$ (lines 2419--2429): `diracZetaEvenSphere_two_zero`,
    `diracZetaEvenSphere_four_zero`, `diracZetaEvenSphere_six_zero`,
    `diracZetaEvenSphere_eight_zero`, `diracZetaEvenSphere_ten_zero`,
    `diracZetaEvenSphere_twelve_zero`, `diracZetaEvenSphere_fourteen_zero`.
-/

@[expose] public section

open Filter Asymptotics Set Real Complex MeasureTheory
open scoped Topology Polynomial

namespace Papers.arxiv_2307_03100

/-! ### 1. Holomorphic Barnes generating kernel and real-line Mellin kernel -/

/-- The removable-singularity holomorphic Barnes generating kernel
$\bigl(\frac{z}{e^z - 1}\bigr)^n e^{(n - a) z}$ on $\{z \in \mathbb{C} : \|z\| < 2\pi\}$, defined
using `Bernoulli.bernoulliGenKernel 0 z` so that $z = 0$ is smooth without division by zero. -/
noncomputable def barnesGenKernel (n : ℕ) (a : ℝ) (z : ℂ) : ℂ :=
  Bernoulli.bernoulliGenKernel 0 z ^ n * Complex.exp (((n : ℂ) - (a : ℂ)) * z)

/-- Function-level definitional formula for `barnesGenKernel`. -/
theorem barnesGenKernel_def (n : ℕ) (a : ℝ) :
    barnesGenKernel n a = fun z ↦
      Bernoulli.bernoulliGenKernel 0 z ^ n * Complex.exp (((n : ℂ) - (a : ℂ)) * z) :=
  rfl

/-- Pointwise evaluation of `barnesGenKernel`. -/
@[simp, grind =]
theorem barnesGenKernel_apply (n : ℕ) (a : ℝ) (z : ℂ) :
    barnesGenKernel n a z =
      Bernoulli.bernoulliGenKernel 0 z ^ n * Complex.exp (((n : ℂ) - (a : ℂ)) * z) :=
  rfl

/-- At $z = 0$, `barnesGenKernel n a 0 = 1`. -/
@[grind =]
theorem barnesGenKernel_zero (n : ℕ) (a : ℝ) : barnesGenKernel n a 0 = 1 := by
  simp [barnesGenKernel]

/-- Away from $z = 0$, `barnesGenKernel n a z` equals $(z / (e^z - 1))^n e^{(n - a) z}$. -/
theorem barnesGenKernel_of_ne_zero (n : ℕ) (a : ℝ) {z : ℂ} (hz : z ≠ 0) :
    barnesGenKernel n a z =
      (z / (Complex.exp z - 1)) ^ n * Complex.exp (((n : ℂ) - (a : ℂ)) * z) := by
  rw [barnesGenKernel_apply, Bernoulli.bernoulliGenKernel_of_ne_zero 0 hz, zero_mul,
    Complex.exp_zero, mul_one]

/-- Complex analyticity of `barnesGenKernel n a` on the open disk
$\{z \in \mathbb{C} : \|z\| < 2\pi\}$. -/
theorem analyticOnNhd_barnesGenKernel (n : ℕ) (a : ℝ) :
    AnalyticOnNhd ℂ (barnesGenKernel n a) {z : ℂ | ‖z‖ < 2 * Real.pi} := by
  intro z hz
  exact ((Bernoulli.analyticAt_bernoulliGenKernel 0 hz).pow n).mul
    ((analyticAt_const.mul analyticAt_id).cexp)

/-- Complex analyticity of `barnesGenKernel n a` at every point $z$ with $\|z\| < 2\pi$. -/
theorem analyticAt_barnesGenKernel (n : ℕ) (a : ℝ) {z : ℂ} (hz : ‖z‖ < 2 * Real.pi) :
    AnalyticAt ℂ (barnesGenKernel n a) z :=
  analyticOnNhd_barnesGenKernel n a z hz

private lemma iteratedDeriv_pow_bernoulliGenKernel_mul_exp_zero (n : ℕ) (x : ℂ) (j : ℕ) :
    iteratedDeriv j (fun z : ℂ ↦ Bernoulli.bernoulliGenKernel 0 z ^ n * Complex.exp (x * z)) 0 =
      Polynomial.aeval x (Polynomial.higherOrderBernoulli n j) := by
  induction n generalizing j x with
  | zero =>
    have hfun : (fun z : ℂ ↦ Bernoulli.bernoulliGenKernel 0 z ^ 0 * Complex.exp (x * z)) =
        fun z : ℂ ↦ Complex.exp (x * z) := by
      ext z; simp
    have hderiv : ∀ m : ℕ, iteratedDeriv m (fun z : ℂ ↦ Complex.exp (x * z)) =
        fun z : ℂ ↦ x ^ m * Complex.exp (x * z) := by
      intro m
      induction m with
      | zero => ext z; simp
      | succ m ih =>
        rw [iteratedDeriv_succ, ih]; ext z
        have hexp : HasDerivAt (fun w : ℂ ↦ Complex.exp (x * w)) (Complex.exp (x * z) * x) z := by
          simpa only [mul_one] using ((hasDerivAt_id' z).const_mul x).cexp
        refine ((hexp.const_mul (x ^ m)).congr_deriv ?_).deriv
        rw [pow_succ]; ring
    rw [hfun, congrFun (hderiv j) 0, mul_zero, Complex.exp_zero, mul_one,
      Polynomial.higherOrderBernoulli_zero_left, map_pow, Polynomial.aeval_X]
  | succ n ih =>
    have h0 : ‖(0 : ℂ)‖ < 2 * Real.pi := by simp [Real.pi_pos]
    have hfun : (fun z : ℂ ↦ Bernoulli.bernoulliGenKernel 0 z ^ (n + 1) * Complex.exp (x * z)) =
        (Bernoulli.bernoulliGenKernel 0) *
          (fun z : ℂ ↦ Bernoulli.bernoulliGenKernel 0 z ^ n * Complex.exp (x * z)) := by
      ext z; simp [pow_succ']; ring
    have hcd1 : ContDiffAt ℂ (j : WithTop ℕ∞) (Bernoulli.bernoulliGenKernel 0) 0 :=
      (Bernoulli.analyticAt_bernoulliGenKernel 0 h0).contDiffAt.of_le le_top
    have hcd2 : ContDiffAt ℂ (j : WithTop ℕ∞)
        (fun z : ℂ ↦ Bernoulli.bernoulliGenKernel 0 z ^ n * Complex.exp (x * z)) 0 :=
      (((Bernoulli.analyticAt_bernoulliGenKernel 0 h0).pow n).mul
        ((analyticAt_const.mul analyticAt_id).cexp)).contDiffAt.of_le le_top
    rw [hfun, iteratedDeriv_mul hcd1 hcd2]
    have hconv := Polynomial.aeval_higherOrderBernoulli_add_order 1 n j (0 : ℂ) x
    rw [zero_add, add_comm 1 n] at hconv
    rw [hconv]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Bernoulli.iteratedDeriv_bernoulliGenKernel_zero, ih x (j - i),
      Polynomial.higherOrderBernoulli_one_left]

/-- At $z = 0$, the $j$-th complex derivative of `barnesGenKernel n a` evaluates to the
higher-order Bernoulli polynomial $B_j^{(n)}(n - a)$. -/
theorem iteratedDeriv_barnesGenKernel_zero (n : ℕ) (a : ℝ) (j : ℕ) :
    iteratedDeriv j (barnesGenKernel n a) 0 =
      Polynomial.aeval ((n : ℂ) - (a : ℂ)) (Polynomial.higherOrderBernoulli n j) :=
  iteratedDeriv_pow_bernoulliGenKernel_mul_exp_zero n ((n : ℂ) - (a : ℂ)) j

/-- The real-line Barnes Mellin kernel, equal to $e^{-a t} / (1 - e^{-t})^n$ (cast to $\mathbb{C}$)
for $t > 0$ and $0$ for $t \le 0$. -/
noncomputable def barnesMellinKernel (n : ℕ) (a : ℝ) (t : ℝ) : ℂ :=
  if t ≤ 0 then 0 else ((Real.exp (-a * t) / (1 - Real.exp (-t)) ^ n : ℝ) : ℂ)

/-- Function-level definitional formula for `barnesMellinKernel`. -/
theorem barnesMellinKernel_def (n : ℕ) (a : ℝ) :
    barnesMellinKernel n a =
      fun t ↦ if t ≤ 0 then 0 else ((Real.exp (-a * t) / (1 - Real.exp (-t)) ^ n : ℝ) : ℂ) :=
  rfl

/-- Pointwise evaluation of `barnesMellinKernel`. -/
@[simp, grind =]
theorem barnesMellinKernel_apply (n : ℕ) (a : ℝ) (t : ℝ) :
    barnesMellinKernel n a t =
      if t ≤ 0 then 0 else ((Real.exp (-a * t) / (1 - Real.exp (-t)) ^ n : ℝ) : ℂ) :=
  rfl

/-- For $t \le 0$, `barnesMellinKernel n a t = 0`. -/
theorem barnesMellinKernel_of_nonpos (n : ℕ) (a : ℝ) {t : ℝ} (ht : t ≤ 0) :
    barnesMellinKernel n a t = 0 := by
  simp [barnesMellinKernel, ht]

/-- Factorization of `barnesMellinKernel` on $(0, \infty)$:
for $t > 0$, $e^{-a t} / (1 - e^{-t})^n = t^{-n} \cdot \mathrm{barnesGenKernel}(n, a, t)$. -/
theorem barnesMellinKernel_of_pos (n : ℕ) (a : ℝ) {t : ℝ} (ht : 0 < t) :
    barnesMellinKernel n a t = (t : ℂ) ^ (-(n : ℂ)) * barnesGenKernel n a (t : ℂ) := by
  have ht_not_le : ¬ t ≤ 0 := not_le.mpr ht
  have htc_ne : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
  have hexp_sub : Complex.exp (t : ℂ) - 1 ≠ 0 := by
    rw [← Complex.ofReal_exp, sub_ne_zero, Ne, ← Complex.ofReal_one, Complex.ofReal_inj]
    exact (Real.one_lt_exp_iff.mpr ht).ne'
  rw [barnesMellinKernel_apply, ite_eq_right ht_not_le, barnesGenKernel_of_ne_zero n a htc_ne,
    Complex.cpow_neg, Complex.cpow_natCast]
  have hden : ((1 - Real.exp (-t) : ℝ) : ℂ) =
      Complex.exp (-(t : ℂ)) * (Complex.exp (t : ℂ) - 1) := by
    rw [Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_exp, Complex.ofReal_neg, mul_sub,
      mul_one, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
  have hexp_pow : Complex.exp (-(t : ℂ)) ^ n * Complex.exp ((n : ℂ) * (t : ℂ)) = 1 := by
    rw [← Complex.exp_nat_mul, ← Complex.exp_add]
    have hzero : (n : ℂ) * -(t : ℂ) + (n : ℂ) * (t : ℂ) = 0 := by ring
    rw [hzero, Complex.exp_zero]
  have hexp_na : Complex.exp (((n : ℂ) - (a : ℂ)) * (t : ℂ)) =
      Complex.exp ((n : ℂ) * (t : ℂ)) * ((Real.exp (-a * t) : ℝ) : ℂ) := by
    rw [Complex.ofReal_exp, show (-a * t : ℝ) = -(a * t) by ring, Complex.ofReal_neg,
      Complex.ofReal_mul, ← Complex.exp_add]
    congr 1; ring
  rw [Complex.ofReal_div, Complex.ofReal_pow, hden, mul_pow, hexp_na, div_pow]
  field_simp [htc_ne, hexp_sub, Complex.exp_ne_zero (-(t : ℂ))]
  rw [mul_comm (t : ℂ) (n : ℂ)]
  exact hexp_pow.symm

/-! ### 2. Unit-parameter Barnes zeta function via Gamma-normalized Mellin continuation -/

/-- The $j$-th Taylor coefficient $B_j^{(n)}(n - a) / j!$ of `barnesGenKernel n a` at $z = 0$. -/
noncomputable def barnesTaylorCoeff (n : ℕ) (a : ℝ) (j : ℕ) : ℂ :=
  Polynomial.aeval ((n : ℂ) - (a : ℂ)) (Polynomial.higherOrderBernoulli n j) / (j.factorial : ℂ)

/-- Function-level definitional formula for `barnesTaylorCoeff`. -/
theorem barnesTaylorCoeff_def (n : ℕ) (a : ℝ) :
    barnesTaylorCoeff n a = fun j ↦
      Polynomial.aeval ((n : ℂ) - (a : ℂ)) (Polynomial.higherOrderBernoulli n j) /
        (j.factorial : ℂ) :=
  rfl

/-- Pointwise evaluation of `barnesTaylorCoeff`. -/
@[simp, grind =]
theorem barnesTaylorCoeff_apply (n : ℕ) (a : ℝ) (j : ℕ) :
    barnesTaylorCoeff n a j =
      Polynomial.aeval ((n : ℂ) - (a : ℂ)) (Polynomial.higherOrderBernoulli n j) /
        (j.factorial : ℂ) :=
  rfl

/-- The unit-parameter Barnes spectral zeta function $\zeta_n(s, a)$, defined across
$\{s \in \mathbb{C} : \mathrm{Re}(s) > -1\} \setminus \{1, \dots, n\}$ by multiplying the regular
part and polar sum of the leftward Mellin continuation `MeasureTheory.mellinMeromorphicLeft` by
$\Gamma(s)^{-1} = s / \Gamma(s + 1)$ with the $j = n$ pole cancelled algebraically at $s = 0$. -/
noncomputable def barnesZeta (n : ℕ) (a : ℝ) (s : ℂ) : ℂ :=
  (Complex.Gamma (s + 1))⁻¹ *
    (s * (mellin ((Set.Ioc 0 1).indicator
            (MeasureTheory.mellinSingularRemZero (barnesMellinKernel n a)
              (fun j : Fin (n + 1) ↦ (j.1 : ℂ) - (n : ℂ)) (fun _ ↦ 0)
              (fun j : Fin (n + 1) ↦ barnesTaylorCoeff n a j.1))) s +
          mellin ((Set.Ioi 1).indicator (barnesMellinKernel n a)) s) +
      (∑ j ∈ Finset.range n,
        barnesTaylorCoeff n a j * (s / (s - ((n : ℂ) - (j : ℂ))))) +
      barnesTaylorCoeff n a n)

/-- Function-level definitional formula for `barnesZeta`. -/
theorem barnesZeta_def (n : ℕ) (a : ℝ) :
    barnesZeta n a = fun s ↦
      (Complex.Gamma (s + 1))⁻¹ *
        (s * (mellin ((Set.Ioc 0 1).indicator
                (MeasureTheory.mellinSingularRemZero (barnesMellinKernel n a)
                  (fun j : Fin (n + 1) ↦ (j.1 : ℂ) - (n : ℂ)) (fun _ ↦ 0)
                  (fun j : Fin (n + 1) ↦ barnesTaylorCoeff n a j.1))) s +
              mellin ((Set.Ioi 1).indicator (barnesMellinKernel n a)) s) +
          (∑ j ∈ Finset.range n,
            barnesTaylorCoeff n a j * (s / (s - ((n : ℂ) - (j : ℂ))))) +
          barnesTaylorCoeff n a n) :=
  rfl

/-- Pointwise evaluation of `barnesZeta`. -/
@[simp, grind =]
theorem barnesZeta_apply (n : ℕ) (a : ℝ) (s : ℂ) :
    barnesZeta n a s =
      (Complex.Gamma (s + 1))⁻¹ *
        (s * (mellin ((Set.Ioc 0 1).indicator
                (MeasureTheory.mellinSingularRemZero (barnesMellinKernel n a)
                  (fun j : Fin (n + 1) ↦ (j.1 : ℂ) - (n : ℂ)) (fun _ ↦ 0)
                  (fun j : Fin (n + 1) ↦ barnesTaylorCoeff n a j.1))) s +
              mellin ((Set.Ioi 1).indicator (barnesMellinKernel n a)) s) +
          (∑ j ∈ Finset.range n,
            barnesTaylorCoeff n a j * (s / (s - ((n : ℂ) - (j : ℂ))))) +
          barnesTaylorCoeff n a n) :=
  rfl

private lemma locallyIntegrableOn_barnesMellinKernel (n : ℕ) (a : ℝ) :
    LocallyIntegrableOn (barnesMellinKernel n a) (Ioi 0) := by
  refine (continuousOn_of_forall_continuousAt fun t ht ↦ ?_).locallyIntegrableOn measurableSet_Ioi
  have ht_pos : 0 < t := ht
  have heq : barnesMellinKernel n a =ᶠ[𝓝 t]
      fun u : ℝ ↦ ((Real.exp (-a * u) / (1 - Real.exp (-u)) ^ n : ℝ) : ℂ) := by
    filter_upwards [Ioi_mem_nhds ht_pos] with u hu
    exact ite_eq_right (not_le.mpr hu)
  refine ContinuousAt.congr_of_eventuallyEq ?_ heq
  have h1 : 1 - Real.exp (-t) ≠ 0 := sub_ne_zero.mpr (Real.exp_lt_one_iff.mpr (by linarith)).ne'
  have hpow : (1 - Real.exp (-t)) ^ n ≠ 0 := pow_ne_zero n h1
  exact Complex.continuous_ofReal.continuousAt.comp
    (((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousAt).div
      (((continuous_const.sub (Real.continuous_exp.comp continuous_neg)).pow n).continuousAt) hpow)

private lemma isBigO_barnesGenKernel_sub_taylor (n : ℕ) (a : ℝ) :
    (fun z : ℂ ↦ barnesGenKernel n a z -
      ∑ j ∈ Finset.range (n + 1), barnesTaylorCoeff n a j * z ^ j) =O[𝓝 0]
      (fun z : ℂ ↦ ‖z‖ ^ (n + 1)) := by
  have h0 : ‖(0 : ℂ)‖ < 2 * Real.pi := by simp [Real.pi_pos]
  have hp := (analyticAt_barnesGenKernel n a h0).hasFPowerSeriesAt
  have hbig := hp.isBigO_sub_partialSum_pow (n + 1)
  refine hbig.congr' (Eventually.of_forall fun z ↦ ?_) EventuallyEq.rfl
  dsimp only
  rw [zero_add, FormalMultilinearSeries.partialSum]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [FormalMultilinearSeries.apply_eq_pow_smul_coeff, FormalMultilinearSeries.coeff_ofScalars,
    smul_eq_mul, iteratedDeriv_barnesGenKernel_zero, barnesTaylorCoeff_apply, mul_comm]

/-- Small-$t$ Taylor remainder bound at $0^+$: subtracting the singular Laurent polynomial of order
$n$ from `barnesMellinKernel n a` leaves an $O(t)$ remainder as $t \to 0^+$. -/
theorem isBigO_mellinSingularRemZero_barnesMellinKernel (n : ℕ) (a : ℝ) :
    MeasureTheory.mellinSingularRemZero (barnesMellinKernel n a)
      (fun j : Fin (n + 1) ↦ (j.1 : ℂ) - (n : ℂ)) (fun _ ↦ 0)
      (fun j : Fin (n + 1) ↦ barnesTaylorCoeff n a j.1) =O[𝓝[>] 0] (· ^ (1 : ℝ)) := by
  have htend : Tendsto (fun t : ℝ ↦ (t : ℂ)) (𝓝[>] 0) (𝓝 0) :=
    (Complex.continuous_ofReal.tendsto' 0 0 Complex.ofReal_zero).mono_left nhdsWithin_le_nhds
  have hcomp := (isBigO_barnesGenKernel_sub_taylor n a).comp_tendsto htend
  rw [isBigO_iff] at hcomp ⊢
  obtain ⟨C, hC⟩ := hcomp
  refine ⟨|C|, ?_⟩
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one, hC] with t ht hCt
  have ht0 : 0 < t := ht.1
  have htc_ne : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht0.ne'
  have hrem_eq : MeasureTheory.mellinSingularRemZero (barnesMellinKernel n a)
      (fun j : Fin (n + 1) ↦ (j.1 : ℂ) - (n : ℂ)) (fun _ ↦ 0)
      (fun j : Fin (n + 1) ↦ barnesTaylorCoeff n a j.1) t =
      (t : ℂ) ^ (-(n : ℂ)) * (barnesGenKernel n a (t : ℂ) -
        ∑ j ∈ Finset.range (n + 1), barnesTaylorCoeff n a j * (t : ℂ) ^ j) := by
    rw [MeasureTheory.mellinSingularRemZero_apply, barnesMellinKernel_of_pos n a ht0,
      Fin.sum_univ_eq_sum_range (fun j : ℕ ↦
        ((t : ℂ) ^ ((j : ℂ) - (n : ℂ)) * (Real.log t : ℂ) ^ (0 : ℕ)) • barnesTaylorCoeff n a j)
        (n + 1), mul_sub, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [pow_zero, mul_one, smul_eq_mul,
      show (j : ℂ) - (n : ℂ) = -(n : ℂ) + (j : ℂ) by ring,
      Complex.cpow_add _ _ htc_ne, Complex.cpow_natCast]
    ring
  rw [hrem_eq, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht0, Complex.neg_re,
    Complex.natCast_re, Real.norm_of_nonneg (Real.rpow_nonneg ht0.le _), Real.rpow_one]
  have hCt' : ‖barnesGenKernel n a (t : ℂ) -
      ∑ j ∈ Finset.range (n + 1), barnesTaylorCoeff n a j * (t : ℂ) ^ j‖ ≤
      |C| * t ^ (n + 1) := by
    dsimp only [Function.comp_def] at hCt
    rw [Real.norm_eq_abs, abs_pow, abs_norm, Complex.norm_real, Real.norm_of_nonneg ht0.le] at hCt
    exact hCt.trans (mul_le_mul_of_nonneg_right (le_abs_self C) (pow_nonneg ht0.le _))
  calc
    t ^ (-(n : ℝ)) * ‖barnesGenKernel n a (t : ℂ) -
        ∑ j ∈ Finset.range (n + 1), barnesTaylorCoeff n a j * (t : ℂ) ^ j‖
      ≤ t ^ (-(n : ℝ)) * (|C| * t ^ (n + 1)) :=
        mul_le_mul_of_nonneg_left hCt' (Real.rpow_nonneg ht0.le _)
    _ = |C| * (t ^ (-(n : ℝ)) * t ^ ((n + 1 : ℕ) : ℝ)) := by
        rw [Real.rpow_natCast]; ring
    _ = |C| * t := by
        rw [← Real.rpow_add ht0, show -(n : ℝ) + ((n + 1 : ℕ) : ℝ) = 1 by push_cast; ring,
          Real.rpow_one]

/-- Rapid decay at $+\infty$: for $a > 0$, `barnesMellinKernel n a` is $O(t^{-A})$ as $t \to \infty$
for every real exponent $A \in \mathbb{R}$. -/
theorem isBigO_barnesMellinKernel_atTop (n : ℕ) {a : ℝ} (ha : 0 < a) (A : ℝ) :
    barnesMellinKernel n a =O[atTop] (· ^ (-A)) := by
  have hexp : (fun t : ℝ ↦ Real.exp (-a * t)) =O[atTop] (· ^ (-A)) :=
    (isLittleO_exp_neg_mul_rpow_atTop ha (-A)).isBigO
  have h1 : 0 < 1 - Real.exp (-1) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num))
  have hbound : barnesMellinKernel n a =O[atTop] (fun t : ℝ ↦ Real.exp (-a * t)) := by
    refine IsBigO.of_bound ((1 - Real.exp (-1)) ^ n)⁻¹ ?_
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
    have ht0 : 0 < t := zero_lt_one.trans_le ht
    have hsub_ge : 1 - Real.exp (-1) ≤ 1 - Real.exp (-t) :=
      sub_le_sub_left (Real.exp_le_exp.mpr (by linarith)) 1
    have hpow_ge : (1 - Real.exp (-1)) ^ n ≤ (1 - Real.exp (-t)) ^ n :=
      pow_le_pow_left₀ h1.le hsub_ge n
    have hpow_pos : 0 < (1 - Real.exp (-1)) ^ n := pow_pos h1 n
    rw [barnesMellinKernel_apply, ite_eq_right (not_le.mpr ht0), Complex.norm_real,
      Real.norm_of_nonneg (div_nonneg (Real.exp_pos _).le (pow_nonneg (h1.le.trans hsub_ge) n)),
      Real.norm_of_nonneg (Real.exp_pos _).le, div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_right (inv_anti₀ hpow_pos hpow_ge) (Real.exp_pos _).le
  exact hbound.trans hexp

/-- For $s \ne 0$, `barnesZeta n a s` equals `(Complex.Gamma s)⁻¹` times
`MeasureTheory.mellinMeromorphicLeft` of `barnesMellinKernel n a`. -/
theorem barnesZeta_eq_inv_Gamma_mul_mellinMeromorphicLeft (n : ℕ) (a : ℝ) {s : ℂ} (hs : s ≠ 0) :
    barnesZeta n a s = (Complex.Gamma s)⁻¹ *
      MeasureTheory.mellinMeromorphicLeft (barnesMellinKernel n a)
        (fun j : Fin (n + 1) ↦ (j.1 : ℂ) - (n : ℂ)) (fun _ ↦ 0)
        (fun j : Fin (n + 1) ↦ barnesTaylorCoeff n a j.1) s := by
  rw [barnesZeta_apply, Complex.Gamma_add_one s hs, mul_inv,
    MeasureTheory.mellinMeromorphicLeft_apply, MeasureTheory.mellinPolarSumZero_apply,
    Fin.sum_univ_eq_sum_range
      (fun j : ℕ ↦ ((-1 : ℂ) ^ (0 : ℕ) * ((0 : ℕ).factorial : ℂ) /
        (s + ((j : ℂ) - (n : ℂ))) ^ ((0 : ℕ) + 1)) • barnesTaylorCoeff n a j) (n + 1),
    Finset.sum_range_succ]
  have hsum : (∑ x ∈ Finset.range n,
      ((-1 : ℂ) ^ (0 : ℕ) * ((0 : ℕ).factorial : ℂ) /
        (s + ((x : ℂ) - (n : ℂ))) ^ ((0 : ℕ) + 1)) • barnesTaylorCoeff n a x) =
      ∑ x ∈ Finset.range n, barnesTaylorCoeff n a x / (s - ((n : ℂ) - (x : ℂ))) := by
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, mul_one, zero_add, pow_one,
      smul_eq_mul]
    rw [show s + ((x : ℂ) - (n : ℂ)) = s - ((n : ℂ) - (x : ℂ)) by ring, div_eq_mul_inv,
      div_eq_mul_inv, one_mul, mul_comm]
  have hlast : ((-1 : ℂ) ^ (0 : ℕ) * ((0 : ℕ).factorial : ℂ) /
      (s + ((n : ℂ) - (n : ℂ))) ^ ((0 : ℕ) + 1)) • barnesTaylorCoeff n a n =
      barnesTaylorCoeff n a n / s := by
    simp [smul_eq_mul, div_eq_mul_inv, mul_comm]
  rw [hsum, hlast]
  have hpol : (∑ j ∈ Finset.range n,
      barnesTaylorCoeff n a j * (s / (s - ((n : ℂ) - (j : ℂ))))) =
      s * ∑ j ∈ Finset.range n, barnesTaylorCoeff n a j / (s - ((n : ℂ) - (j : ℂ))) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [hpol]
  field_simp [hs]
  ring

/-- Complex analyticity of `barnesZeta n a` on the punctured half-plane
$\{s \in \mathbb{C} : \mathrm{Re}(s) > -1\} \setminus \{1, \dots, n\}$. -/
theorem analyticOnNhd_barnesZeta (n : ℕ) {a : ℝ} (ha : 0 < a) :
    AnalyticOnNhd ℂ (barnesZeta n a)
      ({s : ℂ | -1 < s.re} \ ((fun k : ℕ ↦ ((k + 1 : ℕ) : ℂ)) '' ↑(Finset.range n))) := by
  intro s hs
  let A : ℝ := max (s.re + 1) 1
  have hs_strip : s ∈ Complex.HadamardThreeLines.verticalStrip (-1) A := by
    rw [TauCeti.Complex.HadamardThreeLines.mem_verticalStrip_iff, mem_Ioo]
    exact ⟨hs.1, lt_of_lt_of_le (lt_add_one s.re) (le_max_left _ _)⟩
  have hrem_bot : MeasureTheory.mellinSingularRemZero (barnesMellinKernel n a)
      (fun j : Fin (n + 1) ↦ (j.1 : ℂ) - (n : ℂ)) (fun _ ↦ 0)
      (fun j : Fin (n + 1) ↦ barnesTaylorCoeff n a j.1) =O[𝓝[>] 0] (· ^ (-(-1 : ℝ))) := by
    simpa only [neg_neg] using isBigO_mellinSingularRemZero_barnesMellinKernel n a
  have hreg_strip : AnalyticOnNhd ℂ
      (fun z ↦ mellin ((Set.Ioc 0 1).indicator
          (MeasureTheory.mellinSingularRemZero (barnesMellinKernel n a)
            (fun j : Fin (n + 1) ↦ (j.1 : ℂ) - (n : ℂ)) (fun _ ↦ 0)
            (fun j : Fin (n + 1) ↦ barnesTaylorCoeff n a j.1))) z +
        mellin ((Set.Ioi 1).indicator (barnesMellinKernel n a)) z)
      (Complex.HadamardThreeLines.verticalStrip (-1) A) :=
    MeasureTheory.analyticOnNhd_mellinMeromorphicLeft_regularPart
      (locallyIntegrableOn_barnesMellinKernel n a)
      (isBigO_barnesMellinKernel_atTop n ha A) hrem_bot
  have hreg : AnalyticAt ℂ
      (fun z ↦ mellin ((Set.Ioc 0 1).indicator
          (MeasureTheory.mellinSingularRemZero (barnesMellinKernel n a)
            (fun j : Fin (n + 1) ↦ (j.1 : ℂ) - (n : ℂ)) (fun _ ↦ 0)
            (fun j : Fin (n + 1) ↦ barnesTaylorCoeff n a j.1))) z +
        mellin ((Set.Ioi 1).indicator (barnesMellinKernel n a)) z) s :=
    hreg_strip s hs_strip
  have h_inv_gamma : AnalyticAt ℂ (fun z : ℂ ↦ (Complex.Gamma (z + 1))⁻¹) s := by
    have hentire : AnalyticOnNhd ℂ (fun z : ℂ ↦ (Complex.Gamma z)⁻¹) univ :=
      analyticOnNhd_univ_iff_differentiable.mpr Complex.differentiable_one_div_Gamma
    exact (hentire (s + 1) trivial).comp_of_eq (analyticAt_id.add analyticAt_const) rfl
  have hsum : AnalyticAt ℂ
      (fun z : ℂ ↦ ∑ j ∈ Finset.range n,
        barnesTaylorCoeff n a j * (z / (z - ((n : ℂ) - (j : ℂ))))) s := by
    refine Finset.analyticAt_fun_sum (Finset.range n) fun j hj ↦ ?_
    have hj_lt : j < n := Finset.mem_range.mp hj
    have hne : s - ((n : ℂ) - (j : ℂ)) ≠ 0 := by
      intro hsub
      have hs_eq : s = ((n - j - 1 + 1 : ℕ) : ℂ) := by
        have h1 : s = (n : ℂ) - (j : ℂ) := sub_eq_zero.mp hsub
        have hnat : (n - j - 1 + 1 : ℕ) = n - j := by omega
        rw [h1, hnat, Nat.cast_sub hj_lt.le]
      apply hs.2
      refine ⟨n - j - 1, ?_, hs_eq.symm⟩
      rw [Finset.coe_range, mem_Iio]
      omega
    exact analyticAt_const.mul
      (analyticAt_id.div (analyticAt_id.sub analyticAt_const) hne)
  rw [barnesZeta_def]
  exact h_inv_gamma.mul (((analyticAt_id.mul hreg).add hsum).add analyticAt_const)

private lemma mem_barnesZetaDomain_of_im_ne_zero (n : ℕ) {w : ℂ} (hre : -1 < w.re)
    (him : w.im ≠ 0) :
    w ∈ ({s : ℂ | -1 < s.re} \ ((fun k : ℕ ↦ ((k + 1 : ℕ) : ℂ)) '' ↑(Finset.range n))) := by
  refine ⟨hre, ?_⟩
  rintro ⟨k, _, hk⟩
  have him_eq := congrArg Complex.im hk
  simp only [Complex.natCast_im] at him_eq
  exact him him_eq.symm

/-- The punctured half-plane domain
$\{s \in \mathbb{C} : \mathrm{Re}(s) > -1\} \setminus \{1, \dots, n\}$ of `barnesZeta n a` is
connected, ensuring uniqueness of the analytic continuation from $\{s : \mathrm{Re}(s) > n\}$ to
$s = 0$. -/
theorem isConnected_barnesZetaDomain (n : ℕ) :
    IsConnected
      ({s : ℂ | -1 < s.re} \ ((fun k : ℕ ↦ ((k + 1 : ℕ) : ℂ)) '' ↑(Finset.range n))) := by
  let U : Set ℂ :=
    {s : ℂ | -1 < s.re} \ ((fun k : ℕ ↦ ((k + 1 : ℕ) : ℂ)) '' ↑(Finset.range n))
  have hI_mem : Complex.I ∈ U :=
    mem_barnesZetaDomain_of_im_ne_zero n (by simp) (by simp)
  have h0_mem : (0 : ℂ) ∈ U := by
    refine ⟨by simp, ?_⟩
    rintro ⟨k, _, hk⟩
    have hre := congrArg Complex.re hk
    simp only [Complex.natCast_re, Complex.zero_re] at hre
    have hk_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
    linarith
  have h_join_I : ∀ z ∈ U, JoinedIn U Complex.I z := fun z hz ↦ by
    let p : ℂ := if z.im < 0 then -Complex.I else Complex.I
    have hp_im : (p = Complex.I ∧ 0 ≤ z.im) ∨ (p = -Complex.I ∧ z.im < 0) := by
      by_cases hlt : z.im < 0
      · exact Or.inr ⟨ite_eq_left hlt, hlt⟩
      · exact Or.inl ⟨ite_eq_right hlt, not_lt.mp hlt⟩
    have hj1 : JoinedIn U Complex.I p := by
      rcases hp_im with ⟨hp_eq, _⟩ | ⟨hp_eq, _⟩
      · rw [hp_eq]
        exact JoinedIn.refl hI_mem
      · rw [hp_eq]
        refine JoinedIn.of_segment_subset fun w hw ↦ ?_
        rw [segment_eq_image] at hw
        rcases hw with ⟨θ, _, rfl⟩
        refine ⟨by simp, ?_⟩
        rintro ⟨k, _, hk⟩
        have hre := congrArg Complex.re hk
        simp only [Complex.natCast_re, Complex.add_re, Complex.real_smul, Complex.mul_re,
          Complex.ofReal_re, Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one,
          sub_self, Complex.neg_re, neg_zero] at hre
        have hk_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
        linarith
    have hj2 : JoinedIn U p z := by
      refine JoinedIn.of_segment_subset fun w hw ↦ ?_
      rw [segment_eq_image] at hw
      rcases hw with ⟨θ, hθ, rfl⟩
      rcases eq_or_lt_of_le hθ.2 with rfl | hθ1
      · simpa using hz
      · have h1θ : 0 < 1 - θ := sub_pos.mpr hθ1
        have hw_re : -1 < ((1 - θ) • p + θ • z).re := by
          have hp_re : p.re = 0 := by rcases hp_im with ⟨h, _⟩ | ⟨h, _⟩ <;> simp [h]
          simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
            Complex.ofReal_im, zero_mul, sub_zero, hp_re, mul_zero, zero_add]
          have hz_re : -1 < z.re := hz.1
          nlinarith [hθ.1, h1θ]
        have hw_im : ((1 - θ) • p + θ • z).im ≠ 0 := by
          simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
            Complex.ofReal_im, zero_mul, add_zero]
          rcases hp_im with ⟨hp_eq, hzim⟩ | ⟨hp_eq, hzim⟩
          · rw [hp_eq, Complex.I_im, mul_one]
            have hpos : 0 < 1 - θ + θ * z.im := by nlinarith [hθ.1, h1θ, hzim]
            exact hpos.ne'
          · rw [hp_eq, Complex.neg_im, Complex.I_im, mul_neg, mul_one]
            have hneg : -(1 - θ) + θ * z.im < 0 := by nlinarith [hθ.1, h1θ, hzim]
            exact hneg.ne
        exact mem_barnesZetaDomain_of_im_ne_zero n hw_re hw_im
    exact hj1.trans hj2
  have hpath : IsPathConnected U :=
    ⟨0, h0_mem, fun z hz ↦ (h_join_I 0 h0_mem).symm.trans (h_join_I z hz)⟩
  exact hpath.isConnected

/-- Complex analyticity of `barnesZeta n a` at $s = 0$ for every $n \in \mathbb{N}$ and $a > 0$. -/
theorem analyticAt_barnesZeta_zero (n : ℕ) {a : ℝ} (ha : 0 < a) :
    AnalyticAt ℂ (barnesZeta n a) 0 := by
  refine analyticOnNhd_barnesZeta n ha 0 ⟨by simp, ?_⟩
  rintro ⟨k, _, hk⟩
  have hre := congrArg Complex.re hk
  simp only [Complex.natCast_re, Complex.zero_re] at hre
  have hk_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
  linarith

/-! ### 3. Convergent Dirichlet series and `s = 0` / Hurwitz--Riemann zeta identities -/

/-- Negative-binomial power series on $[0, 1)$: for $n \ge 1$ and $x \in [0, 1)$,
$\sum_{k=0}^{\infty} \binom{k + n - 1}{n - 1} x^k = (1 - x)^{-n}$. -/
theorem hasSum_choose_barnes_of_mem_Ico {n : ℕ} (hn : 1 ≤ n) {x : ℝ} (hx : x ∈ Ico (0 : ℝ) 1) :
    HasSum (fun k : ℕ ↦ ((k + n - 1).choose (n - 1) : ℝ) * x ^ k) ((1 - x)⁻¹ ^ n) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hnorm : ‖x‖ < 1 := by
    rw [Real.norm_of_nonneg hx.1]
    exact hx.2
  have h := hasSum_choose_mul_geometric_of_norm_lt_one m hnorm
  rw [one_div, ← inv_pow] at h
  exact h.congr_fun fun k ↦ by simp

private lemma summable_norm_barnes_dirichlet {n : ℕ} (hn : 1 ≤ n) {a : ℝ} (ha : 0 < a)
    {s : ℂ} (hs : (n : ℝ) < s.re) :
    Summable fun k : ℕ ↦ ‖((k + n - 1).choose (n - 1) : ℂ)‖ * ((k : ℝ) + a) ^ (-s.re) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hs1 : 1 < s.re - (m : ℝ) := by push_cast at hs; linarith
  have hp_shift : Summable fun k : ℕ ↦ (1 : ℝ) / ((k + 1 : ℕ) : ℝ) ^ (s.re - (m : ℝ)) :=
    (summable_nat_add_iff (f := fun k : ℕ ↦ (1 : ℝ) / (k : ℝ) ^ (s.re - (m : ℝ))) 1).mpr
      (Real.summable_one_div_nat_rpow.mpr hs1)
  let C : ℝ := max (a ^ (-s.re)) (((1 + m : ℕ) : ℝ) ^ m * (min a 1) ^ (-s.re))
  refine Summable.of_nonneg_of_le
    (fun k ↦ mul_nonneg (norm_nonneg _) (Real.rpow_nonneg (by positivity) _))
    (fun k ↦ ?_) (hp_shift.mul_left C)
  rw [Complex.norm_natCast, Nat.add_sub_cancel, show k + (m + 1) - 1 = k + m by omega]
  rcases eq_or_ne k 0 with rfl | hk0
  · rw [zero_add, Nat.choose_self, Nat.cast_one, one_mul, Nat.cast_zero, zero_add,
      Real.one_rpow, div_one, mul_one]
    exact le_max_left _ _
  · have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk0
    have hch_nat : (k + m).choose m ≤ (1 + m) ^ m * (k + 1) ^ m := by
      calc
        (k + m).choose m ≤ (k + m) ^ m := Nat.choose_le_pow (k + m) m
        _ ≤ ((1 + m) * (k + 1)) ^ m := Nat.pow_le_pow_left (by nlinarith) m
        _ = (1 + m) ^ m * (k + 1) ^ m := Nat.mul_pow (1 + m) (k + 1) m
    have hch_real : ((k + m).choose m : ℝ) ≤ ((1 + m : ℕ) : ℝ) ^ m * ((k + 1 : ℕ) : ℝ) ^ m := by
      exact_mod_cast hch_nat
    let c₀ : ℝ := min a 1
    have hc₀_pos : 0 < c₀ := lt_min ha zero_lt_one
    have hc₀_mul : c₀ * ((k + 1 : ℕ) : ℝ) ≤ (k : ℝ) + a := by
      have hc1 : c₀ ≤ 1 := min_le_right a 1
      have hca : c₀ ≤ a := min_le_left a 1
      push_cast
      nlinarith
    have hs_pos : 0 < s.re := by
      have hm0 : (0 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
      linarith
    have hrpow_le : ((k : ℝ) + a) ^ (-s.re) ≤
        c₀ ^ (-s.re) * ((k + 1 : ℕ) : ℝ) ^ (-s.re) := by
      have hanti : ((k : ℝ) + a) ^ (-s.re) ≤ (c₀ * ((k + 1 : ℕ) : ℝ)) ^ (-s.re) := by
        rw [Real.rpow_neg (by positivity), Real.rpow_neg (by positivity)]
        exact inv_anti₀ (Real.rpow_pos_of_pos (by positivity) s.re)
          (Real.rpow_le_rpow (by positivity) hc₀_mul hs_pos.le)
      exact hanti.trans_eq (Real.mul_rpow hc₀_pos.le (Nat.cast_nonneg _))
    have hk_pos : 0 < ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
    calc
      ((k + m).choose m : ℝ) * ((k : ℝ) + a) ^ (-s.re)
        ≤ (((1 + m : ℕ) : ℝ) ^ m * ((k + 1 : ℕ) : ℝ) ^ m) *
            (c₀ ^ (-s.re) * ((k + 1 : ℕ) : ℝ) ^ (-s.re)) :=
          mul_le_mul hch_real hrpow_le (Real.rpow_nonneg (by positivity) _) (by positivity)
      _ = (((1 + m : ℕ) : ℝ) ^ m * c₀ ^ (-s.re)) *
            (((k + 1 : ℕ) : ℝ) ^ (m : ℝ) * ((k + 1 : ℕ) : ℝ) ^ (-s.re)) := by
          rw [Real.rpow_natCast]; ring
      _ = (((1 + m : ℕ) : ℝ) ^ m * c₀ ^ (-s.re)) *
            (1 / ((k + 1 : ℕ) : ℝ) ^ (s.re - (m : ℝ))) := by
          rw [← Real.rpow_add hk_pos, show (m : ℝ) + -s.re = -(s.re - (m : ℝ)) by ring,
            Real.rpow_neg hk_pos.le, one_div]
      _ ≤ C * (1 / ((k + 1 : ℕ) : ℝ) ^ (s.re - (m : ℝ))) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

/-- **Barnes Dirichlet series (`HasSum` form)**: for $n \ge 1$, $a > 0$, and $\mathrm{Re}(s) > n$,
$\sum_{k=0}^{\infty} \binom{k + n - 1}{n - 1} (k + a)^{-s} = \zeta_n(s, a)$. -/
theorem hasSum_barnesZeta {n : ℕ} (hn : 1 ≤ n) {a : ℝ} (ha : 0 < a) {s : ℂ}
    (hs : (n : ℝ) < s.re) :
    HasSum (fun k : ℕ ↦ ((k + n - 1).choose (n - 1) : ℂ) * (((k : ℝ) + a : ℝ) : ℂ) ^ (-s))
      (barnesZeta n a s) := by
  have hs_pos : 0 < s.re := lt_of_le_of_lt (Nat.cast_nonneg n) hs
  have hs_ne : s ≠ 0 := fun h ↦ by simp [h] at hs_pos
  let g : ℝ → ℂ := fun t ↦ (Real.exp (-t) : ℂ)
  let lam : ℕ → ℂ := fun k ↦ ((k + n - 1).choose (n - 1) : ℂ)
  let mu : ℕ → ℝ := fun k ↦ (k : ℝ) + a
  have hmu : ∀ k : ℕ, lam k = 0 ∨ 0 < mu k := fun k ↦ Or.inr (by dsimp [mu]; positivity)
  have hg_mellin : HasMellin g s (Complex.Gamma s) := by
    refine ⟨by simpa only [one_mul] using TauCeti.mellinConvergent_exp_neg_mul zero_lt_one hs_pos,
      ?_⟩
    rw [Complex.Gamma_eq_integral hs_pos, Complex.GammaIntegral, mellin]
    exact setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ mul_comm _ _
  have hsum_norm : Summable fun k : ℕ ↦ ‖lam k‖ * mu k ^ (-s.re) :=
    summable_norm_barnes_dirichlet hn ha hs
  have hF_pointwise : ∀ t ∈ Ioi (0 : ℝ),
      HasSum (fun k : ℕ ↦ lam k • g (mu k * t)) (barnesMellinKernel n a t) := fun t ht ↦ by
    have ht0 : 0 < t := ht
    have hexp_mem : Real.exp (-t) ∈ Ico (0 : ℝ) 1 :=
      ⟨(Real.exp_pos _).le, Real.exp_lt_one_iff.mpr (by linarith)⟩
    have hreal := (hasSum_choose_barnes_of_mem_Ico hn hexp_mem).mul_left (Real.exp (-a * t))
    have hcomplex := Complex.hasSum_ofReal.mpr hreal
    rw [barnesMellinKernel_apply, ite_eq_right (not_le.mpr ht0)]
    rw [inv_pow, ← div_eq_mul_inv] at hcomplex
    refine hcomplex.congr_fun fun k ↦ ?_
    dsimp only [lam, g, mu]
    rw [smul_eq_mul, ← Real.exp_nat_mul]
    have hreal_eq : Real.exp (-a * t) * (((k + n - 1).choose (n - 1) : ℝ) * Real.exp (k * -t)) =
        ((k + n - 1).choose (n - 1) : ℝ) * Real.exp (-(((k : ℝ) + a) * t)) := by
      rw [mul_left_comm, ← Real.exp_add]
      congr 2; ring
    rw [hreal_eq, Complex.ofReal_mul, Complex.ofReal_natCast]
  have hmellin_sum := MeasureTheory.hasSum_mellin_of_hasSum_smul_comp_mul hmu hg_mellin.1 hsum_norm
    hF_pointwise
  rw [hg_mellin.2] at hmellin_sum
  have hstrip : s ∈ Complex.HadamardThreeLines.verticalStrip
      (MeasureTheory.mellinLeftStripThreshold (-1)
        (fun j : Fin (n + 1) ↦ (j.1 : ℂ) - (n : ℂ))) (s.re + 1) := by
    rw [TauCeti.Complex.HadamardThreeLines.mem_verticalStrip_iff, mem_Ioo,
      MeasureTheory.mellinLeftStripThreshold_lt_iff]
    refine ⟨⟨by linarith, fun j ↦ ?_⟩, lt_add_one s.re⟩
    simp only [Complex.sub_re, Complex.natCast_re]
    have hj_nonneg : (0 : ℝ) ≤ (j.1 : ℝ) := Nat.cast_nonneg j.1
    linarith
  have hrem_bot : MeasureTheory.mellinSingularRemZero (barnesMellinKernel n a)
      (fun j : Fin (n + 1) ↦ (j.1 : ℂ) - (n : ℂ)) (fun _ ↦ 0)
      (fun j : Fin (n + 1) ↦ barnesTaylorCoeff n a j.1) =O[𝓝[>] 0] (· ^ (-(-1 : ℝ))) := by
    simpa only [neg_neg] using isBigO_mellinSingularRemZero_barnesMellinKernel n a
  have hmellin_eq := MeasureTheory.mellinMeromorphicLeft_eq_mellin
    (locallyIntegrableOn_barnesMellinKernel n a)
    (isBigO_barnesMellinKernel_atTop n ha (s.re + 1)) hrem_bot hstrip
  have hgamma_ne : Complex.Gamma s ≠ 0 := Complex.Gamma_ne_zero_of_re_pos hs_pos
  have hmul := hmellin_sum.mul_left (Complex.Gamma s)⁻¹
  rw [barnesZeta_eq_inv_Gamma_mul_mellinMeromorphicLeft n a hs_ne, hmellin_eq]
  refine hmul.congr_fun fun k ↦ ?_
  dsimp only [lam, mu]
  rw [smul_eq_mul]
  field_simp [hgamma_ne]

/-- **Barnes Dirichlet series (`tsum` form)**: for $n \ge 1$, $a > 0$, and $\mathrm{Re}(s) > n$,
$\zeta_n(s, a) = \sum_{k=0}^{\infty} \binom{k + n - 1}{n - 1} (k + a)^{-s}$. -/
theorem barnesZeta_eq_tsum {n : ℕ} (hn : 1 ≤ n) {a : ℝ} (ha : 0 < a) {s : ℂ}
    (hs : (n : ℝ) < s.re) :
    barnesZeta n a s =
      ∑' k : ℕ, ((k + n - 1).choose (n - 1) : ℂ) * (((k : ℝ) + a : ℝ) : ℂ) ^ (-s) :=
  (hasSum_barnesZeta hn ha hs).tsum_eq.symm

/-- Evaluation of `barnesZeta n a` at $s = 0$ in shifted form:
$\zeta_n(0, a) = B_n^{(n)}(n - a) / n!$. -/
theorem barnesZeta_zero_eq_sub (n : ℕ) (a : ℝ) :
    barnesZeta n a 0 =
      Polynomial.aeval ((n : ℂ) - (a : ℂ)) (Polynomial.higherOrderBernoulli n n) /
        (n.factorial : ℂ) := by
  simp [barnesZeta_apply, barnesTaylorCoeff_apply]

/-- Evaluation of `barnesZeta n a` at $s = 0$ via reflection symmetry:
$\zeta_n(0, a) = \frac{(-1)^n}{n!} B_n^{(n)}(a)$. -/
theorem barnesZeta_zero (n : ℕ) (a : ℝ) :
    barnesZeta n a 0 =
      (-1 : ℂ) ^ n / (n.factorial : ℂ) *
        Polynomial.aeval (a : ℂ) (Polynomial.higherOrderBernoulli n n) := by
  rw [barnesZeta_zero_eq_sub, Polynomial.aeval_higherOrderBernoulli_sub]
  ring

/-- Rational specialization of `barnesZeta n (q : ℝ) 0`: for every $n \in \mathbb{N}$ and
$q \in \mathbb{Q}$, $\zeta_n(0, q) = \frac{(-1)^n}{n!} B_n^{(n)}(q)$ in $\mathbb{Q} \hookrightarrow
\mathbb{C}$. -/
theorem barnesZeta_zero_rat (n : ℕ) (q : ℚ) :
    barnesZeta n (q : ℝ) 0 =
      algebraMap ℚ ℂ
        ((-1 : ℚ) ^ n / (n.factorial : ℚ) *
          Polynomial.aeval q (Polynomial.higherOrderBernoulli n n)) := by
  rw [barnesZeta_zero]
  have haeval : Polynomial.aeval ((q : ℝ) : ℂ) (Polynomial.higherOrderBernoulli n n) =
      algebraMap ℚ ℂ (Polynomial.aeval q (Polynomial.higherOrderBernoulli n n)) := by
    rw [Complex.ofReal_ratCast]
    change Polynomial.aeval (algebraMap ℚ ℂ q) (Polynomial.higherOrderBernoulli n n) = _
    rw [Polynomial.aeval_algebraMap_apply_eq_algebraMap_eval, Polynomial.coe_aeval_eq_eval]
  rw [haeval, map_mul, map_div₀, map_pow, map_neg, map_one, map_natCast]

private lemma choose_barnes_eq_eval_ascPochhammer {n : ℕ} (hn : 1 ≤ n) (k : ℕ) (a : ℝ) :
    ((k + n - 1).choose (n - 1) : ℂ) =
      ((n - 1).factorial : ℂ)⁻¹ *
        ((ascPochhammer ℂ (n - 1)).comp
          (Polynomial.X + Polynomial.C (1 - (a : ℂ)))).eval ((k : ℂ) + (a : ℂ)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [Nat.add_sub_cancel, show k + (m + 1) - 1 = k + m by omega,
    Nat.cast_choose_eq_ascPochhammer_div ℂ (k + m) m, div_eq_inv_mul]
  congr 1
  cases m with
  | zero => simp
  | succ m =>
    rw [Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
    have hk : k + (m + 1) - (m + 1 - 1) = k + 1 := by omega
    rw [hk]
    congr 1; push_cast; ring

/-- **Hurwitz zeta finite-sum decomposition of the Barnes zeta function**: for
$n \ge 1$, $a \in (0, 1]$, and every $s \in \{z \in \mathbb{C} : \mathrm{Re}(z) > -1\} \setminus
\{1, \dots, n\}$, `barnesZeta n a s` expands as a finite linear combination of shifted Hurwitz zeta
values `HurwitzZeta.hurwitzZeta a (s - l)`. -/
theorem barnesZeta_eq_sum_hurwitzZeta {n : ℕ} (hn : 1 ≤ n) {a : ℝ} (ha : a ∈ Ioc (0 : ℝ) 1)
    {s : ℂ}
    (hs : s ∈ {z : ℂ | -1 < z.re} \ ((fun k : ℕ ↦ ((k + 1 : ℕ) : ℂ)) '' ↑(Finset.range n))) :
    barnesZeta n a s =
      ((n - 1).factorial : ℂ)⁻¹ *
        ∑ l ∈ Finset.range n,
          ((ascPochhammer ℂ (n - 1)).comp
              (Polynomial.X + Polynomial.C (1 - (a : ℂ)))).coeff l *
            HurwitzZeta.hurwitzZeta (a : UnitAddCircle) (s - (l : ℂ)) := by
  let U : Set ℂ :=
    {z : ℂ | -1 < z.re} \ ((fun k : ℕ ↦ ((k + 1 : ℕ) : ℂ)) '' ↑(Finset.range n))
  let P : ℂ[X] :=
    (ascPochhammer ℂ (n - 1)).comp (Polynomial.X + Polynomial.C (1 - (a : ℂ)))
  let R : ℂ → ℂ := fun z ↦
    ((n - 1).factorial : ℂ)⁻¹ *
      ∑ l ∈ Finset.range n,
        P.coeff l * HurwitzZeta.hurwitzZeta (a : UnitAddCircle) (z - (l : ℂ))
  have hP_deg : P.natDegree < n := by
    have h1 : (Polynomial.X + Polynomial.C (1 - (a : ℂ))).natDegree = 1 :=
      Polynomial.natDegree_X_add_C _
    calc
      P.natDegree ≤ (ascPochhammer ℂ (n - 1)).natDegree * 1 :=
        Polynomial.natDegree_comp_le.trans (by rw [h1])
      _ = n - 1 := by rw [mul_one, ascPochhammer_natDegree]
      _ < n := by omega
  have hR_ana : AnalyticOnNhd ℂ R U := by
    have hopen_U : IsOpen U :=
      (isOpen_lt continuous_const Complex.continuous_re).sdiff
        (((Finset.finite_toSet (Finset.range n)).image _).isClosed)
    refine DifferentiableOn.analyticOnNhd (fun z hz ↦ ?_) hopen_U
    refine (DifferentiableAt.const_mul (DifferentiableAt.fun_sum fun l hl ↦ ?_) _
      ).differentiableWithinAt
    have hne1 : z - (l : ℂ) ≠ 1 := by
      intro hsub
      have hz_eq : z = ((l + 1 : ℕ) : ℂ) := by
        have h1 : z = (l : ℂ) + 1 := eq_add_of_sub_eq' hsub
        push_cast; exact h1
      exact hz.2 ⟨l, Finset.mem_coe.mpr hl, hz_eq.symm⟩
    exact ((HurwitzZeta.differentiableAt_hurwitzZeta (a : UnitAddCircle) hne1).comp z
      (differentiableAt_id.sub (differentiableAt_const _))).const_mul (P.coeff l)
  let z₀ : ℂ := ((n + 1 : ℕ) : ℂ)
  have hz₀_mem : z₀ ∈ U := by
    refine ⟨?_, ?_⟩
    · simp only [Set.mem_ofPred_eq, z₀, Complex.natCast_re]
      have hn0 : (0 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
      linarith
    · rintro ⟨k, hk, hkz⟩
      have hk_lt : k < n := Finset.mem_range.mp hk
      have hnat : k + 1 = n + 1 := Nat.cast_injective (R := ℂ) hkz
      omega
  have hev : barnesZeta n a =ᶠ[𝓝 z₀] R := by
    have hopen_gt : IsOpen {z : ℂ | (n : ℝ) < z.re} :=
      isOpen_lt continuous_const Complex.continuous_re
    have hz₀_gt : (n : ℝ) < z₀.re := by simp [z₀]
    filter_upwards [hopen_gt.mem_nhds hz₀_gt] with z hz
    have ha_Icc : a ∈ Icc (0 : ℝ) 1 := ⟨ha.1.le, ha.2⟩
    have hhurw : ∀ l ∈ Finset.range n,
        HasSum (fun k : ℕ ↦ P.coeff l * (((k : ℝ) + a : ℝ) : ℂ) ^ (l : ℂ) *
          (((k : ℝ) + a : ℝ) : ℂ) ^ (-z))
          (P.coeff l * HurwitzZeta.hurwitzZeta (a : UnitAddCircle) (z - (l : ℂ))) := by
      intro l hl
      have hl_lt : l < n := Finset.mem_range.mp hl
      have hl_re : 1 < (z - (l : ℂ)).re := by
        simp only [Complex.sub_re, Complex.natCast_re]
        have hln : (l : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hl_lt
        linarith
      have hh := (HurwitzZeta.hasSum_hurwitzZeta_of_one_lt_re ha_Icc hl_re).mul_left (P.coeff l)
      refine hh.congr_fun fun k ↦ ?_
      have hpos : 0 < (k : ℝ) + a := add_pos_of_nonneg_of_pos (Nat.cast_nonneg k) ha.1
      have hne : (((k : ℝ) + a : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hpos.ne'
      have hcast : ((k : ℂ) + (a : ℂ)) = (((k : ℝ) + a : ℝ) : ℂ) := by push_cast; rfl
      rw [hcast, one_div, ← Complex.cpow_neg, show -(z - (l : ℂ)) = (l : ℂ) + (-z) by ring,
        Complex.cpow_add _ _ hne, mul_assoc]
    have hfin_sum := (hasSum_sum fun l hl ↦ hhurw l hl).mul_left (((n - 1).factorial : ℂ)⁻¹)
    have hbarnes := hasSum_barnesZeta hn ha.1 hz
    refine hbarnes.unique (hfin_sum.congr_fun fun k ↦ ?_)
    have hcast : (((k : ℝ) + a : ℝ) : ℂ) = (k : ℂ) + (a : ℂ) := by push_cast; rfl
    have hpoly_val : P.eval ((k : ℂ) + (a : ℂ)) =
        ∑ l ∈ Finset.range n, P.coeff l * (((k : ℝ) + a : ℝ) : ℂ) ^ (l : ℂ) := by
      rw [Polynomial.eval_eq_sum_range' hP_deg]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [← hcast, Complex.cpow_natCast]
    rw [← Finset.sum_mul, ← mul_assoc, ← hpoly_val, ← choose_barnes_eq_eval_ascPochhammer hn k a]
  exact (analyticOnNhd_barnesZeta n ha.1).eqOn_of_preconnected_of_eventuallyEq hR_ana
    (isConnected_barnesZetaDomain n).isPreconnected hz₀_mem hev hs

/-- **Riemann zeta finite-sum decomposition for positive integer parameter $a = m$**: for
$n \ge 1$, $m \ge 1$, and $s \in \{z \in \mathbb{C} : \mathrm{Re}(z) > -1\} \setminus \{1, \dots,
n\}$ with $m \le n$, `barnesZeta n m s` expands as a finite linear combination of shifted Riemann
zeta values `riemannZeta (s - l)` (since the rising Pochhammer polynomial vanishes at
$r = 1, \dots, m - 1$). -/
theorem barnesZeta_nat_eq_sum_riemannZeta {n m : ℕ} (hn : 1 ≤ n) (hm1 : 1 ≤ m) (hmn : m ≤ n)
    {s : ℂ}
    (hs : s ∈ {z : ℂ | -1 < z.re} \ ((fun k : ℕ ↦ ((k + 1 : ℕ) : ℂ)) '' ↑(Finset.range n))) :
    barnesZeta n (m : ℝ) s =
      ((n - 1).factorial : ℂ)⁻¹ *
        ∑ l ∈ Finset.range n,
          ((ascPochhammer ℂ (n - 1)).comp
              (Polynomial.X + Polynomial.C (1 - (m : ℂ)))).coeff l *
            riemannZeta (s - (l : ℂ)) := by
  let U : Set ℂ :=
    {z : ℂ | -1 < z.re} \ ((fun k : ℕ ↦ ((k + 1 : ℕ) : ℂ)) '' ↑(Finset.range n))
  let P : ℂ[X] :=
    (ascPochhammer ℂ (n - 1)).comp (Polynomial.X + Polynomial.C (1 - (m : ℂ)))
  let R : ℂ → ℂ := fun z ↦
    ((n - 1).factorial : ℂ)⁻¹ *
      ∑ l ∈ Finset.range n, P.coeff l * riemannZeta (z - (l : ℂ))
  have hm_pos : 0 < (m : ℝ) := by exact_mod_cast hm1
  have hP_deg : P.natDegree < n := by
    have h1 : (Polynomial.X + Polynomial.C (1 - (m : ℂ))).natDegree = 1 :=
      Polynomial.natDegree_X_add_C _
    calc
      P.natDegree ≤ (ascPochhammer ℂ (n - 1)).natDegree * 1 :=
        Polynomial.natDegree_comp_le.trans (by rw [h1])
      _ = n - 1 := by rw [mul_one, ascPochhammer_natDegree]
      _ < n := by omega
  have hP_vanish : ∀ r < m - 1, P.eval ((r + 1 : ℕ) : ℂ) = 0 := by
    intro r hr
    dsimp only [P]
    rw [Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
    have harg : ((r + 1 : ℕ) : ℂ) + (1 - (m : ℂ)) = -(((m - 2 - r : ℕ) : ℂ)) := by
      push_cast
      have hnat : ((m - 2 - r : ℕ) : ℂ) = (m : ℂ) - 2 - (r : ℂ) := by
        have hle1 : 2 ≤ m := by omega
        have hle2 : r ≤ m - 2 := by omega
        rw [Nat.cast_sub hle2, Nat.cast_sub hle1, Nat.cast_ofNat]
      rw [hnat]; ring
    rw [harg]
    have hmem_factor : m - 2 - r < n - 1 := by omega
    have hprod_eval : ∀ d : ℕ, ∀ x : ℂ,
        (ascPochhammer ℂ d).eval x = ∏ i ∈ Finset.range d, (x + (i : ℂ)) := by
      intro d x
      induction d with
      | zero => simp
      | succ d ih =>
        rw [ascPochhammer_succ_right, Polynomial.eval_mul, Polynomial.eval_add,
          Polynomial.eval_X, Polynomial.eval_natCast, ih, Finset.prod_range_succ]
    rw [hprod_eval]
    refine Finset.prod_eq_zero (Finset.mem_range.mpr hmem_factor) ?_
    ring
  have hR_ana : AnalyticOnNhd ℂ R U := by
    have hopen_U : IsOpen U :=
      (isOpen_lt continuous_const Complex.continuous_re).sdiff
        (((Finset.finite_toSet (Finset.range n)).image _).isClosed)
    refine DifferentiableOn.analyticOnNhd (fun z hz ↦ ?_) hopen_U
    refine (DifferentiableAt.const_mul (DifferentiableAt.fun_sum fun l hl ↦ ?_) _
      ).differentiableWithinAt
    have hne1 : z - (l : ℂ) ≠ 1 := by
      intro hsub
      have hz_eq : z = ((l + 1 : ℕ) : ℂ) := by
        have h1 : z = (l : ℂ) + 1 := eq_add_of_sub_eq' hsub
        push_cast; exact h1
      exact hz.2 ⟨l, Finset.mem_coe.mpr hl, hz_eq.symm⟩
    exact ((differentiableAt_riemannZeta hne1).comp z
      (differentiableAt_id.sub (differentiableAt_const _))).const_mul (P.coeff l)
  let z₀ : ℂ := ((n + 1 : ℕ) : ℂ)
  have hz₀_mem : z₀ ∈ U := by
    refine ⟨?_, ?_⟩
    · simp only [Set.mem_ofPred_eq, z₀, Complex.natCast_re]
      have hn0 : (0 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
      linarith
    · rintro ⟨k, hk, hkz⟩
      have hk_lt : k < n := Finset.mem_range.mp hk
      have hnat : k + 1 = n + 1 := Nat.cast_injective (R := ℂ) hkz
      omega
  have hev : barnesZeta n (m : ℝ) =ᶠ[𝓝 z₀] R := by
    have hopen_gt : IsOpen {z : ℂ | (n : ℝ) < z.re} :=
      isOpen_lt continuous_const Complex.continuous_re
    have hz₀_gt : (n : ℝ) < z₀.re := by simp [z₀]
    filter_upwards [hopen_gt.mem_nhds hz₀_gt] with z hz
    have hzeta_sum : ∀ l ∈ Finset.range n,
        HasSum (fun r : ℕ ↦ P.coeff l * ((r + 1 : ℕ) : ℂ) ^ (l : ℂ) *
          ((r + 1 : ℕ) : ℂ) ^ (-z))
          (P.coeff l * riemannZeta (z - (l : ℂ))) := by
      intro l hl
      have hl_lt : l < n := Finset.mem_range.mp hl
      have hl_re : 1 < (z - (l : ℂ)).re := by
        simp only [Complex.sub_re, Complex.natCast_re]
        have hln : (l : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hl_lt
        linarith
      have h1 : HasSum (fun r : ℕ ↦ 1 / ((r + 1 : ℕ) : ℂ) ^ (z - (l : ℂ)))
          (riemannZeta (z - (l : ℂ))) := by
        have hs0 : ((0 : ℂ) ^ (z - (l : ℂ)))⁻¹ = 0 := by
          rw [Complex.zero_cpow (Complex.ne_zero_of_one_lt_re hl_re), inv_zero]
        have hfull : HasSum (fun r : ℕ ↦ 1 / (r : ℂ) ^ (z - (l : ℂ)))
            (riemannZeta (z - (l : ℂ))) := by
          rw [zeta_eq_tsum_one_div_nat_cpow hl_re]
          exact (Complex.summable_one_div_nat_cpow.mpr hl_re).hasSum
        rw [← hasSum_nat_add_iff' 1] at hfull
        simpa [Finset.sum_range_one, one_div, hs0] using hfull
      refine (h1.mul_left (P.coeff l)).congr_fun fun r ↦ ?_
      have hne : ((r + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero r)
      rw [one_div, ← Complex.cpow_neg, show -(z - (l : ℂ)) = (l : ℂ) + (-z) by ring,
        Complex.cpow_add _ _ hne, mul_assoc]
    have htot := (hasSum_sum fun l hl ↦ hzeta_sum l hl).mul_left (((n - 1).factorial : ℂ)⁻¹)
    have htot_eval : HasSum (fun r : ℕ ↦
        ((n - 1).factorial : ℂ)⁻¹ * P.eval ((r + 1 : ℕ) : ℂ) * ((r + 1 : ℕ) : ℂ) ^ (-z))
        (R z) := by
      refine htot.congr_fun fun r ↦ ?_
      rw [Polynomial.eval_eq_sum_range' hP_deg, mul_assoc, Finset.sum_mul]
      congr 1
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [Complex.cpow_natCast]
    have hshift := (hasSum_nat_add_iff' (m - 1)).mpr htot_eval
    have hinit_zero : (∑ r ∈ Finset.range (m - 1),
        ((n - 1).factorial : ℂ)⁻¹ * P.eval ((r + 1 : ℕ) : ℂ) * ((r + 1 : ℕ) : ℂ) ^ (-z)) = 0 := by
      refine Finset.sum_eq_zero fun r hr ↦ ?_
      rw [hP_vanish r (Finset.mem_range.mp hr), mul_zero, zero_mul]
    rw [hinit_zero, sub_zero] at hshift
    have hbarnes := hasSum_barnesZeta hn hm_pos hz
    refine hbarnes.unique (hshift.congr_fun fun k ↦ ?_)
    have hkm : (k + (m - 1) + 1 : ℕ) = k + m := by omega
    have hcast : (((k : ℝ) + (m : ℝ) : ℝ) : ℂ) = ((k + m : ℕ) : ℂ) := by push_cast; ring
    have hcast' : ((k : ℂ) + ((m : ℝ) : ℂ)) = ((k + m : ℕ) : ℂ) := by push_cast; ring
    rw [hkm, hcast, choose_barnes_eq_eval_ascPochhammer hn k (m : ℝ), hcast']
    dsimp only [P]
    rw [Complex.ofReal_natCast]
  exact (analyticOnNhd_barnesZeta n hm_pos).eqOn_of_preconnected_of_eventuallyEq hR_ana
    (isConnected_barnesZetaDomain n).isPreconnected hz₀_mem hev hs

/-! ### 4. Round even-sphere Dirac spectral zeta function and benchmark anomalies -/

/-- Spinor eigenvalue multiplicity $d_k(S^n) = 2 \cdot 2^{\lfloor n/2 \rfloor}
\binom{k + n - 1}{n - 1}$ of the squared Dirac operator eigenvalue $(k + n / 2)^2$ on the round
unit sphere $S^n$. -/
def diracEigenMultEvenSphere (n k : ℕ) : ℕ :=
  2 * 2 ^ (n / 2) * (k + n - 1).choose (n - 1)

/-- Function-level definitional formula for `diracEigenMultEvenSphere`. -/
theorem diracEigenMultEvenSphere_def (n : ℕ) :
    diracEigenMultEvenSphere n = fun k ↦ 2 * 2 ^ (n / 2) * (k + n - 1).choose (n - 1) :=
  rfl

/-- Pointwise evaluation of `diracEigenMultEvenSphere`. -/
@[simp, grind =]
theorem diracEigenMultEvenSphere_apply (n k : ℕ) :
    diracEigenMultEvenSphere n k = 2 * 2 ^ (n / 2) * (k + n - 1).choose (n - 1) :=
  rfl

/-- Spectral zeta function $\zeta_{D^2}(s) = \sum_{k=0}^{\infty} d_k \bigl((k + n/2)^2\bigr)^{-s}$
of the squared Dirac operator on the round even sphere $S^n$, defined via `barnesZeta` by
`2 * 2 ^ (n / 2) * barnesZeta n (n / 2) (2 * s)`. -/
noncomputable def diracZetaEvenSphere (n : ℕ) (s : ℂ) : ℂ :=
  (2 * 2 ^ (n / 2) : ℂ) * barnesZeta n ((n : ℝ) / 2) (2 * s)

/-- Function-level definitional formula for `diracZetaEvenSphere`. -/
theorem diracZetaEvenSphere_def (n : ℕ) :
    diracZetaEvenSphere n = fun s ↦
      (2 * 2 ^ (n / 2) : ℂ) * barnesZeta n ((n : ℝ) / 2) (2 * s) :=
  rfl

/-- Pointwise evaluation of `diracZetaEvenSphere`. -/
@[simp, grind =]
theorem diracZetaEvenSphere_apply (n : ℕ) (s : ℂ) :
    diracZetaEvenSphere n s =
      (2 * 2 ^ (n / 2) : ℂ) * barnesZeta n ((n : ℝ) / 2) (2 * s) :=
  rfl

/-- Complex analyticity of `diracZetaEvenSphere n` on the punctured half-plane
$\{s \in \mathbb{C} : \mathrm{Re}(s) > -1/2\} \setminus \{1/2, 1, \dots, n/2\}$ for $n \ge 1$. -/
theorem analyticOnNhd_diracZetaEvenSphere {n : ℕ} (hn : 1 ≤ n) :
    AnalyticOnNhd ℂ (diracZetaEvenSphere n)
      ({s : ℂ | -1 / 2 < s.re} \
        ((fun k : ℕ ↦ ((k + 1 : ℕ) : ℂ) / 2) '' ↑(Finset.range n))) := by
  intro s hs
  have ha : 0 < (n : ℝ) / 2 := by
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    linarith
  have h2s_mem : 2 * s ∈ {z : ℂ | -1 < z.re} \
      ((fun k : ℕ ↦ ((k + 1 : ℕ) : ℂ)) '' ↑(Finset.range n)) := by
    refine ⟨?_, ?_⟩
    · have hs_re : -1 / 2 < s.re := hs.1
      have hre2 : (2 * s).re = 2 * s.re := by simp
      rw [Set.mem_ofPred_eq, hre2]
      linarith
    · rintro ⟨k, hk, h2s_eq⟩
      apply hs.2
      refine ⟨k, hk, ?_⟩
      dsimp only at h2s_eq ⊢
      linear_combination h2s_eq / 2
  have hbarnes := analyticOnNhd_barnesZeta n ha (2 * s) h2s_mem
  rw [diracZetaEvenSphere_def]
  exact analyticAt_const.mul (hbarnes.comp (analyticAt_const.mul analyticAt_id))

/-- Complex analyticity of `diracZetaEvenSphere n` at $s = 0$ for every $n \ge 1$. -/
theorem analyticAt_diracZetaEvenSphere_zero {n : ℕ} (hn : 1 ≤ n) :
    AnalyticAt ℂ (diracZetaEvenSphere n) 0 := by
  refine analyticOnNhd_diracZetaEvenSphere hn 0 ⟨by norm_num, ?_⟩
  rintro ⟨k, _, hk⟩
  have hre := congrArg Complex.re hk
  simp only [Complex.div_ofNat_re, Complex.natCast_re, Complex.zero_re] at hre
  have hk_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
  linarith

/-- **Round even-sphere Dirac spectral Dirichlet series (`HasSum` form)**: for $n \ge 1$ and
$\mathrm{Re}(s) > n / 2$,
$\sum_{k=0}^{\infty} d_k(S^n) \bigl((k + n / 2)^2\bigr)^{-s} = \zeta_{D^2}(s)$. -/
theorem hasSum_diracZetaEvenSphere {n : ℕ} (hn : 1 ≤ n) {s : ℂ} (hs : (n : ℝ) / 2 < s.re) :
    HasSum
      (fun k : ℕ ↦
        (diracEigenMultEvenSphere n k : ℂ) * ((((k : ℝ) + (n : ℝ) / 2) ^ 2 : ℝ) : ℂ) ^ (-s))
      (diracZetaEvenSphere n s) := by
  have ha : 0 < (n : ℝ) / 2 := by
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    linarith
  have h2s : (n : ℝ) < (2 * s).re := by
    have hre2 : (2 * s).re = 2 * s.re := by simp
    rw [hre2]
    linarith
  have hbarnes := (hasSum_barnesZeta hn ha h2s).mul_left (2 * 2 ^ (n / 2) : ℂ)
  rw [← diracZetaEvenSphere_apply] at hbarnes
  refine hbarnes.congr_fun fun k ↦ ?_
  let x : ℝ := (k : ℝ) + (n : ℝ) / 2
  have hx_pos : 0 < x := by dsimp [x]; positivity
  have hsq : (((x ^ 2 : ℝ) : ℂ) ^ (-s)) = (x : ℂ) ^ (-(2 * s)) := by
    rw [show (x ^ 2 : ℝ) = x ^ (2 : ℕ) by rfl, Complex.ofReal_pow,
      ← Complex.cpow_nat_mul' (x := (x : ℂ)) (n := 2)
        (by rw [Complex.arg_ofReal_of_nonneg hx_pos.le]; simp [Real.pi_pos])
        (by rw [Complex.arg_ofReal_of_nonneg hx_pos.le]; simp [Real.pi_pos.le]) (-s),
      mul_neg, Nat.cast_ofNat]
  rw [diracEigenMultEvenSphere_apply, Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow,
    Nat.cast_ofNat]
  change (2 * 2 ^ (n / 2) : ℂ) * ((k + n - 1).choose (n - 1) : ℂ) * (((x ^ 2 : ℝ) : ℂ) ^ (-s)) =
    (2 * 2 ^ (n / 2) : ℂ) * (((k + n - 1).choose (n - 1) : ℂ) * (x : ℂ) ^ (-(2 * s)))
  rw [hsq, mul_assoc]

/-- **Round even-sphere Dirac spectral Dirichlet series (`tsum` form)**: for $n \ge 1$ and
$\mathrm{Re}(s) > n / 2$,
$\zeta_{D^2}(s) = \sum_{k=0}^{\infty} d_k(S^n) \bigl((k + n / 2)^2\bigr)^{-s}$. -/
theorem diracZetaEvenSphere_eq_tsum {n : ℕ} (hn : 1 ≤ n) {s : ℂ} (hs : (n : ℝ) / 2 < s.re) :
    diracZetaEvenSphere n s =
      ∑' k : ℕ,
        (diracEigenMultEvenSphere n k : ℂ) * ((((k : ℝ) + (n : ℝ) / 2) ^ 2 : ℝ) : ℂ) ^ (-s) :=
  (hasSum_diracZetaEvenSphere hn hs).tsum_eq.symm

/-- **Exact conformal anomaly formula on round even spheres $S^n$**: for every even natural number
$n$, `diracZetaEvenSphere n 0` equals the rational number
$2^{n/2} \cdot \frac{2}{n!} B_n^{(n)}(n/2)$ embedded in $\mathbb{C}$. -/
theorem diracZetaEvenSphere_zero_even {n : ℕ} (heven : Even n) :
    diracZetaEvenSphere n 0 =
      algebraMap ℚ ℂ
        ((2 : ℚ) ^ (n / 2) *
          ((2 : ℚ) / (n.factorial : ℚ) *
            Polynomial.aeval ((n : ℚ) / 2) (Polynomial.higherOrderBernoulli n n))) := by
  have hcast : ((n : ℝ) / 2 : ℝ) = (((n : ℚ) / 2 : ℚ) : ℝ) := by push_cast; rfl
  have hsign : (-1 : ℚ) ^ n = 1 := heven.neg_one_pow
  rw [diracZetaEvenSphere_apply, mul_zero, hcast, barnesZeta_zero_rat, hsign]
  simp only [map_mul, map_pow, map_ofNat, map_div₀, map_one, map_natCast]
  ring

/-! ### 5. Explicit rational evaluations on $S^2, S^4, S^6, S^8, S^{10}, S^{12}, S^{14}$ -/

private lemma bernoulli_four_val : _root_.bernoulli 4 = -1 / 30 := by
  have h := sum_bernoulli 5
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, _root_.bernoulli_zero,
    _root_.bernoulli_one, _root_.bernoulli_two,
    _root_.bernoulli_eq_zero_of_odd (⟨1, rfl⟩ : Odd 3) (by decide)] at h
  norm_num [Nat.choose] at h; linarith

private lemma bernoulli_six_val : _root_.bernoulli 6 = 1 / 42 := by
  have h := sum_bernoulli 7
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, _root_.bernoulli_zero,
    _root_.bernoulli_one, _root_.bernoulli_two, bernoulli_four_val,
    _root_.bernoulli_eq_zero_of_odd (⟨1, rfl⟩ : Odd 3) (by decide),
    _root_.bernoulli_eq_zero_of_odd (⟨2, rfl⟩ : Odd 5) (by decide)] at h
  norm_num [Nat.choose] at h; linarith

private lemma bernoulli_eight_val : _root_.bernoulli 8 = -1 / 30 := by
  have h := sum_bernoulli 9
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, _root_.bernoulli_zero,
    _root_.bernoulli_one, _root_.bernoulli_two, bernoulli_four_val, bernoulli_six_val,
    _root_.bernoulli_eq_zero_of_odd (⟨1, rfl⟩ : Odd 3) (by decide),
    _root_.bernoulli_eq_zero_of_odd (⟨2, rfl⟩ : Odd 5) (by decide),
    _root_.bernoulli_eq_zero_of_odd (⟨3, rfl⟩ : Odd 7) (by decide)] at h
  norm_num [Nat.choose] at h; linarith

private lemma bernoulli_ten_val : _root_.bernoulli 10 = 5 / 66 := by
  have h := sum_bernoulli 11
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, _root_.bernoulli_zero,
    _root_.bernoulli_one, _root_.bernoulli_two, bernoulli_four_val, bernoulli_six_val,
    bernoulli_eight_val, _root_.bernoulli_eq_zero_of_odd (⟨1, rfl⟩ : Odd 3) (by decide),
    _root_.bernoulli_eq_zero_of_odd (⟨2, rfl⟩ : Odd 5) (by decide),
    _root_.bernoulli_eq_zero_of_odd (⟨3, rfl⟩ : Odd 7) (by decide),
    _root_.bernoulli_eq_zero_of_odd (⟨4, rfl⟩ : Odd 9) (by decide)] at h
  norm_num [Nat.choose] at h; linarith

private lemma bernoulli_twelve_val : _root_.bernoulli 12 = -691 / 2730 := by
  have h := sum_bernoulli 13
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, _root_.bernoulli_zero,
    _root_.bernoulli_one, _root_.bernoulli_two, bernoulli_four_val, bernoulli_six_val,
    bernoulli_eight_val, bernoulli_ten_val,
    _root_.bernoulli_eq_zero_of_odd (⟨1, rfl⟩ : Odd 3) (by decide),
    _root_.bernoulli_eq_zero_of_odd (⟨2, rfl⟩ : Odd 5) (by decide),
    _root_.bernoulli_eq_zero_of_odd (⟨3, rfl⟩ : Odd 7) (by decide),
    _root_.bernoulli_eq_zero_of_odd (⟨4, rfl⟩ : Odd 9) (by decide),
    _root_.bernoulli_eq_zero_of_odd (⟨5, rfl⟩ : Odd 11) (by decide)] at h
  norm_num [Nat.choose] at h; linarith

private lemma bernoulli_fourteen_val : _root_.bernoulli 14 = 7 / 6 := by
  have h := sum_bernoulli 15
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, _root_.bernoulli_zero,
    _root_.bernoulli_one, _root_.bernoulli_two, bernoulli_four_val, bernoulli_six_val,
    bernoulli_eight_val, bernoulli_ten_val, bernoulli_twelve_val,
    _root_.bernoulli_eq_zero_of_odd (⟨1, rfl⟩ : Odd 3) (by decide),
    _root_.bernoulli_eq_zero_of_odd (⟨2, rfl⟩ : Odd 5) (by decide),
    _root_.bernoulli_eq_zero_of_odd (⟨3, rfl⟩ : Odd 7) (by decide),
    _root_.bernoulli_eq_zero_of_odd (⟨4, rfl⟩ : Odd 9) (by decide),
    _root_.bernoulli_eq_zero_of_odd (⟨5, rfl⟩ : Odd 11) (by decide),
    _root_.bernoulli_eq_zero_of_odd (⟨6, rfl⟩ : Odd 13) (by decide)] at h
  norm_num [Nat.choose] at h; linarith

/-- Concrete evaluation of the round 2-sphere Dirac spectral zeta function at $s = 0$ via
`Polynomial.eval_higherOrderBernoulli` and `_root_.higherOrderBernoulli_two_two`:
$\zeta_{D^2(S^2)}(0) = -1 / 3$. -/
theorem diracZetaEvenSphere_two_zero : diracZetaEvenSphere 2 0 = -1 / 3 := by
  have hval : Polynomial.aeval ((2 : ℚ) / 2) (Polynomial.higherOrderBernoulli 2 2) = -1 / 6 := by
    rw [Polynomial.coe_aeval_eq_eval, Polynomial.eval_higherOrderBernoulli,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    norm_num [_root_.higherOrderBernoulli_zero_right, _root_.higherOrderBernoulli_one_right,
      _root_.higherOrderBernoulli_two_two, Nat.choose]
  rw [diracZetaEvenSphere_zero_even (⟨1, rfl⟩ : Even 2),
    show ((2 : ℕ) : ℚ) / 2 = (2 : ℚ) / 2 by norm_num, hval]
  norm_num [Nat.factorial]

private lemma diracZetaEvenSphere_two_mul_zero_eq_centralProd {m : ℕ} (hm : 1 ≤ m) :
    diracZetaEvenSphere (2 * m) 0 =
      -(2 * 2 ^ m : ℂ) * (((2 * m - 1).factorial : ℂ)⁻¹ *
        ∑ j ∈ Finset.range m,
          algebraMap ℚ ℂ
            ((Polynomial.X * ∏ l ∈ Finset.Ico 1 m,
              (Polynomial.X ^ 2 - Polynomial.C ((l : ℚ) ^ 2))).coeff (2 * j + 1) *
              (_root_.bernoulli (2 * j + 2) / ((2 * j + 2 : ℕ) : ℚ)))) := by
  let Q : ℚ[X] := Polynomial.X * ∏ l ∈ Finset.Ico 1 m,
    (Polynomial.X ^ 2 - Polynomial.C ((l : ℚ) ^ 2))
  let A : ℚ[X] := (ascPochhammer ℚ (2 * m - 1)).comp
    (Polynomial.X + Polynomial.C (1 - (m : ℚ)))
  have hQA : A = Q := by
    apply Polynomial.funext; intro x
    have hasc_eval : ∀ d : ℕ, ∀ y : ℚ,
        (ascPochhammer ℚ d).eval y = ∏ i ∈ Finset.range d, (y + (i : ℚ)) := fun d y ↦ by
      induction d with
      | zero => simp
      | succ d ih =>
        rw [ascPochhammer_succ_right, Polynomial.eval_mul, Polynomial.eval_add,
          Polynomial.eval_X, Polynomial.eval_natCast, ih, Finset.prod_range_succ]
    dsimp only [A, Q]
    rw [Polynomial.eval_comp, hasc_eval, Polynomial.eval_mul, Polynomial.eval_X,
      Polynomial.eval_prod]
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hm; clear hm
    induction d with
    | zero => simp
    | succ d ih =>
      have htop : 2 * (d + 1 + 1) - 1 = (2 * (d + 1) - 1) + 2 := by omega
      rw [htop, Finset.prod_range_succ, Finset.prod_range_succ]
      have hshift_prod :
          (∏ i ∈ Finset.range (2 * (d + 1) - 1),
            (Polynomial.eval x (Polynomial.X + Polynomial.C (1 - ((d + 1 + 1 : ℕ) : ℚ))) +
              (i : ℚ))) *
            (Polynomial.eval x (Polynomial.X + Polynomial.C (1 - ((d + 1 + 1 : ℕ) : ℚ))) +
              ((2 * (d + 1) - 1 : ℕ) : ℚ)) *
            (Polynomial.eval x (Polynomial.X + Polynomial.C (1 - ((d + 1 + 1 : ℕ) : ℚ))) +
              ((2 * (d + 1) - 1 + 1 : ℕ) : ℚ)) =
          (∏ i ∈ Finset.range (2 * (d + 1) - 1),
            (Polynomial.eval x (Polynomial.X + Polynomial.C (1 - ((d + 1 : ℕ) : ℚ))) + (i : ℚ))) *
            (x ^ 2 - ((d + 1 : ℕ) : ℚ) ^ 2) := by
        have hlen : 2 * (d + 1) - 1 = 2 * d + 1 := by omega
        rw [hlen, Finset.prod_range_succ', Finset.prod_range_succ]
        have hmid : (∏ k ∈ Finset.range (2 * d),
            (Polynomial.eval x (Polynomial.X + Polynomial.C (1 - ((d + 1 + 1 : ℕ) : ℚ))) +
              ((k + 1 : ℕ) : ℚ))) =
            ∏ k ∈ Finset.range (2 * d),
              (Polynomial.eval x (Polynomial.X + Polynomial.C (1 - ((d + 1 : ℕ) : ℚ))) +
                (k : ℚ)) := Finset.prod_congr rfl fun k _ ↦ by
          simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]; push_cast; ring
        rw [hmid]
        simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
        push_cast; ring
      rw [hshift_prod, ih, Finset.prod_Ico_succ_top (by omega : 1 ≤ d + 1)]
      simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C]
      ring
  have hQ_even_zero : ∀ r : ℕ, Even r → Q.coeff r = 0 := by
    have hcomp_neg_X : ∀ P₀ : ℚ[X], ∀ r : ℕ,
        (P₀.comp (-Polynomial.X)).coeff r = (-1 : ℚ) ^ r * P₀.coeff r := fun P₀ ↦
      Polynomial.induction_on' P₀
        (fun p q hp hq r ↦ by
          rw [Polynomial.add_comp, Polynomial.coeff_add, Polynomial.coeff_add, hp r, hq r, mul_add])
        (fun k c r ↦ by
          have hmon : (Polynomial.monomial k c).comp (-Polynomial.X) =
              Polynomial.monomial k (c * (-1 : ℚ) ^ k) := by
            rw [Polynomial.monomial_comp, ← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.C_mul,
              Polynomial.C_pow, Polynomial.C_neg, Polynomial.C_1, mul_assoc, neg_pow]
          rw [hmon, Polynomial.coeff_monomial, Polynomial.coeff_monomial,
            Finsupp.single_apply, Finsupp.single_apply]
          split_ifs with hkr <;> [subst hkr; skip] <;> ring)
    have hneg : Q.comp (-Polynomial.X) = -Q := by
      dsimp only [Q]
      rw [Polynomial.mul_comp, Polynomial.X_comp, Polynomial.prod_comp]
      have hprod : (∏ x ∈ Finset.Ico 1 m,
          (Polynomial.X ^ 2 - Polynomial.C ((x : ℚ) ^ 2)).comp (-Polynomial.X)) =
          ∏ x ∈ Finset.Ico 1 m, (Polynomial.X ^ 2 - Polynomial.C ((x : ℚ) ^ 2)) :=
        Finset.prod_congr rfl fun x _ ↦ by
          rw [Polynomial.sub_comp, Polynomial.pow_comp, Polynomial.X_comp, Polynomial.C_comp,
            neg_sq]
      rw [hprod, neg_mul]
    intro r hr
    have hc := congrArg (fun p : ℚ[X] ↦ p.coeff r) hneg
    rw [hcomp_neg_X Q r, hr.neg_one_pow, one_mul, Polynomial.coeff_neg] at hc; linarith
  have h0_mem : (0 : ℂ) ∈ {z : ℂ | -1 < z.re} \
      ((fun k : ℕ ↦ ((k + 1 : ℕ) : ℂ)) '' ↑(Finset.range (2 * m))) := by
    refine ⟨by simp, ?_⟩; rintro ⟨k, _, hk⟩
    have hre := congrArg Complex.re hk
    simp only [Complex.natCast_re, Complex.zero_re] at hre
    have hk_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
    linarith
  have hbarnes := barnesZeta_nat_eq_sum_riemannZeta (n := 2 * m) (m := m) (by omega) hm
    (by omega) h0_mem
  have hcoeff_map : ∀ l : ℕ,
      ((ascPochhammer ℂ (2 * m - 1)).comp
        (Polynomial.X + Polynomial.C (1 - (m : ℂ)))).coeff l =
      algebraMap ℚ ℂ (Q.coeff l) := fun l ↦ by
    have hmapA : A.map (algebraMap ℚ ℂ) =
        (ascPochhammer ℂ (2 * m - 1)).comp (Polynomial.X + Polynomial.C (1 - (m : ℂ))) := by
      dsimp only [A]
      rw [Polynomial.map_comp, ascPochhammer_map, Polynomial.map_add, Polynomial.map_X,
        Polynomial.map_C]
      have hc : algebraMap ℚ ℂ (1 - (m : ℚ)) = 1 - (m : ℂ) := by
        rw [map_sub, map_one, map_natCast]
      rw [hc]
    rw [← hQA, ← Polynomial.coeff_map, hmapA]
  have hsum_pair : ∀ k : ℕ,
      (∑ l ∈ Finset.range (2 * k),
        algebraMap ℚ ℂ (Q.coeff l) * riemannZeta (0 - (l : ℂ))) =
      -∑ j ∈ Finset.range k,
        algebraMap ℚ ℂ
          (Q.coeff (2 * j + 1) * (_root_.bernoulli (2 * j + 2) / ((2 * j + 2 : ℕ) : ℚ))) := by
    intro k; induction k with
    | zero => simp
    | succ k ih =>
      rw [show 2 * (k + 1) = 2 * k + 1 + 1 by omega, Finset.sum_range_succ,
        Finset.sum_range_succ, ih, Finset.sum_range_succ,
        hQ_even_zero (2 * k) (even_two_mul k), map_zero, zero_mul, add_zero]
      have hzeta : riemannZeta (0 - ((2 * k + 1 : ℕ) : ℂ)) =
          -algebraMap ℚ ℂ (_root_.bernoulli (2 * k + 2) / ((2 * k + 2 : ℕ) : ℚ)) := by
        have hodd : Odd (2 * k + 1) := ⟨k, rfl⟩
        rw [zero_sub, riemannZeta_neg_nat_eq_bernoulli (2 * k + 1), hodd.neg_one_pow,
          show (2 * k + 1 + 1 : ℕ) = 2 * k + 2 by omega, map_div₀, map_natCast]
        have hcast_b : algebraMap ℚ ℂ (_root_.bernoulli (2 * k + 2)) =
            (_root_.bernoulli (2 * k + 2) : ℂ) := rfl
        rw [hcast_b]
        push_cast; ring
      rw [hzeta, map_mul]; ring
  rw [diracZetaEvenSphere_apply, Nat.mul_div_right m zero_lt_two, mul_zero,
    show ((2 * m : ℕ) : ℝ) / 2 = (m : ℝ) by push_cast; ring, hbarnes]
  simp_rw [hcoeff_map]; rw [hsum_pair m]; ring

/-- Cappelli--D'Appollonio benchmark conformal anomaly on $S^4$:
$\zeta_{D^2(S^4)}(0) = 11 / 90$. -/
theorem diracZetaEvenSphere_four_zero : diracZetaEvenSphere 4 0 = 11 / 90 := by
  rw [show (4 : ℕ) = 2 * 2 from rfl, diracZetaEvenSphere_two_mul_zero_eq_centralProd (by decide)]
  have hpoly : (Polynomial.X * ∏ l ∈ Finset.Ico (1 : ℕ) 2,
      (Polynomial.X ^ 2 - Polynomial.C ((l : ℚ) ^ 2))) =
      Polynomial.X ^ 3 - Polynomial.C 1 * Polynomial.X := by
    rw [show Finset.Ico (1 : ℕ) 2 = {1} by decide, Finset.prod_singleton]
    apply Polynomial.funext; intro x; simp; ring
  rw [hpoly]; simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  norm_num [Nat.factorial, _root_.bernoulli_two, bernoulli_four_val, Polynomial.coeff_sub,
    Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_C_mul]

/-- Cappelli--D'Appollonio benchmark conformal anomaly on $S^6$:
$\zeta_{D^2(S^6)}(0) = -191 / 3780$. -/
theorem diracZetaEvenSphere_six_zero : diracZetaEvenSphere 6 0 = -191 / 3780 := by
  rw [show (6 : ℕ) = 2 * 3 from rfl, diracZetaEvenSphere_two_mul_zero_eq_centralProd (by decide)]
  have hpoly : (Polynomial.X * ∏ l ∈ Finset.Ico (1 : ℕ) 3,
      (Polynomial.X ^ 2 - Polynomial.C ((l : ℚ) ^ 2))) =
      Polynomial.X ^ 5 - Polynomial.C 5 * Polynomial.X ^ 3 + Polynomial.C 4 * Polynomial.X := by
    rw [show Finset.Ico (1 : ℕ) 3 = {1, 2} by decide, Finset.prod_insert (by decide),
      Finset.prod_singleton]
    apply Polynomial.funext; intro x; simp; ring
  rw [hpoly]; simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  norm_num [Nat.factorial, _root_.bernoulli_two, bernoulli_four_val, bernoulli_six_val,
    Polynomial.coeff_sub, Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_X,
    Polynomial.coeff_C_mul]

/-- Cappelli--D'Appollonio benchmark conformal anomaly on $S^8$:
$\zeta_{D^2(S^8)}(0) = 2497 / 113400$. -/
theorem diracZetaEvenSphere_eight_zero : diracZetaEvenSphere 8 0 = 2497 / 113400 := by
  rw [show (8 : ℕ) = 2 * 4 from rfl, diracZetaEvenSphere_two_mul_zero_eq_centralProd (by decide)]
  have hpoly : (Polynomial.X * ∏ l ∈ Finset.Ico (1 : ℕ) 4,
      (Polynomial.X ^ 2 - Polynomial.C ((l : ℚ) ^ 2))) =
      Polynomial.X ^ 7 - Polynomial.C 14 * Polynomial.X ^ 5 +
        Polynomial.C 49 * Polynomial.X ^ 3 - Polynomial.C 36 * Polynomial.X := by
    rw [show Finset.Ico (1 : ℕ) 4 = {1, 2, 3} by decide, Finset.prod_insert (by decide),
      Finset.prod_insert (by decide), Finset.prod_singleton]
    apply Polynomial.funext; intro x; simp; ring
  rw [hpoly]; simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  norm_num [Nat.factorial, _root_.bernoulli_two, bernoulli_four_val, bernoulli_six_val,
    bernoulli_eight_val, Polynomial.coeff_sub, Polynomial.coeff_add, Polynomial.coeff_X_pow,
    Polynomial.coeff_X, Polynomial.coeff_C_mul]

/-- Cappelli--D'Appollonio benchmark conformal anomaly on $S^{10}$:
$\zeta_{D^2(S^{10})}(0) = -14797 / 1496880$. -/
theorem diracZetaEvenSphere_ten_zero : diracZetaEvenSphere 10 0 = -14797 / 1496880 := by
  rw [show (10 : ℕ) = 2 * 5 from rfl, diracZetaEvenSphere_two_mul_zero_eq_centralProd (by decide)]
  have hpoly : (Polynomial.X * ∏ l ∈ Finset.Ico (1 : ℕ) 5,
      (Polynomial.X ^ 2 - Polynomial.C ((l : ℚ) ^ 2))) =
      Polynomial.X ^ 9 - Polynomial.C 30 * Polynomial.X ^ 7 +
        Polynomial.C 273 * Polynomial.X ^ 5 - Polynomial.C 820 * Polynomial.X ^ 3 +
        Polynomial.C 576 * Polynomial.X := by
    rw [show Finset.Ico (1 : ℕ) 5 = {1, 2, 3, 4} by decide, Finset.prod_insert (by decide),
      Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton]
    apply Polynomial.funext; intro x; simp; ring
  rw [hpoly]; simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  norm_num [Nat.factorial, _root_.bernoulli_two, bernoulli_four_val, bernoulli_six_val,
    bernoulli_eight_val, bernoulli_ten_val, Polynomial.coeff_sub, Polynomial.coeff_add,
    Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_C_mul]

/-- Cappelli--D'Appollonio benchmark conformal anomaly on $S^{12}$:
$\zeta_{D^2(S^{12})}(0) = 92427157 / 20432412000$. -/
theorem diracZetaEvenSphere_twelve_zero :
    diracZetaEvenSphere 12 0 = 92427157 / 20432412000 := by
  rw [show (12 : ℕ) = 2 * 6 from rfl, diracZetaEvenSphere_two_mul_zero_eq_centralProd (by decide)]
  have hpoly : (Polynomial.X * ∏ l ∈ Finset.Ico (1 : ℕ) 6,
      (Polynomial.X ^ 2 - Polynomial.C ((l : ℚ) ^ 2))) =
      Polynomial.X ^ 11 - Polynomial.C 55 * Polynomial.X ^ 9 +
        Polynomial.C 1023 * Polynomial.X ^ 7 - Polynomial.C 7645 * Polynomial.X ^ 5 +
        Polynomial.C 21076 * Polynomial.X ^ 3 - Polynomial.C 14400 * Polynomial.X := by
    rw [show Finset.Ico (1 : ℕ) 6 = {1, 2, 3, 4, 5} by decide, Finset.prod_insert (by decide),
      Finset.prod_insert (by decide), Finset.prod_insert (by decide),
      Finset.prod_insert (by decide), Finset.prod_singleton]
    apply Polynomial.funext; intro x; simp; ring
  rw [hpoly]; simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  norm_num [Nat.factorial, _root_.bernoulli_two, bernoulli_four_val, bernoulli_six_val,
    bernoulli_eight_val, bernoulli_ten_val, bernoulli_twelve_val, Polynomial.coeff_sub,
    Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_C_mul]

/-- Cappelli--D'Appollonio benchmark conformal anomaly on $S^{14}$:
$\zeta_{D^2(S^{14})}(0) = -36740617 / 17513496000$. -/
theorem diracZetaEvenSphere_fourteen_zero :
    diracZetaEvenSphere 14 0 = -36740617 / 17513496000 := by
  rw [show (14 : ℕ) = 2 * 7 from rfl, diracZetaEvenSphere_two_mul_zero_eq_centralProd (by decide)]
  have hpoly : (Polynomial.X * ∏ l ∈ Finset.Ico (1 : ℕ) 7,
      (Polynomial.X ^ 2 - Polynomial.C ((l : ℚ) ^ 2))) =
      Polynomial.X ^ 13 - Polynomial.C 91 * Polynomial.X ^ 11 +
        Polynomial.C 3003 * Polynomial.X ^ 9 - Polynomial.C 44473 * Polynomial.X ^ 7 +
        Polynomial.C 296296 * Polynomial.X ^ 5 - Polynomial.C 773136 * Polynomial.X ^ 3 +
        Polynomial.C 518400 * Polynomial.X := by
    rw [show Finset.Ico (1 : ℕ) 7 = {1, 2, 3, 4, 5, 6} by decide, Finset.prod_insert (by decide),
      Finset.prod_insert (by decide), Finset.prod_insert (by decide),
      Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton]
    apply Polynomial.funext; intro x; simp; ring
  rw [hpoly]; simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  norm_num [Nat.factorial, _root_.bernoulli_two, bernoulli_four_val, bernoulli_six_val,
    bernoulli_eight_val, bernoulli_ten_val, bernoulli_twelve_val, bernoulli_fourteen_val,
    Polynomial.coeff_sub, Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_X,
    Polynomial.coeff_C_mul]

end Papers.arxiv_2307_03100
