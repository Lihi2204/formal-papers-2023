module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Florian Becker, Katharina Rauthmann, Lutz
   Pauli, Philipp Knechtges, "An Eigenvalue-Free Implementation of the Log-Conformation
   Formulation", arXiv:2308.09394 (v2), https://arxiv.org/abs/2308.09394, DOI:
   https://doi.org/10.1016/j.jnnfm.2023.105133. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.HyperbolicCotangent
public import PaperLib.NumberTheory.BernoulliPolynomial.GeneratingKernel
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.NumberTheory.Bernoulli

import PaperLib.NumberTheory.BernoulliPolynomial.HyperbolicGenerating
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Scalar Auxiliary Functions for the Eigenvalue-Free Log-Conformation Formulation

This module formalizes the scalar analytic functions, Bernoulli Taylor expansions,
convergence-radius obstructions, doubling functional equation, Horner truncation polynomial, and
exponential divided difference underlying the eigenvalue-free log-conformation formulation of
Becker, Rauthmann, Pauli, and Knechtges (`arXiv:2308.09394v2`).

## Main declarations

* `Papers.arxiv_2308_09394.scalarF`, `Papers.arxiv_2308_09394.complexF`: real and complex
  regularized hyperbolic symbols $f(x) = (x / 2) / \tanh(x / 2)$, Bernoulli Taylor series on
  $|x| < 2\pi$ and $\|z\| < 2\pi$, and radius-$2\pi$ convergence obstructions.
* `Papers.arxiv_2308_09394.scalarG`, `Papers.arxiv_2308_09394.complexG`: real and complex
  half-plane/hyperbolic-trigonometric symbol $g(z)$ satisfying $g(x^2 / 4) = f(x)$, continuity of
  `scalarG` on $[0, \infty)$ and $(-\pi^2, \infty)$, and Bernoulli Taylor expansions on
  $|z| < \pi^2$ and $\|z\| < \pi^2$.
* `Papers.arxiv_2308_09394.scalarH`: desingularized kernel $h(x) = (g(x) - 1) / x$ with
  $h(0) = 1 / 3$, exponential form for $x > 0$, Taylor series on $|x| < \pi^2$, continuity on
  $[0, \infty)$, and the doubling identity $h(x) = \frac{1}{4}(h(x / 4) + g(x / 4)^{-1})$.
* `Papers.arxiv_2308_09394.hornerH4`, `Papers.arxiv_2308_09394.taylorH4Poly`: degree-4 Horner
  polynomial from Algorithm 2, equality with the truncated Bernoulli Taylor polynomial, and
  explicit truncation error bounds on $|x| \le 1$, $|x| \le 1 / 64$, $|x| \le 3 / 512$, and
  $|x| \le 1 / 256$.
* `Papers.arxiv_2308_09394.expDivDiff`: exponential divided difference
  $(a - b) / (e^a - e^b)$ (with diagonal value $e^{-a}$), symmetry, positivity, diagonal limit,
  and coupling identity with `scalarF`.

## Source correspondence

* `main.tex` (Section 2, lines 255–279):
  `scalarF`, `complexF`, `hasSum_complexF`, `hasSum_scalarF`,
  `not_hasSum_complexF_on_ball_of_two_pi_lt`, `not_hasSum_scalarF_on_Ioo_of_two_pi_lt`.
* `main.tex` (Section 2, lines 307–325): `expDivDiff`, `tendsto_expDivDiff_self`,
  `scalarF_expDivDiff_identity`.
* `main.tex` (Section 3, lines 419–454): `scalarG`, `complexG`, `complexG_of_re_neg`,
  `hasSum_scalarG`,
  `hasSum_complexG`, `not_hasSum_complexG_on_ball_of_pi_sq_lt`, `scalarH`,
  `one_add_mul_scalarH`, `scalarF_eq_one_add_mul_scalarH`, `hasSum_scalarH`.
* `main.tex` (Section 3, lines 547–585): `scalarH_eq_exp_form`, `hornerH4`,
  `taylorH4Poly`, `hornerH4_eq_eval_taylorH4Poly`, `abs_scalarH_sub_hornerH4_le`, `tanh_two_mul`,
  `scalarH_double`.
-/

public section

namespace Papers.arxiv_2308_09394

open Filter
open scoped ContDiff Nat Topology

/-! ### 1. Real and complex regularized hyperbolic symbols `scalarF` and `complexF` -/

section ScalarF

/-- Real regularized hyperbolic symbol $f(x) = (x / 2) / \tanh(x / 2)$ for $x \ne 0$, extended
smoothly by $f(0) = 1$, defined via `Real.mulCoth (x / 2)`. -/
noncomputable def scalarF (x : ℝ) : ℝ :=
  Real.mulCoth (x / 2)

/-- Unapplied definitional unfolding of `scalarF`. -/
theorem scalarF_def : scalarF = fun x ↦ Real.mulCoth (x / 2) := by
  rfl

/-- Pointwise definitional unfolding of `scalarF`. -/
theorem scalarF_apply (x : ℝ) : scalarF x = Real.mulCoth (x / 2) := by
  rfl

/-- Removable-singularity value `scalarF 0 = 1`. -/
@[simp]
theorem scalarF_zero : scalarF 0 = 1 := by
  simp [scalarF_apply]

/-- Rational-hyperbolic representation `scalarF x = (x / 2) / Real.tanh (x / 2)` for `x ≠ 0`. -/
theorem scalarF_of_ne_zero {x : ℝ} (hx : x ≠ 0) :
    scalarF x = (x / 2) / Real.tanh (x / 2) := by
  have hx2 : x / 2 ≠ 0 := div_ne_zero hx two_ne_zero
  rw [scalarF_apply, Real.mulCoth_of_ne_zero hx2, Real.coth_eq_inv_tanh, ← div_eq_mul_inv]

/-- Even parity `scalarF (-x) = scalarF x`. -/
@[simp]
theorem scalarF_neg (x : ℝ) : scalarF (-x) = scalarF x := by
  rw [scalarF_apply, scalarF_apply, neg_div, Real.mulCoth_neg]

/-- `scalarF` is an even function on `ℝ`. -/
theorem even_scalarF : Function.Even scalarF :=
  scalarF_neg

/-- Global lower bound `1 ≤ scalarF x` for all `x : ℝ`. -/
theorem one_le_scalarF (x : ℝ) : 1 ≤ scalarF x :=
  Real.one_le_mulCoth (x / 2)

/-- Strict lower bound `1 < scalarF x` for `x ≠ 0`. -/
theorem one_lt_scalarF_of_ne_zero {x : ℝ} (hx : x ≠ 0) : 1 < scalarF x :=
  Real.one_lt_mulCoth_of_ne_zero (div_ne_zero hx two_ne_zero)

/-- Strict positivity `0 < scalarF x` for all `x : ℝ`. -/
theorem scalarF_pos (x : ℝ) : 0 < scalarF x :=
  Real.mulCoth_pos (x / 2)

/-- Nonvanishing `scalarF x ≠ 0` for all `x : ℝ`. -/
theorem scalarF_ne_zero (x : ℝ) : scalarF x ≠ 0 :=
  (scalarF_pos x).ne'

/-- Smoothness (and real-analyticity) of `scalarF` on `ℝ`. -/
@[fun_prop]
theorem contDiff_scalarF {m : ℕ∞ω} : ContDiff ℝ m scalarF := by
  rw [scalarF_def]
  exact (Real.contDiff_mulCoth (m := m)).comp (contDiff_id.div_const 2)

/-- Continuity of `scalarF` on `ℝ`. -/
@[continuity, fun_prop]
theorem continuous_scalarF : Continuous scalarF :=
  (contDiff_scalarF (m := 0)).continuous

/-- Complex regularized hyperbolic symbol $f(z) = (z / 2) \coth(z / 2)$ for $z \ne 0$, extended by
$f(0) = 1$, defined via `Complex.mulCoth (z / 2)`. -/
noncomputable def complexF (z : ℂ) : ℂ :=
  Complex.mulCoth (z / 2)

/-- Unapplied definitional unfolding of `complexF`. -/
theorem complexF_def : complexF = fun z ↦ Complex.mulCoth (z / 2) := by
  rfl

/-- Pointwise definitional unfolding of `complexF`. -/
theorem complexF_apply (z : ℂ) : complexF z = Complex.mulCoth (z / 2) := by
  rfl

/-- Removable-singularity value `complexF 0 = 1`. -/
@[simp]
theorem complexF_zero : complexF 0 = 1 := by
  simp [complexF_apply]

/-- Formula `complexF z = (z / 2) * Complex.cosh (z / 2) / Complex.sinh (z / 2)` away from
poles (`Complex.sinh (z / 2) = 0`). -/
theorem complexF_eq_mul_cosh_div_sinh {z : ℂ} (hsh : Complex.sinh (z / 2) ≠ 0) :
    complexF z = (z / 2) * Complex.cosh (z / 2) / Complex.sinh (z / 2) := by
  have hz2 : z / 2 ≠ 0 := by
    intro h
    rw [h, Complex.sinh_zero] at hsh
    exact hsh rfl
  rw [complexF_apply, Complex.mulCoth_of_ne_zero hz2, Complex.coth_def, mul_div_assoc']

/-- Rational-hyperbolic representation `complexF z = (z / 2) / Complex.tanh (z / 2)` away from
poles (`Complex.sinh (z / 2) = 0`) and zeros of `Complex.cosh (z / 2)`. -/
theorem complexF_of_ne_zero {z : ℂ} (hsh : Complex.sinh (z / 2) ≠ 0)
    (hch : Complex.cosh (z / 2) ≠ 0) :
    complexF z = (z / 2) / Complex.tanh (z / 2) := by
  have hz2 : z / 2 ≠ 0 := by
    intro h
    rw [h, Complex.sinh_zero] at hsh
    exact hsh rfl
  rw [complexF_apply, Complex.mulCoth_of_ne_zero hz2, Complex.coth_def,
    Complex.tanh_eq_sinh_div_cosh]
  field_simp [hsh, hch]

private lemma complex_sinh_ne_zero_of_norm_lt_pi {w : ℂ} (hw0 : w ≠ 0)
    (hw : ‖w‖ < Real.pi) : Complex.sinh w ≠ 0 := by
  intro hsh
  have hsin : Complex.sin (w * Complex.I) = 0 := by
    rw [Complex.sin_mul_I, hsh, zero_mul]
  rcases Complex.sin_eq_zero_iff.mp hsin with ⟨k, hk⟩
  rcases eq_or_ne k 0 with rfl | hk0
  · rw [Int.cast_zero, zero_mul] at hk
    exact hw0 ((mul_eq_zero.mp hk).resolve_right Complex.I_ne_zero)
  · have hnorm : ‖w‖ = |(k : ℝ)| * Real.pi := by
      have h1 := congrArg norm hk
      rw [norm_mul, Complex.norm_I, mul_one, norm_mul, Complex.norm_intCast,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos] at h1
      exact h1
    have hk1 : (1 : ℝ) ≤ |(k : ℝ)| := by
      exact_mod_cast Int.one_le_abs hk0
    have hpi : Real.pi ≤ |(k : ℝ)| * Real.pi := le_mul_of_one_le_left Real.pi_pos.le hk1
    linarith

private lemma complex_cosh_ne_zero_of_norm_lt_pi_div_two {w : ℂ}
    (hw : ‖w‖ < Real.pi / 2) : Complex.cosh w ≠ 0 := by
  intro hch
  have hcos : Complex.cos (w * Complex.I) = 0 := by
    rw [Complex.cos_mul_I, hch]
  rcases Complex.cos_eq_zero_iff.mp hcos with ⟨k, hk⟩
  have hk0 : (2 * k + 1 : ℤ) ≠ 0 := by omega
  have hk1 : (1 : ℝ) ≤ |(2 * (k : ℝ) + 1)| := by
    have h1 : (1 : ℤ) ≤ |2 * k + 1| := Int.one_le_abs hk0
    exact_mod_cast h1
  have hnorm : ‖w‖ = |(2 * (k : ℝ) + 1)| * (Real.pi / 2) := by
    have h1 := congrArg norm hk
    have heq : (2 * (k : ℂ) + 1) * (Real.pi : ℂ) / 2 =
        (((2 * k + 1 : ℤ) : ℂ) * ((Real.pi / 2 : ℝ) : ℂ)) := by
      push_cast
      ring
    rw [heq, norm_mul, Complex.norm_I, mul_one, norm_mul, Complex.norm_intCast,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos (half_pos Real.pi_pos)] at h1
    push_cast at h1
    exact h1
  have hpi : Real.pi / 2 ≤ |(2 * (k : ℝ) + 1)| * (Real.pi / 2) :=
    le_mul_of_one_le_left (half_pos Real.pi_pos).le hk1
  linarith

/-- Rational-hyperbolic representation `complexF z = (z / 2) / Complex.tanh (z / 2)` on the
punctured disk `0 < ‖z‖ < π`. -/
theorem complexF_of_norm_lt_pi {z : ℂ} (hz0 : z ≠ 0) (hz : ‖z‖ < Real.pi) :
    complexF z = (z / 2) / Complex.tanh (z / 2) := by
  have hz2_ne : z / 2 ≠ 0 := div_ne_zero hz0 two_ne_zero
  have hz2_norm : ‖z / 2‖ < Real.pi / 2 := by
    rw [norm_div, Complex.norm_ofNat]
    linarith
  exact complexF_of_ne_zero
    (complex_sinh_ne_zero_of_norm_lt_pi hz2_ne (by linarith [Real.pi_pos]))
    (complex_cosh_ne_zero_of_norm_lt_pi_div_two hz2_norm)

/-- Even parity `complexF (-z) = complexF z`. -/
@[simp]
theorem complexF_neg (z : ℂ) : complexF (-z) = complexF z := by
  rw [complexF_apply, complexF_apply, neg_div, Complex.mulCoth_neg]

/-- Compatibility of `complexF` with `scalarF` along the real axis. -/
@[simp]
theorem complexF_ofReal (x : ℝ) : complexF (x : ℂ) = (scalarF x : ℂ) := by
  rw [complexF_apply, scalarF_apply, ← Complex.mulCoth_ofReal]
  push_cast
  rfl

/-- Continuity of `complexF` at its removable singularity `0`. -/
theorem continuousAt_complexF_zero : ContinuousAt complexF 0 := by
  rw [complexF_def]
  have hdiv : ContinuousAt (fun z : ℂ ↦ z / (2 : ℂ)) 0 :=
    (continuous_id.div_const (2 : ℂ)).continuousAt
  exact ContinuousAt.comp (f := fun z : ℂ ↦ z / 2)
    (by simpa using Complex.continuousAt_mulCoth_zero) hdiv

/-- Identity `complexF z = Bernoulli.bernoulliGenKernel 0 z + z / 2` on the disk `‖z‖ < 2π`. -/
theorem complexF_eq_bernoulliGenKernel_add {z : ℂ} (hz : ‖z‖ < 2 * Real.pi) :
    complexF z = Bernoulli.bernoulliGenKernel 0 z + z / 2 := by
  by_cases hz0 : z = 0
  · subst hz0
    simp
  · have hexp_ne : Complex.exp z - 1 ≠ 0 :=
      Bernoulli.exp_sub_one_ne_zero_of_norm_lt_two_pi hz0 hz
    have he2 : Complex.exp (z / 2) * Complex.exp (z / 2) = Complex.exp z := by
      rw [← Complex.exp_add, add_halves]
    have he_inv : Complex.exp (z / 2) * Complex.exp (-(z / 2)) = 1 := by
      rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
    have hsh : 2 * Complex.exp (z / 2) * Complex.sinh (z / 2) = Complex.exp z - 1 := by
      have h2 := Complex.two_sinh (z / 2)
      calc
        2 * Complex.exp (z / 2) * Complex.sinh (z / 2)
            = Complex.exp (z / 2) * (2 * Complex.sinh (z / 2)) := by ring
        _ = Complex.exp (z / 2) * (Complex.exp (z / 2) - Complex.exp (-(z / 2))) := by rw [h2]
        _ = Complex.exp z - 1 := by linear_combination he2 - he_inv
    have hch : 2 * Complex.exp (z / 2) * Complex.cosh (z / 2) = Complex.exp z + 1 := by
      have h2 := Complex.two_cosh (z / 2)
      calc
        2 * Complex.exp (z / 2) * Complex.cosh (z / 2)
            = Complex.exp (z / 2) * (2 * Complex.cosh (z / 2)) := by ring
        _ = Complex.exp (z / 2) * (Complex.exp (z / 2) + Complex.exp (-(z / 2))) := by rw [h2]
        _ = Complex.exp z + 1 := by linear_combination he2 + he_inv
    have hsh_ne : Complex.sinh (z / 2) ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at hsh
      exact hexp_ne hsh.symm
    have hz2 : z / 2 ≠ 0 := div_ne_zero hz0 two_ne_zero
    rw [complexF_apply, Complex.mulCoth_of_ne_zero hz2, Complex.coth_def,
      Bernoulli.bernoulliGenKernel_of_ne_zero 0 hz0, zero_mul, Complex.exp_zero, mul_one]
    have hratio : Complex.cosh (z / 2) / Complex.sinh (z / 2) =
        (Complex.exp z + 1) / (Complex.exp z - 1) := by
      rw [← hch, ← hsh]
      have hexp_half_ne : Complex.exp (z / 2) ≠ 0 := Complex.exp_ne_zero _
      field_simp [hexp_half_ne, hsh_ne]
    rw [hratio]
    field_simp [hexp_ne]
    ring

/-- Complex Bernoulli Taylor series for `complexF` on the open disk `‖z‖ < 2π`. -/
theorem hasSum_complexF {z : ℂ} (hz : ‖z‖ < 2 * Real.pi) :
    HasSum (fun n : ℕ ↦ (_root_.bernoulli (2 * n) : ℂ) / ((2 * n)! : ℂ) * z ^ (2 * n))
      (complexF z) := by
  have hgen := Bernoulli.hasSum_aeval_bernoulli_mul_pow_div_factorial 0 hz
  have hgen' : HasSum (fun k : ℕ ↦ (_root_.bernoulli k : ℂ) * z ^ k / (k ! : ℂ))
      (Bernoulli.bernoulliGenKernel 0 z) := by
    refine hgen.congr_fun fun k ↦ ?_
    have haeval : Polynomial.aeval (0 : ℂ) (Polynomial.bernoulli k) =
        (_root_.bernoulli k : ℂ) := by
      rw [Polynomial.aeval_def, ← map_zero (algebraMap ℚ ℂ), Polynomial.eval₂_at_apply,
        Polynomial.bernoulli_eval_zero]
      simp
    rw [haeval]
  have hcomb : HasSum
      (fun k : ℕ ↦ (_root_.bernoulli k : ℂ) * z ^ k / (k ! : ℂ) +
        if k = 1 then z / 2 else 0)
      (Bernoulli.bernoulliGenKernel 0 z + z / 2) :=
    hgen'.add (hasSum_ite_eq 1 (z / 2))
  rw [← complexF_eq_bernoulliGenKernel_add hz] at hcomb
  have hodd : ∀ k ∉ Set.range (fun n : ℕ ↦ 2 * n),
      (_root_.bernoulli k : ℂ) * z ^ k / (k ! : ℂ) + (if k = 1 then z / 2 else 0) = 0 := by
    intro k hk
    have hk_not_even : ¬ Even k := by
      rintro ⟨m, rfl⟩
      exact hk ⟨m, by ring⟩
    rcases Nat.not_even_iff_odd.mp hk_not_even with ⟨m, rfl⟩
    rcases eq_or_ne m 0 with rfl | hm
    · simp [_root_.bernoulli_one]
      ring
    · have hm1 : 1 < 2 * m + 1 := by omega
      have hb0 : _root_.bernoulli (2 * m + 1) = 0 :=
        _root_.bernoulli_eq_zero_of_odd (odd_two_mul_add_one m) hm1
      have hne1 : 2 * m + 1 ≠ 1 := by omega
      have hite : (if 2 * m + 1 = 1 then z / 2 else 0) = 0 :=
        ite_eq_right_iff.mpr fun h ↦ absurd h hne1
      rw [hite, hb0]
      simp
  have heven :=
    ((mul_right_injective₀ (two_ne_zero' ℕ)).hasSum_iff hodd).mpr hcomb
  refine heven.congr_fun fun n ↦ ?_
  dsimp only [Function.comp_apply]
  have hne1 : 2 * n ≠ 1 := by omega
  simp only [hne1, ↓reduceIte, add_zero]
  ring

/-- Real Bernoulli Taylor series for `scalarF` on `|x| < 2π`. -/
theorem hasSum_scalarF {x : ℝ} (hx : |x| < 2 * Real.pi) :
    HasSum (fun n : ℕ ↦ (_root_.bernoulli (2 * n) : ℝ) / ((2 * n)! : ℝ) * x ^ (2 * n))
      (scalarF x) := by
  have hxC : ‖(x : ℂ)‖ < 2 * Real.pi := by
    simpa [Complex.norm_real, Real.norm_eq_abs] using hx
  have hC := Complex.reCLM.hasSum (hasSum_complexF hxC)
  rw [complexF_ofReal] at hC
  refine hC.congr_fun fun n ↦ ?_
  have hterm : ((_root_.bernoulli (2 * n) : ℂ) / ((2 * n)! : ℂ) * (x : ℂ) ^ (2 * n)) =
      (((_root_.bernoulli (2 * n) : ℝ) / ((2 * n)! : ℝ) * x ^ (2 * n) : ℝ) : ℂ) := by
    push_cast
    rfl
  rw [Complex.reCLM_apply, hterm, Complex.ofReal_re]

/-- Convergence-radius obstruction on complex open disks: no power series converges to `complexF`
throughout `Metric.ball 0 R` when `2π < R`. -/
theorem not_hasSum_complexF_on_ball_of_two_pi_lt {c : ℕ → ℂ} {R : ℝ} (hR : 2 * Real.pi < R) :
    ¬ ∀ z ∈ Metric.ball (0 : ℂ) R, HasSum (fun k : ℕ ↦ c k * z ^ k) (complexF z) := by
  intro h
  refine Complex.not_hasSum_mulCoth_on_ball_of_pi_lt (c := fun k ↦ c k * (2 : ℂ) ^ k)
    (R := R / 2) (by linarith) fun w hw ↦ ?_
  have hw2 : 2 * w ∈ Metric.ball (0 : ℂ) R := by
    rw [Metric.mem_ball, dist_zero_right] at hw ⊢
    rw [norm_mul, Complex.norm_ofNat]
    linarith
  have hsum := h (2 * w) hw2
  rw [complexF_apply, show (2 * w) / 2 = w by ring] at hsum
  refine hsum.congr_fun fun k ↦ ?_
  rw [mul_pow]
  ring

/-- Convergence-radius obstruction on real open intervals: no real power series converges to
`scalarF` throughout `Set.Ioo (-R) R` when `2π < R`. -/
theorem not_hasSum_scalarF_on_Ioo_of_two_pi_lt {c : ℕ → ℝ} {R : ℝ} (hR : 2 * Real.pi < R) :
    ¬ ∀ x ∈ Set.Ioo (-R) R, HasSum (fun k : ℕ ↦ c k * x ^ k) (scalarF x) := by
  intro h
  refine Real.not_hasSum_mulCoth_on_Ioo_of_pi_lt (c := fun k ↦ c k * (2 : ℝ) ^ k)
    (R := R / 2) (by linarith) fun u hu ↦ ?_
  have hu2 : 2 * u ∈ Set.Ioo (-R) R := by
    rcases hu with ⟨hu1, hu2⟩
    exact ⟨by linarith, by linarith⟩
  have hsum := h (2 * u) hu2
  rw [scalarF_apply, show (2 * u) / 2 = u by ring] at hsum
  refine hsum.congr_fun fun k ↦ ?_
  rw [mul_pow]
  ring

end ScalarF

/-! ### 2. Real auxiliary function `scalarG` and its Taylor series -/

section ScalarG

/-- Real auxiliary symbol $g(z)$, equal to $\sqrt{z} / \tanh\sqrt{z}$ for $z > 0$, $1$ at
$z = 0$, and $\sqrt{-z} \cos\sqrt{-z} / \sin\sqrt{-z}$ for $z < 0$. -/
noncomputable def scalarG (z : ℝ) : ℝ :=
  if 0 ≤ z then Real.mulCoth (Real.sqrt z)
  else Real.sqrt (-z) * Real.cos (Real.sqrt (-z)) / Real.sin (Real.sqrt (-z))

/-- Unapplied definitional unfolding of `scalarG`. -/
theorem scalarG_def :
    scalarG = fun z ↦
      if 0 ≤ z then Real.mulCoth (Real.sqrt z)
      else Real.sqrt (-z) * Real.cos (Real.sqrt (-z)) / Real.sin (Real.sqrt (-z)) := by
  rfl

/-- Pointwise definitional unfolding of `scalarG`. -/
theorem scalarG_apply (z : ℝ) :
    scalarG z =
      if 0 ≤ z then Real.mulCoth (Real.sqrt z)
      else Real.sqrt (-z) * Real.cos (Real.sqrt (-z)) / Real.sin (Real.sqrt (-z)) := by
  rfl

/-- Value at zero: `scalarG 0 = 1`. -/
@[simp]
theorem scalarG_zero : scalarG 0 = 1 := by
  simp [scalarG_apply]

/-- Formula `scalarG z = Real.mulCoth (Real.sqrt z)` for `0 ≤ z`. -/
theorem scalarG_of_nonneg {z : ℝ} (hz : 0 ≤ z) :
    scalarG z = Real.mulCoth (Real.sqrt z) := by
  simp [scalarG_apply, hz]

/-- Formula `scalarG z = Real.sqrt z / Real.tanh (Real.sqrt z)` for `0 < z`. -/
theorem scalarG_of_pos {z : ℝ} (hz : 0 < z) :
    scalarG z = Real.sqrt z / Real.tanh (Real.sqrt z) := by
  have hsq : Real.sqrt z ≠ 0 := (Real.sqrt_pos.mpr hz).ne'
  rw [scalarG_of_nonneg hz.le, Real.mulCoth_of_ne_zero hsq, Real.coth_eq_inv_tanh,
    ← div_eq_mul_inv]

/-- Formula `scalarG z = Real.sqrt (-z) * Real.cos (Real.sqrt (-z)) / Real.sin (Real.sqrt (-z))`
for `z < 0`. -/
theorem scalarG_of_neg {z : ℝ} (hz : z < 0) :
    scalarG z = Real.sqrt (-z) * Real.cos (Real.sqrt (-z)) / Real.sin (Real.sqrt (-z)) := by
  simp [scalarG_apply, not_le.mpr hz]

/-- Quotient-tangent representation `scalarG z = Real.sqrt (-z) / Real.tan (Real.sqrt (-z))` for
`z < 0` away from zeros of `Real.sin (Real.sqrt (-z))` and `Real.cos (Real.sqrt (-z))`. -/
theorem scalarG_of_neg_eq_div_tan {z : ℝ} (hz : z < 0)
    (hsin : Real.sin (Real.sqrt (-z)) ≠ 0) (hcos : Real.cos (Real.sqrt (-z)) ≠ 0) :
    scalarG z = Real.sqrt (-z) / Real.tan (Real.sqrt (-z)) := by
  rw [scalarG_of_neg hz, Real.tan_eq_sin_div_cos]
  field_simp [hsin, hcos]

/-- Exact zero `scalarG (-(Real.pi / 2) ^ 2) = 0`. -/
theorem scalarG_neg_pi_div_two_sq : scalarG (-(Real.pi / 2) ^ 2) = 0 := by
  have hneg : -(Real.pi / 2) ^ 2 < 0 := neg_lt_zero.mpr (sq_pos_of_pos (half_pos Real.pi_pos))
  rw [scalarG_of_neg hneg, neg_neg, Real.sqrt_sq (half_pos Real.pi_pos).le,
    Real.cos_pi_div_two, Real.sin_pi_div_two, mul_zero, zero_div]

/-- Lower bound `1 ≤ scalarG z` for all `0 ≤ z`. -/
theorem one_le_scalarG_of_nonneg {z : ℝ} (hz : 0 ≤ z) : 1 ≤ scalarG z := by
  rw [scalarG_of_nonneg hz]
  exact Real.one_le_mulCoth _

/-- Strict lower bound `1 < scalarG z` for all `0 < z`. -/
theorem one_lt_scalarG_of_pos {z : ℝ} (hz : 0 < z) : 1 < scalarG z := by
  rw [scalarG_of_nonneg hz.le]
  exact Real.one_lt_mulCoth_of_ne_zero (Real.sqrt_pos.mpr hz).ne'

/-- Strict positivity `0 < scalarG z` for all `0 ≤ z`. -/
theorem scalarG_pos_of_nonneg {z : ℝ} (hz : 0 ≤ z) : 0 < scalarG z :=
  lt_of_lt_of_le zero_lt_one (one_le_scalarG_of_nonneg hz)

/-- Nonvanishing `scalarG z ≠ 0` for all `0 ≤ z`. -/
theorem scalarG_ne_zero_of_nonneg {z : ℝ} (hz : 0 ≤ z) : scalarG z ≠ 0 :=
  (scalarG_pos_of_nonneg hz).ne'

/-- Continuity of `scalarG` on `[0, ∞)`. -/
theorem continuousOn_scalarG_Ici : ContinuousOn scalarG (Set.Ici 0) := by
  have hcont : Continuous fun z : ℝ ↦ Real.mulCoth (Real.sqrt z) :=
    Real.continuous_mulCoth.comp Real.continuous_sqrt
  exact hcont.continuousOn.congr fun z hz ↦ scalarG_of_nonneg hz

/-- Fundamental identity `scalarG (x ^ 2 / 4) = scalarF x` relating `g` and `f`. -/
theorem scalarG_sq_div_four (x : ℝ) : scalarG (x ^ 2 / 4) = scalarF x := by
  rw [scalarG_of_nonneg (by positivity), show x ^ 2 / 4 = (x / 2) ^ 2 by ring,
    Real.sqrt_sq_eq_abs, scalarF_apply]
  rcases le_total (x / 2) 0 with hx | hx
  · rw [abs_of_nonpos hx, Real.mulCoth_neg]
  · rw [abs_of_nonneg hx]

private lemma abs_bernoulli_div_factorial_mul_four_pow_le_g (n : ℕ) :
    |(_root_.bernoulli (2 * n) : ℝ) / ((2 * n)! : ℝ) * 4 ^ n| ≤
      2 * Real.pi / (Real.pi ^ 2) ^ n := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp only [mul_zero, _root_.bernoulli_zero, Rat.cast_one, Nat.factorial_zero, Nat.cast_one,
      div_one, pow_zero, mul_one, abs_one]
    linarith [Real.pi_gt_three]
  · have hb := Bernoulli.abs_bernoulli_le_factorial n
    have hden : (0 : ℝ) < ((2 * n)! : ℝ) := by positivity
    have hpow : (2 * Real.pi) ^ (2 * n - 1) =
        (2 * Real.pi)⁻¹ * (4 * Real.pi ^ 2) ^ n := by
      have h2n : 1 ≤ 2 * n := by omega
      have hmul : (2 * Real.pi) * (2 * Real.pi) ^ (2 * n - 1) = (2 * Real.pi) ^ (2 * n) := by
        rw [← pow_succ', Nat.sub_add_cancel h2n]
      have h4 : (2 * Real.pi) ^ (2 * n) = (4 * Real.pi ^ 2) ^ n := by
        rw [pow_mul]
        congr 1
        ring
      rw [h4] at hmul
      exact (eq_inv_mul_iff_mul_eq₀ (by positivity : 2 * Real.pi ≠ 0)).mpr hmul
    rw [abs_mul, abs_div, abs_of_pos hden, abs_of_pos (by positivity : (0 : ℝ) < 4 ^ n)]
    calc
      |(_root_.bernoulli (2 * n) : ℝ)| / ((2 * n)! : ℝ) * 4 ^ n
          ≤ (((2 * n)! : ℝ) / (2 * Real.pi) ^ (2 * n - 1)) / ((2 * n)! : ℝ) * 4 ^ n := by gcongr
      _ = 4 ^ n / (2 * Real.pi) ^ (2 * n - 1) := by field_simp [hden.ne']
      _ = 2 * Real.pi / (Real.pi ^ 2) ^ n := by
        rw [hpow, mul_pow]
        field_simp [Real.pi_pos.ne']

/-- Convergent Taylor series of `scalarG` on `|z| < π^2`. -/
theorem hasSum_scalarG {z : ℝ} (hz : |z| < Real.pi ^ 2) :
    HasSum (fun n : ℕ ↦ (_root_.bernoulli (2 * n) : ℝ) / ((2 * n)! : ℝ) * 4 ^ n * z ^ n)
      (scalarG z) := by
  rcases le_or_gt 0 z with hz0 | hz0
  · let u : ℝ := Real.sqrt z
    have hu_lt : u < Real.pi := by
      have hz_lt : z < Real.pi ^ 2 := lt_of_le_of_lt (le_abs_self z) hz
      simpa [u, Real.sqrt_sq Real.pi_pos.le] using Real.sqrt_lt_sqrt hz0 hz_lt
    let w : ℂ := 2 * (u : ℂ)
    have hw_norm : ‖w‖ < 2 * Real.pi := by
      have hu0 : 0 ≤ u := Real.sqrt_nonneg z
      simp only [w, norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg hu0]
      linarith
    have hC := Complex.reCLM.hasSum (hasSum_complexF hw_norm)
    have hval : complexF w = (scalarG z : ℂ) := by
      rw [complexF_apply, scalarG_of_nonneg hz0, ← Complex.mulCoth_ofReal]
      congr 1
      simp only [w]
      ring
    rw [hval] at hC
    refine hC.congr_fun fun n ↦ ?_
    have hw2 : w ^ 2 = (4 : ℂ) * (z : ℂ) := by
      have husq : (u : ℂ) ^ 2 = (z : ℂ) := by
        exact_mod_cast Real.sq_sqrt hz0
      calc
        w ^ 2 = 4 * (u : ℂ) ^ 2 := by simp only [w]; ring
        _ = 4 * (z : ℂ) := by rw [husq]
    have hw2n : w ^ (2 * n) = (4 : ℂ) ^ n * (z : ℂ) ^ n := by
      rw [pow_mul, hw2, mul_pow]
    have hterm : ((_root_.bernoulli (2 * n) : ℂ) / ((2 * n)! : ℂ) * w ^ (2 * n)) =
        (((_root_.bernoulli (2 * n) : ℝ) / ((2 * n)! : ℝ) * 4 ^ n * z ^ n : ℝ) : ℂ) := by
      rw [hw2n]
      push_cast
      ring
    rw [Complex.reCLM_apply, hterm, Complex.ofReal_re]
  · let u : ℝ := Real.sqrt (-z)
    have hu_pos : 0 < u := Real.sqrt_pos.mpr (neg_pos.mpr hz0)
    have hu_lt : u < Real.pi := by
      have hnz_lt : -z < Real.pi ^ 2 := lt_of_le_of_lt (neg_le_abs z) hz
      simpa [u, Real.sqrt_sq Real.pi_pos.le] using Real.sqrt_lt_sqrt (neg_pos.mpr hz0).le hnz_lt
    let w : ℂ := 2 * (u : ℂ) * Complex.I
    have hw_norm : ‖w‖ < 2 * Real.pi := by
      simp only [w, norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos hu_pos, Complex.norm_I, mul_one]
      linarith
    have hC := Complex.reCLM.hasSum (hasSum_complexF hw_norm)
    have hval : complexF w = (scalarG z : ℂ) := by
      have hw_half : w / 2 = (u : ℂ) * Complex.I := by simp only [w]; ring
      have hw_ne : (u : ℂ) * Complex.I ≠ 0 :=
        mul_ne_zero (Complex.ofReal_ne_zero.mpr hu_pos.ne') Complex.I_ne_zero
      have hsin_ne : Real.sin u ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi hu_pos hu_lt).ne'
      rw [complexF_apply, hw_half, Complex.mulCoth_of_ne_zero hw_ne,
        Complex.coth_def, Complex.cosh_mul_I, Complex.sinh_mul_I,
        ← Complex.ofReal_cos, ← Complex.ofReal_sin, scalarG_of_neg hz0]
      dsimp only [u]
      push_cast
      field_simp [Complex.I_ne_zero, hsin_ne]
    rw [hval] at hC
    refine hC.congr_fun fun n ↦ ?_
    have hw2 : w ^ 2 = (4 : ℂ) * (z : ℂ) := by
      have husq : (u : ℂ) ^ 2 = -(z : ℂ) := by
        exact_mod_cast Real.sq_sqrt (neg_pos.mpr hz0).le
      calc
        w ^ 2 = 4 * (u : ℂ) ^ 2 * Complex.I ^ 2 := by simp only [w]; ring
        _ = 4 * (-(z : ℂ)) * (-1) := by rw [husq, Complex.I_sq]
        _ = 4 * (z : ℂ) := by ring
    have hw2n : w ^ (2 * n) = (4 : ℂ) ^ n * (z : ℂ) ^ n := by
      rw [pow_mul, hw2, mul_pow]
    have hterm : ((_root_.bernoulli (2 * n) : ℂ) / ((2 * n)! : ℂ) * w ^ (2 * n)) =
        (((_root_.bernoulli (2 * n) : ℝ) / ((2 * n)! : ℝ) * 4 ^ n * z ^ n : ℝ) : ℂ) := by
      rw [hw2n]
      push_cast
      ring
    rw [Complex.reCLM_apply, hterm, Complex.ofReal_re]

/-- Continuity of `scalarG` at the origin `0`. -/
theorem continuousAt_scalarG_zero : ContinuousAt scalarG 0 := by
  let c : ℕ → ℝ := fun n ↦ (_root_.bernoulli (2 * n) : ℝ) / ((2 * n)! : ℝ) * 4 ^ n
  have hsum_maj : Summable (fun n : ℕ ↦ 2 * Real.pi * (1 / Real.pi ^ 2) ^ n) := by
    refine (summable_geometric_of_lt_one (by positivity) ?_).mul_left (2 * Real.pi)
    rw [one_div, inv_lt_one_iff₀]
    right
    nlinarith [Real.pi_gt_three]
  have hcont_tsum : ContinuousOn (fun z : ℝ ↦ ∑' n : ℕ, c n * z ^ n)
      (Metric.closedBall (0 : ℝ) 1) := by
    refine continuousOn_tsum (fun n ↦ by fun_prop) hsum_maj fun n z hz ↦ ?_
    simp only [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at hz
    rw [Real.norm_eq_abs, abs_mul, abs_pow, one_div, inv_pow]
    calc
      |c n| * |z| ^ n ≤ (2 * Real.pi / (Real.pi ^ 2) ^ n) * 1 ^ n := by
          gcongr
          exact abs_bernoulli_div_factorial_mul_four_pow_le_g n
      _ = 2 * Real.pi * ((Real.pi ^ 2) ^ n)⁻¹ := by rw [one_pow, mul_one, div_eq_mul_inv]
  have heq : Set.EqOn scalarG (fun z : ℝ ↦ ∑' n : ℕ, c n * z ^ n)
      (Metric.closedBall (0 : ℝ) 1) := fun z hz ↦ by
    simp only [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at hz
    have hlt : |z| < Real.pi ^ 2 := by nlinarith [Real.pi_gt_three]
    exact (hasSum_scalarG hlt).tsum_eq.symm
  have hcont_cb : ContinuousOn scalarG (Metric.closedBall (0 : ℝ) 1) :=
    hcont_tsum.congr heq
  exact hcont_cb.continuousAt (Metric.closedBall_mem_nhds 0 zero_lt_one)

/-- Continuity of `scalarG` on `(-π^2, ∞)`. -/
theorem continuousOn_scalarG_Ioi : ContinuousOn scalarG (Set.Ioi (-Real.pi ^ 2)) := by
  intro z hz
  rcases lt_trichotomy z 0 with hz_neg | rfl | hz_pos
  · have hu_pos : 0 < Real.sqrt (-z) := Real.sqrt_pos.mpr (neg_pos.mpr hz_neg)
    have hu_lt : Real.sqrt (-z) < Real.pi := by
      have hnz : -z < Real.pi ^ 2 := by linarith [Set.mem_Ioi.mp hz]
      simpa [Real.sqrt_sq Real.pi_pos.le] using Real.sqrt_lt_sqrt (neg_pos.mpr hz_neg).le hnz
    have hsin_ne : Real.sin (Real.sqrt (-z)) ≠ 0 :=
      (Real.sin_pos_of_pos_of_lt_pi hu_pos hu_lt).ne'
    have hcont_neg : ContinuousAt
        (fun t : ℝ ↦ Real.sqrt (-t) * Real.cos (Real.sqrt (-t)) / Real.sin (Real.sqrt (-t)))
        z := by
      have hsq : ContinuousAt (fun t : ℝ ↦ Real.sqrt (-t)) z :=
        (Real.continuous_sqrt.comp continuous_neg).continuousAt
      exact (hsq.mul (Real.continuous_cos.continuousAt.comp hsq)).div
        (Real.continuous_sin.continuousAt.comp hsq) hsin_ne
    have hev : scalarG =ᶠ[𝓝 z]
        fun t : ℝ ↦ Real.sqrt (-t) * Real.cos (Real.sqrt (-t)) / Real.sin (Real.sqrt (-t)) := by
      filter_upwards [isOpen_Iio.mem_nhds hz_neg] with t ht
      exact scalarG_of_neg ht
    exact (hcont_neg.congr_of_eventuallyEq hev).continuousWithinAt
  · exact continuousAt_scalarG_zero.continuousWithinAt
  · exact ((continuousOn_scalarG_Ici.mono Set.Ioi_subset_Ici_self).continuousAt
      (isOpen_Ioi.mem_nhds hz_pos)).continuousWithinAt

end ScalarG

/-! ### 2b. Complex auxiliary function `complexG` and its Taylor series -/

section ComplexG

/-- Complex auxiliary symbol $g(z) = f(2 \sqrt{z})$ extending `scalarG` to `ℂ` (`main.tex:419`). -/
noncomputable def complexG (z : ℂ) : ℂ :=
  complexF (2 * (z ^ (1 / 2 : ℂ)))

/-- Unapplied definitional unfolding of `complexG`. -/
theorem complexG_def : complexG = fun z ↦ complexF (2 * (z ^ (1 / 2 : ℂ))) := by
  rfl

/-- Pointwise definitional unfolding of `complexG`. -/
theorem complexG_apply (z : ℂ) : complexG z = complexF (2 * (z ^ (1 / 2 : ℂ))) := by
  rfl

/-- Value at zero: `complexG 0 = 1`. -/
@[simp]
theorem complexG_zero : complexG 0 = 1 := by
  simp [complexG_apply]

/-- Square-root branch invariance: for any `w` with `w ^ 2 = z`, `complexG z = complexF (2 * w)`. -/
theorem complexG_eq_complexF_of_sq {z w : ℂ} (hw : w ^ 2 = z) :
    complexG z = complexF (2 * w) := by
  have hhalf : (1 / 2 : ℂ) = ((2 : ℕ) : ℂ)⁻¹ := by norm_num
  have hsq : (z ^ (1 / 2 : ℂ)) ^ 2 = z := by
    rw [hhalf]
    exact Complex.cpow_nat_inv_pow z (by decide : (2 : ℕ) ≠ 0)
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (hw.trans hsq.symm) with h | h
  · rw [complexG_apply, h]
  · rw [complexG_apply, h, mul_neg, complexF_neg]

/-- Fundamental identity `complexG (z ^ 2 / 4) = complexF z` relating `complexG` and `complexF`. -/
theorem complexG_sq_div_four (z : ℂ) : complexG (z ^ 2 / 4) = complexF z := by
  have hw : (z / 2) ^ 2 = z ^ 2 / 4 := by ring
  rw [complexG_eq_complexF_of_sq hw]
  congr 1
  ring

/-- Trigonometric continuation `complexG z = (-z)^(1/2) * cos((-z)^(1/2)) / sin((-z)^(1/2))`
on the open left half-plane `z.re < 0` away from poles (`sin ((-z)^(1/2)) ≠ 0`, `main.tex:421`). -/
theorem complexG_of_re_neg {z : ℂ} (hz : z.re < 0)
    (hsin : Complex.sin ((-z) ^ (1 / 2 : ℂ)) ≠ 0) :
    complexG z = (-z) ^ (1 / 2 : ℂ) * Complex.cos ((-z) ^ (1 / 2 : ℂ)) /
      Complex.sin ((-z) ^ (1 / 2 : ℂ)) := by
  have hz0 : z ≠ 0 := by
    intro h
    subst h
    simp at hz
  let u : ℂ := (-z) ^ (1 / 2 : ℂ)
  have hhalf : (1 / 2 : ℂ) = ((2 : ℕ) : ℂ)⁻¹ := by norm_num
  have hu2 : u ^ 2 = -z := by
    dsimp only [u]
    rw [hhalf]
    exact Complex.cpow_nat_inv_pow (-z) (by decide : (2 : ℕ) ≠ 0)
  have hu0 : u ≠ 0 := by
    intro h
    rw [h, sq, mul_zero] at hu2
    exact hz0 (neg_eq_zero.mp hu2.symm)
  have hw2 : (u * Complex.I) ^ 2 = z := by
    calc
      (u * Complex.I) ^ 2 = u ^ 2 * Complex.I ^ 2 := by ring
      _ = (-z) * (-1) := by rw [hu2, Complex.I_sq]
      _ = z := by ring
  have hwi : u * Complex.I ≠ 0 := mul_ne_zero hu0 Complex.I_ne_zero
  have hhalf_eq : 2 * (u * Complex.I) / 2 = u * Complex.I := by ring
  rw [complexG_eq_complexF_of_sq hw2, complexF_apply, hhalf_eq,
    Complex.mulCoth_of_ne_zero hwi, Complex.coth_def, Complex.cosh_mul_I, Complex.sinh_mul_I]
  dsimp only [u]
  field_simp [Complex.I_ne_zero, hsin]

/-- Trigonometric continuation `complexG z = (-z)^(1/2) * cos((-z)^(1/2)) / sin((-z)^(1/2))`
throughout the pole-free left half-disk `{z : ℂ | z.re < 0 ∧ ‖z‖ < π^2}`. -/
theorem complexG_of_re_neg_of_norm_lt_pi_sq {z : ℂ} (hz : z.re < 0)
    (hnorm : ‖z‖ < Real.pi ^ 2) :
    complexG z = (-z) ^ (1 / 2 : ℂ) * Complex.cos ((-z) ^ (1 / 2 : ℂ)) /
      Complex.sin ((-z) ^ (1 / 2 : ℂ)) := by
  have hz0 : z ≠ 0 := fun h ↦ by subst h; simp at hz
  have hsin_ne : Complex.sin ((-z) ^ (1 / 2 : ℂ)) ≠ 0 := by
    intro hsin
    have hhalf : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by norm_num
    have hnorm_u : ‖(-z) ^ (1 / 2 : ℂ)‖ = Real.sqrt ‖z‖ := by
      rw [hhalf, Complex.norm_cpow_real, norm_neg, ← Real.sqrt_eq_rpow]
    have hu_lt : ‖(-z) ^ (1 / 2 : ℂ)‖ < Real.pi := by
      rw [hnorm_u]
      simpa [Real.sqrt_sq Real.pi_pos.le] using Real.sqrt_lt_sqrt (norm_nonneg z) hnorm
    have hu0 : (-z) ^ (1 / 2 : ℂ) ≠ 0 := by
      intro hu
      have hsq := congrArg (fun w : ℂ ↦ w ^ 2) hu
      rw [show (1 / 2 : ℂ) = ((2 : ℕ) : ℂ)⁻¹ by norm_num,
        Complex.cpow_nat_inv_pow (-z) (by decide : (2 : ℕ) ≠ 0), zero_pow (by decide)] at hsq
      exact hz0 (neg_eq_zero.mp hsq)
    rcases Complex.sin_eq_zero_iff.mp hsin with ⟨k, hk⟩
    rcases eq_or_ne k 0 with rfl | hk0
    · simp only [Int.cast_zero, zero_mul] at hk
      exact hu0 hk
    · have hk1 : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hk0
      have hnorm_k : ‖(-z) ^ (1 / 2 : ℂ)‖ = |(k : ℝ)| * Real.pi := by
        rw [hk, norm_mul, Complex.norm_intCast, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos Real.pi_pos]
      have hpi_le : Real.pi ≤ |(k : ℝ)| * Real.pi := le_mul_of_one_le_left Real.pi_pos.le hk1
      linarith
  exact complexG_of_re_neg hz hsin_ne

/-- Guarded quotient-tangent representation
`complexG z = (-z)^(1/2) / Complex.tan ((-z)^(1/2))` on `z.re < 0` away from zeros of `sin` and
`cos`. -/
theorem complexG_of_re_neg_eq_div_tan {z : ℂ} (hz : z.re < 0)
    (hsin : Complex.sin ((-z) ^ (1 / 2 : ℂ)) ≠ 0)
    (hcos : Complex.cos ((-z) ^ (1 / 2 : ℂ)) ≠ 0) :
    complexG z = (-z) ^ (1 / 2 : ℂ) / Complex.tan ((-z) ^ (1 / 2 : ℂ)) := by
  rw [complexG_of_re_neg hz hsin, Complex.tan_eq_sin_div_cos]
  field_simp [hsin, hcos]

/-- Compatibility of `complexG` with `scalarG` along the entire real axis. -/
@[simp]
theorem complexG_ofReal (x : ℝ) : complexG (x : ℂ) = (scalarG x : ℂ) := by
  rcases le_or_gt 0 x with hx | hx
  · have hw : (Real.sqrt x : ℂ) ^ 2 = (x : ℂ) := by
      exact_mod_cast Real.sq_sqrt hx
    rw [complexG_eq_complexF_of_sq hw, scalarG_of_nonneg hx, complexF_apply,
      show 2 * (Real.sqrt x : ℂ) / 2 = (Real.sqrt x : ℂ) by ring, Complex.mulCoth_ofReal]
  · have hre : (x : ℂ).re < 0 := by simpa using hx
    have hsqrt : (-(x : ℂ)) ^ (1 / 2 : ℂ) = (Real.sqrt (-x) : ℂ) := by
      have hcast : (-(x : ℂ)) = ((-x : ℝ) : ℂ) := by push_cast; rfl
      have hhalf : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by norm_num
      rw [hcast, hhalf, ← Complex.ofReal_cpow (neg_nonneg.mpr hx.le) (1 / 2),
        ← Real.sqrt_eq_rpow]
    by_cases hsin : Real.sin (Real.sqrt (-x)) = 0
    · have hw : ((Real.sqrt (-x) : ℂ) * Complex.I) ^ 2 = (x : ℂ) := by
        rw [mul_pow, Complex.I_sq, mul_neg_one]
        exact_mod_cast (by rw [Real.sq_sqrt (neg_nonneg.mpr hx.le)]; ring : -(Real.sqrt (-x) ^ 2) =
          x)
      have hwi : (Real.sqrt (-x) : ℂ) * Complex.I ≠ 0 :=
        mul_ne_zero (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (neg_pos.mpr hx)).ne')
          Complex.I_ne_zero
      rw [complexG_eq_complexF_of_sq hw, complexF_apply,
        show 2 * ((Real.sqrt (-x) : ℂ) * Complex.I) / 2 = (Real.sqrt (-x) : ℂ) * Complex.I by ring,
        Complex.mulCoth_of_ne_zero hwi, Complex.coth_def, Complex.sinh_mul_I, ← Complex.ofReal_sin,
        hsin, Complex.ofReal_zero, zero_mul, div_zero, mul_zero, scalarG_of_neg hx, hsin,
        div_zero, Complex.ofReal_zero]
    · have hsinC : Complex.sin ((-(x : ℂ)) ^ (1 / 2 : ℂ)) ≠ 0 := by
        rw [hsqrt, ← Complex.ofReal_sin]
        exact Complex.ofReal_ne_zero.mpr hsin
      rw [complexG_of_re_neg hre hsinC, hsqrt, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
        scalarG_of_neg hx]
      push_cast
      rfl

/-- Exact zero `complexG ((-(Real.pi / 2) ^ 2 : ℝ) : ℂ) = 0`. -/
theorem complexG_neg_pi_div_two_sq : complexG ((-(Real.pi / 2) ^ 2 : ℝ) : ℂ) = 0 := by
  rw [complexG_ofReal, scalarG_neg_pi_div_two_sq, Complex.ofReal_zero]

/-- Guarded hyperbolic representation `complexG z = z ^ (1 / 2) / Complex.tanh (z ^ (1 / 2))`
away from zeros of `Complex.sinh (z ^ (1 / 2))` and `Complex.cosh (z ^ (1 / 2))`. -/
theorem complexG_eq_sqrt_div_tanh {z : ℂ}
    (hsh : Complex.sinh (z ^ (1 / 2 : ℂ)) ≠ 0)
    (hch : Complex.cosh (z ^ (1 / 2 : ℂ)) ≠ 0) :
    complexG z = z ^ (1 / 2 : ℂ) / Complex.tanh (z ^ (1 / 2 : ℂ)) := by
  have hhalf : 2 * (z ^ (1 / 2 : ℂ)) / 2 = z ^ (1 / 2 : ℂ) := by ring
  have hF := complexF_of_ne_zero (z := 2 * (z ^ (1 / 2 : ℂ)))
    (by rwa [hhalf]) (by rwa [hhalf])
  rw [complexG_apply, hF, hhalf]

/-- Complex Bernoulli Taylor series for `complexG` on the open disk `‖z‖ < π^2`
(`main.tex:430-433`). -/
theorem hasSum_complexG {z : ℂ} (hz : ‖z‖ < Real.pi ^ 2) :
    HasSum (fun n : ℕ ↦ (_root_.bernoulli (2 * n) : ℂ) / ((2 * n)! : ℂ) * 4 ^ n * z ^ n)
      (complexG z) := by
  let w : ℂ := 2 * (z ^ (1 / 2 : ℂ))
  have hsqrt_norm : ‖z ^ (1 / 2 : ℂ)‖ = Real.sqrt ‖z‖ := by
    have hhalf : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by norm_num
    rw [hhalf, Complex.norm_cpow_real, ← Real.sqrt_eq_rpow]
  have hsqrt_lt : Real.sqrt ‖z‖ < Real.pi := by
    simpa [Real.sqrt_sq Real.pi_pos.le] using Real.sqrt_lt_sqrt (norm_nonneg z) hz
  have hw_norm : ‖w‖ < 2 * Real.pi := by
    simp only [w, norm_mul, Complex.norm_ofNat, hsqrt_norm]
    linarith
  have hC := hasSum_complexF hw_norm
  have hw2 : w ^ 2 = 4 * z := by
    have hhalf : (1 / 2 : ℂ) = ((2 : ℕ) : ℂ)⁻¹ := by norm_num
    have hzsq : (z ^ (1 / 2 : ℂ)) ^ 2 = z := by
      rw [hhalf]
      exact Complex.cpow_nat_inv_pow z (by decide : (2 : ℕ) ≠ 0)
    calc
      w ^ 2 = 4 * (z ^ (1 / 2 : ℂ)) ^ 2 := by simp only [w]; ring
      _ = 4 * z := by rw [hzsq]
  rw [← complexG_apply z] at hC
  refine hC.congr_fun fun n ↦ ?_
  have hw2n : w ^ (2 * n) = 4 ^ n * z ^ n := by
    rw [pow_mul, hw2, mul_pow]
  rw [hw2n]
  ring

/-- Convergence-radius obstruction for `complexG`: due to the pole at `-π^2`, no complex power
series converges to `complexG` throughout `Metric.ball (0 : ℂ) R` when `π^2 < R`. -/
theorem not_hasSum_complexG_on_ball_of_pi_sq_lt {c : ℕ → ℂ} {R : ℝ}
    (hR : Real.pi ^ 2 < R) :
    ¬ ∀ z ∈ Metric.ball (0 : ℂ) R,
      HasSum (fun k : ℕ ↦ c k * z ^ k) (complexG z) := by
  intro h
  have hR_pos : 0 < R := lt_trans (sq_pos_of_pos Real.pi_pos) hR
  let R' : ℝ := 2 * Real.sqrt R
  have hR'_gt : 2 * Real.pi < R' := by
    have hsqrt : Real.pi < Real.sqrt R := by
      simpa [Real.sqrt_sq Real.pi_pos.le] using Real.sqrt_lt_sqrt (sq_nonneg Real.pi) hR
    dsimp only [R']
    linarith
  let b : ℕ → ℂ := fun m ↦ if Even m then c (m / 2) / 4 ^ (m / 2) else 0
  refine not_hasSum_complexF_on_ball_of_two_pi_lt (c := b) (R := R') hR'_gt fun w hw ↦ ?_
  have hw_norm : ‖w‖ < R' := by simpa [Metric.mem_ball, dist_zero_right] using hw
  have hwsq : ‖w ^ 2 / 4‖ < R := by
    have h1 : ‖w‖ ^ 2 < R' ^ 2 := sq_lt_sq' (by linarith [norm_nonneg w]) hw_norm
    have hR'sq : R' ^ 2 = 4 * R := by
      dsimp only [R']
      rw [mul_pow, Real.sq_sqrt hR_pos.le]
      norm_num
    rw [norm_div, norm_pow, Complex.norm_ofNat]
    linarith
  have hG := h (w ^ 2 / 4) (by simpa [Metric.mem_ball, dist_zero_right] using hwsq)
  rw [complexG_sq_div_four] at hG
  have heven : HasSum (fun k : ℕ ↦ b (2 * k) * w ^ (2 * k)) (complexF w) := by
    refine hG.congr_fun fun k ↦ ?_
    simp only [b, even_two, Even.mul_right, ↓reduceIte,
      Nat.mul_div_right k (by decide : 0 < 2)]
    rw [div_pow, pow_mul, div_eq_mul_inv, div_eq_mul_inv]
    ring
  have hodd : ∀ m ∉ Set.range (fun k : ℕ ↦ 2 * k), b m * w ^ m = 0 := by
    intro m hm
    have hm_not_even : ¬ Even m := by
      rintro ⟨k, rfl⟩
      exact hm ⟨k, by ring⟩
    simp [b, hm_not_even]
  exact ((mul_right_injective₀ (two_ne_zero' ℕ)).hasSum_iff hodd).mp heven

end ComplexG

/-! ### 3. Desingularized symbol `scalarH` and the doubling identity -/

section ScalarH

/-- Desingularized scalar symbol $h(x) = (g(x) - 1) / x$ for $x \ne 0$, filled in by continuity
with $h(0) = 1 / 3$. -/
noncomputable def scalarH (x : ℝ) : ℝ :=
  if x = 0 then 1 / 3 else (scalarG x - 1) / x

/-- Unapplied definitional unfolding of `scalarH`. -/
theorem scalarH_def :
    scalarH = fun x ↦ if x = 0 then 1 / 3 else (scalarG x - 1) / x := by
  rfl

/-- Pointwise definitional unfolding of `scalarH`. -/
theorem scalarH_apply (x : ℝ) :
    scalarH x = if x = 0 then 1 / 3 else (scalarG x - 1) / x := by
  rfl

/-- Removable-singularity value `scalarH 0 = 1 / 3`. -/
@[simp]
theorem scalarH_zero : scalarH 0 = 1 / 3 := by
  simp [scalarH_apply]

/-- Quotient formula `scalarH x = (scalarG x - 1) / x` for `x ≠ 0`. -/
theorem scalarH_of_ne_zero {x : ℝ} (hx : x ≠ 0) :
    scalarH x = (scalarG x - 1) / x := by
  simp [scalarH_apply, hx]

/-- Factorization identity `1 + x * scalarH x = scalarG x` for all `x : ℝ`. -/
theorem one_add_mul_scalarH (x : ℝ) : 1 + x * scalarH x = scalarG x := by
  by_cases hx : x = 0
  · subst hx
    simp
  · rw [scalarH_of_ne_zero hx, mul_div_cancel₀ _ hx]
    ring

/-- Decomposition `scalarF x = 1 + (1 / 4) * x * scalarH (x ^ 2 / 4) * x` for all `x : ℝ`. -/
theorem scalarF_eq_one_add_mul_scalarH (x : ℝ) :
    scalarF x = 1 + (1 / 4 : ℝ) * x * scalarH (x ^ 2 / 4) * x := by
  rw [← scalarG_sq_div_four, ← one_add_mul_scalarH (x ^ 2 / 4)]
  ring

/-- Strict positivity `0 < scalarH x` for all `0 ≤ x`. -/
theorem scalarH_pos_of_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 < scalarH x := by
  rcases eq_or_lt_of_le hx with rfl | hx_pos
  · rw [scalarH_zero]
    norm_num
  · rw [scalarH_of_ne_zero hx_pos.ne']
    exact div_pos (sub_pos.mpr (one_lt_scalarG_of_pos hx_pos)) hx_pos

/-- Exponential representation for `0 < x`:
`scalarH x = (1 / x) * (Real.sqrt x + 2 * Real.sqrt x / (Real.exp (2 * Real.sqrt x) - 1) - 1)`. -/
theorem scalarH_eq_exp_form {x : ℝ} (hx : 0 < x) :
    scalarH x =
      (1 / x) * (Real.sqrt x + 2 * Real.sqrt x / (Real.exp (2 * Real.sqrt x) - 1) - 1) := by
  let u : ℝ := Real.sqrt x
  have hu : 0 < u := Real.sqrt_pos.mpr hx
  have hexp_ne : Real.exp (2 * u) - 1 ≠ 0 := by
    have h1 : 1 < Real.exp (2 * u) := Real.one_lt_exp_iff.mpr (by linarith)
    linarith
  have hmulcoth : Real.mulCoth u = u + 2 * u / (Real.exp (2 * u) - 1) := by
    rw [Real.mulCoth_of_ne_zero hu.ne', Real.coth_def, Real.sinh_eq, Real.cosh_eq]
    have hsh : Real.sinh u ≠ 0 := Real.sinh_ne_zero.mpr hu.ne'
    have h2u : Real.exp (2 * u) = Real.exp u ^ 2 := by
      rw [two_mul, Real.exp_add, sq]
    have hexp_ne' : Real.exp u ^ 2 - 1 ≠ 0 := by rwa [← h2u]
    rw [Real.sinh_eq] at hsh
    rw [Real.exp_neg, h2u]
    field_simp [Real.exp_ne_zero u, hsh, hexp_ne']
    ring
  rw [scalarH_of_ne_zero hx.ne', scalarG_of_nonneg hx.le, hmulcoth, one_div_mul_eq_div]

/-- Sharp Bernoulli coefficient bound for the `scalarH` power series:
`|B_{2(n+1)} / (2n+2)! * 4^(n+1)| ≤ (2 / π) / (π^2)^n`. -/
private lemma abs_bernoulli_div_factorial_mul_four_pow_le (n : ℕ) :
    |(_root_.bernoulli (2 * (n + 1)) : ℝ) / ((2 * (n + 1))! : ℝ) * 4 ^ (n + 1)| ≤
      (2 / Real.pi) / (Real.pi ^ 2) ^ n := by
  have hb := Bernoulli.abs_bernoulli_le_factorial (n + 1)
  have hden : (0 : ℝ) < ((2 * (n + 1))! : ℝ) := by positivity
  have hpow : (2 * Real.pi) ^ (2 * (n + 1) - 1) =
      (2 * Real.pi) * (4 * Real.pi ^ 2) ^ n := by
    rw [show 2 * (n + 1) - 1 = 1 + 2 * n by omega, pow_add, pow_one, pow_mul]
    congr 1
    ring
  rw [abs_mul, abs_div, abs_of_pos hden, abs_of_pos (by positivity : (0 : ℝ) < 4 ^ (n + 1))]
  calc
    |(_root_.bernoulli (2 * (n + 1)) : ℝ)| / ((2 * (n + 1))! : ℝ) * 4 ^ (n + 1)
        ≤ (((2 * (n + 1))! : ℝ) / (2 * Real.pi) ^ (2 * (n + 1) - 1)) /
            ((2 * (n + 1))! : ℝ) * 4 ^ (n + 1) := by gcongr
    _ = 4 ^ (n + 1) / (2 * Real.pi) ^ (2 * (n + 1) - 1) := by field_simp [hden.ne']
    _ = (2 / Real.pi) / (Real.pi ^ 2) ^ n := by
      rw [hpow, pow_succ', mul_pow]
      field_simp [Real.pi_pos.ne']
      ring

/-- Convergent Taylor series of `scalarH` on `|x| < π^2`. -/
theorem hasSum_scalarH {x : ℝ} (hx : |x| < Real.pi ^ 2) :
    HasSum
      (fun n : ℕ ↦
        (_root_.bernoulli (2 * (n + 1)) : ℝ) / ((2 * (n + 1))! : ℝ) * 4 ^ (n + 1) * x ^ n)
      (scalarH x) := by
  by_cases hx0 : x = 0
  · subst hx0
    rw [scalarH_zero]
    refine (hasSum_ite_eq 0 (1 / 3 : ℝ)).congr_fun fun n ↦ ?_
    rcases n with _ | n
    · norm_num [_root_.bernoulli_two]
    · simp [pow_succ]
  · have hg := (hasSum_nat_add_iff' 1).mpr (hasSum_scalarG hx)
    rw [Finset.sum_range_one] at hg
    simp only [mul_zero, _root_.bernoulli_zero, Rat.cast_one, Nat.factorial_zero, Nat.cast_one,
      div_one, pow_zero, mul_one] at hg
    have hg' := hg.mul_left x⁻¹
    have hshift : x⁻¹ * (scalarG x - 1) = scalarH x := by
      rw [scalarH_of_ne_zero hx0]
      ring
    rw [hshift] at hg'
    refine hg'.congr_fun fun n ↦ ?_
    rw [pow_succ x n]
    field_simp [hx0]

/-- Continuity of `scalarH` at `0`. -/
theorem continuousAt_scalarH_zero : ContinuousAt scalarH 0 := by
  let c : ℕ → ℝ := fun n ↦
    (_root_.bernoulli (2 * (n + 1)) : ℝ) / ((2 * (n + 1))! : ℝ) * 4 ^ (n + 1)
  have hsum_maj : Summable (fun n : ℕ ↦ (2 / Real.pi) * (1 / Real.pi ^ 2) ^ n) := by
    refine (summable_geometric_of_lt_one (by positivity) ?_).mul_left (2 / Real.pi)
    rw [one_div, inv_lt_one_iff₀]
    right
    nlinarith [Real.pi_gt_three]
  have hcont_tsum : ContinuousOn (fun x : ℝ ↦ ∑' n : ℕ, c n * x ^ n)
      (Metric.closedBall (0 : ℝ) 1) := by
    refine continuousOn_tsum (fun n ↦ by fun_prop) hsum_maj fun n x hx ↦ ?_
    simp only [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at hx
    rw [Real.norm_eq_abs, abs_mul, abs_pow, one_div, inv_pow]
    calc
      |c n| * |x| ^ n ≤ ((2 / Real.pi) / (Real.pi ^ 2) ^ n) * 1 ^ n := by
          gcongr
          exact abs_bernoulli_div_factorial_mul_four_pow_le n
      _ = (2 / Real.pi) * ((Real.pi ^ 2) ^ n)⁻¹ := by rw [one_pow, mul_one, div_eq_mul_inv]
  have heq : Set.EqOn scalarH (fun x : ℝ ↦ ∑' n : ℕ, c n * x ^ n)
      (Metric.closedBall (0 : ℝ) 1) := fun x hx ↦ by
    simp only [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at hx
    have hlt : |x| < Real.pi ^ 2 := by nlinarith [Real.pi_gt_three]
    exact (hasSum_scalarH hlt).tsum_eq.symm
  have hcont_cb : ContinuousOn scalarH (Metric.closedBall (0 : ℝ) 1) :=
    hcont_tsum.congr heq
  exact hcont_cb.continuousAt (Metric.closedBall_mem_nhds 0 zero_lt_one)

/-- Continuity of `scalarH` on `[0, ∞)`. -/
theorem continuousOn_scalarH_Ici : ContinuousOn scalarH (Set.Ici 0) := by
  intro x hx
  rcases eq_or_lt_of_le (Set.mem_Ici.mp hx) with rfl | hx_pos
  · exact continuousAt_scalarH_zero.continuousWithinAt
  · have hg_at : ContinuousAt scalarG x :=
      (continuousOn_scalarG_Ici.mono Set.Ioi_subset_Ici_self).continuousAt
        (isOpen_Ioi.mem_nhds hx_pos)
    have hcont_div : ContinuousAt (fun t : ℝ ↦ (scalarG t - 1) / t) x :=
      (hg_at.sub continuousAt_const).div continuousAt_id hx_pos.ne'
    have hev : scalarH =ᶠ[𝓝 x] fun t : ℝ ↦ (scalarG t - 1) / t := by
      filter_upwards [isOpen_Ioi.mem_nhds hx_pos] with t ht
      exact scalarH_of_ne_zero (Set.mem_Ioi.mp ht).ne'
    exact (hcont_div.congr_of_eventuallyEq hev).continuousWithinAt

/-- Hyperbolic tangent doubling identity `tanh (2 * u) = 2 * tanh u / (1 + tanh u ^ 2)`. -/
theorem tanh_two_mul (u : ℝ) :
    Real.tanh (2 * u) = 2 * Real.tanh u / (1 + Real.tanh u ^ 2) := by
  rw [two_mul, Real.tanh_add]
  ring

/-- Strict positivity of `scalarG (x / 4)` for `0 ≤ x`. -/
theorem scalarG_div_four_pos {x : ℝ} (hx : 0 ≤ x) : 0 < scalarG (x / 4) :=
  scalarG_pos_of_nonneg (by positivity)

/-- Identity `scalarG (x / 4) = 1 + (x / 4) * scalarH (x / 4)` for all `x : ℝ`. -/
theorem scalarG_div_four_eq (x : ℝ) :
    scalarG (x / 4) = 1 + (x / 4) * scalarH (x / 4) :=
  (one_add_mul_scalarH (x / 4)).symm

/-- Doubling functional equation `scalarH x = (1 / 4) * (scalarH (x / 4) + (scalarG (x / 4))⁻¹)`
for `0 ≤ x`. -/
theorem scalarH_double {x : ℝ} (hx : 0 ≤ x) :
    scalarH x = (1 / 4 : ℝ) * (scalarH (x / 4) + (scalarG (x / 4))⁻¹) := by
  rcases eq_or_lt_of_le hx with rfl | hx_pos
  · simp only [zero_div, scalarH_zero, scalarG_zero, inv_one]
    norm_num
  · have hx4 : 0 < x / 4 := by positivity
    let u : ℝ := Real.sqrt (x / 4)
    have hu_pos : 0 < u := Real.sqrt_pos.mpr hx4
    have husq : u ^ 2 = x / 4 := Real.sq_sqrt hx4.le
    have hsqrt_x : Real.sqrt x = 2 * u := by
      rw [show x = 2 ^ 2 * (x / 4) by ring, Real.sqrt_mul (by norm_num),
        Real.sqrt_sq (by norm_num)]
    have htanh_pos : 0 < Real.tanh u := by
      rw [Real.tanh_eq_sinh_div_cosh]
      exact div_pos (Real.sinh_pos_iff.mpr hu_pos) (Real.cosh_pos u)
    have hden_pos : 0 < 1 + Real.tanh u ^ 2 := by positivity
    have hgx : scalarG x = 2 * u / (2 * Real.tanh u / (1 + Real.tanh u ^ 2)) := by
      rw [scalarG_of_pos hx_pos, hsqrt_x, tanh_two_mul]
    have hgx4 : scalarG (x / 4) = u / Real.tanh u :=
      scalarG_of_pos hx4
    have hg_double : scalarG x = scalarG (x / 4) + (x / 4) * (scalarG (x / 4))⁻¹ := by
      rw [hgx, hgx4, ← husq]
      field_simp [htanh_pos.ne', hden_pos.ne', hu_pos.ne']
    rw [scalarH_of_ne_zero hx_pos.ne', scalarH_of_ne_zero hx4.ne', hg_double]
    have hg4_ne : scalarG (x / 4) ≠ 0 := (scalarG_div_four_pos hx).ne'
    field_simp [hx_pos.ne', hx4.ne', hg4_ne]
    ring

end ScalarH

/-! ### 4. Algorithm 2 Horner polynomial and truncation error bounds -/

section HornerH4

/-- Degree-4 Horner polynomial approximation to `scalarH` from Algorithm 2 (`main.tex:558`). -/
noncomputable def hornerH4 (x : ℝ) : ℝ :=
  ((((5 / 66 : ℝ) * (4 ^ 5 / 3628800) * x - (1 / 30 : ℝ) * (4 ^ 4 / 40320)) * x +
    (1 / 42 : ℝ) * (4 ^ 3 / 720)) * x - (1 / 30 : ℝ) * (4 ^ 2 / 24)) * x +
    (1 / 6 : ℝ) * (4 / 2)

/-- Unapplied definitional unfolding of `hornerH4`. -/
theorem hornerH4_def :
    hornerH4 = fun x ↦
      ((((5 / 66 : ℝ) * (4 ^ 5 / 3628800) * x - (1 / 30 : ℝ) * (4 ^ 4 / 40320)) * x +
        (1 / 42 : ℝ) * (4 ^ 3 / 720)) * x - (1 / 30 : ℝ) * (4 ^ 2 / 24)) * x +
        (1 / 6 : ℝ) * (4 / 2) := by
  rfl

/-- Pointwise definitional unfolding of `hornerH4`. -/
theorem hornerH4_apply (x : ℝ) :
    hornerH4 x =
      ((((5 / 66 : ℝ) * (4 ^ 5 / 3628800) * x - (1 / 30 : ℝ) * (4 ^ 4 / 40320)) * x +
        (1 / 42 : ℝ) * (4 ^ 3 / 720)) * x - (1 / 30 : ℝ) * (4 ^ 2 / 24)) * x +
        (1 / 6 : ℝ) * (4 / 2) := by
  rfl

/-- Order-4 truncated Bernoulli Taylor polynomial for `scalarH`. -/
noncomputable def taylorH4Poly : Polynomial ℝ :=
  ∑ m ∈ Finset.range 5,
    ((_root_.bernoulli (2 * (m + 1)) : ℝ) / ((2 * (m + 1))! : ℝ) * 4 ^ (m + 1)) •
      Polynomial.X ^ m

/-- Definitional unfolding of `taylorH4Poly`. -/
theorem taylorH4Poly_def :
    taylorH4Poly =
      ∑ m ∈ Finset.range 5,
        ((_root_.bernoulli (2 * (m + 1)) : ℝ) / ((2 * (m + 1))! : ℝ) * 4 ^ (m + 1)) •
          Polynomial.X ^ m := by
  rfl

private lemma bernoulli_four_eq : _root_.bernoulli 4 = -1 / 30 := by
  rw [_root_.bernoulli_eq_bernoulli'_of_ne_one (by decide), _root_.bernoulli'_four]

private lemma bernoulli_six_eq : _root_.bernoulli 6 = 1 / 42 := by
  have h := _root_.sum_bernoulli 7
  have h3 : _root_.bernoulli 3 = 0 := _root_.bernoulli_eq_zero_of_odd (by decide) (by omega)
  have h5 : _root_.bernoulli 5 = 0 := _root_.bernoulli_eq_zero_of_odd (by decide) (by omega)
  have hc2 : Nat.choose 7 2 = 21 := by decide
  have hc4 : Nat.choose 7 4 = 35 := by decide
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
    _root_.bernoulli_zero, _root_.bernoulli_one, _root_.bernoulli_two,
    h3, bernoulli_four_eq, h5, hc2, hc4] at h
  norm_num at h
  linarith

private lemma bernoulli_eight_eq : _root_.bernoulli 8 = -1 / 30 := by
  have h := _root_.sum_bernoulli 9
  have h3 : _root_.bernoulli 3 = 0 := _root_.bernoulli_eq_zero_of_odd (by decide) (by omega)
  have h5 : _root_.bernoulli 5 = 0 := _root_.bernoulli_eq_zero_of_odd (by decide) (by omega)
  have h7 : _root_.bernoulli 7 = 0 := _root_.bernoulli_eq_zero_of_odd (by decide) (by omega)
  have hc2 : Nat.choose 9 2 = 36 := by decide
  have hc4 : Nat.choose 9 4 = 126 := by decide
  have hc6 : Nat.choose 9 6 = 84 := by decide
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
    _root_.bernoulli_zero, _root_.bernoulli_one, _root_.bernoulli_two,
    h3, bernoulli_four_eq, h5, bernoulli_six_eq, h7, hc2, hc4, hc6] at h
  norm_num at h
  linarith

private lemma bernoulli_ten_eq : _root_.bernoulli 10 = 5 / 66 := by
  have h := _root_.sum_bernoulli 11
  have h3 : _root_.bernoulli 3 = 0 := _root_.bernoulli_eq_zero_of_odd (by decide) (by omega)
  have h5 : _root_.bernoulli 5 = 0 := _root_.bernoulli_eq_zero_of_odd (by decide) (by omega)
  have h7 : _root_.bernoulli 7 = 0 := _root_.bernoulli_eq_zero_of_odd (by decide) (by omega)
  have h9 : _root_.bernoulli 9 = 0 := _root_.bernoulli_eq_zero_of_odd (by decide) (by omega)
  have hc2 : Nat.choose 11 2 = 55 := by decide
  have hc4 : Nat.choose 11 4 = 330 := by decide
  have hc6 : Nat.choose 11 6 = 462 := by decide
  have hc8 : Nat.choose 11 8 = 165 := by decide
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
    _root_.bernoulli_zero, _root_.bernoulli_one, _root_.bernoulli_two,
    h3, bernoulli_four_eq, h5, bernoulli_six_eq, h7, bernoulli_eight_eq, h9,
    hc2, hc4, hc6, hc8] at h
  norm_num at h
  linarith

/-- Exact agreement `hornerH4 x = taylorH4Poly.eval x` for all `x : ℝ`. -/
theorem hornerH4_eq_eval_taylorH4Poly (x : ℝ) : hornerH4 x = taylorH4Poly.eval x := by
  have hf2 : ((2 : ℕ)! : ℝ) = 2 := by exact_mod_cast (by decide : (2 : ℕ)! = 2)
  have hf4 : ((4 : ℕ)! : ℝ) = 24 := by exact_mod_cast (by decide : (4 : ℕ)! = 24)
  have hf6 : ((6 : ℕ)! : ℝ) = 720 := by exact_mod_cast (by decide : (6 : ℕ)! = 720)
  have hf8 : ((8 : ℕ)! : ℝ) = 40320 := by exact_mod_cast (by decide : (8 : ℕ)! = 40320)
  have hf10 : ((10 : ℕ)! : ℝ) = 3628800 := by exact_mod_cast (by decide : (10 : ℕ)! = 3628800)
  rw [hornerH4_apply, taylorH4Poly_def, Polynomial.eval_finsetSum]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Polynomial.eval_smul,
    Polynomial.eval_pow, Polynomial.eval_X, smul_eq_mul]
  rw [_root_.bernoulli_two, bernoulli_four_eq, bernoulli_six_eq, bernoulli_eight_eq,
    bernoulli_ten_eq]
  norm_num [hf2, hf4, hf6, hf8, hf10]
  ring

/-- Parametric truncation error bound for `hornerH4` on `|x| ≤ r < π^2`. -/
theorem abs_scalarH_sub_hornerH4_le {r x : ℝ} (hr0 : 0 ≤ r) (hr : r < Real.pi ^ 2)
    (hx : |x| ≤ r) :
    |scalarH x - hornerH4 x| ≤ 2 * r ^ 5 / (Real.pi ^ 9 * (Real.pi ^ 2 - r)) := by
  let c : ℕ → ℝ := fun n ↦
    (_root_.bernoulli (2 * (n + 1)) : ℝ) / ((2 * (n + 1))! : ℝ) * 4 ^ (n + 1)
  have hx_lt : |x| < Real.pi ^ 2 := lt_of_le_of_lt hx hr
  have htail := (hasSum_nat_add_iff' 5).mpr (hasSum_scalarH hx_lt)
  have hpoly : ∑ m ∈ Finset.range 5, c m * x ^ m = hornerH4 x := by
    rw [hornerH4_eq_eval_taylorH4Poly, taylorH4Poly_def, Polynomial.eval_finsetSum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    simp [c, smul_eq_mul]
  rw [hpoly] at htail
  have hratio_nonneg : 0 ≤ r / Real.pi ^ 2 := div_nonneg hr0 (by positivity)
  have hratio_lt : r / Real.pi ^ 2 < 1 := (div_lt_one (by positivity)).mpr hr
  let C : ℝ := 2 * r ^ 5 / Real.pi ^ 11
  have hgeom : HasSum (fun m : ℕ ↦ C * (r / Real.pi ^ 2) ^ m)
      (C * (1 - r / Real.pi ^ 2)⁻¹) :=
    (hasSum_geometric_of_lt_one hratio_nonneg hratio_lt).mul_left C
  have hbound : ∀ m : ℕ, ‖c (m + 5) * x ^ (m + 5)‖ ≤ C * (r / Real.pi ^ 2) ^ m := by
    intro m
    rw [Real.norm_eq_abs, abs_mul, abs_pow]
    have hcoeff : |c (m + 5)| ≤ (2 / Real.pi) / (Real.pi ^ 2) ^ (m + 5) :=
      abs_bernoulli_div_factorial_mul_four_pow_le (m + 5)
    have hpow : |x| ^ (m + 5) ≤ r ^ (m + 5) := pow_le_pow_left₀ (abs_nonneg x) hx (m + 5)
    calc
      |c (m + 5)| * |x| ^ (m + 5)
          ≤ ((2 / Real.pi) / (Real.pi ^ 2) ^ (m + 5)) * r ^ (m + 5) := by gcongr
      _ = C * (r / Real.pi ^ 2) ^ m := by
        simp only [C]
        rw [div_pow, pow_add, pow_add]
        field_simp [Real.pi_pos.ne']
  have hsumm : Summable (fun m : ℕ ↦ ‖c (m + 5) * x ^ (m + 5)‖) :=
    hgeom.summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hbound
  have hnorm_le : ‖scalarH x - hornerH4 x‖ ≤ C * (1 - r / Real.pi ^ 2)⁻¹ := by
    rw [← htail.tsum_eq, ← hgeom.tsum_eq]
    exact (norm_tsum_le_tsum_norm hsumm).trans
      (hsumm.tsum_le_tsum hbound hgeom.summable)
  rw [Real.norm_eq_abs] at hnorm_le
  refine hnorm_le.trans_eq ?_
  have hpi_sub : Real.pi ^ 2 - r ≠ 0 := sub_ne_zero.mpr hr.ne'
  simp only [C]
  field_simp [Real.pi_pos.ne', hpi_sub]

/-- Explicit scalar truncation error bound `|scalarH x - hornerH4 x| ≤ 10⁻⁵` on `|x| ≤ 1`. -/
theorem abs_scalarH_sub_hornerH4_le_of_abs_le_one {x : ℝ} (hx : |x| ≤ 1) :
    |scalarH x - hornerH4 x| ≤ (1 : ℝ) / 100000 := by
  have hpi2 : (3.14 : ℝ) < Real.pi := Real.pi_gt_d2
  have hpi_sq : (3.14 : ℝ) ^ 2 ≤ Real.pi ^ 2 := pow_le_pow_left₀ (by norm_num) hpi2.le 2
  have hpi_9 : (3.14 : ℝ) ^ 9 ≤ Real.pi ^ 9 := pow_le_pow_left₀ (by norm_num) hpi2.le 9
  have h1_lt : (1 : ℝ) < Real.pi ^ 2 := by
    have : (1 : ℝ) < (3.14 : ℝ) ^ 2 := by norm_num
    linarith
  have h1 := abs_scalarH_sub_hornerH4_le zero_le_one h1_lt hx
  have hsub : (3.14 : ℝ) ^ 2 - 1 ≤ Real.pi ^ 2 - 1 := sub_le_sub_right hpi_sq 1
  have hmul : (3.14 : ℝ) ^ 9 * ((3.14 : ℝ) ^ 2 - 1) ≤ Real.pi ^ 9 * (Real.pi ^ 2 - 1) :=
    mul_le_mul hpi_9 hsub (by norm_num) (by positivity)
  have hden : (200000 : ℝ) ≤ Real.pi ^ 9 * (Real.pi ^ 2 - 1) :=
    (by norm_num : (200000 : ℝ) ≤ (3.14 : ℝ) ^ 9 * ((3.14 : ℝ) ^ 2 - 1)).trans hmul
  calc
    |scalarH x - hornerH4 x|
        ≤ 2 * (1 : ℝ) ^ 5 / (Real.pi ^ 9 * (Real.pi ^ 2 - 1)) := h1
    _ ≤ 2 / 200000 := by gcongr; norm_num
    _ = (1 : ℝ) / 100000 := by norm_num

/-- Explicit Algorithm 2 truncation error bound `|scalarH x - hornerH4 x| ≤ 10⁻¹⁶` on
`|x| ≤ 1 / 256`. -/
theorem abs_scalarH_sub_hornerH4_le_of_abs_le_inv_256 {x : ℝ} (hx : |x| ≤ 1 / 256) :
    |scalarH x - hornerH4 x| ≤ (1 : ℝ) / 10 ^ 16 := by
  have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hpi_sq : (9 : ℝ) ≤ Real.pi ^ 2 := by
    simpa [show (3 : ℝ) ^ 2 = 9 by norm_num] using pow_le_pow_left₀ (by norm_num) hpi3.le 2
  have hpi_9 : (3 : ℝ) ^ 9 ≤ Real.pi ^ 9 := pow_le_pow_left₀ (by norm_num) hpi3.le 9
  have hlt : (1 / 256 : ℝ) < Real.pi ^ 2 := by
    have : (1 / 256 : ℝ) < 9 := by norm_num
    linarith
  have h1 := abs_scalarH_sub_hornerH4_le (by norm_num) hlt hx
  have hsub : (9 : ℝ) - 1 / 256 ≤ Real.pi ^ 2 - 1 / 256 := sub_le_sub_right hpi_sq (1 / 256)
  have hden : (3 : ℝ) ^ 9 * (9 - 1 / 256) ≤ Real.pi ^ 9 * (Real.pi ^ 2 - 1 / 256) :=
    mul_le_mul hpi_9 hsub (by norm_num) (by positivity)
  calc
    |scalarH x - hornerH4 x|
        ≤ 2 * (1 / 256 : ℝ) ^ 5 / (Real.pi ^ 9 * (Real.pi ^ 2 - 1 / 256)) := h1
    _ ≤ 2 * (1 / 256 : ℝ) ^ 5 / ((3 : ℝ) ^ 9 * (9 - 1 / 256)) := by gcongr
    _ ≤ (1 : ℝ) / 10 ^ 16 := by norm_num

/-- Explicit Algorithm 2 truncation error bound `|scalarH x - hornerH4 x| ≤ 10⁻¹⁶` on
`|x| ≤ 3 / 512` (covering the `j₀ = 4`, `j < 4` regime where `‖4⁻ʲ • X‖² < 2⁻¹⁵`). -/
theorem abs_scalarH_sub_hornerH4_le_of_abs_le_three_div_512 {x : ℝ} (hx : |x| ≤ 3 / 512) :
    |scalarH x - hornerH4 x| ≤ (1 : ℝ) / 10 ^ 16 := by
  have hpi2 : (3.14 : ℝ) < Real.pi := Real.pi_gt_d2
  have hpi_sq : (3.14 : ℝ) ^ 2 ≤ Real.pi ^ 2 := pow_le_pow_left₀ (by norm_num) hpi2.le 2
  have hpi_9 : (3.14 : ℝ) ^ 9 ≤ Real.pi ^ 9 := pow_le_pow_left₀ (by norm_num) hpi2.le 9
  have hlt : (3 / 512 : ℝ) < Real.pi ^ 2 := by
    have : (3 / 512 : ℝ) < (3.14 : ℝ) ^ 2 := by norm_num
    linarith
  have h1 := abs_scalarH_sub_hornerH4_le (by norm_num) hlt hx
  have hsub : (3.14 : ℝ) ^ 2 - 3 / 512 ≤ Real.pi ^ 2 - 3 / 512 :=
    sub_le_sub_right hpi_sq (3 / 512)
  have hden : (3.14 : ℝ) ^ 9 * ((3.14 : ℝ) ^ 2 - 3 / 512) ≤
      Real.pi ^ 9 * (Real.pi ^ 2 - 3 / 512) :=
    mul_le_mul hpi_9 hsub (by norm_num) (by positivity)
  calc
    |scalarH x - hornerH4 x|
        ≤ 2 * (3 / 512 : ℝ) ^ 5 / (Real.pi ^ 9 * (Real.pi ^ 2 - 3 / 512)) := h1
    _ ≤ 2 * (3 / 512 : ℝ) ^ 5 / ((3.14 : ℝ) ^ 9 * ((3.14 : ℝ) ^ 2 - 3 / 512)) := by gcongr
    _ ≤ (1 : ℝ) / 10 ^ 16 := by norm_num

/-- Explicit Algorithm 2 truncation error bound `|scalarH x - hornerH4 x| ≤ 10⁻¹⁴` on
`|x| ≤ 1 / 64` (covering the `j₀ = 4`, `j ≥ 4` regime where `j` squarings contract the error by
`(1 / 4)^j ≤ 1 / 256`). -/
theorem abs_scalarH_sub_hornerH4_le_of_abs_le_inv_64 {x : ℝ} (hx : |x| ≤ 1 / 64) :
    |scalarH x - hornerH4 x| ≤ (1 : ℝ) / 10 ^ 14 := by
  have hpi2 : (3.14 : ℝ) < Real.pi := Real.pi_gt_d2
  have hpi_sq : (3.14 : ℝ) ^ 2 ≤ Real.pi ^ 2 := pow_le_pow_left₀ (by norm_num) hpi2.le 2
  have hpi_9 : (3.14 : ℝ) ^ 9 ≤ Real.pi ^ 9 := pow_le_pow_left₀ (by norm_num) hpi2.le 9
  have hlt : (1 / 64 : ℝ) < Real.pi ^ 2 := by
    have : (1 / 64 : ℝ) < (3.14 : ℝ) ^ 2 := by norm_num
    linarith
  have h1 := abs_scalarH_sub_hornerH4_le (by norm_num) hlt hx
  have hsub : (3.14 : ℝ) ^ 2 - 1 / 64 ≤ Real.pi ^ 2 - 1 / 64 :=
    sub_le_sub_right hpi_sq (1 / 64)
  have hden : (3.14 : ℝ) ^ 9 * ((3.14 : ℝ) ^ 2 - 1 / 64) ≤
      Real.pi ^ 9 * (Real.pi ^ 2 - 1 / 64) :=
    mul_le_mul hpi_9 hsub (by norm_num) (by positivity)
  calc
    |scalarH x - hornerH4 x|
        ≤ 2 * (1 / 64 : ℝ) ^ 5 / (Real.pi ^ 9 * (Real.pi ^ 2 - 1 / 64)) := h1
    _ ≤ 2 * (1 / 64 : ℝ) ^ 5 / ((3.14 : ℝ) ^ 9 * ((3.14 : ℝ) ^ 2 - 1 / 64)) := by gcongr
    _ ≤ (1 : ℝ) / 10 ^ 14 := by norm_num

end HornerH4

/-! ### 5. Exponential divided difference `expDivDiff` and coupling with `scalarF` -/

section ExpDivDiff

/-- Exponential divided-difference quotient $\frac{a - b}{e^a - e^b}$ for $a \ne b$, extended
smoothly on the diagonal $a = b$ by $e^{-a}$. -/
noncomputable def expDivDiff (a b : ℝ) : ℝ :=
  if a = b then Real.exp (-a) else (a - b) / (Real.exp a - Real.exp b)

/-- Unapplied definitional unfolding of `expDivDiff`. -/
theorem expDivDiff_def :
    expDivDiff = fun a b ↦
      if a = b then Real.exp (-a) else (a - b) / (Real.exp a - Real.exp b) := by
  rfl

/-- Pointwise definitional unfolding of `expDivDiff`. -/
theorem expDivDiff_apply (a b : ℝ) :
    expDivDiff a b = if a = b then Real.exp (-a) else (a - b) / (Real.exp a - Real.exp b) := by
  rfl

/-- Diagonal value `expDivDiff a a = Real.exp (-a)`. -/
@[simp]
theorem expDivDiff_self (a : ℝ) : expDivDiff a a = Real.exp (-a) := by
  simp [expDivDiff_apply]

/-- Off-diagonal quotient formula `expDivDiff a b = (a - b) / (Real.exp a - Real.exp b)`. -/
theorem expDivDiff_of_ne {a b : ℝ} (hab : a ≠ b) :
    expDivDiff a b = (a - b) / (Real.exp a - Real.exp b) := by
  simp [expDivDiff_apply, hab]

/-- Symmetry `expDivDiff a b = expDivDiff b a`. -/
theorem expDivDiff_symm (a b : ℝ) : expDivDiff a b = expDivDiff b a := by
  by_cases hab : a = b
  · subst hab
    rfl
  · rw [expDivDiff_of_ne hab, expDivDiff_of_ne (Ne.symm hab)]
    have hnum : a - b = -(b - a) := by ring
    have hden : Real.exp a - Real.exp b = -(Real.exp b - Real.exp a) := by ring
    rw [hnum, hden, neg_div_neg_eq]

/-- Relation `expDivDiff a b = (dslope Real.exp a b)⁻¹` with `TauCeti` divided differences. -/
theorem expDivDiff_eq_inv_dslope (a b : ℝ) : expDivDiff a b = (dslope Real.exp a b)⁻¹ := by
  by_cases hab : a = b
  · subst hab
    rw [expDivDiff_self, dslope_same, (Real.hasDerivAt_exp a).deriv, Real.exp_neg]
  · rw [expDivDiff_of_ne hab, dslope_of_ne Real.exp (Ne.symm hab), slope_def_field, inv_div]
    have hnum : a - b = -(b - a) := by ring
    have hden : Real.exp a - Real.exp b = -(Real.exp b - Real.exp a) := by ring
    rw [hnum, hden, neg_div_neg_eq]

/-- Strict positivity `0 < expDivDiff a b` for all `a, b : ℝ`. -/
theorem expDivDiff_pos (a b : ℝ) : 0 < expDivDiff a b := by
  rw [expDivDiff_eq_inv_dslope]
  exact inv_pos.mpr (Real.dslope_exp_pos a b)

/-- Diagonal limit `expDivDiff a b → Real.exp (-a)` as `b → a` (`main.tex:322`). -/
theorem tendsto_expDivDiff_self (a : ℝ) :
    Tendsto (fun b ↦ expDivDiff a b) (𝓝 a) (𝓝 (Real.exp (-a))) := by
  have hcont_dslope : Continuous fun b : ℝ ↦ dslope Real.exp a b :=
    (Real.contDiff_dslope_exp 0).continuous.comp (continuous_const.prodMk continuous_id)
  have hinv : Tendsto (fun b : ℝ ↦ (dslope Real.exp a b)⁻¹) (𝓝 a)
      (𝓝 (dslope Real.exp a a)⁻¹) :=
    ((hcont_dslope.continuousAt (x := a)).inv₀ (Real.dslope_exp_pos a a).ne').tendsto
  rw [dslope_same, (Real.hasDerivAt_exp a).deriv, ← Real.exp_neg] at hinv
  refine hinv.congr fun b ↦ ?_
  exact (expDivDiff_eq_inv_dslope a b).symm

/-- Key algebraic coupling identity linking the rotational term, `scalarF`, and `expDivDiff`
(`main.tex:312-320`):
`(a - b) * ((g - g') / 2) - 2 * scalarF (a - b) * ((g + g') / 2) =`
`-(expDivDiff a b * (Real.exp b * g + Real.exp a * g'))`. -/
theorem scalarF_expDivDiff_identity (a b g g' : ℝ) :
    (a - b) * ((g - g') / 2) - 2 * scalarF (a - b) * ((g + g') / 2) =
      -(expDivDiff a b * (Real.exp b * g + Real.exp a * g')) := by
  by_cases hab : a = b
  · subst hab
    simp only [sub_self, zero_mul, scalarF_zero, expDivDiff_self, zero_sub]
    have hexp : Real.exp (-a) * Real.exp a = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    linear_combination (g + g') * hexp
  · have hsub_ne : a - b ≠ 0 := sub_ne_zero.mpr hab
    have hexp_ne : Real.exp a - Real.exp b ≠ 0 :=
      sub_ne_zero.mpr (Real.exp_injective.ne hab)
    have hsum_pos : Real.exp a + Real.exp b ≠ 0 := by positivity
    have hmid1 : (a + b) / 2 + (a - b) / 2 = a := by ring
    have hmid2 : (a + b) / 2 - (a - b) / 2 = b := by ring
    have ha : Real.exp ((a + b) / 2) * Real.exp ((a - b) / 2) = Real.exp a := by
      rw [← Real.exp_add, hmid1]
    have hb : Real.exp ((a + b) / 2) * Real.exp (-((a - b) / 2)) = Real.exp b := by
      rw [← Real.exp_add, ← sub_eq_add_neg, hmid2]
    have hsin : 2 * Real.exp ((a + b) / 2) * Real.sinh ((a - b) / 2) =
        Real.exp a - Real.exp b := by
      rw [Real.sinh_eq]
      calc
        2 * Real.exp ((a + b) / 2) *
            ((Real.exp ((a - b) / 2) - Real.exp (-((a - b) / 2))) / 2)
            = Real.exp ((a + b) / 2) * Real.exp ((a - b) / 2) -
              Real.exp ((a + b) / 2) * Real.exp (-((a - b) / 2)) := by ring
        _ = Real.exp a - Real.exp b := by rw [ha, hb]
    have hcos : 2 * Real.exp ((a + b) / 2) * Real.cosh ((a - b) / 2) =
        Real.exp a + Real.exp b := by
      rw [Real.cosh_eq]
      calc
        2 * Real.exp ((a + b) / 2) *
            ((Real.exp ((a - b) / 2) + Real.exp (-((a - b) / 2))) / 2)
            = Real.exp ((a + b) / 2) * Real.exp ((a - b) / 2) +
              Real.exp ((a + b) / 2) * Real.exp (-((a - b) / 2)) := by ring
        _ = Real.exp a + Real.exp b := by rw [ha, hb]
    have htanh : Real.tanh ((a - b) / 2) =
        (Real.exp a - Real.exp b) / (Real.exp a + Real.exp b) := by
      rw [Real.tanh_eq_sinh_div_cosh, ← hsin, ← hcos]
      have hmid_ne : Real.exp ((a + b) / 2) ≠ 0 := Real.exp_ne_zero _
      have hch_ne : Real.cosh ((a - b) / 2) ≠ 0 := (Real.cosh_pos _).ne'
      field_simp [hmid_ne, hch_ne]
    rw [scalarF_of_ne_zero hsub_ne, expDivDiff_of_ne hab, htanh]
    field_simp [hexp_ne, hsum_pos]
    ring

end ExpDivDiff

end Papers.arxiv_2308_09394
