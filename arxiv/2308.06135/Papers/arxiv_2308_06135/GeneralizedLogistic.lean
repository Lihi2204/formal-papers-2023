module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from:
G. Dattoli and R. Garra, "A note on differential equations of logistic type",
arXiv:2308.06135 (v1), https://arxiv.org/abs/2308.06135.
Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in
Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Generalized Logistic Functions and Characteristic Eigenfunction Equations

This module formalizes Section 2 ("Generalized Logistic") of G. Dattoli and R. Garra,
*A note on differential equations of logistic type* (`arXiv:2308.06135v1`), in Lean with
standard axioms.

## Main declarations

- **Richards' higher-order generalized logistic**:
  - `Papers.arxiv_2308_06135.richardsLogisticFn`, `richardsLogisticFn_pos`,
    `richardsLogisticFn_rpow`, `mul_exp_eq_of_richardsLogisticFn`
  - `hasDerivAt_richardsLogisticFn`, `deriv_richardsLogisticFn`,
    `deriv_richardsLogisticFn_of_nonneg`
- **Birch's forestry generalized logistic**:
  - `Papers.arxiv_2308_06135.birchLogisticFn`, `birchLogisticFn_sub_rpow`,
    `mul_exp_eq_of_birchLogisticFn`
  - `hasDerivAt_birchLogisticFn`, `deriv_birchLogisticFn`, `deriv_birchLogisticFn_of_pos`
- **Logistic Characteristic (LC) general second-order eigenfunction framework**:
  - `Papers.arxiv_2308_06135.charLogisticFn`, `charLogisticFn_pos`, `mul_char_eq_one_sub_div`
  - `Papers.arxiv_2308_06135.logDerivReal`, `logDerivReal_eq_div`
  - `Papers.arxiv_2308_06135.charLogisticFn_secondOrder_ode`
- **Hyperbolic-cosine generalized logistic**:
  - `Papers.arxiv_2308_06135.coshLogisticFn`, `coshLogisticFn_eq_charLogisticFn`,
    `coshLogisticFn_pos`
  - `coshLogisticFn_ode`, `coshLogisticFn_ode_of_nonneg`
- **Two-exponential logistic characteristic and governing equations**:
  - `Papers.arxiv_2308_06135.biExpChar`, `Papers.arxiv_2308_06135.biExpLogisticFn`,
    `biExpLogisticFn_eq_charLogisticFn`, `biExpLogisticFn_pos`
  - `biExpChar_eigen_ode`, `biExpLogisticFn_ratio_ode`
  - `biExpLogisticFn_ode`, `biExpLogisticFn_ode_of_nonneg`, `not_biExpLogisticFn_paper_ode`

## Source correspondence

- Section 2, Eq. (2.1) & Eq. (2.2) (lines 112–118, 127): `richardsLogisticFn`,
  `mul_exp_eq_of_richardsLogisticFn`, `hasDerivAt_richardsLogisticFn`,
  `deriv_richardsLogisticFn`, `deriv_richardsLogisticFn_of_nonneg`.
- Section 2, Eq. (2.3) & Eq. (2.4) (lines 120–127): `birchLogisticFn`,
  `mul_exp_eq_of_birchLogisticFn`, `hasDerivAt_birchLogisticFn`, `deriv_birchLogisticFn`,
  `deriv_birchLogisticFn_of_pos`.
- Section 2, Eq. (2.5) (`\label{gen}`, lines 129–136, 145, 165, 176): `charLogisticFn`,
  `mul_char_eq_one_sub_div`, `logDerivReal`, `logDerivReal_eq_div`,
  `charLogisticFn_secondOrder_ode`.
- Section 2, Eq. (2.6) (`\label{cos}`, lines 137–148): `coshLogisticFn`, `coshLogisticFn_ode`,
  `coshLogisticFn_ode_of_nonneg`.
- Section 2, Eqs. (2.7)–(2.11) (`\label{expsu}`, `(2.9)`, `(2.10)`, lines 150–177): `biExpChar`,
  `biExpLogisticFn`, `biExpChar_eigen_ode`,
  `biExpLogisticFn_ratio_ode`, `biExpLogisticFn_ode`, `biExpLogisticFn_ode_of_nonneg`,
  `not_biExpLogisticFn_paper_ode`.

## Formalization Notes

In `arXiv:2308.06135v1`, Section 2, Eq. (2.11) (`\label{cos1}`, line 172), there is a sign
discrepancy on the right-hand side when passing from Eq. (2.10) (line 168) to the differential
equation in $Z$. Because $\frac{d}{dx}\frac{1 - Z}{Z} = -\frac{Z'}{Z^2}$ and
$\frac{d^2}{dx^2}\frac{1 - Z}{Z} = -\frac{Z''}{Z^2} + 2\frac{(Z')^2}{Z^3}$, multiplying
Eq. (2.10), whose right-hand side is $-r_1 r_2 \frac{1 - Z}{Z}$, by $-Z^2$ cancels the minus sign
and yields
$$Z'' + (r_1 + r_2) Z' - 2 f(Z) Z' = r_1 r_2 (1 - Z) Z$$
with $+r_1 r_2 (1 - Z) Z$ rather than $-r_1 r_2 (1 - Z) Z$ (in contrast to Eq. (2.6)
`\label{cos}`, where the eigenvalue of $\frac{d^2}{dx^2}$ on $\cosh(r x)$ is $+r^2$ so
multiplication by $-Z^2$ produces $-r^2 (1 - Z) Z$). The repaired identity is proved in
`biExpLogisticFn_ode` and `biExpLogisticFn_ode_of_nonneg`, and `not_biExpLogisticFn_paper_ode`
exhibits a smooth, strictly positive, strictly decreasing two-exponential characteristic for
which the literal sign in Eq. (2.11) does not hold.
-/

@[expose] public section

open Filter Topology

noncomputable section

namespace Papers.arxiv_2308_06135

/-! ### 1. Richards' higher-order generalized logistic -/

/-- Richards' higher-order generalized logistic function
$\tilde{F}(x) = \left(\frac{1}{1 + \mu e^{-n r x}}\right)^{1 / n}$ with real exponent parameter
$n$, scale parameter $\mu$, and growth rate $r$. -/
def richardsLogisticFn (n μ r x : ℝ) : ℝ :=
  (1 / (1 + μ * Real.exp (-n * r * x))) ^ (1 / n)

/-- Function-level unfolding of `richardsLogisticFn`. -/
theorem richardsLogisticFn_def (n μ r : ℝ) :
    richardsLogisticFn n μ r = fun x ↦ (1 / (1 + μ * Real.exp (-n * r * x))) ^ (1 / n) :=
  rfl

@[simp, grind =]
theorem richardsLogisticFn_apply (n μ r x : ℝ) :
    richardsLogisticFn n μ r x = (1 / (1 + μ * Real.exp (-n * r * x))) ^ (1 / n) :=
  rfl

/-- Whenever the denominator $1 + \mu e^{-n r x}$ is strictly positive, Richards' generalized
logistic function takes strictly positive values. -/
theorem richardsLogisticFn_pos {n μ r x : ℝ} (hden : 0 < 1 + μ * Real.exp (-n * r * x)) :
    0 < richardsLogisticFn n μ r x :=
  Real.rpow_pos_of_pos (one_div_pos.mpr hden) (1 / n)

/-- Raising `richardsLogisticFn n μ r x` to the power $n \neq 0$ when
$0 < 1 + \mu e^{-n r x}$ recovers $\frac{1}{1 + \mu e^{-n r x}}$. -/
theorem richardsLogisticFn_rpow {n μ r x : ℝ} (hn : n ≠ 0)
    (hden : 0 < 1 + μ * Real.exp (-n * r * x)) :
    richardsLogisticFn n μ r x ^ n = 1 / (1 + μ * Real.exp (-n * r * x)) := by
  have hu : 0 ≤ 1 / (1 + μ * Real.exp (-n * r * x)) := (one_div_pos.mpr hden).le
  rw [richardsLogisticFn_apply, ← Real.rpow_mul hu, one_div_mul_cancel hn, Real.rpow_one]

/-- Enucleation of the exponential term $\mu e^{-n r x}$ in terms of the $n$-th power of
`richardsLogisticFn` when $n \neq 0$ and $0 < 1 + \mu e^{-n r x}$. -/
theorem mul_exp_eq_of_richardsLogisticFn {n μ r x : ℝ} (hn : n ≠ 0)
    (hden : 0 < 1 + μ * Real.exp (-n * r * x)) :
    μ * Real.exp (-n * r * x) =
      (1 - richardsLogisticFn n μ r x ^ n) / richardsLogisticFn n μ r x ^ n := by
  rw [richardsLogisticFn_rpow hn hden]
  generalize Real.exp (-n * r * x) = E at hden ⊢
  have hne : 1 + μ * E ≠ 0 := hden.ne'
  field_simp
  ring

/-- Pointwise Fréchet-derivative form of Richards' growth equation: for $n \neq 0$ and
$0 < 1 + \mu e^{-n r x}$, `richardsLogisticFn n μ r` has derivative
$r \left(1 - \tilde{F}(x)^n\right) \tilde{F}(x)$ at $x$. -/
theorem hasDerivAt_richardsLogisticFn {n μ r x : ℝ} (hn : n ≠ 0)
    (hden : 0 < 1 + μ * Real.exp (-n * r * x)) :
    HasDerivAt (richardsLogisticFn n μ r)
      (r * (1 - richardsLogisticFn n μ r x ^ n) * richardsLogisticFn n μ r x) x := by
  have hlin : HasDerivAt (fun y ↦ -n * r * y) (-n * r) x := by
    simpa only [mul_one] using (hasDerivAt_id' x).const_mul (-n * r)
  have hden_deriv :
      HasDerivAt (fun y ↦ 1 + μ * Real.exp (-n * r * y))
        (μ * (Real.exp (-n * r * x) * (-n * r))) x :=
    (hlin.exp.const_mul μ).const_add 1
  have hquot_deriv :
      HasDerivAt (fun y ↦ 1 / (1 + μ * Real.exp (-n * r * y)))
        (-(μ * (Real.exp (-n * r * x) * (-n * r))) /
          (1 + μ * Real.exp (-n * r * x)) ^ 2) x := by
    simpa only [zero_mul, zero_sub, one_mul] using
      (hasDerivAt_const x (1 : ℝ)).fun_div hden_deriv hden.ne'
  have hu_pos : 0 < 1 / (1 + μ * Real.exp (-n * r * x)) := one_div_pos.mpr hden
  have hrpow_deriv :
      HasDerivAt (richardsLogisticFn n μ r)
        ((-(μ * (Real.exp (-n * r * x) * (-n * r))) /
            (1 + μ * Real.exp (-n * r * x)) ^ 2) * (1 / n) *
          (1 / (1 + μ * Real.exp (-n * r * x))) ^ (1 / n - 1)) x :=
    hquot_deriv.rpow_const (p := 1 / n) (Or.inl hu_pos.ne')
  refine hrpow_deriv.congr_deriv ?_
  rw [Real.rpow_sub hu_pos, Real.rpow_one, richardsLogisticFn_rpow hn hden,
    richardsLogisticFn_apply]
  generalize Real.exp (-n * r * x) = E at hden ⊢
  generalize (1 / (1 + μ * E)) ^ (1 / n) = F
  have hne : 1 + μ * E ≠ 0 := hden.ne'
  field_simp
  ring

/-- Richards' differential equation $\tilde{F}'(x) = r \left(1 - \tilde{F}(x)^n\right) \tilde{F}(x)$
for $n \neq 0$ and $0 < 1 + \mu e^{-n r x}$. -/
theorem deriv_richardsLogisticFn {n μ r x : ℝ} (hn : n ≠ 0)
    (hden : 0 < 1 + μ * Real.exp (-n * r * x)) :
    deriv (richardsLogisticFn n μ r) x =
      r * (1 - richardsLogisticFn n μ r x ^ n) * richardsLogisticFn n μ r x :=
  (hasDerivAt_richardsLogisticFn hn hden).deriv

/-- Global intended-domain specialization of Richards' differential equation when $n \neq 0$ and
$0 \le \mu$, holding for all $r, x \in \mathbb{R}$. -/
theorem deriv_richardsLogisticFn_of_nonneg {n μ r x : ℝ} (hn : n ≠ 0) (hμ : 0 ≤ μ) :
    deriv (richardsLogisticFn n μ r) x =
      r * (1 - richardsLogisticFn n μ r x ^ n) * richardsLogisticFn n μ r x :=
  deriv_richardsLogisticFn hn (by positivity)

/-! ### 2. Birch's forestry generalized logistic -/

/-- Birch's generalized logistic function
$\sigma(x) = \alpha + \left(\frac{\lambda}{\chi + \eta e^{-k x}}\right)^{1 / n}$. -/
def birchLogisticFn (α lam χ η k n x : ℝ) : ℝ :=
  α + (lam / (χ + η * Real.exp (-k * x))) ^ (1 / n)

/-- Function-level unfolding of `birchLogisticFn`. -/
theorem birchLogisticFn_def (α lam χ η k n : ℝ) :
    birchLogisticFn α lam χ η k n =
      fun x ↦ α + (lam / (χ + η * Real.exp (-k * x))) ^ (1 / n) :=
  rfl

@[simp, grind =]
theorem birchLogisticFn_apply (α lam χ η k n x : ℝ) :
    birchLogisticFn α lam χ η k n x =
      α + (lam / (χ + η * Real.exp (-k * x))) ^ (1 / n) :=
  rfl

/-- Raising $\sigma(x) - \alpha$ to the power $n \neq 0$ when
$0 < \frac{\lambda}{\chi + \eta e^{-k x}}$ recovers $\frac{\lambda}{\chi + \eta e^{-k x}}$. -/
theorem birchLogisticFn_sub_rpow {α lam χ η k n x : ℝ} (hn : n ≠ 0)
    (hpos : 0 < lam / (χ + η * Real.exp (-k * x))) :
    (birchLogisticFn α lam χ η k n x - α) ^ n = lam / (χ + η * Real.exp (-k * x)) := by
  rw [birchLogisticFn_apply, add_sub_cancel_left, ← Real.rpow_mul hpos.le,
    one_div_mul_cancel hn, Real.rpow_one]

/-- Enucleation of $\eta e^{-k x}$ from `birchLogisticFn` when $n \neq 0$,
$\chi + \eta e^{-k x} \neq 0$, and $0 < \frac{\lambda}{\chi + \eta e^{-k x}}$. -/
theorem mul_exp_eq_of_birchLogisticFn {α lam χ η k n x : ℝ} (hn : n ≠ 0)
    (hden : χ + η * Real.exp (-k * x) ≠ 0)
    (hpos : 0 < lam / (χ + η * Real.exp (-k * x))) :
    η * Real.exp (-k * x) =
      (lam - χ * (birchLogisticFn α lam χ η k n x - α) ^ n) /
        (birchLogisticFn α lam χ η k n x - α) ^ n := by
  have hlam : lam ≠ 0 := fun h0 ↦ by simp [h0] at hpos
  rw [birchLogisticFn_sub_rpow hn hpos]
  generalize Real.exp (-k * x) = E at hden ⊢
  field_simp
  ring

/-- Pointwise Fréchet-derivative form of Birch's generalized logistic differential equation for
$n \neq 0$, $\lambda \neq 0$, $\chi + \eta e^{-k x} \neq 0$, and
$0 < \frac{\lambda}{\chi + \eta e^{-k x}}$. -/
theorem hasDerivAt_birchLogisticFn {α lam χ η k n x : ℝ} (hn : n ≠ 0) (hlam : lam ≠ 0)
    (hden : χ + η * Real.exp (-k * x) ≠ 0)
    (hpos : 0 < lam / (χ + η * Real.exp (-k * x))) :
    HasDerivAt (birchLogisticFn α lam χ η k n)
      (k / (n * lam) * (lam - χ * (birchLogisticFn α lam χ η k n x - α) ^ n) *
        (birchLogisticFn α lam χ η k n x - α)) x := by
  have hlin : HasDerivAt (fun y ↦ -k * y) (-k) x := by
    simpa only [mul_one] using (hasDerivAt_id' x).const_mul (-k)
  have hden_deriv :
      HasDerivAt (fun y ↦ χ + η * Real.exp (-k * y)) (η * (Real.exp (-k * x) * (-k))) x :=
    (hlin.exp.const_mul η).const_add χ
  have hquot_deriv :
      HasDerivAt (fun y ↦ lam / (χ + η * Real.exp (-k * y)))
        (-(lam * (η * (Real.exp (-k * x) * (-k)))) / (χ + η * Real.exp (-k * x)) ^ 2) x := by
    simpa only [zero_mul, zero_sub] using (hasDerivAt_const x lam).fun_div hden_deriv hden
  have hrpow_deriv :
      HasDerivAt (birchLogisticFn α lam χ η k n)
        ((-(lam * (η * (Real.exp (-k * x) * (-k)))) / (χ + η * Real.exp (-k * x)) ^ 2) *
          (1 / n) * (lam / (χ + η * Real.exp (-k * x))) ^ (1 / n - 1)) x :=
    (hquot_deriv.rpow_const (p := 1 / n) (Or.inl hpos.ne')).const_add α
  refine hrpow_deriv.congr_deriv ?_
  rw [Real.rpow_sub hpos, Real.rpow_one, birchLogisticFn_sub_rpow hn hpos,
    birchLogisticFn_apply, add_sub_cancel_left]
  generalize Real.exp (-k * x) = E at hden ⊢
  generalize (lam / (χ + η * E)) ^ (1 / n) = S
  field_simp
  ring

/-- Birch's generalized logistic differential equation
$\sigma'(x) = \frac{k}{n \lambda} \left[\lambda - \chi (\sigma(x) - \alpha)^n\right]
(\sigma(x) - \alpha)$ for $n \neq 0$, $\lambda \neq 0$, $\chi + \eta e^{-k x} \neq 0$, and
$0 < \frac{\lambda}{\chi + \eta e^{-k x}}$. -/
theorem deriv_birchLogisticFn {α lam χ η k n x : ℝ} (hn : n ≠ 0) (hlam : lam ≠ 0)
    (hden : χ + η * Real.exp (-k * x) ≠ 0)
    (hpos : 0 < lam / (χ + η * Real.exp (-k * x))) :
    deriv (birchLogisticFn α lam χ η k n) x =
      k / (n * lam) * (lam - χ * (birchLogisticFn α lam χ η k n x - α) ^ n) *
        (birchLogisticFn α lam χ η k n x - α) :=
  (hasDerivAt_birchLogisticFn hn hlam hden hpos).deriv

/-- Global intended-domain specialization of Birch's differential equation when $n \neq 0$,
$0 < \lambda$, $0 < \chi$, and $0 \le \eta$, holding for all $\alpha, k, x \in \mathbb{R}$. -/
theorem deriv_birchLogisticFn_of_pos {α lam χ η k n x : ℝ} (hn : n ≠ 0) (hlam : 0 < lam)
    (hχ : 0 < χ) (hη : 0 ≤ η) :
    deriv (birchLogisticFn α lam χ η k n) x =
      k / (n * lam) * (lam - χ * (birchLogisticFn α lam χ η k n x - α) ^ n) *
        (birchLogisticFn α lam χ η k n x - α) := by
  have hden_pos : 0 < χ + η * Real.exp (-k * x) := by positivity
  exact deriv_birchLogisticFn hn hlam.ne' hden_pos.ne' (div_pos hlam hden_pos)

/-! ### 3. Logistic Characteristic (LC) general framework -/

/-- Generalized logistic function $Z(x) = \frac{1}{1 + \mu P(x)}$ associated with a logistic
characteristic function $P : \mathbb{R} \to \mathbb{R}$ and parameter $\mu \in \mathbb{R}$. -/
def charLogisticFn (μ : ℝ) (P : ℝ → ℝ) (x : ℝ) : ℝ :=
  1 / (1 + μ * P x)

/-- Function-level unfolding of `charLogisticFn`. -/
theorem charLogisticFn_def (μ : ℝ) (P : ℝ → ℝ) :
    charLogisticFn μ P = fun x ↦ 1 / (1 + μ * P x) :=
  rfl

@[simp, grind =]
theorem charLogisticFn_apply (μ : ℝ) (P : ℝ → ℝ) (x : ℝ) :
    charLogisticFn μ P x = 1 / (1 + μ * P x) :=
  rfl

/-- When $0 < 1 + \mu P(x)$, the characteristic logistic function $Z(x) = \frac{1}{1 + \mu P(x)}$
is strictly positive. -/
theorem charLogisticFn_pos {μ : ℝ} {P : ℝ → ℝ} {x : ℝ} (hden : 0 < 1 + μ * P x) :
    0 < charLogisticFn μ P x :=
  one_div_pos.mpr hden

/-- Algebraic inversion $\mu P(x) = \frac{1 - Z(x)}{Z(x)}$ for
$Z(x) = \frac{1}{1 + \mu P(x)}$ whenever $1 + \mu P(x) \neq 0$. -/
theorem mul_char_eq_one_sub_div {μ : ℝ} {P : ℝ → ℝ} {x : ℝ} (hden : 1 + μ * P x ≠ 0) :
    μ * P x = (1 - charLogisticFn μ P x) / charLogisticFn μ P x := by
  rw [charLogisticFn_apply]
  field_simp
  ring

/-- Real logarithmic derivative $f(Z)(x) = \frac{d}{dx} \ln(Z(x))$ of a function
$Z : \mathbb{R} \to \mathbb{R}$ at $x$. -/
def logDerivReal (Z : ℝ → ℝ) (x : ℝ) : ℝ :=
  deriv (fun y ↦ Real.log (Z y)) x

/-- Function-level unfolding of `logDerivReal`. -/
theorem logDerivReal_def (Z : ℝ → ℝ) :
    logDerivReal Z = fun x ↦ deriv (fun y ↦ Real.log (Z y)) x :=
  rfl

@[simp, grind =]
theorem logDerivReal_apply (Z : ℝ → ℝ) (x : ℝ) :
    logDerivReal Z x = deriv (fun y ↦ Real.log (Z y)) x :=
  rfl

/-- For a function $Z : \mathbb{R} \to \mathbb{R}$ differentiable at $x$ with $0 < Z(x)$, its
logarithmic derivative equals $\frac{Z'(x)}{Z(x)}$. -/
theorem logDerivReal_eq_div {Z : ℝ → ℝ} {x : ℝ} (hpos : 0 < Z x) (hdiff : DifferentiableAt ℝ Z x) :
    logDerivReal Z x = deriv Z x / Z x :=
  (hdiff.hasDerivAt.log hpos.ne').deriv

private lemma charLogisticFn_ratio_secondOrder_ode {P : ℝ → ℝ} {μ a₂ a₁ δ x : ℝ}
    (hP : ContDiffAt ℝ 2 P x) (hden : 1 + μ * P x ≠ 0)
    (heig : a₂ * deriv (deriv P) x + a₁ * deriv P x = δ * P x) :
    a₂ * deriv (deriv (fun y ↦ (1 - charLogisticFn μ P y) / charLogisticFn μ P y)) x +
        a₁ * deriv (fun y ↦ (1 - charLogisticFn μ P y) / charLogisticFn μ P y) x =
      δ * ((1 - charLogisticFn μ P x) / charLogisticFn μ P x) := by
  have hden_cont : ContinuousAt (fun y ↦ 1 + μ * P y) x :=
    continuousAt_const.add (continuousAt_const.mul hP.continuousAt)
  have hratio_eq :
      (fun y ↦ (1 - charLogisticFn μ P y) / charLogisticFn μ P y) =ᶠ[𝓝 x]
        fun y ↦ μ * P y := by
    filter_upwards [hden_cont.eventually_ne hden] with y hy
    exact (mul_char_eq_one_sub_div hy).symm
  have hd_eq :
      deriv (fun y ↦ (1 - charLogisticFn μ P y) / charLogisticFn μ P y) =ᶠ[𝓝 x]
        fun y ↦ μ * deriv P y := by
    filter_upwards [hratio_eq.eventually_nhds, hP.eventually (by simp)] with y hy hyP
    rw [EventuallyEq.deriv_eq hy, deriv_const_mul μ (hyP.differentiableAt (by simp))]
  have hdP_diff : DifferentiableAt ℝ (deriv P) x :=
    (hP.derivWithin (m := 1) le_rfl).differentiableAt (by simp)
  have h1 :
      deriv (fun y ↦ (1 - charLogisticFn μ P y) / charLogisticFn μ P y) x = μ * deriv P x :=
    hd_eq.self_of_nhds
  have h2 :
      deriv (deriv (fun y ↦ (1 - charLogisticFn μ P y) / charLogisticFn μ P y)) x =
        μ * deriv (deriv P) x := by
    rw [hd_eq.deriv_eq, deriv_const_mul μ hdP_diff]
  calc
    a₂ * deriv (deriv (fun y ↦ (1 - charLogisticFn μ P y) / charLogisticFn μ P y)) x +
        a₁ * deriv (fun y ↦ (1 - charLogisticFn μ P y) / charLogisticFn μ P y) x
      = μ * (a₂ * deriv (deriv P) x + a₁ * deriv P x) := by
          rw [h1, h2]
          ring
    _ = δ * (μ * P x) := by
          rw [heig]
          ring
    _ = δ * ((1 - charLogisticFn μ P x) / charLogisticFn μ P x) := by
          rw [mul_char_eq_one_sub_div hden]

/-- If $P : \mathbb{R} \to \mathbb{R}$ is $C^2$ at $x$ with $0 < 1 + \mu P(x)$ and satisfies the
second-order constant-coefficient eigenfunction relation $a_2 P''(x) + a_1 P'(x) = \delta P(x)$,
then $Z = \frac{1}{1 + \mu P}$ satisfies both the linear eigenfunction equation for
$\frac{1 - Z}{Z}$ and the nonlinear logistic-type equation
$a_2 Z''(x) + a_1 Z'(x) - 2 a_2 f(Z)(x) Z'(x) = -\delta (1 - Z(x)) Z(x)$ at $x$. -/
theorem charLogisticFn_secondOrder_ode {P : ℝ → ℝ} {μ a₂ a₁ δ x : ℝ}
    (hP : ContDiffAt ℝ 2 P x) (hden : 0 < 1 + μ * P x)
    (heig : a₂ * deriv (deriv P) x + a₁ * deriv P x = δ * P x) :
    a₂ * deriv (deriv (fun y ↦ (1 - charLogisticFn μ P y) / charLogisticFn μ P y)) x +
          a₁ * deriv (fun y ↦ (1 - charLogisticFn μ P y) / charLogisticFn μ P y) x =
        δ * ((1 - charLogisticFn μ P x) / charLogisticFn μ P x) ∧
      a₂ * deriv (deriv (charLogisticFn μ P)) x + a₁ * deriv (charLogisticFn μ P) x -
          2 * a₂ * logDerivReal (charLogisticFn μ P) x * deriv (charLogisticFn μ P) x =
        -δ * (1 - charLogisticFn μ P x) * charLogisticFn μ P x := by
  refine ⟨charLogisticFn_ratio_secondOrder_ode hP hden.ne' heig, ?_⟩
  let Z := charLogisticFn μ P
  have hden_cont : ContinuousAt (fun y ↦ 1 + μ * P y) x :=
    continuousAt_const.add (continuousAt_const.mul hP.continuousAt)
  have hZ_hasDeriv_ev :
      ∀ᶠ y in 𝓝 x, HasDerivAt Z (-(μ * deriv P y) / (1 + μ * P y) ^ 2) y := by
    have hpos_ev : ∀ᶠ y in 𝓝 x, 0 < 1 + μ * P y := hden_cont.eventually (Ioi_mem_nhds hden)
    filter_upwards [hpos_ev, hP.eventually (by simp)] with y hy hyP
    have hy_diff : DifferentiableAt ℝ P y := hyP.differentiableAt (by simp)
    have hg_deriv : HasDerivAt (fun z ↦ 1 + μ * P z) (μ * deriv P y) y :=
      (hy_diff.hasDerivAt.const_mul μ).const_add 1
    have hZ_div :
        HasDerivAt (fun z ↦ 1 / (1 + μ * P z)) (-(μ * deriv P y) / (1 + μ * P y) ^ 2) y := by
      simpa only [zero_mul, zero_sub, one_mul] using
        (hasDerivAt_const y (1 : ℝ)).fun_div hg_deriv hy.ne'
    exact hZ_div
  have hZ_hasDeriv : HasDerivAt Z (-(μ * deriv P x) / (1 + μ * P x) ^ 2) x :=
    hZ_hasDeriv_ev.self_of_nhds
  have hdZ_eq : deriv Z =ᶠ[𝓝 x] fun y ↦ -(μ * deriv P y) / (1 + μ * P y) ^ 2 :=
    hZ_hasDeriv_ev.mono fun _ hy ↦ hy.deriv
  have hdP_diff : DifferentiableAt ℝ (deriv P) x :=
    (hP.derivWithin (m := 1) le_rfl).differentiableAt (by simp)
  have hP_diff : DifferentiableAt ℝ P x := hP.differentiableAt (by simp)
  have hg_deriv_x : HasDerivAt (fun y ↦ 1 + μ * P y) (μ * deriv P x) x :=
    (hP_diff.hasDerivAt.const_mul μ).const_add 1
  have hsq_deriv :
      HasDerivAt (fun y ↦ (1 + μ * P y) ^ 2) (2 * (1 + μ * P x) * (μ * deriv P x)) x := by
    simpa only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one] using hg_deriv_x.fun_pow 2
  have hnum_deriv : HasDerivAt (fun y ↦ -(μ * deriv P y)) (-(μ * deriv (deriv P) x)) x :=
    (hdP_diff.hasDerivAt.const_mul μ).fun_neg
  have hddZ_rhs :
      HasDerivAt (fun y ↦ -(μ * deriv P y) / (1 + μ * P y) ^ 2)
        ((-(μ * deriv (deriv P) x) * (1 + μ * P x) ^ 2 -
            -(μ * deriv P x) * (2 * (1 + μ * P x) * (μ * deriv P x))) /
          ((1 + μ * P x) ^ 2) ^ 2) x :=
    hnum_deriv.fun_div hsq_deriv (pow_ne_zero 2 hden.ne')
  have hddZ :
      deriv (deriv Z) x =
        (-(μ * deriv (deriv P) x) * (1 + μ * P x) ^ 2 -
            -(μ * deriv P x) * (2 * (1 + μ * P x) * (μ * deriv P x))) /
          ((1 + μ * P x) ^ 2) ^ 2 := by
    rw [hdZ_eq.deriv_eq, hddZ_rhs.deriv]
  have hdZ : deriv Z x = -(μ * deriv P x) / (1 + μ * P x) ^ 2 := hZ_hasDeriv.deriv
  have hlog : logDerivReal Z x = deriv Z x / Z x :=
    logDerivReal_eq_div (charLogisticFn_pos hden) hZ_hasDeriv.differentiableAt
  have hZx : Z x = 1 / (1 + μ * P x) := rfl
  have hg_ne : 1 + μ * P x ≠ 0 := hden.ne'
  calc
    a₂ * deriv (deriv Z) x + a₁ * deriv Z x - 2 * a₂ * logDerivReal Z x * deriv Z x
      = -μ * (a₂ * deriv (deriv P) x + a₁ * deriv P x) / (1 + μ * P x) ^ 2 := by
          rw [hlog, hddZ, hdZ, hZx]
          field_simp
          ring
    _ = -μ * (δ * P x) / (1 + μ * P x) ^ 2 := by rw [heig]
    _ = -δ * (1 - Z x) * Z x := by
          rw [hZx]
          field_simp
          ring

/-! ### 4. Hyperbolic-cosine generalized logistic -/

/-- Hyperbolic-cosine generalized logistic function
$Z(x) = \frac{1}{1 + \mu \cosh(r x)}$. -/
def coshLogisticFn (μ r x : ℝ) : ℝ :=
  1 / (1 + μ * Real.cosh (r * x))

/-- Function-level unfolding of `coshLogisticFn`. -/
theorem coshLogisticFn_def (μ r : ℝ) :
    coshLogisticFn μ r = fun x ↦ 1 / (1 + μ * Real.cosh (r * x)) :=
  rfl

@[simp, grind =]
theorem coshLogisticFn_apply (μ r x : ℝ) :
    coshLogisticFn μ r x = 1 / (1 + μ * Real.cosh (r * x)) :=
  rfl

/-- `coshLogisticFn μ r` is an instance of `charLogisticFn` with characteristic
$P(x) = \cosh(r x)$. -/
theorem coshLogisticFn_eq_charLogisticFn (μ r : ℝ) :
    coshLogisticFn μ r = charLogisticFn μ (fun x ↦ Real.cosh (r * x)) :=
  rfl

/-- Whenever $0 < 1 + \mu \cosh(r x)$, `coshLogisticFn μ r x` is strictly positive. -/
theorem coshLogisticFn_pos {μ r x : ℝ} (hden : 0 < 1 + μ * Real.cosh (r * x)) :
    0 < coshLogisticFn μ r x :=
  one_div_pos.mpr hden

/-- Second-order nonlinear differential equation
$Z''(x) - 2 f(Z)(x) Z'(x) = -r^2 (1 - Z(x)) Z(x)$ satisfied by
$Z(x) = \frac{1}{1 + \mu \cosh(r x)}$ whenever $0 < 1 + \mu \cosh(r x)$. -/
theorem coshLogisticFn_ode {μ r x : ℝ} (hden : 0 < 1 + μ * Real.cosh (r * x)) :
    deriv (deriv (coshLogisticFn μ r)) x -
        2 * logDerivReal (coshLogisticFn μ r) x * deriv (coshLogisticFn μ r) x =
      -r ^ 2 * (1 - coshLogisticFn μ r x) * coshLogisticFn μ r x := by
  have hd1 : deriv (fun y ↦ Real.cosh (r * y)) = fun y ↦ Real.sinh (r * y) * r := by
    ext y
    have hlin : HasDerivAt (fun z ↦ r * z) r y := by
      simpa only [mul_one] using (hasDerivAt_id' y).const_mul r
    exact hlin.cosh.deriv
  have hd2 : deriv (deriv (fun y ↦ Real.cosh (r * y))) x = r ^ 2 * Real.cosh (r * x) := by
    rw [hd1]
    have hlin : HasDerivAt (fun z ↦ r * z) r x := by
      simpa only [mul_one] using (hasDerivAt_id' x).const_mul r
    rw [(hlin.sinh.mul_const r).deriv]
    ring
  have heig :
      1 * deriv (deriv (fun y ↦ Real.cosh (r * y))) x +
          0 * deriv (fun y ↦ Real.cosh (r * y)) x =
        r ^ 2 * Real.cosh (r * x) := by
    rw [hd2]
    ring
  have hode :=
    (charLogisticFn_secondOrder_ode (P := fun y ↦ Real.cosh (r * y)) (μ := μ)
      (a₂ := 1) (a₁ := 0) (δ := r ^ 2) (x := x) (by fun_prop) hden heig).2
  rw [coshLogisticFn_eq_charLogisticFn]
  linarith

/-- Global intended-domain specialization of the hyperbolic-cosine logistic differential equation
when $0 \le \mu$, holding for all $r, x \in \mathbb{R}$. -/
theorem coshLogisticFn_ode_of_nonneg {μ r x : ℝ} (hμ : 0 ≤ μ) :
    deriv (deriv (coshLogisticFn μ r)) x -
        2 * logDerivReal (coshLogisticFn μ r) x * deriv (coshLogisticFn μ r) x =
      -r ^ 2 * (1 - coshLogisticFn μ r x) * coshLogisticFn μ r x := by
  have hcosh : 0 < Real.cosh (r * x) := Real.cosh_pos (r * x)
  exact coshLogisticFn_ode (by positivity)

/-! ### 5. Two-exponential logistic characteristic and governing equations -/

/-- Two-exponential logistic characteristic
$P(x) = c_1 e^{-r_1 x} + c_2 e^{-r_2 x}$. -/
def biExpChar (c₁ c₂ r₁ r₂ x : ℝ) : ℝ :=
  c₁ * Real.exp (-r₁ * x) + c₂ * Real.exp (-r₂ * x)

/-- Function-level unfolding of `biExpChar`. -/
theorem biExpChar_def (c₁ c₂ r₁ r₂ : ℝ) :
    biExpChar c₁ c₂ r₁ r₂ = fun x ↦ c₁ * Real.exp (-r₁ * x) + c₂ * Real.exp (-r₂ * x) :=
  rfl

@[simp, grind =]
theorem biExpChar_apply (c₁ c₂ r₁ r₂ x : ℝ) :
    biExpChar c₁ c₂ r₁ r₂ x = c₁ * Real.exp (-r₁ * x) + c₂ * Real.exp (-r₂ * x) :=
  rfl

/-- Generalized logistic function
$Z(x) = \frac{1}{1 + \mu (c_1 e^{-r_1 x} + c_2 e^{-r_2 x})}$ with two-exponential logistic
characteristic. -/
def biExpLogisticFn (μ c₁ c₂ r₁ r₂ x : ℝ) : ℝ :=
  1 / (1 + μ * biExpChar c₁ c₂ r₁ r₂ x)

/-- Function-level unfolding of `biExpLogisticFn`. -/
theorem biExpLogisticFn_def (μ c₁ c₂ r₁ r₂ : ℝ) :
    biExpLogisticFn μ c₁ c₂ r₁ r₂ = fun x ↦ 1 / (1 + μ * biExpChar c₁ c₂ r₁ r₂ x) :=
  rfl

@[simp, grind =]
theorem biExpLogisticFn_apply (μ c₁ c₂ r₁ r₂ x : ℝ) :
    biExpLogisticFn μ c₁ c₂ r₁ r₂ x = 1 / (1 + μ * biExpChar c₁ c₂ r₁ r₂ x) :=
  rfl

/-- `biExpLogisticFn μ c₁ c₂ r₁ r₂` is an instance of `charLogisticFn` with characteristic
`biExpChar c₁ c₂ r₁ r₂`. -/
theorem biExpLogisticFn_eq_charLogisticFn (μ c₁ c₂ r₁ r₂ : ℝ) :
    biExpLogisticFn μ c₁ c₂ r₁ r₂ = charLogisticFn μ (biExpChar c₁ c₂ r₁ r₂) :=
  rfl

/-- Whenever $0 < 1 + \mu (c_1 e^{-r_1 x} + c_2 e^{-r_2 x})$, `biExpLogisticFn μ c₁ c₂ r₁ r₂ x`
is strictly positive. -/
theorem biExpLogisticFn_pos {μ c₁ c₂ r₁ r₂ x : ℝ}
    (hden : 0 < 1 + μ * biExpChar c₁ c₂ r₁ r₂ x) :
    0 < biExpLogisticFn μ c₁ c₂ r₁ r₂ x :=
  one_div_pos.mpr hden

private lemma hasDerivAt_biExpChar (c₁ c₂ r₁ r₂ x : ℝ) :
    HasDerivAt (biExpChar c₁ c₂ r₁ r₂)
      (-c₁ * r₁ * Real.exp (-r₁ * x) - c₂ * r₂ * Real.exp (-r₂ * x)) x := by
  have h1 : HasDerivAt (fun y ↦ -r₁ * y) (-r₁) x := by
    simpa only [mul_one] using (hasDerivAt_id' x).const_mul (-r₁)
  have h2 : HasDerivAt (fun y ↦ -r₂ * y) (-r₂) x := by
    simpa only [mul_one] using (hasDerivAt_id' x).const_mul (-r₂)
  have hsum :
      HasDerivAt (biExpChar c₁ c₂ r₁ r₂)
        (c₁ * (Real.exp (-r₁ * x) * -r₁) + c₂ * (Real.exp (-r₂ * x) * -r₂)) x :=
    (h1.exp.const_mul c₁).fun_add (h2.exp.const_mul c₂)
  refine hsum.congr_deriv ?_
  ring

private lemma contDiff_biExpChar {n : WithTop ℕ∞} (c₁ c₂ r₁ r₂ : ℝ) :
    ContDiff ℝ n (biExpChar c₁ c₂ r₁ r₂) := by
  rw [biExpChar_def]
  fun_prop

/-- Second-order constant-coefficient linear eigenfunction equation
$P''(x) + (r_1 + r_2) P'(x) = -r_1 r_2 P(x)$ for $P = \mathrm{biExpChar}(c_1, c_2, r_1, r_2)$. -/
theorem biExpChar_eigen_ode (c₁ c₂ r₁ r₂ x : ℝ) :
    deriv (deriv (biExpChar c₁ c₂ r₁ r₂)) x +
        (r₁ + r₂) * deriv (biExpChar c₁ c₂ r₁ r₂) x =
      -r₁ * r₂ * biExpChar c₁ c₂ r₁ r₂ x := by
  have hd1 :
      deriv (biExpChar c₁ c₂ r₁ r₂) =
        fun y ↦ -c₁ * r₁ * Real.exp (-r₁ * y) - c₂ * r₂ * Real.exp (-r₂ * y) := by
    ext y
    exact (hasDerivAt_biExpChar c₁ c₂ r₁ r₂ y).deriv
  have hd2 :
      deriv (deriv (biExpChar c₁ c₂ r₁ r₂)) x =
        c₁ * r₁ ^ 2 * Real.exp (-r₁ * x) + c₂ * r₂ ^ 2 * Real.exp (-r₂ * x) := by
    rw [hd1]
    have h1 : HasDerivAt (fun y ↦ -r₁ * y) (-r₁) x := by
      simpa only [mul_one] using (hasDerivAt_id' x).const_mul (-r₁)
    have h2 : HasDerivAt (fun y ↦ -r₂ * y) (-r₂) x := by
      simpa only [mul_one] using (hasDerivAt_id' x).const_mul (-r₂)
    have hsum := ((h1.exp.const_mul (-c₁ * r₁)).fun_sub (h2.exp.const_mul (c₂ * r₂))).deriv
    calc
      deriv (fun y ↦ -c₁ * r₁ * Real.exp (-r₁ * y) - c₂ * r₂ * Real.exp (-r₂ * y)) x
        = -c₁ * r₁ * (Real.exp (-r₁ * x) * -r₁) - c₂ * r₂ * (Real.exp (-r₂ * x) * -r₂) := hsum
      _ = c₁ * r₁ ^ 2 * Real.exp (-r₁ * x) + c₂ * r₂ ^ 2 * Real.exp (-r₂ * x) := by ring
  rw [hd2, (hasDerivAt_biExpChar c₁ c₂ r₁ r₂ x).deriv, biExpChar_apply]
  ring

/-- Linear differential equation
$\left(\frac{d^2}{dx^2} + (r_1 + r_2)\frac{d}{dx}\right)\frac{1 - Z}{Z} =
-r_1 r_2 \frac{1 - Z}{Z}$ satisfied by $Z = \mathrm{biExpLogisticFn}(\mu, c_1, c_2, r_1, r_2)$
whenever $1 + \mu P(x) \neq 0$. -/
theorem biExpLogisticFn_ratio_ode {μ c₁ c₂ r₁ r₂ x : ℝ}
    (hden : 1 + μ * biExpChar c₁ c₂ r₁ r₂ x ≠ 0) :
    deriv (deriv (fun y ↦
          (1 - biExpLogisticFn μ c₁ c₂ r₁ r₂ y) / biExpLogisticFn μ c₁ c₂ r₁ r₂ y)) x +
        (r₁ + r₂) * deriv (fun y ↦
          (1 - biExpLogisticFn μ c₁ c₂ r₁ r₂ y) / biExpLogisticFn μ c₁ c₂ r₁ r₂ y) x =
      -r₁ * r₂ * ((1 - biExpLogisticFn μ c₁ c₂ r₁ r₂ x) / biExpLogisticFn μ c₁ c₂ r₁ r₂ x) := by
  have heig :
      1 * deriv (deriv (biExpChar c₁ c₂ r₁ r₂)) x +
          (r₁ + r₂) * deriv (biExpChar c₁ c₂ r₁ r₂) x =
        (-r₁ * r₂) * biExpChar c₁ c₂ r₁ r₂ x := by
    simpa only [one_mul] using biExpChar_eigen_ode c₁ c₂ r₁ r₂ x
  have hratio :=
    charLogisticFn_ratio_secondOrder_ode (P := biExpChar c₁ c₂ r₁ r₂) (μ := μ)
      (a₂ := 1) (a₁ := r₁ + r₂) (δ := -r₁ * r₂) (x := x)
      (contDiff_biExpChar c₁ c₂ r₁ r₂).contDiffAt hden heig
  rw [biExpLogisticFn_eq_charLogisticFn]
  simpa only [one_mul] using hratio

/-- Nonlinear second-order logistic-type differential equation
$Z''(x) + (r_1 + r_2) Z'(x) - 2 f(Z)(x) Z'(x) = r_1 r_2 (1 - Z(x)) Z(x)$ satisfied by
$Z = \mathrm{biExpLogisticFn}(\mu, c_1, c_2, r_1, r_2)$ whenever
$0 < 1 + \mu (c_1 e^{-r_1 x} + c_2 e^{-r_2 x})$. -/
theorem biExpLogisticFn_ode {μ c₁ c₂ r₁ r₂ x : ℝ}
    (hden : 0 < 1 + μ * biExpChar c₁ c₂ r₁ r₂ x) :
    deriv (deriv (biExpLogisticFn μ c₁ c₂ r₁ r₂)) x +
        (r₁ + r₂) * deriv (biExpLogisticFn μ c₁ c₂ r₁ r₂) x -
        2 * logDerivReal (biExpLogisticFn μ c₁ c₂ r₁ r₂) x *
          deriv (biExpLogisticFn μ c₁ c₂ r₁ r₂) x =
      r₁ * r₂ * (1 - biExpLogisticFn μ c₁ c₂ r₁ r₂ x) *
        biExpLogisticFn μ c₁ c₂ r₁ r₂ x := by
  have heig :
      1 * deriv (deriv (biExpChar c₁ c₂ r₁ r₂)) x +
          (r₁ + r₂) * deriv (biExpChar c₁ c₂ r₁ r₂) x =
        (-r₁ * r₂) * biExpChar c₁ c₂ r₁ r₂ x := by
    simpa only [one_mul] using biExpChar_eigen_ode c₁ c₂ r₁ r₂ x
  have hode :=
    (charLogisticFn_secondOrder_ode (P := biExpChar c₁ c₂ r₁ r₂) (μ := μ)
      (a₂ := 1) (a₁ := r₁ + r₂) (δ := -r₁ * r₂) (x := x)
      (contDiff_biExpChar c₁ c₂ r₁ r₂).contDiffAt hden heig).2
  rw [biExpLogisticFn_eq_charLogisticFn]
  linarith

/-- Global intended-domain specialization of the two-exponential logistic differential equation
when $0 \le \mu$, $0 \le c_1$, and $0 \le c_2$, holding for all $r_1, r_2, x \in \mathbb{R}$. -/
theorem biExpLogisticFn_ode_of_nonneg {μ c₁ c₂ r₁ r₂ x : ℝ} (hμ : 0 ≤ μ) (hc₁ : 0 ≤ c₁)
    (hc₂ : 0 ≤ c₂) :
    deriv (deriv (biExpLogisticFn μ c₁ c₂ r₁ r₂)) x +
        (r₁ + r₂) * deriv (biExpLogisticFn μ c₁ c₂ r₁ r₂) x -
        2 * logDerivReal (biExpLogisticFn μ c₁ c₂ r₁ r₂) x *
          deriv (biExpLogisticFn μ c₁ c₂ r₁ r₂) x =
      r₁ * r₂ * (1 - biExpLogisticFn μ c₁ c₂ r₁ r₂ x) *
        biExpLogisticFn μ c₁ c₂ r₁ r₂ x := by
  have hchar : 0 ≤ biExpChar c₁ c₂ r₁ r₂ x := by
    rw [biExpChar_apply]
    positivity
  exact biExpLogisticFn_ode (by positivity)

/-- Concrete counterexample showing that for $\mu = 1$, $c_1 = c_2 = 1 / 2$, $r_1 = 1$, and
$r_2 = 2$, the characteristic $P(x) = \frac{1}{2} e^{-x} + \frac{1}{2} e^{-2 x}$ is real-analytic
(hence smooth), strictly positive, and strictly decreasing, and $Z = \frac{1}{1 + P}$ takes values
in $(0, 1)$, whereas at $x = 0$ the negated right-hand side $-(1 \cdot 2)(1 - Z(0)) Z(0)$ does not
equal $Z''(0) + (1 + 2) Z'(0) - 2 f(Z)(0) Z'(0)$. -/
theorem not_biExpLogisticFn_paper_ode :
    let P := biExpChar (1 / 2) (1 / 2) 1 2
    let Z := biExpLogisticFn 1 (1 / 2) (1 / 2) 1 2
    ContDiff ℝ ⊤ P ∧
      (∀ x, 0 < P x) ∧
      StrictAnti P ∧
      (∀ x, 0 < Z x ∧ Z x < 1) ∧
      deriv (deriv Z) 0 + (1 + 2) * deriv Z 0 - 2 * logDerivReal Z 0 * deriv Z 0 ≠
        -(1 * 2) * (1 - Z 0) * Z 0 := by
  let P := biExpChar (1 / 2) (1 / 2) 1 2
  let Z := biExpLogisticFn 1 (1 / 2) (1 / 2) 1 2
  have hP_pos : ∀ x, 0 < P x := fun x ↦ by
    change 0 < biExpChar (1 / 2) (1 / 2) 1 2 x
    rw [biExpChar_apply]
    positivity
  have hP_anti : StrictAnti P := fun x y hxy ↦ by
    change biExpChar (1 / 2) (1 / 2) 1 2 y < biExpChar (1 / 2) (1 / 2) 1 2 x
    rw [biExpChar_apply, biExpChar_apply]
    have he1 : Real.exp (-1 * y) < Real.exp (-1 * x) :=
      Real.exp_lt_exp.mpr (by linarith)
    have he2 : Real.exp (-2 * y) < Real.exp (-2 * x) :=
      Real.exp_lt_exp.mpr (by linarith)
    linarith
  have hZ_bounds : ∀ x, 0 < Z x ∧ Z x < 1 := fun x ↦ by
    have hPx : 0 < P x := hP_pos x
    change 0 < biExpLogisticFn 1 (1 / 2) (1 / 2) 1 2 x ∧
      biExpLogisticFn 1 (1 / 2) (1 / 2) 1 2 x < 1
    rw [biExpLogisticFn_apply]
    change 0 < 1 / (1 + 1 * P x) ∧ 1 / (1 + 1 * P x) < 1
    exact ⟨one_div_pos.mpr (by linarith), div_lt_one (by linarith) |>.mpr (by linarith)⟩
  have hZ_ode :
      deriv (deriv Z) 0 + (1 + 2) * deriv Z 0 - 2 * logDerivReal Z 0 * deriv Z 0 =
        1 * 2 * (1 - Z 0) * Z 0 :=
    biExpLogisticFn_ode_of_nonneg (by norm_num) (by norm_num) (by norm_num)
  have hZ0 : Z 0 = 1 / 2 := by
    change biExpLogisticFn 1 (1 / 2) (1 / 2) 1 2 0 = 1 / 2
    rw [biExpLogisticFn_apply, biExpChar_apply]
    norm_num
  refine ⟨contDiff_biExpChar (1 / 2) (1 / 2) 1 2, hP_pos, hP_anti, hZ_bounds, ?_⟩
  rw [hZ_ode, hZ0]
  norm_num

end Papers.arxiv_2308_06135

end
