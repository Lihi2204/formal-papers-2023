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

public import TauCeti.Analysis.SpecialFunctions.BesselI

/-!
# Laguerre Derivatives, Tricomi Exponentials, and Laguerre Logistic Equations

This module develops the real-variable calculus of the Laguerre differential operators
$${}_L\widehat{D}_x = \frac{d}{dx}\, x \frac{d}{dx}, \qquad
  {}_L\widehat{D}_{x,\nu} = \frac{d}{dx}\, x \frac{d}{dx} + \nu \frac{d}{dx},$$
the Tricomi-Laguerre exponential functions
$$e_0(x) = \sum_{k=0}^{\infty} \frac{x^k}{(k!)^2}, \qquad
  e_\nu(x) = \sum_{r=0}^{\infty} \frac{x^r}{r!\,\Gamma(\nu + r + 1)},$$
their eigenvalue equations and stretched Korf-type growth equation, and the nonlinear
differential equations satisfied by the associated Laguerre-type logistic functions
$$Z(x) = \frac{1}{1 + \mu\,[e_0(\lambda x)]^{-1}}, \qquad
  Z_\nu(x) = \frac{1}{1 + \mu\,[e_\nu(\lambda x)]^{-1}}.$$

## Main declarations

* `Papers.arxiv_2308_06135.laguerreDeriv`, `Papers.arxiv_2308_06135.genLaguerreDeriv` — the
  Laguerre derivative $(d/dx)(x\, dg/dx)$ and generalized Laguerre derivative
  $(d/dx)(x\, dg/dx) + \nu\, dg/dx$, with second-derivative expansions (`laguerreDeriv_eq_add`,
  `genLaguerreDeriv_eq_add`) and Leibniz-defect product rules (`laguerreDeriv_mul`,
  `genLaguerreDeriv_mul`).
* `Papers.arxiv_2308_06135.tricomiExp0`, `Papers.arxiv_2308_06135.tricomiExp` — the $0$-th and
  $\nu$-th order Tricomi (Laguerre exponential) power series, unconditional summability and
  `HasSum` theorems, modified Bessel identity `tricomiExp0_eq_besselI`, derivatives
  `hasDerivAt_tricomiExp` and `hasDerivAt_tricomiExp0`, smoothness `contDiff_tricomiExp` and
  `contDiff_tricomiExp0`, positivity on $[0, \infty)$, and non-inversion witness
  `tricomiExp0_inv_ne_neg_at_one`.
* `laguerreDeriv_tricomiExp0_mul`, `genLaguerreDeriv_tricomiExp_mul` — the Laguerre eigenvalue
  equations for $e_0(rx)$ and $e_\nu(rx)$.
* `Papers.arxiv_2308_06135.stretchedTricomiExp`, `stretchedTricomiExp_ode` — the stretched
  Laguerre exponential $N(t) = e_0(\lambda t^\alpha)$ and its Korf-type differential equation on
  $(0, \infty)$.
* `Papers.arxiv_2308_06135.laguerreLogisticFn`,
  `Papers.arxiv_2308_06135.genLaguerreLogisticFn`,
  `Papers.arxiv_2308_06135.laguerreLogisticCoeff`,
  `Papers.arxiv_2308_06135.laguerreCarryingFn`,
  `Papers.arxiv_2308_06135.genLaguerreCarryingFn` — the Laguerre logistic functions in canonical
  and carrying-capacity parameterizations together with the logarithmic-derivative coefficient
  $f(Z, x) = -2x\, \frac{d}{dx}\ln(1 - Z(x))$.
* `laguerreLogisticFn_ode`, `laguerreLogisticFn_ode_of_nonneg`, `genLaguerreLogisticFn_ode`,
  `genLaguerreLogisticFn_ode_of_nonneg` — the nonlinear Laguerre logistic differential equations
  under explicit local domain guards and unconditionally on the half-line $x \ge 0$ for $\mu > 0$,
  $\lambda \ge 0$, and $\nu > -1$.

## Source correspondence

* Section 3, line 187 (`_L \widehat{D}_x`): `laguerreDeriv`, `laguerreDeriv_eq_add`.
* Section 3, eq. `(3.1)`: `tricomiExp0`, `hasSum_tricomiExp0`,
  `tricomiExp0_eq_besselI`.
* Section 3, eq. `(3.2)`: `laguerreDeriv_tricomiExp0_mul`.
* Section 3, eq. `(3.3)`: `stretchedTricomiExp`, `stretchedTricomiExp_ode`.
* Section 3, eq. `(3.4)` and line 209: `laguerreLogisticFn`,
  `tricomiExp0_inv_ne_neg_at_one`.
* Section 3, Figure 2 caption (lines 217–218): `laguerreCarryingFn`, `genLaguerreCarryingFn`,
  `laguerreCarryingFn_eq_mul`, `genLaguerreCarryingFn_eq_mul`.
* Section 3, eqs. `(3.5)`–`(3.9)` and Theorem 3.1
  (lines 224–257): `laguerreDeriv_mul`, `laguerreLogisticCoeff`, `laguerreLogisticFn_ode`,
  `laguerreLogisticFn_ode_of_nonneg`.
* Section 3, eq. `(3.10)` and lines 264–266: `tricomiExp`, `hasSum_tricomiExp`, `genLaguerreDeriv`,
  `genLaguerreDeriv_tricomiExp_mul`, `genLaguerreDeriv_mul`.
* Section 3, eqs. `(3.11)`–`(3.12)` and Theorem 3.2 (lines 270–281): `genLaguerreLogisticFn`,
  `genLaguerreLogisticFn_ode`, `genLaguerreLogisticFn_ode_of_nonneg`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter Set
open scoped Nat Topology ContDiff

namespace Papers.arxiv_2308_06135

/-! ### Laguerre differential operators -/

/-- The Laguerre differential operator ${}_L\widehat{D}_x g(x) = \frac{d}{dx}(x g'(x))$ acting on a
real-valued function of one real variable. -/
noncomputable def laguerreDeriv (g : ℝ → ℝ) (x : ℝ) : ℝ :=
  deriv (fun y ↦ y * deriv g y) x

/-- Unfolds `laguerreDeriv` to $\frac{d}{dx}(y \mapsto y g'(y))$ at $x$. -/
theorem laguerreDeriv_def (g : ℝ → ℝ) (x : ℝ) :
    laguerreDeriv g x = deriv (fun y ↦ y * deriv g y) x :=
  rfl

@[simp, grind =]
theorem laguerreDeriv_apply (g : ℝ → ℝ) (x : ℝ) :
    laguerreDeriv g x = deriv (fun y ↦ y * deriv g y) x :=
  rfl

/-- The Laguerre derivative of a constant function vanishes everywhere. -/
theorem laguerreDeriv_const (c x : ℝ) : laguerreDeriv (fun _ ↦ c) x = 0 := by
  simp

/-- Local congruence for `laguerreDeriv`: if two functions agree on a neighborhood of $x$, their
Laguerre derivatives at $x$ coincide. -/
theorem laguerreDeriv_congr_nhds {f g : ℝ → ℝ} {x : ℝ} (h : f =ᶠ[𝓝 x] g) :
    laguerreDeriv f x = laguerreDeriv g x := by
  have hderiv : (fun y ↦ y * deriv f y) =ᶠ[𝓝 x] (fun y ↦ y * deriv g y) := by
    filter_upwards [h.eventuallyEq_nhds] with y hy
    rw [hy.deriv_eq]
  exact hderiv.deriv_eq

/-- Adding a constant to $g$ leaves its Laguerre derivative unchanged. -/
theorem laguerreDeriv_add_const (g : ℝ → ℝ) (c x : ℝ) :
    laguerreDeriv (fun y ↦ g y + c) x = laguerreDeriv g x := by
  simp only [laguerreDeriv_apply, deriv_add_const']

/-- The generalized Laguerre differential operator
${}_L\widehat{D}_{x,\nu} g(x) = \frac{d}{dx}(x g'(x)) + \nu g'(x)$ of real order $\nu$. -/
noncomputable def genLaguerreDeriv (ν : ℝ) (g : ℝ → ℝ) (x : ℝ) : ℝ :=
  deriv (fun y ↦ y * deriv g y) x + ν * deriv g x

/-- Unfolds `genLaguerreDeriv` to $\frac{d}{dx}(y \mapsto y g'(y)) + \nu g'(x)$. -/
theorem genLaguerreDeriv_def (ν : ℝ) (g : ℝ → ℝ) (x : ℝ) :
    genLaguerreDeriv ν g x = deriv (fun y ↦ y * deriv g y) x + ν * deriv g x :=
  rfl

@[simp, grind =]
theorem genLaguerreDeriv_apply (ν : ℝ) (g : ℝ → ℝ) (x : ℝ) :
    genLaguerreDeriv ν g x = deriv (fun y ↦ y * deriv g y) x + ν * deriv g x :=
  rfl

/-- Expresses `genLaguerreDeriv` in terms of `laguerreDeriv` plus the first-order drift term
$\nu g'(x)$. -/
theorem genLaguerreDeriv_eq_laguerreDeriv_add (ν : ℝ) (g : ℝ → ℝ) (x : ℝ) :
    genLaguerreDeriv ν g x = laguerreDeriv g x + ν * deriv g x :=
  rfl

/-- At order $\nu = 0$, the generalized Laguerre derivative reduces to `laguerreDeriv`. -/
@[simp]
theorem genLaguerreDeriv_zero : genLaguerreDeriv 0 = laguerreDeriv := by
  ext g x
  simp

/-- The generalized Laguerre derivative of a constant function vanishes everywhere. -/
theorem genLaguerreDeriv_const (ν c x : ℝ) : genLaguerreDeriv ν (fun _ ↦ c) x = 0 := by
  simp

/-- Local congruence for `genLaguerreDeriv`: if two functions agree on a neighborhood of $x$,
their generalized Laguerre derivatives at $x$ coincide. -/
theorem genLaguerreDeriv_congr_nhds {ν : ℝ} {f g : ℝ → ℝ} {x : ℝ} (h : f =ᶠ[𝓝 x] g) :
    genLaguerreDeriv ν f x = genLaguerreDeriv ν g x := by
  rw [genLaguerreDeriv_eq_laguerreDeriv_add, genLaguerreDeriv_eq_laguerreDeriv_add,
    laguerreDeriv_congr_nhds h, h.deriv_eq]

/-- Adding a constant to $g$ leaves its generalized Laguerre derivative unchanged. -/
theorem genLaguerreDeriv_add_const (ν : ℝ) (g : ℝ → ℝ) (c x : ℝ) :
    genLaguerreDeriv ν (fun y ↦ g y + c) x = genLaguerreDeriv ν g x := by
  simp only [genLaguerreDeriv_apply, deriv_add_const']

/-- When $g'$ is differentiable at $x$, the Laguerre derivative expands as
$x g''(x) + g'(x)$. -/
theorem laguerreDeriv_eq_add {g : ℝ → ℝ} {x : ℝ} (hg' : DifferentiableAt ℝ (deriv g) x) :
    laguerreDeriv g x = x * deriv (deriv g) x + deriv g x := by
  have hd : HasDerivAt (fun y ↦ y * deriv g y) (1 * deriv g x + x * deriv (deriv g) x) x :=
    (hasDerivAt_id x).mul hg'.hasDerivAt
  rw [laguerreDeriv_def, hd.deriv]
  ring

/-- When $g'$ is differentiable at $x$, the generalized Laguerre derivative expands as
$x g''(x) + (\nu + 1) g'(x)$. -/
theorem genLaguerreDeriv_eq_add (ν : ℝ) {g : ℝ → ℝ} {x : ℝ}
    (hg' : DifferentiableAt ℝ (deriv g) x) :
    genLaguerreDeriv ν g x = x * deriv (deriv g) x + (ν + 1) * deriv g x := by
  rw [genLaguerreDeriv_eq_laguerreDeriv_add, laguerreDeriv_eq_add hg']
  ring

/-- Product rule with Leibniz defect for `laguerreDeriv`: if $Z$ and $G$ are differentiable on a
neighborhood of $x$ and $Z'$, $G'$ are differentiable at $x$, then
${}_L\widehat{D}_x(ZG)(x) = G(x)\,{}_L\widehat{D}_x Z(x) + Z(x)\,{}_L\widehat{D}_x G(x)
  + 2x\, G'(x) Z'(x)$. -/
theorem laguerreDeriv_mul {Z G : ℝ → ℝ} {x : ℝ}
    (hZ : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ Z y)
    (hG : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ G y)
    (hZ' : DifferentiableAt ℝ (deriv Z) x)
    (hG' : DifferentiableAt ℝ (deriv G) x) :
    laguerreDeriv (fun y ↦ Z y * G y) x =
      G x * laguerreDeriv Z x + Z x * laguerreDeriv G x + 2 * x * deriv G x * deriv Z x := by
  have hZx : DifferentiableAt ℝ Z x := hZ.self_of_nhds
  have hGx : DifferentiableAt ℝ G x := hG.self_of_nhds
  have hev : (fun y ↦ y * deriv (fun w ↦ Z w * G w) y) =ᶠ[𝓝 x]
      (fun y ↦ (y * deriv Z y) * G y + Z y * (y * deriv G y)) := by
    filter_upwards [hZ, hG] with y hZy hGy
    have hmul : HasDerivAt (fun w ↦ Z w * G w) (deriv Z y * G y + Z y * deriv G y) y :=
      hZy.hasDerivAt.mul hGy.hasDerivAt
    rw [hmul.deriv]
    ring
  have hdZ : HasDerivAt (fun y ↦ y * deriv Z y) (laguerreDeriv Z x) x := by
    have h := (hasDerivAt_id x).mul hZ'.hasDerivAt
    rwa [← h.deriv] at h
  have hdG : HasDerivAt (fun y ↦ y * deriv G y) (laguerreDeriv G x) x := by
    have h := (hasDerivAt_id x).mul hG'.hasDerivAt
    rwa [← h.deriv] at h
  have hsum : HasDerivAt (fun y ↦ (y * deriv Z y) * G y + Z y * (y * deriv G y))
      (laguerreDeriv Z x * G x + (x * deriv Z x) * deriv G x +
        (deriv Z x * (x * deriv G x) + Z x * laguerreDeriv G x)) x :=
    (hdZ.mul hGx.hasDerivAt).add (hZx.hasDerivAt.mul hdG)
  rw [laguerreDeriv_def, hev.deriv_eq, hsum.deriv]
  ring

/-- Product rule with Leibniz defect for `genLaguerreDeriv`: if $Z$ and $G$ are differentiable on a
neighborhood of $x$ and $Z'$, $G'$ are differentiable at $x$, then
${}_L\widehat{D}_{x,\nu}(ZG)(x) = G(x)\,{}_L\widehat{D}_{x,\nu} Z(x)
  + Z(x)\,{}_L\widehat{D}_{x,\nu} G(x) + 2x\, G'(x) Z'(x)$. -/
theorem genLaguerreDeriv_mul (ν : ℝ) {Z G : ℝ → ℝ} {x : ℝ}
    (hZ : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ Z y)
    (hG : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ G y)
    (hZ' : DifferentiableAt ℝ (deriv Z) x)
    (hG' : DifferentiableAt ℝ (deriv G) x) :
    genLaguerreDeriv ν (fun y ↦ Z y * G y) x =
      G x * genLaguerreDeriv ν Z x + Z x * genLaguerreDeriv ν G x +
        2 * x * deriv G x * deriv Z x := by
  have hmulx : HasDerivAt (fun y ↦ Z y * G y) (deriv Z x * G x + Z x * deriv G x) x :=
    hZ.self_of_nhds.hasDerivAt.mul hG.self_of_nhds.hasDerivAt
  rw [genLaguerreDeriv_eq_laguerreDeriv_add, genLaguerreDeriv_eq_laguerreDeriv_add,
    genLaguerreDeriv_eq_laguerreDeriv_add, laguerreDeriv_mul hZ hG hZ' hG', hmulx.deriv]
  ring

/-! ### Tricomi (Laguerre exponential) functions -/

/-- The $0$-th order Tricomi function (Laguerre exponential)
$e_0(x) = \sum_{k=0}^\infty \frac{x^k}{(k!)^2}$. -/
noncomputable def tricomiExp0 (x : ℝ) : ℝ :=
  ∑' k : ℕ, x ^ k / ((k.factorial : ℝ) ^ 2)

/-- Unfolds `tricomiExp0` to its defining power series $\sum_{k=0}^\infty x^k / (k!)^2$. -/
theorem tricomiExp0_def (x : ℝ) :
    tricomiExp0 x = ∑' k : ℕ, x ^ k / ((k.factorial : ℝ) ^ 2) :=
  rfl

/-- The $\nu$-th order Tricomi function
$e_\nu(x) = \sum_{r=0}^\infty \frac{x^r}{r!\,\Gamma(\nu + r + 1)}$, defined for all real $\nu$ and
$x$ (at nonpositive integer values of $\nu + r + 1$, `Real.Gamma` vanishes so the corresponding
term vanishes as well, matching the regularized hypergeometric function ${}_0\tilde{F}_1$). -/
noncomputable def tricomiExp (ν x : ℝ) : ℝ :=
  ∑' r : ℕ, x ^ r / ((r.factorial : ℝ) * Real.Gamma (ν + (r : ℝ) + 1))

/-- Unfolds `tricomiExp` to its defining power series
$\sum_{r=0}^\infty x^r / (r!\,\Gamma(\nu + r + 1))$. -/
theorem tricomiExp_def (ν x : ℝ) :
    tricomiExp ν x = ∑' r : ℕ, x ^ r / ((r.factorial : ℝ) * Real.Gamma (ν + (r : ℝ) + 1)) :=
  rfl

private lemma hasSum_tricomiExp_regularizedHGFun (ν x : ℝ) :
    HasSum (fun r : ℕ ↦ x ^ r / ((r.factorial : ℝ) * Real.Gamma (ν + (r : ℝ) + 1)))
      (Complex.regularizedHGFun 0 {((ν + 1 : ℝ) : ℂ)} x).re := by
  convert Complex.hasSum_regularizedHGFun_zero_singleton_ofReal_re (ν + 1) x using 2 with r
  have hadd : ν + (r : ℝ) + 1 = ν + 1 + (r : ℝ) := by ring
  rw [hadd]

private lemma tricomiExp_eq_regularizedHGFun (ν x : ℝ) :
    tricomiExp ν x = (Complex.regularizedHGFun 0 {((ν + 1 : ℝ) : ℂ)} x).re :=
  (hasSum_tricomiExp_regularizedHGFun ν x).tsum_eq

/-- The defining power series of `tricomiExp ν x` converges to `tricomiExp ν x` for all real $\nu$
and $x$. -/
theorem hasSum_tricomiExp (ν x : ℝ) :
    HasSum (fun r : ℕ ↦ x ^ r / ((r.factorial : ℝ) * Real.Gamma (ν + (r : ℝ) + 1)))
      (tricomiExp ν x) := by
  rw [tricomiExp_eq_regularizedHGFun]
  exact hasSum_tricomiExp_regularizedHGFun ν x

/-- The terms of the defining power series of `tricomiExp ν x` are unconditionally summable for all
real $\nu$ and $x$. -/
theorem summable_tricomiExp_term (ν x : ℝ) :
    Summable fun r : ℕ ↦ x ^ r / ((r.factorial : ℝ) * Real.Gamma (ν + (r : ℝ) + 1)) :=
  (hasSum_tricomiExp ν x).summable

/-- At order $\nu = 0$, the $\nu$-th order Tricomi function `tricomiExp 0 x` coincides with
`tricomiExp0 x`. -/
@[simp, grind =]
theorem tricomiExp_zero_left (x : ℝ) : tricomiExp 0 x = tricomiExp0 x := by
  rw [tricomiExp_def, tricomiExp0_def]
  refine tsum_congr fun k ↦ ?_
  rw [zero_add, Real.Gamma_nat_eq_factorial, sq]

/-- The defining power series of `tricomiExp0 x` converges to `tricomiExp0 x` for every real $x$. -/
theorem hasSum_tricomiExp0 (x : ℝ) :
    HasSum (fun k : ℕ ↦ x ^ k / ((k.factorial : ℝ) ^ 2)) (tricomiExp0 x) := by
  rw [← tricomiExp_zero_left]
  convert hasSum_tricomiExp 0 x using 2 with k
  rw [zero_add, Real.Gamma_nat_eq_factorial, sq]

/-- The terms of the defining power series of `tricomiExp0 x` are unconditionally summable for
every real $x$. -/
theorem summable_tricomiExp0_term (x : ℝ) :
    Summable fun k : ℕ ↦ x ^ k / ((k.factorial : ℝ) ^ 2) :=
  (hasSum_tricomiExp0 x).summable

/-- Value of the $\nu$-th order Tricomi function at the origin:
$e_\nu(0) = \Gamma(\nu + 1)^{-1}$. -/
@[simp, grind =]
theorem tricomiExp_zero_right (ν : ℝ) : tricomiExp ν 0 = (Real.Gamma (ν + 1))⁻¹ := by
  rw [tricomiExp_eq_regularizedHGFun, Complex.ofReal_zero,
    Complex.regularizedHGFun_zero_singleton_ofReal_zero_re]

/-- Value of the $0$-th order Tricomi function at the origin: $e_0(0) = 1$. -/
@[simp, grind =]
theorem tricomiExp0_zero : tricomiExp0 0 = 1 := by
  rw [← tricomiExp_zero_left, tricomiExp_zero_right, zero_add, Real.Gamma_one, inv_one]

/-- For every nonnegative real $x$, the $0$-th order Tricomi function agrees with the $0$-th order
modified Bessel function of the first kind at $2\sqrt{x}$:
$e_0(x) = I_0(2\sqrt{x})$. -/
theorem tricomiExp0_eq_besselI {x : ℝ} (hx : 0 ≤ x) :
    tricomiExp0 x = Real.besselI 0 (2 * Real.sqrt x) := by
  have hsq : ((2 * Real.sqrt x) / 2) ^ 2 = x := by
    rw [mul_div_cancel_left₀ _ two_ne_zero, Real.sq_sqrt hx]
  rw [Real.besselI_eq_rpow_mul, Real.rpow_zero, one_mul, hsq, ← tricomiExp_zero_left,
    tricomiExp_eq_regularizedHGFun]

/-- Three-term contiguous relation for `tricomiExp`:
$(\nu + 1)\, e_{\nu+1}(x) + x\, e_{\nu+2}(x) = e_\nu(x)$ for all real $\nu$ and $x$. -/
theorem tricomiExp_contiguous (ν x : ℝ) :
    (ν + 1) * tricomiExp (ν + 1) x + x * tricomiExp (ν + 2) x = tricomiExp ν x := by
  have h1 : (((ν + 1 + 1 : ℝ) : ℂ)) = ((ν + 1 : ℝ) : ℂ) + 1 := by push_cast; ring
  have h2 : (((ν + 2 + 1 : ℝ) : ℂ)) = ((ν + 1 : ℝ) : ℂ) + 2 := by push_cast; ring
  have hc := congrArg Complex.re
    (Complex.regularizedHGFun_zero_singleton_eq_mul_add_mul ((ν + 1 : ℝ) : ℂ) (x : ℂ))
  rw [Complex.add_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul] at hc
  rw [tricomiExp_eq_regularizedHGFun, tricomiExp_eq_regularizedHGFun,
    tricomiExp_eq_regularizedHGFun, h1, h2, hc]

/-- Differentiating the $\nu$-th order Tricomi function with respect to its argument shifts the
order by $1$: $\frac{d}{dx} e_\nu(x) = e_{\nu+1}(x)$. -/
theorem hasDerivAt_tricomiExp (ν x : ℝ) :
    HasDerivAt (tricomiExp ν) (tricomiExp (ν + 1) x) x := by
  have hfn : tricomiExp ν =
      fun y : ℝ ↦ (Complex.regularizedHGFun 0 {((ν + 1 : ℝ) : ℂ)} (y : ℂ)).re :=
    funext (tricomiExp_eq_regularizedHGFun ν)
  have h1 : (((ν + 1 + 1 : ℝ) : ℂ)) = ((ν + 1 : ℝ) : ℂ) + 1 := by push_cast; ring
  rw [hfn, tricomiExp_eq_regularizedHGFun, h1]
  exact Complex.hasDerivAt_regularizedHGFun_zero_singleton_ofReal_re (ν + 1) x

/-- Differentiability of `tricomiExp ν` at any real point $x$. -/
theorem differentiableAt_tricomiExp (ν x : ℝ) : DifferentiableAt ℝ (tricomiExp ν) x :=
  (hasDerivAt_tricomiExp ν x).differentiableAt

/-- Global differentiability of `tricomiExp ν` on $\mathbb{R}$. -/
theorem differentiable_tricomiExp (ν : ℝ) : Differentiable ℝ (tricomiExp ν) :=
  fun x ↦ differentiableAt_tricomiExp ν x

/-- Pointwise derivative formula $\mathrm{deriv}\,(e_\nu)(x) = e_{\nu+1}(x)$. -/
@[simp, grind =]
theorem deriv_tricomiExp (ν x : ℝ) : deriv (tricomiExp ν) x = tricomiExp (ν + 1) x :=
  (hasDerivAt_tricomiExp ν x).deriv

/-- Derivative of the $0$-th order Tricomi function: $\frac{d}{dx} e_0(x) = e_1(x)$. -/
theorem hasDerivAt_tricomiExp0 (x : ℝ) : HasDerivAt tricomiExp0 (tricomiExp 1 x) x := by
  have hfn : tricomiExp0 = tricomiExp 0 := funext fun y ↦ (tricomiExp_zero_left y).symm
  rw [hfn]
  simpa using hasDerivAt_tricomiExp 0 x

/-- Pointwise derivative formula $\mathrm{deriv}\,(e_0)(x) = e_1(x)$. -/
@[simp, grind =]
theorem deriv_tricomiExp0 (x : ℝ) : deriv tricomiExp0 x = tricomiExp 1 x :=
  (hasDerivAt_tricomiExp0 x).deriv

private lemma contDiff_nat_tricomiExp : ∀ (n : ℕ) (ν : ℝ), ContDiff ℝ n (tricomiExp ν)
  | 0, ν => contDiff_zero.mpr (differentiable_tricomiExp ν).continuous
  | n + 1, ν => by
      rw [Nat.cast_succ]
      refine contDiff_succ_iff_deriv.mpr ⟨differentiable_tricomiExp ν, by simp, ?_⟩
      have hderiv : deriv (tricomiExp ν) = tricomiExp (ν + 1) :=
        funext (deriv_tricomiExp ν)
      rw [hderiv]
      exact contDiff_nat_tricomiExp n (ν + 1)

/-- The $\nu$-th order Tricomi function is smooth ($C^\infty$) on $\mathbb{R}$ for every real
$\nu$. -/
theorem contDiff_tricomiExp (ν : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (tricomiExp ν) :=
  contDiff_infty.mpr fun n ↦ contDiff_nat_tricomiExp n ν

/-- The $0$-th order Tricomi function is smooth ($C^\infty$) on $\mathbb{R}$. -/
theorem contDiff_tricomiExp0 : ContDiff ℝ (⊤ : ℕ∞) tricomiExp0 := by
  have hfn : tricomiExp0 = tricomiExp 0 := funext fun y ↦ (tricomiExp_zero_left y).symm
  rw [hfn]
  exact contDiff_tricomiExp 0

/-- For every nonnegative real $x$, $1 \le e_0(x)$. -/
theorem one_le_tricomiExp0 {x : ℝ} (hx : 0 ≤ x) : 1 ≤ tricomiExp0 x := by
  rw [tricomiExp0_eq_besselI hx]
  exact Real.one_le_besselI_zero_left (2 * Real.sqrt x)

/-- For every nonnegative real $x$, $e_0(x) > 0$. -/
theorem tricomiExp0_pos {x : ℝ} (hx : 0 ≤ x) : 0 < tricomiExp0 x :=
  zero_lt_one.trans_le (one_le_tricomiExp0 hx)

/-- For $\nu > -1$ and $x \ge 0$, the $\nu$-th order Tricomi function is strictly positive:
$e_\nu(x) > 0$. -/
theorem tricomiExp_pos {ν x : ℝ} (hν : -1 < ν) (hx : 0 ≤ x) : 0 < tricomiExp ν x := by
  have hnonneg (r : ℕ) :
      0 ≤ x ^ r / ((r.factorial : ℝ) * Real.Gamma (ν + (r : ℝ) + 1)) := by
    have hγ : 0 < Real.Gamma (ν + (r : ℝ) + 1) :=
      Real.Gamma_pos_of_pos (by linarith [r.cast_nonneg (α := ℝ)])
    positivity
  have hpos0 : 0 < x ^ 0 / (((0 : ℕ).factorial : ℝ) * Real.Gamma (ν + ((0 : ℕ) : ℝ) + 1)) := by
    have hγ : 0 < Real.Gamma (ν + ((0 : ℕ) : ℝ) + 1) :=
      Real.Gamma_pos_of_pos (by simp; linarith)
    positivity
  exact hasSum_lt hnonneg hpos0 hasSum_zero (hasSum_tricomiExp ν x)

private lemma four_mul_pow_four_le_factorial_sq :
    ∀ j : ℕ, (4 : ℝ) * 4 ^ j ≤ ((j + 2).factorial : ℝ) ^ 2
  | 0 => by norm_num
  | j + 1 => by
      have ih := four_mul_pow_four_le_factorial_sq j
      have hj3 : (4 : ℝ) ≤ ((j + 3 : ℕ) : ℝ) ^ 2 := by
        have hle : (2 : ℝ) ≤ ((j + 3 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ j + 3)
        nlinarith
      calc (4 : ℝ) * 4 ^ (j + 1)
          = 4 * ((4 : ℝ) * 4 ^ j) := by ring
        _ ≤ ((j + 3 : ℕ) : ℝ) ^ 2 * (((j + 2).factorial : ℝ) ^ 2) := by gcongr
        _ = (((j + 1 + 2).factorial : ℝ) ^ 2) := by
            have hfac : (j + 1 + 2).factorial = (j + 3) * (j + 2).factorial :=
              Nat.factorial_succ (j + 2)
            rw [hfac, Nat.cast_mul, mul_pow]

/-- Unlike the classical exponential, the reciprocal of $e_0(x)$ does not equal $e_0(-x)$; in
particular $[e_0(1)]^{-1} \ne e_0(-1)$. -/
theorem tricomiExp0_inv_ne_neg_at_one : (tricomiExp0 1)⁻¹ ≠ tricomiExp0 (-1) := by
  have hgeom : HasSum (fun j : ℕ ↦ (1 / 4 : ℝ) * (1 / 4 : ℝ) ^ j) (1 / 3) := by
    convert (hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 4)
      (by norm_num : (1 / 4 : ℝ) < 1)).mul_left (1 / 4) using 1
    norm_num
  have hterm_le (x : ℝ) (hx : |x| ≤ 1) (j : ℕ) :
      x ^ (j + 2) / (((j + 2).factorial : ℝ) ^ 2) ≤ (1 / 4 : ℝ) * (1 / 4 : ℝ) ^ j := by
    have hpow : x ^ (j + 2) ≤ 1 := by
      calc x ^ (j + 2) ≤ |x ^ (j + 2)| := le_abs_self _
        _ = |x| ^ (j + 2) := abs_pow x (j + 2)
        _ ≤ 1 ^ (j + 2) := pow_le_pow_left₀ (abs_nonneg x) hx (j + 2)
        _ = 1 := one_pow _
    have hden : (4 : ℝ) * 4 ^ j ≤ ((j + 2).factorial : ℝ) ^ 2 :=
      four_mul_pow_four_le_factorial_sq j
    calc x ^ (j + 2) / (((j + 2).factorial : ℝ) ^ 2)
        ≤ 1 / (((j + 2).factorial : ℝ) ^ 2) := by gcongr
      _ ≤ 1 / ((4 : ℝ) * 4 ^ j) :=
          one_div_le_one_div_of_le (by positivity) hden
      _ = (1 / 4 : ℝ) * (1 / 4 : ℝ) ^ j := by
          rw [one_div, mul_inv, one_div, inv_pow]
  have hpos_one : 0 < tricomiExp0 1 := tricomiExp0_pos zero_le_one
  have h1_le : tricomiExp0 1 ≤ 7 / 3 := by
    have hsplit := (hasSum_nat_add_iff' 2).mpr (hasSum_tricomiExp0 1)
    have hinit : ∑ k ∈ Finset.range 2, (1 : ℝ) ^ k / ((k.factorial : ℝ) ^ 2) = 2 := by
      norm_num [Finset.sum_range_succ]
    have htail : tricomiExp0 1 - 2 ≤ 1 / 3 := by
      rw [hinit] at hsplit
      exact hasSum_le (hterm_le 1 (by norm_num)) hsplit hgeom
    linarith
  have hm1_le : tricomiExp0 (-1) ≤ 1 / 3 := by
    have hsplit := (hasSum_nat_add_iff' 2).mpr (hasSum_tricomiExp0 (-1))
    have hinit : ∑ k ∈ Finset.range 2, (-1 : ℝ) ^ k / ((k.factorial : ℝ) ^ 2) = 0 := by
      norm_num [Finset.sum_range_succ]
    rw [hinit, sub_zero] at hsplit
    exact hasSum_le (hterm_le (-1) (by norm_num)) hsplit hgeom
  have hinv : 3 / 7 ≤ (tricomiExp0 1)⁻¹ := by
    rw [le_inv_comm₀ (by norm_num : (0 : ℝ) < 3 / 7) hpos_one]
    linarith
  linarith

/-! ### Laguerre eigenvalue equations and stretched Korf model -/

/-- Eigenvalue equation for the $\nu$-th order Tricomi function under the generalized Laguerre
derivative: ${}_L\widehat{D}_{x,\nu}\,[e_\nu(rx)] = r\, e_\nu(rx)$ for all real $\nu$, $r$, and
$x$. -/
theorem genLaguerreDeriv_tricomiExp_mul (ν r x : ℝ) :
    genLaguerreDeriv ν (fun y ↦ tricomiExp ν (r * y)) x = r * tricomiExp ν (r * x) := by
  have hlin (y : ℝ) : HasDerivAt (fun w : ℝ ↦ r * w) r y := by
    simpa using (hasDerivAt_id' y).const_mul r
  have hd1 (y : ℝ) :
      HasDerivAt (fun w ↦ tricomiExp ν (r * w)) (tricomiExp (ν + 1) (r * y) * r) y := by
    change HasDerivAt (tricomiExp ν ∘ fun w : ℝ ↦ r * w) (tricomiExp (ν + 1) (r * y) * r) y
    exact (hasDerivAt_tricomiExp ν (r * y)).comp y (hlin y)
  have hfn : (fun y ↦ y * deriv (fun w ↦ tricomiExp ν (r * w)) y) =
      fun y ↦ y * (tricomiExp (ν + 1) (r * y) * r) := by
    ext y
    rw [(hd1 y).deriv]
  have hd_inner : HasDerivAt (fun y ↦ tricomiExp (ν + 1) (r * y))
      (tricomiExp (ν + 1 + 1) (r * x) * r) x := by
    change HasDerivAt (tricomiExp (ν + 1) ∘ fun w : ℝ ↦ r * w)
      (tricomiExp (ν + 1 + 1) (r * x) * r) x
    exact (hasDerivAt_tricomiExp (ν + 1) (r * x)).comp x (hlin x)
  have hd2 : HasDerivAt (fun y ↦ y * (tricomiExp (ν + 1) (r * y) * r))
      (1 * (tricomiExp (ν + 1) (r * x) * r) +
        x * ((tricomiExp (ν + 1 + 1) (r * x) * r) * r)) x :=
    (hasDerivAt_id' x).mul (hd_inner.mul_const r)
  have h12 : ν + 1 + 1 = ν + 2 := by ring
  rw [genLaguerreDeriv_def, hfn, hd2.deriv, (hd1 x).deriv, h12]
  calc 1 * (tricomiExp (ν + 1) (r * x) * r) + x * (tricomiExp (ν + 2) (r * x) * r * r) +
        ν * (tricomiExp (ν + 1) (r * x) * r)
      = r * ((ν + 1) * tricomiExp (ν + 1) (r * x) + (r * x) * tricomiExp (ν + 2) (r * x)) := by
          ring
    _ = r * tricomiExp ν (r * x) := by rw [tricomiExp_contiguous]

/-- Eigenvalue equation for the $0$-th order Tricomi function under the Laguerre derivative:
${}_L\widehat{D}_x\,[e_0(rx)] = r\, e_0(rx)$ for all real $r$ and $x$. -/
theorem laguerreDeriv_tricomiExp0_mul (r x : ℝ) :
    laguerreDeriv (fun y ↦ tricomiExp0 (r * y)) x = r * tricomiExp0 (r * x) := by
  simpa using genLaguerreDeriv_tricomiExp_mul 0 r x

/-- The stretched Laguerre exponential $N(t) = e_0(\lambda t^\alpha)$, modeling Laguerre-type
Korf growth dynamics. -/
noncomputable def stretchedTricomiExp (lam α t : ℝ) : ℝ :=
  tricomiExp0 (lam * t ^ α)

/-- Unfolds `stretchedTricomiExp` to $e_0(\lambda t^\alpha)$. -/
theorem stretchedTricomiExp_def (lam α t : ℝ) :
    stretchedTricomiExp lam α t = tricomiExp0 (lam * t ^ α) :=
  rfl

@[simp, grind =]
theorem stretchedTricomiExp_apply (lam α t : ℝ) :
    stretchedTricomiExp lam α t = tricomiExp0 (lam * t ^ α) :=
  rfl

/-- On $(0, \infty)$, the stretched Laguerre exponential $N(t) = e_0(\lambda t^\alpha)$ satisfies
the Laguerre-type Korf differential equation
$\frac{d}{dt}\left(t \frac{dN}{dt}\right) = \lambda \alpha^2 t^{\alpha - 1} N(t)$. -/
theorem stretchedTricomiExp_ode (lam α : ℝ) {t : ℝ} (ht : 0 < t) :
    laguerreDeriv (stretchedTricomiExp lam α) t =
      lam * α ^ 2 * t ^ (α - 1) * stretchedTricomiExp lam α t := by
  have hev : (fun s ↦ s * deriv (stretchedTricomiExp lam α) s) =ᶠ[𝓝 t]
      fun s ↦ lam * α * (s ^ α * tricomiExp 1 (lam * s ^ α)) := by
    filter_upwards [eventually_gt_nhds ht] with s hs
    have hd : HasDerivAt (stretchedTricomiExp lam α)
        (tricomiExp 1 (lam * s ^ α) * (lam * (α * s ^ (α - 1)))) s :=
      (hasDerivAt_tricomiExp0 (lam * s ^ α)).comp s
        ((Real.hasDerivAt_rpow_const (Or.inl hs.ne')).const_mul lam)
    have hpow : s * s ^ (α - 1) = s ^ α := by
      rw [mul_comm, ← Real.rpow_add_one hs.ne', sub_add_cancel]
    rw [hd.deriv]
    calc s * (tricomiExp 1 (lam * s ^ α) * (lam * (α * s ^ (α - 1))))
        = lam * α * ((s * s ^ (α - 1)) * tricomiExp 1 (lam * s ^ α)) := by ring
      _ = lam * α * (s ^ α * tricomiExp 1 (lam * s ^ α)) := by rw [hpow]
  have hd_pow : HasDerivAt (fun s : ℝ ↦ s ^ α) (α * t ^ (α - 1)) t :=
    Real.hasDerivAt_rpow_const (Or.inl ht.ne')
  have hd_e1 : HasDerivAt (fun s : ℝ ↦ tricomiExp 1 (lam * s ^ α))
      (tricomiExp (1 + 1) (lam * t ^ α) * (lam * (α * t ^ (α - 1)))) t := by
    change HasDerivAt (tricomiExp 1 ∘ fun s : ℝ ↦ lam * s ^ α)
      (tricomiExp (1 + 1) (lam * t ^ α) * (lam * (α * t ^ (α - 1)))) t
    exact (hasDerivAt_tricomiExp 1 (lam * t ^ α)).comp t (hd_pow.const_mul lam)
  have hd_rhs : HasDerivAt (fun s ↦ lam * α * (s ^ α * tricomiExp 1 (lam * s ^ α)))
      (lam * α * ((α * t ^ (α - 1)) * tricomiExp 1 (lam * t ^ α) +
        t ^ α * (tricomiExp (1 + 1) (lam * t ^ α) * (lam * (α * t ^ (α - 1)))))) t :=
    (hd_pow.mul hd_e1).const_mul (lam * α)
  have hcontig := tricomiExp_contiguous 0 (lam * t ^ α)
  simp only [zero_add, tricomiExp_zero_left] at hcontig
  have h11 : (1 : ℝ) + 1 = 2 := by norm_num
  rw [laguerreDeriv_def, hev.deriv_eq, hd_rhs.deriv, h11]
  calc lam * α * (α * t ^ (α - 1) * tricomiExp 1 (lam * t ^ α) +
        t ^ α * (tricomiExp 2 (lam * t ^ α) * (lam * (α * t ^ (α - 1)))))
      = lam * α ^ 2 * t ^ (α - 1) *
          (1 * tricomiExp 1 (lam * t ^ α) + (lam * t ^ α) * tricomiExp 2 (lam * t ^ α)) := by
          ring
    _ = lam * α ^ 2 * t ^ (α - 1) * stretchedTricomiExp lam α t := by
          rw [hcontig, stretchedTricomiExp_def]

/-! ### Laguerre logistic functions and nonlinear governing equations -/

/-- The canonical Laguerre-type logistic function
$Z(x) = \frac{1}{1 + \mu\,[e_0(\lambda x)]^{-1}}$. -/
noncomputable def laguerreLogisticFn (μ lam x : ℝ) : ℝ :=
  1 / (1 + μ * (tricomiExp0 (lam * x))⁻¹)

/-- Unfolds `laguerreLogisticFn` to $1 / (1 + \mu\,[e_0(\lambda x)]^{-1})$. -/
theorem laguerreLogisticFn_def (μ lam x : ℝ) :
    laguerreLogisticFn μ lam x = 1 / (1 + μ * (tricomiExp0 (lam * x))⁻¹) :=
  rfl

@[simp, grind =]
theorem laguerreLogisticFn_apply (μ lam x : ℝ) :
    laguerreLogisticFn μ lam x = 1 / (1 + μ * (tricomiExp0 (lam * x))⁻¹) :=
  rfl

/-- The generalized $\nu$-th order Laguerre-type logistic function
$Z_\nu(x) = \frac{1}{1 + \mu\,[e_\nu(\lambda x)]^{-1}}$. -/
noncomputable def genLaguerreLogisticFn (ν μ lam x : ℝ) : ℝ :=
  1 / (1 + μ * (tricomiExp ν (lam * x))⁻¹)

/-- Unfolds `genLaguerreLogisticFn` to $1 / (1 + \mu\,[e_\nu(\lambda x)]^{-1})$. -/
theorem genLaguerreLogisticFn_def (ν μ lam x : ℝ) :
    genLaguerreLogisticFn ν μ lam x = 1 / (1 + μ * (tricomiExp ν (lam * x))⁻¹) :=
  rfl

@[simp, grind =]
theorem genLaguerreLogisticFn_apply (ν μ lam x : ℝ) :
    genLaguerreLogisticFn ν μ lam x = 1 / (1 + μ * (tricomiExp ν (lam * x))⁻¹) :=
  rfl

/-- At order $\nu = 0$, `genLaguerreLogisticFn` reduces to `laguerreLogisticFn`. -/
@[simp]
theorem genLaguerreLogisticFn_zero : genLaguerreLogisticFn 0 = laguerreLogisticFn := by
  ext μ lam x
  simp

/-- The nonlinear first-order drift coefficient
$f(Z, x) = -2x\, \frac{d}{dx}\ln(1 - Z(x))$ appearing in the Laguerre logistic differential
equations. -/
noncomputable def laguerreLogisticCoeff (Z : ℝ → ℝ) (x : ℝ) : ℝ :=
  -2 * x * deriv (fun y ↦ Real.log (1 - Z y)) x

/-- Unfolds `laguerreLogisticCoeff` to $-2x\, \mathrm{deriv}\,(\ln(1 - Z))(x)$. -/
theorem laguerreLogisticCoeff_def (Z : ℝ → ℝ) (x : ℝ) :
    laguerreLogisticCoeff Z x = -2 * x * deriv (fun y ↦ Real.log (1 - Z y)) x :=
  rfl

@[simp, grind =]
theorem laguerreLogisticCoeff_apply (Z : ℝ → ℝ) (x : ℝ) :
    laguerreLogisticCoeff Z x = -2 * x * deriv (fun y ↦ Real.log (1 - Z y)) x :=
  rfl

/-- The carrying-capacity parameterization of the $0$-th order Laguerre logistic function,
$F(x) = \frac{a\, e_0(\lambda x)}{1 + \frac{a}{K}(e_0(\lambda x) - 1)}$, having initial value
$F(0) = a$ and saturation level $K$. -/
noncomputable def laguerreCarryingFn (a K lam x : ℝ) : ℝ :=
  a * tricomiExp0 (lam * x) / (1 + a / K * (tricomiExp0 (lam * x) - 1))

/-- Unfolds `laguerreCarryingFn` to its carrying-capacity formula. -/
theorem laguerreCarryingFn_def (a K lam x : ℝ) :
    laguerreCarryingFn a K lam x =
      a * tricomiExp0 (lam * x) / (1 + a / K * (tricomiExp0 (lam * x) - 1)) :=
  rfl

@[simp, grind =]
theorem laguerreCarryingFn_apply (a K lam x : ℝ) :
    laguerreCarryingFn a K lam x =
      a * tricomiExp0 (lam * x) / (1 + a / K * (tricomiExp0 (lam * x) - 1)) :=
  rfl

/-- The carrying-capacity parameterization of the $\nu$-th order Laguerre logistic function,
$F_\nu(x) = \frac{a\, e_\nu(\lambda x)\,\Gamma(\nu + 1)}
  {1 + \frac{a}{K}(e_\nu(\lambda x)\,\Gamma(\nu + 1) - 1)}$, normalized so that $F_\nu(0) = a$
whenever $K \ne 0$ and $\Gamma(\nu + 1) \ne 0$. -/
noncomputable def genLaguerreCarryingFn (ν a K lam x : ℝ) : ℝ :=
  a * tricomiExp ν (lam * x) * Real.Gamma (ν + 1) /
    (1 + a / K * (tricomiExp ν (lam * x) * Real.Gamma (ν + 1) - 1))

/-- Unfolds `genLaguerreCarryingFn` to its carrying-capacity formula. -/
theorem genLaguerreCarryingFn_def (ν a K lam x : ℝ) :
    genLaguerreCarryingFn ν a K lam x =
      a * tricomiExp ν (lam * x) * Real.Gamma (ν + 1) /
        (1 + a / K * (tricomiExp ν (lam * x) * Real.Gamma (ν + 1) - 1)) :=
  rfl

@[simp, grind =]
theorem genLaguerreCarryingFn_apply (ν a K lam x : ℝ) :
    genLaguerreCarryingFn ν a K lam x =
      a * tricomiExp ν (lam * x) * Real.Gamma (ν + 1) /
        (1 + a / K * (tricomiExp ν (lam * x) * Real.Gamma (ν + 1) - 1)) :=
  rfl

/-- At order $\nu = 0$, `genLaguerreCarryingFn` reduces to `laguerreCarryingFn`. -/
@[simp]
theorem genLaguerreCarryingFn_zero : genLaguerreCarryingFn 0 = laguerreCarryingFn := by
  ext a K lam x
  simp

/-- Equivalence between the carrying-capacity form `genLaguerreCarryingFn` and $K$ times the
canonical form `genLaguerreLogisticFn` with $\mu = (K - a) / (a\,\Gamma(\nu + 1))$, whenever the
parameters and denominators are nonzero. -/
theorem genLaguerreCarryingFn_eq_mul {ν a K lam x : ℝ}
    (ha : a ≠ 0) (hK : K ≠ 0) (hΓ : Real.Gamma (ν + 1) ≠ 0)
    (he : tricomiExp ν (lam * x) ≠ 0)
    (hd : 1 + a / K * (tricomiExp ν (lam * x) * Real.Gamma (ν + 1) - 1) ≠ 0) :
    genLaguerreCarryingFn ν a K lam x =
      K * genLaguerreLogisticFn ν ((K - a) / (a * Real.Gamma (ν + 1))) lam x := by
  have hd' : 1 + (K - a) / (a * Real.Gamma (ν + 1)) * (tricomiExp ν (lam * x))⁻¹ ≠ 0 := by
    intro h0
    apply hd
    have hrel : 1 + a / K * (tricomiExp ν (lam * x) * Real.Gamma (ν + 1) - 1) =
        (a * tricomiExp ν (lam * x) * Real.Gamma (ν + 1) / K) *
          (1 + (K - a) / (a * Real.Gamma (ν + 1)) * (tricomiExp ν (lam * x))⁻¹) := by
      field_simp
      ring
    rw [hrel, h0, mul_zero]
  rw [genLaguerreCarryingFn_def, genLaguerreLogisticFn_def]
  field_simp
  ring

/-- Equivalence between the carrying-capacity form `laguerreCarryingFn` and $K$ times the
canonical form `laguerreLogisticFn` with $\mu = (K - a) / a$, whenever the parameters and
denominators are nonzero. -/
theorem laguerreCarryingFn_eq_mul {a K lam x : ℝ}
    (ha : a ≠ 0) (hK : K ≠ 0) (he : tricomiExp0 (lam * x) ≠ 0)
    (hd : 1 + a / K * (tricomiExp0 (lam * x) - 1) ≠ 0) :
    laguerreCarryingFn a K lam x = K * laguerreLogisticFn ((K - a) / a) lam x := by
  simpa using genLaguerreCarryingFn_eq_mul (ν := 0) ha hK
    (by simp : Real.Gamma (0 + 1) ≠ 0) (by simpa using he) (by simpa using hd)

/-- At $x = 0$, the generalized carrying-capacity function `genLaguerreCarryingFn` evaluates to the
initial value $a$ whenever $\Gamma(\nu + 1) \ne 0$. -/
theorem genLaguerreCarryingFn_zero_right {ν a : ℝ} (K lam : ℝ)
    (hΓ : Real.Gamma (ν + 1) ≠ 0) :
    genLaguerreCarryingFn ν a K lam 0 = a := by
  rw [genLaguerreCarryingFn_def, mul_zero, tricomiExp_zero_right, mul_assoc a,
    inv_mul_cancel₀ hΓ, mul_one, sub_self, mul_zero, add_zero, div_one]

/-- At $x = 0$, the carrying-capacity function `laguerreCarryingFn` evaluates to the initial value
$a$. -/
@[grind =]
theorem laguerreCarryingFn_zero_right (a K lam : ℝ) :
    laguerreCarryingFn a K lam 0 = a := by
  simp

/-- On the nonnegative half-line $x \ge 0$, for $\nu > -1$, $0 < a \le K$, and $\lambda \ge 0$,
`genLaguerreCarryingFn` equals $K$ times `genLaguerreLogisticFn` with
$\mu = (K - a) / (a\,\Gamma(\nu + 1))$ without denominator side conditions. -/
theorem genLaguerreCarryingFn_eq_mul_of_nonneg {ν a K lam x : ℝ}
    (hν : -1 < ν) (ha : 0 < a) (haK : a ≤ K) (hlam : 0 ≤ lam) (hx : 0 ≤ x) :
    genLaguerreCarryingFn ν a K lam x =
      K * genLaguerreLogisticFn ν ((K - a) / (a * Real.Gamma (ν + 1))) lam x := by
  have hK : 0 < K := ha.trans_le haK
  have hΓ : 0 < Real.Gamma (ν + 1) := Real.Gamma_pos_of_pos (by linarith)
  have he : 0 < tricomiExp ν (lam * x) := tricomiExp_pos hν (mul_nonneg hlam hx)
  have haK_div : a / K ≤ 1 := (div_le_one hK).mpr haK
  have hprod_pos : 0 < a / K * (tricomiExp ν (lam * x) * Real.Gamma (ν + 1)) := by positivity
  have hd_pos : 0 < 1 + a / K * (tricomiExp ν (lam * x) * Real.Gamma (ν + 1) - 1) := by linarith
  exact genLaguerreCarryingFn_eq_mul ha.ne' hK.ne' hΓ.ne' he.ne' hd_pos.ne'

/-- On the nonnegative half-line $x \ge 0$, for $0 < a \le K$ and $\lambda \ge 0$,
`laguerreCarryingFn` equals $K$ times `laguerreLogisticFn` with $\mu = (K - a) / a$ without
denominator side conditions. -/
theorem laguerreCarryingFn_eq_mul_of_nonneg {a K lam x : ℝ}
    (ha : 0 < a) (haK : a ≤ K) (hlam : 0 ≤ lam) (hx : 0 ≤ x) :
    laguerreCarryingFn a K lam x = K * laguerreLogisticFn ((K - a) / a) lam x := by
  simpa using genLaguerreCarryingFn_eq_mul_of_nonneg (ν := 0) (by norm_num) ha haK hlam hx

/-- Nonlinear generalized Laguerre differential equation for `genLaguerreLogisticFn`: wherever
$e_\nu(\lambda x) \ne 0$, $1 + \mu\,[e_\nu(\lambda x)]^{-1} \ne 0$, and $1 - Z_\nu(x) > 0$, the
function $Z_\nu = \mathrm{genLaguerreLogisticFn}\,\nu\,\mu\,\lambda$ satisfies
${}_L\widehat{D}_{x,\nu} Z_\nu(x) + f(Z_\nu, x)\, Z_\nu'(x) = \lambda Z_\nu(x)(1 - Z_\nu(x))$
with $f(Z_\nu, x) = -2x\,\frac{d}{dx}\ln(1 - Z_\nu(x))$. -/
theorem genLaguerreLogisticFn_ode {ν μ lam x : ℝ}
    (he : tricomiExp ν (lam * x) ≠ 0)
    (hd : 1 + μ * (tricomiExp ν (lam * x))⁻¹ ≠ 0)
    (hZ1 : 0 < 1 - genLaguerreLogisticFn ν μ lam x) :
    genLaguerreDeriv ν (genLaguerreLogisticFn ν μ lam) x +
        laguerreLogisticCoeff (genLaguerreLogisticFn ν μ lam) x *
          deriv (genLaguerreLogisticFn ν μ lam) x =
      lam * genLaguerreLogisticFn ν μ lam x * (1 - genLaguerreLogisticFn ν μ lam x) := by
  let E : ℝ → ℝ := fun y ↦ tricomiExp ν (lam * y)
  let G : ℝ → ℝ := fun y ↦ E y + μ
  let Z : ℝ → ℝ := genLaguerreLogisticFn ν μ lam
  have hlin (y : ℝ) : HasDerivAt (fun w : ℝ ↦ lam * w) lam y := by
    simpa using (hasDerivAt_id' y).const_mul lam
  have hdE (y : ℝ) : HasDerivAt E (tricomiExp (ν + 1) (lam * y) * lam) y := by
    change HasDerivAt (tricomiExp ν ∘ fun w : ℝ ↦ lam * w)
      (tricomiExp (ν + 1) (lam * y) * lam) y
    exact (hasDerivAt_tricomiExp ν (lam * y)).comp y (hlin y)
  have hdG (y : ℝ) : HasDerivAt G (tricomiExp (ν + 1) (lam * y) * lam) y :=
    (hdE y).add_const μ
  have hE_diff (y : ℝ) : DifferentiableAt ℝ E y := (hdE y).differentiableAt
  have hG_diff (y : ℝ) : DifferentiableAt ℝ G y := (hdG y).differentiableAt
  have hGx : G x ≠ 0 := by
    have hfac : G x = E x * (1 + μ * (E x)⁻¹) := by
      have heE : E x ≠ 0 := he
      change E x + μ = E x * (1 + μ * (E x)⁻¹)
      field_simp
    rw [hfac]
    exact mul_ne_zero he hd
  have hE_nhds : ∀ᶠ y in 𝓝 x, E y ≠ 0 :=
    (hE_diff x).continuousAt.eventually_ne he
  have hG_nhds : ∀ᶠ y in 𝓝 x, G y ≠ 0 :=
    (hG_diff x).continuousAt.eventually_ne hGx
  have hZ_eq : Z =ᶠ[𝓝 x] fun y ↦ E y / G y := by
    filter_upwards [hE_nhds, hG_nhds] with y hy hGy
    change 1 / (1 + μ * (E y)⁻¹) = E y / G y
    have hG_def : G y = E y + μ := rfl
    rw [hG_def]
    field_simp
  have hZG_eq : (fun y ↦ Z y * G y) =ᶠ[𝓝 x] E := by
    filter_upwards [hZ_eq, hG_nhds] with y hy hGy
    rw [hy, div_mul_cancel₀ _ hGy]
  have hZ_diff_nhds : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ Z y := by
    filter_upwards [hZ_eq.eventuallyEq_nhds, hG_nhds] with y hy hGy
    exact ((hE_diff y).div (hG_diff y) hGy).congr_of_eventuallyEq hy
  have hG_diff_nhds : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ G y :=
    Eventually.of_forall hG_diff
  have hdE'_diff : DifferentiableAt ℝ (deriv E) x := by
    have hfn : deriv E = fun y ↦ tricomiExp (ν + 1) (lam * y) * lam :=
      funext fun y ↦ (hdE y).deriv
    rw [hfn]
    have hd_comp : DifferentiableAt ℝ (tricomiExp (ν + 1) ∘ fun y : ℝ ↦ lam * y) x :=
      (differentiableAt_tricomiExp (ν + 1) (lam * x)).comp x (hlin x).differentiableAt
    exact hd_comp.mul_const lam
  have hG'_diff : DifferentiableAt ℝ (deriv G) x := by
    have hfn : deriv G = deriv E := funext fun y ↦ by rw [(hdG y).deriv, (hdE y).deriv]
    rwa [hfn]
  have hZ'_diff : DifferentiableAt ℝ (deriv Z) x := by
    have hZ'_eq : deriv Z =ᶠ[𝓝 x]
        fun y ↦ (deriv E y * G y - E y * deriv G y) / (G y) ^ 2 := by
      filter_upwards [hZ_eq.eventuallyEq_nhds, hG_nhds] with y hy hGy
      rw [hy.deriv_eq]
      exact deriv_div (hE_diff y) (hG_diff y) hGy
    refine DifferentiableAt.congr_of_eventuallyEq ?_ hZ'_eq
    exact ((hdE'_diff.mul (hG_diff x)).sub ((hE_diff x).mul hG'_diff)).div
      ((hG_diff x).pow 2) (pow_ne_zero 2 hGx)
  have hprod : G x * genLaguerreDeriv ν Z x + Z x * genLaguerreDeriv ν G x +
      2 * x * deriv G x * deriv Z x = lam * E x := by
    rw [← genLaguerreDeriv_mul ν hZ_diff_nhds hG_diff_nhds hZ'_diff hG'_diff,
      genLaguerreDeriv_congr_nhds hZG_eq]
    exact genLaguerreDeriv_tricomiExp_mul ν lam x
  have hDG : genLaguerreDeriv ν G x = lam * E x := by
    change genLaguerreDeriv ν (fun y ↦ E y + μ) x = lam * E x
    rw [genLaguerreDeriv_add_const]
    exact genLaguerreDeriv_tricomiExp_mul ν lam x
  have h1mZ_eq : (fun y ↦ 1 - Z y) =ᶠ[𝓝 x] fun y ↦ μ * (G y)⁻¹ := by
    filter_upwards [hZ_eq, hG_nhds] with y hy hGy
    rw [hy]
    have hG_def : G y = E y + μ := rfl
    have hEG : E y + μ ≠ 0 := hGy
    rw [hG_def]
    field_simp
    ring
  have h1mZ_deriv : HasDerivAt (fun y ↦ 1 - Z y) (μ * (-(deriv G x) / (G x) ^ 2)) x :=
    (((hG_diff x).hasDerivAt.inv hGx).const_mul μ).congr_of_eventuallyEq h1mZ_eq
  have hlog : HasDerivAt (fun y ↦ Real.log (1 - Z y))
      (μ * (-(deriv G x) / (G x) ^ 2) / (1 - Z x)) x :=
    h1mZ_deriv.log hZ1.ne'
  have h1mZx : 1 - Z x = μ * (G x)⁻¹ := h1mZ_eq.self_of_nhds
  have hμ_ne : μ ≠ 0 := by
    intro hμ0
    rw [hμ0, zero_mul] at h1mZx
    linarith [hZ1]
  have hcoeff : laguerreLogisticCoeff Z x = 2 * x * deriv G x / G x := by
    rw [laguerreLogisticCoeff_def, hlog.deriv, h1mZx]
    field_simp
  have hEx : E x = Z x * G x := hZG_eq.self_of_nhds.symm
  rw [hDG, hEx] at hprod
  rw [hcoeff]
  apply mul_left_cancel₀ hGx
  calc G x * (genLaguerreDeriv ν Z x + 2 * x * deriv G x / G x * deriv Z x)
      = G x * genLaguerreDeriv ν Z x + 2 * x * deriv G x * deriv Z x := by
          field_simp
    _ = lam * (Z x * G x) - Z x * (lam * (Z x * G x)) := by linarith
    _ = G x * (lam * Z x * (1 - Z x)) := by ring

/-- Nonlinear Laguerre differential equation for `laguerreLogisticFn`: wherever
$e_0(\lambda x) \ne 0$, $1 + \mu\,[e_0(\lambda x)]^{-1} \ne 0$, and $1 - Z(x) > 0$, the function
$Z = \mathrm{laguerreLogisticFn}\,\mu\,\lambda$ satisfies
${}_L\widehat{D}_x Z(x) + f(Z, x)\, Z'(x) = \lambda Z(x)(1 - Z(x))$
with $f(Z, x) = -2x\,\frac{d}{dx}\ln(1 - Z(x))$. -/
theorem laguerreLogisticFn_ode {μ lam x : ℝ}
    (he : tricomiExp0 (lam * x) ≠ 0)
    (hd : 1 + μ * (tricomiExp0 (lam * x))⁻¹ ≠ 0)
    (hZ1 : 0 < 1 - laguerreLogisticFn μ lam x) :
    laguerreDeriv (laguerreLogisticFn μ lam) x +
        laguerreLogisticCoeff (laguerreLogisticFn μ lam) x *
          deriv (laguerreLogisticFn μ lam) x =
      lam * laguerreLogisticFn μ lam x * (1 - laguerreLogisticFn μ lam x) := by
  simpa using genLaguerreLogisticFn_ode (ν := 0) (by simpa using he) (by simpa using hd)
    (by simpa using hZ1)

/-- On the nonnegative half-line $x \ge 0$, for $\nu > -1$, $\mu > 0$, and $\lambda \ge 0$,
`genLaguerreLogisticFn ν μ lam x` takes values strictly inside $(0, 1)$ and satisfies the
generalized Laguerre logistic differential equation unconditionally. -/
theorem genLaguerreLogisticFn_ode_of_nonneg {ν μ lam x : ℝ}
    (hν : -1 < ν) (hμ : 0 < μ) (hlam : 0 ≤ lam) (hx : 0 ≤ x) :
    (0 < genLaguerreLogisticFn ν μ lam x ∧ genLaguerreLogisticFn ν μ lam x < 1) ∧
      genLaguerreDeriv ν (genLaguerreLogisticFn ν μ lam) x +
        laguerreLogisticCoeff (genLaguerreLogisticFn ν μ lam) x *
          deriv (genLaguerreLogisticFn ν μ lam) x =
      lam * genLaguerreLogisticFn ν μ lam x * (1 - genLaguerreLogisticFn ν μ lam x) := by
  have he_pos : 0 < tricomiExp ν (lam * x) := tricomiExp_pos hν (mul_nonneg hlam hx)
  have hterm_pos : 0 < μ * (tricomiExp ν (lam * x))⁻¹ := by positivity
  have hden_gt : 1 < 1 + μ * (tricomiExp ν (lam * x))⁻¹ := by linarith
  have hden_pos : 0 < 1 + μ * (tricomiExp ν (lam * x))⁻¹ := by linarith
  have hZ_pos : 0 < genLaguerreLogisticFn ν μ lam x := by
    rw [genLaguerreLogisticFn_def]
    positivity
  have hZ_lt : genLaguerreLogisticFn ν μ lam x < 1 := by
    rw [genLaguerreLogisticFn_def, div_lt_one hden_pos]
    exact hden_gt
  refine ⟨⟨hZ_pos, hZ_lt⟩, ?_⟩
  exact genLaguerreLogisticFn_ode he_pos.ne' hden_pos.ne' (sub_pos.mpr hZ_lt)

/-- On the nonnegative half-line $x \ge 0$, for $\mu > 0$ and $\lambda \ge 0$,
`laguerreLogisticFn μ lam x` takes values strictly inside $(0, 1)$ and satisfies the Laguerre
logistic differential equation unconditionally. -/
theorem laguerreLogisticFn_ode_of_nonneg {μ lam x : ℝ}
    (hμ : 0 < μ) (hlam : 0 ≤ lam) (hx : 0 ≤ x) :
    (0 < laguerreLogisticFn μ lam x ∧ laguerreLogisticFn μ lam x < 1) ∧
      laguerreDeriv (laguerreLogisticFn μ lam) x +
        laguerreLogisticCoeff (laguerreLogisticFn μ lam) x *
          deriv (laguerreLogisticFn μ lam) x =
      lam * laguerreLogisticFn μ lam x * (1 - laguerreLogisticFn μ lam x) := by
  simpa using genLaguerreLogisticFn_ode_of_nonneg (ν := 0) (by norm_num) hμ hlam hx

end Papers.arxiv_2308_06135
