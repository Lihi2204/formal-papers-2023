module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Johannes G. Borgqvist, Fredrik Ohlsson,
Xingjian Zhou, Ruth E. Baker, "Construction of integrable generalised travelling wave models and
analytical solutions using Lie symmetries", arXiv:2310.08296 (v1),
https://arxiv.org/abs/2310.08296. Original paper copyright (c) 2023 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import Papers.arxiv_2310_08296.CanonicalCoordinates
public import Papers.arxiv_2310_08296.CanonicalQuadrature

import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Analytical Sigmoid Solutions, Canonical Derivation, and Zero-Root Family

This module formalizes Section 3.2 (`thm:analytical_solution`, Remark 1, Eqs. `eq:param_class`,
`eq:analytical_solution`, lines 267–286) and Supplementary Material Section 4 (lines 582–606) of
Johannes G. Borgqvist, Fredrik Ohlsson, Xingjian Zhou, and Ruth E. Baker, *Construction of
integrable generalised travelling wave models and analytical solutions using Lie symmetries*
(`arXiv:2310.08296v1`):

1. **Analytical sigmoid family and parameter roots (Theorem 1)**:
   Defines `carryingCapacity`, `analyticalSolution`, and `IsParameterRoot` ($0 = F_{zG}(\omega) -
   (Kp + 1)\omega^2$), establishes equivalence with constant solutions $r_1 = \omega$ of the
   reduced autonomous first-order ODE (`isParameterRoot_iff_satisfiesReducedFirstOrderODE_const`),
   and proves that whenever $K\omega > 0$, $p \neq 0$, and $1 + \Upsilon\exp(pz) > 0$,
   `analyticalSolution K p omega Upsilon` satisfies $r_1 = \omega$, $w = (Kp + 1)\omega^2 =
   F_{zG}(\omega)$, and the autonomous second-order ODE class (`eq:general_class_autonomous`).
2. **Canonical-coordinate derivation and pull-back (Supplementary Material Section 4)**:
   Pulls back `canonicalR2Solution` via $(s_2, r_2)$ to `analyticalSolution` with integration
   constant $\Upsilon = K p \tilde{\Upsilon}$ (`canonicalR2Solution_to_analyticalSolution`), proves
   that the printed ratio $\tilde{\Upsilon}/(Kp)$ on line 605 disagrees whenever $Kp \neq 1$ and
   $\tilde{\Upsilon} > 0$ (`canonicalR2Solution_paperReparam_ne`), and proves that every positive
   differentiable solution on an open preconnected interval having constant invariant
   $r_1(u(z), u'(z)) = \omega$ ($K, p, \omega > 0$) has the exact `analyticalSolution` form
   (`exists_analyticalSolution_of_invariantR1_eq`).
3. **Zero-root exponential family (Remark 1)**:
   Proves that when $\omega = 0$ is a parameter root ($F_{zG}(0) = 0$) and $K \neq 0$,
   $\Upsilon \neq 0$, the exponential solution `zeroRootSolution K Upsilon z = Upsilon * exp(-z/K)`
   satisfies $r_1 = 0$ and the autonomous ODE class on all of $\mathbb{R}$.

## Main declarations

* `Papers.«arxiv-2310.08296».carryingCapacity`,
  `Papers.«arxiv-2310.08296».analyticalSolution`,
  `Papers.«arxiv-2310.08296».IsParameterRoot`,
  `Papers.«arxiv-2310.08296».isParameterRoot_iff_satisfiesReducedFirstOrderODE_const`:
  carrying capacity, sigmoid waveform, and algebraic parameter-root condition.
* `Papers.«arxiv-2310.08296».invariantR1_analyticalSolution`,
  `Papers.«arxiv-2310.08296».invariantW_analyticalSolution`,
  `Papers.«arxiv-2310.08296».satisfiesAutonomousClassAt_analyticalSolution`,
  `Papers.«arxiv-2310.08296».satisfiesAutonomousClass_analyticalSolution`,
  `Papers.«arxiv-2310.08296».satisfiesAutonomousClass_analyticalSolution_univ`,
  `Papers.«arxiv-2310.08296».exists_analyticalSolution_of_exists_isParameterRoot`: Theorem 1 ODE
  verification on $\{z \mid 1 + \Upsilon\exp(pz) > 0\}$.
* `Papers.«arxiv-2310.08296».canonicalR2Solution_to_analyticalSolution`,
  `Papers.«arxiv-2310.08296».canonicalR2Solution_paperReparam_ne`,
  `Papers.«arxiv-2310.08296».exists_analyticalSolution_of_invariantR1_eq`: canonical pull-back and
  uniqueness derivation of `analyticalSolution` from $r_1 = \omega$.
* `Papers.«arxiv-2310.08296».zeroRootSolution`,
  `Papers.«arxiv-2310.08296».satisfiesAutonomousClassAt_zeroRootSolution`: Remark 1 ($\omega = 0$).

## Source correspondence

* Theorem 1 (`\label{thm:analytical_solution}`, Eqs. `\label{eq:param_class}`,
  `\label{eq:analytical_solution}`, lines 267–280):
  `Papers.«arxiv-2310.08296».IsParameterRoot`, `Papers.«arxiv-2310.08296».analyticalSolution`,
  `Papers.«arxiv-2310.08296».satisfiesAutonomousClassAt_analyticalSolution`,
  `Papers.«arxiv-2310.08296».satisfiesAutonomousClass_analyticalSolution`,
  `Papers.«arxiv-2310.08296».exists_analyticalSolution_of_exists_isParameterRoot`.
* Remark 1 (Section 3.2, line 285):
  `Papers.«arxiv-2310.08296».zeroRootSolution`,
  `Papers.«arxiv-2310.08296».satisfiesAutonomousClassAt_zeroRootSolution`.
* Supplementary Material Section 4 (lines 582–606):
  `Papers.«arxiv-2310.08296».isParameterRoot_iff_satisfiesReducedFirstOrderODE_const`,
  `Papers.«arxiv-2310.08296».canonicalR2Solution_to_analyticalSolution`,
  `Papers.«arxiv-2310.08296».canonicalR2Solution_paperReparam_ne`,
  `Papers.«arxiv-2310.08296».exists_analyticalSolution_of_invariantR1_eq`.

## Formalization notes

* **Supplementary Material Section 3, line 605 ($\Upsilon = K p \tilde{\Upsilon}$)**:
  Line 605 prints $\Upsilon = \tilde{\Upsilon} / (K p)$ when pulling back `eq:solution_2`, whereas
  $K p (s_2(z) + \tilde{\Upsilon}) = \exp(-pz)(1 + K p \tilde{\Upsilon}\exp(pz))$ gives
  $\Upsilon = K p \tilde{\Upsilon}$ (`canonicalR2Solution_to_analyticalSolution`, refuted for
  $\tilde{\Upsilon} > 0, Kp \neq 1$ in `canonicalR2Solution_paperReparam_ne`).
-/

public section

namespace Papers.arxiv_2310_08296

/-! ### 1. Analytical Solution Family and Algebraic Parameter-Root Condition -/

/-- The carrying capacity $(K\omega)^{-1/(Kp)}$ of the analytical travelling-wave solution
family. -/
noncomputable def carryingCapacity (K p omega : ℝ) : ℝ :=
  1 / (K * omega) ^ (1 / (K * p))

theorem carryingCapacity_def (K p omega : ℝ) :
    carryingCapacity K p omega = 1 / (K * omega) ^ (1 / (K * p)) := by rfl

@[simp, grind =]
theorem carryingCapacity_apply (K p omega : ℝ) :
    carryingCapacity K p omega = 1 / (K * omega) ^ (1 / (K * p)) := by rfl

/-- The analytical sigmoid solution curve
$$u(z) = \left(\frac{1}{(K\omega)^{1/(Kp)}}\right)
  \left(\frac{1}{(1 + \Upsilon \exp(pz))^{1/(Kp)}}\right)$$
associated with a non-zero root $\omega$ of $0 = F_{zG}(\omega) - (Kp + 1)\omega^2$ and integration
constant $\Upsilon$. -/
noncomputable def analyticalSolution (K p omega Upsilon z : ℝ) : ℝ :=
  (1 / (K * omega) ^ (1 / (K * p))) * (1 / (1 + Upsilon * Real.exp (p * z)) ^ (1 / (K * p)))

theorem analyticalSolution_def (K p omega Upsilon z : ℝ) :
    analyticalSolution K p omega Upsilon z =
      (1 / (K * omega) ^ (1 / (K * p))) *
        (1 / (1 + Upsilon * Real.exp (p * z)) ^ (1 / (K * p))) := by rfl

@[simp, grind =]
theorem analyticalSolution_apply (K p omega Upsilon z : ℝ) :
    analyticalSolution K p omega Upsilon z =
      (1 / (K * omega) ^ (1 / (K * p))) *
        (1 / (1 + Upsilon * Real.exp (p * z)) ^ (1 / (K * p))) := by rfl

/-- The algebraic parameter-root condition
$$0 = F_{zG}(\omega) - (Kp + 1)\omega^2$$
characterizing constant first-order invariant solutions $r_1(u(z), u'(z)) = \omega$ of the
integrable autonomous second-order ODE class. -/
def IsParameterRoot (K p : ℝ) (F_zG : ℝ → ℝ) (omega : ℝ) : Prop :=
  0 = F_zG omega - (K * p + 1) * omega ^ 2

theorem isParameterRoot_def (K p : ℝ) (F_zG : ℝ → ℝ) (omega : ℝ) :
    IsParameterRoot K p F_zG omega = (0 = F_zG omega - (K * p + 1) * omega ^ 2) := by rfl

@[simp, grind =]
theorem isParameterRoot_iff (K p : ℝ) (F_zG : ℝ → ℝ) (omega : ℝ) :
    IsParameterRoot K p F_zG omega ↔ 0 = F_zG omega - (K * p + 1) * omega ^ 2 := by rfl

/-- If $\omega$ satisfies `IsParameterRoot K p F_zG omega`, then
$F_{zG}(\omega) = (Kp + 1)\omega^2$. -/
theorem eq_mul_sq_of_isParameterRoot {K p : ℝ} {F_zG : ℝ → ℝ} {omega : ℝ}
    (h : IsParameterRoot K p F_zG omega) :
    F_zG omega = (K * p + 1) * omega ^ 2 := by
  rw [isParameterRoot_iff] at h
  linarith

/-- Substituting a constant first-order invariant ansatz $r_1(s_1) = \omega$ into the reduced
first-order ODE $K r_1 \frac{\mathrm{d}r_1}{\mathrm{d}s_1} = F_{zG}(r_1) - (Kp + 1)r_1^2$ yields
the algebraic root condition `IsParameterRoot K p F_zG omega` (`eq:param_class`). -/
theorem isParameterRoot_iff_satisfiesReducedFirstOrderODE_const
    (K p : ℝ) (F_zG : ℝ → ℝ) (omega s₁ : ℝ) :
    IsParameterRoot K p F_zG omega ↔
      SatisfiesReducedFirstOrderODE K p F_zG omega (deriv (fun _ : ℝ ↦ omega) s₁) := by
  rw [isParameterRoot_iff, satisfiesReducedFirstOrderODE_iff, deriv_const, mul_zero]

/-! ### 2. Theorem 1: Derivatives, Invariants, and ODE Satisfaction -/

/-- Factorization of `analyticalSolution` into the product of `carryingCapacity` and the
$z$-dependent sigmoid factor $(1 + \Upsilon \exp(pz))^{-1/(Kp)}$. -/
theorem analyticalSolution_eq_carryingCapacity_mul (K p omega Upsilon z : ℝ) :
    analyticalSolution K p omega Upsilon z =
      carryingCapacity K p omega *
        (1 / (1 + Upsilon * Real.exp (p * z)) ^ (1 / (K * p))) := by
  rw [analyticalSolution_def, carryingCapacity_def]

/-- For $K\omega > 0$, the carrying capacity $(K\omega)^{-1/(Kp)}$ is strictly positive. -/
theorem carryingCapacity_pos {K p omega : ℝ} (hKomega : 0 < K * omega) :
    0 < carryingCapacity K p omega := by
  rw [carryingCapacity_def]
  exact one_div_pos.mpr (Real.rpow_pos_of_pos hKomega _)

/-- For $K\omega > 0$ and $1 + \Upsilon\exp(pz) > 0$, the analytical solution $u(z)$ is strictly
positive. -/
theorem analyticalSolution_pos {K p omega Upsilon z : ℝ} (hKomega : 0 < K * omega)
    (hpos : 0 < 1 + Upsilon * Real.exp (p * z)) :
    0 < analyticalSolution K p omega Upsilon z := by
  rw [analyticalSolution_eq_carryingCapacity_mul]
  exact mul_pos (carryingCapacity_pos hKomega)
    (one_div_pos.mpr (Real.rpow_pos_of_pos hpos _))

private lemma ne_zero_left_of_mul_pos {a b : ℝ} (h : 0 < a * b) : a ≠ 0 := by
  intro ha
  rw [ha, zero_mul] at h
  exact lt_irrefl 0 h

private lemma one_div_rpow_inv_rpow {x q : ℝ} (hx : 0 < x) (hq : q ≠ 0) :
    (1 / x ^ (1 / q)) ^ q = 1 / x := by
  rw [one_div, Real.inv_rpow (le_of_lt (Real.rpow_pos_of_pos hx _)),
    ← Real.rpow_mul (le_of_lt hx), one_div_mul_cancel hq, Real.rpow_one, one_div]

/-- Raising `analyticalSolution K p omega Upsilon z` to the power $Kp$ recovers
$\frac{1}{K\omega(1 + \Upsilon\exp(pz))}$ whenever $K\omega > 0$, $p \neq 0$, and
$1 + \Upsilon\exp(pz) > 0$. -/
theorem analyticalSolution_rpow_kp {K p omega Upsilon z : ℝ} (hKomega : 0 < K * omega)
    (hp : p ≠ 0) (hpos : 0 < 1 + Upsilon * Real.exp (p * z)) :
    (analyticalSolution K p omega Upsilon z) ^ (K * p) =
      1 / (K * omega * (1 + Upsilon * Real.exp (p * z))) := by
  have hK : K ≠ 0 := ne_zero_left_of_mul_pos hKomega
  have hKp : K * p ≠ 0 := mul_ne_zero hK hp
  rw [analyticalSolution_def,
    Real.mul_rpow (le_of_lt (one_div_pos.mpr (Real.rpow_pos_of_pos hKomega _)))
      (le_of_lt (one_div_pos.mpr (Real.rpow_pos_of_pos hpos _))),
    one_div_rpow_inv_rpow hKomega hKp, one_div_rpow_inv_rpow hpos hKp,
    one_div_mul_one_div]

private lemma hasDerivAt_analyticalSigmoidFactor {K p Upsilon z : ℝ}
    (hK : K ≠ 0) (hp : p ≠ 0) (hpos : 0 < 1 + Upsilon * Real.exp (p * z)) :
    HasDerivAt (fun w ↦ 1 / (1 + Upsilon * Real.exp (p * w)) ^ (1 / (K * p)))
      (-(1 / K) * (Upsilon * Real.exp (p * z) / (1 + Upsilon * Real.exp (p * z))) *
        (1 / (1 + Upsilon * Real.exp (p * z)) ^ (1 / (K * p)))) z := by
  have hdenom : 1 + Upsilon * Real.exp (p * z) ≠ 0 := ne_of_gt hpos
  have hrpow_pos : 0 < (1 + Upsilon * Real.exp (p * z)) ^ (1 / (K * p)) :=
    Real.rpow_pos_of_pos hpos _
  have hrpow_ne : (1 + Upsilon * Real.exp (p * z)) ^ (1 / (K * p)) ≠ 0 := ne_of_gt hrpow_pos
  have hlin : HasDerivAt (fun w ↦ p * w) p z := by
    simpa using (hasDerivAt_id z).const_mul p
  have hq :
      HasDerivAt (fun w ↦ 1 + Upsilon * Real.exp (p * w))
        (Upsilon * (Real.exp (p * z) * p)) z := by
    simpa using (hlin.exp.const_mul Upsilon).const_add 1
  have hpow :
      HasDerivAt (fun w ↦ (1 + Upsilon * Real.exp (p * w)) ^ (1 / (K * p)))
        (Upsilon * (Real.exp (p * z) * p) * (1 / (K * p)) *
          (1 + Upsilon * Real.exp (p * z)) ^ (1 / (K * p) - 1)) z :=
    hq.rpow_const (p := 1 / (K * p)) (Or.inl hdenom)
  have hinv :
      HasDerivAt (fun w ↦ ((1 + Upsilon * Real.exp (p * w)) ^ (1 / (K * p)))⁻¹)
        (-(Upsilon * (Real.exp (p * z) * p) * (1 / (K * p)) *
            (1 + Upsilon * Real.exp (p * z)) ^ (1 / (K * p) - 1)) /
          ((1 + Upsilon * Real.exp (p * z)) ^ (1 / (K * p))) ^ 2) z :=
    hpow.inv hrpow_ne
  simp only [one_div] at hinv ⊢
  convert hinv using 1
  have hsub :
      (1 + Upsilon * Real.exp (p * z)) ^ ((K * p)⁻¹ - 1) =
        (1 + Upsilon * Real.exp (p * z)) ^ (K * p)⁻¹ /
          (1 + Upsilon * Real.exp (p * z)) := by
    rw [Real.rpow_sub hpos, Real.rpow_one]
  rw [hsub]
  field_simp

/-- First derivative of `analyticalSolution K p omega Upsilon` at any point $z$ where
$1 + \Upsilon\exp(pz) > 0$ (with $K \neq 0$ and $p \neq 0$). -/
theorem hasDerivAt_analyticalSolution {K p omega Upsilon z : ℝ}
    (hK : K ≠ 0) (hp : p ≠ 0) (hpos : 0 < 1 + Upsilon * Real.exp (p * z)) :
    HasDerivAt (analyticalSolution K p omega Upsilon)
      (-(1 / K) * (Upsilon * Real.exp (p * z) / (1 + Upsilon * Real.exp (p * z))) *
        analyticalSolution K p omega Upsilon z) z := by
  have hsig :=
    (hasDerivAt_analyticalSigmoidFactor hK hp hpos).const_mul (carryingCapacity K p omega)
  have hfun :
      (fun y ↦ carryingCapacity K p omega *
          (1 / (1 + Upsilon * Real.exp (p * y)) ^ (1 / (K * p)))) =
        analyticalSolution K p omega Upsilon := by
    ext y
    exact (analyticalSolution_eq_carryingCapacity_mul K p omega Upsilon y).symm
  rw [hfun] at hsig
  convert hsig using 1
  rw [analyticalSolution_eq_carryingCapacity_mul]
  ring

/-- Explicit first-derivative formula for `analyticalSolution K p omega Upsilon` when $K \neq 0$,
$p \neq 0$, and $1 + \Upsilon\exp(pz) > 0$. -/
theorem deriv_analyticalSolution {K p omega Upsilon z : ℝ}
    (hK : K ≠ 0) (hp : p ≠ 0) (hpos : 0 < 1 + Upsilon * Real.exp (p * z)) :
    deriv (analyticalSolution K p omega Upsilon) z =
      -(1 / K) * (Upsilon * Real.exp (p * z) / (1 + Upsilon * Real.exp (p * z))) *
        analyticalSolution K p omega Upsilon z :=
  (hasDerivAt_analyticalSolution hK hp hpos).deriv

/-- Logarithmic derivative identity
$$\frac{u'(z)}{u(z)} + \frac{1}{K} = \frac{1}{K(1 + \Upsilon\exp(pz))}$$
for `u = analyticalSolution K p omega Upsilon` when $K\omega > 0$, $p \neq 0$, and
$1 + \Upsilon\exp(pz) > 0$. -/
theorem deriv_analyticalSolution_div_add {K p omega Upsilon z : ℝ}
    (hKomega : 0 < K * omega) (hp : p ≠ 0) (hpos : 0 < 1 + Upsilon * Real.exp (p * z)) :
    deriv (analyticalSolution K p omega Upsilon) z /
        analyticalSolution K p omega Upsilon z + 1 / K =
      1 / (K * (1 + Upsilon * Real.exp (p * z))) := by
  have hK : K ≠ 0 := ne_zero_left_of_mul_pos hKomega
  have hu : analyticalSolution K p omega Upsilon z ≠ 0 :=
    ne_of_gt (analyticalSolution_pos hKomega hpos)
  have hdenom : 1 + Upsilon * Real.exp (p * z) ≠ 0 := ne_of_gt hpos
  rw [deriv_analyticalSolution hK hp hpos]
  field_simp
  ring

/-- **Constancy of the first-order differential invariant $r_1$ along `analyticalSolution`**:
for $K\omega > 0$, $p \neq 0$, and $1 + \Upsilon\exp(pz) > 0$, the first-order invariant
$r_1(u(z), u'(z))$ evaluates identically to $\omega$. -/
theorem invariantR1_analyticalSolution {K p omega Upsilon z : ℝ}
    (hKomega : 0 < K * omega) (hp : p ≠ 0) (hpos : 0 < 1 + Upsilon * Real.exp (p * z)) :
    invariantR1 K p (analyticalSolution K p omega Upsilon z)
      (deriv (analyticalSolution K p omega Upsilon) z) = omega := by
  have hK : K ≠ 0 := ne_zero_left_of_mul_pos hKomega
  have hKomega_ne : K * omega ≠ 0 := ne_of_gt hKomega
  have hdenom : 1 + Upsilon * Real.exp (p * z) ≠ 0 := ne_of_gt hpos
  rw [invariantR1_def, analyticalSolution_rpow_kp hKomega hp hpos,
    deriv_analyticalSolution_div_add hKomega hp hpos]
  field_simp

/-- The analytical sigmoid profile $u = \mathrm{analyticalSolution}(K, p, \omega, \Upsilon)$
satisfies the autonomous first-order power-law differential equation
$$u'(z) = \omega u(z)^{Kp + 1} - \frac{1}{K} u(z)$$
whenever $K\omega > 0$, $p \neq 0$, and $1 + \Upsilon\exp(pz) > 0$. -/
theorem deriv_analyticalSolution_eq_sub {K p omega Upsilon z : ℝ}
    (hKomega : 0 < K * omega) (hp : p ≠ 0) (hpos : 0 < 1 + Upsilon * Real.exp (p * z)) :
    deriv (analyticalSolution K p omega Upsilon) z =
      omega * (analyticalSolution K p omega Upsilon z) ^ (K * p + 1) -
        (1 / K) * analyticalSolution K p omega Upsilon z := by
  have hu_pos : 0 < analyticalSolution K p omega Upsilon z :=
    analyticalSolution_pos hKomega hpos
  have hu_ne : analyticalSolution K p omega Upsilon z ≠ 0 := ne_of_gt hu_pos
  have hdiv := div_eq_invariantR1_mul_rpow_sub (K := K) (p := p)
    (uz := deriv (analyticalSolution K p omega Upsilon) z) hu_pos
  rw [invariantR1_analyticalSolution hKomega hp hpos] at hdiv
  have hpow :
      (analyticalSolution K p omega Upsilon z) ^ (K * p + 1) =
        (analyticalSolution K p omega Upsilon z) ^ (K * p) *
          analyticalSolution K p omega Upsilon z := by
    rw [Real.rpow_add hu_pos, Real.rpow_one]
  rw [hpow]
  calc
    deriv (analyticalSolution K p omega Upsilon) z
      = (deriv (analyticalSolution K p omega Upsilon) z /
          analyticalSolution K p omega Upsilon z) *
          analyticalSolution K p omega Upsilon z := by
        field_simp
    _ = (omega * (analyticalSolution K p omega Upsilon z) ^ (K * p) - 1 / K) *
          analyticalSolution K p omega Upsilon z := by
        rw [hdiv]
    _ = omega * ((analyticalSolution K p omega Upsilon z) ^ (K * p) *
          analyticalSolution K p omega Upsilon z) -
          (1 / K) * analyticalSolution K p omega Upsilon z := by
        ring

/-- Second derivative of `analyticalSolution K p omega Upsilon` expressed in terms of $u(z)$ and
$u'(z)$ when $K\omega > 0$, $p \neq 0$, and $1 + \Upsilon\exp(pz) > 0$. -/
theorem deriv2_analyticalSolution {K p omega Upsilon z : ℝ}
    (hKomega : 0 < K * omega) (hp : p ≠ 0) (hpos : 0 < 1 + Upsilon * Real.exp (p * z)) :
    deriv (deriv (analyticalSolution K p omega Upsilon)) z =
      (omega * (K * p + 1) * (analyticalSolution K p omega Upsilon z) ^ (K * p) - 1 / K) *
        deriv (analyticalSolution K p omega Upsilon) z := by
  have hK : K ≠ 0 := ne_zero_left_of_mul_pos hKomega
  have hu_pos : 0 < analyticalSolution K p omega Upsilon z :=
    analyticalSolution_pos hKomega hpos
  have hu_ne : analyticalSolution K p omega Upsilon z ≠ 0 := ne_of_gt hu_pos
  have hcont : Continuous (fun w ↦ 1 + Upsilon * Real.exp (p * w)) := by fun_prop
  have hev : ∀ᶠ w in nhds z, 0 < 1 + Upsilon * Real.exp (p * w) :=
    (hcont.tendsto z).eventually (lt_mem_nhds hpos)
  have heq :
      deriv (analyticalSolution K p omega Upsilon) =ᶠ[nhds z]
        fun w ↦
          omega * (analyticalSolution K p omega Upsilon w) ^ (K * p + 1) -
            (1 / K) * analyticalSolution K p omega Upsilon w :=
    hev.mono fun w hw ↦ deriv_analyticalSolution_eq_sub hKomega hp hw
  have hu_deriv :
      HasDerivAt (analyticalSolution K p omega Upsilon)
        (deriv (analyticalSolution K p omega Upsilon) z) z :=
    (hasDerivAt_analyticalSolution hK hp hpos).differentiableAt.hasDerivAt
  have hrpow :
      HasDerivAt (fun w ↦ (analyticalSolution K p omega Upsilon w) ^ (K * p + 1))
        (deriv (analyticalSolution K p omega Upsilon) z * (K * p + 1) *
          (analyticalSolution K p omega Upsilon z) ^ (K * p + 1 - 1)) z :=
    hu_deriv.rpow_const (p := K * p + 1) (Or.inl hu_ne)
  have hdiff :
      HasDerivAt
        (fun w ↦
          omega * (analyticalSolution K p omega Upsilon w) ^ (K * p + 1) -
            (1 / K) * analyticalSolution K p omega Upsilon w)
        (omega * (deriv (analyticalSolution K p omega Upsilon) z * (K * p + 1) *
            (analyticalSolution K p omega Upsilon z) ^ (K * p + 1 - 1)) -
          (1 / K) * deriv (analyticalSolution K p omega Upsilon) z) z :=
    (hrpow.const_mul omega).sub (hu_deriv.const_mul (1 / K))
  rw [heq.deriv_eq, hdiff.deriv, add_sub_cancel_right]
  ring

/-- Evaluation of the second-order differential operator
`autonomousClassLHS` along `analyticalSolution K p omega Upsilon`:
$$u''(z) + \frac{2 + Kp}{K}u'(z) + \frac{1 + Kp}{K^2}u(z) = (Kp + 1)\omega^2 u(z)^{2Kp + 1}.$$ -/
theorem autonomousClassLHS_analyticalSolution {K p omega Upsilon z : ℝ}
    (hKomega : 0 < K * omega) (hp : p ≠ 0) (hpos : 0 < 1 + Upsilon * Real.exp (p * z)) :
    autonomousClassLHS K p (analyticalSolution K p omega Upsilon z)
      (deriv (analyticalSolution K p omega Upsilon) z)
      (deriv (deriv (analyticalSolution K p omega Upsilon)) z) =
      (K * p + 1) * omega ^ 2 *
        (analyticalSolution K p omega Upsilon z) ^ (2 * K * p + 1) := by
  have hK : K ≠ 0 := ne_zero_left_of_mul_pos hKomega
  have hu_pos : 0 < analyticalSolution K p omega Upsilon z :=
    analyticalSolution_pos hKomega hpos
  rw [autonomousClassLHS_def, deriv2_analyticalSolution hKomega hp hpos,
    deriv_analyticalSolution_eq_sub hKomega hp hpos]
  set u := analyticalSolution K p omega Upsilon z
  have hpow1 : u ^ (K * p + 1) = u ^ (K * p) * u := by
    rw [Real.rpow_add hu_pos, Real.rpow_one]
  have hpow2 : u ^ (2 * K * p + 1) = (u ^ (K * p)) ^ 2 * u := by
    have h2 : 2 * K * p + 1 = K * p + K * p + 1 := by ring
    rw [h2, Real.rpow_add hu_pos, Real.rpow_add hu_pos, Real.rpow_one, sq]
  rw [hpow1, hpow2]
  field_simp
  ring

/-- Evaluation of the second-order differential invariant $w(u(z), u'(z), u''(z))$ along
`analyticalSolution K p omega Upsilon`: for $K\omega > 0$, $p \neq 0$, and
$1 + \Upsilon\exp(pz) > 0$, $w$ is constant and equals $(Kp + 1)\omega^2$. -/
theorem invariantW_analyticalSolution {K p omega Upsilon z : ℝ}
    (hKomega : 0 < K * omega) (hp : p ≠ 0) (hpos : 0 < 1 + Upsilon * Real.exp (p * z)) :
    invariantW K p (analyticalSolution K p omega Upsilon z)
      (deriv (analyticalSolution K p omega Upsilon) z)
      (deriv (deriv (analyticalSolution K p omega Upsilon)) z) =
      (K * p + 1) * omega ^ 2 := by
  have hu_pos : 0 < analyticalSolution K p omega Upsilon z :=
    analyticalSolution_pos hKomega hpos
  have hrpow_ne : (analyticalSolution K p omega Upsilon z) ^ (2 * K * p + 1) ≠ 0 :=
    ne_of_gt (Real.rpow_pos_of_pos hu_pos _)
  rw [invariantW_eq_div_autonomousClassLHS, autonomousClassLHS_analyticalSolution hKomega hp hpos]
  field_simp

/-- **Pointwise analytical solution theorem**: if $\omega$ is a parameter root of
$0 = F_{zG}(\omega) - (Kp + 1)\omega^2$ with $K\omega > 0$ and $p \neq 0$, then
`analyticalSolution K p omega Upsilon` satisfies the autonomous second-order ODE class at every
point $z \in \mathbb{R}$ where $1 + \Upsilon\exp(pz) > 0$. -/
theorem satisfiesAutonomousClassAt_analyticalSolution {K p omega Upsilon z : ℝ}
    {F_zG : ℝ → ℝ} (hroot : IsParameterRoot K p F_zG omega)
    (hKomega : 0 < K * omega) (hp : p ≠ 0) (hpos : 0 < 1 + Upsilon * Real.exp (p * z)) :
    SatisfiesAutonomousClassAt K p F_zG (analyticalSolution K p omega Upsilon) z := by
  rw [satisfiesAutonomousClassAt_iff, autonomousClassRHS_def,
    autonomousClassLHS_analyticalSolution hKomega hp hpos,
    invariantR1_analyticalSolution hKomega hp hpos,
    eq_mul_sq_of_isParameterRoot hroot]
  ring

/-- **Domain analytical solution theorem**: if $\omega$ is a parameter root of
$0 = F_{zG}(\omega) - (Kp + 1)\omega^2$ with $K\omega > 0$ and $p \neq 0$, then
`analyticalSolution K p omega Upsilon` satisfies `SatisfiesAutonomousClass K p F_zG` on any domain
$S \subseteq \mathbb{R}$ on which $1 + \Upsilon\exp(pz) > 0$. -/
theorem satisfiesAutonomousClass_analyticalSolution {K p omega Upsilon : ℝ}
    {F_zG : ℝ → ℝ} {S : Set ℝ} (hroot : IsParameterRoot K p F_zG omega)
    (hKomega : 0 < K * omega) (hp : p ≠ 0)
    (hS : ∀ z ∈ S, 0 < 1 + Upsilon * Real.exp (p * z)) :
    SatisfiesAutonomousClass K p F_zG (analyticalSolution K p omega Upsilon) S := by
  rw [satisfiesAutonomousClass_iff]
  exact fun z hz ↦ satisfiesAutonomousClassAt_analyticalSolution hroot hKomega hp (hS z hz)

/-- For $\Upsilon \ge 0$, $1 + \Upsilon\exp(pz) > 0$ holds for all $z \in \mathbb{R}$, so
`analyticalSolution K p omega Upsilon` satisfies the autonomous second-order ODE class on all of
$\mathbb{R}$. -/
theorem satisfiesAutonomousClass_analyticalSolution_univ {K p omega Upsilon : ℝ}
    {F_zG : ℝ → ℝ} (hroot : IsParameterRoot K p F_zG omega)
    (hKomega : 0 < K * omega) (hp : p ≠ 0) (hUps : 0 ≤ Upsilon) :
    SatisfiesAutonomousClass K p F_zG (analyticalSolution K p omega Upsilon) Set.univ := by
  refine satisfiesAutonomousClass_analyticalSolution hroot hKomega hp fun z _ ↦ ?_
  have hnonneg : 0 ≤ Upsilon * Real.exp (p * z) :=
    mul_nonneg hUps (le_of_lt (Real.exp_pos _))
  linarith

/-- **Existential analytical solution theorem**: if there exists $\omega \in \mathbb{R}$ solving
$0 = F_{zG}(\omega) - (Kp + 1)\omega^2$ with $K\omega > 0$ and $p \neq 0$, then there exists
$\omega$ with $K\omega > 0$ such that `analyticalSolution K p omega Upsilon` satisfies the
integrable autonomous second-order ODE class at every point $z \in \mathbb{R}$ where
$1 + \Upsilon\exp(pz) > 0$. -/
theorem exists_analyticalSolution_of_exists_isParameterRoot {K p : ℝ} {F_zG : ℝ → ℝ}
    (hp : p ≠ 0) (hex : ∃ omega : ℝ, IsParameterRoot K p F_zG omega ∧ 0 < K * omega) :
    ∃ omega : ℝ, 0 < K * omega ∧
      ∀ Upsilon z : ℝ, 0 < 1 + Upsilon * Real.exp (p * z) →
        SatisfiesAutonomousClassAt K p F_zG (analyticalSolution K p omega Upsilon) z := by
  obtain ⟨omega, hroot, hKomega⟩ := hex
  exact ⟨omega, hKomega,
    fun Upsilon z hpos ↦ satisfiesAutonomousClassAt_analyticalSolution hroot hKomega hp hpos⟩

/-! ### 3. Supplementary Material Section 4: Pull-Back and Derivation from $r_1 = \omega$ -/

/-- Transforming the canonical-coordinate curve $r_2(s_2)$ back to original coordinates $(z, u)$
via $s_2(z) = \frac{1}{Kp}\exp(-pz)$ and $u(z) = r_2(s_2(z))\exp(-z/K)$ produces
`analyticalSolution K p omega (K * p * UpsilonTilde) z` with the reparameterized integration
constant $\Upsilon = K p \tilde{\Upsilon}$. -/
theorem canonicalR2Solution_to_analyticalSolution {K p omega UpsilonTilde z : ℝ}
    (hKp : 0 < K * p)
    (hpos : 0 < 1 + K * p * UpsilonTilde * Real.exp (p * z)) :
    canonicalR2Solution K p omega UpsilonTilde (canonicalS2 K p z) *
        Real.exp (-(z / K)) =
      analyticalSolution K p omega (K * p * UpsilonTilde) z := by
  rw [canonicalR2Solution_mul_exp_eq hKp hpos, analyticalSolution_def]

/-- Whenever $K, p, \omega, \tilde{\Upsilon} > 0$ and $Kp \neq 1$, the curve obtained by
transforming `canonicalR2Solution` to original coordinates $(z, u)$ at $z = 0$ differs from
`analyticalSolution` evaluated with the ratio $\Upsilon = \tilde{\Upsilon}/(Kp)$. -/
theorem canonicalR2Solution_paperReparam_ne {K p omega UpsilonTilde : ℝ}
    (hK : 0 < K) (hp : 0 < p) (homega : 0 < omega) (hUps : 0 < UpsilonTilde)
    (hKp_ne_one : K * p ≠ 1) :
    canonicalR2Solution K p omega UpsilonTilde (canonicalS2 K p 0) *
        Real.exp (-(0 / K)) ≠
      analyticalSolution K p omega (UpsilonTilde / (K * p)) 0 := by
  have hKp : 0 < K * p := mul_pos hK hp
  have hKomega : 0 < K * omega := mul_pos hK homega
  have hpos1 : 0 < 1 + K * p * UpsilonTilde * Real.exp (p * 0) := by positivity
  have hpos2 : 0 < 1 + (UpsilonTilde / (K * p)) * Real.exp (p * 0) := by positivity
  rw [canonicalR2Solution_to_analyticalSolution hKp hpos1]
  intro heq
  have hrpow_eq :
      (analyticalSolution K p omega (K * p * UpsilonTilde) 0) ^ (K * p) =
        (analyticalSolution K p omega (UpsilonTilde / (K * p)) 0) ^ (K * p) :=
    congrArg (fun x : ℝ ↦ x ^ (K * p)) heq
  rw [analyticalSolution_rpow_kp hKomega (ne_of_gt hp) hpos1,
    analyticalSolution_rpow_kp hKomega (ne_of_gt hp) hpos2] at hrpow_eq
  simp only [mul_zero, Real.exp_zero, mul_one] at hrpow_eq
  have hdenom1_ne : K * omega * (1 + K * p * UpsilonTilde) ≠ 0 := by positivity
  have hdenom2_ne : K * omega * (1 + UpsilonTilde / (K * p)) ≠ 0 := by positivity
  have hKomega_ne : K * omega ≠ 0 := ne_of_gt hKomega
  have hKp_ne : K * p ≠ 0 := ne_of_gt hKp
  have hUps_ne : UpsilonTilde ≠ 0 := ne_of_gt hUps
  have h_inv :
      K * omega * (1 + K * p * UpsilonTilde) =
        K * omega * (1 + UpsilonTilde / (K * p)) := by
    simp only [one_div] at hrpow_eq
    exact inv_inj.mp hrpow_eq
  have h_add : 1 + K * p * UpsilonTilde = 1 + UpsilonTilde / (K * p) :=
    mul_left_cancel₀ hKomega_ne h_inv
  have h_sq : (K * p) ^ 2 = 1 := by
    have h_mul : K * p * UpsilonTilde = UpsilonTilde / (K * p) := by linarith
    have h_cleared : K * p * UpsilonTilde * (K * p) = UpsilonTilde :=
      ((div_eq_iff hKp_ne).mp h_mul.symm).symm
    have h_factor : ((K * p) ^ 2 - 1) * UpsilonTilde = 0 := by
      linear_combination h_cleared
    rcases mul_eq_zero.mp h_factor with hsq0 | hU0
    · linarith
    · exact False.elim (hUps_ne hU0)
  have hKp_eq_one : K * p = 1 := by nlinarith
  exact hKp_ne_one hKp_eq_one

private lemma differentiableAt_zFromS2 {K p s₂ : ℝ} (hK : K ≠ 0) (hp : p ≠ 0) (hs : s₂ ≠ 0) :
    DifferentiableAt ℝ (zFromS2 K p) s₂ := by
  have hKps : K * p * s₂ ≠ 0 := mul_ne_zero (mul_ne_zero hK hp) hs
  have hlin : HasDerivAt (fun s ↦ K * p * s) (K * p) s₂ := by
    simpa using (hasDerivAt_id s₂).const_mul (K * p)
  have hlog : HasDerivAt (fun s ↦ Real.log (K * p * s)) ((K * p) / (K * p * s₂)) s₂ :=
    hlin.log hKps
  have hfn : (fun s ↦ -(1 / p) * Real.log (K * p * s)) = zFromS2 K p := by
    ext s; rw [zFromS2_def]
  rw [← hfn]
  exact (hlog.const_mul (-(1 / p))).differentiableAt

/-- **Derivation and uniqueness of `analyticalSolution` from $r_1 = \omega$**:
on a nonempty open preconnected interval $I \subseteq \mathbb{R}$, any positive differentiable
function $u : I \to (0, \infty)$ having constant first-order differential invariant
$r_1(u(z), u'(z)) = \omega$ with $K, p, \omega > 0$ equals `analyticalSolution K p omega Upsilon`
on $I$ for some constant $\Upsilon \in \mathbb{R}$ satisfying $1 + \Upsilon\exp(pz) > 0$ on $I$. -/
theorem exists_analyticalSolution_of_invariantR1_eq {K p omega : ℝ} {I : Set ℝ} {u : ℝ → ℝ}
    (hI_open : IsOpen I) (hI_conn : IsPreconnected I) (hI_ne : I.Nonempty)
    (hK : 0 < K) (hp : 0 < p) (homega : 0 < omega)
    (hu_pos : ∀ z ∈ I, 0 < u z) (hu_diff : DifferentiableOn ℝ u I)
    (hr1 : ∀ z ∈ I, invariantR1 K p (u z) (deriv u z) = omega) :
    ∃ Upsilon : ℝ, ∀ z ∈ I,
      0 < 1 + Upsilon * Real.exp (p * z) ∧ u z = analyticalSolution K p omega Upsilon z := by
  have hKp : 0 < K * p := mul_pos hK hp
  have hKomega : 0 < K * omega := mul_pos hK homega
  let J : Set ℝ := {s₂ : ℝ | 0 < s₂ ∧ zFromS2 K p s₂ ∈ I}
  have hJ_image : J = canonicalS2 K p '' I := by
    ext s₂
    constructor
    · rintro ⟨hs₂, hz⟩
      exact ⟨zFromS2 K p s₂, hz, canonicalS2_zFromS2 hK.ne' hp.ne' (mul_pos hKp hs₂)⟩
    · rintro ⟨z, hz, rfl⟩
      refine ⟨pos_of_mul_pos_right (mul_canonicalS2_pos z hK.ne' hp.ne') hKp.le, ?_⟩
      rwa [zFromS2_canonicalS2 z hK.ne' hp.ne']
  have hJ_open : IsOpen J := by
    rw [isOpen_iff_mem_nhds]
    intro s₂ ⟨hs₂_pos, hz_mem⟩
    have hz_at : ContinuousAt (zFromS2 K p) s₂ :=
      (differentiableAt_zFromS2 hK.ne' hp.ne' hs₂_pos.ne').continuousAt
    exact Filter.inter_mem (isOpen_Ioi.mem_nhds hs₂_pos)
      (hz_at.preimage_mem_nhds (hI_open.mem_nhds hz_mem))
  have hJ_conn : IsPreconnected J := by
    rw [hJ_image]
    have hcs2_fn : canonicalS2 K p = fun z ↦ (1 / (K * p)) * Real.exp (-p * z) := by
      ext z; rw [canonicalS2_def]
    rw [hcs2_fn]
    exact hI_conn.image _
      (by fun_prop : Continuous fun z ↦ (1 / (K * p)) * Real.exp (-p * z)).continuousOn
  have hJ_ne : J.Nonempty := by
    obtain ⟨z₀, hz₀⟩ := hI_ne
    rw [hJ_image]
    exact ⟨canonicalS2 K p z₀, z₀, hz₀, rfl⟩
  let r₂ : ℝ → ℝ := fun s₂ ↦ invariantR2 K (zFromS2 K p s₂) (u (zFromS2 K p s₂))
  have hr₂_pos : ∀ s ∈ J, 0 < r₂ s := by
    intro s ⟨_, hz⟩
    dsimp only [r₂]
    rw [invariantR2_def]
    exact mul_pos (hu_pos _ hz) (Real.exp_pos _)
  have hr₂_diff_at : ∀ s ∈ J, DifferentiableAt ℝ r₂ s := by
    intro s ⟨hs_pos, hz_mem⟩
    have hz_at := differentiableAt_zFromS2 hK.ne' hp.ne' hs_pos.ne'
    have hu_at := (hu_diff _ hz_mem).differentiableAt (hI_open.mem_nhds hz_mem)
    have hinv_at := differentiableAt_invariantR2 K (zFromS2 K p s) (u (zFromS2 K p s))
    change DifferentiableAt ℝ
      (Function.uncurry (invariantR2 K) ∘ fun s' ↦ (zFromS2 K p s', u (zFromS2 K p s'))) s
    exact hinv_at.comp s (hz_at.prodMk (hu_at.comp s hz_at))
  have hu_comp : (fun z' ↦ uFromCanonical2 K p r₂ (canonicalS2 K p z')) = u := by
    ext z'
    rw [uFromCanonical2_canonicalS2 r₂ z' hK.ne' hp.ne']
    dsimp only [r₂]
    rw [zFromS2_canonicalS2 z' hK.ne' hp.ne', invariantR2_def, mul_assoc, ← Real.exp_add]
    have h0 : z' / K + -(1 / K) * z' = 0 := by ring
    rw [h0, Real.exp_zero, mul_one]
  have hode : ∀ s ∈ J, canonicalV K p (r₂ s) (deriv r₂ s) = omega := by
    intro s hs
    have hs_mem := hs
    rw [hJ_image] at hs_mem
    obtain ⟨z, hz, rfl⟩ := hs_mem
    have h1 := invariantR1_uFromCanonical2_comp_canonicalS2 z (hr₂_diff_at _ hs)
      (hr₂_pos _ hs) hK.ne' hp.ne'
    have hu_val : uFromCanonical2 K p r₂ (canonicalS2 K p z) = u z := congrFun hu_comp z
    have hdu_val : deriv (fun z' ↦ uFromCanonical2 K p r₂ (canonicalS2 K p z')) z = deriv u z := by
      rw [hu_comp]
    rw [← h1, hu_val, hdu_val, hr1 z hz]
  obtain ⟨UpsilonTilde, huniq⟩ :=
    unique_canonicalR2Solution hJ_open hJ_conn hJ_ne hKomega hKp hr₂_pos
      (fun s hs ↦ (hr₂_diff_at s hs).differentiableWithinAt) hode
  refine ⟨K * p * UpsilonTilde, fun z hz ↦ ?_⟩
  have hs_mem : canonicalS2 K p z ∈ J := by
    rw [hJ_image]
    exact ⟨z, hz, rfl⟩
  obtain ⟨hs_add, hr2_eq⟩ := huniq (canonicalS2 K p z) hs_mem
  have hprod :
      K * p * (canonicalS2 K p z + UpsilonTilde) =
        Real.exp (-p * z) * (1 + (K * p * UpsilonTilde) * Real.exp (p * z)) := by
    rw [canonicalS2_def]
    have hexp_cancel : Real.exp (-p * z) * Real.exp (p * z) = 1 := by
      rw [← Real.exp_add]
      simp
    have hKp_ne : K * p ≠ 0 := hKp.ne'
    calc
      K * p * (1 / (K * p) * Real.exp (-p * z) + UpsilonTilde)
        = Real.exp (-p * z) + (K * p * UpsilonTilde) * 1 := by
          rw [mul_add, ← mul_assoc, mul_one_div_cancel hKp_ne, one_mul, mul_one]
      _ = Real.exp (-p * z) +
            (K * p * UpsilonTilde) * (Real.exp (-p * z) * Real.exp (p * z)) := by
          rw [hexp_cancel]
      _ = Real.exp (-p * z) * (1 + (K * p * UpsilonTilde) * Real.exp (p * z)) := by ring
  have hden_pos : 0 < 1 + (K * p * UpsilonTilde) * Real.exp (p * z) := by
    have hmul_pos : 0 < Real.exp (-p * z) * (1 + (K * p * UpsilonTilde) * Real.exp (p * z)) := by
      rw [← hprod]
      exact mul_pos hKp hs_add
    exact pos_of_mul_pos_right hmul_pos (Real.exp_pos _).le
  refine ⟨hden_pos, ?_⟩
  have hu_eq_r2 : u z = r₂ (canonicalS2 K p z) * Real.exp (-(z / K)) := by
    dsimp only [r₂]
    rw [zFromS2_canonicalS2 z hK.ne' hp.ne', invariantR2_def, mul_assoc, ← Real.exp_add]
    have h0 : z / K + -(z / K) = 0 := by ring
    rw [h0, Real.exp_zero, mul_one]
  rw [hu_eq_r2, hr2_eq, canonicalR2Solution_to_analyticalSolution hKp hden_pos]

/-! ### 4. Remark 1: Zero Parameter Root ($\omega = 0$) and Exponential Solutions -/

/-- The exponential solution family
$$u(z) = \Upsilon \exp\left(-\frac{1}{K} z\right)$$
associated with the zero root $\omega = 0$ of $0 = F_{zG}(\omega) - (Kp + 1)\omega^2$. -/
noncomputable def zeroRootSolution (K Upsilon z : ℝ) : ℝ :=
  Upsilon * Real.exp (-(1 / K) * z)

theorem zeroRootSolution_def (K Upsilon z : ℝ) :
    zeroRootSolution K Upsilon z = Upsilon * Real.exp (-(1 / K) * z) := by rfl

@[simp, grind =]
theorem zeroRootSolution_apply (K Upsilon z : ℝ) :
    zeroRootSolution K Upsilon z = Upsilon * Real.exp (-(1 / K) * z) := by rfl

/-- First derivative of `zeroRootSolution K Upsilon`:
$u'(z) = -\frac{1}{K} u(z)$. -/
theorem hasDerivAt_zeroRootSolution (K Upsilon z : ℝ) :
    HasDerivAt (zeroRootSolution K Upsilon) (-(1 / K) * zeroRootSolution K Upsilon z) z := by
  have hlin : HasDerivAt (fun w ↦ -(1 / K) * w) (-(1 / K)) z := by
    simpa using (hasDerivAt_id z).const_mul (-(1 / K))
  have hexp :
      HasDerivAt (zeroRootSolution K Upsilon)
        (Upsilon * (Real.exp (-(1 / K) * z) * -(1 / K))) z :=
    hlin.exp.const_mul Upsilon
  convert hexp using 1
  rw [zeroRootSolution_def]
  ring

/-- Explicit first-derivative formula for `zeroRootSolution K Upsilon`. -/
theorem deriv_zeroRootSolution (K Upsilon z : ℝ) :
    deriv (zeroRootSolution K Upsilon) z = -(1 / K) * zeroRootSolution K Upsilon z :=
  (hasDerivAt_zeroRootSolution K Upsilon z).deriv

/-- Explicit second-derivative formula for `zeroRootSolution K Upsilon`:
$u''(z) = \frac{1}{K^2} u(z)$. -/
theorem deriv2_zeroRootSolution (K Upsilon z : ℝ) :
    deriv (deriv (zeroRootSolution K Upsilon)) z =
      (1 / K ^ 2) * zeroRootSolution K Upsilon z := by
  have hfun :
      deriv (zeroRootSolution K Upsilon) =
        fun w ↦ -(1 / K) * zeroRootSolution K Upsilon w := by
    ext w
    exact deriv_zeroRootSolution K Upsilon w
  rw [hfun, ((hasDerivAt_zeroRootSolution K Upsilon z).const_mul (-(1 / K))).deriv]
  ring

/-- The exponential solution `zeroRootSolution K Upsilon` annihilates `autonomousClassLHS`:
$$u''(z) + \frac{2 + Kp}{K}u'(z) + \frac{1 + Kp}{K^2}u(z) = 0$$
for every $K \neq 0$ and all $p, \Upsilon, z \in \mathbb{R}$. -/
theorem autonomousClassLHS_zeroRootSolution_eq_zero {K : ℝ} (p Upsilon z : ℝ) (hK : K ≠ 0) :
    autonomousClassLHS K p (zeroRootSolution K Upsilon z)
      (deriv (zeroRootSolution K Upsilon) z)
      (deriv (deriv (zeroRootSolution K Upsilon)) z) = 0 := by
  rw [autonomousClassLHS_def, deriv2_zeroRootSolution, deriv_zeroRootSolution]
  field_simp
  ring

/-- For $\Upsilon \neq 0$, the first-order differential invariant $r_1(u(z), u'(z))$ vanishes
identically along `zeroRootSolution K Upsilon`. -/
theorem invariantR1_zeroRootSolution_eq_zero {K : ℝ} (p Upsilon z : ℝ) (hUps : Upsilon ≠ 0) :
    invariantR1 K p (zeroRootSolution K Upsilon z)
      (deriv (zeroRootSolution K Upsilon) z) = 0 := by
  have hu_ne : zeroRootSolution K Upsilon z ≠ 0 := by
    rw [zeroRootSolution_def]
    exact mul_ne_zero hUps (Real.exp_ne_zero _)
  rw [invariantR1_def, deriv_zeroRootSolution]
  have hcancel :
      -(1 / K) * zeroRootSolution K Upsilon z / zeroRootSolution K Upsilon z + 1 / K = 0 := by
    field_simp
    ring
  rw [hcancel, mul_zero]

/-- **Zero-root analytical solution theorem**: if $\omega = 0$ is a parameter root of
$0 = F_{zG}(\omega) - (Kp + 1)\omega^2$ (i.e., $F_{zG}(0) = 0$) and $K \neq 0$, $\Upsilon \neq 0$,
then `zeroRootSolution K Upsilon` satisfies the autonomous second-order ODE class at every
$z \in \mathbb{R}$. -/
theorem satisfiesAutonomousClassAt_zeroRootSolution {K p : ℝ} {F_zG : ℝ → ℝ}
    (Upsilon z : ℝ) (hK : K ≠ 0) (hUps : Upsilon ≠ 0)
    (hroot : IsParameterRoot K p F_zG 0) :
    SatisfiesAutonomousClassAt K p F_zG (zeroRootSolution K Upsilon) z := by
  have hF0 : F_zG 0 = 0 := by
    have h := eq_mul_sq_of_isParameterRoot hroot
    linarith
  rw [satisfiesAutonomousClassAt_iff, autonomousClassRHS_def,
    autonomousClassLHS_zeroRootSolution_eq_zero p Upsilon z hK,
    invariantR1_zeroRootSolution_eq_zero p Upsilon z hUps, hF0, mul_zero]

end Papers.arxiv_2310_08296
