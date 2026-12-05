module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benjamin Doyon, Friedrich Hübner, Takato
   Yoshimura, "Generalised $T\bar{T}$-deformations of classical free particles",
   arXiv:2312.14855 (v1), https://arxiv.org/abs/2312.14855. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2312_14855.SystemDefs

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Geometry.Symplectic.Hamiltonian.Standard

/-!
# Generalised $T\bar{T}$-Deformation Flow of Semiclassical Bethe Systems

This module formalizes the generalised $T\bar{T}$-deformation flow of the semiclassical Bethe
Hamiltonians $H_{\lambda\psi}$ (`arXiv:2312.14855v1`), together with the polynomial specialisation
to conventional $T\bar{T}$-deformations, under standard Lean axioms:

1. Deformation function $w(x, \theta) = \frac{1}{2} \psi_x(x, \theta)$, its regularity, symmetry,
   finite spatial range, relation $\varphi(\theta) = 2 \int w_\theta(x, \theta)\,\mathrm{d}x$,
   exact sign-integral identity, and counterexample when $\psi(\varepsilon, \theta) +
   \psi(-\varepsilon, \theta) \neq 0$.
2. Explicit phase-space evaluation of the continuum density-current bilinear and the flow
   generator $X^\lambda(\mathbf{x}, \mathbf{p})$, closed-form fundamental-theorem simplification,
   $C^1$ regularity, and $\{H_{\lambda\psi}, X^\lambda\} = \Delta H_\lambda$.
3. Momentum-derivative formula for $\boldsymbol{\theta}^\lambda$, canonical bracket identity
   $\{\theta_i^\lambda, x_j\} = -(\Gamma_\lambda^{-1})_{ij}$, generator identity
   $\{\theta_i^\lambda, X^\lambda\} = \partial_\lambda \theta_i^\lambda$, and the deformation flow
   equation $\partial_\lambda H_{\lambda\psi} = \Delta H_\lambda$ on $[0, 1]$ interpolating
   between free particles at $\lambda = 0$ and $H_\psi$ at $\lambda = 1$.
4. Polynomial specialisation $w(x, \theta) = h(x) \sum_{c=0}^M w_c \theta^c$ in terms of tracer
   conserved densities and currents with repaired alternating binomial weights
   $w_{ab} = (-1)^b w_{a+b} \binom{a+b}{a}$, plus the counterexample showing that omitting
   $(-1)^b$ collapses the sum identically to zero.

## Main declarations

- `deformationW`, `contDiff_deformationW`, `deriv_deformationW_right`,
  `deriv_deformationW_right_nonneg`, `deformationW_neg`, `deformationW_eq_zero_of_abs_ge`,
  `scatteringShift_eq_two_mul_integral_deriv_deformationW`
- `integral_sign_mul_deformationW`, `scale_ψ_eq_mul_integral_sign_deformationW_of_add_eq_zero`,
  `ofScatteringShift_scale_ψ_eq_mul_integral_sign_deformationW`,
  `psiLambda_sign_integral_counterexample`
- `continuumDensity_continuumCurrent_eq_genTTBarRHS`, `ttbarGenerator`,
  `ttbarGenerator_eq_sum_psi`, `contDiff_ttbarGenerator`,
  `poissonBracket_hamiltonian_ttbarGenerator`
- `fderiv_asymptoticTheta_snd`, `poissonBracket_asymptoticTheta_coord_fst`, `deformationVec`,
  `poissonBracket_asymptoticTheta_ttbarGenerator`,
  `hasDerivWithinAt_asymptoticTheta_scale_eq_poissonBracket`,
  `hasDerivWithinAt_hamiltonian_scale_eq_genTTBarRHS`, `hamiltonian_scale_zero`,
  `hamiltonian_scale_one`
- `poissonBracket_asymptoticTheta_pow_hamiltonian`, `isConservedCurrent_asymptoticTheta_pow`,
  `ttbarBilinear_asymptoticTheta_pow_eq`, `sum_ttbarBilinear_polynomial_eq_genTTBarRHS`,
  `ttbarBilinear_asymptoticTheta_pow_swap`, `sum_ttbarBilinear_symm_weights_eq_zero`,
  `ttbar_conventional_unsigned_weights_counterexample`

## Source correspondence

- `main.tex`, Section 2.2 (`Theorem \ref{thsummaryttbar}`,
  `Remark 2.2`, `\eqref{Hhatsummary}`–`\eqref{TTbarconventional}`), Section 3.3
  (`Definition \ref{defigenTTbar}`, `\eqref{Hhat}`), and Section 4.4
  (`\eqref{w_def}`–`\eqref{theta_identity}`).

## Formalization notes

1. Sign-integral formula `\eqref{psilambda}` (`main.tex`, line 1062): integrating
   $w(x', \theta) = \frac{1}{2} \psi_x(x', \theta)$ against $\mathrm{sgn}(x - x')$ yields
   $\psi(x, \theta) - \frac{1}{2}\big(\psi(\varepsilon, \theta) + \psi(-\varepsilon, \theta)\big)$
   (`integral_sign_mul_deformationW`). Under the standing `BethePotential` hypotheses
   $\psi(-x, -\theta) = \psi(x, \theta)$ does not force $\psi(\varepsilon, \theta) +
   \psi(-\varepsilon, \theta) = 0$; for $\psi(x, \theta) = \cos\theta$ ($\varepsilon = 1$),
   $\psi^1(0, 0) = 1$ while the sign integral vanishes (`psiLambda_sign_integral_counterexample`).
   Equation `\eqref{psilambda}` holds whenever $\psi(\varepsilon, \theta) +
   \psi(-\varepsilon, \theta) = 0$ (including `BethePotential.ofScatteringShift`), and the
   downstream Section 4.4 proofs depend only on spatial differences and derivatives of $\psi$.
2. Conventional polynomial $T\bar{T}$ weights (`Remark 2.2`, `\eqref{TTbarconventional}`,
   `main.tex`, line 411): expanding $(\theta_i - \theta_j)^c$ requires alternating weights
   $w_{ab} = (-1)^b w_{a+b} \binom{a+b}{a}$ (`sum_ttbarBilinear_polynomial_eq_genTTBarRHS`).
   With the unsigned weights $w_{ab} = w_{a+b} \binom{a+b}{a}$ and an even spatial kernel,
   symmetry in $(a, b)$ contracted against the antisymmetric density-current bracket makes the sum
   vanish identically, giving $0 \neq -1$ on the mass-momentum deformation $w(\theta) = \theta / 2$
   at $N = 2$ (`ttbar_conventional_unsigned_weights_counterexample`).
-/

public section
noncomputable section
namespace Papers.arxiv_2312_14855

open Asymptotics Filter Function MeasureTheory Set
open scoped BigOperators ContDiff InnerProductSpace Topology

/-! ### 1. Deformation Function $w = \frac{1}{2} \psi_x$ and Sign-Integral Identity -/

/-- Two-body generalised $T\bar{T}$ deformation function
$w(x, \theta) = \frac{1}{2} \psi_x(x, \theta)$. -/
def deformationW (P : BethePotential) (z : ℝ × ℝ) : ℝ :=
  (1 / 2 : ℝ) * partialX P z.1 z.2

lemma deformationW_def (P : BethePotential) (z : ℝ × ℝ) :
    deformationW P z = (1 / 2 : ℝ) * partialX P z.1 z.2 := by rfl

@[grind =] lemma deformationW_apply (P : BethePotential) (x θ : ℝ) :
    deformationW P (x, θ) = (1 / 2 : ℝ) * partialX P x θ := by rfl

/-- Continuous differentiability of the deformation function $w \in C^1(\mathbb{R}^2)$. -/
theorem contDiff_deformationW (P : BethePotential) : ContDiff ℝ 1 (deformationW P) :=
  contDiff_const.mul (contDiff_partialX P)

/-- Momentum derivative of the deformation function:
$\partial_\theta w(x, \theta) = \frac{1}{2} \psi_{x\theta}(x, \theta)$. -/
theorem hasDerivAt_deformationW_right (P : BethePotential) (x θ : ℝ) :
    HasDerivAt (fun θ' ↦ deformationW P (x, θ')) ((1 / 2 : ℝ) * mixedDeriv P x θ) θ :=
  (hasDerivAt_partialX_right P x θ).const_mul (1 / 2 : ℝ)

/-- Explicit formula $\partial_\theta w(x, \theta) = \frac{1}{2} \psi_{x\theta}(x, \theta)$. -/
theorem deriv_deformationW_right (P : BethePotential) (x θ : ℝ) :
    deriv (fun θ' ↦ deformationW P (x, θ')) θ = (1 / 2 : ℝ) * mixedDeriv P x θ :=
  (hasDerivAt_deformationW_right P x θ).deriv

/-- Non-negativity $\partial_\theta w(x, \theta) \ge 0$ of the momentum derivative of $w$. -/
theorem deriv_deformationW_right_nonneg (P : BethePotential) (x θ : ℝ) :
    0 ≤ deriv (fun θ' ↦ deformationW P (x, θ')) θ := by
  rw [deriv_deformationW_right]
  exact mul_nonneg (by positivity) (mixedDeriv_nonneg P x θ)

/-- Joint oddness $w(-x, -\theta) = -w(x, \theta)$ under simultaneous inversion. -/
@[simp] theorem deformationW_neg (P : BethePotential) (x θ : ℝ) :
    deformationW P (-x, -θ) = -deformationW P (x, θ) := by
  simp only [deformationW_apply, partialX_neg]
  ring

@[simp] theorem deformationW_zero_zero (P : BethePotential) : deformationW P (0, 0) = 0 := by
  simp [deformationW_apply]

/-- Finite spatial range: $w(x, \theta) = 0$ whenever $|x| \ge \varepsilon$. -/
theorem deformationW_eq_zero_of_abs_ge (P : BethePotential) {x : ℝ} (θ : ℝ) (hx : P.ε ≤ |x|) :
    deformationW P (x, θ) = 0 := by
  rw [deformationW_apply, partialX_eq_zero_of_abs_ge P θ hx, mul_zero]

@[simp] theorem deformationW_zero (ε : ℝ) (hε : 0 < ε) (z : ℝ × ℝ) :
    deformationW (BethePotential.zero ε hε) z = 0 := by
  simp [deformationW_def]

@[simp] theorem deformationW_scale (P : BethePotential) {c : ℝ} (hc : 0 ≤ c) (z : ℝ × ℝ) :
    deformationW (P.scale hc) z = c * deformationW P z := by
  simp only [deformationW_def, BethePotential.partialX_scale]
  ring

/-- Integrability of $x \mapsto \partial_\theta w(x, \theta)$ over $\mathbb{R}$. -/
theorem integrable_deriv_deformationW_right (P : BethePotential) (θ : ℝ) :
    Integrable (fun x : ℝ ↦ deriv (fun θ' ↦ deformationW P (x, θ')) θ) := by
  simp_rw [deriv_deformationW_right]
  exact (integrable_mixedDeriv P θ).const_mul (1 / 2 : ℝ)

/-- Relation between the two-body scattering shift and the deformation function:
$\varphi(\theta) = 2 \int_{\mathbb{R}} \partial_\theta w(x, \theta)\,\mathrm{d}x$. -/
theorem scatteringShift_eq_two_mul_integral_deriv_deformationW (P : BethePotential) (θ : ℝ) :
    scatteringShift P θ = 2 * ∫ x : ℝ, deriv (fun θ' ↦ deformationW P (x, θ')) θ := by
  simp_rw [deriv_deformationW_right, MeasureTheory.integral_const_mul,
    scatteringShift_eq_integral P θ]
  ring

private lemma psi_eq_of_ge (P : BethePotential) {x : ℝ} (θ : ℝ) (hx : P.ε ≤ x) :
    P.ψ (x, θ) = P.ψ (P.ε, θ) := by
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun u _ ↦ hasDerivAt_partialX_left P u θ)
    ((contDiff_partialX_left P θ).continuous.intervalIntegrable P.ε x)
  have hz : (∫ u in P.ε..x, partialX P u θ) = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) fun u hu ↦
      partialX_eq_zero_of_abs_ge P θ ((uIcc_of_le hx ▸ hu).1.trans (le_abs_self u)),
      intervalIntegral.integral_zero]
  linarith

private lemma psi_eq_of_le (P : BethePotential) {x : ℝ} (θ : ℝ) (hx : x ≤ -P.ε) :
    P.ψ (x, θ) = P.ψ (-P.ε, θ) := by
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun u _ ↦ hasDerivAt_partialX_left P u θ)
    ((contDiff_partialX_left P θ).continuous.intervalIntegrable x (-P.ε))
  have hz : (∫ u in x..(-P.ε), partialX P u θ) = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) fun u hu ↦
      partialX_eq_zero_of_abs_ge P θ (by
        have hu' : u ≤ -P.ε := (uIcc_of_le hx ▸ hu).2
        rw [abs_of_nonpos (hu'.trans (by linarith [P.ε_pos]))]
        linarith),
      intervalIntegral.integral_zero]
  linarith

private lemma measurable_real_sign : Measurable Real.sign := by
  rw [show Real.sign = fun y : ℝ ↦ if y < 0 then (-1 : ℝ) else if 0 < y then 1 else 0 from
    funext fun _ ↦ rfl]
  exact Measurable.ite measurableSet_Iio measurable_const
    (Measurable.ite measurableSet_Ioi measurable_const measurable_const)

private lemma norm_real_sign_le_one (y : ℝ) : ‖Real.sign y‖ ≤ 1 := by
  simp only [Real.sign]
  split_ifs <;> norm_num

private lemma integrable_deformationW_left (P : BethePotential) (θ : ℝ) :
    Integrable (fun x : ℝ ↦ deformationW P (x, θ)) := by
  have hcont : Continuous (fun x : ℝ ↦ deformationW P (x, θ)) :=
    (contDiff_deformationW P).continuous.comp (continuous_id.prodMk continuous_const)
  refine hcont.continuousOn.integrableOn_Icc (a := -P.ε) (b := P.ε)
    |>.integrable_of_forall_notMem_eq_zero fun x hx ↦ ?_
  rw [mem_Icc, not_and_or, not_le, not_le] at hx
  refine deformationW_eq_zero_of_abs_ge P θ ?_
  rcases hx with hlt | hgt
  · rw [abs_of_neg (hlt.trans (by linarith [P.ε_pos]))]; linarith
  · exact hgt.le.trans (le_abs_self x)

/-- Integrability of $x' \mapsto \mathrm{sgn}(x - x') w(x', \theta)$ over $\mathbb{R}$. -/
theorem integrable_sign_mul_deformationW (P : BethePotential) (x θ : ℝ) :
    Integrable (fun x' : ℝ ↦ Real.sign (x - x') * deformationW P (x', θ)) :=
  (integrable_deformationW_left P θ).bdd_mul
    ((measurable_real_sign.comp (measurable_const.sub measurable_id)).aestronglyMeasurable)
    (Eventually.of_forall fun x' ↦ norm_real_sign_le_one (x - x'))

/-- Exact sign-integral identity: for every `BethePotential`,
$\int_{\mathbb{R}} \mathrm{sgn}(x - x') w(x', \theta)\,\mathrm{d}x' = \psi(x, \theta) -
\frac{1}{2}\big(\psi(\varepsilon, \theta) + \psi(-\varepsilon, \theta)\big)$. -/
theorem integral_sign_mul_deformationW (P : BethePotential) (x θ : ℝ) :
    (∫ x' : ℝ, Real.sign (x - x') * deformationW P (x', θ)) =
      P.ψ (x, θ) - (1 / 2 : ℝ) * (P.ψ (P.ε, θ) + P.ψ (-P.ε, θ)) := by
  set a := min (-P.ε) x
  set b := max P.ε x
  have ha : a ≤ x := min_le_right _ _
  have hb : x ≤ b := le_max_right _ _
  have haε : a ≤ -P.ε := min_le_left _ _
  have hbε : P.ε ≤ b := le_max_left _ _
  let f : ℝ → ℝ := fun x' ↦ Real.sign (x - x') * deformationW P (x', θ)
  have hsupp : (∫ x' : ℝ, f x') = ∫ x' in Ioc a b, f x' :=
    (MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero fun x' hx' ↦ by
      rw [mem_Ioc, not_and_or, not_lt, not_le] at hx'
      have hw : deformationW P (x', θ) = 0 := by
        refine deformationW_eq_zero_of_abs_ge P θ ?_
        rcases hx' with hle | hgt
        · rw [abs_of_nonpos ((hle.trans haε).trans (by linarith [P.ε_pos]))]
          linarith [hle.trans haε]
        · exact (hbε.trans hgt.le).trans (le_abs_self x')
      simp [f, hw]).symm
  have hunion : (∫ x' in Ioc a b, f x') =
      (∫ x' in Ioc a x, f x') + ∫ x' in Ioc x b, f x' := by
    rw [← Ioc_union_Ioc_eq_Ioc ha hb]
    exact MeasureTheory.setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
      (integrable_sign_mul_deformationW P x θ).integrableOn
      (integrable_sign_mul_deformationW P x θ).integrableOn
  have hcontW : Continuous (fun x' : ℝ ↦ deformationW P (x', θ)) :=
    (contDiff_deformationW P).continuous.comp (continuous_id.prodMk continuous_const)
  have hderivW : ∀ u : ℝ, HasDerivAt (fun u' ↦ (1 / 2 : ℝ) * P.ψ (u', θ))
      (deformationW P (u, θ)) u :=
    fun u ↦ (hasDerivAt_partialX_left P u θ).const_mul (1 / 2 : ℝ)
  have hleft : (∫ x' in Ioc a x, f x') = (1 / 2 : ℝ) * P.ψ (x, θ) - (1 / 2 : ℝ) * P.ψ (a, θ) := by
    rw [MeasureTheory.integral_Ioc_eq_integral_Ioo,
      MeasureTheory.setIntegral_congr_fun measurableSet_Ioo
        (g := fun x' ↦ deformationW P (x', θ)) (fun x' hx' ↦ by
          simp [f, Real.sign_of_pos (sub_pos.2 hx'.2)]),
      ← MeasureTheory.integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le ha]
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ ↦ hderivW u)
      (hcontW.intervalIntegrable a x)
  have hright : (∫ x' in Ioc x b, f x') =
      -((1 / 2 : ℝ) * P.ψ (b, θ) - (1 / 2 : ℝ) * P.ψ (x, θ)) := by
    rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioc
        (g := fun x' ↦ -deformationW P (x', θ)) (fun x' hx' ↦ by
          simp [f, Real.sign_of_neg (sub_neg.2 hx'.1)]),
      ← intervalIntegral.integral_of_le hb, intervalIntegral.integral_neg]
    exact congrArg Neg.neg (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ ↦ hderivW u)
      (hcontW.intervalIntegrable x b))
  rw [hsupp, hunion, hleft, hright, psi_eq_of_le P θ haε, psi_eq_of_ge P θ hbε]
  ring

/-- Rescaled sign-integral representation $\psi^\lambda(x, \theta) = \lambda \int_{\mathbb{R}}
\mathrm{sgn}(x - x') w(x', \theta)\,\mathrm{d}x'$ when the asymptotic boundary values cancel
($\psi(\varepsilon, \theta) + \psi(-\varepsilon, \theta) = 0$). -/
theorem scale_ψ_eq_mul_integral_sign_deformationW_of_add_eq_zero (P : BethePotential) {lam : ℝ}
    (hlam : 0 ≤ lam) (x θ : ℝ) (hsym : P.ψ (P.ε, θ) + P.ψ (-P.ε, θ) = 0) :
    (P.scale hlam).ψ (x, θ) =
      lam * ∫ x' : ℝ, Real.sign (x - x') * deformationW P (x', θ) := by
  rw [BethePotential.scale_ψ, integral_sign_mul_deformationW, hsym, mul_zero, sub_zero]

/-- Unconditional sign-integral representation for `BethePotential.ofScatteringShift`, whose
construction is odd in $x$ and therefore satisfies $\psi(\varepsilon, \theta) +
\psi(-\varepsilon, \theta) = 0$. -/
theorem ofScatteringShift_scale_ψ_eq_mul_integral_sign_deformationW (φ : ℝ → ℝ)
    (hφ_cd : ContDiff ℝ 1 φ) (hφ_nn : ∀ θ, 0 ≤ φ θ) (hφ_even : ∀ θ, φ (-θ) = φ θ)
    {ε : ℝ} (hε : 0 < ε) {lam : ℝ} (hlam : 0 ≤ lam) (x θ : ℝ) :
    ((BethePotential.ofScatteringShift φ hφ_cd hφ_nn hφ_even ε hε).scale hlam).ψ (x, θ) =
      lam * ∫ x' : ℝ, Real.sign (x - x') *
        deformationW (BethePotential.ofScatteringShift φ hφ_cd hφ_nn hφ_even ε hε) (x', θ) := by
  let P₀ := BethePotential.ofScatteringShift φ hφ_cd hφ_nn hφ_even ε hε
  refine scale_ψ_eq_mul_integral_sign_deformationW_of_add_eq_zero P₀ hlam x θ ?_
  have hint_neg : (∫ u in (0 : ℝ)..(-θ), φ u) = -(∫ u in (0 : ℝ)..θ, φ u) := by
    have h := intervalIntegral.integral_comp_neg φ (a := 0) (b := θ)
    simp only [neg_zero] at h
    rw [intervalIntegral.integral_symm (-θ) 0, ← h,
      intervalIntegral.integral_congr (g := φ) fun u _ ↦ hφ_even u]
  have h1 := BethePotential.ofScatteringShift_apply_eq_piecewise φ hφ_cd hφ_nn hφ_even hε
    (-P₀.ε) (-θ)
  have h2 := BethePotential.ofScatteringShift_apply_eq_piecewise φ hφ_cd hφ_nn hφ_even hε
    (-P₀.ε) θ
  have hev : P₀.ψ (-P₀.ε, -θ) = P₀.ψ (P₀.ε, θ) := P₀.even_neg P₀.ε θ
  change P₀.ψ (P₀.ε, θ) + P₀.ψ (-P₀.ε, θ) = 0
  rw [← hev, h1, h2, hint_neg]
  ring

/-- Counterexample to the unqualified sign-integral formula without boundary subtraction:
$\psi(x, \theta) = \cos\theta$ ($\varepsilon = 1$) defines a valid `BethePotential` with
$\psi^1(0, 0) = 1$, whereas $w(x', 0) = 0$ everywhere so $\int_{\mathbb{R}} \mathrm{sgn}(0 - x')
w(x', 0)\,\mathrm{d}x' = 0 \neq 1$. -/
theorem psiLambda_sign_integral_counterexample :
    ∃ P : BethePotential, P.ε = 1 ∧ (∀ x θ, P.ψ (x, θ) = Real.cos θ) ∧
      (P.scale zero_le_one).ψ (0, 0) = 1 ∧
      (∫ x' : ℝ, Real.sign (0 - x') * deformationW P (x', 0)) = 0 ∧
      (P.scale zero_le_one).ψ (0, 0) ≠
        (1 : ℝ) * ∫ x' : ℝ, Real.sign (0 - x') * deformationW P (x', 0) := by
  let P : BethePotential :=
    { ψ := fun z ↦ Real.cos z.2
      ε := 1
      ε_pos := zero_lt_one
      contDiff_ψ := Real.contDiff_cos.comp contDiff_snd
      mixed_nonneg := fun x θ ↦ by
        have hθ : (fun _ : ℝ ↦ deriv (fun θ' ↦ Real.cos θ') θ) = fun _ ↦ -Real.sin θ :=
          funext fun _ ↦ (Real.hasDerivAt_cos θ).deriv
        rw [hθ, deriv_const]
      even_neg := fun _ θ ↦ Real.cos_neg θ
      deriv_x_eq_zero := fun x θ _ ↦ deriv_const x (Real.cos θ) }
  refine ⟨P, rfl, fun _ _ ↦ rfl, ?_, ?_, ?_⟩
  · simp [P]
  · rw [integral_sign_mul_deformationW]
    simp [P]; norm_num
  · rw [integral_sign_mul_deformationW]
    simp [P]; norm_num

/-! ### 2. Continuum Bilinear Evaluation and Flow Generator $X^\lambda$ -/

/-- Explicit phase-space evaluation of the continuum density-current bilinear
$\int w(y - z', \theta - \alpha)\big(q_\theta(y) j_\alpha(z') - j_\theta(y) q_\alpha(z')\big)$
to `genTTBarRHS`. -/
theorem continuumDensity_continuumCurrent_eq_genTTBarRHS {N : ℕ} (H : V N × V N → ℝ)
    (θAsymp : V N × V N → V N) (w : ℝ × ℝ → ℝ) (z : V N × V N) :
    continuumDensity θAsymp z (fun p ↦ continuumCurrent H θAsymp z
        (fun q ↦ w (p.1 - q.1, p.2 - q.2))) -
      continuumCurrent H θAsymp z (fun p ↦ continuumDensity θAsymp z
        (fun q ↦ w (p.1 - q.1, p.2 - q.2))) =
      genTTBarRHS H θAsymp w z := by
  simp only [continuumDensity_apply, continuumCurrent_apply, genTTBarRHS_apply, Finset.mul_sum,
    ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- Phase-space generator $X^\lambda(\mathbf{x}, \mathbf{p}) = -\sum_{i,j} \int_{x_i}^\infty
w\big(u - x_j, \theta_i^\lambda(\mathbf{x}, \mathbf{p}) - \theta_j^\lambda(\mathbf{x},
\mathbf{p})\big)\,\mathrm{d}u$ of the generalised $T\bar{T}$-deformation flow. -/
def ttbarGenerator (P : BethePotential) {N : ℕ} {lam : ℝ} (hlam : 0 ≤ lam)
    (z : V N × V N) : ℝ :=
  - ∑ i : Fin N, ∑ j : Fin N,
    ∫ u in Ici (z.1 i),
      deformationW P (u - z.1 j,
        asymptoticTheta (P.scale hlam) z i - asymptoticTheta (P.scale hlam) z j)

lemma ttbarGenerator_def (P : BethePotential) {N : ℕ} {lam : ℝ} (hlam : 0 ≤ lam)
    (z : V N × V N) :
    ttbarGenerator P hlam z = - ∑ i : Fin N, ∑ j : Fin N,
      ∫ u in Ici (z.1 i),
        deformationW P (u - z.1 j,
          asymptoticTheta (P.scale hlam) z i - asymptoticTheta (P.scale hlam) z j) := by rfl

@[grind =] lemma ttbarGenerator_apply (P : BethePotential) {N : ℕ} {lam : ℝ} (hlam : 0 ≤ lam)
    (z : V N × V N) :
    ttbarGenerator P hlam z = - ∑ i : Fin N, ∑ j : Fin N,
      ∫ u in Ici (z.1 i),
        deformationW P (u - z.1 j,
          asymptoticTheta (P.scale hlam) z i - asymptoticTheta (P.scale hlam) z j) := by rfl

/-- Representation of the generator $X^\lambda$ as a bilinear pairing of the continuum density
$q_\theta^\lambda$ against the Heaviside-integrated kernel. -/
theorem ttbarGenerator_eq_continuumDensity (P : BethePotential) {N : ℕ} {lam : ℝ}
    (hlam : 0 ≤ lam) (z : V N × V N) :
    ttbarGenerator P hlam z =
      - continuumDensity (asymptoticTheta (P.scale hlam)) z (fun p ↦
        continuumDensity (asymptoticTheta (P.scale hlam)) z (fun q ↦
          ∫ u in Ici p.1, deformationW P (u - q.1, p.2 - q.2))) := by
  simp [ttbarGenerator_def]

/-- Exact evaluation of the half-line integral $\int_{x_0}^\infty w(u - y, \theta)\,\mathrm{d}u =
\frac{1}{2}\big(\psi(\varepsilon, \theta) - \psi(x_0 - y, \theta)\big)$. -/
theorem integral_Ici_deformationW (P : BethePotential) (x₀ y θ : ℝ) :
    (∫ u in Ici x₀, deformationW P (u - y, θ)) =
      (1 / 2 : ℝ) * (P.ψ (P.ε, θ) - P.ψ (x₀ - y, θ)) := by
  set b := max x₀ (y + P.ε)
  have hx₀ : x₀ ≤ b := le_max_left _ _
  have hby : P.ε ≤ b - y := by linarith [le_max_right x₀ (y + P.ε)]
  have hcont : Continuous (fun u : ℝ ↦ deformationW P (u - y, θ)) :=
    (contDiff_deformationW P).continuous.comp
      ((continuous_id.sub continuous_const).prodMk continuous_const)
  have hzero_Ioi : ∀ u ∈ Ioi b, deformationW P (u - y, θ) = 0 := fun u hu ↦ by
    have hgt : b < u := hu
    exact deformationW_eq_zero_of_abs_ge P θ ((by linarith : P.ε ≤ u - y).trans (le_abs_self _))
  have hint_Ioi : IntegrableOn (fun u ↦ deformationW P (u - y, θ)) (Ioi b) :=
    (integrableOn_zero : IntegrableOn (fun _ : ℝ ↦ (0 : ℝ)) (Ioi b) volume).congr_fun
      (fun u hu ↦ (hzero_Ioi u hu).symm) measurableSet_Ioi
  have hdisj : Disjoint (Icc x₀ b) (Ioi b) :=
    Set.disjoint_left.2 fun _ hu1 hu2 ↦ not_lt.2 hu1.2 hu2
  have hsub : (∫ u in Ici x₀, deformationW P (u - y, θ)) =
      ∫ u in Icc x₀ b, deformationW P (u - y, θ) := by
    rw [← Icc_union_Ioi_eq_Ici hx₀,
      MeasureTheory.setIntegral_union hdisj measurableSet_Ioi
        hcont.continuousOn.integrableOn_Icc hint_Ioi,
      MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero hzero_Ioi, add_zero]
  have hderiv : ∀ u : ℝ, HasDerivAt (fun u' ↦ (1 / 2 : ℝ) * P.ψ (u' - y, θ))
      (deformationW P (u - y, θ)) u := fun u ↦ by
    simpa [deformationW_apply] using
      ((hasDerivAt_partialX_left P (u - y) θ).comp u
        ((hasDerivAt_id u).sub_const y)).const_mul (1 / 2 : ℝ)
  rw [hsub, MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hx₀,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ ↦ hderiv u)
      (hcont.intervalIntegrable x₀ b), psi_eq_of_ge P θ hby]
  ring

/-- Closed-form potential representation of the flow generator:
$X^\lambda(\mathbf{x}, \mathbf{p}) = -\frac{1}{2} \sum_{i,j} \big(\psi(\varepsilon,
\theta_i^\lambda - \theta_j^\lambda) - \psi(x_i - x_j, \theta_i^\lambda -
\theta_j^\lambda)\big)$. -/
theorem ttbarGenerator_eq_sum_psi (P : BethePotential) {N : ℕ} {lam : ℝ} (hlam : 0 ≤ lam)
    (z : V N × V N) :
    ttbarGenerator P hlam z = -(1 / 2 : ℝ) * ∑ i : Fin N, ∑ j : Fin N,
      (P.ψ (P.ε, asymptoticTheta (P.scale hlam) z i - asymptoticTheta (P.scale hlam) z j) -
        P.ψ (z.1 i - z.1 j,
          asymptoticTheta (P.scale hlam) z i - asymptoticTheta (P.scale hlam) z j)) := by
  simp only [ttbarGenerator_def, integral_Ici_deformationW, ← Finset.mul_sum]
  ring

private abbrev projCoord {N : ℕ} (i : Fin N) : V N →L[ℝ] ℝ := EuclideanSpace.proj i

/-- Global $C^1$ regularity of the generalised $T\bar{T}$ generator $X^\lambda$ on phase space. -/
theorem contDiff_ttbarGenerator (P : BethePotential) {N : ℕ} {lam : ℝ} (hlam : 0 ≤ lam) :
    ContDiff ℝ 1 (ttbarGenerator P (N := N) hlam) := by
  rw [show ttbarGenerator P (N := N) hlam = fun z ↦ -(1 / 2 : ℝ) * ∑ i : Fin N, ∑ j : Fin N,
    (P.ψ (P.ε, asymptoticTheta (P.scale hlam) z i - asymptoticTheta (P.scale hlam) z j) -
      P.ψ (z.1 i - z.1 j,
        asymptoticTheta (P.scale hlam) z i - asymptoticTheta (P.scale hlam) z j)) from
    funext (ttbarGenerator_eq_sum_psi P hlam)]
  have hθ : ∀ i : Fin N, ContDiff ℝ 1 (fun z : V N × V N ↦ asymptoticTheta (P.scale hlam) z i) :=
    fun i ↦ (projCoord i).contDiff.comp (contDiff_asymptoticTheta (P.scale hlam))
  have hx : ∀ i : Fin N, ContDiff ℝ 1 (fun z : V N × V N ↦ z.1 i) :=
    fun i ↦ (projCoord i).contDiff.comp contDiff_fst
  have hψ : ContDiff ℝ 1 P.ψ := P.contDiff_ψ.of_le (by norm_num)
  exact contDiff_const.mul <| ContDiff.sum fun i _ ↦ ContDiff.sum fun j _ ↦
    (hψ.comp (contDiff_const.prodMk ((hθ i).sub (hθ j)))).sub
      (hψ.comp (((hx i).sub (hx j)).prodMk ((hθ i).sub (hθ j))))

/-- Particle-relabelling invariance of the flow generator $X^\lambda$. -/
theorem isRelabellingInvariant_ttbarGenerator (P : BethePotential) {N : ℕ} {lam : ℝ}
    (hlam : 0 ≤ lam) :
    IsRelabellingInvariant (ttbarGenerator P (N := N) hlam) := by
  rw [isRelabellingInvariant_iff]
  rintro σ ⟨x, p⟩
  simp only [permPhase_def, ttbarGenerator_eq_sum_psi, asymptoticTheta_permV, permV_apply]
  congr 1
  let g (a b : Fin N) : ℝ :=
    P.ψ (P.ε, asymptoticTheta (P.scale hlam) (x, p) a - asymptoticTheta (P.scale hlam) (x, p) b) -
      P.ψ (x a - x b,
        asymptoticTheta (P.scale hlam) (x, p) a - asymptoticTheta (P.scale hlam) (x, p) b)
  change (∑ i : Fin N, ∑ j : Fin N, g (σ i) (σ j)) = ∑ i : Fin N, ∑ j : Fin N, g i j
  simp_rw [fun i ↦ Equiv.sum_comp σ (g (σ i))]
  exact Equiv.sum_comp σ fun i ↦ ∑ j : Fin N, g i j

private lemma poissonBracket_ttbarGenerator_of_comm (P : BethePotential) {N : ℕ} {lam : ℝ}
    (hlam : 0 ≤ lam) {G : V N × V N → ℝ} {z : V N × V N}
    (hG : ∀ i : Fin N, (TauCeti.stdSymplecticForm (V := V N)).poissonBracket
      (fun w ↦ asymptoticTheta (P.scale hlam) w i) G z = 0) :
    (TauCeti.stdSymplecticForm (V := V N)).poissonBracket (ttbarGenerator P hlam) G z =
      ∑ i : Fin N, ∑ j : Fin N,
        (((TauCeti.stdSymplecticForm (V := V N)).poissonBracket (fun w ↦ w.1 i) G z) -
          ((TauCeti.stdSymplecticForm (V := V N)).poissonBracket (fun w ↦ w.1 j) G z)) *
          deformationW P (z.1 i - z.1 j,
            asymptoticTheta (P.scale hlam) z i - asymptoticTheta (P.scale hlam) z j) := by
  let ω₀ := TauCeti.stdSymplecticForm (V := V N)
  let θ_lam := asymptoticTheta (N := N) (P.scale hlam)
  let v := ω₀.hamiltonianVectorField G z
  have hθ_diff : ∀ i : Fin N, DifferentiableAt ℝ (fun w : V N × V N ↦ θ_lam w i) z := fun i ↦
    (((projCoord i).contDiff.comp (contDiff_asymptoticTheta (P.scale hlam))).differentiable
      one_ne_zero) z
  have hθ_v : ∀ i : Fin N, fderiv ℝ (fun w : V N × V N ↦ θ_lam w i) z v = 0 := fun i ↦ by
    simpa [ω₀, v, TauCeti.SymplecticForm.poissonBracket_eq_fderiv] using hG i
  have hx_fd : ∀ i : Fin N, HasFDerivAt (fun w : V N × V N ↦ w.1 i)
      ((projCoord i).comp (ContinuousLinearMap.fst ℝ (V N) (V N))) z :=
    fun i ↦ ((projCoord i).comp (ContinuousLinearMap.fst ℝ (V N) (V N))).hasFDerivAt
  have hx_v : ∀ i : Fin N, v.1 i = ω₀.poissonBracket (fun w ↦ w.1 i) G z := fun i ↦ by
    rw [TauCeti.SymplecticForm.poissonBracket_eq_fderiv, (hx_fd i).fderiv]
    rfl
  have hterm : ∀ i j : Fin N, HasFDerivAt
      (fun w : V N × V N ↦ P.ψ (P.ε, θ_lam w i - θ_lam w j) -
        P.ψ (w.1 i - w.1 j, θ_lam w i - θ_lam w j))
      ((partialTheta P P.ε (θ_lam z i - θ_lam z j) -
          partialTheta P (z.1 i - z.1 j) (θ_lam z i - θ_lam z j)) •
          (fderiv ℝ (fun w ↦ θ_lam w i) z - fderiv ℝ (fun w ↦ θ_lam w j) z) -
        partialX P (z.1 i - z.1 j) (θ_lam z i - θ_lam z j) •
          (((projCoord i).comp (ContinuousLinearMap.fst ℝ (V N) (V N))) -
            ((projCoord j).comp (ContinuousLinearMap.fst ℝ (V N) (V N))))) z := fun i j ↦ by
    have hdθ := (hθ_diff i).hasFDerivAt.sub (hθ_diff j).hasFDerivAt
    have hdx := (hx_fd i).sub (hx_fd j)
    have h1 := (hasFDerivAt_ψ P P.ε (θ_lam z i - θ_lam z j)).comp z
      ((hasFDerivAt_const P.ε z).prodMk hdθ)
    have h2 := (hasFDerivAt_ψ P (z.1 i - z.1 j) (θ_lam z i - θ_lam z j)).comp z
      (hdx.prodMk hdθ)
    refine (h1.sub h2).congr_fderiv (ContinuousLinearMap.ext fun u ↦ ?_)
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply, sub_apply,
      add_apply, smul_apply, zero_apply, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.coe_snd', smul_eq_mul]
    ring
  have hX_fd : HasFDerivAt (ttbarGenerator P hlam)
      (-(1 / 2 : ℝ) • ∑ i : Fin N, ∑ j : Fin N,
        ((partialTheta P P.ε (θ_lam z i - θ_lam z j) -
            partialTheta P (z.1 i - z.1 j) (θ_lam z i - θ_lam z j)) •
            (fderiv ℝ (fun w ↦ θ_lam w i) z - fderiv ℝ (fun w ↦ θ_lam w j) z) -
          partialX P (z.1 i - z.1 j) (θ_lam z i - θ_lam z j) •
            (((projCoord i).comp (ContinuousLinearMap.fst ℝ (V N) (V N))) -
              ((projCoord j).comp (ContinuousLinearMap.fst ℝ (V N) (V N)))))) z := by
    rw [show ttbarGenerator P (N := N) hlam = fun w ↦ -(1 / 2 : ℝ) * ∑ i : Fin N, ∑ j : Fin N,
      (P.ψ (P.ε, θ_lam w i - θ_lam w j) - P.ψ (w.1 i - w.1 j, θ_lam w i - θ_lam w j)) from
      funext (ttbarGenerator_eq_sum_psi P hlam)]
    exact (HasFDerivAt.fun_sum fun i _ ↦ HasFDerivAt.fun_sum fun j _ ↦ hterm i j).const_mul
      (-(1 / 2 : ℝ))
  rw [TauCeti.SymplecticForm.poissonBracket_eq_fderiv, hX_fd.fderiv]
  simp only [smul_apply, sum_apply, sub_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.coe_fst', projCoord, EuclideanSpace.coe_proj, hθ_v, sub_zero, mul_zero,
    zero_sub, smul_eq_mul, Finset.mul_sum, hx_v, deformationW_apply, ω₀, v]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- Generator bracket identity $\{H_{\lambda\psi}, X^\lambda\} = \Delta H_\lambda$. -/
theorem poissonBracket_hamiltonian_ttbarGenerator (P : BethePotential) {N : ℕ} {lam : ℝ}
    (hlam : 0 ≤ lam) (z : V N × V N) :
    (TauCeti.stdSymplecticForm (V := V N)).poissonBracket
        (hamiltonian (P.scale hlam)) (ttbarGenerator P hlam) z =
      genTTBarRHS (hamiltonian (P.scale hlam)) (asymptoticTheta (P.scale hlam))
        (deformationW P) z := by
  rw [← TauCeti.SymplecticForm.neg_poissonBracket,
    poissonBracket_ttbarGenerator_of_comm P hlam fun i ↦
      poissonBracket_asymptoticTheta_hamiltonian (P.scale hlam) i z,
    genTTBarRHS_apply]

/-! ### 3. Generator Identity for $\theta_i^\lambda$ and Flow of $H_{\lambda\psi}$ -/

/-- Partial Fréchet derivative of $\boldsymbol{\theta}(\mathbf{x}, \mathbf{p})$ with respect to
physical momentum $\mathbf{p}$: $\partial_{\mathbf{p}} \boldsymbol{\theta}(\mathbf{x},
\mathbf{p}) = \Gamma(\mathbf{x}, \boldsymbol{\theta}(\mathbf{x}, \mathbf{p}))^{-1}$. -/
theorem fderiv_asymptoticTheta_snd (Q : BethePotential) {N : ℕ} (z : V N × V N) (w : V N) :
    fderiv ℝ (asymptoticTheta Q) z (0, w) =
      (gaudinEquiv Q z.1 (asymptoticTheta Q z)).symm w := by
  let θ := asymptoticTheta Q z
  have hθ_eq : thetaOfXPDiffeo Q z.1 z.2 = θ := (asymptoticTheta_apply Q z).symm
  have hθ_diff : DifferentiableAt ℝ (thetaOfXPDiffeo Q z.1) z.2 :=
    (thetaOfXPDiffeo Q z.1).differentiable le_rfl z.2
  have hid : HasFDerivAt (fun p' : V N ↦ cbaP Q z.1 (thetaOfXPDiffeo Q z.1 p'))
      ((gaudinLin Q z.1 θ).comp (fderiv ℝ (thetaOfXPDiffeo Q z.1) z.2)) z.2 := by
    have hcba := hasFDerivAt_cbaP_right Q z.1 (thetaOfXPDiffeo Q z.1 z.2)
    rw [show gaudinLin Q z.1 (thetaOfXPDiffeo Q z.1 z.2) = gaudinLin Q z.1 θ by rw [hθ_eq]]
      at hcba
    exact hcba.comp z.2 hθ_diff.hasFDerivAt
  have hid' : HasFDerivAt (fun p' : V N ↦ cbaP Q z.1 (thetaOfXPDiffeo Q z.1 p'))
      (ContinuousLinearMap.id ℝ (V N)) z.2 := by
    rw [show (fun p' : V N ↦ cbaP Q z.1 (thetaOfXPDiffeo Q z.1 p')) = id from
      funext fun p' ↦ cbaP_thetaOfXPDiffeo Q z.1 p']
    exact hasFDerivAt_id z.2
  have hinv : fderiv ℝ (thetaOfXPDiffeo Q z.1) z.2 w = (gaudinEquiv Q z.1 θ).symm w := by
    apply (gaudinEquiv Q z.1 θ).injective
    rw [ContinuousLinearEquiv.apply_symm_apply, gaudinEquiv_apply]
    exact DFunLike.congr_fun (hid.unique hid') w
  have hcomp : HasFDerivAt (fun p' : V N ↦ asymptoticTheta Q (z.1, p'))
      ((fderiv ℝ (asymptoticTheta Q) z).comp
        ((0 : V N →L[ℝ] V N).prod (ContinuousLinearMap.id ℝ (V N)))) z.2 :=
    (((contDiff_asymptoticTheta Q).differentiable one_ne_zero z).hasFDerivAt.comp z.2
      ((hasFDerivAt_const z.1 z.2).prodMk (hasFDerivAt_id z.2)))
  have heq : fderiv ℝ (asymptoticTheta Q) z (0, w) =
      fderiv ℝ (thetaOfXPDiffeo Q z.1) z.2 w := by
    have h1 := DFunLike.congr_fun (hcomp.unique (by
      simpa [asymptoticTheta_apply] using hθ_diff.hasFDerivAt)) w
    simpa using h1
  exact heq.trans hinv

private lemma gaudinEquiv_symm_isSymmetric (Q : BethePotential) {N : ℕ} (x θ u v : V N) :
    ⟪(gaudinEquiv Q x θ).symm u, v⟫_ℝ = ⟪u, (gaudinEquiv Q x θ).symm v⟫_ℝ := by
  have h := gaudinLin_isSymmetric Q x θ ((gaudinEquiv Q x θ).symm u) ((gaudinEquiv Q x θ).symm v)
  have hu : ((gaudinLin Q x θ : V N →L[ℝ] V N) : V N →ₗ[ℝ] V N)
      ((gaudinEquiv Q x θ).symm u) = u :=
    (gaudinEquiv_apply Q x θ _).symm.trans ((gaudinEquiv Q x θ).apply_symm_apply u)
  have hv : ((gaudinLin Q x θ : V N →L[ℝ] V N) : V N →ₗ[ℝ] V N)
      ((gaudinEquiv Q x θ).symm v) = v :=
    (gaudinEquiv_apply Q x θ _).symm.trans ((gaudinEquiv Q x θ).apply_symm_apply v)
  rw [hu, hv] at h
  exact h.symm

private lemma gaudinEquiv_symm_single_comm (Q : BethePotential) {N : ℕ} (x θ : V N)
    (i j : Fin N) :
    ((gaudinEquiv Q x θ).symm (EuclideanSpace.single j (1 : ℝ))) i =
      ((gaudinEquiv Q x θ).symm (EuclideanSpace.single i (1 : ℝ))) j := by
  have h := gaudinEquiv_symm_isSymmetric Q x θ
    (EuclideanSpace.single j (1 : ℝ)) (EuclideanSpace.single i (1 : ℝ))
  simpa [EuclideanSpace.inner_single_left, EuclideanSpace.inner_single_right] using h

/-- Canonical Poisson bracket $\{\theta_i, x_j\} = -(\Gamma(\mathbf{x},
\boldsymbol{\theta})^{-1} e_j)_i$. -/
theorem poissonBracket_asymptoticTheta_coord_fst (Q : BethePotential) {N : ℕ} (i j : Fin N)
    (z : V N × V N) :
    (TauCeti.stdSymplecticForm (V := V N)).poissonBracket
        (fun w ↦ asymptoticTheta Q w i) (fun w ↦ w.1 j) z =
      -((gaudinEquiv Q z.1 (asymptoticTheta Q z)).symm (EuclideanSpace.single j (1 : ℝ))) i := by
  have hX : (TauCeti.stdSymplecticForm (V := V N)).hamiltonianVectorField
      (fun w : V N × V N ↦ w.1 j) z = (0, -EuclideanSpace.single j (1 : ℝ)) := by
    refine TauCeti.stdSymplecticForm_hamiltonianVectorField ?_
    exact ((projCoord j).comp (ContinuousLinearMap.fst ℝ (V N) (V N))).hasFDerivAt.congr_fderiv
      (ContinuousLinearMap.ext fun ⟨v₁, v₂⟩ ↦ by simp [projCoord, EuclideanSpace.inner_single_left])
  have hθi : HasFDerivAt (fun w : V N × V N ↦ asymptoticTheta Q w i)
      ((projCoord i).comp (fderiv ℝ (asymptoticTheta Q) z)) z :=
    (projCoord i).hasFDerivAt.comp z
      (((contDiff_asymptoticTheta Q).differentiable one_ne_zero z).hasFDerivAt)
  rw [TauCeti.SymplecticForm.poissonBracket_eq_fderiv, hX, hθi.fderiv,
    ContinuousLinearMap.comp_apply, show ((0 : V N), -EuclideanSpace.single j (1 : ℝ)) =
      -((0 : V N), EuclideanSpace.single j (1 : ℝ)) by ext <;> simp,
    map_neg, map_neg, fderiv_asymptoticTheta_snd]
  rfl

/-- Symmetric form $\{\theta_i, x_j\} = -(\Gamma(\mathbf{x}, \boldsymbol{\theta})^{-1} e_i)_j$. -/
theorem poissonBracket_asymptoticTheta_coord_fst_eq_symm (Q : BethePotential) {N : ℕ}
    (i j : Fin N) (z : V N × V N) :
    (TauCeti.stdSymplecticForm (V := V N)).poissonBracket
        (fun w ↦ asymptoticTheta Q w i) (fun w ↦ w.1 j) z =
      -((gaudinEquiv Q z.1 (asymptoticTheta Q z)).symm (EuclideanSpace.single i (1 : ℝ))) j := by
  rw [poissonBracket_asymptoticTheta_coord_fst, gaudinEquiv_symm_single_comm]

/-- Pair-interaction vector $v_i(\mathbf{x}, \boldsymbol{\theta}) = \sum_{j=1}^N w(x_i - x_j,
\theta_i - \theta_j)$ driving $\partial_\lambda \boldsymbol{\theta}^\lambda$. -/
def deformationVec (P : BethePotential) {N : ℕ} (x θ : V N) : V N :=
  WithLp.toLp 2 fun i ↦ ∑ j : Fin N, deformationW P (x i - x j, θ i - θ j)

@[simp] lemma deformationVec_apply (P : BethePotential) {N : ℕ} (x θ : V N) (i : Fin N) :
    deformationVec P x θ i = ∑ j : Fin N, deformationW P (x i - x j, θ i - θ j) := by rfl

private lemma continuous_deformationVec_right (P : BethePotential) {N : ℕ} (x : V N) :
    Continuous (fun θ : V N ↦ deformationVec P x θ) :=
  ((EuclideanSpace.equiv (Fin N) ℝ).symm.contDiff.comp <| contDiff_pi.2 fun i ↦
    ContDiff.sum fun j _ ↦ (contDiff_deformationW P).comp <|
      contDiff_const.prodMk ((projCoord i).contDiff.sub (projCoord j).contDiff)).continuous

private lemma cbaP_scale_eq_add_deformationVec (P : BethePotential) {N : ℕ} {c : ℝ} (hc : 0 ≤ c)
    (x θ : V N) :
    cbaP (P.scale hc) x θ = θ + (2 * c) • deformationVec P x θ := by
  ext i
  simp only [cbaP_apply, BethePotential.partialX_scale, PiLp.add_apply, PiLp.smul_apply,
    smul_eq_mul, deformationVec_apply]
  rw [← Finset.add_sum_erase Finset.univ
      (fun j ↦ deformationW P (x i - x j, θ i - θ j)) (Finset.mem_univ i),
    sub_self, sub_self, deformationW_zero_zero, zero_add]
  simp only [deformationW_apply, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- Explicit Gaudin-inverse formula for $\{\theta_i^\lambda, X^\lambda\} =
-2\big(\Gamma_\lambda^{-1} v(\mathbf{x}, \boldsymbol{\theta}^\lambda)\big)_i$. -/
theorem poissonBracket_asymptoticTheta_ttbarGenerator (P : BethePotential) {N : ℕ} {lam : ℝ}
    (hlam : 0 ≤ lam) (i : Fin N) (z : V N × V N) :
    (TauCeti.stdSymplecticForm (V := V N)).poissonBracket
        (fun w ↦ asymptoticTheta (P.scale hlam) w i) (ttbarGenerator P hlam) z =
      -2 * ((gaudinEquiv (P.scale hlam) z.1 (asymptoticTheta (P.scale hlam) z)).symm
        (deformationVec P z.1 (asymptoticTheta (P.scale hlam) z))) i := by
  let Q := P.scale hlam
  let θ := asymptoticTheta Q z
  let f : Fin N → ℝ := fun j ↦ (TauCeti.stdSymplecticForm (V := V N)).poissonBracket
    (fun w ↦ asymptoticTheta Q w i) (fun w ↦ w.1 j) z
  rw [← TauCeti.SymplecticForm.neg_poissonBracket,
    poissonBracket_ttbarGenerator_of_comm P hlam fun j ↦
      poissonBracket_asymptoticTheta_asymptoticTheta Q j i z]
  have hf_neg : ∀ j : Fin N, (TauCeti.stdSymplecticForm (V := V N)).poissonBracket
      (fun w ↦ w.1 j) (fun w ↦ asymptoticTheta Q w i) z = -f j := fun j ↦ by
    dsimp [f]
    linarith [TauCeti.SymplecticForm.neg_poissonBracket
      (TauCeti.stdSymplecticForm (V := V N)) (fun w ↦ asymptoticTheta Q w i) (fun w ↦ w.1 j) z]
  have h1 : -∑ j : Fin N, ∑ k : Fin N,
      (((TauCeti.stdSymplecticForm (V := V N)).poissonBracket (fun w ↦ w.1 j)
          (fun w ↦ asymptoticTheta Q w i) z) -
        ((TauCeti.stdSymplecticForm (V := V N)).poissonBracket (fun w ↦ w.1 k)
          (fun w ↦ asymptoticTheta Q w i) z)) *
        deformationW P (z.1 j - z.1 k, θ j - θ k) =
      ∑ j : Fin N, ∑ k : Fin N, (f j - f k) * deformationW P (z.1 j - z.1 k, θ j - θ k) := by
    rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [hf_neg j, hf_neg k]; ring
  have hswap : ∑ j : Fin N, ∑ k : Fin N, f k * deformationW P (z.1 j - z.1 k, θ j - θ k) =
      -∑ j : Fin N, ∑ k : Fin N, f j * deformationW P (z.1 j - z.1 k, θ j - θ k) := by
    rw [Finset.sum_comm, ← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [show deformationW P (z.1 k - z.1 j, θ k - θ j) =
      -deformationW P (z.1 j - z.1 k, θ j - θ k) by
        simpa [neg_sub] using deformationW_neg P (z.1 j - z.1 k) (θ j - θ k)]; ring
  have hsplit : ∑ j : Fin N, ∑ k : Fin N,
      (f j - f k) * deformationW P (z.1 j - z.1 k, θ j - θ k) =
      2 * ∑ j : Fin N, f j * deformationVec P z.1 θ j := by
    simp_rw [sub_mul, Finset.sum_sub_distrib, hswap, sub_neg_eq_add, ← two_mul,
      deformationVec_apply, Finset.mul_sum]
  have hinner : ∑ j : Fin N, f j * deformationVec P z.1 θ j =
      -((gaudinEquiv Q z.1 θ).symm (deformationVec P z.1 θ)) i := by
    have hsym := gaudinEquiv_symm_isSymmetric Q z.1 θ
      (EuclideanSpace.single i (1 : ℝ)) (deformationVec P z.1 θ)
    rw [EuclideanSpace.inner_single_left, PiLp.inner_apply] at hsym
    simp only [RCLike.inner_apply, conj_trivial, one_mul] at hsym
    rw [← hsym, ← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [show f j = -((gaudinEquiv Q z.1 θ).symm (EuclideanSpace.single i (1 : ℝ))) j from
      poissonBracket_asymptoticTheta_coord_fst_eq_symm Q i j z]; ring
  rw [h1, hsplit, hinner]; ring

private lemma scale_max_eq_scale (P : BethePotential) {μ : ℝ} (hμ : 0 ≤ μ) :
    P.scale (le_max_left 0 μ) = P.scale hμ := by
  ext w <;> simp [max_eq_right hμ]

/-- Flow derivative of $\boldsymbol{\theta}^\mu(\mathbf{x}, \mathbf{p})$ with respect to $\mu \in
[0, \infty)$: $\partial_\mu \boldsymbol{\theta}^\mu\big|_{\mu=\lambda} = -2 \Gamma_\lambda^{-1}
v(\mathbf{x}, \boldsymbol{\theta}^\lambda)$. -/
theorem hasDerivWithinAt_asymptoticTheta_scale (P : BethePotential) {N : ℕ} {lam : ℝ}
    (hlam : 0 ≤ lam) (z : V N × V N) :
    HasDerivWithinAt (fun μ ↦ asymptoticTheta (P.scale (le_max_left 0 μ)) z)
      (-(2 : ℝ) • (gaudinEquiv (P.scale hlam) z.1 (asymptoticTheta (P.scale hlam) z)).symm
        (deformationVec P z.1 (asymptoticTheta (P.scale hlam) z)))
      (Ici 0) lam := by
  let θ : ℝ → V N := fun μ ↦ asymptoticTheta (P.scale (le_max_left 0 μ)) z
  have hθ_lam : θ lam = asymptoticTheta (P.scale hlam) z := by
    dsimp [θ]; rw [scale_max_eq_scale P hlam]
  let Q_lam := P.scale hlam
  let Γ := gaudinEquiv Q_lam z.1 (θ lam)
  let v₀ := deformationVec P z.1 (θ lam)
  have hlip : ∀ μ : ℝ, ‖θ μ - θ lam‖ ≤ (2 * ‖v₀‖) * ‖μ - lam‖ := fun μ ↦ by
    let Q_μ := P.scale (le_max_left 0 μ)
    have h1 := (isContDiffDiffeomorph_cbaP_and_lip Q_μ z.1).2 (θ μ) (θ lam)
    have hp_μ : cbaP Q_μ z.1 (θ μ) = z.2 := cbaP_asymptoticTheta Q_μ z
    have hp_lam : cbaP Q_lam z.1 (θ lam) = z.2 := by
      rw [hθ_lam]; exact cbaP_asymptoticTheta Q_lam z
    have hdiff : cbaP Q_μ z.1 (θ μ) - cbaP Q_μ z.1 (θ lam) =
        (-(2 * (max 0 μ - lam))) • v₀ := by
      rw [hp_μ, ← hp_lam, cbaP_scale_eq_add_deformationVec P (le_max_left 0 μ),
        cbaP_scale_eq_add_deformationVec P hlam]
      ext i
      simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, v₀]
      ring
    have hmax : |max 0 μ - lam| ≤ |μ - lam| := by
      rcases le_total 0 μ with h0 | h0
      · rw [max_eq_right h0]
      · rw [max_eq_left h0, abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
        linarith
    calc ‖θ μ - θ lam‖ ≤ ‖cbaP Q_μ z.1 (θ μ) - cbaP Q_μ z.1 (θ lam)‖ := h1
      _ = |2 * (max 0 μ - lam)| * ‖v₀‖ := by
          rw [hdiff, norm_smul, Real.norm_eq_abs, abs_neg]
      _ = 2 * |max 0 μ - lam| * ‖v₀‖ := by rw [abs_mul, abs_of_nonneg (by positivity)]
      _ ≤ 2 * |μ - lam| * ‖v₀‖ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmax (by positivity))
            (norm_nonneg _)
      _ = (2 * ‖v₀‖) * ‖μ - lam‖ := by rw [Real.norm_eq_abs]; ring
  have hBigO : (fun μ ↦ θ μ - θ lam) =O[𝓝 lam] (fun μ ↦ μ - lam) :=
    Asymptotics.isBigO_iff.2 ⟨2 * ‖v₀‖, Eventually.of_forall hlip⟩
  have hTendsto : Tendsto θ (𝓝 lam) (𝓝 (θ lam)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) hlip ?_
    have hc : Continuous (fun μ : ℝ ↦ (2 * ‖v₀‖) * ‖μ - lam‖) :=
      ((continuous_id.sub (continuous_const : Continuous fun _ : ℝ ↦ lam)).norm).const_mul
        (2 * ‖v₀‖)
    simpa using hc.tendsto lam
  have hfd := (hasFDerivAt_cbaP_right Q_lam z.1 (θ lam)).isLittleO.comp_tendsto hTendsto
  have ho1 : (fun μ ↦ cbaP Q_lam z.1 (θ μ) - cbaP Q_lam z.1 (θ lam) -
      (Γ : V N →L[ℝ] V N) (θ μ - θ lam)) =o[𝓝[Ici 0] lam] (fun μ ↦ μ - lam) := by
    rw [coe_gaudinEquiv]
    exact (hfd.trans_isBigO hBigO).mono nhdsWithin_le_nhds
  have hv_tendsto : Tendsto (fun μ ↦ (2 : ℝ) • (deformationVec P z.1 (θ μ) - v₀))
      (𝓝[Ici 0] lam) (𝓝 0) := by
    have ht0 : Tendsto (fun μ ↦ deformationVec P z.1 (θ μ) - v₀) (𝓝[Ici 0] lam) (𝓝 (v₀ - v₀)) :=
      (((continuous_deformationVec_right P z.1).tendsto (θ lam)).comp
        (hTendsto.mono_left nhdsWithin_le_nhds)).sub tendsto_const_nhds
    simpa [sub_self] using ht0.const_smul (2 : ℝ)
  have ho2 : (fun μ ↦ (μ - lam) • ((2 : ℝ) • (deformationVec P z.1 (θ μ) - v₀)))
      =o[𝓝[Ici 0] lam] (fun μ ↦ μ - lam) := by
    simpa using (Asymptotics.isBigO_refl (fun μ : ℝ ↦ μ - lam) (𝓝[Ici 0] lam)).smul_isLittleO
      (Asymptotics.isLittleO_one_iff ℝ |>.2 hv_tendsto)
  have hrel : (fun μ ↦ -(cbaP Q_lam z.1 (θ μ) - cbaP Q_lam z.1 (θ lam) -
        (Γ : V N →L[ℝ] V N) (θ μ - θ lam)) -
        (μ - lam) • ((2 : ℝ) • (deformationVec P z.1 (θ μ) - v₀))) =ᶠ[𝓝[Ici 0] lam]
      fun μ ↦ (Γ : V N →L[ℝ] V N) (θ μ - θ lam - (μ - lam) • ((-2 : ℝ) • Γ.symm v₀)) := by
    filter_upwards [self_mem_nhdsWithin] with μ hμ
    have hμ0 : 0 ≤ μ := hμ
    have hp_μ : cbaP (P.scale hμ0) z.1 (θ μ) = z.2 := by
      have hθμ : θ μ = asymptoticTheta (P.scale hμ0) z := by
        dsimp [θ]; rw [scale_max_eq_scale P hμ0]
      rw [hθμ]; exact cbaP_asymptoticTheta (P.scale hμ0) z
    have hp_lam : cbaP Q_lam z.1 (θ lam) = z.2 := by
      rw [hθ_lam]; exact cbaP_asymptoticTheta Q_lam z
    have hsub : cbaP Q_lam z.1 (θ μ) - cbaP Q_lam z.1 (θ lam) =
        (-(2 * (μ - lam))) • deformationVec P z.1 (θ μ) := by
      rw [hp_lam, ← hp_μ, cbaP_scale_eq_add_deformationVec P hlam,
        cbaP_scale_eq_add_deformationVec P hμ0]
      ext i
      simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      ring
    have hΓv : (Γ : V N →L[ℝ] V N) (Γ.symm v₀) = v₀ := Γ.apply_symm_apply v₀
    simp only [map_sub, map_smul, hΓv, hsub]
    ext i
    simp only [PiLp.sub_apply, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  have ho_Γ : (fun μ ↦ (Γ : V N →L[ℝ] V N) (θ μ - θ lam - (μ - lam) • ((-2 : ℝ) • Γ.symm v₀)))
      =o[𝓝[Ici 0] lam] (fun μ ↦ μ - lam) :=
    (ho1.neg_left.sub ho2).congr' hrel EventuallyEq.rfl
  have ho_final : (fun μ ↦ θ μ - θ lam - (μ - lam) • ((-2 : ℝ) • Γ.symm v₀))
      =o[𝓝[Ici 0] lam] (fun μ ↦ μ - lam) := by
    simpa using ((Γ.symm : V N →L[ℝ] V N).isBigO_comp _ _).trans_isLittleO ho_Γ
  rw [← hθ_lam]
  exact hasDerivWithinAt_iff_isLittleO.2 ho_final

/-- Coordinate generator identity $\partial_\mu \theta_i^\mu(\mathbf{x},
\mathbf{p})\big|_{\mu=\lambda} = \{\theta_i^\lambda, X^\lambda\}(\mathbf{x}, \mathbf{p})$ on
$[0, \infty)$. -/
theorem hasDerivWithinAt_asymptoticTheta_scale_eq_poissonBracket (P : BethePotential) {N : ℕ}
    {lam : ℝ} (hlam : 0 ≤ lam) (z : V N × V N) (i : Fin N) :
    HasDerivWithinAt (fun μ ↦ asymptoticTheta (P.scale (le_max_left 0 μ)) z i)
      ((TauCeti.stdSymplecticForm (V := V N)).poissonBracket
        (fun w ↦ asymptoticTheta (P.scale hlam) w i) (ttbarGenerator P hlam) z)
      (Ici 0) lam := by
  let projStd : V N →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj i).comp (EuclideanSpace.equiv (Fin N) ℝ).toContinuousLinearMap
  have h := projStd.hasFDerivAt.comp_hasDerivWithinAt lam
    (hasDerivWithinAt_asymptoticTheta_scale P hlam z)
  rw [poissonBracket_asymptoticTheta_ttbarGenerator P hlam i z]
  exact h.congr_deriv (by simp [projStd, smul_eq_mul])

/-- Generalised $T\bar{T}$-flow equation $\partial_\mu H_{\mu\psi}(\mathbf{x},
\mathbf{p})\big|_{\mu=\lambda} = \Delta H_\lambda(\mathbf{x}, \mathbf{p})$ on $[0, \infty)$ for
every phase-space point $z \in V_N \times V_N$. -/
theorem hasDerivWithinAt_hamiltonian_scale_Ici_eq_genTTBarRHS (P : BethePotential) {N : ℕ}
    {lam : ℝ} (hlam : 0 ≤ lam) (z : V N × V N) :
    HasDerivWithinAt (fun μ ↦ hamiltonian (P.scale (le_max_left 0 μ)) z)
      (genTTBarRHS (hamiltonian (P.scale hlam)) (asymptoticTheta (P.scale hlam))
        (deformationW P) z) (Ici 0) lam := by
  let Q := P.scale hlam
  let ω₀ := TauCeti.stdSymplecticForm (V := V N)
  have hsq : ∀ i : Fin N,
      HasDerivWithinAt (fun μ ↦ (asymptoticTheta (P.scale (le_max_left 0 μ)) z i) ^ 2)
        (2 * asymptoticTheta Q z i *
          ω₀.poissonBracket (fun w ↦ asymptoticTheta Q w i) (ttbarGenerator P hlam) z)
        (Ici 0) lam := fun i ↦ by
    have hi := hasDerivWithinAt_asymptoticTheta_scale_eq_poissonBracket P hlam z i
    have h0 : asymptoticTheta (P.scale (le_max_left 0 lam)) z i = asymptoticTheta Q z i := by
      rw [scale_max_eq_scale P hlam]
    have hmul : HasDerivWithinAt
        (fun μ ↦ asymptoticTheta (P.scale (le_max_left 0 μ)) z i *
          asymptoticTheta (P.scale (le_max_left 0 μ)) z i)
        (2 * asymptoticTheta Q z i *
          ω₀.poissonBracket (fun w ↦ asymptoticTheta Q w i) (ttbarGenerator P hlam) z)
        (Ici 0) lam := by
      refine (hi.mul hi).congr_deriv ?_
      rw [h0]
      dsimp [ω₀, Q]
      ring
    exact hmul.congr (fun μ _ ↦ pow_two _) (pow_two _)
  have hsum : HasDerivWithinAt
      (fun μ ↦ (1 / 2 : ℝ) * ∑ i : Fin N, (asymptoticTheta (P.scale (le_max_left 0 μ)) z i) ^ 2)
      ((1 / 2 : ℝ) * ∑ i : Fin N, 2 * asymptoticTheta Q z i *
        ω₀.poissonBracket (fun w ↦ asymptoticTheta Q w i) (ttbarGenerator P hlam) z)
      (Ici 0) lam :=
    (HasDerivWithinAt.fun_sum (u := Finset.univ) fun i _ ↦ hsq i).const_mul (1 / 2 : ℝ)
  have hleib : (1 / 2 : ℝ) * ∑ i : Fin N, 2 * asymptoticTheta Q z i *
      ω₀.poissonBracket (fun w ↦ asymptoticTheta Q w i) (ttbarGenerator P hlam) z =
      ω₀.poissonBracket (hamiltonian Q) (ttbarGenerator P hlam) z := by
    have hθ_diff : ∀ i : Fin N, DifferentiableAt ℝ (fun w : V N × V N ↦ asymptoticTheta Q w i) z :=
      fun i ↦ (((projCoord i).contDiff.comp (contDiff_asymptoticTheta Q)).differentiable
        one_ne_zero) z
    have hH_fd : HasFDerivAt (hamiltonian Q)
        ((1 / 2 : ℝ) • ∑ i : Fin N, (2 * asymptoticTheta Q z i) •
          fderiv ℝ (fun w ↦ asymptoticTheta Q w i) z) z := by
      rw [hamiltonian_def]
      refine (HasFDerivAt.fun_sum fun i _ ↦ ?_).const_mul (1 / 2 : ℝ)
      simpa [pow_one] using (hθ_diff i).hasFDerivAt.pow 2
    rw [TauCeti.SymplecticForm.poissonBracket_eq_fderiv, hH_fd.fderiv]
    simp only [smul_apply, sum_apply, smul_eq_mul,
      TauCeti.SymplecticForm.poissonBracket_eq_fderiv, ω₀]
  rw [← poissonBracket_hamiltonian_ttbarGenerator P hlam z, ← hleib]
  exact hsum.congr (fun μ _ ↦ hamiltonian_apply _ z) (hamiltonian_apply _ z)

/-- Generalised $T\bar{T}$-flow equation $\partial_\mu H_{\mu\psi}(\mathbf{x},
\mathbf{p})\big|_{\mu=\lambda} = \Delta H_\lambda(\mathbf{x}, \mathbf{p})$ on $[0, 1]$ for all
$\lambda \in [0, 1]$ and all $z \in V_N \times V_N$. -/
theorem hasDerivWithinAt_hamiltonian_scale_eq_genTTBarRHS (P : BethePotential) {N : ℕ}
    {lam : ℝ} (hlam : lam ∈ Icc (0 : ℝ) 1) (z : V N × V N) :
    HasDerivWithinAt (fun μ ↦ hamiltonian (P.scale (le_max_left 0 μ)) z)
      (genTTBarRHS (hamiltonian (P.scale hlam.1)) (asymptoticTheta (P.scale hlam.1))
        (deformationW P) z) (Icc 0 1) lam :=
  (hasDerivWithinAt_hamiltonian_scale_Ici_eq_genTTBarRHS P hlam.1 z).mono Icc_subset_Ici_self

/-- Differentiability of $\mu \mapsto H_{\mu\psi}(\mathbf{x}, \mathbf{p})$ within $[0, 1]$. -/
theorem differentiableWithinAt_hamiltonian_scale (P : BethePotential) {N : ℕ} {lam : ℝ}
    (hlam : lam ∈ Icc (0 : ℝ) 1) (z : V N × V N) :
    DifferentiableWithinAt ℝ (fun μ ↦ hamiltonian (P.scale (le_max_left 0 μ)) z)
      (Icc 0 1) lam :=
  (hasDerivWithinAt_hamiltonian_scale_eq_genTTBarRHS P hlam z).differentiableWithinAt

namespace BethePotential

@[simp] theorem scale_one (P : BethePotential) : P.scale zero_le_one = P := by
  ext w <;> simp

end BethePotential

/-- At $\lambda = 0$, the asymptotic momenta coincide with the physical momenta $\mathbf{p}$. -/
@[simp] theorem asymptoticTheta_scale_zero (P : BethePotential) {N : ℕ} (z : V N × V N) :
    asymptoticTheta (P.scale (le_rfl : (0 : ℝ) ≤ 0)) z = z.2 := by
  rw [asymptoticTheta_apply]
  have hp : cbaP (P.scale (le_rfl : (0 : ℝ) ≤ 0)) z.1 z.2 = z.2 := by
    ext i; simp [cbaP_apply]
  simpa [hp] using thetaOfXPDiffeo_cbaP (P.scale (le_rfl : (0 : ℝ) ≤ 0)) z.1 z.2

@[simp] theorem asymptoticTheta_zero (ε : ℝ) (hε : 0 < ε) {N : ℕ} (z : V N × V N) :
    asymptoticTheta (BethePotential.zero ε hε) z = z.2 := by
  rw [asymptoticTheta_apply]
  have hp : cbaP (BethePotential.zero ε hε) z.1 z.2 = z.2 := by
    ext i; simp [cbaP_apply]
  simpa [hp] using thetaOfXPDiffeo_cbaP (BethePotential.zero ε hε) z.1 z.2

/-- Initial condition at $\lambda = 0$: $H_{0 \cdot \psi}(\mathbf{x}, \mathbf{p}) =
\frac{1}{2} \sum_{i=1}^N p_i^2$ is the free-particle Hamiltonian. -/
theorem hamiltonian_scale_zero (P : BethePotential) {N : ℕ} (z : V N × V N) :
    hamiltonian (P.scale (le_rfl : (0 : ℝ) ≤ 0)) z = (1 / 2 : ℝ) * ∑ i : Fin N, (z.2 i) ^ 2 := by
  rw [hamiltonian_apply, asymptoticTheta_scale_zero]

/-- Terminal condition at $\lambda = 1$: $H_{1 \cdot \psi} = H_\psi$. -/
theorem hamiltonian_scale_one (P : BethePotential) {N : ℕ} (z : V N × V N) :
    hamiltonian (P.scale zero_le_one) z = hamiltonian P z := by
  rw [BethePotential.scale_one]

/-! ### 4. Polynomial Specialisation and Unsigned-Weight Counterexample -/

/-- Conservation $\{\theta_i^a, H_\psi\} = 0$ of every power of an individual asymptotic
momentum. -/
theorem poissonBracket_asymptoticTheta_pow_hamiltonian (Q : BethePotential) {N : ℕ} (a : ℕ)
    (i : Fin N) (z : V N × V N) :
    (TauCeti.stdSymplecticForm (V := V N)).poissonBracket
      (fun u ↦ (asymptoticTheta Q u i) ^ a) (hamiltonian Q) z = 0 := by
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · simp
  · have hθ_diff : DifferentiableAt ℝ (fun u : V N × V N ↦ asymptoticTheta Q u i) z :=
      (((projCoord i).contDiff.comp (contDiff_asymptoticTheta Q)).differentiable one_ne_zero) z
    have hfd : HasFDerivAt (fun u : V N × V N ↦ (asymptoticTheta Q u i) ^ a)
        (((a : ℝ) * (asymptoticTheta Q z i) ^ (a - 1)) •
          fderiv ℝ (fun u ↦ asymptoticTheta Q u i) z) z := by
      simpa using hθ_diff.hasFDerivAt.pow a
    rw [TauCeti.SymplecticForm.poissonBracket_eq_fderiv, hfd.fderiv, smul_apply,
      ← TauCeti.SymplecticForm.poissonBracket_eq_fderiv,
      poissonBracket_asymptoticTheta_hamiltonian, smul_zero]

/-- Distributional conservation law $\{q_a, H_\psi\} + \partial_x j_a = 0$ for the tracer charge
weights $A_{a,i}(\mathbf{x}, \mathbf{p}) = \theta_i(\mathbf{x}, \mathbf{p})^a$. -/
theorem isConservedCurrent_asymptoticTheta_pow (Q : BethePotential) {N : ℕ} (a : ℕ) :
    IsConservedCurrent (hamiltonian Q)
      (particleDensity (fun i (u : V N × V N) ↦ (asymptoticTheta Q u i) ^ a))
      (particleCurrent (hamiltonian Q) (fun i (u : V N × V N) ↦ (asymptoticTheta Q u i) ^ a)) := by
  rw [isConservedCurrent_iff]
  intro f z
  let ω₀ := TauCeti.stdSymplecticForm (V := V N)
  let v := ω₀.hamiltonianVectorField (hamiltonian Q) z
  have hA_diff : ∀ i : Fin N, DifferentiableAt ℝ
      (fun u : V N × V N ↦ (asymptoticTheta Q u i) ^ a) z := fun i ↦
    ((((projCoord i).contDiff.comp (contDiff_asymptoticTheta Q)).pow a).differentiable
      one_ne_zero) z
  have hA_v : ∀ i : Fin N, fderiv ℝ (fun u : V N × V N ↦ (asymptoticTheta Q u i) ^ a) z v = 0 :=
    fun i ↦ by
      simpa [ω₀, v, TauCeti.SymplecticForm.poissonBracket_eq_fderiv] using
        poissonBracket_asymptoticTheta_pow_hamiltonian Q a i z
  have hx_fd : ∀ i : Fin N, HasFDerivAt (fun u : V N × V N ↦ u.1 i)
      ((projCoord i).comp (ContinuousLinearMap.fst ℝ (V N) (V N))) z :=
    fun i ↦ ((projCoord i).comp (ContinuousLinearMap.fst ℝ (V N) (V N))).hasFDerivAt
  have hf_diff : ∀ i : Fin N, HasFDerivAt (fun u : V N × V N ↦ f (u.1 i))
      (deriv f (z.1 i) • ((projCoord i).comp (ContinuousLinearMap.fst ℝ (V N) (V N)))) z :=
    fun i ↦
      ((f.smooth 1).differentiable one_ne_zero (z.1 i)).hasDerivAt.comp_hasFDerivAt z (hx_fd i)
  have hq_fd : HasFDerivAt
      (fun w : V N × V N ↦ ∑ i : Fin N, (asymptoticTheta Q w i) ^ a * f (w.1 i))
      (∑ i : Fin N, (f (z.1 i) • fderiv ℝ (fun u ↦ (asymptoticTheta Q u i) ^ a) z +
        ((asymptoticTheta Q z i) ^ a * deriv f (z.1 i)) •
          ((projCoord i).comp (ContinuousLinearMap.fst ℝ (V N) (V N))))) z := by
    refine HasFDerivAt.fun_sum fun i _ ↦ ?_
    refine ((hA_diff i).hasFDerivAt.mul (hf_diff i)).congr_fderiv
      (ContinuousLinearMap.ext fun u ↦ ?_)
    simp only [add_apply, smul_apply, smul_eq_mul]
    ring
  have hx_v : ∀ i : Fin N, v.1 i = ω₀.poissonBracket (fun u ↦ u.1 i) (hamiltonian Q) z :=
    fun i ↦ by
      rw [TauCeti.SymplecticForm.poissonBracket_eq_fderiv, (hx_fd i).fderiv]
      rfl
  simp_rw [particleDensity_apply, particleCurrent_apply]
  rw [TauCeti.SymplecticForm.poissonBracket_eq_fderiv, hq_fd.fderiv]
  simp only [sum_apply, add_apply, smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.coe_fst', projCoord, EuclideanSpace.coe_proj, hA_v, smul_eq_mul,
    mul_zero, zero_add, hx_v, poissonBracket_asymptoticTheta_pow_hamiltonian, zero_mul, sub_zero,
    SchwartzMap.derivCLM_apply, ω₀, v]
  rw [sub_eq_zero]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

private lemma sum_antidiag_binomial_sub (M : ℕ) (wc : ℕ → ℝ) (hwc : ∀ c, M < c → wc c = 0)
    (u v : ℝ) :
    (∑ a ∈ Finset.range (M + 1), ∑ b ∈ Finset.range (M + 1),
      (-1 : ℝ) ^ b * wc (a + b) * ((a + b).choose a : ℝ) * (u ^ a * v ^ b)) =
      ∑ c ∈ Finset.range (M + 1), wc c * (u - v) ^ c := by
  have h1 : (∑ a ∈ Finset.range (M + 1), ∑ b ∈ Finset.range (M + 1),
      (-1 : ℝ) ^ b * wc (a + b) * ((a + b).choose a : ℝ) * (u ^ a * v ^ b)) =
      ∑ p ∈ Finset.range (M + 1) ×ˢ Finset.range (M + 1),
        (-1 : ℝ) ^ p.2 * wc (p.1 + p.2) * ((p.1 + p.2).choose p.1 : ℝ) * (u ^ p.1 * v ^ p.2) :=
    (Finset.sum_product (Finset.range (M + 1)) (Finset.range (M + 1)) fun p : ℕ × ℕ ↦
      (-1 : ℝ) ^ p.2 * wc (p.1 + p.2) * ((p.1 + p.2).choose p.1 : ℝ) * (u ^ p.1 * v ^ p.2)).symm
  have h2 : (∑ c ∈ Finset.range (M + 1), wc c * (u - v) ^ c) =
      ∑ c ∈ Finset.range (M + 1), ∑ p ∈ Finset.antidiagonal c,
        (-1 : ℝ) ^ p.2 * wc (p.1 + p.2) * ((p.1 + p.2).choose p.1 : ℝ) * (u ^ p.1 * v ^ p.2) := by
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [sub_eq_add_neg, Commute.add_pow' (Commute.all u (-v)) c, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    rw [Finset.mem_antidiagonal.1 hp, nsmul_eq_mul, neg_eq_neg_one_mul, mul_pow]; ring
  rw [h1, h2, ← Finset.sum_biUnion (fun c₁ _ c₂ _ hne ↦ Finset.disjoint_left.2 fun p hp₁ hp₂ ↦
    hne ((Finset.mem_antidiagonal.1 hp₁).symm.trans (Finset.mem_antidiagonal.1 hp₂)))]
  symm
  refine Finset.sum_subset (fun p hp ↦ ?_) (fun p hp hnot ↦ ?_)
  · rcases Finset.mem_biUnion.1 hp with ⟨c, hc, hpc⟩
    have hc' : c < M + 1 := Finset.mem_range.1 hc
    have hp_eq : p.1 + p.2 = c := Finset.mem_antidiagonal.1 hpc
    exact Finset.mem_product.2 ⟨Finset.mem_range.2 (by omega), Finset.mem_range.2 (by omega)⟩
  · have hgt : M < p.1 + p.2 := by
      by_contra hle
      exact hnot (Finset.mem_biUnion.2
        ⟨p.1 + p.2, Finset.mem_range.2 (by omega), Finset.mem_antidiagonal.2 rfl⟩)
    simp [hwc (p.1 + p.2) hgt]

/-- Evaluation of the density-current bilinear `ttbarBilinear` on conserved asymptotic-momentum
powers $A_{a,i} = \theta_i^a$ and $A_{b,i} = \theta_i^b$: the Heaviside tail terms vanish because
$\{\theta_i^a, H_\psi\} = 0$. -/
theorem ttbarBilinear_asymptoticTheta_pow_eq (Q : BethePotential) {N : ℕ} (h : ℝ → ℝ)
    (a b : ℕ) (z : V N × V N) :
    ttbarBilinear (hamiltonian Q) h
        (fun i u ↦ (asymptoticTheta Q u i) ^ a) (fun i u ↦ (asymptoticTheta Q u i) ^ b) z =
      - ∑ i : Fin N, ∑ j : Fin N,
        (((TauCeti.stdSymplecticForm (V := V N)).poissonBracket (fun u ↦ u.1 i)
            (hamiltonian Q) z) -
          ((TauCeti.stdSymplecticForm (V := V N)).poissonBracket (fun u ↦ u.1 j)
            (hamiltonian Q) z)) *
          h (z.1 i - z.1 j) * ((asymptoticTheta Q z i) ^ a * (asymptoticTheta Q z j) ^ b) := by
  rw [ttbarBilinear_apply, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [poissonBracket_asymptoticTheta_pow_hamiltonian,
    poissonBracket_asymptoticTheta_pow_hamiltonian]
  ring

/-- Polynomial specialisation of the generalised $T\bar{T}$-deformation right-hand side: for
$w(x, \theta) = h(x) \sum_{c=0}^M w_c \theta^c$, the alternating binomial weights
$w_{ab} = (-1)^b w_{a+b} \binom{a+b}{a}$ express `genTTBarRHS` as a finite linear combination of
standard density-current bilinears `ttbarBilinear`. -/
theorem sum_ttbarBilinear_polynomial_eq_genTTBarRHS (P : BethePotential) {N M : ℕ}
    {lam : ℝ} (hlam : 0 ≤ lam) (h : ℝ → ℝ) (wc : ℕ → ℝ) (hwc : ∀ c, M < c → wc c = 0)
    (z : V N × V N) :
    (∑ a ∈ Finset.range (M + 1), ∑ b ∈ Finset.range (M + 1),
      (-1 : ℝ) ^ b * wc (a + b) * ((a + b).choose a : ℝ) *
        ttbarBilinear (hamiltonian (P.scale hlam)) h
          (fun i u ↦ (asymptoticTheta (P.scale hlam) u i) ^ a)
          (fun i u ↦ (asymptoticTheta (P.scale hlam) u i) ^ b) z) =
      genTTBarRHS (hamiltonian (P.scale hlam)) (asymptoticTheta (P.scale hlam))
        (fun q ↦ h q.1 * ∑ c ∈ Finset.range (M + 1), wc c * q.2 ^ c) z := by
  let Q := P.scale hlam
  let xDot (i : Fin N) :=
    (TauCeti.stdSymplecticForm (V := V N)).poissonBracket (fun u ↦ u.1 i) (hamiltonian Q) z
  let cW (a b : ℕ) : ℝ := (-1 : ℝ) ^ b * wc (a + b) * ((a + b).choose a : ℝ)
  simp_rw [ttbarBilinear_asymptoticTheta_pow_eq, mul_neg, Finset.sum_neg_distrib,
    genTTBarRHS_apply]
  congr 1
  have hlhs : (∑ a ∈ Finset.range (M + 1), ∑ b ∈ Finset.range (M + 1),
      cW a b * ∑ i : Fin N, ∑ j : Fin N,
        (xDot i - xDot j) * h (z.1 i - z.1 j) *
          (asymptoticTheta Q z i ^ a * asymptoticTheta Q z j ^ b)) =
      ∑ i : Fin N, ∑ j : Fin N, ∑ a ∈ Finset.range (M + 1), ∑ b ∈ Finset.range (M + 1),
        cW a b * ((xDot i - xDot j) * h (z.1 i - z.1 j) *
          (asymptoticTheta Q z i ^ a * asymptoticTheta Q z j ^ b)) := by
    simp_rw [Finset.mul_sum, Finset.sum_comm (s := Finset.range (M + 1)) (t := Finset.univ)]
  rw [hlhs]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  have hpull : (∑ a ∈ Finset.range (M + 1), ∑ b ∈ Finset.range (M + 1),
      cW a b * ((xDot i - xDot j) * h (z.1 i - z.1 j) *
        (asymptoticTheta Q z i ^ a * asymptoticTheta Q z j ^ b))) =
      (xDot i - xDot j) * h (z.1 i - z.1 j) *
        ∑ a ∈ Finset.range (M + 1), ∑ b ∈ Finset.range (M + 1),
          cW a b * (asymptoticTheta Q z i ^ a * asymptoticTheta Q z j ^ b) := by
    simp_rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring
  rw [hpull]
  dsimp [cW, xDot, Q]
  rw [sum_antidiag_binomial_sub M wc hwc]; ring

/-- Antisymmetry in $(a, b)$ of `ttbarBilinear` on asymptotic-momentum powers for any even spatial
kernel $h(-x) = h(x)$. -/
theorem ttbarBilinear_asymptoticTheta_pow_swap (Q : BethePotential) {N : ℕ} {h : ℝ → ℝ}
    (hh : ∀ x, h (-x) = h x) (a b : ℕ) (z : V N × V N) :
    ttbarBilinear (hamiltonian Q) h
        (fun i u ↦ (asymptoticTheta Q u i) ^ a) (fun i u ↦ (asymptoticTheta Q u i) ^ b) z =
      -ttbarBilinear (hamiltonian Q) h
        (fun i u ↦ (asymptoticTheta Q u i) ^ b) (fun i u ↦ (asymptoticTheta Q u i) ^ a) z := by
  rw [ttbarBilinear_asymptoticTheta_pow_eq, ttbarBilinear_asymptoticTheta_pow_eq, neg_neg,
    Finset.sum_comm, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [show h (z.1 j - z.1 i) = h (z.1 i - z.1 j) by simpa [neg_sub] using hh (z.1 i - z.1 j)]
  ring

/-- Any finite `ttbarBilinear` combination with symmetric weights $W_{ab} = W_{ba}$ and an even
spatial kernel $h(-x) = h(x)$ vanishes identically on asymptotic-momentum powers. -/
theorem sum_ttbarBilinear_symm_weights_eq_zero (Q : BethePotential) {N M : ℕ}
    {h : ℝ → ℝ} (hh : ∀ x, h (-x) = h x) {W : ℕ → ℕ → ℝ} (hW : ∀ a b, W a b = W b a)
    (z : V N × V N) :
    (∑ a ∈ Finset.range (M + 1), ∑ b ∈ Finset.range (M + 1),
      W a b * ttbarBilinear (hamiltonian Q) h
        (fun i u ↦ (asymptoticTheta Q u i) ^ a)
        (fun i u ↦ (asymptoticTheta Q u i) ^ b) z) = 0 := by
  set S := ∑ a ∈ Finset.range (M + 1), ∑ b ∈ Finset.range (M + 1),
    W a b * ttbarBilinear (hamiltonian Q) h
      (fun i u ↦ (asymptoticTheta Q u i) ^ a) (fun i u ↦ (asymptoticTheta Q u i) ^ b) z
  have hneg : S = -S := by
    have hcomm : S = ∑ a ∈ Finset.range (M + 1), ∑ b ∈ Finset.range (M + 1),
        W b a * ttbarBilinear (hamiltonian Q) h
          (fun i u ↦ (asymptoticTheta Q u i) ^ b) (fun i u ↦ (asymptoticTheta Q u i) ^ a) z :=
      Finset.sum_comm
    conv_lhs => rw [hcomm]
    dsimp [S]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [hW b a, ttbarBilinear_asymptoticTheta_pow_swap Q hh b a z]; ring
  linarith

/-- Counterexample to the unsigned binomial weight formula $w_{ab} = w_{a+b} \binom{a+b}{a}$
(omitting $(-1)^b$): for the free two-particle system ($N = 2$), constant spatial kernel
$h(x) = 1$, and mass-momentum deformation $w(x, \theta) = h(x)\,\theta / 2$ at
$z = (0, (2, 1))$, the unsigned `ttbarBilinear` sum equals $0$ whereas `genTTBarRHS` equals
$-1 \neq 0$. -/
theorem ttbar_conventional_unsigned_weights_counterexample :
    let P := BethePotential.zero 1 zero_lt_one
    let h : ℝ → ℝ := fun _ ↦ 1
    let wc : ℕ → ℝ := fun c ↦ if c = 1 then (1 / 2 : ℝ) else 0
    let w : ℝ × ℝ → ℝ := fun q ↦ h q.1 * ∑ c ∈ Finset.range 2, wc c * q.2 ^ c
    let z : V 2 × V 2 := (0, WithLp.toLp 2 ![2, 1])
    (∀ q, w q = h q.1 * (q.2 / 2)) ∧
    (∑ a ∈ Finset.range 2, ∑ b ∈ Finset.range 2,
      wc (a + b) * ((a + b).choose a : ℝ) *
        ttbarBilinear (hamiltonian (P.scale le_rfl)) h
          (fun i u ↦ (asymptoticTheta (P.scale le_rfl) u i) ^ a)
          (fun i u ↦ (asymptoticTheta (P.scale le_rfl) u i) ^ b) z = 0) ∧
    genTTBarRHS (hamiltonian (P.scale le_rfl)) (asymptoticTheta (P.scale le_rfl)) w z = -1 ∧
    (∑ a ∈ Finset.range 2, ∑ b ∈ Finset.range 2,
      wc (a + b) * ((a + b).choose a : ℝ) *
        ttbarBilinear (hamiltonian (P.scale le_rfl)) h
          (fun i u ↦ (asymptoticTheta (P.scale le_rfl) u i) ^ a)
          (fun i u ↦ (asymptoticTheta (P.scale le_rfl) u i) ^ b) z ≠
      genTTBarRHS (hamiltonian (P.scale le_rfl)) (asymptoticTheta (P.scale le_rfl)) w z) := by
  intro P h wc w z
  have hw : ∀ q : ℝ × ℝ, w q = h q.1 * (q.2 / 2) := fun q ↦ by simp [w, wc, h]; ring
  have hunsign : (∑ a ∈ Finset.range 2, ∑ b ∈ Finset.range 2,
      wc (a + b) * ((a + b).choose a : ℝ) *
        ttbarBilinear (hamiltonian (P.scale le_rfl)) h
          (fun i u ↦ (asymptoticTheta (P.scale le_rfl) u i) ^ a)
          (fun i u ↦ (asymptoticTheta (P.scale le_rfl) u i) ^ b) z) = 0 :=
    sum_ttbarBilinear_symm_weights_eq_zero (P.scale le_rfl) (fun _ ↦ rfl)
      (fun a b ↦ by rw [Nat.add_comm a b, Nat.choose_symm_add]) z
  have hxDot : ∀ i : Fin 2,
      (TauCeti.stdSymplecticForm (V := V 2)).poissonBracket (fun u ↦ u.1 i)
        (hamiltonian (P.scale le_rfl)) z = z.2 i := fun i ↦ by
    have hY : (fun u : V 2 × V 2 ↦ u.1 i) = fun u ↦ asymptoticY (P.scale le_rfl) u i := by
      funext u
      rw [asymptoticY_apply, ← asymptoticTheta_apply, asymptoticTheta_scale_zero]
      simp [cbaY_apply]
    rw [hY, poissonBracket_asymptoticY_hamiltonian, asymptoticTheta_scale_zero]
  have hrhs : genTTBarRHS (hamiltonian (P.scale le_rfl)) (asymptoticTheta (P.scale le_rfl)) w z =
      -1 := by
    simp only [genTTBarRHS_apply, hxDot, asymptoticTheta_scale_zero, hw, h, one_mul,
      Fin.sum_univ_two, z]
    norm_num
  exact ⟨hw, hunsign, hrhs, by rw [hunsign, hrhs]; norm_num⟩

end Papers.arxiv_2312_14855

