module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Johannes G. Borgqvist, Fredrik Ohlsson,
Xingjian Zhou, Ruth E. Baker, "Construction of integrable generalised travelling wave models and
analytical solutions using Lie symmetries", arXiv:2310.08296 (v2),
https://arxiv.org/abs/2310.08296. Original paper copyright (c) 2023 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import Papers.arxiv_2310_08296.SubalgebraCanonicalCoords

import Mathlib.Analysis.Calculus.MeanValue

/-!
# Canonical-Coordinate Quadrature and Uniqueness of the Integrated Wave Curve

This module formalizes the canonical-coordinate quadrature of Supplementary Material Section 4
(Eqs. `eq:ODE_canonical`, `eq:solution_1`, `eq:solution_2`, lines 590–606) of Borgqvist, Ohlsson,
Zhou, and Baker (`arXiv:2310.08296v2`), together with uniqueness of solutions to the separable
first-order canonical ODEs on open connected domains:

1. **Integrated canonical-coordinate solution (`canonicalR2Solution`)**:
   $$r_2(s_2) = \left(\frac{1}{(K\omega)^{1/(Kp)}(Kp)^{1/(Kp)}}\right)
     \left(\frac{1}{(s_2 + \tilde{\Upsilon})^{1/(Kp)}}\right),$$
   forward verification that $r_2(s_2)$ satisfies $v(r_2(s_2), r_2'(s_2)) = \omega$, and
   derivative verification for $s_2(r_2) = \frac{1}{K\omega(Kp)} r_2^{-Kp} - \tilde{\Upsilon}$
   solving $\frac{\mathrm{d}s_2}{\mathrm{d}r_2} = -\frac{1}{K\omega r_2^{Kp + 1}}$.
2. **Uniqueness by quadrature (`unique_canonicalS2_of_r2`, `unique_canonicalR2Solution`)**:
   Any differentiable solution $s_2(r_2)$ on an open preconnected positive domain equals
   $\frac{1}{K\omega(Kp)} r_2^{-Kp} - \tilde{\Upsilon}$ for some $\tilde{\Upsilon} \in \mathbb{R}$,
   and any positive differentiable solution $r_2(s_2)$ of $v(r_2, r_2') = \omega$ on a nonempty
   open preconnected interval with $K\omega > 0$ and $Kp > 0$ equals
   `canonicalR2Solution K p omega UpsilonTilde s₂` for some constant $\tilde{\Upsilon}$.
3. **Coordinate pull-back (`canonicalR2Solution_mul_exp_eq`)**:
   Closed-form evaluation of $r_2(s_2(z))\exp(-z/K)$ yielding the integration-constant
   reparameterization $\Upsilon = K p \tilde{\Upsilon}$ (rather than $\tilde{\Upsilon}/(Kp)$ printed
   on line 605).

## Main declarations

* `Papers.«arxiv-2310.08296».canonicalR2Solution`,
  `Papers.«arxiv-2310.08296».canonicalR2Solution_rpow`,
  `Papers.«arxiv-2310.08296».hasDerivAt_canonicalR2Solution`,
  `Papers.«arxiv-2310.08296».deriv_canonicalR2Solution`,
  `Papers.«arxiv-2310.08296».canonicalV_canonicalR2Solution`,
  `Papers.«arxiv-2310.08296».hasDerivAt_canonicalS2_of_r2`: canonical-coordinate quadrature curve
  and forward verification of $v(r_2, r_2') = \omega$.
* `Papers.«arxiv-2310.08296».unique_canonicalS2_of_r2`,
  `Papers.«arxiv-2310.08296».unique_canonicalR2Solution`: ODE uniqueness theorems on open
  preconnected domains for both `eq:ODE_canonical` and $v(r_2, r_2') = \omega$.
* `Papers.«arxiv-2310.08296».canonicalR2Solution_mul_exp_eq`: coordinate pull-back of
  `canonicalR2Solution` to original $(z, u)$ coordinates.

## Source correspondence

* Supplementary Material Section 4 (Eqs. `\label{eq:ODE_canonical}`, `\label{eq:solution_1}`,
  `\label{eq:solution_2}`, lines 590–606):
  `Papers.«arxiv-2310.08296».canonicalR2Solution`,
  `Papers.«arxiv-2310.08296».canonicalR2Solution_rpow`,
  `Papers.«arxiv-2310.08296».hasDerivAt_canonicalR2Solution`,
  `Papers.«arxiv-2310.08296».deriv_canonicalR2Solution`,
  `Papers.«arxiv-2310.08296».canonicalV_canonicalR2Solution`,
  `Papers.«arxiv-2310.08296».hasDerivAt_canonicalS2_of_r2`,
  `Papers.«arxiv-2310.08296».unique_canonicalS2_of_r2`,
  `Papers.«arxiv-2310.08296».unique_canonicalR2Solution`,
  `Papers.«arxiv-2310.08296».canonicalR2Solution_mul_exp_eq`.
-/

public section

namespace Papers.arxiv_2310_08296

private lemma one_div_rpow_inv_rpow' {x q : ℝ} (hx : 0 < x) (hq : q ≠ 0) :
    (1 / x ^ (1 / q)) ^ q = 1 / x := by
  rw [one_div, Real.inv_rpow (le_of_lt (Real.rpow_pos_of_pos hx _)),
    ← Real.rpow_mul (le_of_lt hx), one_div_mul_cancel hq, Real.rpow_one, one_div]

/-! ### 1. Integrated Canonical-Coordinate Solution Curve -/

/-- The integrated canonical-coordinate solution curve
$$r_2(s_2) = \left(\frac{1}{(K\omega)^{1/(Kp)}(Kp)^{1/(Kp)}}\right)
  \left(\frac{1}{(s_2 + \tilde{\Upsilon})^{1/(Kp)}}\right)$$
in canonical coordinates $(s_2, r_2)$ with integration constant $\tilde{\Upsilon}$. -/
noncomputable def canonicalR2Solution (K p omega UpsilonTilde s₂ : ℝ) : ℝ :=
  (1 / ((K * omega) ^ (1 / (K * p)) * (K * p) ^ (1 / (K * p)))) *
    (1 / (s₂ + UpsilonTilde) ^ (1 / (K * p)))

theorem canonicalR2Solution_def (K p omega UpsilonTilde s₂ : ℝ) :
    canonicalR2Solution K p omega UpsilonTilde s₂ =
      (1 / ((K * omega) ^ (1 / (K * p)) * (K * p) ^ (1 / (K * p)))) *
        (1 / (s₂ + UpsilonTilde) ^ (1 / (K * p))) := by
  rfl

@[simp, grind =]
theorem canonicalR2Solution_apply (K p omega UpsilonTilde s₂ : ℝ) :
    canonicalR2Solution K p omega UpsilonTilde s₂ =
      (1 / ((K * omega) ^ (1 / (K * p)) * (K * p) ^ (1 / (K * p)))) *
        (1 / (s₂ + UpsilonTilde) ^ (1 / (K * p))) := by
  rfl

/-- Power law satisfied by the integrated canonical-coordinate curve:
$$r_2(s_2)^{Kp} = \left(\frac{1}{K\omega(Kp)}\right)\left(\frac{1}{s_2 + \tilde{\Upsilon}}\right)$$
whenever $K\omega > 0$, $Kp > 0$, and $s_2 + \tilde{\Upsilon} > 0$. -/
theorem canonicalR2Solution_rpow {K p omega UpsilonTilde s₂ : ℝ}
    (hKomega : 0 < K * omega) (hKp : 0 < K * p) (hs : 0 < s₂ + UpsilonTilde) :
    (canonicalR2Solution K p omega UpsilonTilde s₂) ^ (K * p) =
      (1 / (K * omega * (K * p))) * (1 / (s₂ + UpsilonTilde)) := by
  have hKp_ne : K * p ≠ 0 := ne_of_gt hKp
  have h1 :
      1 / ((K * omega) ^ (1 / (K * p)) * (K * p) ^ (1 / (K * p))) =
        (1 / (K * omega) ^ (1 / (K * p))) * (1 / (K * p) ^ (1 / (K * p))) := by
    ring
  rw [canonicalR2Solution_def, h1,
    Real.mul_rpow
      (mul_nonneg (le_of_lt (one_div_pos.mpr (Real.rpow_pos_of_pos hKomega _)))
        (le_of_lt (one_div_pos.mpr (Real.rpow_pos_of_pos hKp _))))
      (le_of_lt (one_div_pos.mpr (Real.rpow_pos_of_pos hs _))),
    Real.mul_rpow (le_of_lt (one_div_pos.mpr (Real.rpow_pos_of_pos hKomega _)))
      (le_of_lt (one_div_pos.mpr (Real.rpow_pos_of_pos hKp _))),
    one_div_rpow_inv_rpow' hKomega hKp_ne,
    one_div_rpow_inv_rpow' hKp hKp_ne,
    one_div_rpow_inv_rpow' hs hKp_ne]
  ring

/-- Derivative relation for `canonicalR2Solution`:
$\frac{\mathrm{d}r_2}{\mathrm{d}s_2}(s_2) =
-\frac{1}{Kp(s_2 + \tilde{\Upsilon})} r_2(s_2)$
whenever $s_2 + \tilde{\Upsilon} > 0$. -/
theorem hasDerivAt_canonicalR2Solution {K p omega UpsilonTilde s₂ : ℝ}
    (hs : 0 < s₂ + UpsilonTilde) :
    HasDerivAt (canonicalR2Solution K p omega UpsilonTilde)
      (-(1 / (K * p)) * (1 / (s₂ + UpsilonTilde)) *
        canonicalR2Solution K p omega UpsilonTilde s₂) s₂ := by
  have hs_ne : s₂ + UpsilonTilde ≠ 0 := hs.ne'
  have hrpow_pos : 0 < (s₂ + UpsilonTilde) ^ (1 / (K * p)) :=
    Real.rpow_pos_of_pos hs _
  have hrpow_ne : (s₂ + UpsilonTilde) ^ (1 / (K * p)) ≠ 0 := hrpow_pos.ne'
  have hlin : HasDerivAt (fun s ↦ s + UpsilonTilde) 1 s₂ :=
    (hasDerivAt_id s₂).add_const UpsilonTilde
  have hpow :
      HasDerivAt (fun s ↦ (s + UpsilonTilde) ^ (1 / (K * p)))
        (1 * (1 / (K * p)) * (s₂ + UpsilonTilde) ^ (1 / (K * p) - 1)) s₂ :=
    hlin.rpow_const (p := 1 / (K * p)) (Or.inl hs_ne)
  have hinv :
      HasDerivAt (fun s ↦ ((s + UpsilonTilde) ^ (1 / (K * p)))⁻¹)
        (-(1 * (1 / (K * p)) * (s₂ + UpsilonTilde) ^ (1 / (K * p) - 1)) /
          ((s₂ + UpsilonTilde) ^ (1 / (K * p))) ^ 2) s₂ :=
    hpow.inv hrpow_ne
  have hmul :=
    hinv.const_mul (1 / ((K * omega) ^ (1 / (K * p)) * (K * p) ^ (1 / (K * p))))
  have hfn :
      (fun s ↦ (1 / ((K * omega) ^ (1 / (K * p)) * (K * p) ^ (1 / (K * p)))) *
          ((s + UpsilonTilde) ^ (1 / (K * p)))⁻¹) =
        canonicalR2Solution K p omega UpsilonTilde := by
    ext s
    simp only [canonicalR2Solution_def, one_div]
  change HasDerivAt
    (fun s ↦ (1 / ((K * omega) ^ (1 / (K * p)) * (K * p) ^ (1 / (K * p)))) *
      ((s + UpsilonTilde) ^ (1 / (K * p)))⁻¹) _ s₂ at hmul
  rw [hfn] at hmul
  convert hmul using 1
  rw [canonicalR2Solution_def]
  have hsub :
      (s₂ + UpsilonTilde) ^ (1 / (K * p) - 1) =
        (s₂ + UpsilonTilde) ^ (1 / (K * p)) / (s₂ + UpsilonTilde) := by
    rw [Real.rpow_sub hs, Real.rpow_one]
  rw [hsub]
  field_simp

/-- Explicit derivative formula for `canonicalR2Solution`. -/
theorem deriv_canonicalR2Solution {K p omega UpsilonTilde s₂ : ℝ}
    (hs : 0 < s₂ + UpsilonTilde) :
    deriv (canonicalR2Solution K p omega UpsilonTilde) s₂ =
      -(1 / (K * p)) * (1 / (s₂ + UpsilonTilde)) *
        canonicalR2Solution K p omega UpsilonTilde s₂ :=
  (hasDerivAt_canonicalR2Solution hs).deriv

/-- **Forward canonical-coordinate ODE verification**: for $K \neq 0$, $K\omega > 0$, $Kp > 0$,
and $s_2 + \tilde{\Upsilon} > 0$, the integrated curve $r_2(s_2) = \mathrm{canonicalR2Solution}$
satisfies $v(r_2(s_2), r_2'(s_2)) = \omega$. -/
theorem canonicalV_canonicalR2Solution {K p omega UpsilonTilde s₂ : ℝ}
    (hK : K ≠ 0) (hKomega : 0 < K * omega) (hKp : 0 < K * p)
    (hs : 0 < s₂ + UpsilonTilde) :
    canonicalV K p (canonicalR2Solution K p omega UpsilonTilde s₂)
      (deriv (canonicalR2Solution K p omega UpsilonTilde) s₂) = omega := by
  have hr2_pos : 0 < canonicalR2Solution K p omega UpsilonTilde s₂ := by
    rw [canonicalR2Solution_def]
    positivity
  have hr2_ne : canonicalR2Solution K p omega UpsilonTilde s₂ ≠ 0 := hr2_pos.ne'
  have hKp_ne : K * p ≠ 0 := hKp.ne'
  have hp_ne : p ≠ 0 := right_ne_zero_of_mul hKp_ne
  have hs_ne : s₂ + UpsilonTilde ≠ 0 := hs.ne'
  have hKomega_ne : K * omega ≠ 0 := hKomega.ne'
  rw [canonicalV_def, deriv_canonicalR2Solution hs,
    Real.rpow_add hr2_pos, Real.rpow_one,
    canonicalR2Solution_rpow hKomega hKp hs]
  field_simp

/-- The inverse canonical-coordinate relation
$s_2(r_2) = \frac{1}{K\omega(Kp)} r_2^{-Kp} - \tilde{\Upsilon}$ satisfies the separable first-order
canonical ODE $\frac{\mathrm{d}s_2}{\mathrm{d}r_2} = -\frac{1}{K\omega}\frac{1}{r_2^{Kp + 1}}$
for $r_2 > 0$, $K \neq 0$, $p \neq 0$, and $\omega \neq 0$. -/
theorem hasDerivAt_canonicalS2_of_r2 {K p omega UpsilonTilde r₂ : ℝ}
    (hK : K ≠ 0) (hp : p ≠ 0) (homega : omega ≠ 0) (hr₂ : 0 < r₂) :
    HasDerivAt (fun r ↦ (1 / (K * omega * (K * p))) * (1 / r ^ (K * p)) - UpsilonTilde)
      (-(1 / (K * omega)) * (1 / r₂ ^ (K * p + 1))) r₂ := by
  have hrpow_pos : 0 < r₂ ^ (K * p) := Real.rpow_pos_of_pos hr₂ _
  have hrpow_ne : r₂ ^ (K * p) ≠ 0 := ne_of_gt hrpow_pos
  have h1 :
      HasDerivAt (fun r : ℝ ↦ (r ^ (K * p))⁻¹)
        (-(K * p * r₂ ^ (K * p - 1)) / (r₂ ^ (K * p)) ^ 2) r₂ :=
    (Real.hasDerivAt_rpow_const (p := K * p) (Or.inl (ne_of_gt hr₂))).inv hrpow_ne
  simp only [one_div] at h1 ⊢
  have h2 := (h1.const_mul (K * omega * (K * p))⁻¹).sub_const UpsilonTilde
  convert h2 using 1
  have hsub : r₂ ^ (K * p - 1) = r₂ ^ (K * p) / r₂ := by
    rw [Real.rpow_sub hr₂, Real.rpow_one]
  have hadd : r₂ ^ (K * p + 1) = r₂ ^ (K * p) * r₂ := by
    rw [Real.rpow_add hr₂, Real.rpow_one]
  rw [hsub, hadd]
  field_simp

/-! ### 2. Uniqueness of Solutions to the Canonical Quadrature ODEs -/

/-- **Uniqueness for `eq:ODE_canonical`**: any differentiable solution $s_2(r_2)$ on a nonempty
open preconnected domain $I \subseteq (0, \infty)$ of
$\frac{\mathrm{d}s_2}{\mathrm{d}r_2} = -\frac{1}{K\omega}\frac{1}{r_2^{Kp + 1}}$
has the exact quadrature form
$s_2(r_2) = \frac{1}{K\omega(Kp)} r_2^{-Kp} - \tilde{\Upsilon}$ for some constant
$\tilde{\Upsilon} \in \mathbb{R}$. -/
theorem unique_canonicalS2_of_r2 {K p omega : ℝ} {I : Set ℝ} {s₂ : ℝ → ℝ}
    (hI_open : IsOpen I) (hI_conn : IsPreconnected I) (hI_ne : I.Nonempty)
    (hI_pos : ∀ r ∈ I, 0 < r)
    (hK : K ≠ 0) (hp : p ≠ 0) (homega : omega ≠ 0)
    (hs₂_diff : DifferentiableOn ℝ s₂ I)
    (hode : ∀ r ∈ I, deriv s₂ r = -(1 / (K * omega)) * (1 / r ^ (K * p + 1))) :
    ∃ UpsilonTilde : ℝ, ∀ r ∈ I,
      s₂ r = (1 / (K * omega * (K * p))) * (1 / r ^ (K * p)) - UpsilonTilde := by
  let g : ℝ → ℝ := fun r ↦ (1 / (K * omega * (K * p))) * (1 / r ^ (K * p)) - 0
  let diff : ℝ → ℝ := fun r ↦ s₂ r - g r
  have hg_hasDeriv : ∀ r ∈ I,
      HasDerivAt g (-(1 / (K * omega)) * (1 / r ^ (K * p + 1))) r :=
    fun r hr ↦ hasDerivAt_canonicalS2_of_r2 hK hp homega (hI_pos r hr)
  have hdiff_on : DifferentiableOn ℝ diff I := by
    intro r hr
    have hs_at : DifferentiableAt ℝ s₂ r := (hs₂_diff r hr).differentiableAt (hI_open.mem_nhds hr)
    exact (hs_at.sub (hg_hasDeriv r hr).differentiableAt).differentiableWithinAt
  have hderiv_zero : Set.EqOn (deriv diff) 0 I := by
    intro r hr
    have hs_at : DifferentiableAt ℝ s₂ r := (hs₂_diff r hr).differentiableAt (hI_open.mem_nhds hr)
    have h_eq : HasDerivAt diff
        (deriv s₂ r - (-(1 / (K * omega)) * (1 / r ^ (K * p + 1)))) r :=
      hs_at.hasDerivAt.sub (hg_hasDeriv r hr)
    rw [h_eq.deriv, hode r hr, sub_self, Pi.zero_apply]
  obtain ⟨r₀, hr₀⟩ := hI_ne
  refine ⟨-diff r₀, fun r hr ↦ ?_⟩
  have hconst : diff r = diff r₀ :=
    hI_open.is_const_of_deriv_eq_zero hI_conn hdiff_on hderiv_zero hr hr₀
  dsimp only [diff, g] at hconst
  linarith

/-- **Uniqueness for $v(r_2, r_2') = \omega$**: on a nonempty open preconnected interval $I$, any
positive differentiable function $r_2 : I \to (0, \infty)$ solving
$v(r_2(s_2), r_2'(s_2)) = \omega$ with $K\omega > 0$ and $Kp > 0$ satisfies
$s_2 + \tilde{\Upsilon} > 0$ and $r_2(s_2) = \mathrm{canonicalR2Solution}(K, p, \omega,
\tilde{\Upsilon}, s_2)$ on $I$ for some constant $\tilde{\Upsilon} \in \mathbb{R}$. -/
theorem unique_canonicalR2Solution {K p omega : ℝ} {I : Set ℝ} {r₂ : ℝ → ℝ}
    (hI_open : IsOpen I) (hI_conn : IsPreconnected I) (hI_ne : I.Nonempty)
    (hKomega : 0 < K * omega) (hKp : 0 < K * p)
    (hr₂_pos : ∀ s ∈ I, 0 < r₂ s)
    (hr₂_diff : DifferentiableOn ℝ r₂ I)
    (hode : ∀ s ∈ I, canonicalV K p (r₂ s) (deriv r₂ s) = omega) :
    ∃ UpsilonTilde : ℝ, ∀ s ∈ I,
      0 < s + UpsilonTilde ∧ r₂ s = canonicalR2Solution K p omega UpsilonTilde s := by
  have hK : K ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hKp
    exact lt_irrefl 0 hKp
  let Ψ : ℝ → ℝ := fun s ↦ (r₂ s) ^ (-(K * p)) - K * omega * (K * p) * s
  have hΨ_hasDeriv : ∀ s ∈ I, HasDerivAt Ψ 0 s := by
    intro s hs
    have hr_pos : 0 < r₂ s := hr₂_pos s hs
    have hr_at : DifferentiableAt ℝ r₂ s := (hr₂_diff s hs).differentiableAt (hI_open.mem_nhds hs)
    have hrpow : HasDerivAt (fun s' ↦ (r₂ s') ^ (-(K * p)))
        ((-(K * p)) * (r₂ s) ^ (-(K * p) - 1) * deriv r₂ s) s := by
      have h := hr_at.hasDerivAt.rpow_const (p := -(K * p)) (Or.inl hr_pos.ne')
      convert h using 1
      ring
    have hlin : HasDerivAt (fun s' ↦ K * omega * (K * p) * s') (K * omega * (K * p)) s := by
      simpa using (hasDerivAt_id s).const_mul (K * omega * (K * p))
    have hsub := hrpow.sub hlin
    have hderiv_r2 : deriv r₂ s = -omega * K * (r₂ s) ^ (K * p + 1) := by
      have h1 := eq_neg_canonicalV_mul (p := p) (dr₂ := deriv r₂ s) hK hr_pos
      rwa [hode s hs] at h1
    have h_pow_cancel : (r₂ s) ^ (-(K * p) - 1) * (r₂ s) ^ (K * p + 1) = 1 := by
      rw [← Real.rpow_add hr_pos]
      have h0 : -(K * p) - 1 + (K * p + 1) = 0 := by ring
      rw [h0, Real.rpow_zero]
    have hzero : (-(K * p)) * (r₂ s) ^ (-(K * p) - 1) * deriv r₂ s - K * omega * (K * p) = 0 := by
      rw [hderiv_r2]
      calc
        -(K * p) * (r₂ s) ^ (-(K * p) - 1) * (-omega * K * (r₂ s) ^ (K * p + 1)) -
            K * omega * (K * p)
            = (K * omega * (K * p)) * ((r₂ s) ^ (-(K * p) - 1) * (r₂ s) ^ (K * p + 1)) -
                K * omega * (K * p) := by ring
        _ = (K * omega * (K * p)) * 1 - K * omega * (K * p) := by rw [h_pow_cancel]
        _ = 0 := by ring
    rwa [hzero] at hsub
  have hΨ_diff : DifferentiableOn ℝ Ψ I :=
    fun s hs ↦ (hΨ_hasDeriv s hs).differentiableAt.differentiableWithinAt
  have hΨ_deriv0 : Set.EqOn (deriv Ψ) 0 I :=
    fun s hs ↦ (hΨ_hasDeriv s hs).deriv
  obtain ⟨s₀, hs₀⟩ := hI_ne
  let UpsilonTilde : ℝ := Ψ s₀ / (K * omega * (K * p))
  have hC : 0 < K * omega * (K * p) := mul_pos hKomega hKp
  refine ⟨UpsilonTilde, fun s hs ↦ ?_⟩
  have hconst : Ψ s = Ψ s₀ :=
    hI_open.is_const_of_deriv_eq_zero hI_conn hΨ_diff hΨ_deriv0 hs hs₀
  have hpow_eq : (r₂ s) ^ (-(K * p)) = K * omega * (K * p) * (s + UpsilonTilde) := by
    have h1 : (r₂ s) ^ (-(K * p)) - K * omega * (K * p) * s = Ψ s₀ := hconst
    have h2 : K * omega * (K * p) * UpsilonTilde = Ψ s₀ := by
      dsimp only [UpsilonTilde]
      exact mul_div_cancel₀ _ hC.ne'
    linarith
  have hr_pos : 0 < r₂ s := hr₂_pos s hs
  have hrpow_pos : 0 < (r₂ s) ^ (-(K * p)) := Real.rpow_pos_of_pos hr_pos _
  have hs_add_pos : 0 < s + UpsilonTilde := by
    have hprod_pos : 0 < K * omega * (K * p) * (s + UpsilonTilde) := by
      rwa [← hpow_eq]
    exact pos_of_mul_pos_right hprod_pos hC.le
  refine ⟨hs_add_pos, ?_⟩
  have hKp_ne : K * p ≠ 0 := hKp.ne'
  have hp_ne : p ≠ 0 := right_ne_zero_of_mul hKp_ne
  have h_inv_pow : ((r₂ s) ^ (-(K * p))) ^ (-(1 / (K * p))) = r₂ s := by
    rw [← Real.rpow_mul hr_pos.le]
    have hexp : -(K * p) * -(1 / (K * p)) = 1 := by field_simp
    rw [hexp, Real.rpow_one]
  rw [← h_inv_pow, hpow_eq]
  have h_rhs1 :
      (K * omega * (K * p) * (s + UpsilonTilde)) ^ (-(1 / (K * p))) =
        (K * omega * (K * p)) ^ (-(1 / (K * p))) * (s + UpsilonTilde) ^ (-(1 / (K * p))) :=
    Real.mul_rpow hC.le hs_add_pos.le
  have h_rhs2 :
      (K * omega * (K * p)) ^ (-(1 / (K * p))) =
        (K * omega) ^ (-(1 / (K * p))) * (K * p) ^ (-(1 / (K * p))) :=
    Real.mul_rpow hKomega.le hKp.le
  rw [h_rhs1, h_rhs2, Real.rpow_neg hKomega.le, Real.rpow_neg hKp.le, Real.rpow_neg hs_add_pos.le,
    canonicalR2Solution_def]
  simp only [one_div]
  ring

/-! ### 3. Coordinate Pull-Back to Original Coordinates $(z, u)$ -/

/-- Evaluating `canonicalR2Solution K p omega UpsilonTilde (canonicalS2 K p z) *`
`Real.exp (-(z / K))` for $Kp > 0$ and $1 + K p \tilde{\Upsilon} \exp(pz) > 0$ yields the analytical
sigmoid formula with reparameterized integration constant $\Upsilon = K p \tilde{\Upsilon}$. -/
theorem canonicalR2Solution_mul_exp_eq {K p omega UpsilonTilde z : ℝ}
    (hKp : 0 < K * p)
    (hpos : 0 < 1 + K * p * UpsilonTilde * Real.exp (p * z)) :
    canonicalR2Solution K p omega UpsilonTilde (canonicalS2 K p z) *
        Real.exp (-(z / K)) =
      (1 / (K * omega) ^ (1 / (K * p))) *
        (1 / (1 + K * p * UpsilonTilde * Real.exp (p * z)) ^ (1 / (K * p))) := by
  have hKp_ne : K * p ≠ 0 := ne_of_gt hKp
  have hK_ne : K ≠ 0 := left_ne_zero_of_mul hKp_ne
  have hp_ne : p ≠ 0 := right_ne_zero_of_mul hKp_ne
  rw [canonicalR2Solution_def, canonicalS2_def]
  have hprod :
      (K * p) * ((1 / (K * p)) * Real.exp (-p * z) + UpsilonTilde) =
        Real.exp (-p * z) * (1 + K * p * UpsilonTilde * Real.exp (p * z)) := by
    have hexp_cancel : Real.exp (-p * z) * Real.exp (p * z) = 1 := by
      rw [← Real.exp_add]
      simp
    calc
      (K * p) * ((1 / (K * p)) * Real.exp (-p * z) + UpsilonTilde)
        = Real.exp (-p * z) + K * p * UpsilonTilde * 1 := by
          rw [mul_add, ← mul_assoc, mul_one_div_cancel hKp_ne, one_mul, mul_one]
      _ = Real.exp (-p * z) +
            K * p * UpsilonTilde * (Real.exp (-p * z) * Real.exp (p * z)) := by
          rw [hexp_cancel]
      _ = Real.exp (-p * z) * (1 + K * p * UpsilonTilde * Real.exp (p * z)) := by
          ring
  have hs_pos : 0 < (1 / (K * p)) * Real.exp (-p * z) + UpsilonTilde := by
    have hprod_pos :
        0 < (K * p) * ((1 / (K * p)) * Real.exp (-p * z) + UpsilonTilde) := by
      rw [hprod]
      exact mul_pos (Real.exp_pos _) hpos
    exact pos_of_mul_pos_right hprod_pos hKp.le
  have hrpow_combine :
      (K * p) ^ (1 / (K * p)) *
          ((1 / (K * p)) * Real.exp (-p * z) + UpsilonTilde) ^ (1 / (K * p)) =
        Real.exp (-(z / K)) *
          (1 + K * p * UpsilonTilde * Real.exp (p * z)) ^ (1 / (K * p)) := by
    rw [← Real.mul_rpow hKp.le hs_pos.le, hprod,
      Real.mul_rpow (Real.exp_pos _).le hpos.le, ← Real.exp_mul]
    congr 1
    congr 1
    field_simp
  have hexp_ne : Real.exp (-(z / K)) ≠ 0 := Real.exp_ne_zero _
  have h1 :
      (1 / ((K * omega) ^ (1 / (K * p)) * (K * p) ^ (1 / (K * p)))) *
          (1 / ((1 / (K * p)) * Real.exp (-p * z) + UpsilonTilde) ^ (1 / (K * p))) *
          Real.exp (-(z / K)) =
        (1 / (K * omega) ^ (1 / (K * p))) *
          (Real.exp (-(z / K)) /
            ((K * p) ^ (1 / (K * p)) *
              ((1 / (K * p)) * Real.exp (-p * z) + UpsilonTilde) ^ (1 / (K * p)))) := by
    ring
  rw [h1, hrpow_combine]
  field_simp

end Papers.arxiv_2310_08296
