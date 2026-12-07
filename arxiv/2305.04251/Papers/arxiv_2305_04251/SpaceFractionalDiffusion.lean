module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gianni Pagnini and Claudio Runfola,
   "Mellin definition of the fractional Laplacian", arXiv:2305.04251v2 (main.tex, 2023-05-07),
   https://arxiv.org/abs/2305.04251v1. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors or copyright holders is implied.
   See README.md. -/

public import Papers.arxiv_2305_04251.RieszDerivative

import Mathlib.Analysis.Calculus.ParametricIntegral
import TauCeti.MeasureTheory.Integral.RpowLaplace

/-!
# Application to the Space-Fractional Diffusion Equation (`\eqref{eq:SFDE}`)

This module formalizes Section 4 of Gianni Pagnini and Claudio Runfola, *Mellin definition of the
fractional Laplacian* (`arXiv:2305.04251`, `main.tex`, lines
886--1023):

- The space-fractional Cauchy problem (`\eqref{eq:SFDE}`):
  `\frac{\partial P}{\partial t} = \mathcal{L}_\alpha P = -(-\Delta)^{\alpha/2} P`,
  `P(x; 0) = \delta(x)` on `\mathbb{R}^n \times (0, \infty)` for `\alpha \in (0, 2)`.
- The Mellin-transformed LHS (`\eqref{eq:LHS}`) via Ormerod's functional equation (`\ref{Th2}`)
  and Mellin-transformed RHS (`\eqref{eq:RHS}`--`\eqref{eq:RHS2}`) via Theorem `\ref{Th1}` and
  Theorem `\ref{Th2}`, yielding the differential-difference equation `(4.5)`--`(4.6)` for
  `\mathcal{M}(\mathcal{F}' P)(n - s; t)`.
- The isotropic `\alpha`-stable Lévy fundamental solution
  `P_\alpha(x; t) = \int_{\mathbb{R}^n} e^{2\pi i \kappa \cdot x} e^{-(2\pi|\kappa|)^\alpha t}
  \, d\kappa = t^{-n/\alpha} \mathcal{P}_\alpha(|x| t^{-1/\alpha})`, its Fourier transform
  `\mathcal{F}' P_\alpha(\kappa; t) = e^{-(2\pi|\kappa|)^\alpha t}`, its exact self-similarity
  scaling law, its pointwise time-derivative satisfaction of `\eqref{eq:SFDE}`, its Mellin
  moments and satisfaction of `(4.5)`, its one-dimensional specialization (`n = 1`), and an
  explicit mass-normalization witness in `n = 2` for the dimensional prefactor typo `t^{-1/\alpha}`
  vs `t^{-n/\alpha}` in line 1013 of `main.tex`.

## Main declarations

- `Papers.«arxiv-2305.04251».mellin_rhs_factor_eq_fourierPrime_shift`: algebraic derivation of
  `\eqref{eq:RHS2}` from `\eqref{eq:RHS}` and Ormerod's functional equation `\eqref{eq:th2}`.
- `Papers.«arxiv-2305.04251».mellin_sfde_comparison`: equivalence of
  `\eqref{eq:LHS} = \eqref{eq:RHS2}` with `(4.5)` after canceling the nonvanishing Gamma-power
  prefactor.
- `Papers.«arxiv-2305.04251».levyStableChar`: isotropic `\alpha`-stable characteristic function
  `\kappa \mapsto e^{-(2\pi\|\kappa\|)^\alpha t}`.
- `Papers.«arxiv-2305.04251».levyStableFundamental` and
  `Papers.«arxiv-2305.04251».levyStableProfile`: radial `\alpha`-stable Lévy density
  `P_\alpha(x; t)` and unit-time radial profile `\mathcal{P}_\alpha(r)`.
- `Papers.«arxiv-2305.04251».isRadial_levyStableFundamental`,
  `Papers.«arxiv-2305.04251».levyStableFundamental_scaling`,
  `Papers.«arxiv-2305.04251».paperFourierPrime_levyStableFundamental`,
  `Papers.«arxiv-2305.04251».integral_levyStableFundamental_eq_one`,
  `Papers.«arxiv-2305.04251».hasDerivAt_levyStableFundamental_eq_fractionalLaplacian`,
  `Papers.«arxiv-2305.04251».mellin_levyStableChar_eq`,
  `Papers.«arxiv-2305.04251».hasDerivAt_mellin_levyStableChar`,
  `Papers.«arxiv-2305.04251».levyStableFundamental_one_dim_scaling`, and
  `Papers.«arxiv-2305.04251».levyStableFundamental_printed_scaling_mass_ne`.
-/

public section

open Filter MeasureTheory Metric Set Topology
open scoped ContDiff FourierTransform RealInnerProductSpace SchwartzMap

namespace Papers.arxiv_2305_04251

/-! ### Mellin-space algebraic derivation (`\eqref{eq:LHS}`--`\eqref{eq:RHS2}`) -/

section MellinSFDE

/-- **Algebraic reduction from `\eqref{eq:RHS}` to `\eqref{eq:RHS2}`**: substituting Ormerod's
functional equation `\eqref{eq:th2}` at `s - \alpha` into Theorem `\ref{Th1}` (`\eqref{eq:th1}`)
eliminates `\Gamma[(n - (s - \alpha))/2]` and `\Gamma((s - \alpha)/2)`, yielding
`\mathcal{M}(\mathcal{L} P)(s) =
  -2^\alpha \pi^{n/2 - (s - \alpha)} \frac{\Gamma(s/2)}{\Gamma((n - s)/2)}
  \mathcal{M}(\mathcal{F}' P)(n - (s - \alpha))`. -/
theorem mellin_rhs_factor_eq_fourierPrime_shift {n : ℕ} {α : ℝ} {s : ℂ}
    (hs_n : s.re < (n : ℝ)) (hs_α : α < s.re) (hsa_n : s.re - α < (n : ℝ))
    (mP_sa mFP_nsa : ℂ)
    (horm_sa : mP_sa =
      (Real.pi : ℂ) ^ ((n : ℂ) / 2 - (s - (α : ℂ))) *
        (Complex.Gamma ((s - (α : ℂ)) / 2) /
          Complex.Gamma (((n : ℂ) - (s - (α : ℂ))) / 2)) * mFP_nsa) :
    -((2 : ℂ) ^ (α : ℂ)) *
        ((Complex.Gamma (s / 2) * Complex.Gamma (((n : ℂ) - (s - (α : ℂ))) / 2)) /
          (Complex.Gamma (((n : ℂ) - s) / 2) * Complex.Gamma ((s - (α : ℂ)) / 2))) *
        mP_sa =
      -((2 : ℂ) ^ (α : ℂ)) * (Real.pi : ℂ) ^ ((n : ℂ) / 2 - (s - (α : ℂ))) *
        (Complex.Gamma (s / 2) / Complex.Gamma (((n : ℂ) - s) / 2)) * mFP_nsa := by
  have hG1 : Complex.Gamma (((n : ℂ) - (s - (α : ℂ))) / 2) ≠ 0 := by
    refine Complex.Gamma_ne_zero_of_re_pos ?_
    simp only [Complex.div_ofNat_re, Complex.sub_re, Complex.natCast_re, Complex.ofReal_re]
    linarith
  have hG2 : Complex.Gamma ((s - (α : ℂ)) / 2) ≠ 0 := by
    refine Complex.Gamma_ne_zero_of_re_pos ?_
    simp only [Complex.div_ofNat_re, Complex.sub_re, Complex.ofReal_re]
    linarith
  have hG3 : Complex.Gamma (((n : ℂ) - s) / 2) ≠ 0 := by
    refine Complex.Gamma_ne_zero_of_re_pos ?_
    simp only [Complex.div_ofNat_re, Complex.sub_re, Complex.natCast_re]
    linarith
  rw [horm_sa]
  field_simp [hG1, hG2, hG3]

/-- **Comparison of `\eqref{eq:LHS}` and `\eqref{eq:RHS2}` (`(4.5)`)**: for `0 < s.re < n`,
the common prefactor `\pi^{n/2 - s} \frac{\Gamma(s/2)}{\Gamma((n - s)/2)}` is nonzero, so
`\partial_t \mathcal{M}(\mathcal{F}' P)(n - s) =
  -(2\pi)^\alpha \mathcal{M}(\mathcal{F}' P)(n - (s - \alpha))`
iff `\partial_t \mathcal{M} P(s) = \mathcal{M}(\mathcal{L} P)(s)`. -/
theorem mellin_sfde_comparison {n : ℕ} {α : ℝ} {s : ℂ}
    (hs0 : 0 < s.re) (hsn : s.re < (n : ℝ)) (dt_mFP mFP_nsa : ℂ) :
    (Real.pi : ℂ) ^ ((n : ℂ) / 2 - s) *
        (Complex.Gamma (s / 2) / Complex.Gamma (((n : ℂ) - s) / 2)) * dt_mFP =
      -((2 : ℂ) ^ (α : ℂ)) * (Real.pi : ℂ) ^ ((n : ℂ) / 2 - (s - (α : ℂ))) *
        (Complex.Gamma (s / 2) / Complex.Gamma (((n : ℂ) - s) / 2)) * mFP_nsa ↔
      dt_mFP = -(((2 * Real.pi : ℝ) : ℂ) ^ (α : ℂ)) * mFP_nsa := by
  have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hpi_pow_ne : (Real.pi : ℂ) ^ ((n : ℂ) / 2 - s) ≠ 0 :=
    Complex.cpow_ne_zero_iff.mpr (Or.inl hpi_ne)
  have hGs_ne : Complex.Gamma (s / 2) ≠ 0 :=
    Complex.Gamma_ne_zero_of_re_pos (by simp [Complex.div_ofNat_re]; linarith)
  have hGns_ne : Complex.Gamma (((n : ℂ) - s) / 2) ≠ 0 := by
    refine Complex.Gamma_ne_zero_of_re_pos ?_
    simp only [Complex.div_ofNat_re, Complex.sub_re, Complex.natCast_re]
    linarith
  have hpre_ne : (Real.pi : ℂ) ^ ((n : ℂ) / 2 - s) *
      (Complex.Gamma (s / 2) / Complex.Gamma (((n : ℂ) - s) / 2)) ≠ 0 :=
    mul_ne_zero hpi_pow_ne (div_ne_zero hGs_ne hGns_ne)
  have hpi_split : (Real.pi : ℂ) ^ ((n : ℂ) / 2 - (s - (α : ℂ))) =
      (Real.pi : ℂ) ^ ((n : ℂ) / 2 - s) * (Real.pi : ℂ) ^ (α : ℂ) := by
    rw [← Complex.cpow_add _ _ hpi_ne]
    congr 1
    ring
  have h2pi_pow : ((2 * Real.pi : ℝ) : ℂ) ^ (α : ℂ) =
      (2 : ℂ) ^ (α : ℂ) * (Real.pi : ℂ) ^ (α : ℂ) := by
    rw [← Complex.ofReal_cpow (by positivity) α, Real.mul_rpow zero_le_two Real.pi_pos.le,
      Complex.ofReal_mul, Complex.ofReal_cpow zero_le_two α,
      Complex.ofReal_cpow Real.pi_pos.le α]
    norm_num
  rw [hpi_split, h2pi_pow]
  have hrhs_rew : -((2 : ℂ) ^ (α : ℂ)) *
        ((Real.pi : ℂ) ^ ((n : ℂ) / 2 - s) * (Real.pi : ℂ) ^ (α : ℂ)) *
        (Complex.Gamma (s / 2) / Complex.Gamma (((n : ℂ) - s) / 2)) * mFP_nsa =
      ((Real.pi : ℂ) ^ ((n : ℂ) / 2 - s) *
        (Complex.Gamma (s / 2) / Complex.Gamma (((n : ℂ) - s) / 2))) *
        (-((2 : ℂ) ^ (α : ℂ) * (Real.pi : ℂ) ^ (α : ℂ)) * mFP_nsa) := by
    ring
  rw [hrhs_rew]
  exact mul_right_inj' hpre_ne

end MellinSFDE

/-! ### Isotropic `\alpha`-stable Lévy fundamental solution (`P_\alpha(x; t)`) -/

section LevyStableFundamental

/-- Isotropic `\alpha`-stable characteristic function `\mathcal{F}' P(\kappa; t) =
e^{-(2\pi\|\kappa\|)^\alpha t}` solving `(4.5)`--`(4.6)` with initial datum `1` at `t = 0`. -/
@[expose]
noncomputable def levyStableChar {n : ℕ} (α t : ℝ) (κ : EuclideanSpace ℝ (Fin n)) : ℂ :=
  Complex.exp (-(((2 * Real.pi * ‖κ‖) ^ α * t : ℝ) : ℂ))

/-- Definitional formula for `levyStableChar`. -/
theorem levyStableChar_def {n : ℕ} (α t : ℝ) (κ : EuclideanSpace ℝ (Fin n)) :
    levyStableChar α t κ = Complex.exp (-(((2 * Real.pi * ‖κ‖) ^ α * t : ℝ) : ℂ)) := rfl

private lemma integrable_exp_neg_rpow_mul {n : ℕ} {α c : ℝ} (hα : 0 < α) (hc : 0 < c) :
    Integrable (fun κ : EuclideanSpace ℝ (Fin n) ↦ Real.exp (-c * ‖κ‖ ^ α)) := by
  obtain ⟨k, hk⟩ := exists_nat_gt ((n : ℝ) / α)
  have hkα : (n : ℝ) < (k : ℝ) * α := (div_lt_iff₀ hα).mp hk
  let C₀ : ℝ := (2 : ℝ) ^ ((k : ℝ) * α) * (1 + (k.factorial : ℝ) / c ^ k)
  have hdom : Integrable (fun κ : EuclideanSpace ℝ (Fin n) ↦
      C₀ * (1 + ‖κ‖) ^ (-((k : ℝ) * α))) := by
    have hint : Integrable (fun κ : EuclideanSpace ℝ (Fin n) ↦ (1 + ‖κ‖) ^ (-((k : ℝ) * α))) :=
      integrable_one_add_norm (by rw [finrank_euclideanSpace_fin]; exact hkα)
    exact hint.const_mul C₀
  have hmeas : AEStronglyMeasurable (fun κ : EuclideanSpace ℝ (Fin n) ↦
      Real.exp (-c * ‖κ‖ ^ α)) volume := by
    have hcont : Continuous fun κ : EuclideanSpace ℝ (Fin n) ↦ Real.exp (-c * ‖κ‖ ^ α) := by
      fun_prop
    exact hcont.aestronglyMeasurable
  refine hdom.mono' hmeas (Eventually.of_forall fun κ ↦ ?_)
  rw [Real.norm_of_nonneg (Real.exp_pos _).le]
  have h1_pos : 0 < 1 + ‖κ‖ := by positivity
  rw [Real.rpow_neg h1_pos.le, ← div_eq_mul_inv,
    le_div_iff₀ (Real.rpow_pos_of_pos h1_pos _)]
  by_cases hκ : ‖κ‖ ≤ 1
  · have hexp_le1 : Real.exp (-c * ‖κ‖ ^ α) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      have : 0 ≤ c * ‖κ‖ ^ α := by positivity
      linarith
    have h1_le2 : (1 + ‖κ‖) ^ ((k : ℝ) * α) ≤ (2 : ℝ) ^ ((k : ℝ) * α) :=
      Real.rpow_le_rpow h1_pos.le (by linarith) (by positivity)
    have h2_le_C₀ : (2 : ℝ) ^ ((k : ℝ) * α) ≤ C₀ := by
      dsimp only [C₀]
      have : 0 ≤ (k.factorial : ℝ) / c ^ k := by positivity
      nlinarith [Real.rpow_pos_of_pos zero_lt_two ((k : ℝ) * α)]
    calc Real.exp (-c * ‖κ‖ ^ α) * (1 + ‖κ‖) ^ ((k : ℝ) * α)
        ≤ 1 * (2 : ℝ) ^ ((k : ℝ) * α) :=
          mul_le_mul hexp_le1 h1_le2 (Real.rpow_nonneg h1_pos.le _) zero_le_one
      _ = (2 : ℝ) ^ ((k : ℝ) * α) := one_mul _
      _ ≤ C₀ := h2_le_C₀
  · push Not at hκ
    have hκ_pos : 0 < ‖κ‖ := zero_lt_one.trans hκ
    have hu_nn : 0 ≤ c * ‖κ‖ ^ α := by positivity
    have hpow_le : (c * ‖κ‖ ^ α) ^ k / (k.factorial : ℝ) ≤ Real.exp (c * ‖κ‖ ^ α) :=
      Real.pow_div_factorial_le_exp (c * ‖κ‖ ^ α) hu_nn k
    have hexp_inv : Real.exp (-c * ‖κ‖ ^ α) = (Real.exp (c * ‖κ‖ ^ α))⁻¹ := by
      rw [← Real.exp_neg]; congr 1; ring
    have h1_le_2k : (1 + ‖κ‖) ^ ((k : ℝ) * α) ≤ (2 : ℝ) ^ ((k : ℝ) * α) * ‖κ‖ ^ ((k : ℝ) * α) := by
      rw [← Real.mul_rpow zero_le_two hκ_pos.le]
      exact Real.rpow_le_rpow h1_pos.le (by linarith) (by positivity)
    have hpow_k : (‖κ‖ ^ α) ^ k = ‖κ‖ ^ ((k : ℝ) * α) := by
      rw [← Real.rpow_natCast (‖κ‖ ^ α) k, ← Real.rpow_mul hκ_pos.le, mul_comm]
    have hden_pos : 0 < (c * ‖κ‖ ^ α) ^ k / (k.factorial : ℝ) := by positivity
    have hinv_le : (Real.exp (c * ‖κ‖ ^ α))⁻¹ ≤
        ((c * ‖κ‖ ^ α) ^ k / (k.factorial : ℝ))⁻¹ :=
      inv_anti₀ hden_pos hpow_le
    have hratio : (1 + ‖κ‖) ^ ((k : ℝ) * α) / ‖κ‖ ^ ((k : ℝ) * α) ≤ (2 : ℝ) ^ ((k : ℝ) * α) :=
      (div_le_iff₀ (Real.rpow_pos_of_pos hκ_pos _)).mpr h1_le_2k
    have hcalc : (Real.exp (c * ‖κ‖ ^ α))⁻¹ * (1 + ‖κ‖) ^ ((k : ℝ) * α) ≤
        ((k.factorial : ℝ) / c ^ k) * (2 : ℝ) ^ ((k : ℝ) * α) := by
      calc (Real.exp (c * ‖κ‖ ^ α))⁻¹ * (1 + ‖κ‖) ^ ((k : ℝ) * α)
          ≤ ((c * ‖κ‖ ^ α) ^ k / (k.factorial : ℝ))⁻¹ * (1 + ‖κ‖) ^ ((k : ℝ) * α) :=
            mul_le_mul_of_nonneg_right hinv_le (Real.rpow_nonneg h1_pos.le _)
        _ = ((k.factorial : ℝ) / (c ^ k * (‖κ‖ ^ α) ^ k)) * (1 + ‖κ‖) ^ ((k : ℝ) * α) := by
            rw [inv_div, mul_pow]
        _ = ((k.factorial : ℝ) / c ^ k) * ((1 + ‖κ‖) ^ ((k : ℝ) * α) / ‖κ‖ ^ ((k : ℝ) * α)) := by
            rw [hpow_k]; ring
        _ ≤ ((k.factorial : ℝ) / c ^ k) * (2 : ℝ) ^ ((k : ℝ) * α) := by
            gcongr
    rw [hexp_inv]
    calc (Real.exp (c * ‖κ‖ ^ α))⁻¹ * (1 + ‖κ‖) ^ ((k : ℝ) * α)
        ≤ ((k.factorial : ℝ) / c ^ k) * (2 : ℝ) ^ ((k : ℝ) * α) := hcalc
      _ ≤ C₀ := by
          dsimp only [C₀]
          nlinarith [Real.rpow_pos_of_pos zero_lt_two ((k : ℝ) * α)]

private lemma integrable_levyStableChar {n : ℕ} {α t : ℝ} (hα : 0 < α) (ht : 0 < t) :
    Integrable (levyStableChar (n := n) α t) := by
  have hc : 0 < (2 * Real.pi) ^ α * t := by positivity
  have hmeas : AEStronglyMeasurable (levyStableChar (n := n) α t) volume := by
    have hcont : Continuous (levyStableChar (n := n) α t) := by
      unfold levyStableChar; fun_prop
    exact hcont.aestronglyMeasurable
  refine (integrable_exp_neg_rpow_mul (n := n) hα hc).mono' hmeas (Eventually.of_forall fun κ ↦ ?_)
  have heq : -((2 * Real.pi * ‖κ‖) ^ α * t) = -((2 * Real.pi) ^ α * t) * ‖κ‖ ^ α := by
    rw [Real.mul_rpow (by positivity) (norm_nonneg κ)]
    ring
  rw [levyStableChar_def, ← Complex.ofReal_neg, ← Complex.ofReal_exp, Complex.norm_real,
    Real.norm_of_nonneg (Real.exp_pos _).le, heq]

private lemma integrable_rpow_mul_levyStableChar {n : ℕ} {α t : ℝ} (hα : 0 < α) (ht : 0 < t) :
    Integrable (fun κ : EuclideanSpace ℝ (Fin n) ↦
      -(((2 * Real.pi * ‖κ‖) ^ α : ℝ) : ℂ) * levyStableChar α t κ) := by
  have hc : 0 < (2 * Real.pi) ^ α * (t / 2) := by positivity
  have hmeas : AEStronglyMeasurable (fun κ : EuclideanSpace ℝ (Fin n) ↦
      -(((2 * Real.pi * ‖κ‖) ^ α : ℝ) : ℂ) * levyStableChar α t κ) volume := by
    have hcont : Continuous fun κ : EuclideanSpace ℝ (Fin n) ↦
        -(((2 * Real.pi * ‖κ‖) ^ α : ℝ) : ℂ) * levyStableChar α t κ := by
      unfold levyStableChar; fun_prop
    exact hcont.aestronglyMeasurable
  refine ((integrable_exp_neg_rpow_mul (n := n) hα hc).const_mul (2 / t)).mono' hmeas
    (Eventually.of_forall fun κ ↦ ?_)
  rw [norm_mul, norm_neg, Complex.norm_real,
    Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _), levyStableChar_def,
    ← Complex.ofReal_neg, ← Complex.ofReal_exp, Complex.norm_real,
    Real.norm_of_nonneg (Real.exp_pos _).le]
  set u : ℝ := (2 * Real.pi * ‖κ‖) ^ α * (t / 2)
  have hu : 0 ≤ u := by positivity
  have hexp_u : 1 + u ≤ Real.exp u := by linarith [Real.add_one_le_exp u]
  have hexp_inv : Real.exp (-(u * 2)) = (Real.exp u)⁻¹ ^ 2 := by
    rw [← Real.exp_neg, ← Real.exp_nat_mul]
    congr 1
    ring
  have hrew1 : -((2 * Real.pi * ‖κ‖) ^ α * t) = -(u * 2) := by dsimp only [u]; ring
  have hrew2 : -((2 * Real.pi) ^ α * (t / 2)) * ‖κ‖ ^ α = -u := by
    dsimp only [u]
    rw [Real.mul_rpow (by positivity) (norm_nonneg κ)]
    ring
  rw [hrew1, hrew2, hexp_inv, Real.exp_neg u]
  have hbound : (2 * Real.pi * ‖κ‖) ^ α * ((Real.exp u)⁻¹ ^ 2) ≤ (2 / t) * (Real.exp u)⁻¹ := by
    have hu_le : (2 * Real.pi * ‖κ‖) ^ α = (2 / t) * u := by
      dsimp only [u]; field_simp [ht.ne']
    rw [hu_le, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    calc u * (Real.exp u)⁻¹ ^ 2 ≤ Real.exp u * ((Real.exp u)⁻¹ * (Real.exp u)⁻¹) := by
          rw [sq]
          exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = (Real.exp u * (Real.exp u)⁻¹) * (Real.exp u)⁻¹ := by ring
      _ = (Real.exp u)⁻¹ := by rw [mul_inv_cancel₀ (Real.exp_pos u).ne', one_mul]
  exact hbound

/-- Radial `\alpha`-stable Lévy fundamental solution `P_\alpha(x; t)` of the space-fractional
diffusion equation `\partial_t P = \mathcal{L}_\alpha P` (`\eqref{eq:SFDE}`), defined by Fourier
inversion of `e^{-(2\pi\|\kappa\|)^\alpha t}`:
`P_\alpha(x; t) = \int_{\mathbb{R}^n} e^{2\pi i \kappa \cdot x} e^{-(2\pi\|\kappa\|)^\alpha t}
  \, d\kappa`. -/
@[expose]
noncomputable def levyStableFundamental {n : ℕ} (α t : ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℂ :=
  𝓕⁻ (levyStableChar α t) x

/-- Definitional unfolding of `levyStableFundamental`. -/
theorem levyStableFundamental_def {n : ℕ} (α t : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    levyStableFundamental α t x = 𝓕⁻ (levyStableChar α t) x := rfl

/-- Unit-time radial profile `\mathcal{P}_\alpha(r) = P_\alpha(r e_1; 1)` of the `\alpha`-stable
Lévy fundamental solution (`0 < n`). -/
@[expose]
noncomputable def levyStableProfile {n : ℕ} (hn : 0 < n) (α r : ℝ) : ℂ :=
  levyStableFundamental α 1 (r • radialUnitVec n hn)

/-- Definitional unfolding of `levyStableProfile`. -/
theorem levyStableProfile_def {n : ℕ} (hn : 0 < n) (α r : ℝ) :
    levyStableProfile hn α r = levyStableFundamental α 1 (r • radialUnitVec n hn) := rfl

private lemma isRadial_levyStableChar {n : ℕ} (α t : ℝ) :
    IsRadial (levyStableChar (n := n) α t) := by
  rw [isRadial_def]
  intro x y hxy
  simp only [levyStableChar_def, hxy]

private lemma levyStableFundamental_eq_fourier {n : ℕ} (α t : ℝ) :
    levyStableFundamental (n := n) α t = 𝓕 (levyStableChar (n := n) α t) := by
  funext x
  rw [levyStableFundamental, Real.fourierInv_eq_fourier_comp_neg]
  have heq : (fun κ : EuclideanSpace ℝ (Fin n) ↦ levyStableChar α t (-κ)) =
      levyStableChar α t := funext fun κ ↦ by simp [levyStableChar_def]
  rw [heq]

/-- Radial symmetry of `P_\alpha(\cdot; t)` on `EuclideanSpace ℝ (Fin n)`. -/
theorem isRadial_levyStableFundamental {n : ℕ} (α t : ℝ) :
    IsRadial (levyStableFundamental (n := n) α t) := by
  rw [levyStableFundamental_eq_fourier]
  exact (isRadial_levyStableChar α t).fourier

/-- **Self-similar scaling law**: for `0 < \alpha`, `0 < t`, and `x \in \mathbb{R}^n`,
`P_\alpha(x; t) = t^{-n/\alpha} P_\alpha(t^{-1/\alpha} x; 1) =
  t^{-n/\alpha} \mathcal{P}_\alpha(\|x\| t^{-1/\alpha})`. -/
theorem levyStableFundamental_scaling {n : ℕ} (hn : 0 < n) {α t : ℝ} (hα : 0 < α) (ht : 0 < t)
    (x : EuclideanSpace ℝ (Fin n)) :
    levyStableFundamental α t x =
      ((t ^ (-(n : ℝ) / α) : ℝ) : ℂ) * levyStableProfile hn α (‖x‖ * t ^ (-(1 : ℝ) / α)) := by
  have ht_pos : 0 < t ^ (-(1 : ℝ) / α) := Real.rpow_pos_of_pos ht _
  let c : ℝ := t ^ (-(1 : ℝ) / α)
  have hrad : levyStableFundamental α 1 (c • x) =
      levyStableProfile hn α (‖x‖ * t ^ (-(1 : ℝ) / α)) := by
    rw [levyStableProfile]
    have hrad1 := isRadial_levyStableFundamental (n := n) α 1
    rw [isRadial_def] at hrad1
    apply hrad1
    rw [norm_smul, norm_smul, Real.norm_of_nonneg ht_pos.le,
      Real.norm_of_nonneg (mul_nonneg (norm_nonneg x) ht_pos.le),
      norm_radialUnitVec hn, mul_one, mul_comm]
  rw [← hrad, levyStableFundamental, levyStableFundamental, Real.fourierInv_eq, Real.fourierInv_eq]
  have hscale := Measure.integral_comp_smul_of_nonneg (E := EuclideanSpace ℝ (Fin n)) (F := ℂ)
    (μ := volume) (fun κ : EuclideanSpace ℝ (Fin n) ↦ 𝐞 (⟪κ, x⟫) • levyStableChar α t κ)
    c (hR := ht_pos.le)
  rw [finrank_euclideanSpace_fin] at hscale
  have hinv_cancel : (c ^ n) • ∫ κ : EuclideanSpace ℝ (Fin n),
        𝐞 (⟪c • κ, x⟫) • levyStableChar α t (c • κ) =
      ∫ κ : EuclideanSpace ℝ (Fin n), 𝐞 (⟪κ, x⟫) • levyStableChar α t κ := by
    rw [hscale, smul_smul, mul_inv_cancel₀ (pow_ne_zero n ht_pos.ne'), one_smul]
  have hc_pow : (c ^ n : ℝ) = t ^ (-(n : ℝ) / α) := by
    dsimp only [c]
    rw [← Real.rpow_natCast (t ^ (-(1 : ℝ) / α)) n, ← Real.rpow_mul ht.le]
    congr 1
    ring
  have hrew_lhs : (∫ κ : EuclideanSpace ℝ (Fin n), 𝐞 (⟪κ, x⟫) • levyStableChar α t κ) =
      ((t ^ (-(n : ℝ) / α) : ℝ) : ℂ) *
        ∫ κ : EuclideanSpace ℝ (Fin n), 𝐞 (⟪c • κ, x⟫) • levyStableChar α t (c • κ) := by
    rw [← hinv_cancel, hc_pow, Complex.real_smul]
  rw [hrew_lhs, ← integral_const_mul ((t ^ (-(n : ℝ) / α) : ℝ) : ℂ),
    ← integral_const_mul ((t ^ (-(n : ℝ) / α) : ℝ) : ℂ)]
  refine congrArg (fun f : EuclideanSpace ℝ (Fin n) → ℂ ↦ ∫ κ, f κ) (funext fun κ ↦ ?_)
  simp only [levyStableChar_def, norm_smul, Real.norm_of_nonneg (show 0 ≤ c from ht_pos.le),
    inner_smul_left, RCLike.conj_to_real]
  have hmul_inner : c * ⟪κ, x⟫ = ⟪κ, c • x⟫ := by
    rw [inner_smul_right]
  have hc_α : (2 * Real.pi * (c * ‖κ‖)) ^ α * t = (2 * Real.pi * ‖κ‖) ^ α * 1 := by
    dsimp only [c]
    rw [show 2 * Real.pi * (t ^ (-(1 : ℝ) / α) * ‖κ‖) =
        t ^ (-(1 : ℝ) / α) * (2 * Real.pi * ‖κ‖) by ring,
      Real.mul_rpow ht_pos.le (by positivity), ← Real.rpow_mul ht.le,
      show -(1 : ℝ) / α * α = -1 by field_simp [hα.ne'], Real.rpow_neg_one, mul_one]
    calc t⁻¹ * (2 * Real.pi * ‖κ‖) ^ α * t = (t⁻¹ * t) * (2 * Real.pi * ‖κ‖) ^ α := by ring
      _ = (2 * Real.pi * ‖κ‖) ^ α := by rw [inv_mul_cancel₀ ht.ne', one_mul]
  rw [hmul_inner, hc_α]

/-- **Exact characteristic function (`\eqref{eq:FP}` / `(4.7)`)**: whenever `P_\alpha(\cdot; t)`
is integrable on `\mathbb{R}^n` (in particular for every `\alpha \in (0, 2)`),
`\mathcal{F}'(P_\alpha(\cdot; t))(\kappa) = e^{-(2\pi\|\kappa\|)^\alpha t}`. -/
theorem paperFourierPrime_levyStableFundamental {n : ℕ} {α t : ℝ} (hα : 0 < α) (ht : 0 < t)
    (hintP : Integrable (levyStableFundamental (n := n) α t))
    (κ : EuclideanSpace ℝ (Fin n)) :
    paperFourierPrime (levyStableFundamental α t) κ = levyStableChar α t κ := by
  have hint : Integrable (levyStableChar (n := n) α t) := integrable_levyStableChar hα ht
  have hcont : Continuous (levyStableChar (n := n) α t) := by
    unfold levyStableChar; fun_prop
  have hint_fourier : Integrable (𝓕 (levyStableChar (n := n) α t)) := by
    rwa [← levyStableFundamental_eq_fourier]
  rw [paperFourierPrime_eq_fourier_of_isRadial (isRadial_levyStableFundamental α t)]
  change 𝓕 (𝓕⁻ (levyStableChar (n := n) α t)) κ = levyStableChar α t κ
  exact congrFun (hcont.fourier_fourierInv_eq hint hint_fourier) κ

/-- **Total probability mass normalization**: `\int_{\mathbb{R}^n} P_\alpha(x; t)\,dx = 1`. -/
theorem integral_levyStableFundamental_eq_one {n : ℕ} {α t : ℝ} (hα : 0 < α) (ht : 0 < t)
    (hintP : Integrable (levyStableFundamental (n := n) α t)) :
    ∫ x : EuclideanSpace ℝ (Fin n), levyStableFundamental α t x = 1 := by
  have h0 := paperFourierPrime_levyStableFundamental hα ht hintP 0
  rw [paperFourierPrime_apply, paperFourier_apply] at h0
  simp only [smul_zero, inner_zero_left, zero_mul, neg_zero, Complex.exp_zero, one_mul,
    levyStableChar_def, norm_zero, mul_zero, Real.zero_rpow hα.ne', Complex.ofReal_zero] at h0
  exact h0

/-- **Pointwise space-fractional diffusion equation (`\eqref{eq:SFDE}`)**: for `0 < \alpha < 2`,
`0 < t`, and `x \in \mathbb{R}^n`, `P_\alpha(x; t)` is differentiable in `t` with
`\frac{\partial P_\alpha}{\partial t}(x; t) = \mathcal{F}'^{-1}\!\left(-(2\pi\|\kappa\|)^\alpha
  \mathcal{F}' P_\alpha(\kappa; t)\right)(x) = \mathcal{L}_\alpha P_\alpha(x; t)`. -/
theorem hasDerivAt_levyStableFundamental_eq_fractionalLaplacian {n : ℕ} {α t₀ : ℝ}
    (hα : 0 < α) (ht₀ : 0 < t₀) (x : EuclideanSpace ℝ (Fin n)) :
    HasDerivAt (fun t : ℝ ↦ levyStableFundamental α t x)
      (𝓕⁻ (fun κ : EuclideanSpace ℝ (Fin n) ↦
        -(((2 * Real.pi * ‖κ‖) ^ α : ℝ) : ℂ) * levyStableChar α t₀ κ) x) t₀ := by
  let F : ℝ → EuclideanSpace ℝ (Fin n) → ℂ := fun t κ ↦
    𝐞 (⟪κ, x⟫) • levyStableChar α t κ
  let F' : ℝ → EuclideanSpace ℝ (Fin n) → ℂ := fun t κ ↦
    𝐞 (⟪κ, x⟫) • (-(((2 * Real.pi * ‖κ‖) ^ α : ℝ) : ℂ) * levyStableChar α t κ)
  let bound : EuclideanSpace ℝ (Fin n) → ℝ := fun κ ↦
    ‖-(((2 * Real.pi * ‖κ‖) ^ α : ℝ) : ℂ) * levyStableChar α (t₀ / 2) κ‖
  have ht_half : 0 < t₀ / 2 := half_pos ht₀
  have hF_meas : ∀ᶠ t in 𝓝 t₀, AEStronglyMeasurable (F t) volume := by
    refine Eventually.of_forall fun t ↦ ?_
    have hcont : Continuous (F t) := by
      dsimp only [F, levyStableChar]
      have hc1 : Continuous fun κ : EuclideanSpace ℝ (Fin n) ↦
          Complex.exp (2 * Real.pi * Complex.I * (⟪κ, x⟫ : ℂ)) := by fun_prop
      have hc2 : Continuous fun κ : EuclideanSpace ℝ (Fin n) ↦
          Complex.exp (-(((2 * Real.pi * ‖κ‖) ^ α * t : ℝ) : ℂ)) := by fun_prop
      exact (hc1.mul hc2).congr fun κ ↦ by
        simp only [Pi.mul_apply, Circle.smul_def, Real.fourierChar_apply, Complex.ofReal_mul,
          Complex.ofReal_ofNat, smul_eq_mul]
        congr 2
        ring
    exact hcont.aestronglyMeasurable
  have hF_int : Integrable (F t₀) volume := by
    refine (integrable_levyStableChar (n := n) hα ht₀).norm.mono'
      (hF_meas.self_of_nhds) (Eventually.of_forall fun κ ↦ ?_)
    simp [F, Circle.norm_smul]
  have hF'_meas : AEStronglyMeasurable (F' t₀) volume := by
    have hcont : Continuous (F' t₀) := by
      dsimp only [F', levyStableChar]
      have hc1 : Continuous fun κ : EuclideanSpace ℝ (Fin n) ↦
          Complex.exp (2 * Real.pi * Complex.I * (⟪κ, x⟫ : ℂ)) := by fun_prop
      have hc2 : Continuous fun κ : EuclideanSpace ℝ (Fin n) ↦
          -(((2 * Real.pi * ‖κ‖) ^ α : ℝ) : ℂ) *
            Complex.exp (-(((2 * Real.pi * ‖κ‖) ^ α * t₀ : ℝ) : ℂ)) := by fun_prop
      exact (hc1.mul hc2).congr fun κ ↦ by
        simp only [Pi.mul_apply, Circle.smul_def, Real.fourierChar_apply, Complex.ofReal_mul,
          Complex.ofReal_ofNat, smul_eq_mul]
        congr 2
        ring
    exact hcont.aestronglyMeasurable
  have hbound_int : Integrable bound volume :=
    (integrable_rpow_mul_levyStableChar (n := n) hα ht_half).norm
  have h_bound : ∀ᵐ κ ∂volume, ∀ t ∈ Metric.ball t₀ (t₀ / 2), ‖F' t κ‖ ≤ bound κ := by
    refine Eventually.of_forall fun κ t ht ↦ ?_
    have ht_gt : t₀ / 2 < t := by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt] at ht
      linarith
    dsimp only [F', bound, levyStableChar]
    simp only [Circle.norm_smul, norm_mul, Complex.norm_exp, Complex.neg_re, Complex.ofReal_re]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    have hrpow_nn : 0 ≤ (2 * Real.pi * ‖κ‖) ^ α := Real.rpow_nonneg (by positivity) α
    exact Real.exp_le_exp.mpr (by nlinarith)
  have h_diff : ∀ᵐ κ ∂volume, ∀ t ∈ Metric.ball t₀ (t₀ / 2), HasDerivAt (F · κ) (F' t κ) t := by
    refine Eventually.of_forall fun κ t _ ↦ ?_
    dsimp only [F, F', levyStableChar]
    have hlin : HasDerivAt (fun s : ℝ ↦ -(((2 * Real.pi * ‖κ‖) ^ α * s : ℝ) : ℂ))
        (-(((2 * Real.pi * ‖κ‖) ^ α : ℝ) : ℂ)) t := by
      have hd1 : HasDerivAt (fun s : ℝ ↦ (2 * Real.pi * ‖κ‖) ^ α * s)
          ((2 * Real.pi * ‖κ‖) ^ α) t := by
        simpa using (hasDerivAt_id t).const_mul ((2 * Real.pi * ‖κ‖) ^ α)
      have hd2 : HasDerivAt (fun s : ℝ ↦ (((2 * Real.pi * ‖κ‖) ^ α * s : ℝ) : ℂ))
          (((2 * Real.pi * ‖κ‖) ^ α : ℝ) : ℂ) t :=
        Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t hd1
      exact hd2.neg
    have hexp := hlin.cexp
    have hsmul := hexp.const_smul (𝐞 (⟪κ, x⟫))
    refine hsmul.congr_deriv ?_
    simp only [Circle.smul_def]
    ring
  have hd_int := hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds t₀ ht_half)
    hF_meas hF_int hF'_meas h_bound hbound_int h_diff
  simpa only [levyStableFundamental, Real.fourierInv_eq, F, F'] using hd_int.2

/-- **Mellin transform of `\mathcal{F}' P_\alpha(\cdot; t)` (`(4.6)`--`(4.7)`)**: for `0 < n`,
`0 < \alpha`, `0 < t`, and `s.re < n`,
`\mathcal{M}(\mathcal{F}' P_\alpha)(n - s) =
  \frac{1}{\alpha (2\pi)^{n - s}} \Gamma\!\left(\frac{n - s}{\alpha}\right)
  t^{-(n - s)/\alpha}`. -/
theorem mellin_levyStableChar_eq {n : ℕ} (hn : 0 < n) {α t : ℝ} (hα : 0 < α) (ht : 0 < t)
    {s : ℂ} (hsn : s.re < (n : ℝ)) :
    mellin (fun r : ℝ ↦ levyStableChar α t (r • radialUnitVec n hn)) ((n : ℂ) - s) =
      ((α : ℂ) * (((2 * Real.pi : ℝ) : ℂ) ^ ((n : ℂ) - s)))⁻¹ *
        Complex.Gamma (((n : ℂ) - s) / (α : ℂ)) *
        ((t : ℂ) ^ (-(((n : ℂ) - s) / (α : ℂ)))) := by
  let c : ℝ := (2 * Real.pi) ^ α * t
  have hc : 0 < c := by positivity
  have hcongr : (∫ r in Ioi (0 : ℝ), (r : ℂ) ^ (((n : ℂ) - s) - 1) •
        levyStableChar α t (r • radialUnitVec n hn)) =
      ∫ r in Ioi (0 : ℝ), (r : ℂ) ^ (((n : ℂ) - s) - 1) *
        Complex.exp (-((c : ℂ) * ((r : ℂ) ^ (α : ℂ)))) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun r (hr : 0 < r) ↦ ?_
    have hnorm : ‖r • radialUnitVec n hn‖ = r := by
      rw [norm_smul, Real.norm_of_nonneg hr.le, norm_radialUnitVec hn, mul_one]
    rw [smul_eq_mul, levyStableChar_def, hnorm]
    congr 2
    dsimp only [c]
    rw [Real.mul_rpow (by positivity) hr.le, ← Complex.ofReal_cpow hr.le α]
    push_cast
    ring
  rw [mellin, hcongr]
  have hp_ne : α⁻¹ ≠ 0 := inv_ne_zero hα.ne'
  rw [← MeasureTheory.integral_comp_rpow_Ioi
    (fun r : ℝ ↦ (r : ℂ) ^ (((n : ℂ) - s) - 1) *
      Complex.exp (-((c : ℂ) * ((r : ℂ) ^ (α : ℂ))))) hp_ne]
  have hsub : (∫ u in Ioi (0 : ℝ), (|α⁻¹| * u ^ (α⁻¹ - 1)) •
        (((u ^ α⁻¹ : ℝ) : ℂ) ^ (((n : ℂ) - s) - 1) *
          Complex.exp (-((c : ℂ) * (((u ^ α⁻¹ : ℝ) : ℂ) ^ (α : ℂ)))))) =
      ((α⁻¹ : ℝ) : ℂ) *
        ∫ u in Ioi (0 : ℝ), (u : ℂ) ^ ((((n : ℂ) - s) / (α : ℂ)) - 1) *
          Complex.exp (-((c : ℂ) * (u : ℂ))) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun u (hu : 0 < u) ↦ ?_
    have hu_rpow : 0 < u ^ α⁻¹ := Real.rpow_pos_of_pos hu _
    have hpow_α : (((u ^ α⁻¹ : ℝ) : ℂ) ^ (α : ℂ)) = (u : ℂ) := by
      rw [← Complex.ofReal_cpow hu_rpow.le α, ← Real.rpow_mul hu.le, inv_mul_cancel₀ hα.ne',
        Real.rpow_one]
    have hpow_s : ((u ^ (α⁻¹ - 1) : ℝ) : ℂ) *
        (((u ^ α⁻¹ : ℝ) : ℂ) ^ (((n : ℂ) - s) - 1)) =
        (u : ℂ) ^ ((((n : ℂ) - s) / (α : ℂ)) - 1) := by
      have hu_ne : (u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hu.ne'
      have him_zero : (Complex.log (u : ℂ) * ((α⁻¹ : ℝ) : ℂ)).im = 0 := by
        simp only [Complex.mul_im, ← Complex.ofReal_log hu.le, Complex.ofReal_re,
          Complex.ofReal_im, mul_zero, zero_mul, add_zero]
      have hlog_exp : Complex.log (Complex.exp (Complex.log (u : ℂ) * ((α⁻¹ : ℝ) : ℂ))) =
          Complex.log (u : ℂ) * ((α⁻¹ : ℝ) : ℂ) :=
        Complex.log_exp (by linarith [him_zero, Real.pi_pos])
          (by linarith [him_zero, Real.pi_pos])
      rw [Complex.ofReal_cpow hu.le (α⁻¹ - 1), Complex.ofReal_cpow hu.le α⁻¹,
        Complex.cpow_def_of_ne_zero hu_ne,
        Complex.cpow_def_of_ne_zero hu_ne,
        Complex.cpow_def_of_ne_zero (Complex.exp_ne_zero _),
        Complex.cpow_def_of_ne_zero hu_ne,
        hlog_exp,
        ← Complex.exp_add]
      congr 1
      have hα_ne : (α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hα.ne'
      push_cast
      field_simp [hα_ne]
      ring
    rw [abs_of_pos (inv_pos.mpr hα), Complex.real_smul, Complex.ofReal_mul, hpow_α]
    calc ((α⁻¹ : ℝ) : ℂ) * ((u ^ (α⁻¹ - 1) : ℝ) : ℂ) *
          (((u ^ α⁻¹ : ℝ) : ℂ) ^ (((n : ℂ) - s) - 1) * Complex.exp (-((c : ℂ) * (u : ℂ))))
        = ((α⁻¹ : ℝ) : ℂ) *
            (((u ^ (α⁻¹ - 1) : ℝ) : ℂ) * (((u ^ α⁻¹ : ℝ) : ℂ) ^ (((n : ℂ) - s) - 1))) *
            Complex.exp (-((c : ℂ) * (u : ℂ))) := by ring
      _ = ((α⁻¹ : ℝ) : ℂ) *
            ((u : ℂ) ^ ((((n : ℂ) - s) / (α : ℂ)) - 1) * Complex.exp (-((c : ℂ) * (u : ℂ)))) := by
          rw [hpow_s]; ring
  have hre_div : 0 < (((n : ℂ) - s) / (α : ℂ)).re := by
    simp only [Complex.div_ofReal_re, Complex.sub_re, Complex.natCast_re]
    exact div_pos (by linarith) hα
  rw [hsub, Complex.integral_cpow_mul_exp_neg_mul_Ioi hre_div hc]
  have hα_ne : (α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hα.ne'
  have h2pi_pos : 0 < 2 * Real.pi := by positivity
  have h2pi_ne : ((2 * Real.pi : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h2pi_pos.ne'
  have ht_ne : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
  have hc_pow : (1 / (c : ℂ)) ^ (((n : ℂ) - s) / (α : ℂ)) =
      (((2 * Real.pi : ℝ) : ℂ) ^ ((n : ℂ) - s))⁻¹ *
        ((t : ℂ) ^ (-(((n : ℂ) - s) / (α : ℂ)))) := by
    have hc_eq : (1 / (c : ℂ)) = (((c⁻¹ : ℝ) : ℂ)) := by rw [Complex.ofReal_inv, one_div]
    rw [hc_eq,
      Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (inv_pos.mpr hc).ne'),
      Complex.cpow_def_of_ne_zero h2pi_ne, Complex.cpow_def_of_ne_zero ht_ne,
      ← Complex.exp_neg, ← Complex.exp_add]
    congr 1
    have hlog_c : Complex.log ((c⁻¹ : ℝ) : ℂ) =
        -((α : ℂ) * Complex.log ((2 * Real.pi : ℝ) : ℂ) + Complex.log (t : ℂ)) := by
      rw [← Complex.ofReal_log (inv_nonneg.mpr hc.le), Real.log_inv,
        ← Complex.ofReal_log h2pi_pos.le, ← Complex.ofReal_log ht.le]
      dsimp only [c]
      rw [Real.log_mul (by positivity) ht.ne', Real.log_rpow h2pi_pos]
      push_cast
      ring
    rw [hlog_c]
    field_simp [hα_ne]
    ring
  rw [hc_pow, Complex.ofReal_inv]
  ring

/-- **Mellin-space evolution equation `(4.5)`--`(4.6)`**: for `0 < n`, `0 < \alpha`, `0 < t₀`, and
`s.re < n`, the Mellin transform `\mathcal{M}(\mathcal{F}' P_\alpha)(n - s; t)` satisfies
`\frac{\partial}{\partial t}\mathcal{M}(\mathcal{F}' P_\alpha)(n - s; t_0)
  = -(2\pi)^\alpha \mathcal{M}(\mathcal{F}' P_\alpha)(n - (s - \alpha); t_0)`. -/
theorem hasDerivAt_mellin_levyStableChar {n : ℕ} (hn : 0 < n) {α t₀ : ℝ} (hα : 0 < α)
    (ht₀ : 0 < t₀) {s : ℂ} (hsn : s.re < (n : ℝ)) :
    HasDerivAt
      (fun t : ℝ ↦ mellin (fun r : ℝ ↦ levyStableChar α t (r • radialUnitVec n hn)) ((n : ℂ) - s))
      (-(((2 * Real.pi : ℝ) : ℂ) ^ (α : ℂ)) *
        mellin (fun r : ℝ ↦ levyStableChar α t₀ (r • radialUnitVec n hn))
          ((n : ℂ) - (s - (α : ℂ)))) t₀ := by
  let C : ℂ := ((α : ℂ) * (((2 * Real.pi : ℝ) : ℂ) ^ ((n : ℂ) - s)))⁻¹ *
    Complex.Gamma (((n : ℂ) - s) / (α : ℂ))
  let w : ℂ := -(((n : ℂ) - s) / (α : ℂ))
  have hw_ne : w ≠ 0 := by
    intro h0
    have hre := congrArg Complex.re h0
    simp only [w, Complex.neg_re, Complex.zero_re] at hre
    have hpos : 0 < (((n : ℂ) - s) / (α : ℂ)).re := by
      rw [Complex.div_ofReal_re]
      simp only [Complex.sub_re, Complex.natCast_re]
      exact div_pos (by linarith) hα
    linarith
  have hd_pow : HasDerivAt (fun t : ℝ ↦ (t : ℂ) ^ w) (w * (t₀ : ℂ) ^ (w - 1)) t₀ :=
    hasDerivAt_ofReal_cpow_const ht₀.ne' hw_ne
  have hev : (fun t : ℝ ↦
        mellin (fun r : ℝ ↦ levyStableChar α t (r • radialUnitVec n hn)) ((n : ℂ) - s)) =ᶠ[𝓝 t₀]
      fun t : ℝ ↦ C * (t : ℂ) ^ w := by
    filter_upwards [Ioi_mem_nhds ht₀] with t (ht : 0 < t)
    exact mellin_levyStableChar_eq hn hα ht hsn
  refine ((hd_pow.const_mul C).congr_of_eventuallyEq hev).congr_deriv ?_
  have hsn_α : (s - (α : ℂ)).re < (n : ℝ) := by simp; linarith
  rw [mellin_levyStableChar_eq hn hα ht₀ hsn_α]
  have hα_ne : (α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hα.ne'
  have h2pi_ne : ((2 * Real.pi : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (by positivity)
  have harg_shift : ((n : ℂ) - (s - (α : ℂ))) / (α : ℂ) = ((n : ℂ) - s) / (α : ℂ) + 1 := by
    field_simp [hα_ne]
    ring
  have hG_shift : Complex.Gamma (((n : ℂ) - (s - (α : ℂ))) / (α : ℂ)) =
      (((n : ℂ) - s) / (α : ℂ)) * Complex.Gamma (((n : ℂ) - s) / (α : ℂ)) := by
    rw [harg_shift, Complex.Gamma_add_one (((n : ℂ) - s) / (α : ℂ)) (neg_ne_zero.mp hw_ne)]
  have h2pi_shift : ((2 * Real.pi : ℝ) : ℂ) ^ ((n : ℂ) - (s - (α : ℂ))) =
      ((2 * Real.pi : ℝ) : ℂ) ^ ((n : ℂ) - s) * ((2 * Real.pi : ℝ) : ℂ) ^ (α : ℂ) := by
    rw [← Complex.cpow_add _ _ h2pi_ne]
    congr 1
    ring
  have ht_shift : (t₀ : ℂ) ^ (-(((n : ℂ) - (s - (α : ℂ))) / (α : ℂ))) =
      (t₀ : ℂ) ^ (w - 1) := by
    congr 1
    dsimp only [w]
    field_simp [hα_ne]
    ring
  rw [hG_shift, h2pi_shift, ht_shift]
  dsimp only [C, w]
  have h2pi_pow_ne : ((2 * Real.pi : ℝ) : ℂ) ^ ((n : ℂ) - s) ≠ 0 :=
    Complex.cpow_ne_zero_iff.mpr (Or.inl h2pi_ne)
  have h2pi_α_ne : ((2 * Real.pi : ℝ) : ℂ) ^ (α : ℂ) ≠ 0 :=
    Complex.cpow_ne_zero_iff.mpr (Or.inl h2pi_ne)
  rw [mul_inv, mul_inv]
  field_simp [hα_ne, h2pi_pow_ne, h2pi_α_ne]

/-- **One-dimensional specialization (`n = 1`)**: for `0 < \alpha`, `0 < t`, and `x \in \mathbb{R}`,
`P_\alpha(x; t) = t^{-1/\alpha} \mathcal{P}_\alpha(|x| t^{-1/\alpha})`. -/
theorem levyStableFundamental_one_dim_scaling {α t : ℝ} (hα : 0 < α) (ht : 0 < t) (x : ℝ) :
    levyStableFundamental α t (EuclideanSpace.single (0 : Fin 1) x) =
      ((t ^ (-(1 : ℝ) / α) : ℝ) : ℂ) *
        levyStableProfile (by decide : 0 < 1) α (|x| * t ^ (-(1 : ℝ) / α)) := by
  have h := levyStableFundamental_scaling (by decide : 0 < 1) hα ht
    (EuclideanSpace.single (0 : Fin 1) x)
  have hnorm : ‖EuclideanSpace.single (0 : Fin 1) x‖ = |x| := by
    simp [Real.norm_eq_abs]
  rwa [Nat.cast_one, hnorm] at h

private lemma fourierChar_smul_eq (t : ℝ) (z : ℂ) :
    𝐞 t • z = Complex.exp (2 * Real.pi * Complex.I * (t : ℂ)) * z := by
  rw [Circle.smul_def, Real.fourierChar_apply, Complex.ofReal_mul, Complex.ofReal_mul,
    Complex.ofReal_ofNat]
  ring_nf

private noncomputable def cauchySubordDensity (t s : ℝ) : ℝ :=
  t / (2 * Real.sqrt Real.pi) * s ^ (-(3 : ℝ) / 2) * Real.exp (-(t ^ 2 / 4) / s)

private lemma cauchySubordDensity_nonneg {t s : ℝ} (ht : 0 < t) (hs : 0 < s) :
    0 ≤ cauchySubordDensity t s := by
  dsimp only [cauchySubordDensity]
  positivity

private lemma integrableOn_cauchySubordDensity {t : ℝ} (ht : 0 < t) :
    IntegrableOn (cauchySubordDensity t) (Ioi 0) := by
  have h1 := (TauCeti.integrableOn_rpow_mul_exp_neg_div_Ioi
    (by norm_num : (0 : ℝ) < 1 / 2) (by positivity : 0 < t ^ 2 / 4)).const_mul
    (t / (2 * Real.sqrt Real.pi))
  refine IntegrableOn.congr_fun h1 (fun s _ ↦ ?_) measurableSet_Ioi
  dsimp only [cauchySubordDensity]
  have hexp : -((1 : ℝ) / 2 + 1) = -(3 : ℝ) / 2 := by norm_num
  rw [hexp]
  ring

private lemma integral_cauchySubordDensity_mul_exp {t r : ℝ} (ht : 0 < t) (hr : 0 ≤ r) :
    (∫ s in Ioi (0 : ℝ), cauchySubordDensity t s * Real.exp (-r ^ 2 * s)) =
      Real.exp (-t * r) := by
  rcases eq_or_lt_of_le hr with rfl | hr_pos
  · simp only [neg_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul,
      Real.exp_zero, mul_one]
    have hint := TauCeti.integral_rpow_mul_exp_neg_div_Ioi
      (by norm_num : (0 : ℝ) < 1 / 2) (by positivity : 0 < t ^ 2 / 4)
    have hrew : (∫ s in Ioi (0 : ℝ), cauchySubordDensity t s) =
        (t / (2 * Real.sqrt Real.pi)) *
          ∫ s in Ioi (0 : ℝ), s ^ (-((1 : ℝ) / 2 + 1)) * Real.exp (-((t ^ 2 / 4) / s)) := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ ?_
      dsimp only [cauchySubordDensity]
      have hexp : -((1 : ℝ) / 2 + 1) = -(3 : ℝ) / 2 := by norm_num
      rw [hexp]
      ring
    rw [hrew, hint]
    have hG : Real.Gamma ((1 : ℝ) / 2) = Real.sqrt Real.pi := by
      simpa [one_div] using Real.Gamma_one_half_eq
    have hpow : (1 / (t ^ 2 / 4)) ^ ((1 : ℝ) / 2) = 2 / t := by
      have hdiv : 1 / (t ^ 2 / 4) = (2 / t) ^ (2 : ℝ) := by
        rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        field_simp [ht.ne']
        norm_num
      rw [hdiv, ← Real.rpow_mul (by positivity)]
      norm_num
    rw [hG, hpow]
    have hpi_ne : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
    field_simp [ht.ne', hpi_ne]
    simp
  · let c : ℝ := t / (2 * r)
    have hc : 0 < c := by positivity
    have hsym : (∫ s in Ioi (0 : ℝ), cauchySubordDensity t s * Real.exp (-r ^ 2 * s)) =
        ∫ s in Ioi (0 : ℝ),
          (r / Real.sqrt Real.pi * s ^ (-(1 : ℝ) / 2)) *
            Real.exp (-(t ^ 2 / 4) / s - r ^ 2 * s) := by
      have hsub := MeasureTheory.integral_comp_rpow_Ioi
        (fun s : ℝ ↦ (r / Real.sqrt Real.pi * s ^ (-(1 : ℝ) / 2)) *
          Real.exp (-(t ^ 2 / 4) / s - r ^ 2 * s))
        (by norm_num : (-1 : ℝ) ≠ 0)
      have hscale := MeasureTheory.integral_comp_mul_left_Ioi
        (fun s : ℝ ↦ (r / Real.sqrt Real.pi * s⁻¹ ^ (-(1 : ℝ) / 2)) *
          Real.exp (-(t ^ 2 / 4) / s⁻¹ - r ^ 2 * s⁻¹) * |(-1 : ℝ)| * s ^ ((-1 : ℝ) - 1))
        (0 : ℝ) (by positivity : 0 < c⁻¹ ^ 2)
      rw [mul_zero] at hscale
      have hcomb : (∫ s in Ioi (0 : ℝ), cauchySubordDensity t s * Real.exp (-r ^ 2 * s)) =
          ∫ s in Ioi (0 : ℝ),
            (r / Real.sqrt Real.pi * (c⁻¹ ^ 2 * s)⁻¹ ^ (-(1 : ℝ) / 2)) *
              Real.exp (-(t ^ 2 / 4) / (c⁻¹ ^ 2 * s)⁻¹ - r ^ 2 * (c⁻¹ ^ 2 * s)⁻¹) *
                |(-1 : ℝ)| * (c⁻¹ ^ 2 * s) ^ ((-1 : ℝ) - 1) * c⁻¹ ^ 2 := by
        refine setIntegral_congr_fun measurableSet_Ioi fun s (hs : 0 < s) ↦ ?_
        dsimp only [cauchySubordDensity, c]
        have h1 : |(-1 : ℝ)| = 1 := by norm_num
        have h2 : ((-1 : ℝ) - 1) = -2 := by norm_num
        have hinv_cs : ((t / (2 * r))⁻¹ ^ 2 * s)⁻¹ = (t / (2 * r)) ^ 2 * s⁻¹ := by
          field_simp [ht.ne', hr_pos.ne', hs.ne']
        have hexp_arg : -(t ^ 2 / 4) / ((t / (2 * r))⁻¹ ^ 2 * s)⁻¹ -
            r ^ 2 * ((t / (2 * r))⁻¹ ^ 2 * s)⁻¹ = -(t ^ 2 / 4) / s - r ^ 2 * s := by
          rw [hinv_cs]
          field_simp [ht.ne', hr_pos.ne', hs.ne']
          ring
        have hpow_s : (((t / (2 * r))⁻¹ ^ 2 * s)⁻¹) ^ (-(1 : ℝ) / 2) *
            ((t / (2 * r))⁻¹ ^ 2 * s) ^ (-2 : ℝ) =
            (t / (2 * r)) ^ (3 : ℝ) * s ^ (-(3 : ℝ) / 2) := by
          have hterm1 : (((t / (2 * r))⁻¹ ^ 2 * s)⁻¹) ^ (-(1 : ℝ) / 2) =
              (t / (2 * r)) ^ (-(1 : ℝ)) * s ^ (1 / 2 : ℝ) := by
            rw [hinv_cs, Real.mul_rpow (by positivity) (inv_nonneg.mpr hs.le),
              Real.inv_rpow hs.le, show -(1 : ℝ) / 2 = -(1 / 2 : ℝ) by norm_num,
              Real.rpow_neg hs.le, inv_inv,
              ← Real.rpow_natCast (t / (2 * r)) 2,
              ← Real.rpow_mul (by positivity : 0 ≤ t / (2 * r))]
            congr 2; norm_num
          have hterm2 : ((t / (2 * r))⁻¹ ^ 2 * s) ^ (-2 : ℝ) =
              (t / (2 * r)) ^ (4 : ℝ) * s ^ (-2 : ℝ) := by
            rw [Real.mul_rpow (by positivity) hs.le, inv_pow,
              Real.inv_rpow (sq_nonneg (t / (2 * r))),
              ← Real.rpow_natCast (t / (2 * r)) 2,
              show (-2 : ℝ) = -((2 : ℝ)) by norm_num,
              Real.rpow_neg (by positivity),
              ← Real.rpow_mul (by positivity : 0 ≤ t / (2 * r))]
            congr 2; norm_num
          have hs_comb : s ^ (1 / 2 : ℝ) * s ^ (-2 : ℝ) = s ^ (-(3 : ℝ) / 2) := by
            rw [← Real.rpow_add hs]
            congr 1; norm_num
          have hc_comb : (t / (2 * r)) ^ (-(1 : ℝ)) * (t / (2 * r)) ^ (4 : ℝ) =
              (t / (2 * r)) ^ (3 : ℝ) := by
            rw [← Real.rpow_add (by positivity)]
            congr 1; norm_num
          rw [hterm1, hterm2]
          calc ((t / (2 * r)) ^ (-(1 : ℝ)) * s ^ (1 / 2 : ℝ)) *
                  ((t / (2 * r)) ^ (4 : ℝ) * s ^ (-2 : ℝ))
              = ((t / (2 * r)) ^ (-(1 : ℝ)) * (t / (2 * r)) ^ (4 : ℝ)) *
                  (s ^ (1 / 2 : ℝ) * s ^ (-2 : ℝ)) := by ring
            _ = (t / (2 * r)) ^ (3 : ℝ) * s ^ (-(3 : ℝ) / 2) := by rw [hc_comb, hs_comb]
        have hc3 : (t / (2 * r)) ^ (3 : ℝ) = (t / (2 * r)) ^ (3 : ℕ) :=
          Real.rpow_natCast (t / (2 * r)) 3
        rw [h1, h2, hexp_arg, mul_assoc (t / (2 * Real.sqrt Real.pi) * s ^ (-(3 : ℝ) / 2)),
          ← Real.exp_add]
        have hpi_ne : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
        calc t / (2 * Real.sqrt Real.pi) * s ^ (-(3 : ℝ) / 2) *
                Real.exp (-(t ^ 2 / 4) / s + -r ^ 2 * s)
            = r / Real.sqrt Real.pi * ((t / (2 * r)) ^ (3 : ℝ) * s ^ (-(3 : ℝ) / 2)) *
                Real.exp (-(t ^ 2 / 4) / s - r ^ 2 * s) * 1 * (t / (2 * r))⁻¹ ^ 2 := by
              rw [hc3]
              have : -(t ^ 2 / 4) / s + -r ^ 2 * s = -(t ^ 2 / 4) / s - r ^ 2 * s := by ring
              rw [this]
              field_simp [ht.ne', hr_pos.ne', hpi_ne]
          _ = r / Real.sqrt Real.pi * (((t / (2 * r))⁻¹ ^ 2 * s)⁻¹) ^ (-(1 : ℝ) / 2) *
                Real.exp (-(t ^ 2 / 4) / s - r ^ 2 * s) * 1 *
                ((t / (2 * r))⁻¹ ^ 2 * s) ^ (-2 : ℝ) * (t / (2 * r))⁻¹ ^ 2 := by
              rw [← hpow_s]
              ring
      rw [hcomb]
      have h1_abs : |(-1 : ℝ)| = 1 := by norm_num
      have hscale' := hscale
      simp only [smul_eq_mul, abs_neg, abs_one] at hscale'
      have hmove : (∫ s in Ioi (0 : ℝ),
            (r / Real.sqrt Real.pi * (c⁻¹ ^ 2 * s)⁻¹ ^ (-(1 : ℝ) / 2)) *
              Real.exp (-(t ^ 2 / 4) / (c⁻¹ ^ 2 * s)⁻¹ - r ^ 2 * (c⁻¹ ^ 2 * s)⁻¹) * 1 *
              (c⁻¹ ^ 2 * s) ^ ((-1 : ℝ) - 1) * c⁻¹ ^ 2) =
          c⁻¹ ^ 2 * ∫ s in Ioi (0 : ℝ),
            (r / Real.sqrt Real.pi * (c⁻¹ ^ 2 * s)⁻¹ ^ (-(1 : ℝ) / 2)) *
              Real.exp (-(t ^ 2 / 4) / (c⁻¹ ^ 2 * s)⁻¹ - r ^ 2 * (c⁻¹ ^ 2 * s)⁻¹) * 1 *
              (c⁻¹ ^ 2 * s) ^ ((-1 : ℝ) - 1) := by
        rw [← integral_const_mul]
        refine setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ by ring
      rw [h1_abs, hmove, hscale']
      have hc2_ne : c⁻¹ ^ 2 ≠ 0 := (sq_pos_of_pos (inv_pos.mpr hc)).ne'
      have hsub' : (∫ s in Ioi (0 : ℝ),
            r / Real.sqrt Real.pi * s ^ (-(1 : ℝ) / 2) *
              Real.exp (-(t ^ 2 / 4) / s - r ^ 2 * s)) =
          ∫ s in Ioi (0 : ℝ),
            r / Real.sqrt Real.pi * s⁻¹ ^ (-(1 : ℝ) / 2) *
              Real.exp (-(t ^ 2 / 4) / s⁻¹ - r ^ 2 * s⁻¹) * 1 * s ^ ((-1 : ℝ) - 1) := by
        rw [← hsub]
        refine setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ ?_
        simp only [Real.rpow_neg_one, abs_neg, abs_one, smul_eq_mul]
        ring
      rw [← hsub']
      field_simp [hc2_ne]
    let w : ℝ → ℝ := fun s ↦ r * Real.sqrt s - t / (2 * Real.sqrt s)
    let F : ℝ → ℝ := fun s ↦ Real.exp (-t * r) / Real.sqrt Real.pi *
      ∫ u in (0 : ℝ)..w s, Real.exp (-u ^ 2)
    let g : ℝ → ℝ := fun s ↦
      (1 / 2 : ℝ) * (cauchySubordDensity t s * Real.exp (-r ^ 2 * s) +
        (r / Real.sqrt Real.pi * s ^ (-(1 : ℝ) / 2)) *
          Real.exp (-(t ^ 2 / 4) / s - r ^ 2 * s))
    have hw_deriv : ∀ s : ℝ, 0 < s →
        HasDerivAt w ((1 / 2 : ℝ) * (r * s ^ (-(1 : ℝ) / 2) +
          (t / 2) * s ^ (-(3 : ℝ) / 2))) s := fun s hs ↦ by
      have hsq := Real.hasDerivAt_sqrt hs.ne'
      have hinv : HasDerivAt (fun x : ℝ ↦ t / (2 * Real.sqrt x))
          (-(t / 4) * s ^ (-(3 : ℝ) / 2)) s := by
        have hd := ((hsq.const_mul (2 : ℝ)).inv (by positivity : 2 * Real.sqrt s ≠ 0)).const_mul t
        convert hd using 1
        · ext x; simp only [Pi.inv_apply]; ring
        · have hsqrt_sq : Real.sqrt s ^ 2 = s := Real.sq_sqrt hs.le
          have h32 : s ^ (-(3 : ℝ) / 2) = (s * Real.sqrt s)⁻¹ := by
            rw [show -(3 : ℝ) / 2 = -((1 : ℝ) + 1 / 2) by norm_num, Real.rpow_neg hs.le,
              Real.rpow_add hs, Real.rpow_one, ← Real.sqrt_eq_rpow]
          rw [h32]
          have hs_ne : Real.sqrt s ≠ 0 := (Real.sqrt_pos.mpr hs).ne'
          field_simp [hs.ne', hs_ne]
          ring_nf
          rw [hsqrt_sq]
      have h1 : HasDerivAt (fun x : ℝ ↦ r * Real.sqrt x)
          ((1 / 2 : ℝ) * (r * s ^ (-(1 : ℝ) / 2))) s := by
        convert hsq.const_mul r using 1
        rw [show -(1 : ℝ) / 2 = -(1 / 2 : ℝ) by norm_num, Real.rpow_neg hs.le,
          ← Real.sqrt_eq_rpow]
        ring
      convert h1.sub hinv using 1
      ring
    have hF_deriv : ∀ s ∈ Ioi (0 : ℝ), HasDerivAt F (g s) s := fun s (hs : 0 < s) ↦ by
      have hint_w : HasDerivAt (fun x : ℝ ↦ ∫ u in (0 : ℝ)..w x, Real.exp (-u ^ 2))
          (Real.exp (-(w s) ^ 2) *
            ((1 / 2 : ℝ) * (r * s ^ (-(1 : ℝ) / 2) + (t / 2) * s ^ (-(3 : ℝ) / 2)))) s :=
        (intervalIntegral.integral_hasDerivAt_right
          ((Real.continuous_exp.comp
            (continuous_neg.comp (continuous_pow 2))).intervalIntegrable _ _)
          ((Real.continuous_exp.comp
            (continuous_neg.comp (continuous_pow 2))).stronglyMeasurableAtFilter _ _)
          (Real.continuous_exp.comp (continuous_neg.comp (continuous_pow 2))).continuousAt).comp s
          (hw_deriv s hs)
      convert hint_w.const_mul (Real.exp (-t * r) / Real.sqrt Real.pi) using 1
      dsimp only [g, cauchySubordDensity, w]
      have hsq_id : -(r * Real.sqrt s - t / (2 * Real.sqrt s)) ^ 2 + (-t * r) =
          -(t ^ 2 / 4) / s - r ^ 2 * s := by
        have hsqrt_sq : Real.sqrt s ^ 2 = s := Real.sq_sqrt hs.le
        have h4 : Real.sqrt s ^ 4 = s ^ 2 := by
          calc Real.sqrt s ^ 4 = (Real.sqrt s ^ 2) ^ 2 := by ring
            _ = s ^ 2 := by rw [hsqrt_sq]
        have hs_ne : Real.sqrt s ≠ 0 := (Real.sqrt_pos.mpr hs).ne'
        field_simp [hs.ne', hs_ne]
        ring_nf
        rw [hsqrt_sq, h4]
        ring
      have hexp_mul : Real.exp (-(r * Real.sqrt s - t / (2 * Real.sqrt s)) ^ 2) *
          Real.exp (-t * r) = Real.exp (-(t ^ 2 / 4) / s - r ^ 2 * s) := by
        rw [← Real.exp_add, hsq_id]
      have hexp_lhs : Real.exp (-(t ^ 2 / 4) / s) * Real.exp (-r ^ 2 * s) =
          Real.exp (-(t ^ 2 / 4) / s - r ^ 2 * s) := by
        rw [← Real.exp_add]
        congr 1; ring
      have hpi_ne : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
      calc 1 / 2 * (t / (2 * Real.sqrt Real.pi) * s ^ (-(3 : ℝ) / 2) *
              Real.exp (-(t ^ 2 / 4) / s) * Real.exp (-r ^ 2 * s) +
              r / Real.sqrt Real.pi * s ^ (-(1 : ℝ) / 2) *
                Real.exp (-(t ^ 2 / 4) / s - r ^ 2 * s))
          = 1 / 2 * (t / (2 * Real.sqrt Real.pi) * s ^ (-(3 : ℝ) / 2) *
              (Real.exp (-(t ^ 2 / 4) / s) * Real.exp (-r ^ 2 * s)) +
              r / Real.sqrt Real.pi * s ^ (-(1 : ℝ) / 2) *
                Real.exp (-(t ^ 2 / 4) / s - r ^ 2 * s)) := by ring
        _ = 1 / 2 * (t / (2 * Real.sqrt Real.pi) * s ^ (-(3 : ℝ) / 2) *
              Real.exp (-(t ^ 2 / 4) / s - r ^ 2 * s) +
              r / Real.sqrt Real.pi * s ^ (-(1 : ℝ) / 2) *
                Real.exp (-(t ^ 2 / 4) / s - r ^ 2 * s)) := by rw [hexp_lhs]
        _ = (Real.exp (-(r * Real.sqrt s - t / (2 * Real.sqrt s)) ^ 2) *
              Real.exp (-t * r)) *
              (1 / 2 * (r * s ^ (-(1 : ℝ) / 2) + t / 2 * s ^ (-(3 : ℝ) / 2))) /
              Real.sqrt Real.pi := by
            rw [hexp_mul]
            field_simp [hpi_ne]
            ring
        _ = Real.exp (-t * r) / Real.sqrt Real.pi *
              (Real.exp (-(r * Real.sqrt s - t / (2 * Real.sqrt s)) ^ 2) *
                (1 / 2 * (r * s ^ (-(1 : ℝ) / 2) + t / 2 * s ^ (-(3 : ℝ) / 2)))) := by ring
    have hw_top : Tendsto w atTop atTop := by
      have h1 : Tendsto (fun s : ℝ ↦ r * Real.sqrt s) atTop atTop :=
        Tendsto.const_mul_atTop hr_pos Real.tendsto_sqrt_atTop
      have h2 : Tendsto (fun s : ℝ ↦ t / (2 * Real.sqrt s)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (Tendsto.const_mul_atTop zero_lt_two Real.tendsto_sqrt_atTop)
      have hev : ∀ᶠ s : ℝ in atTop, r * Real.sqrt s - 1 ≤ w s := by
        filter_upwards [h2.eventually (Iio_mem_nhds zero_lt_one)] with s
          (hs : t / (2 * Real.sqrt s) < 1)
        dsimp only [w]; linarith
      exact tendsto_atTop_mono' atTop hev (tendsto_atTop_add_const_right atTop (-1) h1)
    have hw_bot : Tendsto w (𝓝[>] 0) atBot := by
      have h1 : Tendsto (fun s : ℝ ↦ r * Real.sqrt s) (𝓝[>] 0) (𝓝 0) := by
        have hc : Continuous (fun s : ℝ ↦ r * Real.sqrt s) :=
          continuous_const.mul Real.continuous_sqrt
        have hlim : Tendsto (fun s : ℝ ↦ r * Real.sqrt s) (𝓝[>] 0) (𝓝 (r * Real.sqrt 0)) :=
          hc.continuousWithinAt
        simpa using hlim
      have h2 : Tendsto (fun s : ℝ ↦ t / (2 * Real.sqrt s)) (𝓝[>] 0) atTop := by
        have hsqrt0 : Tendsto Real.sqrt (𝓝[>] 0) (𝓝 0) := by
          have hlim := (Real.continuous_sqrt.tendsto 0).mono_left
            (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
          simpa using hlim
        have hsq_pos : Tendsto Real.sqrt (𝓝[>] 0) (𝓝[>] 0) :=
          tendsto_nhdsWithin_iff.mpr ⟨hsqrt0,
            eventually_nhdsWithin_of_forall fun s (hs : 0 < s) ↦ Real.sqrt_pos.mpr hs⟩
        have hinv := (tendsto_inv_nhdsGT_zero.comp hsq_pos).const_mul_atTop
          (by positivity : 0 < t / 2)
        convert hinv using 1
        ext s; dsimp only [Function.comp_def]; ring
      have hev : ∀ᶠ s : ℝ in 𝓝[>] 0, w s ≤ 1 - t / (2 * Real.sqrt s) := by
        filter_upwards [h1.eventually (Iio_mem_nhds zero_lt_one)] with s (hs : r * Real.sqrt s < 1)
        dsimp only [w]; linarith
      exact tendsto_atBot_mono' (𝓝[>] 0) hev
        (by simpa [sub_eq_add_neg] using
          tendsto_atBot_add_const_left (𝓝[>] 0) 1 (tendsto_neg_atTop_atBot.comp h2))
    have hgauss_int : Integrable (fun u : ℝ ↦ Real.exp (-u ^ 2)) := by
      simpa using integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1)
    have hgauss_pos : Tendsto (fun M : ℝ ↦ ∫ u in (0 : ℝ)..M, Real.exp (-u ^ 2))
        atTop (𝓝 (Real.sqrt Real.pi / 2)) := by
      have hint_Ioi : (∫ u in Ioi (0 : ℝ), Real.exp (-u ^ 2)) = Real.sqrt Real.pi / 2 := by
        have h1 := integral_gaussian_Ioi 1
        simp only [neg_one_mul, div_one] at h1
        exact h1
      rw [← hint_Ioi]
      exact intervalIntegral_tendsto_integral_Ioi (0 : ℝ) hgauss_int.integrableOn tendsto_id
    have hgauss_neg : Tendsto (fun M : ℝ ↦ ∫ u in (0 : ℝ)..M, Real.exp (-u ^ 2))
        atBot (𝓝 (-(Real.sqrt Real.pi / 2))) := by
      have hsym_u : (fun M : ℝ ↦ ∫ u in (0 : ℝ)..M, Real.exp (-u ^ 2)) =
          fun M : ℝ ↦ -(∫ u in (0 : ℝ)..(-M), Real.exp (-u ^ 2)) := by
        ext M
        have hcomp := intervalIntegral.integral_comp_neg (fun u : ℝ ↦ Real.exp (-u ^ 2))
          (a := 0) (b := M)
        simp only [neg_zero, neg_sq] at hcomp
        rw [← intervalIntegral.integral_symm, hcomp]
      rw [hsym_u]
      exact (hgauss_pos.comp tendsto_neg_atBot_atTop).neg
    have hF_top : Tendsto F atTop (𝓝 (Real.exp (-t * r) / 2)) := by
      have h1 := (hgauss_pos.comp hw_top).const_mul (Real.exp (-t * r) / Real.sqrt Real.pi)
      have hpi_ne : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
      convert h1 using 1
      · ext s; dsimp only [F, Function.comp_def]
      · field_simp [hpi_ne]
    have hF_bot : Tendsto F (𝓝[>] 0) (𝓝 (-(Real.exp (-t * r) / 2))) := by
      have h1 := (hgauss_neg.comp hw_bot).const_mul (Real.exp (-t * r) / Real.sqrt Real.pi)
      have hpi_ne : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
      convert h1 using 1
      · ext s; dsimp only [F, Function.comp_def]
      · field_simp [hpi_ne]
    have hint1 : IntegrableOn (fun s : ℝ ↦ cauchySubordDensity t s * Real.exp (-r ^ 2 * s))
        (Ioi 0) := by
      refine (integrableOn_cauchySubordDensity ht).mono' ?_ ?_
      · have hcont : ContinuousOn (fun s : ℝ ↦
            cauchySubordDensity t s * Real.exp (-r ^ 2 * s)) (Ioi 0) := by
          dsimp only [cauchySubordDensity]
          refine ((continuousOn_const.mul
            (continuousOn_id.rpow_const fun s (hs : 0 < s) ↦ Or.inl hs.ne')).mul
            (Real.continuous_exp.comp_continuousOn
              (continuousOn_const.div continuousOn_id fun s (hs : 0 < s) ↦ hs.ne'))).mul
            (Real.continuous_exp.comp_continuousOn (continuousOn_const.mul continuousOn_id))
        exact hcont.aestronglyMeasurable measurableSet_Ioi
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s (hs : 0 < s)
        rw [Real.norm_of_nonneg (mul_nonneg (cauchySubordDensity_nonneg ht hs)
          (Real.exp_pos _).le)]
        exact mul_le_of_le_one_right (cauchySubordDensity_nonneg ht hs)
          (Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg r]))
    have hint2 : IntegrableOn (fun s : ℝ ↦
        (r / Real.sqrt Real.pi * s ^ (-(1 : ℝ) / 2)) *
          Real.exp (-(t ^ 2 / 4) / s - r ^ 2 * s)) (Ioi 0) := by
      have hdom := (TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi
        (by norm_num : (0 : ℝ) < 1 / 2) (by positivity : 0 < r ^ 2)).const_mul
        (r / Real.sqrt Real.pi)
      refine hdom.mono' ?_ ?_
      · have hcont : ContinuousOn (fun s : ℝ ↦
            (r / Real.sqrt Real.pi * s ^ (-(1 : ℝ) / 2)) *
              Real.exp (-(t ^ 2 / 4) / s - r ^ 2 * s)) (Ioi 0) := by
          refine ((continuousOn_const.mul
            (continuousOn_id.rpow_const fun s (hs : 0 < s) ↦ Or.inl hs.ne')).mul
            (Real.continuous_exp.comp_continuousOn ?_))
          exact ((continuousOn_const.div continuousOn_id fun s (hs : 0 < s) ↦ hs.ne').sub
            (continuousOn_const.mul continuousOn_id))
        exact hcont.aestronglyMeasurable measurableSet_Ioi
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s (hs : 0 < s)
        have hnn : 0 ≤ (r / Real.sqrt Real.pi * s ^ (-(1 : ℝ) / 2)) *
            Real.exp (-(t ^ 2 / 4) / s - r ^ 2 * s) := by positivity
        rw [Real.norm_of_nonneg hnn]
        have hexp_eq : (1 : ℝ) / 2 - 1 = -(1 : ℝ) / 2 := by norm_num
        rw [hexp_eq]
        have hexp_le : Real.exp (-(t ^ 2 / 4) / s - r ^ 2 * s) ≤ Real.exp (-(r ^ 2 * s)) := by
          refine Real.exp_le_exp.mpr ?_
          have hnonpos : -(t ^ 2 / 4) / s ≤ 0 :=
            div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) hs.le
          linarith
        calc (r / Real.sqrt Real.pi * s ^ (-(1 : ℝ) / 2)) *
                Real.exp (-(t ^ 2 / 4) / s - r ^ 2 * s)
            ≤ (r / Real.sqrt Real.pi * s ^ (-(1 : ℝ) / 2)) * Real.exp (-(r ^ 2 * s)) :=
              mul_le_mul_of_nonneg_left hexp_le (by positivity)
          _ = r / Real.sqrt Real.pi * (s ^ (-(1 : ℝ) / 2) * Real.exp (-(r ^ 2 * s))) := by ring
    have hg_int : IntegrableOn g (Ioi 0) := (hint1.add hint2).const_mul (1 / 2)
    let F_ext : ℝ → ℝ := fun s ↦ if s ≤ 0 then -(Real.exp (-t * r) / 2) else F s
    have hF_ext_eq : ∀ s : ℝ, 0 < s → F_ext s = F s := fun s hs ↦ ite_eq_right (not_le_of_gt hs)
    have hF_ext_cont : ContinuousWithinAt F_ext (Ici 0) 0 := by
      rw [Metric.continuousWithinAt_iff]
      intro ε hε
      obtain ⟨δ, hδ_pos, hδ⟩ := Metric.tendsto_nhdsWithin_nhds.mp hF_bot ε hε
      refine ⟨δ, hδ_pos, fun s (hs_mem : 0 ≤ s) hs_dist ↦ ?_⟩
      have h0 : F_ext 0 = -(Real.exp (-t * r) / 2) := ite_eq_left le_rfl
      rw [h0]
      rcases eq_or_lt_of_le hs_mem with rfl | hs_pos
      · simp [h0, hε]
      · rw [hF_ext_eq s hs_pos]
        exact hδ hs_pos hs_dist
    have hF_ext_deriv : ∀ s ∈ Ioi (0 : ℝ), HasDerivAt F_ext (g s) s := fun s (hs : 0 < s) ↦ by
      refine (hF_deriv s hs).congr_of_eventuallyEq ?_
      filter_upwards [Ioi_mem_nhds hs] with u (hu : 0 < u)
      exact hF_ext_eq u hu
    have hF_ext_top : Tendsto F_ext atTop (𝓝 (Real.exp (-t * r) / 2)) := by
      refine hF_top.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
      exact (hF_ext_eq s hs).symm
    have hint_g := MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto
      hF_ext_cont hF_ext_deriv hg_int hF_ext_top
    have hint_g' : (∫ s in Ioi (0 : ℝ), g s) = Real.exp (-t * r) := by
      have h0 : F_ext 0 = -(Real.exp (-t * r) / 2) := ite_eq_left le_rfl
      rw [hint_g, h0]
      ring
    have hsplit_g : (∫ s in Ioi (0 : ℝ), g s) =
        (1 / 2 : ℝ) * ((∫ s in Ioi (0 : ℝ), cauchySubordDensity t s * Real.exp (-r ^ 2 * s)) +
          ∫ s in Ioi (0 : ℝ), (r / Real.sqrt Real.pi * s ^ (-(1 : ℝ) / 2)) *
            Real.exp (-(t ^ 2 / 4) / s - r ^ 2 * s)) := by
      have hrew : (∫ s in Ioi (0 : ℝ), g s) =
          (1 / 2 : ℝ) * ∫ s in Ioi (0 : ℝ),
            (cauchySubordDensity t s * Real.exp (-r ^ 2 * s) +
              (r / Real.sqrt Real.pi * s ^ (-(1 : ℝ) / 2)) *
                Real.exp (-(t ^ 2 / 4) / s - r ^ 2 * s)) := by
        rw [← integral_const_mul]
      rw [hrew, integral_add hint1 hint2]
    rw [hsplit_g, ← hsym] at hint_g'
    linarith

/-- Global `L¹` integrability of the `n`-dimensional Cauchy (`\alpha = 1`) fundamental solution
`P_1(\cdot; t)` for every `t > 0`, proved via Bochner heat-kernel subordination. -/
theorem integrable_levyStableFundamental_cauchy {n : ℕ} {t : ℝ} (ht : 0 < t) :
    Integrable (levyStableFundamental (n := n) 1 t) := by
  have hsub_eq : ∀ x : EuclideanSpace ℝ (Fin n),
      levyStableFundamental (n := n) 1 t x =
        ∫ s in Ioi (0 : ℝ), ((cauchySubordDensity t s * TauCeti.heatKernel s x : ℝ) : ℂ) := by
    intro x
    have hmeas : AEStronglyMeasurable
        (Function.uncurry fun (κ : EuclideanSpace ℝ (Fin n)) (s : ℝ) ↦
          𝐞 (⟪κ, x⟫) • ((cauchySubordDensity t s * Real.exp (-((2 * Real.pi * ‖κ‖) ^ 2 * s)) :
            ℝ) : ℂ))
        (volume.prod (volume.restrict (Ioi 0))) := by
      have hm1 : Measurable fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦
          Complex.exp (2 * Real.pi * Complex.I * (⟪p.1, x⟫ : ℂ)) := by fun_prop
      have hm2 : Measurable fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦
          ((cauchySubordDensity t p.2 *
            Real.exp (-((2 * Real.pi * ‖p.1‖) ^ 2 * p.2)) : ℝ) : ℂ) := by
        dsimp only [cauchySubordDensity]; fun_prop
      refine (hm1.mul hm2).aestronglyMeasurable.congr (Eventually.of_forall fun p ↦ ?_)
      simp [Function.uncurry, fourierChar_smul_eq]
    have hprod : Integrable
        (Function.uncurry fun (κ : EuclideanSpace ℝ (Fin n)) (s : ℝ) ↦
          𝐞 (⟪κ, x⟫) • ((cauchySubordDensity t s * Real.exp (-((2 * Real.pi * ‖κ‖) ^ 2 * s)) :
            ℝ) : ℂ))
        (volume.prod (volume.restrict (Ioi 0))) := by
      rw [integrable_prod_iff hmeas]
      refine ⟨Eventually.of_forall fun κ ↦ ?_, ?_⟩
      · have hdom := (integrableOn_cauchySubordDensity ht).norm
        have hmeas_κ : AEStronglyMeasurable (fun s : ℝ ↦
            𝐞 (⟪κ, x⟫) • ((cauchySubordDensity t s *
              Real.exp (-((2 * Real.pi * ‖κ‖) ^ 2 * s)) : ℝ) : ℂ))
            (volume.restrict (Ioi 0)) := by
          have hm : Measurable fun s : ℝ ↦
              Complex.exp (2 * Real.pi * Complex.I * (⟪κ, x⟫ : ℂ)) *
                ((cauchySubordDensity t s *
                  Real.exp (-((2 * Real.pi * ‖κ‖) ^ 2 * s)) : ℝ) : ℂ) := by
            dsimp only [cauchySubordDensity]; fun_prop
          refine hm.aestronglyMeasurable.congr (Eventually.of_forall fun s ↦ ?_)
          simp [fourierChar_smul_eq]
        refine hdom.mono' hmeas_κ ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with s (hs : 0 < s)
        simp only [Function.uncurry_apply_pair, Circle.norm_smul, Complex.norm_real,
          Real.norm_of_nonneg (cauchySubordDensity_nonneg ht hs),
          Real.norm_of_nonneg (mul_nonneg (cauchySubordDensity_nonneg ht hs) (Real.exp_pos _).le)]
        exact mul_le_of_le_one_right (cauchySubordDensity_nonneg ht hs)
          (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity)))
      · have hconst : (fun κ : EuclideanSpace ℝ (Fin n) ↦
            ∫ s in Ioi (0 : ℝ), ‖Function.uncurry (fun (κ' : EuclideanSpace ℝ (Fin n)) (s' : ℝ) ↦
              𝐞 (⟪κ', x⟫) • ((cauchySubordDensity t s' *
                Real.exp (-((2 * Real.pi * ‖κ'‖) ^ 2 * s')) : ℝ) : ℂ)) (κ, s)‖) =
            fun κ ↦ Real.exp (-t * (2 * Real.pi * ‖κ‖)) := by
          ext κ
          have hrew_s : (∫ s in Ioi (0 : ℝ), ‖Function.uncurry
                (fun (κ' : EuclideanSpace ℝ (Fin n)) (s' : ℝ) ↦
                  𝐞 (⟪κ', x⟫) • ((cauchySubordDensity t s' *
                    Real.exp (-((2 * Real.pi * ‖κ'‖) ^ 2 * s')) : ℝ) : ℂ)) (κ, s)‖) =
              ∫ s in Ioi (0 : ℝ),
                cauchySubordDensity t s * Real.exp (-(2 * Real.pi * ‖κ‖) ^ 2 * s) := by
            refine setIntegral_congr_fun measurableSet_Ioi fun s (hs : 0 < s) ↦ ?_
            simp only [Function.uncurry_apply_pair, Circle.norm_smul, Complex.norm_real,
              Real.norm_of_nonneg (mul_nonneg (cauchySubordDensity_nonneg ht hs)
                (Real.exp_pos _).le)]
            ring_nf
          rw [hrew_s]
          exact integral_cauchySubordDensity_mul_exp ht (by positivity)
        rw [hconst]
        have hint1 := integrable_levyStableChar (n := n) zero_lt_one ht
        refine hint1.norm.congr (Eventually.of_forall fun κ ↦ ?_)
        simp only [levyStableChar_def, Real.rpow_one, ← Complex.ofReal_neg, ← Complex.ofReal_exp,
          Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
        congr 1; ring
    have houter_κ : levyStableFundamental (n := n) 1 t x =
        ∫ κ : EuclideanSpace ℝ (Fin n), ∫ s in Ioi (0 : ℝ),
          𝐞 (⟪κ, x⟫) • ((cauchySubordDensity t s *
            Real.exp (-((2 * Real.pi * ‖κ‖) ^ 2 * s)) : ℝ) : ℂ) := by
      rw [levyStableFundamental_def, Real.fourierInv_eq]
      congr 1 with κ
      have hrew_s : (∫ s in Ioi (0 : ℝ),
            𝐞 (⟪κ, x⟫) • ((cauchySubordDensity t s *
              Real.exp (-((2 * Real.pi * ‖κ‖) ^ 2 * s)) : ℝ) : ℂ)) =
          𝐞 (⟪κ, x⟫) • ((∫ s in Ioi (0 : ℝ),
            cauchySubordDensity t s *
              Real.exp (-(2 * Real.pi * ‖κ‖) ^ 2 * s) : ℝ) : ℂ) := by
        have hint_s : IntegrableOn (fun s : ℝ ↦
            cauchySubordDensity t s * Real.exp (-(2 * Real.pi * ‖κ‖) ^ 2 * s)) (Ioi 0) := by
          refine (integrableOn_cauchySubordDensity ht).mono'
            (by dsimp only [cauchySubordDensity]; fun_prop) ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioi] with s (hs : 0 < s)
          rw [Real.norm_of_nonneg
            (mul_nonneg (cauchySubordDensity_nonneg ht hs) (Real.exp_pos _).le)]
          exact mul_le_of_le_one_right (cauchySubordDensity_nonneg ht hs)
            (Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg (2 * Real.pi * ‖κ‖)]))
        have hcomm := Complex.ofRealCLM.integral_comp_comm hint_s
        simp only [Complex.ofRealCLM_apply] at hcomm
        have h1 : (∫ s in Ioi (0 : ℝ),
              𝐞 (⟪κ, x⟫) • ((cauchySubordDensity t s *
                Real.exp (-((2 * Real.pi * ‖κ‖) ^ 2 * s)) : ℝ) : ℂ)) =
            (𝐞 (⟪κ, x⟫) : ℂ) * ∫ s in Ioi (0 : ℝ),
              ((cauchySubordDensity t s *
                Real.exp (-(2 * Real.pi * ‖κ‖) ^ 2 * s) : ℝ) : ℂ) := by
          rw [← integral_const_mul]
          refine setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ ?_
          rw [Circle.smul_def]
          congr 1
          exact congrArg Complex.ofReal (by ring)
        rw [h1, hcomm, Circle.smul_def]
        rfl
      rw [hrew_s, integral_cauchySubordDensity_mul_exp ht (by positivity)]
      simp only [levyStableChar_def, Real.rpow_one, ← Complex.ofReal_neg, ← Complex.ofReal_exp]
      congr 2; ring_nf
    rw [houter_κ, integral_integral_swap hprod]
    refine setIntegral_congr_fun measurableSet_Ioi fun s (hs : 0 < s) ↦ ?_
    have hhk_inv : 𝓕⁻ (fun κ : EuclideanSpace ℝ (Fin n) ↦
          Complex.exp (-(((2 * Real.pi * ‖κ‖) ^ 2 * s : ℝ) : ℂ))) x =
        (TauCeti.heatKernel s x : ℂ) := by
      have hfour := TauCeti.fourier_heatKernel (E := EuclideanSpace ℝ (Fin n)) hs
      have heq_f : (fun κ : EuclideanSpace ℝ (Fin n) ↦
            Complex.exp (-(((2 * Real.pi * ‖κ‖) ^ 2 * s : ℝ) : ℂ))) =
          𝓕 (fun y : EuclideanSpace ℝ (Fin n) ↦ (TauCeti.heatKernel s y : ℂ)) := by
        ext κ
        rw [hfour κ]
        push_cast; ring_nf
      have hcont_hk : Continuous fun y : EuclideanSpace ℝ (Fin n) ↦ (TauCeti.heatKernel s y : ℂ) :=
        Complex.continuous_ofReal.comp (TauCeti.contDiff_heatKernel (k := 0) s).continuous
      have hint_hk : Integrable fun y : EuclideanSpace ℝ (Fin n) ↦ (TauCeti.heatKernel s y : ℂ) :=
        Complex.ofRealCLM.integrable_comp (TauCeti.integrable_heatKernel hs)
      have hint_Fhk : Integrable (𝓕 (fun y : EuclideanSpace ℝ (Fin n) ↦
          (TauCeti.heatKernel s y : ℂ))) := by
        rw [← heq_f]
        have h2 := integrable_levyStableChar (n := n) (by norm_num : (0 : ℝ) < 2) hs
        refine h2.congr (Eventually.of_forall fun κ ↦ ?_)
        simp only [levyStableChar_def, Real.rpow_two]
      rw [heq_f, congrFun (hcont_hk.fourierInv_fourier_eq hint_hk hint_Fhk) x]
    have hpull : (∫ κ : EuclideanSpace ℝ (Fin n),
          𝐞 (⟪κ, x⟫) • ((cauchySubordDensity t s *
            Real.exp (-((2 * Real.pi * ‖κ‖) ^ 2 * s)) : ℝ) : ℂ)) =
        ((cauchySubordDensity t s : ℝ) : ℂ) *
          𝓕⁻ (fun κ : EuclideanSpace ℝ (Fin n) ↦
            Complex.exp (-(((2 * Real.pi * ‖κ‖) ^ 2 * s : ℝ) : ℂ))) x := by
      rw [Real.fourierInv_eq, ← integral_const_mul]
      congr 1 with κ
      simp only [fourierChar_smul_eq, Complex.ofReal_mul, Complex.ofReal_exp, Complex.ofReal_neg]
      ring
    rw [hpull, hhk_inv, Complex.ofReal_mul]
  have hmeas_prod : AEStronglyMeasurable
      (Function.uncurry fun (s : ℝ) (x : EuclideanSpace ℝ (Fin n)) ↦
        cauchySubordDensity t s * TauCeti.heatKernel s x)
      ((volume.restrict (Ioi 0)).prod volume) := by
    have hm1 : Measurable fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ cauchySubordDensity t p.1 := by
      dsimp only [cauchySubordDensity]; fun_prop
    have hm2 : Measurable fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ TauCeti.heatKernel p.1 p.2 := by
      simp only [TauCeti.heatKernel_apply]; fun_prop
    exact (hm1.mul hm2).aestronglyMeasurable
  have hprod_real : Integrable
      (Function.uncurry fun (s : ℝ) (x : EuclideanSpace ℝ (Fin n)) ↦
        cauchySubordDensity t s * TauCeti.heatKernel s x)
      ((volume.restrict (Ioi 0)).prod volume) := by
    rw [integrable_prod_iff hmeas_prod]
    refine ⟨?_, ?_⟩
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s (hs : 0 < s)
      simpa [Function.uncurry] using
        (TauCeti.integrable_heatKernel hs).const_mul (cauchySubordDensity t s)
    · have houter : (fun s : ℝ ↦
            ∫ x : EuclideanSpace ℝ (Fin n),
              ‖Function.uncurry (fun (s' : ℝ) (x' : EuclideanSpace ℝ (Fin n)) ↦
                cauchySubordDensity t s' * TauCeti.heatKernel s' x') (s, x)‖) =ᶠ[
            ae (volume.restrict (Ioi 0))]
          cauchySubordDensity t := by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with s (hs : 0 < s)
        have hrew : (∫ x : EuclideanSpace ℝ (Fin n),
              ‖cauchySubordDensity t s * TauCeti.heatKernel s x‖) =
            cauchySubordDensity t s * ∫ x : EuclideanSpace ℝ (Fin n), TauCeti.heatKernel s x := by
          rw [← integral_const_mul]
          refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
          dsimp only
          rw [Real.norm_of_nonneg
            (mul_nonneg (cauchySubordDensity_nonneg ht hs) (TauCeti.heatKernel_pos hs x).le)]
        simp only [Function.uncurry_apply_pair, hrew, TauCeti.integral_heatKernel hs, mul_one]
      exact (integrableOn_cauchySubordDensity ht).congr_fun_ae houter.symm
  have hint_real_x : Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦
      ∫ s in Ioi (0 : ℝ), cauchySubordDensity t s * TauCeti.heatKernel s x) :=
    hprod_real.integral_prod_right
  refine (Complex.ofRealCLM.integrable_comp hint_real_x).congr (Eventually.of_forall fun x ↦ ?_)
  have hint_s : IntegrableOn
      (fun s : ℝ ↦ cauchySubordDensity t s * TauCeti.heatKernel s x) (Ioi 0) := by
    rw [← Ioc_union_Ioi_eq_Ioi zero_le_one]
    refine IntegrableOn.union ?_ ?_
    · have hdom0 : IntegrableOn
          (fun s : ℝ ↦ t / (2 * Real.sqrt Real.pi) * (4 * Real.pi) ^ (-(n : ℝ) / 2) *
            (s ^ (-(((n : ℝ) + 1) / 2 + 1)) * Real.exp (-((t ^ 2 / 4) / s)))) (Ioi 0) :=
        (TauCeti.integrableOn_rpow_mul_exp_neg_div_Ioi
          (by positivity : 0 < ((n : ℝ) + 1) / 2) (by positivity : 0 < t ^ 2 / 4)).const_mul
          (t / (2 * Real.sqrt Real.pi) * (4 * Real.pi) ^ (-(n : ℝ) / 2))
      refine (IntegrableOn.mono_set hdom0 Ioc_subset_Ioi_self).mono' ?_ ?_
      · have hcont : ContinuousOn (fun s : ℝ ↦
            cauchySubordDensity t s * TauCeti.heatKernel s x) (Ioc 0 1) := by
          dsimp only [cauchySubordDensity]; simp only [TauCeti.heatKernel_apply]
          refine (((continuousOn_const.mul
            (continuousOn_id.rpow_const fun s (hs : s ∈ Ioc 0 1) ↦ Or.inl hs.1.ne')).mul
            (Real.continuous_exp.comp_continuousOn
              (continuousOn_const.div continuousOn_id fun s (hs : s ∈ Ioc 0 1) ↦ hs.1.ne'))).mul
            ((continuousOn_const.mul continuousOn_id).rpow_const
              (fun s (hs : s ∈ Ioc 0 1) ↦ Or.inl (mul_ne_zero (by positivity) hs.1.ne')) |>.mul
              (Real.continuous_exp.comp_continuousOn
                (continuousOn_const.div (continuousOn_const.mul continuousOn_id)
                  fun s (hs : s ∈ Ioc 0 1) ↦ mul_ne_zero (by positivity) hs.1.ne'))))
        exact hcont.aestronglyMeasurable measurableSet_Ioc
      · filter_upwards [ae_restrict_mem measurableSet_Ioc] with s (hs : s ∈ Ioc 0 1)
        have hnn : 0 ≤ cauchySubordDensity t s * TauCeti.heatKernel s x :=
          mul_nonneg (cauchySubordDensity_nonneg ht hs.1) (TauCeti.heatKernel_pos hs.1 x).le
        rw [Real.norm_of_nonneg hnn]
        have hk_le : TauCeti.heatKernel s x ≤ (4 * Real.pi * s) ^ (-(n : ℝ) / 2) := by
          simpa [finrank_euclideanSpace_fin] using TauCeti.heatKernel_le hs.1 x
        have h4pi_split : (4 * Real.pi * s) ^ (-(n : ℝ) / 2) =
            (4 * Real.pi) ^ (-(n : ℝ) / 2) * s ^ (-(n : ℝ) / 2) :=
          Real.mul_rpow (by positivity) hs.1.le
        have hs_comb : s ^ (-(3 : ℝ) / 2) * s ^ (-(n : ℝ) / 2) =
            s ^ (-(((n : ℝ) + 1) / 2 + 1)) := by
          rw [← Real.rpow_add hs.1]; congr 1; ring
        calc cauchySubordDensity t s * TauCeti.heatKernel s x
            ≤ cauchySubordDensity t s * (4 * Real.pi * s) ^ (-(n : ℝ) / 2) :=
              mul_le_mul_of_nonneg_left hk_le (cauchySubordDensity_nonneg ht hs.1)
          _ = t / (2 * Real.sqrt Real.pi) * (4 * Real.pi) ^ (-(n : ℝ) / 2) *
                (s ^ (-(((n : ℝ) + 1) / 2 + 1)) * Real.exp (-((t ^ 2 / 4) / s))) := by
              dsimp only [cauchySubordDensity]
              rw [h4pi_split, ← hs_comb]
              ring
    · refine ((IntegrableOn.mono_set (integrableOn_cauchySubordDensity ht)
        (Ioi_subset_Ioi zero_le_one)).const_mul ((4 * Real.pi) ^ (-(n : ℝ) / 2))).mono' ?_ ?_
      · have hcont : ContinuousOn (fun s : ℝ ↦
            cauchySubordDensity t s * TauCeti.heatKernel s x) (Ioi 1) := by
          dsimp only [cauchySubordDensity]; simp only [TauCeti.heatKernel_apply]
          refine (((continuousOn_const.mul
            (continuousOn_id.rpow_const fun s (hs : 1 < s) ↦
              Or.inl (zero_lt_one.trans hs).ne')).mul
            (Real.continuous_exp.comp_continuousOn
              (continuousOn_const.div continuousOn_id fun s (hs : 1 < s) ↦
                (zero_lt_one.trans hs).ne'))).mul
            ((continuousOn_const.mul continuousOn_id).rpow_const
              (fun s (hs : 1 < s) ↦
                Or.inl (mul_ne_zero (by positivity) (zero_lt_one.trans hs).ne')) |>.mul
              (Real.continuous_exp.comp_continuousOn
                (continuousOn_const.div (continuousOn_const.mul continuousOn_id)
                  fun s (hs : 1 < s) ↦
                    mul_ne_zero (by positivity) (zero_lt_one.trans hs).ne'))))
        exact hcont.aestronglyMeasurable measurableSet_Ioi
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s (hs1 : 1 < s)
        have hs0 : 0 < s := zero_lt_one.trans hs1
        have hnn : 0 ≤ cauchySubordDensity t s * TauCeti.heatKernel s x :=
          mul_nonneg (cauchySubordDensity_nonneg ht hs0) (TauCeti.heatKernel_pos hs0 x).le
        rw [Real.norm_of_nonneg hnn]
        have hk_le : TauCeti.heatKernel s x ≤ (4 * Real.pi * s) ^ (-(n : ℝ) / 2) := by
          simpa [finrank_euclideanSpace_fin] using TauCeti.heatKernel_le hs0 x
        have hs_le : (4 * Real.pi * s) ^ (-(n : ℝ) / 2) ≤ (4 * Real.pi) ^ (-(n : ℝ) / 2) := by
          rw [Real.mul_rpow (by positivity) hs0.le]
          have hspow_le : s ^ (-(n : ℝ) / 2) ≤ 1 :=
            Real.rpow_le_one_of_one_le_of_nonpos hs1.le
              (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg n)) zero_le_two)
          exact mul_le_of_le_one_right (by positivity) hspow_le
        calc cauchySubordDensity t s * TauCeti.heatKernel s x
            ≤ cauchySubordDensity t s * (4 * Real.pi) ^ (-(n : ℝ) / 2) :=
              mul_le_mul_of_nonneg_left (hk_le.trans hs_le) (cauchySubordDensity_nonneg ht hs0)
          _ = (4 * Real.pi) ^ (-(n : ℝ) / 2) * cauchySubordDensity t s := by ring
  have hcomm := Complex.ofRealCLM.integral_comp_comm hint_s
  simp only [Complex.ofRealCLM_apply] at hcomm ⊢
  rw [← hcomm, ← hsub_eq x]

/-- **Dimensional scaling prefactor witness (`n = 2`, `main.tex`, Section 4, p. 11)**:
in `n = 2` with `\alpha = 1` and `t = 2`, the true Lévy fundamental solution
`P_1(x; 2) = 2^{-2/1} \mathcal{P}_1(\|x\| 2^{-1/1})` has total integral `1`, whereas the printed
ansatz `P_{\mathrm{printed}}(x; 2) = 2^{-1/1} \mathcal{P}_1(\|x\| 2^{-1/1})` has total integral
`2 ≠ 1` because the Jacobian of `x \mapsto t^{-1/\alpha} x` on `\mathbb{R}^n` scales by
`t^{n/\alpha}`, not `t^{1/\alpha}`. -/
theorem levyStableFundamental_printed_scaling_mass_ne :
    let hn : 0 < 2 := by decide
    let P_printed : EuclideanSpace ℝ (Fin 2) → ℂ := fun x ↦
      (((2 : ℝ) ^ (-(1 : ℝ) / 1) : ℝ) : ℂ) *
        levyStableProfile hn 1 (‖x‖ * (2 : ℝ) ^ (-(1 : ℝ) / 1))
    (∫ x : EuclideanSpace ℝ (Fin 2), levyStableFundamental 1 2 x) = 1 ∧
      (∫ x : EuclideanSpace ℝ (Fin 2), P_printed x) = 2 ∧
      (∫ x : EuclideanSpace ℝ (Fin 2), P_printed x) ≠
        ∫ x : EuclideanSpace ℝ (Fin 2), levyStableFundamental 1 2 x := by
  intro hn P_printed
  have hmass1 : (∫ x : EuclideanSpace ℝ (Fin 2), levyStableFundamental 1 1 x) = 1 :=
    integral_levyStableFundamental_eq_one zero_lt_one zero_lt_one
      (integrable_levyStableFundamental_cauchy zero_lt_one)
  have hmass2 : (∫ x : EuclideanSpace ℝ (Fin 2), levyStableFundamental 1 2 x) = 1 :=
    integral_levyStableFundamental_eq_one zero_lt_one (by norm_num)
      (integrable_levyStableFundamental_cauchy (by norm_num))
  have hprinted_eq : ∀ x : EuclideanSpace ℝ (Fin 2),
      P_printed x = (2 : ℂ) * levyStableFundamental 1 2 x := by
    intro x
    have hsc := levyStableFundamental_scaling hn zero_lt_one (by norm_num : (0 : ℝ) < 2) x
    dsimp only [P_printed]
    rw [hsc]
    have h1 : (((2 : ℝ) ^ (-(1 : ℝ) / 1) : ℝ) : ℂ) = (2 : ℂ)⁻¹ := by
      rw [show -(1 : ℝ) / 1 = -1 by norm_num, Real.rpow_neg_one, Complex.ofReal_inv,
        Complex.ofReal_ofNat]
    have h2 : (((2 : ℝ) ^ (-((2 : ℕ) : ℝ) / 1) : ℝ) : ℂ) = ((2 : ℂ)⁻¹) ^ 2 := by
      rw [Nat.cast_two, show -(2 : ℝ) / 1 = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg zero_le_two,
        Real.rpow_natCast, Complex.ofReal_inv, Complex.ofReal_pow, Complex.ofReal_ofNat]
      norm_num
    rw [h1, h2]
    ring
  have hprinted_int : (∫ x : EuclideanSpace ℝ (Fin 2), P_printed x) = 2 := by
    have hcongr : (∫ x : EuclideanSpace ℝ (Fin 2), P_printed x) =
        (2 : ℂ) * ∫ x : EuclideanSpace ℝ (Fin 2), levyStableFundamental 1 2 x := by
      rw [← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      exact hprinted_eq x
    rw [hcongr, hmass2, mul_one]
  refine ⟨hmass2, hprinted_int, ?_⟩
  rw [hmass2, hprinted_int]
  norm_num

end LevyStableFundamental

end Papers.arxiv_2305_04251
