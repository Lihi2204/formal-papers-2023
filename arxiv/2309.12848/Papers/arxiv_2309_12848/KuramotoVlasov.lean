module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jens Grønborg, "Chimeras in the
   two-community Kuramoto model with an external drive", arXiv:2309.12848 (v1),
   https://arxiv.org/abs/2309.12848v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.PhaseReduction.PeriodicAverage
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Norm

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Finite-Population Kuramoto Model, Vlasov Equation, and Ott-Antonsen Ansatz

This module formalizes the finite-$N$ driven two-community Kuramoto model, its co-rotating
complex order-parameter reduction, the continuum Vlasov continuity equation, the Ott-Antonsen
Poisson-kernel Fourier manifold, and the equivalent complex Riccati ODE from Jens Grønborg,
*Chimeras in the two-community Kuramoto model with an external drive* (`arXiv:2309.12848v1`).

## Main declarations

- `Papers.arxiv_2309_12848.twoCommunityKuramotoRHS`: finite-$N$ two-community driven Kuramoto
  velocity field.
- `Papers.arxiv_2309_12848.twoCommunityOrderParam`, `coRotatingPhase`, `coRotatingOrderParam`,
  `twoCommunityCouplingField`: co-rotating complex order parameters and forcing field.
- `Papers.arxiv_2309_12848.twoCommunityKuramotoRHS_eq_complex`: exact complex order-parameter
  reduction in the co-rotating frame.
- `Papers.arxiv_2309_12848.continuumVelocity`, `ottAntonsenDensity`,
  `ottAntonsenDensityComplex`: continuum velocity field and Ott-Antonsen
  Poisson-kernel density.
- `Papers.arxiv_2309_12848.ottAntonsenDensityComplex_eq_tsum`, `ottAntonsenDensity_eq_poisson`,
  `ottAntonsen_mode_identity`: Fourier series expansion, Poisson-kernel formula,
  and mode-by-mode algebraic factorization.
- `Papers.arxiv_2309_12848.ottAntonsenRiccatiRHS`, `ottAntonsen_vlasov_residual_eq`,
  `ottAntonsen_vlasov_iff_riccati`: exact equivalence between the Vlasov continuity equation on
  the Ott-Antonsen ansatz and the complex Riccati ODE.
- `Papers.arxiv_2309_12848.ottAntonsen_norm_sq_deriv`,
  `Papers.arxiv_2309_12848.ottAntonsen_unitCircle_invariant`,
  `Papers.arxiv_2309_12848.ottAntonsen_unitDisk_invariant`: dynamical invariance of the unit
  circle $|\alpha| = 1$ and open unit disk $|\alpha| < 1$ along solutions of the Riccati ODE.

## Source correspondence

- `introduction.tex`: `\label{ku}` (lines 9–16).
- `oa.tex`: `\label{5}` (lines 4–6), `\label{kured}`
  (lines 10–15), `\label{fu}` (lines 22–28), `\label{1d}` (lines 30–58), `\label{1e}`
  (lines 60–65).

## Formalization Notes

1. In `oa.tex` (`\label{kured}`, line 13), placing the external drive $\Lambda$ inside
   $\sum_{\sigma'=1}^2$ doubles its coefficient ($\sum_{\sigma'=1}^2 \Lambda = 2\Lambda$); we
   place $+\Lambda$ outside the community sum in `twoCommunityCouplingField` and certify the
   discrepancy in `twoCommunityCouplingField_erratum_counterexample`.
2. In `oa.tex` (line 25), $\alpha_\sigma$ is described in prose as a "real function" despite taking
   complex values in the open unit disk (lines 46–48 and 70); `ottAntonsen_real_alpha_real_im_zero`
   verifies that real $\alpha$ constrains the continuum order parameter to be real.
-/

public section

open Complex MeasureTheory Set Filter
open scoped Real Topology

namespace Papers.arxiv_2309_12848

/-! ### 1. Two-Community Driven Kuramoto Model & Order-Parameter Reduction -/

/-- Right-hand side of the finite-$N$ two-community Kuramoto model with phase lag $\beta$ and
periodic external drive $\Lambda \sin(\Omega t - \theta_{\sigma k})$. -/
noncomputable def twoCommunityKuramotoRHS (N : Fin 2 → ℕ)
    (ω : ∀ σ : Fin 2, Fin (N σ) → ℝ) (K : Fin 2 → Fin 2 → ℝ)
    (β Λ Ω t : ℝ) (θ : ∀ σ : Fin 2, Fin (N σ) → ℝ)
    (σ : Fin 2) (k : Fin (N σ)) : ℝ :=
  ω σ k +
    ∑ σ' : Fin 2, (K σ σ' / (N σ' : ℝ)) *
      ∑ j : Fin (N σ'), Real.sin (θ σ' j - θ σ k - β) +
    Λ * Real.sin (Ω * t - θ σ k)

/-- Unfolding identity for `twoCommunityKuramotoRHS`. -/
theorem twoCommunityKuramotoRHS_def (N : Fin 2 → ℕ)
    (ω : ∀ σ : Fin 2, Fin (N σ) → ℝ) (K : Fin 2 → Fin 2 → ℝ)
    (β Λ Ω t : ℝ) (θ : ∀ σ : Fin 2, Fin (N σ) → ℝ)
    (σ : Fin 2) (k : Fin (N σ)) :
    twoCommunityKuramotoRHS N ω K β Λ Ω t θ σ k =
      ω σ k +
        ∑ σ' : Fin 2, (K σ σ' / (N σ' : ℝ)) *
          ∑ j : Fin (N σ'), Real.sin (θ σ' j - θ σ k - β) +
        Λ * Real.sin (Ω * t - θ σ k) := by
  unfold twoCommunityKuramotoRHS
  rfl

/-- Complex Kuramoto order parameter $r_{\sigma'} = N_{\sigma'}^{-1} \sum_j e^{i\theta_{\sigma' j}}$
of community $\sigma'$, defined via `Dynamics.kuramotoMeanField`. -/
noncomputable def twoCommunityOrderParam (N : Fin 2 → ℕ)
    (θ : ∀ σ : Fin 2, Fin (N σ) → ℝ) (σ' : Fin 2) : ℂ :=
  Dynamics.kuramotoMeanField (N σ') (θ σ')

/-- Unfolding identity for `twoCommunityOrderParam`. -/
theorem twoCommunityOrderParam_def (N : Fin 2 → ℕ)
    (θ : ∀ σ : Fin 2, Fin (N σ) → ℝ) (σ' : Fin 2) :
    twoCommunityOrderParam N θ σ' = Dynamics.kuramotoMeanField (N σ') (θ σ') := by
  unfold twoCommunityOrderParam
  rfl

/-- Co-rotating phase $\psi_{\sigma k}(t) = \theta_{\sigma k}(t) - \Omega t$ in the frame of the
external drive. -/
def coRotatingPhase (Ω t θ : ℝ) : ℝ :=
  θ - Ω * t

/-- Unfolding identity for `coRotatingPhase`. -/
theorem coRotatingPhase_def (Ω t θ : ℝ) :
    coRotatingPhase Ω t θ = θ - Ω * t := by
  unfold coRotatingPhase
  rfl

/-- Co-rotating community order parameter $\tilde r_{\sigma'}(t) = e^{-i\Omega t} r_{\sigma'}(t)$
in the frame of the external drive. -/
noncomputable def coRotatingOrderParam (N : Fin 2 → ℕ)
    (θ : ∀ σ : Fin 2, Fin (N σ) → ℝ) (Ω t : ℝ) (σ' : Fin 2) : ℂ :=
  Complex.exp (-Complex.I * ((Ω * t : ℝ) : ℂ)) * twoCommunityOrderParam N θ σ'

/-- Unfolding identity for `coRotatingOrderParam`. -/
theorem coRotatingOrderParam_def (N : Fin 2 → ℕ)
    (θ : ∀ σ : Fin 2, Fin (N σ) → ℝ) (Ω t : ℝ) (σ' : Fin 2) :
    coRotatingOrderParam N θ Ω t σ' =
      Complex.exp (-Complex.I * ((Ω * t : ℝ) : ℂ)) * twoCommunityOrderParam N θ σ' := by
  unfold coRotatingOrderParam
  rfl

/-- Co-rotating order parameter equals the Kuramoto mean field of the co-rotating phases. -/
theorem coRotatingOrderParam_eq_meanField (N : Fin 2 → ℕ)
    (θ : ∀ σ : Fin 2, Fin (N σ) → ℝ) (Ω t : ℝ) (σ' : Fin 2) :
    coRotatingOrderParam N θ Ω t σ' =
      Dynamics.kuramotoMeanField (N σ') (fun j ↦ coRotatingPhase Ω t (θ σ' j)) := by
  rw [coRotatingOrderParam_def, twoCommunityOrderParam_def]
  have hsub : (fun j ↦ coRotatingPhase Ω t (θ σ' j)) = fun j ↦ θ σ' j + (-(Ω * t)) := by
    ext j
    rw [coRotatingPhase_def]
    ring
  rw [hsub, Dynamics.kuramotoMeanField_add_const]
  simp [neg_mul]

/-- Effective complex forcing field $H_\sigma = \sum_{\sigma'=1}^2 K_{\sigma\sigma'} r_{\sigma'}
e^{-i\beta} + \Lambda$ acting on community $\sigma$. -/
noncomputable def twoCommunityCouplingField (K : Fin 2 → Fin 2 → ℝ) (r : Fin 2 → ℂ)
    (β Λ : ℝ) (σ : Fin 2) : ℂ :=
  ∑ σ' : Fin 2, (K σ σ' : ℂ) * r σ' * Complex.exp (-Complex.I * (β : ℂ)) + (Λ : ℂ)

/-- Unfolding identity for `twoCommunityCouplingField`. -/
theorem twoCommunityCouplingField_def (K : Fin 2 → Fin 2 → ℝ) (r : Fin 2 → ℂ)
    (β Λ : ℝ) (σ : Fin 2) :
    twoCommunityCouplingField K r β Λ σ =
      ∑ σ' : Fin 2, (K σ σ' : ℂ) * r σ' * Complex.exp (-Complex.I * (β : ℂ)) + (Λ : ℂ) := by
  unfold twoCommunityCouplingField
  rfl

private lemma sin_eq_half_I_sub_conj (x : ℝ) :
    (Real.sin x : ℂ) =
      (1 / (2 * Complex.I)) * (Complex.exp (Complex.I * (x : ℂ)) -
        starRingEnd ℂ (Complex.exp (Complex.I * (x : ℂ)))) := by
  have hconj : starRingEnd ℂ (Complex.exp (Complex.I * (x : ℂ))) =
      Complex.exp (-Complex.I * (x : ℂ)) := by
    rw [← Complex.exp_conj]
    simp [neg_mul]
  have hcexp : Complex.exp (Complex.I * (x : ℂ)) - Complex.exp (-Complex.I * (x : ℂ)) =
      (2 * Complex.I) * (Real.sin x : ℂ) := by
    have h1 : Complex.exp (Complex.I * (x : ℂ)) =
        (Real.cos x : ℂ) + (Real.sin x : ℂ) * Complex.I := by
      rw [mul_comm, Complex.exp_mul_I]; simp
    have h2 : Complex.exp (-Complex.I * (x : ℂ)) =
        (Real.cos x : ℂ) - (Real.sin x : ℂ) * Complex.I := by
      have : -Complex.I * (x : ℂ) = ((-x : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [this, Complex.exp_mul_I]; simp [sub_eq_add_neg]
    rw [h1, h2]
    ring
  rw [hconj, hcexp]
  have hI : (2 : ℂ) * Complex.I ≠ 0 := by simp [Complex.I_ne_zero]
  field_simp [hI]

private lemma im_of_half_I_sub_conj (z : ℂ) :
    ((1 / (2 * Complex.I)) * (z - starRingEnd ℂ z)).re = z.im ∧
      ((1 / (2 * Complex.I)) * (z - starRingEnd ℂ z)).im = 0 := by
  have h1 : z - starRingEnd ℂ z = (2 * (z.im : ℝ) : ℂ) * Complex.I := by
    apply Complex.ext
    · simp [sub_eq_add_neg]
    · simp [sub_eq_add_neg]
      ring
  have h2 : (1 / (2 * Complex.I)) * (z - starRingEnd ℂ z) = (z.im : ℂ) := by
    rw [h1]
    have hI : (2 : ℂ) * Complex.I ≠ 0 := by simp [Complex.I_ne_zero]
    field_simp [hI]
  rw [h2]
  simp

/-- Exact co-rotating order-parameter reduction: in co-rotating phases
$\psi_{\sigma k}(t) = \theta_{\sigma k}(t) - \Omega t$ with co-rotating order parameters
$\tilde r_{\sigma'}(t) = e^{-i\Omega t} r_{\sigma'}(t)$, the co-rotating phase velocity
$\dot\psi_{\sigma k} = \dot\theta_{\sigma k} - \Omega$ equals
$(\omega_{\sigma k} - \Omega) + \frac{1}{2i}(H_\sigma e^{-i\psi_{\sigma k}} - \mathrm{c.c.})$. -/
theorem twoCommunityKuramotoRHS_eq_complex (N : Fin 2 → ℕ)
    (ω : ∀ σ : Fin 2, Fin (N σ) → ℝ) (K : Fin 2 → Fin 2 → ℝ)
    (β Λ Ω t : ℝ) (θ : ∀ σ : Fin 2, Fin (N σ) → ℝ)
    (σ : Fin 2) (k : Fin (N σ)) :
    ((twoCommunityKuramotoRHS N ω K β Λ Ω t θ σ k - Ω : ℝ) : ℂ) =
      ((ω σ k - Ω : ℝ) : ℂ) +
        (1 / (2 * Complex.I)) *
          (twoCommunityCouplingField K (coRotatingOrderParam N θ Ω t) β Λ σ *
            Complex.exp (-Complex.I * (coRotatingPhase Ω t (θ σ k) : ℂ)) -
            starRingEnd ℂ (twoCommunityCouplingField K (coRotatingOrderParam N θ Ω t) β Λ σ *
              Complex.exp (-Complex.I * (coRotatingPhase Ω t (θ σ k) : ℂ)))) := by
  set ψ : ∀ τ : Fin 2, Fin (N τ) → ℝ := fun τ j ↦ coRotatingPhase Ω t (θ τ j)
  have hψ_eq : coRotatingPhase Ω t (θ σ k) = ψ σ k := rfl
  rw [hψ_eq]
  have hangle : ∀ (σ' : Fin 2) (j : Fin (N σ')),
      θ σ' j - θ σ k - β = ψ σ' j - ψ σ k - β := by
    intro σ' j
    simp only [ψ, coRotatingPhase_def]
    ring
  have hdrive : Ω * t - θ σ k = -ψ σ k := by
    simp only [ψ, coRotatingPhase_def]
    ring
  have hr : ∀ σ', coRotatingOrderParam N θ Ω t σ' =
      ((N σ' : ℝ)⁻¹ : ℂ) * ∑ j : Fin (N σ'), Complex.exp (Complex.I * (ψ σ' j : ℂ)) := by
    intro σ'
    rw [coRotatingOrderParam_eq_meanField, Dynamics.kuramotoMeanField_def]
  have hsum_sin : ∀ σ' : Fin 2,
      ((∑ j : Fin (N σ'), Real.sin (θ σ' j - θ σ k - β) : ℝ) : ℂ) =
        (1 / (2 * Complex.I)) *
          ((∑ j : Fin (N σ'), Complex.exp (Complex.I * (ψ σ' j : ℂ))) *
            Complex.exp (-Complex.I * (β : ℂ)) *
            Complex.exp (-Complex.I * (ψ σ k : ℂ)) -
          starRingEnd ℂ ((∑ j : Fin (N σ'), Complex.exp (Complex.I * (ψ σ' j : ℂ))) *
            Complex.exp (-Complex.I * (β : ℂ)) *
            Complex.exp (-Complex.I * (ψ σ k : ℂ)))) := by
    intro σ'
    rw [Complex.ofReal_sum]
    have hterm : ∀ j : Fin (N σ'),
        (Real.sin (θ σ' j - θ σ k - β) : ℂ) =
          (1 / (2 * Complex.I)) *
            (Complex.exp (Complex.I * (ψ σ' j : ℂ)) *
              Complex.exp (-Complex.I * (β : ℂ)) *
              Complex.exp (-Complex.I * (ψ σ k : ℂ)) -
            starRingEnd ℂ (Complex.exp (Complex.I * (ψ σ' j : ℂ)) *
              Complex.exp (-Complex.I * (β : ℂ)) *
              Complex.exp (-Complex.I * (ψ σ k : ℂ)))) := by
      intro j
      rw [hangle σ' j, sin_eq_half_I_sub_conj]
      have hexp : Complex.exp (Complex.I * ((ψ σ' j - ψ σ k - β : ℝ) : ℂ)) =
          Complex.exp (Complex.I * (ψ σ' j : ℂ)) *
            Complex.exp (-Complex.I * (β : ℂ)) *
            Complex.exp (-Complex.I * (ψ σ k : ℂ)) := by
        rw [← Complex.exp_add, ← Complex.exp_add]
        congr 1
        push_cast
        ring
      rw [hexp]
    simp_rw [hterm]
    rw [← Finset.mul_sum, Finset.sum_sub_distrib]
    congr 2
    · rw [← Finset.sum_mul, ← Finset.sum_mul]
    · simp_rw [map_mul]
      rw [← Finset.sum_mul, ← Finset.sum_mul, ← map_sum]
  rw [twoCommunityKuramotoRHS_def, twoCommunityCouplingField_def]
  simp only [Fin.sum_univ_two, div_eq_mul_inv, Complex.ofReal_add, Complex.ofReal_sub,
    Complex.ofReal_mul, Complex.ofReal_inv]
  rw [hsum_sin 0, hsum_sin 1, hdrive, sin_eq_half_I_sub_conj (-ψ σ k)]
  have hexp_neg : Complex.exp (Complex.I * ((-ψ σ k : ℝ) : ℂ)) =
      Complex.exp (-Complex.I * (ψ σ k : ℂ)) := by
    congr 1; push_cast; ring
  rw [hexp_neg, hr 0, hr 1]
  simp only [map_add, map_mul, map_inv₀, Complex.conj_ofReal]
  ring

/-- Counterexample verifying item 1 of `README.md#formalization-notes` (`oa.tex`, eq.
`\label{kured}`, line 13):
with $K = 0$, $\Lambda = 1$, $\Omega = 0$, $\theta_{\sigma k} = -\pi/2$, the true Kuramoto velocity
field gives $\Lambda \sin(\pi/2) = 1$, whereas placing $\Lambda$ inside $\sum_{\sigma'=1}^2$
doubles the external drive to $\sum_{\sigma'=1}^2 \Lambda = 2 \neq 1$. -/
theorem twoCommunityCouplingField_erratum_counterexample :
    twoCommunityKuramotoRHS (fun _ ↦ 1) (fun _ _ ↦ 0) (fun _ _ ↦ 0) 0 1 0 0
      (fun _ _ ↦ -(Real.pi / 2)) 0 0 = 1 ∧
      (((1 / (2 * Complex.I)) *
        ((∑ _σ' : Fin 2, (1 : ℂ)) * Complex.exp (-Complex.I * ((-(Real.pi / 2) : ℝ) : ℂ)) -
          starRingEnd ℂ ((∑ _σ' : Fin 2, (1 : ℂ)) *
            Complex.exp (-Complex.I * ((-(Real.pi / 2) : ℝ) : ℂ))))).re) ≠ 1 := by
  have hexp : Complex.exp (-Complex.I * ((-(Real.pi / 2) : ℝ) : ℂ)) = Complex.I := by
    have h1 : -Complex.I * ((-(Real.pi / 2) : ℝ) : ℂ) = ((Real.pi / 2 : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [h1, Complex.exp_mul_I]
    simp
  constructor
  · simp [twoCommunityKuramotoRHS_def]
  · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
      Nat.cast_ofNat, hexp, Complex.conj_I, map_mul, map_ofNat]
    have hval : ((1 / (2 * Complex.I)) * ((2 : ℂ) * Complex.I - (2 : ℂ) * -Complex.I)).re = 2 := by
      have hI : (2 : ℂ) * Complex.I ≠ 0 := by simp [Complex.I_ne_zero]
      have hsimp : (1 / (2 * Complex.I)) * ((2 : ℂ) * Complex.I - (2 : ℂ) * -Complex.I) =
          (2 : ℂ) := by
        field_simp [hI]
        ring
      rw [hsimp]
      simp
    rw [hval]
    norm_num

/-! ### 2. Continuum Vlasov Equation & Ott-Antonsen Manifold -/

/-- Continuum velocity field $v_\sigma(\omega, \theta) = \omega - \Omega + \frac{1}{2i}
(H_\sigma e^{-i\theta} - \overline{H_\sigma} e^{i\theta})$. -/
noncomputable def continuumVelocity (ω Ω : ℝ) (H : ℂ) (θ : ℝ) : ℝ :=
  ω - Ω + ((1 / (2 * Complex.I)) *
    (H * Complex.exp (-Complex.I * (θ : ℂ)) -
      starRingEnd ℂ (H * Complex.exp (-Complex.I * (θ : ℂ))))).re

/-- Unfolding identity for `continuumVelocity`. -/
theorem continuumVelocity_def (ω Ω : ℝ) (H : ℂ) (θ : ℝ) :
    continuumVelocity ω Ω H θ =
      ω - Ω + ((1 / (2 * Complex.I)) *
        (H * Complex.exp (-Complex.I * (θ : ℂ)) -
          starRingEnd ℂ (H * Complex.exp (-Complex.I * (θ : ℂ))))).re := by
  unfold continuumVelocity
  rfl

/-- Closed-form Ott-Antonsen Poisson-kernel phase density for frequency density $g$,
complex mode parameter $\alpha$ with $\|\alpha\| < 1$, and phase $\theta \in \mathbb{R}$. -/
noncomputable def ottAntonsenDensity (g : ℝ) (α : ℂ) (θ : ℝ) : ℝ :=
  (g / (2 * Real.pi)) *
    (1 + (α * Complex.exp (Complex.I * (θ : ℂ)) /
        (1 - α * Complex.exp (Complex.I * (θ : ℂ)))).re +
      (starRingEnd ℂ α * Complex.exp (-Complex.I * (θ : ℂ)) /
        (1 - starRingEnd ℂ α * Complex.exp (-Complex.I * (θ : ℂ)))).re)

/-- Complex-valued Ott-Antonsen density expression before taking real part. -/
noncomputable def ottAntonsenDensityComplex (g : ℝ) (α : ℂ) (θ : ℝ) : ℂ :=
  ((g / (2 * Real.pi) : ℝ) : ℂ) *
    (1 + α * Complex.exp (Complex.I * (θ : ℂ)) /
        (1 - α * Complex.exp (Complex.I * (θ : ℂ))) +
      starRingEnd ℂ α * Complex.exp (-Complex.I * (θ : ℂ)) /
        (1 - starRingEnd ℂ α * Complex.exp (-Complex.I * (θ : ℂ))))

/-- Unfolding identity for `ottAntonsenDensityComplex`. -/
theorem ottAntonsenDensityComplex_def (g : ℝ) (α : ℂ) (θ : ℝ) :
    ottAntonsenDensityComplex g α θ =
      ((g / (2 * Real.pi) : ℝ) : ℂ) *
        (1 + α * Complex.exp (Complex.I * (θ : ℂ)) /
            (1 - α * Complex.exp (Complex.I * (θ : ℂ))) +
          starRingEnd ℂ α * Complex.exp (-Complex.I * (θ : ℂ)) /
            (1 - starRingEnd ℂ α * Complex.exp (-Complex.I * (θ : ℂ)))) := by
  unfold ottAntonsenDensityComplex
  rfl

private lemma norm_mul_exp_I_lt_one {α : ℂ} (hα : ‖α‖ < 1) (θ : ℝ) :
    ‖α * Complex.exp (Complex.I * (θ : ℂ))‖ < 1 := by
  rw [norm_mul, Complex.norm_exp_I_mul_ofReal, mul_one]
  exact hα

private lemma norm_conj_mul_exp_neg_I_lt_one {α : ℂ} (hα : ‖α‖ < 1) (θ : ℝ) :
    ‖starRingEnd ℂ α * Complex.exp (-Complex.I * (θ : ℂ))‖ < 1 := by
  have hexp : Complex.exp (-Complex.I * (θ : ℂ)) = Complex.exp (Complex.I * ((-θ : ℝ) : ℂ)) := by
    congr 1; push_cast; ring
  rw [norm_mul, RCLike.norm_conj, hexp, Complex.norm_exp_I_mul_ofReal, mul_one]
  exact hα

private lemma hasDerivAt_re_complex {f : ℝ → ℂ} {f' : ℂ} {t : ℝ} (hf : HasDerivAt f f' t) :
    HasDerivAt (fun s ↦ (f s).re) f'.re t := by
  have hc := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hf
  exact hc

private lemma hasDerivAt_im_complex {f : ℝ → ℂ} {f' : ℂ} {t : ℝ} (hf : HasDerivAt f f' t) :
    HasDerivAt (fun s ↦ (f s).im) f'.im t := by
  have hc := Complex.imCLM.hasFDerivAt.comp_hasDerivAt t hf
  exact hc

/-- Fourier series expansion of `ottAntonsenDensityComplex` for $\|\alpha\| < 1$:
$f_\sigma = \frac{g}{2\pi}(1 + \sum_{n=1}^\infty \alpha^n e^{in\theta} + \sum_{n=1}^\infty
\bar\alpha^n e^{-in\theta})$. -/
theorem ottAntonsenDensityComplex_eq_tsum (g : ℝ) {α : ℂ} (hα : ‖α‖ < 1) (θ : ℝ) :
    ottAntonsenDensityComplex g α θ =
      ((g / (2 * Real.pi) : ℝ) : ℂ) *
        (1 + ∑' n : ℕ, (α * Complex.exp (Complex.I * (θ : ℂ))) ^ (n + 1) +
          ∑' n : ℕ, (starRingEnd ℂ α * Complex.exp (-Complex.I * (θ : ℂ))) ^ (n + 1)) := by
  have hz1 : ‖α * Complex.exp (Complex.I * (θ : ℂ))‖ < 1 := norm_mul_exp_I_lt_one hα θ
  have hz2 : ‖starRingEnd ℂ α * Complex.exp (-Complex.I * (θ : ℂ))‖ < 1 :=
    norm_conj_mul_exp_neg_I_lt_one hα θ
  have hs1 : ∑' n : ℕ, (α * Complex.exp (Complex.I * (θ : ℂ))) ^ (n + 1) =
      α * Complex.exp (Complex.I * (θ : ℂ)) / (1 - α * Complex.exp (Complex.I * (θ : ℂ))) := by
    simp_rw [pow_succ']
    rw [tsum_mul_left, tsum_geometric_of_norm_lt_one hz1, div_eq_mul_inv]
  have hs2 : ∑' n : ℕ, (starRingEnd ℂ α * Complex.exp (-Complex.I * (θ : ℂ))) ^ (n + 1) =
      starRingEnd ℂ α * Complex.exp (-Complex.I * (θ : ℂ)) /
        (1 - starRingEnd ℂ α * Complex.exp (-Complex.I * (θ : ℂ))) := by
    simp_rw [pow_succ']
    rw [tsum_mul_left, tsum_geometric_of_norm_lt_one hz2, div_eq_mul_inv]
  rw [ottAntonsenDensityComplex, hs1, hs2]

/-- `ottAntonsenDensity` is the real part of `ottAntonsenDensityComplex`. -/
theorem ottAntonsenDensity_eq_re (g : ℝ) (α : ℂ) (θ : ℝ) :
    ottAntonsenDensity g α θ = (ottAntonsenDensityComplex g α θ).re := by
  rw [ottAntonsenDensity, ottAntonsenDensityComplex, Complex.re_ofReal_mul]
  simp only [Complex.add_re, Complex.one_re, add_assoc]

/-- Poisson-kernel rational formula for `ottAntonsenDensity`:
$f_{\mathrm{OA}}(g, \alpha, \theta) = \frac{g}{2\pi}
\frac{1 - \|\alpha\|^2}{\|1 - \alpha e^{i\theta}\|^2}$. -/
theorem ottAntonsenDensity_eq_poisson (g : ℝ) {α : ℂ} (hα : ‖α‖ < 1) (θ : ℝ) :
    ottAntonsenDensity g α θ =
      (g / (2 * Real.pi)) *
        ((1 - ‖α‖ ^ 2) / ‖1 - α * Complex.exp (Complex.I * (θ : ℂ))‖ ^ 2) := by
  set z : ℂ := α * Complex.exp (Complex.I * (θ : ℂ))
  have hz_norm : ‖z‖ = ‖α‖ := by
    simp [z, Complex.norm_exp_I_mul_ofReal]
  have hz_ne : 1 - z ≠ 0 := by
    intro h0
    have : ‖z‖ = 1 := by
      have : z = 1 := (sub_eq_zero.mp h0).symm
      simp [this]
    linarith [hz_norm]
  have hconj_z : starRingEnd ℂ z = starRingEnd ℂ α * Complex.exp (-Complex.I * (θ : ℂ)) := by
    simp only [z, map_mul, ← Complex.exp_conj]
    congr 2; simp [neg_mul]
  have hident : 1 + z / (1 - z) + starRingEnd ℂ z / (1 - starRingEnd ℂ z) =
      ((1 - Complex.normSq z : ℝ) : ℂ) / ((Complex.normSq (1 - z) : ℝ) : ℂ) := by
    have hconj_ne : 1 - starRingEnd ℂ z ≠ 0 := by
      intro h0
      have h0' : starRingEnd ℂ (1 - z) = 0 := by simp [h0]
      exact hz_ne ((starRingEnd ℂ).injective (by simpa using h0'))
    have hnsq1 : ((Complex.normSq z : ℝ) : ℂ) = z * starRingEnd ℂ z :=
      (Complex.mul_conj z).symm
    have hnsq2 : ((Complex.normSq (1 - z) : ℝ) : ℂ) = (1 - z) * (1 - starRingEnd ℂ z) := by
      rw [← Complex.mul_conj, map_sub, map_one]
    rw [Complex.ofReal_sub, Complex.ofReal_one, hnsq1, hnsq2]
    field_simp [hz_ne, hconj_ne]
    ring
  rw [ottAntonsenDensity_eq_re, ottAntonsenDensityComplex, ← hconj_z, hident]
  rw [Complex.re_ofReal_mul]
  have hre : (((1 - Complex.normSq z : ℝ) : ℂ) / ((Complex.normSq (1 - z) : ℝ) : ℂ)).re =
      (1 - ‖α‖ ^ 2) / ‖1 - z‖ ^ 2 := by
    rw [← Complex.ofReal_div, Complex.ofReal_re, Complex.normSq_eq_norm_sq,
      Complex.normSq_eq_norm_sq, hz_norm]
  rw [hre]

/-- Mode-by-mode algebraic identity: for every $n \ge 1$, the $n$-th Fourier
coefficient of $\partial_t f_\sigma + \partial_\theta(f_\sigma v_\sigma)$ under the Ott-Antonsen
ansatz equals $\frac{g}{2\pi} n \alpha^{n-1} [\dot\alpha + i(\omega - \Omega)\alpha +
\frac{1}{2}(H\alpha^2 - \bar H)]$. -/
theorem ottAntonsen_mode_identity (ω Ω : ℝ) (H α α' : ℂ) (n : ℕ) :
    (((n : ℂ) + 1) * α ^ n * α') +
      (Complex.I * ((ω - Ω : ℝ) : ℂ) * ((n : ℂ) + 1) * α ^ (n + 1)) +
      ((1 / 2 : ℂ) * (H * (((n : ℂ) + 1) * α ^ (n + 2)) -
        starRingEnd ℂ H * (((n : ℂ) + 1) * α ^ n))) =
    ((n : ℂ) + 1) * α ^ n *
      (α' + Complex.I * ((ω - Ω : ℝ) : ℂ) * α +
        (1 / 2 : ℂ) * (H * α ^ 2 - starRingEnd ℂ H)) := by
  ring

/-- Right-hand side of the Ott-Antonsen Riccati ODE:
$\dot\alpha = -i(\omega - \Omega)\alpha - \frac{1}{2}(H \alpha^2 - \bar H)$. -/
noncomputable def ottAntonsenRiccatiRHS (ω Ω : ℝ) (H α : ℂ) : ℂ :=
  -Complex.I * ((ω - Ω : ℝ) : ℂ) * α - (1 / 2 : ℂ) * (H * α ^ 2 - starRingEnd ℂ H)

/-- Unfolding identity for `ottAntonsenRiccatiRHS`. -/
theorem ottAntonsenRiccatiRHS_def (ω Ω : ℝ) (H α : ℂ) :
    ottAntonsenRiccatiRHS ω Ω H α =
      -Complex.I * ((ω - Ω : ℝ) : ℂ) * α - (1 / 2 : ℂ) * (H * α ^ 2 - starRingEnd ℂ H) := by
  unfold ottAntonsenRiccatiRHS
  rfl

/-- Pointwise time and phase derivatives of `ottAntonsenDensity` and
`ottAntonsenDensity * continuumVelocity` along a tangent vector `(α, α')` with `‖α‖ < 1`. -/
theorem ottAntonsen_vlasov_residual_eq (g ω Ω : ℝ) (H : ℂ) {α α' : ℂ} (hα : ‖α‖ < 1) (θ : ℝ) :
    let u : ℂ := Complex.exp (Complex.I * (θ : ℂ))
    HasDerivAt (fun s : ℝ ↦ ottAntonsenDensity g (α + (s : ℂ) * α') θ)
      ((g / (2 * Real.pi)) * (2 * (u / (1 - α * u) ^ 2 * α').re)) 0 ∧
    HasDerivAt (fun φ : ℝ ↦ ottAntonsenDensity g α φ * continuumVelocity ω Ω H φ)
      ((g / (2 * Real.pi)) *
        (2 * (u / (1 - α * u) ^ 2 * (-ottAntonsenRiccatiRHS ω Ω H α)).re)) θ := by
  intro u
  have hu_conj : starRingEnd ℂ u = Complex.exp (-Complex.I * (θ : ℂ)) := by
    simp only [u, ← Complex.exp_conj]
    congr 1; simp [neg_mul]
  have hu_inv : u⁻¹ = starRingEnd ℂ u := by
    rw [hu_conj, ← Complex.exp_neg]
    congr 1; ring
  have hz_ne : 1 - α * u ≠ 0 := by
    intro h0
    have hnorm := norm_mul_exp_I_lt_one hα θ
    have : α * u = 1 := (sub_eq_zero.mp h0).symm
    rw [this, norm_one] at hnorm
    exact lt_irrefl 1 hnorm
  have hcz_ne : 1 - starRingEnd ℂ α * starRingEnd ℂ u ≠ 0 := by
    intro h0
    have h0' : starRingEnd ℂ (1 - α * u) = 0 := by simp [h0]
    exact hz_ne ((starRingEnd ℂ).injective (by simpa using h0'))
  constructor
  · have hd1 : HasDerivAt (fun s : ℝ ↦ 1 - (α + (s : ℂ) * α') * u) (-α' * u) 0 := by
      have h0 : HasDerivAt (fun s : ℝ ↦ (s : ℂ)) 1 0 := Complex.ofRealCLM.hasDerivAt
      simpa using ((h0.mul_const α').const_add α |>.mul_const u).const_sub 1
    have hd2 : HasDerivAt
        (fun s : ℝ ↦ 1 - starRingEnd ℂ (α + (s : ℂ) * α') * starRingEnd ℂ u)
        (-starRingEnd ℂ α' * starRingEnd ℂ u) 0 := by
      have h0 : HasDerivAt (fun s : ℝ ↦ (s : ℂ)) 1 0 := Complex.ofRealCLM.hasDerivAt
      have hc : HasDerivAt (fun s : ℝ ↦ starRingEnd ℂ (α + (s : ℂ) * α'))
          (starRingEnd ℂ α') 0 := by
        have hlin : (fun s : ℝ ↦ starRingEnd ℂ (α + (s : ℂ) * α')) =
            fun s : ℝ ↦ starRingEnd ℂ α + (s : ℂ) * starRingEnd ℂ α' := by
          ext s; simp
        rw [hlin]
        simpa using (h0.mul_const (starRingEnd ℂ α')).const_add (starRingEnd ℂ α)
      simpa using (hc.mul_const (starRingEnd ℂ u)).const_sub 1
    have hq1 : HasDerivAt
        (fun s : ℝ ↦ (α + (s : ℂ) * α') * u / (1 - (α + (s : ℂ) * α') * u))
        (u / (1 - α * u) ^ 2 * α') 0 := by
      have hnum : HasDerivAt (fun s : ℝ ↦ (α + (s : ℂ) * α') * u) (α' * u) 0 := by
        have h0 : HasDerivAt (fun s : ℝ ↦ (s : ℂ)) 1 0 := Complex.ofRealCLM.hasDerivAt
        simpa using ((h0.mul_const α').const_add α).mul_const u
      have hdiv := hnum.div hd1 (by simpa using hz_ne)
      convert hdiv using 1
      simp only [ofReal_zero, zero_mul, add_zero]
      field_simp [hz_ne]
      ring
    have hq2 : HasDerivAt
        (fun s : ℝ ↦ starRingEnd ℂ (α + (s : ℂ) * α') * starRingEnd ℂ u /
          (1 - starRingEnd ℂ (α + (s : ℂ) * α') * starRingEnd ℂ u))
        (starRingEnd ℂ (u / (1 - α * u) ^ 2 * α')) 0 := by
      have hnum : HasDerivAt
          (fun s : ℝ ↦ starRingEnd ℂ (α + (s : ℂ) * α') * starRingEnd ℂ u)
          (starRingEnd ℂ α' * starRingEnd ℂ u) 0 := by
        have h0 : HasDerivAt (fun s : ℝ ↦ (s : ℂ)) 1 0 := Complex.ofRealCLM.hasDerivAt
        have hc : HasDerivAt (fun s : ℝ ↦ starRingEnd ℂ (α + (s : ℂ) * α'))
            (starRingEnd ℂ α') 0 := by
          have hlin : (fun s : ℝ ↦ starRingEnd ℂ (α + (s : ℂ) * α')) =
              fun s : ℝ ↦ starRingEnd ℂ α + (s : ℂ) * starRingEnd ℂ α' := by
            ext s; simp
          rw [hlin]
          simpa using (h0.mul_const (starRingEnd ℂ α')).const_add (starRingEnd ℂ α)
        simpa using hc.mul_const (starRingEnd ℂ u)
      have hdiv := hnum.div hd2 (by simpa using hcz_ne)
      convert hdiv using 1
      simp only [ofReal_zero, zero_mul, add_zero, map_div₀, map_mul]
      have hsq : starRingEnd ℂ ((1 - α * u) ^ 2) = (1 - starRingEnd ℂ α * starRingEnd ℂ u) ^ 2 := by
        simp
      rw [hsq]
      field_simp [hcz_ne]
      ring
    have hfn : (fun s : ℝ ↦ ottAntonsenDensity g (α + (s : ℂ) * α') θ) =
        fun s : ℝ ↦ (g / (2 * Real.pi)) *
          (1 + ((α + (s : ℂ) * α') * u / (1 - (α + (s : ℂ) * α') * u)).re +
            (starRingEnd ℂ (α + (s : ℂ) * α') * starRingEnd ℂ u /
              (1 - starRingEnd ℂ (α + (s : ℂ) * α') * starRingEnd ℂ u)).re) := by
      ext s
      simp [ottAntonsenDensity, u, hu_conj]
    have hadd1 := (hasDerivAt_re_complex hq1).const_add (1 : ℝ)
    have hadd2 := HasDerivAt.add hadd1 (hasDerivAt_re_complex hq2)
    have hinner : HasDerivAt
        (fun s : ℝ ↦ 1 + ((α + (s : ℂ) * α') * u / (1 - (α + (s : ℂ) * α') * u)).re +
          (starRingEnd ℂ (α + (s : ℂ) * α') * starRingEnd ℂ u /
            (1 - starRingEnd ℂ (α + (s : ℂ) * α') * starRingEnd ℂ u)).re)
        ((u / (1 - α * u) ^ 2 * α').re +
          (starRingEnd ℂ (u / (1 - α * u) ^ 2 * α')).re) 0 := by
      exact hadd2
    have hsum := hinner.const_mul (g / (2 * Real.pi))
    rw [hfn]
    convert hsum using 2
    simp only [Complex.conj_re]
    ring
  · have hu_deriv : HasDerivAt (fun φ : ℝ ↦ Complex.exp (Complex.I * (φ : ℂ)))
        (Complex.I * u) θ := by
      have h0 : HasDerivAt (fun φ : ℝ ↦ Complex.I * (φ : ℂ)) (Complex.I * 1) θ :=
        (Complex.ofRealCLM.hasDerivAt).const_mul Complex.I
      simpa [u, mul_comm] using h0.cexp
    have hcu_deriv : HasDerivAt (fun φ : ℝ ↦ Complex.exp (-Complex.I * (φ : ℂ)))
        (-Complex.I * starRingEnd ℂ u) θ := by
      have h0 : HasDerivAt (fun φ : ℝ ↦ -Complex.I * (φ : ℂ)) (-Complex.I * 1) θ :=
        (Complex.ofRealCLM.hasDerivAt).const_mul (-Complex.I)
      simpa [hu_conj, mul_comm] using h0.cexp
    have hf_deriv : HasDerivAt (fun φ : ℝ ↦ ottAntonsenDensity g α φ)
        ((g / (2 * Real.pi)) *
          (2 * (u / (1 - α * u) ^ 2 * (Complex.I * α)).re)) θ := by
      have hd1 : HasDerivAt (fun φ : ℝ ↦ 1 - α * Complex.exp (Complex.I * (φ : ℂ)))
          (-(α * (Complex.I * u))) θ :=
        (hu_deriv.const_mul α).const_sub 1
      have hd2 : HasDerivAt
          (fun φ : ℝ ↦ 1 - starRingEnd ℂ α * Complex.exp (-Complex.I * (φ : ℂ)))
          (-(starRingEnd ℂ α * (-Complex.I * starRingEnd ℂ u))) θ :=
        (hcu_deriv.const_mul (starRingEnd ℂ α)).const_sub 1
      have hq1 : HasDerivAt
          (fun φ : ℝ ↦ α * Complex.exp (Complex.I * (φ : ℂ)) /
            (1 - α * Complex.exp (Complex.I * (φ : ℂ))))
          (u / (1 - α * u) ^ 2 * (Complex.I * α)) θ := by
        convert (hu_deriv.const_mul α).div hd1 hz_ne using 1
        dsimp only [u]
        field_simp [hz_ne]
        ring
      have hq2 : HasDerivAt
          (fun φ : ℝ ↦ starRingEnd ℂ α * Complex.exp (-Complex.I * (φ : ℂ)) /
            (1 - starRingEnd ℂ α * Complex.exp (-Complex.I * (φ : ℂ))))
          (starRingEnd ℂ (u / (1 - α * u) ^ 2 * (Complex.I * α))) θ := by
        have hcz_ne' : 1 - starRingEnd ℂ α * Complex.exp (-Complex.I * (θ : ℂ)) ≠ 0 := by
          rw [← hu_conj]; exact hcz_ne
        convert (hcu_deriv.const_mul (starRingEnd ℂ α)).div hd2 hcz_ne' using 1
        rw [← hu_conj]
        simp only [map_div₀, map_mul, Complex.conj_I]
        have hsq :
            starRingEnd ℂ ((1 - α * u) ^ 2) = (1 - starRingEnd ℂ α * starRingEnd ℂ u) ^ 2 := by
          simp
        rw [hsq]
        field_simp [hcz_ne]
        ring
      have hfn : (fun φ : ℝ ↦ ottAntonsenDensity g α φ) =
          fun φ : ℝ ↦ (g / (2 * Real.pi)) *
            (1 + (α * Complex.exp (Complex.I * (φ : ℂ)) /
                (1 - α * Complex.exp (Complex.I * (φ : ℂ)))).re +
              (starRingEnd ℂ α * Complex.exp (-Complex.I * (φ : ℂ)) /
                (1 - starRingEnd ℂ α * Complex.exp (-Complex.I * (φ : ℂ)))).re) := by
        ext φ; simp [ottAntonsenDensity]
      have hadd1 := (hasDerivAt_re_complex hq1).const_add (1 : ℝ)
      have hadd2 := HasDerivAt.add hadd1 (hasDerivAt_re_complex hq2)
      have hinner : HasDerivAt
          (fun φ : ℝ ↦ 1 + (α * Complex.exp (Complex.I * (φ : ℂ)) /
              (1 - α * Complex.exp (Complex.I * (φ : ℂ)))).re +
            (starRingEnd ℂ α * Complex.exp (-Complex.I * (φ : ℂ)) /
              (1 - starRingEnd ℂ α * Complex.exp (-Complex.I * (φ : ℂ)))).re)
          ((u / (1 - α * u) ^ 2 * (Complex.I * α)).re +
            (starRingEnd ℂ (u / (1 - α * u) ^ 2 * (Complex.I * α))).re) θ := by
        exact hadd2
      rw [hfn]
      convert hinner.const_mul (g / (2 * Real.pi)) using 2
      simp only [Complex.conj_re]
      ring
    have hv_re : ∀ φ : ℝ, continuumVelocity ω Ω H φ =
        ω - Ω + (H * Complex.exp (-Complex.I * (φ : ℂ))).im := by
      intro φ
      rw [continuumVelocity_def,
        (im_of_half_I_sub_conj (H * Complex.exp (-Complex.I * (φ : ℂ)))).1]
    have hv_deriv : HasDerivAt (fun φ : ℝ ↦ continuumVelocity ω Ω H φ)
        ((-Complex.I * (H * starRingEnd ℂ u)).im) θ := by
      have hfn : (fun φ : ℝ ↦ continuumVelocity ω Ω H φ) =
          fun φ : ℝ ↦ ω - Ω + (H * Complex.exp (-Complex.I * (φ : ℂ))).im :=
        funext hv_re
      rw [hfn]
      have hprod : HasDerivAt (fun φ : ℝ ↦ H * Complex.exp (-Complex.I * (φ : ℂ)))
          (-Complex.I * (H * starRingEnd ℂ u)) θ := by
        convert hcu_deriv.const_mul H using 1
        ring
      simpa using (hasDerivAt_im_complex hprod).const_add (ω - Ω)
    have hprod_deriv := hf_deriv.mul hv_deriv
    have hre_f : ottAntonsenDensity g α θ =
        (g / (2 * Real.pi)) *
          ((1 + α * u / (1 - α * u) + starRingEnd ℂ α * starRingEnd ℂ u /
            (1 - starRingEnd ℂ α * starRingEnd ℂ u)).re) := by
      simp [ottAntonsenDensity, u, hu_conj, add_assoc]
    have h_alg :
        (2 * (u / (1 - α * u) ^ 2 * (Complex.I * α)).re) *
            (ω - Ω + (H * starRingEnd ℂ u).im) +
          (1 + α * u / (1 - α * u) + starRingEnd ℂ α * starRingEnd ℂ u /
            (1 - starRingEnd ℂ α * starRingEnd ℂ u)).re *
            ((-Complex.I * (H * starRingEnd ℂ u)).im) =
        2 * (u / (1 - α * u) ^ 2 * (-ottAntonsenRiccatiRHS ω Ω H α)).re := by
      have him_eq : ∀ w : ℂ, (w.im : ℂ) = (w - starRingEnd ℂ w) / (2 * Complex.I) := by
        intro w
        apply Complex.ext
        · simp [div_eq_mul_inv]
          ring
        · simp [div_eq_mul_inv]
      have hre_eq : ∀ w : ℂ, (w.re : ℂ) = (w + starRingEnd ℂ w) / 2 := by
        intro w
        apply Complex.ext <;> simp
      have hid :
          (2 * ((u / (1 - α * u) ^ 2 * (Complex.I * α)).re : ℂ)) *
              (((ω - Ω : ℝ) : ℂ) + (((H * u⁻¹) : ℂ).im : ℂ)) +
            (((1 + α * u / (1 - α * u) + starRingEnd ℂ α * u⁻¹ /
              (1 - starRingEnd ℂ α * u⁻¹)).re : ℂ)) *
              ((((-Complex.I * (H * u⁻¹)) : ℂ).im : ℂ)) =
          2 * ((u / (1 - α * u) ^ 2 *
            (-ottAntonsenRiccatiRHS ω Ω H α)).re : ℂ) := by
        have hu_inv_div : u⁻¹ = 1 / u := inv_eq_one_div u
        have hcu_div : starRingEnd ℂ u = 1 / u := hu_inv.symm.trans hu_inv_div
        rw [hu_inv_div, hre_eq, hre_eq, him_eq, him_eq, hre_eq, ottAntonsenRiccatiRHS_def]
        simp only [map_div₀, map_sub, map_add, map_one, map_mul, map_neg, map_ofNat,
          Complex.conj_I, Complex.conj_ofReal, map_pow, RingHomCompTriple.comp_apply,
          RingHom.id_apply, hcu_div, one_div_one_div]
        set d1 : ℂ := 1 - α * u
        have hd1 : d1 ≠ 0 := hz_ne
        have hI : Complex.I ≠ 0 := Complex.I_ne_zero
        have h2 : (2 : ℂ) ≠ 0 := two_ne_zero
        have hu_ne : u ≠ 0 := Complex.exp_ne_zero _
        have hcz1 : u - starRingEnd ℂ α ≠ 0 := by
          intro h0
          have h' : (u - starRingEnd ℂ α) * u⁻¹ = 0 := by rw [h0, zero_mul]
          rw [sub_mul, mul_inv_cancel₀ hu_ne, hu_inv] at h'
          exact hcz_ne h'
        field_simp [hd1, hcz1, hI, h2, hu_ne]
        dsimp only [d1]
        ring
      have hid' :
          ((2 * (u / (1 - α * u) ^ 2 * (Complex.I * α)).re *
              (ω - Ω + (H * u⁻¹).im) +
            (1 + α * u / (1 - α * u) + starRingEnd ℂ α * u⁻¹ /
              (1 - starRingEnd ℂ α * u⁻¹)).re *
              (-Complex.I * (H * u⁻¹)).im : ℝ) : ℂ) =
          ((2 * (u / (1 - α * u) ^ 2 * (-ottAntonsenRiccatiRHS ω Ω H α)).re : ℝ) : ℂ) := by
        simpa [Complex.ofReal_sub, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_ofNat]
          using hid
      rw [← hu_inv]
      exact Complex.ofReal_injective hid'
    have heq_deriv :
        (g / (2 * Real.pi)) * (2 * (u / (1 - α * u) ^ 2 * (Complex.I * α)).re) *
            continuumVelocity ω Ω H θ +
          ottAntonsenDensity g α θ * (-Complex.I * (H * starRingEnd ℂ u)).im =
        (g / (2 * Real.pi)) *
          (2 * (u / (1 - α * u) ^ 2 * (-ottAntonsenRiccatiRHS ω Ω H α)).re) := by
      rw [hre_f, hv_re θ, ← hu_conj]
      calc
        (g / (2 * Real.pi)) * (2 * (u / (1 - α * u) ^ 2 * (Complex.I * α)).re) *
            (ω - Ω + (H * starRingEnd ℂ u).im) +
          (g / (2 * Real.pi)) *
            (1 + α * u / (1 - α * u) + starRingEnd ℂ α * starRingEnd ℂ u /
              (1 - starRingEnd ℂ α * starRingEnd ℂ u)).re *
            (-Complex.I * (H * starRingEnd ℂ u)).im
          = (g / (2 * Real.pi)) *
              ((2 * (u / (1 - α * u) ^ 2 * (Complex.I * α)).re) *
                (ω - Ω + (H * starRingEnd ℂ u).im) +
              (1 + α * u / (1 - α * u) + starRingEnd ℂ α * starRingEnd ℂ u /
                (1 - starRingEnd ℂ α * starRingEnd ℂ u)).re *
                (-Complex.I * (H * starRingEnd ℂ u)).im) := by ring
        _ = (g / (2 * Real.pi)) *
              (2 * (u / (1 - α * u) ^ 2 * (-ottAntonsenRiccatiRHS ω Ω H α)).re) := by
            rw [h_alg]
    rw [heq_deriv] at hprod_deriv
    exact hprod_deriv

/-- Equivalence (`\label{5}` $\iff$ `\label{1e}`): for $g \neq 0$ and $\|\alpha\| < 1$, the
Ott-Antonsen density solves the Vlasov continuity equation for every $\theta \in \mathbb{R}$ if and
only if $\alpha' = \mathcal{R}(\omega, \Omega, H, \alpha)$. -/
theorem ottAntonsen_vlasov_iff_riccati {g : ℝ} (hg : g ≠ 0) (ω Ω : ℝ) (H : ℂ)
    {α α' : ℂ} (hα : ‖α‖ < 1) :
    (∀ θ : ℝ,
      (g / (2 * Real.pi)) *
        (2 * (Complex.exp (Complex.I * (θ : ℂ)) /
          (1 - α * Complex.exp (Complex.I * (θ : ℂ))) ^ 2 *
          (α' - ottAntonsenRiccatiRHS ω Ω H α)).re) = 0) ↔
    α' = ottAntonsenRiccatiRHS ω Ω H α := by
  constructor
  · intro hall
    set d : ℂ := α' - ottAntonsenRiccatiRHS ω Ω H α
    have hcoeff : g / (2 * Real.pi) ≠ 0 :=
      div_ne_zero hg (mul_ne_zero two_ne_zero Real.pi_ne_zero)
    have hre0 : ∀ θ : ℝ,
        (Complex.exp (Complex.I * (θ : ℂ)) /
          (1 - α * Complex.exp (Complex.I * (θ : ℂ))) ^ 2 * d).re = 0 := by
      intro θ
      have h := hall θ
      have : 2 * (Complex.exp (Complex.I * (θ : ℂ)) /
          (1 - α * Complex.exp (Complex.I * (θ : ℂ))) ^ 2 * d).re = 0 :=
        (mul_eq_zero.mp h).resolve_left hcoeff
      linarith
    have h1m_sq : 0 < 1 - Complex.normSq α := by
      rw [Complex.normSq_eq_norm_sq]
      nlinarith [norm_nonneg α]
    have h_pair_zero : ∀ u : ℂ, ‖u‖ = 1 →
        (u / (1 - α * u) ^ 2 * d).re = 0 →
        ((-u) / (1 - α * (-u)) ^ 2 * d).re = 0 →
        d ≠ 0 → (α * u).im = 0 := by
      intro u hu hpos_re hneg_re hnz
      have hz1 : 1 - α * u ≠ 0 := by
        intro h
        have h1 : α * u = 1 := (sub_eq_zero.mp h).symm
        have h2 := congrArg norm h1
        rw [norm_mul, hu, mul_one, norm_one] at h2
        linarith
      have hz2 : 1 + α * u ≠ 0 := by
        intro h
        have h1 : α * u = -1 := eq_neg_of_add_eq_zero_left (by linear_combination h)
        have h2 := congrArg norm h1
        rw [norm_mul, hu, mul_one, norm_neg, norm_one] at h2
        linarith
      set w1 : ℂ := u / (1 - α * u) ^ 2 * d
      set w2 : ℂ := (-u) / (1 - α * (-u)) ^ 2 * d
      have hu0 : u ≠ 0 := by
        intro h; rw [h, norm_zero] at hu; norm_num at hu
      have hquot_eq : w1 / w2 = -((1 + α * u) / (1 - α * u)) ^ 2 := by
        dsimp [w1, w2]
        have heq1 : 1 - α * (-u) = 1 + α * u := by ring
        rw [heq1]
        field_simp [hz1, hz2, hu0, hnz]
      have hquot_im : (w1 / w2).im = 0 := by
        rw [Complex.div_im, hpos_re, hneg_re]
        simp
      rw [hquot_eq, Complex.neg_im, neg_eq_zero] at hquot_im
      set q : ℂ := (1 + α * u) / (1 - α * u)
      have hq_sq : (q ^ 2).im = 2 * q.re * q.im := by
        simp only [sq, Complex.mul_im]; ring
      have hnsq_au : Complex.normSq (α * u) = Complex.normSq α := by
        rw [Complex.normSq_mul, Complex.normSq_eq_norm_sq (z := u), hu]
        simp [Complex.normSq_eq_norm_sq]
      have hq_re : q.re = (1 - Complex.normSq α) / Complex.normSq (1 - α * u) := by
        dsimp [q]
        rw [Complex.div_re, ← hnsq_au]
        simp [Complex.normSq_apply]
        ring
      have hq_im : q.im = 2 * (α * u).im / Complex.normSq (1 - α * u) := by
        dsimp [q]
        rw [Complex.div_im]
        simp
        ring
      have hpos_den : 0 < Complex.normSq (1 - α * u) := Complex.normSq_pos.mpr hz1
      have hq_re_pos : 0 < q.re := by
        rw [hq_re]
        exact div_pos h1m_sq hpos_den
      rw [hq_sq] at hquot_im
      have hq_im_zero : q.im = 0 := by
        rcases mul_eq_zero.mp hquot_im with h | h
        · exfalso; linarith
        · exact h
      rw [hq_im, div_eq_zero_iff] at hq_im_zero
      rcases hq_im_zero with h2im | hden0
      · linarith
      · exfalso; linarith
    by_contra hd_ne
    have hnz : d ≠ 0 := sub_ne_zero.mpr hd_ne
    have h0 := hre0 0
    have hpi := hre0 Real.pi
    have hpi2 := hre0 (Real.pi / 2)
    have hnpi2 := hre0 (-(Real.pi / 2))
    have hu0 : Complex.exp (Complex.I * ((0 : ℝ) : ℂ)) = 1 := by simp
    have hupi : Complex.exp (Complex.I * (Real.pi : ℂ)) = -1 := by
      rw [mul_comm, Complex.exp_mul_I]; simp
    have hupi2 : Complex.exp (Complex.I * ((Real.pi / 2 : ℝ) : ℂ)) = Complex.I := by
      rw [mul_comm, Complex.exp_mul_I]; simp
    have hunpi2 : Complex.exp (Complex.I * ((-(Real.pi / 2) : ℝ) : ℂ)) = -Complex.I := by
      rw [mul_comm, Complex.exp_mul_I]; simp
    rw [hu0] at h0
    rw [hupi] at hpi
    rw [hupi2] at hpi2
    rw [hunpi2] at hnpi2
    have him_zero : α.im = 0 := by
      have h := h_pair_zero 1 (by simp) h0 (by simpa using hpi) hnz
      simpa using h
    have hre_zero : α.re = 0 := by
      have h := h_pair_zero Complex.I (by simp) hpi2 (by simpa using hnpi2) hnz
      simpa using h
    have hα0 : α = 0 := Complex.ext hre_zero him_zero
    subst hα0
    simp only [zero_mul, sub_zero, one_pow, div_one, one_mul] at h0 hpi2
    have hdim : d.im = 0 := by
      simpa using hpi2
    exact hnz (Complex.ext h0 hdim)
  · intro heq θ
    rw [heq, sub_self, mul_zero, Complex.zero_re, mul_zero, mul_zero]

/-- Combined Vlasov continuity equation along a $C^1$ curve $\alpha : \mathbb{R} \to \mathbb{C}$
with $\|\alpha(t)\| < 1$: the PDE residual $\partial_t f_{\mathrm{OA}}(t,\theta) +
\partial_\theta(f_{\mathrm{OA}}(t,\theta) v(\theta))$ vanishes identically in $\theta$ iff
$\alpha'(t) = \mathcal{R}(\omega, \Omega, H, \alpha(t))$. -/
theorem ottAntonsen_vlasov_pde_iff_riccati {g : ℝ} (hg : g ≠ 0) (ω Ω : ℝ) (H : ℂ)
    {α : ℝ → ℂ} {α' : ℂ} {t : ℝ} (hα_norm : ‖α t‖ < 1)
    (hα_deriv : HasDerivAt α α' t) :
    (∀ θ : ℝ, ∃ dt dθ : ℝ,
      HasDerivAt (fun s ↦ ottAntonsenDensity g (α s) θ) dt t ∧
      HasDerivAt (fun φ ↦ ottAntonsenDensity g (α t) φ * continuumVelocity ω Ω H φ) dθ θ ∧
      dt + dθ = 0) ↔
    α' = ottAntonsenRiccatiRHS ω Ω H (α t) := by
  have hres : ∀ θ : ℝ,
      HasDerivAt (fun s ↦ ottAntonsenDensity g (α s) θ)
        ((g / (2 * Real.pi)) *
          (2 * (Complex.exp (Complex.I * (θ : ℂ)) /
            (1 - α t * Complex.exp (Complex.I * (θ : ℂ))) ^ 2 * α').re)) t := by
    intro θ
    set u : ℂ := Complex.exp (Complex.I * (θ : ℂ))
    have hz_ne : 1 - α t * u ≠ 0 := by
      intro h0
      have hn := norm_mul_exp_I_lt_one hα_norm θ
      have : α t * u = 1 := (sub_eq_zero.mp h0).symm
      rw [this, norm_one] at hn
      exact lt_irrefl 1 hn
    have hu_conj : starRingEnd ℂ u = Complex.exp (-Complex.I * (θ : ℂ)) := by
      simp only [u, ← Complex.exp_conj]; congr 1; simp [neg_mul]
    have hq1 : HasDerivAt (fun z : ℂ ↦ z * u / (1 - z * u))
        (u / (1 - α t * u) ^ 2) (α t) := by
      have hd1 : HasDerivAt (fun z : ℂ ↦ 1 - z * u) (-u) (α t) := by
        simpa using ((hasDerivAt_id (α t)).mul_const u).const_sub 1
      have hnum : HasDerivAt (fun z : ℂ ↦ z * u) u (α t) := by
        simpa using (hasDerivAt_id (α t)).mul_const u
      have hdiv := hnum.div hd1 hz_ne
      convert hdiv using 1
      field_simp [hz_ne]; ring
    have hq1_r := hq1.hasFDerivAt.restrictScalars ℝ
    have hre1 : HasFDerivAt
        (fun z : ℂ ↦ (z * u / (1 - z * u)).re)
        (Complex.reCLM.comp (ContinuousLinearMap.restrictScalars ℝ
          (ContinuousLinearMap.toSpanSingleton ℂ (u / (1 - α t * u) ^ 2)))) (α t) :=
      Complex.reCLM.hasFDerivAt.comp (α t) hq1_r
    have hre2 : HasFDerivAt
        (fun z : ℂ ↦ (starRingEnd ℂ z * starRingEnd ℂ u /
          (1 - starRingEnd ℂ z * starRingEnd ℂ u)).re)
        (Complex.reCLM.comp (ContinuousLinearMap.restrictScalars ℝ
          (ContinuousLinearMap.toSpanSingleton ℂ (u / (1 - α t * u) ^ 2)))) (α t) := by
      have heq : (fun z : ℂ ↦ (starRingEnd ℂ z * starRingEnd ℂ u /
          (1 - starRingEnd ℂ z * starRingEnd ℂ u)).re) =
          fun z : ℂ ↦ (z * u / (1 - z * u)).re := by
        ext z
        rw [← Complex.conj_re]
        simp [map_div₀, map_sub, map_one, map_mul]
      rw [heq]; exact hre1
    have hadd := ((hasFDerivAt_const (1 : ℝ) (α t)).add hre1).add hre2
    have htot := hadd.const_mul (g / (2 * Real.pi))
    have hd_comp := htot.comp_hasDerivAt t hα_deriv
    have hcomp_eq :
        ((fun y : ℂ ↦ (g / (2 * Real.pi)) *
            (((fun _ : ℂ ↦ (1 : ℝ)) + (fun z : ℂ ↦ (z * u / (1 - z * u)).re) +
              (fun z : ℂ ↦ (starRingEnd ℂ z * starRingEnd ℂ u /
                (1 - starRingEnd ℂ z * starRingEnd ℂ u)).re)) y)) ∘ α) =
          fun s : ℝ ↦ ottAntonsenDensity g (α s) θ := by
      ext s
      simp [ottAntonsenDensity, u, hu_conj]
    rw [hcomp_eq] at hd_comp
    convert hd_comp using 1
    simp [ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul]
    ring
  constructor
  · intro hall
    refine (ottAntonsen_vlasov_iff_riccati (g := g) hg ω Ω H hα_norm).mp fun θ ↦ ?_
    obtain ⟨dt, dθ, hdt, hdθ, hsum⟩ := hall θ
    have hdt_eq : dt = (g / (2 * Real.pi)) *
        (2 * (Complex.exp (Complex.I * (θ : ℂ)) /
          (1 - α t * Complex.exp (Complex.I * (θ : ℂ))) ^ 2 * α').re) :=
      hdt.unique (hres θ)
    have hdθ_eq : dθ = (g / (2 * Real.pi)) *
        (2 * (Complex.exp (Complex.I * (θ : ℂ)) /
          (1 - α t * Complex.exp (Complex.I * (θ : ℂ))) ^ 2 *
          (-ottAntonsenRiccatiRHS ω Ω H (α t))).re) :=
      hdθ.unique (ottAntonsen_vlasov_residual_eq (α' := α') g ω Ω H hα_norm θ).2
    rw [hdt_eq, hdθ_eq] at hsum
    simpa [mul_sub, sub_eq_add_neg, mul_add] using hsum
  · intro heq θ
    refine ⟨_, _, hres θ,
      (ottAntonsen_vlasov_residual_eq (α' := α') g ω Ω H hα_norm θ).2, ?_⟩
    rw [heq]
    simp only [mul_neg, Complex.neg_re]
    ring

/-- Unit-circle and unit-disk invariance along the Ott-Antonsen Riccati ODE:
$\frac{d}{dt}(1 - \|\alpha(t)\|^2) = -(1 - \|\alpha(t)\|^2)\mathrm{Re}(H(t)\alpha(t))$. -/
theorem ottAntonsen_norm_sq_deriv {α : ℝ → ℂ} {H : ℝ → ℂ} (ω Ω : ℝ)
    {t : ℝ} (hα : HasDerivAt α (ottAntonsenRiccatiRHS ω Ω (H t) (α t)) t) :
    HasDerivAt (fun s ↦ 1 - Complex.normSq (α s))
      (-(1 - Complex.normSq (α t)) * (H t * α t).re) t := by
  have hnsq : HasDerivAt (fun s ↦ Complex.normSq (α s))
      (2 * (starRingEnd ℂ (α t) * ottAntonsenRiccatiRHS ω Ω (H t) (α t)).re) t := by
    have hconj_deriv : HasDerivAt (fun s ↦ starRingEnd ℂ (α s))
        (starRingEnd ℂ (ottAntonsenRiccatiRHS ω Ω (H t) (α t))) t :=
      Complex.conjCLE.hasFDerivAt.comp_hasDerivAt t hα
    have hmul : HasDerivAt (fun s ↦ α s * starRingEnd ℂ (α s))
        (ottAntonsenRiccatiRHS ω Ω (H t) (α t) * starRingEnd ℂ (α t) +
          α t * starRingEnd ℂ (ottAntonsenRiccatiRHS ω Ω (H t) (α t))) t :=
      hα.mul hconj_deriv
    have hre : (fun s ↦ Complex.normSq (α s)) = fun s ↦ (α s * starRingEnd ℂ (α s)).re := by
      ext s
      rw [Complex.mul_conj, Complex.ofReal_re]
    rw [hre]
    convert hasDerivAt_re_complex hmul using 2
    have hconj_eq : (α t * starRingEnd ℂ (ottAntonsenRiccatiRHS ω Ω (H t) (α t))).re =
        (starRingEnd ℂ (α t) * ottAntonsenRiccatiRHS ω Ω (H t) (α t)).re := by
      rw [← Complex.conj_re, map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply, mul_comm]
    rw [Complex.add_re, mul_comm (ottAntonsenRiccatiRHS _ _ _ _), hconj_eq]
    ring
  have hsub := hnsq.const_sub 1
  convert hsub using 2
  rw [ottAntonsenRiccatiRHS_def]
  have h1 : (starRingEnd ℂ (α t) *
      (-Complex.I * ((ω - Ω : ℝ) : ℂ) * α t -
        (1 / 2 : ℂ) * (H t * α t ^ 2 - starRingEnd ℂ (H t)))).re =
      (1 / 2 : ℝ) * (1 - Complex.normSq (α t)) * (H t * α t).re := by
    have hnsq_c : starRingEnd ℂ (α t) * α t = ((Complex.normSq (α t) : ℝ) : ℂ) := by
      rw [mul_comm, Complex.mul_conj]
    have hterm1 : starRingEnd ℂ (α t) * (-Complex.I * ((ω - Ω : ℝ) : ℂ) * α t) =
        -Complex.I * (((ω - Ω) * Complex.normSq (α t) : ℝ) : ℂ) := by
      calc
        starRingEnd ℂ (α t) * (-Complex.I * ((ω - Ω : ℝ) : ℂ) * α t)
          = -Complex.I * ((ω - Ω : ℝ) : ℂ) * (starRingEnd ℂ (α t) * α t) := by ring
        _ = -Complex.I * (((ω - Ω) * Complex.normSq (α t) : ℝ) : ℂ) := by
            rw [hnsq_c]; push_cast; ring
    have hterm2 : starRingEnd ℂ (α t) * ((1 / 2 : ℂ) * (H t * α t ^ 2 - starRingEnd ℂ (H t))) =
        (1 / 2 : ℂ) * (((Complex.normSq (α t) : ℝ) : ℂ) * (H t * α t) -
          starRingEnd ℂ (α t) * starRingEnd ℂ (H t)) := by
      calc
        starRingEnd ℂ (α t) * ((1 / 2 : ℂ) * (H t * α t ^ 2 - starRingEnd ℂ (H t)))
          = (1 / 2 : ℂ) * ((starRingEnd ℂ (α t) * α t) * (H t * α t) -
              starRingEnd ℂ (α t) * starRingEnd ℂ (H t)) := by ring
        _ = (1 / 2 : ℂ) * (((Complex.normSq (α t) : ℝ) : ℂ) * (H t * α t) -
              starRingEnd ℂ (α t) * starRingEnd ℂ (H t)) := by rw [hnsq_c]
    have hterm3 : (starRingEnd ℂ (α t) * starRingEnd ℂ (H t)).re = (H t * α t).re := by
      rw [← map_mul, Complex.conj_re, mul_comm]
    rw [mul_sub, hterm1, hterm2]
    simp [hterm3]
    ring
  linarith

/-- Integrating-factor formula for scalar linear ODEs `u'(s) = g(s) * u(s)` on `[a, b]`:
extending `g` continuously to `ℝ` via `projIcc a b hab` gives an exact integrating factor
`exp (-∫_a^t g̃)` whose derivative vanishes on `[a, b]`. -/
private lemma linear_ode_exp_factor {u g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hg : ContinuousOn g (Icc a b))
    (hu : ∀ s ∈ Icc a b, HasDerivAt u (g s * u s) s) :
    ∀ t₀ ∈ Icc a b, ∀ t₁ ∈ Icc a b,
      u t₁ = u t₀ * Real.exp (∫ s in t₀..t₁, g s) := by
  let gExt : ℝ → ℝ := fun x ↦ g (Set.projIcc a b hab x)
  have hgExt_cont : Continuous gExt :=
    hg.comp_continuous (continuous_subtype_val.comp continuous_projIcc)
      fun x ↦ (Set.projIcc a b hab x).2
  have hgExt_eq : ∀ s ∈ Icc a b, gExt s = g s := fun s hs ↦ by
    dsimp [gExt]
    rw [Set.projIcc_of_mem hab hs]
  let G : ℝ → ℝ := fun t ↦ ∫ s in a..t, gExt s
  have hG_deriv : ∀ t : ℝ, HasDerivAt G (gExt t) t := fun t ↦
    intervalIntegral.integral_hasDerivAt_right
      (hgExt_cont.intervalIntegrable a t)
      (hgExt_cont.stronglyMeasurableAtFilter volume (𝓝 t))
      hgExt_cont.continuousAt
  let w : ℝ → ℝ := fun t ↦ u t * Real.exp (-G t)
  have hw_deriv : ∀ s ∈ Icc a b, HasDerivAt w 0 s := by
    intro s hs
    have hd := (hu s hs).mul ((hG_deriv s).neg.exp)
    convert hd using 1
    rw [hgExt_eq s hs]
    ring
  have hw_cont : ContinuousOn w (Icc a b) := fun s hs ↦
    (hw_deriv s hs).continuousAt.continuousWithinAt
  have hw_right : ∀ x ∈ Ico a b, HasDerivWithinAt w 0 (Ici x) x := fun x hx ↦
    (hw_deriv x ⟨hx.1, hx.2.le⟩).hasDerivWithinAt
  have hw_const : ∀ t ∈ Icc a b, w t = w a :=
    constant_of_has_deriv_right_zero hw_cont hw_right
  intro t₀ ht₀ t₁ ht₁
  have hwt : w t₁ = w t₀ := (hw_const t₁ ht₁).trans (hw_const t₀ ht₀).symm
  have hG_int : ∀ x y : ℝ, IntervalIntegrable gExt volume x y :=
    fun x y ↦ hgExt_cont.intervalIntegrable x y
  have hG_diff : G t₁ - G t₀ = ∫ s in t₀..t₁, g s := by
    dsimp [G]
    rw [← intervalIntegral.integral_add_adjacent_intervals (hG_int a t₀) (hG_int t₀ t₁)]
    have hsub : ((∫ s in a..t₀, gExt s) + ∫ s in t₀..t₁, gExt s) - ∫ s in a..t₀, gExt s =
        ∫ s in t₀..t₁, gExt s := by ring
    rw [hsub]
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    exact hgExt_eq s (Set.uIcc_subset_Icc ht₀ ht₁ hs)
  calc
    u t₁ = w t₁ * Real.exp (G t₁) := by
          dsimp [w]
          rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
    _ = w t₀ * Real.exp (G t₁) := by rw [hwt]
    _ = u t₀ * (Real.exp (-G t₀) * Real.exp (G t₁)) := by dsimp [w]; ring
    _ = u t₀ * Real.exp (G t₁ - G t₀) := by rw [← Real.exp_add, neg_add_eq_sub]
    _ = u t₀ * Real.exp (∫ s in t₀..t₁, g s) := by rw [hG_diff]

/-- On the unit circle $\|\alpha(t)\| = 1$, the radial derivative of `1 - ‖α‖^2` vanishes
identically. -/
theorem ottAntonsen_unitCircle_deriv_zero {α : ℝ → ℂ} {H : ℝ → ℂ} (ω Ω : ℝ)
    {t : ℝ} (hα : HasDerivAt α (ottAntonsenRiccatiRHS ω Ω (H t) (α t)) t)
    (hunit : ‖α t‖ = 1) :
    HasDerivAt (fun s ↦ 1 - Complex.normSq (α s)) 0 t := by
  have hd := ottAntonsen_norm_sq_deriv ω Ω hα
  have h1 : 1 - Complex.normSq (α t) = 0 := by
    rw [Complex.normSq_eq_norm_sq, hunit]
    norm_num
  simpa [h1] using hd

/-- Exact integrating-factor identity for the unit disk along any Riccati trajectory on `[a, b]`:
$1 - \|\alpha(t_1)\|^2 = (1 - \|\alpha(t_0)\|^2) \exp\left(-\int_{t_0}^{t_1}
\mathrm{Re}(H(s)\alpha(s))\,ds\right)$. -/
theorem ottAntonsen_one_sub_normSq_eq {α H : ℝ → ℂ} (ω Ω : ℝ) {a b : ℝ} (hab : a ≤ b)
    (hH_cont : ContinuousOn H (Icc a b))
    (hα : ∀ s ∈ Icc a b, HasDerivAt α (ottAntonsenRiccatiRHS ω Ω (H s) (α s)) s)
    {t₀ t₁ : ℝ} (ht₀ : t₀ ∈ Icc a b) (ht₁ : t₁ ∈ Icc a b) :
    1 - Complex.normSq (α t₁) =
      (1 - Complex.normSq (α t₀)) * Real.exp (∫ s in t₀..t₁, -(H s * α s).re) := by
  have hα_cont : ContinuousOn α (Icc a b) := fun s hs ↦
    (hα s hs).continuousAt.continuousWithinAt
  have hg_cont : ContinuousOn (fun s ↦ -(H s * α s).re) (Icc a b) :=
    (Complex.continuous_re.comp_continuousOn (hH_cont.mul hα_cont)).neg
  have hu : ∀ s ∈ Icc a b,
      HasDerivAt (fun t ↦ 1 - Complex.normSq (α t))
        (-(H s * α s).re * (1 - Complex.normSq (α s))) s := by
    intro s hs
    have hd := ottAntonsen_norm_sq_deriv ω Ω (hα s hs)
    convert hd using 1
    ring
  exact linear_ode_exp_factor hab hg_cont hu t₀ ht₀ t₁ ht₁

/-- Unit-circle invariance: along any solution of the Ott-Antonsen Riccati ODE on
$[a, b]$ with continuous forcing $H$, if $\|\alpha(t_0)\| = 1$ at some $t_0 \in [a, b]$ then
$\|\alpha(t)\| = 1$ for all $t \in [a, b]$. -/
theorem ottAntonsen_unitCircle_invariant {α H : ℝ → ℂ} (ω Ω : ℝ) {a b : ℝ} (hab : a ≤ b)
    (hH_cont : ContinuousOn H (Icc a b))
    (hα : ∀ s ∈ Icc a b, HasDerivAt α (ottAntonsenRiccatiRHS ω Ω (H s) (α s)) s)
    {t₀ : ℝ} (ht₀ : t₀ ∈ Icc a b) (hunit : ‖α t₀‖ = 1) :
    ∀ t ∈ Icc a b, ‖α t‖ = 1 := by
  intro t ht
  have heq := ottAntonsen_one_sub_normSq_eq ω Ω hab hH_cont hα ht₀ ht
  have h0 : 1 - Complex.normSq (α t₀) = 0 := by
    rw [Complex.normSq_eq_norm_sq, hunit]; norm_num
  rw [h0, zero_mul, sub_eq_zero, Complex.normSq_eq_norm_sq] at heq
  nlinarith [norm_nonneg (α t)]

/-- Open unit-disk invariance: along any solution of the Ott-Antonsen Riccati ODE on
$[a, b]$ with continuous forcing $H$, if $\|\alpha(t_0)\| < 1$ at some $t_0 \in [a, b]$ then
$\|\alpha(t)\| < 1$ for all $t \in [a, b]$. -/
theorem ottAntonsen_unitDisk_invariant {α H : ℝ → ℂ} (ω Ω : ℝ) {a b : ℝ} (hab : a ≤ b)
    (hH_cont : ContinuousOn H (Icc a b))
    (hα : ∀ s ∈ Icc a b, HasDerivAt α (ottAntonsenRiccatiRHS ω Ω (H s) (α s)) s)
    {t₀ : ℝ} (ht₀ : t₀ ∈ Icc a b) (hdisk : ‖α t₀‖ < 1) :
    ∀ t ∈ Icc a b, ‖α t‖ < 1 := by
  intro t ht
  have heq := ottAntonsen_one_sub_normSq_eq ω Ω hab hH_cont hα ht₀ ht
  have hpos₀ : 0 < 1 - Complex.normSq (α t₀) := by
    rw [Complex.normSq_eq_norm_sq]
    nlinarith [norm_nonneg (α t₀)]
  have hpos : 0 < 1 - Complex.normSq (α t) := by
    rw [heq]
    exact mul_pos hpos₀ (Real.exp_pos _)
  rw [Complex.normSq_eq_norm_sq] at hpos
  nlinarith [norm_nonneg (α t)]

/-- Counterexample verifying item 2 of `README.md#formalization-notes` (`oa.tex`, line 25): if the
Ott-Antonsen
coefficient $\alpha$ is real-valued ($\alpha.\mathrm{im} = 0$), the Fourier integral
$\int_0^{2\pi} f_{\mathrm{OA}}(g, \alpha, \theta) e^{i\theta}\,d\theta$ has zero imaginary part,
and thus cannot equal a complex order parameter with nonzero imaginary part such as $i / 2$. -/
theorem ottAntonsen_real_alpha_im_zero (g α_re : ℝ) :
    ((g : ℂ) * starRingEnd ℂ (α_re : ℂ)).im = 0 ∧
      ((g : ℂ) * starRingEnd ℂ (α_re : ℂ)) ≠ (Complex.I / 2) := by
  have him : ((g : ℂ) * starRingEnd ℂ (α_re : ℂ)).im = 0 := by
    simp
  refine ⟨him, ?_⟩
  intro h
  have := congrArg Complex.im h
  rw [him] at this
  norm_num at this

end Papers.arxiv_2309_12848
