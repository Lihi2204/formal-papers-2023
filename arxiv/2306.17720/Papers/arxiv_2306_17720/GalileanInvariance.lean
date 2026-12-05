module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David B. Reinhardt, Dean Lee, Wolfgang P.
   Schleich, Matthias Meister, "Conformal duality of the nonlinear Schr\"odinger equation:
   Theory and applications to parameter estimation", arXiv:2306.17720 (v1),
   https://arxiv.org/abs/2306.17720. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_17720.Defs
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Galilean Covariance of the Cubic-Quintic Nonlinear Schrödinger Equation

Formalization of the Galilean boost covariance of the 1D time-dependent cubic-quintic NLSE and its
action on stationary and traveling-wave solutions from:
David B. Reinhardt, Dean Lee, Wolfgang P. Schleich, and Matthias Meister,
*"Conformal duality of the nonlinear Schr\"odinger equation: Theory and applications to
parameter estimation"*, `arXiv:2306.17720v1` (2023).

## Main declarations

- `Papers.arxiv_2306_17720.galileanBoostPhase` and `galileanBoostWave`: Galilean boost phase
  $\theta(x', t') = u x' + \frac{u^2}{2} t'$ and boosted wave function transformation.
- `Papers.arxiv_2306_17720.timeDependentCQNLSE_galilean_covariance` and
  `timeDependentNLSE_galilean_covariance`: Covariance of the 1D time-dependent cubic-quintic NLSE
  under Galilean velocity boosts.
- `Papers.arxiv_2306_17720.stationaryWave` and
  `stationaryWave_solves_timeDependentCQNLSE`: Separation of variables
  $\psi(x,t) = \psi_0(x) e^{-ia_2 t}$.
- `Papers.arxiv_2306_17720.travelingWave`,
  `galileanBoostWave_travelingWave_eq_stationaryWave`, and
  `travelingWave_stationary_shift_iff`: Boosted traveling-wave frequency shift $a_2' = a_2 + u^2/2$
  and stationary-frame condition.
-/

public section

namespace Papers.arxiv_2306_17720

/-- Galilean boost phase $\theta(x', t') = u x' + \frac{u^2}{2} t'$. -/
noncomputable def galileanBoostPhase (u x' t' : ℝ) : ℝ :=
  u * x' + (u ^ 2 / 2) * t'

@[simp]
theorem galileanBoostPhase_apply (u x' t' : ℝ) :
    galileanBoostPhase u x' t' = u * x' + (u ^ 2 / 2) * t' := by
  unfold galileanBoostPhase
  rfl

/-- Rest-frame wave function $\psi(x, t) = \psi'(x - ut, t) \exp(i(u(x - ut) + \frac{u^2}{2} t))$
generated from a moving-frame wave function $\psi'(x', t')$ under a boost of velocity $u$. -/
noncomputable def galileanBoostWave (u : ℝ) (ψ' : ℝ → ℝ → ℂ) (x t : ℝ) : ℂ :=
  ψ' (x - u * t) t * Complex.exp (Complex.I * (galileanBoostPhase u (x - u * t) t : ℂ))

@[simp]
theorem galileanBoostWave_apply (u : ℝ) (ψ' : ℝ → ℝ → ℂ) (x t : ℝ) :
    galileanBoostWave u ψ' x t =
      ψ' (x - u * t) t * Complex.exp (Complex.I * (galileanBoostPhase u (x - u * t) t : ℂ)) := by
  unfold galileanBoostWave
  rfl

/-- Galilean boost preserves pointwise wavefunction modulus: $|\psi(x, t)| = |\psi'(x - ut, t)|$. -/
theorem norm_galileanBoostWave (u : ℝ) (ψ' : ℝ → ℝ → ℂ) (x t : ℝ) :
    ‖galileanBoostWave u ψ' x t‖ = ‖ψ' (x - u * t) t‖ := by
  rw [galileanBoostWave_apply, norm_mul, Complex.norm_exp_I_mul_ofReal, mul_one]

private lemma hasDerivAt_sub_const_id (x c : ℝ) :
    HasDerivAt (fun y : ℝ ↦ y - c) 1 x := by
  simpa using (hasDerivAt_id x).sub_const c

private lemma hasDerivAt_galilean_phase_x (u x t : ℝ) :
    HasDerivAt (fun y ↦ Complex.exp (Complex.I * (galileanBoostPhase u (y - u * t) t : ℂ)))
      (Complex.I * (u : ℂ) *
        Complex.exp (Complex.I * (galileanBoostPhase u (x - u * t) t : ℂ))) x := by
  have hr : HasDerivAt (fun y : ℝ ↦ galileanBoostPhase u (y - u * t) t) u x := by
    have hlin : HasDerivAt (fun y : ℝ ↦ u * (y - u * t) + u ^ 2 / 2 * t)
        (u * 1) x :=
      ((hasDerivAt_sub_const_id x (u * t)).const_mul u).add_const (u ^ 2 / 2 * t)
    convert hlin using 1
    · ext y
      rw [galileanBoostPhase_apply]
    · ring
  have h1 : HasDerivAt (fun y : ℝ ↦ (galileanBoostPhase u (y - u * t) t : ℂ)) (u : ℂ) x :=
    hr.ofReal_comp
  have h2 : HasDerivAt (fun y : ℝ ↦ Complex.I * (galileanBoostPhase u (y - u * t) t : ℂ))
      (Complex.I * (u : ℂ)) x := h1.const_mul Complex.I
  simpa [mul_comm] using h2.cexp

private lemma hasDerivAt_galilean_phase_t (u x t : ℝ) :
    HasDerivAt (fun s ↦ Complex.exp (Complex.I * (galileanBoostPhase u (x - u * s) s : ℂ)))
      (Complex.I * (-(u ^ 2 / 2 : ℝ) : ℂ) *
        Complex.exp (Complex.I * (galileanBoostPhase u (x - u * t) t : ℂ))) t := by
  have hr : HasDerivAt (fun s : ℝ ↦ galileanBoostPhase u (x - u * s) s) (-(u ^ 2 / 2)) t := by
    have hlin : HasDerivAt (fun s : ℝ ↦ u * (x - u * s) + u ^ 2 / 2 * s)
        (u * (0 - u * 1) + u ^ 2 / 2 * 1) t :=
      (((hasDerivAt_const t x).sub ((hasDerivAt_id t).const_mul u)).const_mul u).add
        ((hasDerivAt_id t).const_mul (u ^ 2 / 2))
    convert hlin using 1
    · ext s
      rw [galileanBoostPhase_apply]
    · ring
  have h1 : HasDerivAt (fun s : ℝ ↦ (galileanBoostPhase u (x - u * s) s : ℂ))
      ((-(u ^ 2 / 2) : ℝ) : ℂ) t := hr.ofReal_comp
  rw [Complex.ofReal_neg] at h1
  have h2 : HasDerivAt (fun s : ℝ ↦ Complex.I * (galileanBoostPhase u (x - u * s) s : ℂ))
      (Complex.I * (-(u ^ 2 / 2 : ℝ) : ℂ)) t := h1.const_mul Complex.I
  simpa [mul_comm] using h2.cexp

/-- First spatial derivative transformation under a Galilean boost:
$\partial_x \psi(x, t) = (\partial_{x'} \psi'(x - ut, t) + i u \psi'(x - ut, t)) e^{i \theta}$. -/
theorem deriv_x_galileanBoostWave {u x t : ℝ} {ψ' : ℝ → ℝ → ℂ}
    (hx : DifferentiableAt ℝ (fun y ↦ ψ' y t) (x - u * t)) :
    deriv (fun y ↦ galileanBoostWave u ψ' y t) x =
      (deriv (fun y ↦ ψ' y t) (x - u * t) + Complex.I * (u : ℂ) * ψ' (x - u * t) t) *
        Complex.exp (Complex.I * (galileanBoostPhase u (x - u * t) t : ℂ)) := by
  have hshift : HasDerivAt (fun y ↦ ψ' (y - u * t) t)
      (deriv (fun y ↦ ψ' y t) (x - u * t)) x := by
    simpa [Function.comp_def] using
      hx.hasDerivAt.scomp x (hasDerivAt_sub_const_id x (u * t))
  have hprod := hshift.mul (hasDerivAt_galilean_phase_x u x t)
  change deriv
    ((fun y ↦ ψ' (y - u * t) t) *
      fun y ↦
        Complex.exp (Complex.I * (galileanBoostPhase u (y - u * t) t : ℂ))) x = _
  rw [hprod.deriv]
  ring

/-- Second spatial derivative transformation under a Galilean boost:
$\partial_x^2 \psi(x, t) =
(\partial_{x'}^2 \psi' + 2 i u \partial_{x'} \psi' - u^2 \psi') e^{i \theta}$. -/
theorem deriv2_x_galileanBoostWave {u x t : ℝ} {ψ' : ℝ → ℝ → ℂ}
    (hx1 : ∀ y, DifferentiableAt ℝ (fun z ↦ ψ' z t) y)
    (hx2 : DifferentiableAt ℝ (fun y ↦ deriv (fun z ↦ ψ' z t) y) (x - u * t)) :
    deriv (fun y ↦ deriv (fun z ↦ galileanBoostWave u ψ' z t) y) x =
      (deriv (fun y ↦ deriv (fun z ↦ ψ' z t) y) (x - u * t) +
        2 * Complex.I * (u : ℂ) * deriv (fun z ↦ ψ' z t) (x - u * t) -
        (u : ℂ) ^ 2 * ψ' (x - u * t) t) *
        Complex.exp (Complex.I * (galileanBoostPhase u (x - u * t) t : ℂ)) := by
  have heq : (fun y ↦ deriv (fun z ↦ galileanBoostWave u ψ' z t) y) =
      fun y ↦ (deriv (fun z ↦ ψ' z t) (y - u * t) + Complex.I * (u : ℂ) * ψ' (y - u * t) t) *
        Complex.exp (Complex.I * (galileanBoostPhase u (y - u * t) t : ℂ)) := by
    ext y
    exact deriv_x_galileanBoostWave (hx1 (y - u * t))
  rw [heq]
  have hd1 : HasDerivAt (fun y ↦ deriv (fun z ↦ ψ' z t) (y - u * t))
      (deriv (fun y ↦ deriv (fun z ↦ ψ' z t) y) (x - u * t)) x := by
    simpa [Function.comp_def] using
      hx2.hasDerivAt.scomp x (hasDerivAt_sub_const_id x (u * t))
  have hd0 : HasDerivAt (fun y ↦ ψ' (y - u * t) t) (deriv (fun z ↦ ψ' z t) (x - u * t)) x := by
    simpa [Function.comp_def] using
      (hx1 (x - u * t)).hasDerivAt.scomp x (hasDerivAt_sub_const_id x (u * t))
  have hpre : HasDerivAt
      (fun y ↦ deriv (fun z ↦ ψ' z t) (y - u * t) + Complex.I * (u : ℂ) * ψ' (y - u * t) t)
      (deriv (fun y ↦ deriv (fun z ↦ ψ' z t) y) (x - u * t) +
        Complex.I * (u : ℂ) * deriv (fun z ↦ ψ' z t) (x - u * t)) x :=
    hd1.add (hd0.const_mul (Complex.I * (u : ℂ)))
  have hprod := hpre.mul (hasDerivAt_galilean_phase_x u x t)
  change deriv
    ((fun y ↦ deriv (fun z ↦ ψ' z t) (y - u * t) + Complex.I * (u : ℂ) * ψ' (y - u * t) t) *
      fun y ↦ Complex.exp (Complex.I * (galileanBoostPhase u (y - u * t) t : ℂ))) x = _
  rw [hprod.deriv]
  have hi2 : Complex.I ^ 2 = -1 := Complex.I_sq
  linear_combination ((u : ℂ) ^ 2 * ψ' (x - u * t) t *
    Complex.exp (Complex.I * (galileanBoostPhase u (x - u * t) t : ℂ))) * hi2

/-- Temporal derivative transformation under a Galilean boost:
$\partial_t \psi(x, t) = (\partial_{t'} \psi'(x - ut, t) - u \partial_{x'} \psi'(x - ut, t)
- i \frac{u^2}{2} \psi'(x - ut, t)) e^{i \theta}$. -/
theorem deriv_t_galileanBoostWave {u x t : ℝ} {ψ' : ℝ → ℝ → ℂ}
    (htot : DifferentiableAt ℝ (Function.uncurry ψ') (x - u * t, t)) :
    deriv (fun s ↦ galileanBoostWave u ψ' x s) t =
      (deriv (fun s ↦ ψ' (x - u * t) s) t - (u : ℂ) * deriv (fun y ↦ ψ' y t) (x - u * t) -
        Complex.I * ((u ^ 2 / 2 : ℝ) : ℂ) * ψ' (x - u * t) t) *
        Complex.exp (Complex.I * (galileanBoostPhase u (x - u * t) t : ℂ)) := by
  have hx_s : HasDerivAt (fun s : ℝ ↦ x - u * s) (-u) t := by
    have h0 : HasDerivAt (fun s : ℝ ↦ x - u * s) (0 - u * 1) t :=
      (hasDerivAt_const t x).sub ((hasDerivAt_id t).const_mul u)
    convert h0 using 1
    ring
  have hγ : HasDerivAt (fun s : ℝ ↦ (x - u * s, s)) (-u, 1) t :=
    hx_s.prodMk (hasDerivAt_id t)
  have hcomp : HasDerivAt (fun s : ℝ ↦ ψ' (x - u * s) s)
      ((fderiv ℝ (Function.uncurry ψ') (x - u * t, t)) (-u, 1)) t :=
    htot.hasFDerivAt.comp_hasDerivAt (f := fun s : ℝ ↦ (x - u * s, s)) t hγ
  have hx_part : HasDerivAt (fun y : ℝ ↦ ψ' y t)
      ((fderiv ℝ (Function.uncurry ψ') (x - u * t, t)) (1, 0)) (x - u * t) := by
    have hγx : HasDerivAt (fun y : ℝ ↦ (y, t)) (1, 0) (x - u * t) :=
      (hasDerivAt_id (x - u * t)).prodMk (hasDerivAt_const (x - u * t) t)
    exact htot.hasFDerivAt.comp_hasDerivAt (f := fun y : ℝ ↦ (y, t)) (x - u * t) hγx
  have ht_part : HasDerivAt (fun s : ℝ ↦ ψ' (x - u * t) s)
      ((fderiv ℝ (Function.uncurry ψ') (x - u * t, t)) (0, 1)) t := by
    have hγt : HasDerivAt (fun s : ℝ ↦ (x - u * t, s)) (0, 1) t :=
      (hasDerivAt_const t (x - u * t)).prodMk (hasDerivAt_id t)
    exact htot.hasFDerivAt.comp_hasDerivAt (f := fun s : ℝ ↦ (x - u * t, s)) t hγt
  have hchain : (fderiv ℝ (Function.uncurry ψ') (x - u * t, t)) (-u, 1) =
      deriv (fun s ↦ ψ' (x - u * t) s) t - (u : ℂ) * deriv (fun y ↦ ψ' y t) (x - u * t) := by
    rw [hx_part.deriv, ht_part.deriv]
    have hvec : (-u, (1 : ℝ)) = (-u) • (1, (0 : ℝ)) + (1 : ℝ) • (0, (1 : ℝ)) := by
      ext <;> simp
    rw [hvec, map_add, map_smul, map_smul, Complex.real_smul, Complex.real_smul]
    push_cast
    ring
  have hshift : HasDerivAt (fun s : ℝ ↦ ψ' (x - u * s) s)
      (deriv (fun s ↦ ψ' (x - u * t) s) t - (u : ℂ) * deriv (fun y ↦ ψ' y t) (x - u * t)) t := by
    rwa [hchain] at hcomp
  have hprod := hshift.mul (hasDerivAt_galilean_phase_t u x t)
  change deriv ((fun s ↦ ψ' (x - u * s) s) *
    fun s ↦ Complex.exp (Complex.I * (galileanBoostPhase u (x - u * s) s : ℂ))) t = _
  rw [hprod.deriv]
  ring

/-- Galilean covariance of the 1D time-dependent cubic-quintic NLSE for arbitrary cubic and
quintic couplings `a₃, c₅`: $\psi(x, t)$ solves the NLSE in the rest frame $\mathcal{F}$ if and
only if $\psi'(x', t')$ solves the same NLSE in the boosted frame $\mathcal{F}'$ ($x' = x - ut$,
$t' = t$). -/
theorem timeDependentCQNLSE_galilean_covariance {a₃ c₅ u x t : ℝ} {ψ' : ℝ → ℝ → ℂ}
    (htot : DifferentiableAt ℝ (Function.uncurry ψ') (x - u * t, t))
    (hx1 : ∀ y, DifferentiableAt ℝ (fun z ↦ ψ' z t) y)
    (hx2 : DifferentiableAt ℝ (fun y ↦ deriv (fun z ↦ ψ' z t) y) (x - u * t)) :
    TimeDependentCQNLSE a₃ c₅ (galileanBoostWave u ψ') x t ↔
      TimeDependentCQNLSE a₃ c₅ ψ' (x - u * t) t := by
  rw [timeDependentCQNLSE_iff, timeDependentCQNLSE_iff,
    deriv_t_galileanBoostWave htot, deriv2_x_galileanBoostWave hx1 hx2,
    norm_galileanBoostWave, galileanBoostWave_apply]
  set E := Complex.exp (Complex.I * (galileanBoostPhase u (x - u * t) t : ℂ))
  have hE : E ≠ 0 := Complex.exp_ne_zero _
  have hi2 : Complex.I ^ 2 = -1 := Complex.I_sq
  rw [Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_ofNat]
  constructor
  · intro h
    have hdiff : (Complex.I * deriv (fun s ↦ ψ' (x - u * t) s) t -
        (-(1 / 2 : ℂ) * deriv (fun y ↦ deriv (fun z ↦ ψ' z t) y) (x - u * t) +
          (a₃ : ℂ) * ((‖ψ' (x - u * t) t‖ ^ 2 : ℝ) : ℂ) * ψ' (x - u * t) t +
          (c₅ : ℂ) * ((‖ψ' (x - u * t) t‖ ^ 4 : ℝ) : ℂ) * ψ' (x - u * t) t)) * E = 0 := by
      linear_combination h + ((u : ℂ) ^ 2 / 2 * ψ' (x - u * t) t * E) * hi2
    have h0 : Complex.I * deriv (fun s ↦ ψ' (x - u * t) s) t -
        (-(1 / 2 : ℂ) * deriv (fun y ↦ deriv (fun z ↦ ψ' z t) y) (x - u * t) +
          (a₃ : ℂ) * ((‖ψ' (x - u * t) t‖ ^ 2 : ℝ) : ℂ) * ψ' (x - u * t) t +
          (c₅ : ℂ) * ((‖ψ' (x - u * t) t‖ ^ 4 : ℝ) : ℂ) * ψ' (x - u * t) t) = 0 :=
      (mul_eq_zero.mp hdiff).resolve_right hE
    exact sub_eq_zero.mp h0
  · intro h
    linear_combination h * E - ((u : ℂ) ^ 2 / 2 * ψ' (x - u * t) t * E) * hi2

/-- Galilean covariance of `TimeDependentNLSE` (`c₅ = a₄`). -/
theorem timeDependentNLSE_galilean_covariance {a₃ a₄ u x t : ℝ} {ψ' : ℝ → ℝ → ℂ}
    (htot : DifferentiableAt ℝ (Function.uncurry ψ') (x - u * t, t))
    (hx1 : ∀ y, DifferentiableAt ℝ (fun z ↦ ψ' z t) y)
    (hx2 : DifferentiableAt ℝ (fun y ↦ deriv (fun z ↦ ψ' z t) y) (x - u * t)) :
    TimeDependentNLSE a₃ a₄ (galileanBoostWave u ψ') x t ↔
      TimeDependentNLSE a₃ a₄ ψ' (x - u * t) t := by
  rw [timeDependentNLSE_iff, timeDependentNLSE_iff]
  exact timeDependentCQNLSE_galilean_covariance htot hx1 hx2

/-- Stationary-state ansatz $\psi(x, t) = \psi_0(x) \exp(-i a_2 t)$. -/
noncomputable def stationaryWave (a₂ : ℝ) (ψ₀ : ℝ → ℂ) (x t : ℝ) : ℂ :=
  ψ₀ x * Complex.exp (-Complex.I * (a₂ : ℂ) * (t : ℂ))

@[simp]
theorem stationaryWave_apply (a₂ : ℝ) (ψ₀ : ℝ → ℂ) (x t : ℝ) :
    stationaryWave a₂ ψ₀ x t = ψ₀ x * Complex.exp (-Complex.I * (a₂ : ℂ) * (t : ℂ)) := by
  unfold stationaryWave
  rfl

/-- A stationary solution $\psi_0(x)$ of `StationaryNLSE a₂ a₃ a₄` generates a time-dependent
solution $\psi(x, t) = \psi_0(x) e^{-ia_2 t}$ of `TimeDependentCQNLSE a₃ (a₄ / 2)`. -/
theorem stationaryWave_solves_timeDependentCQNLSE {a₂ a₃ a₄ x t : ℝ} {ψ₀ : ℝ → ℂ}
    (hstat : StationaryNLSE a₂ a₃ a₄ ψ₀ x) :
    TimeDependentCQNLSE a₃ (a₄ / 2) (stationaryWave a₂ ψ₀) x t := by
  rw [timeDependentCQNLSE_iff]
  rw [stationaryNLSE_iff] at hstat
  have ht : HasDerivAt (fun s : ℝ ↦ stationaryWave a₂ ψ₀ x s)
      (ψ₀ x * ((-Complex.I * (a₂ : ℂ)) *
        Complex.exp (-Complex.I * (a₂ : ℂ) * (t : ℂ)))) t := by
    have hlin : HasDerivAt (fun s : ℝ ↦ -Complex.I * (a₂ : ℂ) * (s : ℂ))
        (-Complex.I * (a₂ : ℂ)) t := by
      simpa using ((Complex.ofRealCLM.hasDerivAt (x := t)).const_mul (-Complex.I * (a₂ : ℂ)))
    have hcexp := hlin.cexp.const_mul (ψ₀ x)
    rw [show (fun s : ℝ ↦ stationaryWave a₂ ψ₀ x s) =
        fun s : ℝ ↦ ψ₀ x * Complex.exp (-Complex.I * (a₂ : ℂ) * (s : ℂ)) from
      funext (stationaryWave_apply a₂ ψ₀ x)]
    convert hcexp using 1
    ring
  have hx1 : (fun z ↦ stationaryWave a₂ ψ₀ z t) =
      fun z ↦ ψ₀ z * Complex.exp (-Complex.I * (a₂ : ℂ) * (t : ℂ)) := by
    ext z
    exact stationaryWave_apply a₂ ψ₀ z t
  have hx2 : (fun y ↦ deriv (fun z ↦ stationaryWave a₂ ψ₀ z t) y) =
      fun y ↦ deriv ψ₀ y * Complex.exp (-Complex.I * (a₂ : ℂ) * (t : ℂ)) := by
    ext y
    rw [hx1, deriv_mul_const_field]
  have hnorm : ‖stationaryWave a₂ ψ₀ x t‖ = ‖ψ₀ x‖ := by
    rw [stationaryWave_apply, norm_mul, show -Complex.I * (a₂ : ℂ) * (t : ℂ) =
      Complex.I * ((-a₂ * t : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_exp_I_mul_ofReal, mul_one]
  rw [ht.deriv, hx2, deriv_mul_const_field, hnorm, stationaryWave_apply]
  set E := Complex.exp (-Complex.I * (a₂ : ℂ) * (t : ℂ))
  have hi2 : Complex.I ^ 2 = -1 := Complex.I_sq
  rw [Complex.ofReal_div, Complex.ofReal_ofNat]
  linear_combination -hstat * E - ((a₂ : ℂ) * ψ₀ x * E) * hi2

/-- Traveling-wave solution $\psi'(x', t') = \psi_0(x' + u t') \exp(-i u x' - i(a_2 + u^2/2)t')$
in the boosted frame $\mathcal{F}'$ corresponding to a stationary state $\psi_0(x) e^{-i a_2 t}$
in the rest frame $\mathcal{F}$. -/
noncomputable def travelingWave (a₂ u : ℝ) (ψ₀ : ℝ → ℂ) (x' t' : ℝ) : ℂ :=
  ψ₀ (x' + u * t') *
    Complex.exp (-Complex.I * (u : ℂ) * (x' : ℂ) -
      Complex.I * ((a₂ + u ^ 2 / 2 : ℝ) : ℂ) * (t' : ℂ))

@[simp]
theorem travelingWave_apply (a₂ u : ℝ) (ψ₀ : ℝ → ℂ) (x' t' : ℝ) :
    travelingWave a₂ u ψ₀ x' t' =
      ψ₀ (x' + u * t') *
        Complex.exp (-Complex.I * (u : ℂ) * (x' : ℂ) -
          Complex.I * ((a₂ + u ^ 2 / 2 : ℝ) : ℂ) * (t' : ℂ)) := by
  unfold travelingWave
  rfl

/-- Applying the Galilean boost to `travelingWave a₂ u ψ₀` recovers `stationaryWave a₂ ψ₀`
identically in all coordinates $(x, t)$, with boosted temporal frequency $a_2' = a_2 + u^2 / 2$. -/
theorem galileanBoostWave_travelingWave_eq_stationaryWave (a₂ u : ℝ) (ψ₀ : ℝ → ℂ) (x t : ℝ) :
    galileanBoostWave u (travelingWave a₂ u ψ₀) x t = stationaryWave a₂ ψ₀ x t := by
  rw [galileanBoostWave_apply, travelingWave_apply, stationaryWave_apply,
    sub_add_cancel, mul_assoc, ← Complex.exp_add]
  congr 2
  rw [galileanBoostPhase_apply]
  push_cast
  ring

/-- At $t' = 0$, the boosted profile $\psi'(x', 0) = \psi_0(x') e^{-i u x'}$ satisfies the
time-independent NLSE with shifted eigenvalue $a_2' = a_2 + u^2 / 2$ if and only if
$u \, \partial_{x'} \psi_0(x') = 0$ (which holds for every $u$ when $\psi_0$ is spatially constant,
or for every $\psi_0$ when $u = 0$). -/
theorem travelingWave_stationary_shift_iff {a₂ a₃ a₄ u x' : ℝ} {ψ₀ : ℝ → ℂ}
    (hx1 : ∀ y, DifferentiableAt ℝ ψ₀ y)
    (hx2 : DifferentiableAt ℝ (deriv ψ₀) x')
    (hstat : StationaryNLSE a₂ a₃ a₄ ψ₀ x') :
    StationaryNLSE (a₂ + u ^ 2 / 2) a₃ a₄ (fun y ↦ travelingWave a₂ u ψ₀ y 0) x' ↔
      (u : ℂ) * deriv ψ₀ x' = 0 := by
  rw [stationaryNLSE_iff] at hstat ⊢
  have hprof : (fun y ↦ travelingWave a₂ u ψ₀ y 0) =
      fun y ↦ ψ₀ y * Complex.exp (Complex.I * ((-u * y : ℝ) : ℂ)) := by
    ext y
    rw [travelingWave_apply]
    push_cast
    ring_nf
  rw [hprof]
  have hphase : ∀ y, HasDerivAt (fun z : ℝ ↦ Complex.exp (Complex.I * ((-u * z : ℝ) : ℂ)))
      (-Complex.I * (u : ℂ) * Complex.exp (Complex.I * ((-u * y : ℝ) : ℂ))) y := by
    intro y
    have hl : HasDerivAt (fun z : ℝ ↦ Complex.I * ((-u * z : ℝ) : ℂ)) (-Complex.I * (u : ℂ)) y := by
      have hr : HasDerivAt (fun z : ℝ ↦ -u * z) (-u) y := by
        simpa using (hasDerivAt_id y).const_mul (-u)
      have hc := hr.ofReal_comp.const_mul Complex.I
      convert hc using 1
      push_cast
      ring
    simpa [mul_comm] using hl.cexp
  have hd1 : ∀ y, deriv (fun z ↦ ψ₀ z * Complex.exp (Complex.I * ((-u * z : ℝ) : ℂ))) y =
      (deriv ψ₀ y - Complex.I * (u : ℂ) * ψ₀ y) *
        Complex.exp (Complex.I * ((-u * y : ℝ) : ℂ)) := by
    intro y
    change deriv (ψ₀ * fun z ↦ Complex.exp (Complex.I * ((-u * z : ℝ) : ℂ))) y = _
    rw [((hx1 y).hasDerivAt.mul (hphase y)).deriv]
    ring
  have hd1_eq : deriv (fun z ↦ ψ₀ z * Complex.exp (Complex.I * ((-u * z : ℝ) : ℂ))) =
      fun y ↦ (deriv ψ₀ y - Complex.I * (u : ℂ) * ψ₀ y) *
        Complex.exp (Complex.I * ((-u * y : ℝ) : ℂ)) :=
    funext hd1
  rw [hd1_eq]
  have hpre : HasDerivAt (fun y ↦ deriv ψ₀ y - Complex.I * (u : ℂ) * ψ₀ y)
      (deriv (deriv ψ₀) x' - Complex.I * (u : ℂ) * deriv ψ₀ x') x' :=
    hx2.hasDerivAt.sub ((hx1 x').hasDerivAt.const_mul (Complex.I * (u : ℂ)))
  have hprod := hpre.mul (hphase x')
  have hderiv2 : deriv (fun y ↦ (deriv ψ₀ y - Complex.I * (u : ℂ) * ψ₀ y) *
      Complex.exp (Complex.I * ((-u * y : ℝ) : ℂ))) x' =
      (deriv (deriv ψ₀) x' - Complex.I * (u : ℂ) * deriv ψ₀ x') *
        Complex.exp (Complex.I * ((-u * x' : ℝ) : ℂ)) +
      (deriv ψ₀ x' - Complex.I * (u : ℂ) * ψ₀ x') *
        (-Complex.I * (u : ℂ) * Complex.exp (Complex.I * ((-u * x' : ℝ) : ℂ))) :=
    hprod.deriv
  rw [hderiv2, congr_fun hprof x']
  have hnorm : ‖ψ₀ x' * Complex.exp (Complex.I * ((-u * x' : ℝ) : ℂ))‖ = ‖ψ₀ x'‖ := by
    rw [norm_mul, Complex.norm_exp_I_mul_ofReal, mul_one]
  rw [hnorm]
  set E := Complex.exp (Complex.I * ((-u * x' : ℝ) : ℂ))
  have hE : E ≠ 0 := Complex.exp_ne_zero _
  have hi2 : Complex.I ^ 2 = -1 := Complex.I_sq
  rw [Complex.ofReal_add, Complex.ofReal_div, Complex.ofReal_pow u 2, Complex.ofReal_ofNat]
  have hid : -(1 / 2 : ℂ) * ((deriv (deriv ψ₀) x' - Complex.I * (u : ℂ) * deriv ψ₀ x') * E +
      (deriv ψ₀ x' - Complex.I * (u : ℂ) * ψ₀ x') * (-Complex.I * (u : ℂ) * E)) +
      (a₃ : ℂ) * ((‖ψ₀ x'‖ ^ 2 : ℝ) : ℂ) * (ψ₀ x' * E) +
      (a₄ / 2 : ℂ) * ((‖ψ₀ x'‖ ^ 4 : ℝ) : ℂ) * (ψ₀ x' * E) -
      ((a₂ : ℂ) + (u : ℂ) ^ 2 / 2) * (ψ₀ x' * E) =
      Complex.I * ((u : ℂ) * deriv ψ₀ x') * E := by
    linear_combination hstat * E - ((u : ℂ) ^ 2 / 2 * ψ₀ x' * E) * hi2
  rw [← sub_eq_zero, hid]
  simp [hE, Complex.I_ne_zero]

end Papers.arxiv_2306_17720
