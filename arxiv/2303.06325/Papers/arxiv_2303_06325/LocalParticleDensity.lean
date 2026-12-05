module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aleksis Vuoksenmaa, "Dynamics of the
   infinite discrete nonlinear Schr\"odinger equation", arXiv:2303.06325 (v1),
   https://arxiv.org/abs/2303.06325v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_06325.Defs

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Order

/-!
# Control of Local Particle Number Density and Finite-Box Weighted Norm Propagation

Exponential growth control for the localized particle number density of the finite-box periodic
discrete nonlinear Schrödinger equation (DNLS) via antisymmetric hopping-flux cancellations and
Grönwall's inequality, together with uniform-in-`L` propagation of exponentially weighted (`U_q`)
and power-law weighted (`X_p`) supremum norms, proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2303_06325.localParticleNumber`,
  `Papers.arxiv_2303_06325.localNormalization`,
  `Papers.arxiv_2303_06325.localParticleDensity` — localized particle number `N_{ε, x}(ψ)`,
  normalization `S_ε`, and particle number density `Q_{ε, x}(ψ)` on the periodic box `Λ_L`.
* `Papers.arxiv_2303_06325.localFluxTerm`,
  `Papers.arxiv_2303_06325.localDensityDerivNum`,
  `Papers.arxiv_2303_06325.localDensityDerivNum_antisymm` — local hopping flux `F_{y, N}(ψ)`,
  time-derivative numerator `M_ε(x, t)`, and its antisymmetric double-sum representation.
* `Papers.arxiv_2303_06325.localGrowthRate`,
  `Papers.arxiv_2303_06325.control_of_local_particle_number`,
  `Papers.arxiv_2303_06325.localParticleNumber_le`,
  `Papers.arxiv_2303_06325.norm_le_sum_init` — `L`-independent exponential growth bound for
  `Q_{ε, x}(ψ_t)` and `N_{ε, x}(ψ_t)` and resulting pointwise control of `|ψ_t(x)|`.
* `Papers.arxiv_2303_06325.weighted_torus_bound`,
  `Papers.arxiv_2303_06325.expPropConst`,
  `Papers.arxiv_2303_06325.expNorm_embedPeriodic_le`,
  `Papers.arxiv_2303_06325.powerLawPropConst`,
  `Papers.arxiv_2303_06325.powerLaw_torus_bound`,
  `Papers.arxiv_2303_06325.powerLawNorm_embedPeriodic_le` — uniform-in-`L` propagation of
  `U_q` and `X_p` norms along periodic-truncation DNLS trajectories.

## Source correspondence

* `arXiv:2303.06325v1`, Section 3 (`sec:control-of-local-particle-number`): definitions of
  `N_{ε, x}`, `S_ε`, `Q_{ε, x}`, `F_{y, N}`, and `M_ε` (lines 360–375), antisymmetric identity
  (line 381) and `M_0 = 0` (line 384), Lemma 3.1 (`lemma:control-of-local-particle-number`,
  `ineq:time-evolution-of-local-particle-number-density`), pointwise bounds (lines 445–455,
  `ineq:pointwise-control-at-t`), and uniform-in-`L` weighted propagation bounds
  (`ineq:weighted-pointwise-bound-at-t`, `formula:prefactor-of-weighted-sup-norm`,
  `ineq:truncated-upper-bound`, lines 457–473).

## Formalization Notes

None in this module.
-/

public section

open scoped BigOperators ComplexConjugate Topology
open Complex Filter Set

namespace Papers.arxiv_2303_06325

/-! ### Local particle number, density, and hopping flux on `Λ_L` -/

/-- Local particle number `N_{ε, x}(ψ) = ∑_{y ∈ Λ_L} e^{-ε |x - y|_L} |ψ(y)|^2` centered at
`x ∈ Λ_L` with localization parameter `ε`. -/
noncomputable def localParticleNumber {d L : ℕ} (ε : ℝ) (x : PeriodicBox d L)
    (ψ : PeriodicBox d L → ℂ) : ℝ :=
  ∑ y : PeriodicBox d L, Real.exp (-ε * (torusInfNorm (x - y) : ℝ)) * ‖ψ y‖ ^ 2

theorem localParticleNumber_def {d L : ℕ} (ε : ℝ) (x : PeriodicBox d L) :
    localParticleNumber ε x = fun ψ : PeriodicBox d L → ℂ ↦
      ∑ y : PeriodicBox d L, Real.exp (-ε * (torusInfNorm (x - y) : ℝ)) * ‖ψ y‖ ^ 2 := by
  rfl

@[simp]
theorem localParticleNumber_apply {d L : ℕ} (ε : ℝ) (x : PeriodicBox d L)
    (ψ : PeriodicBox d L → ℂ) :
    localParticleNumber ε x ψ =
      ∑ y : PeriodicBox d L, Real.exp (-ε * (torusInfNorm (x - y) : ℝ)) * ‖ψ y‖ ^ 2 := by
  rfl

theorem localParticleNumber_nonneg {d L : ℕ} (ε : ℝ) (x : PeriodicBox d L)
    (ψ : PeriodicBox d L → ℂ) :
    0 ≤ localParticleNumber ε x ψ := by
  rw [localParticleNumber_apply]
  exact Finset.sum_nonneg fun _ _ ↦ mul_nonneg (Real.exp_pos _).le (sq_nonneg _)

theorem localParticleNumber_zero_scale {d L : ℕ} (x : PeriodicBox d L)
    (ψ : PeriodicBox d L → ℂ) :
    localParticleNumber 0 x ψ = finiteParticleNumber ψ := by
  simp

theorem norm_sq_le_localParticleNumber {d L : ℕ} (ε : ℝ) (x : PeriodicBox d L)
    (ψ : PeriodicBox d L → ℂ) :
    ‖ψ x‖ ^ 2 ≤ localParticleNumber ε x ψ := by
  rw [localParticleNumber_apply]
  have hx : Real.exp (-ε * (torusInfNorm (x - x) : ℝ)) * ‖ψ x‖ ^ 2 ≤
      ∑ y : PeriodicBox d L, Real.exp (-ε * (torusInfNorm (x - y) : ℝ)) * ‖ψ y‖ ^ 2 :=
    Finset.single_le_sum
      (f := fun y : PeriodicBox d L ↦ Real.exp (-ε * (torusInfNorm (x - y) : ℝ)) * ‖ψ y‖ ^ 2)
      (fun _ _ ↦ mul_nonneg (Real.exp_pos _).le (sq_nonneg _))
      (Finset.mem_univ x)
  simpa using hx

theorem localParticleNumber_eq_sum_add {d L : ℕ} (ε : ℝ) (x : PeriodicBox d L)
    (ψ : PeriodicBox d L → ℂ) :
    localParticleNumber ε x ψ =
      ∑ y : PeriodicBox d L, Real.exp (-ε * (torusInfNorm y : ℝ)) * ‖ψ (x + y)‖ ^ 2 := by
  rw [localParticleNumber_apply]
  refine (Equiv.sum_comp (Equiv.addLeft x)
    (fun y ↦ Real.exp (-ε * (torusInfNorm (x - y) : ℝ)) * ‖ψ y‖ ^ 2)).symm.trans ?_
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  have hsub : x - (x + y) = -y := by abel
  simp [hsub]

/-- Normalization factor `S_ε = ∑_{z ∈ Λ_L} e^{-ε |z|_L}` of the local particle number density
on `Λ_L`. -/
noncomputable def localNormalization (d L : ℕ) (ε : ℝ) : ℝ :=
  ∑ z : PeriodicBox d L, Real.exp (-ε * (torusInfNorm z : ℝ))

theorem localNormalization_def (d L : ℕ) (ε : ℝ) :
    localNormalization d L ε = ∑ z : PeriodicBox d L, Real.exp (-ε * (torusInfNorm z : ℝ)) := by
  rfl

theorem one_le_localNormalization (d L : ℕ) (ε : ℝ) : 1 ≤ localNormalization d L ε := by
  rw [localNormalization_def]
  have h0 : Real.exp (-ε * (torusInfNorm (0 : PeriodicBox d L) : ℝ)) ≤
      ∑ z : PeriodicBox d L, Real.exp (-ε * (torusInfNorm z : ℝ)) :=
    Finset.single_le_sum
      (f := fun z : PeriodicBox d L ↦ Real.exp (-ε * (torusInfNorm z : ℝ)))
      (fun _ _ ↦ (Real.exp_pos _).le) (Finset.mem_univ (0 : PeriodicBox d L))
  simpa using h0

theorem localNormalization_pos (d L : ℕ) (ε : ℝ) : 0 < localNormalization d L ε :=
  lt_of_lt_of_le zero_lt_one (one_le_localNormalization d L ε)

/-- Normalized local particle number density `Q_{ε, x}(ψ) = S_ε⁻¹ N_{ε, x}(ψ)` on `Λ_L`. -/
noncomputable def localParticleDensity {d L : ℕ} (ε : ℝ) (x : PeriodicBox d L)
    (ψ : PeriodicBox d L → ℂ) : ℝ :=
  (localNormalization d L ε)⁻¹ * localParticleNumber ε x ψ

theorem localParticleDensity_def {d L : ℕ} (ε : ℝ) (x : PeriodicBox d L)
    (ψ : PeriodicBox d L → ℂ) :
    localParticleDensity ε x ψ = (localNormalization d L ε)⁻¹ * localParticleNumber ε x ψ := by
  rfl

theorem localParticleDensity_nonneg {d L : ℕ} (ε : ℝ) (x : PeriodicBox d L)
    (ψ : PeriodicBox d L → ℂ) :
    0 ≤ localParticleDensity ε x ψ := by
  rw [localParticleDensity_def]
  exact mul_nonneg (inv_nonneg.mpr (localNormalization_pos d L ε).le)
    (localParticleNumber_nonneg ε x ψ)

/-- Local particle-number hopping flux
`F_{y, N}(ψ) = ∑_{x' ∈ Λ_L} α_L(y - x') Re(i (ψ(y) conj(ψ(x')) - conj(ψ(y)) ψ(x')))`
at site `y ∈ Λ_L`. -/
noncomputable def localFluxTerm {d : ℕ} (α : (Fin d → ℤ) → ℝ) (L : ℕ) (y : PeriodicBox d L)
    (ψ : PeriodicBox d L → ℂ) : ℝ :=
  ∑ x' : PeriodicBox d L,
    periodicHopping α L (y - x') * (I * (ψ y * conj (ψ x') - conj (ψ y) * ψ x')).re

theorem localFluxTerm_def {d : ℕ} (α : (Fin d → ℤ) → ℝ) (L : ℕ) (y : PeriodicBox d L)
    (ψ : PeriodicBox d L → ℂ) :
    localFluxTerm α L y ψ =
      ∑ x' : PeriodicBox d L,
        periodicHopping α L (y - x') * (I * (ψ y * conj (ψ x') - conj (ψ y) * ψ x')).re := by
  rfl

private lemma coe_re_mul_I_sub_conj (w z : ℂ) :
    ((I * (w * conj z - conj w * z)).re : ℂ) = I * (w * conj z - conj w * z) := by
  apply Complex.ext
  · simp
  · simp [Complex.mul_re, Complex.mul_im]

/-- Antisymmetry of the bilinear current `Re(i (w conj(z) - conj(w) z))` under swapping `(w, z)`. -/
theorem re_mul_I_sub_conj_swap (w z : ℂ) :
    (I * (z * conj w - conj z * w)).re = -(I * (w * conj z - conj w * z)).re := by
  have h : I * (z * conj w - conj z * w) = -(I * (w * conj z - conj w * z)) := by ring
  rw [h, Complex.neg_re]

/-- Pointwise bound `|Re(i (w conj(z) - conj(w) z))| ≤ 2 ‖w‖ ‖z‖` on the bilinear current. -/
theorem abs_re_mul_I_sub_conj_le (w z : ℂ) :
    |(I * (w * conj z - conj w * z)).re| ≤ 2 * ‖w‖ * ‖z‖ := by
  calc |(I * (w * conj z - conj w * z)).re|
      ≤ ‖I * (w * conj z - conj w * z)‖ := Complex.abs_re_le_norm _
    _ = ‖w * conj z - conj w * z‖ := by rw [norm_mul, Complex.norm_I, one_mul]
    _ ≤ ‖w * conj z‖ + ‖conj w * z‖ := norm_sub_le _ _
    _ = 2 * ‖w‖ * ‖z‖ := by
        simp only [norm_mul, RCLike.norm_conj]
        ring

/-- Complex-valued representation of `localFluxTerm`, using the reality of
`i (ψ(y) conj(ψ(x')) - conj(ψ(y)) ψ(x'))`. -/
theorem coe_localFluxTerm_eq {d : ℕ} (α : (Fin d → ℤ) → ℝ) (L : ℕ) (y : PeriodicBox d L)
    (ψ : PeriodicBox d L → ℂ) :
    (localFluxTerm α L y ψ : ℂ) =
      ∑ x' : PeriodicBox d L,
        (periodicHopping α L (y - x') : ℂ) * I * (ψ y * conj (ψ x') - conj (ψ y) * ψ x') := by
  rw [localFluxTerm_def, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun x' _ ↦ ?_
  rw [Complex.ofReal_mul, coe_re_mul_I_sub_conj]
  ring

/-- Numerator `M_ε(x, ψ) = ∑_{y ∈ Λ_L} e^{-ε |x - y|_L} F_{y, N}(ψ)` of the time derivative of
the local particle number density. -/
noncomputable def localDensityDerivNum {d : ℕ} (α : (Fin d → ℤ) → ℝ) (L : ℕ) (ε : ℝ)
    (x : PeriodicBox d L) (ψ : PeriodicBox d L → ℂ) : ℝ :=
  ∑ y : PeriodicBox d L, Real.exp (-ε * (torusInfNorm (x - y) : ℝ)) * localFluxTerm α L y ψ

theorem localDensityDerivNum_def {d : ℕ} (α : (Fin d → ℤ) → ℝ) (L : ℕ) (ε : ℝ)
    (x : PeriodicBox d L) (ψ : PeriodicBox d L → ℂ) :
    localDensityDerivNum α L ε x ψ =
      ∑ y : PeriodicBox d L, Real.exp (-ε * (torusInfNorm (x - y) : ℝ)) *
        localFluxTerm α L y ψ := by
  rfl

/-! ### Time derivative and antisymmetric cancellation -/

/-- Within-set derivative of `s ↦ ‖f s‖ ^ 2` for a complex-valued function `f : ℝ → ℂ`. -/
theorem hasDerivWithinAt_norm_sq_complex {f : ℝ → ℂ} {f' : ℂ} {S : Set ℝ} {t : ℝ}
    (hf : HasDerivWithinAt f f' S t) :
    HasDerivWithinAt (fun s ↦ ‖f s‖ ^ 2) (2 * ((f t).re * f'.re + (f t).im * f'.im)) S t := by
  have hre : HasDerivWithinAt (fun s ↦ (f s).re) f'.re S t :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivWithinAt t hf
  have him : HasDerivWithinAt (fun s ↦ (f s).im) f'.im S t :=
    Complex.imCLM.hasFDerivAt.comp_hasDerivWithinAt t hf
  have hsq : (fun s ↦ ‖f s‖ ^ 2) = fun s ↦ (f s).re * (f s).re + (f s).im * (f s).im := by
    ext s
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  rw [hsq]
  convert (hre.mul hre).add (him.mul him) using 1
  ring

/-- Derivative of `s ↦ ‖f s‖ ^ 2` for a complex-valued function `f : ℝ → ℂ`. -/
theorem hasDerivAt_norm_sq_complex {f : ℝ → ℂ} {f' : ℂ} {t : ℝ}
    (hf : HasDerivAt f f' t) :
    HasDerivAt (fun s ↦ ‖f s‖ ^ 2) (2 * ((f t).re * f'.re + (f t).im * f'.im)) t := by
  rw [← hasDerivWithinAt_univ] at hf ⊢
  exact hasDerivWithinAt_norm_sq_complex hf

/-- Algebraic cancellation of the cubic gauge nonlinearity `λ |z|^2 z` when differentiating
`|z|^2` along `-i (hlin + λ |z|^2 z)`. -/
theorem dnls_norm_sq_deriv_algebra (z hlin : ℂ) (lam : ℝ) :
    2 * (z.re * (-I * (hlin + (lam : ℂ) * (‖z‖ ^ 2 : ℝ) * z)).re +
      z.im * (-I * (hlin + (lam : ℂ) * (‖z‖ ^ 2 : ℝ) * z)).im) =
      (I * (z * conj hlin - conj z * hlin)).re := by
  simp only [Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im,
    Complex.I_re, Complex.I_im, Complex.add_re, Complex.add_im, Complex.sub_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re, Complex.conj_im]
  ring

private lemma hasDerivWithinAt_site_norm_sq {d L : ℕ} {α : (Fin d → ℤ) → ℝ} {lam : ℝ}
    {ψ₀ : PeriodicBox d L → ℂ} {ψ : ℝ → PeriodicBox d L → ℂ}
    (hsol : IsFiniteSolution α lam L ψ₀ ψ) (y : PeriodicBox d L) {t : ℝ} (ht : t ∈ Ici (0 : ℝ)) :
    HasDerivWithinAt (fun s ↦ ‖ψ s y‖ ^ 2) (localFluxTerm α L y (ψ t)) (Ici 0) t := by
  have hy := (isFiniteSolution_iff α lam L ψ₀ ψ).mp hsol |>.2.2 t ht y
  have hsq := hasDerivWithinAt_norm_sq_complex hy
  convert hsq using 1
  rw [finiteDnlsRHS_apply, dnls_norm_sq_deriv_algebra, localFluxTerm_def]
  rw [map_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum,
    Complex.re_sum]
  symm
  refine Finset.sum_congr rfl fun x' _ ↦ ?_
  simp only [map_mul, conj_ofReal]
  have halg : I * (ψ t y * ((periodicHopping α L (y - x') : ℂ) * conj (ψ t x')) -
      conj (ψ t y) * ((periodicHopping α L (y - x') : ℂ) * ψ t x')) =
      (periodicHopping α L (y - x') : ℂ) *
        (I * (ψ t y * conj (ψ t x') - conj (ψ t y) * ψ t x')) := by ring
  rw [halg, Complex.re_ofReal_mul]

/-- Time derivative of the local particle number `N_{ε, x}(ψ_t)` along a solution of the finite
periodic DNLS. -/
theorem hasDerivWithinAt_localParticleNumber {d L : ℕ} {α : (Fin d → ℤ) → ℝ} {lam : ℝ}
    {ψ₀ : PeriodicBox d L → ℂ} {ψ : ℝ → PeriodicBox d L → ℂ}
    (hsol : IsFiniteSolution α lam L ψ₀ ψ) (ε : ℝ) (x : PeriodicBox d L)
    {t : ℝ} (ht : t ∈ Ici (0 : ℝ)) :
    HasDerivWithinAt (fun s ↦ localParticleNumber ε x (ψ s))
      (localDensityDerivNum α L ε x (ψ t)) (Ici 0) t := by
  simp only [localParticleNumber_apply, localDensityDerivNum_def]
  exact HasDerivWithinAt.fun_sum fun y _ ↦
    (hasDerivWithinAt_site_norm_sq hsol y ht).const_mul _

/-- Time derivative of the normalized local particle number density `Q_{ε, x}(ψ_t)` along a
solution of the finite periodic DNLS. -/
theorem hasDerivWithinAt_localParticleDensity {d L : ℕ} {α : (Fin d → ℤ) → ℝ} {lam : ℝ}
    {ψ₀ : PeriodicBox d L → ℂ} {ψ : ℝ → PeriodicBox d L → ℂ}
    (hsol : IsFiniteSolution α lam L ψ₀ ψ) (ε : ℝ) (x : PeriodicBox d L)
    {t : ℝ} (ht : t ∈ Ici (0 : ℝ)) :
    HasDerivWithinAt (fun s ↦ localParticleDensity ε x (ψ s))
      ((localNormalization d L ε)⁻¹ * localDensityDerivNum α L ε x (ψ t)) (Ici 0) t := by
  simp only [localParticleDensity_def]
  exact (hasDerivWithinAt_localParticleNumber hsol ε x ht).const_mul _

/-- Antisymmetric double-sum representation of `localDensityDerivNum` for an even hopping
potential `α`. -/
theorem localDensityDerivNum_antisymm {d : ℕ} {α : (Fin d → ℤ) → ℝ} (hα : Function.Even α)
    (L : ℕ) (ε : ℝ) (x : PeriodicBox d L) (ψ : PeriodicBox d L → ℂ) :
    localDensityDerivNum α L ε x ψ =
      (1 / 2) * ∑ y : PeriodicBox d L, ∑ x' : PeriodicBox d L,
        (Real.exp (-ε * (torusInfNorm (x - y) : ℝ)) -
          Real.exp (-ε * (torusInfNorm (x - x') : ℝ))) *
        periodicHopping α L (y - x') *
        (I * (ψ y * conj (ψ x') - conj (ψ y) * ψ x')).re := by
  have heven := even_periodicHopping hα L
  have hexp1 : localDensityDerivNum α L ε x ψ =
      ∑ y : PeriodicBox d L, ∑ x' : PeriodicBox d L,
        Real.exp (-ε * (torusInfNorm (x - y) : ℝ)) *
          periodicHopping α L (y - x') *
          (I * (ψ y * conj (ψ x') - conj (ψ y) * ψ x')).re := by
    simp only [localDensityDerivNum_def, localFluxTerm_def, Finset.mul_sum, mul_assoc]
  have hexp2 : localDensityDerivNum α L ε x ψ =
      ∑ y : PeriodicBox d L, ∑ x' : PeriodicBox d L,
        -(Real.exp (-ε * (torusInfNorm (x - x') : ℝ)) *
          periodicHopping α L (y - x') *
          (I * (ψ y * conj (ψ x') - conj (ψ y) * ψ x')).re) := by
    rw [hexp1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun x' _ ↦ ?_
    have hhop : periodicHopping α L (x' - y) = periodicHopping α L (y - x') := by
      rw [← heven (y - x'), neg_sub]
    rw [hhop, re_mul_I_sub_conj_swap (ψ y) (ψ x')]
    ring
  have hsum2 : 2 * localDensityDerivNum α L ε x ψ =
      ∑ y : PeriodicBox d L, ∑ x' : PeriodicBox d L,
        (Real.exp (-ε * (torusInfNorm (x - y) : ℝ)) -
          Real.exp (-ε * (torusInfNorm (x - x') : ℝ))) *
        periodicHopping α L (y - x') *
        (I * (ψ y * conj (ψ x') - conj (ψ y) * ψ x')).re := by
    calc 2 * localDensityDerivNum α L ε x ψ
        = localDensityDerivNum α L ε x ψ + localDensityDerivNum α L ε x ψ := two_mul _
      _ = _ := by
          nth_rw 1 [hexp1]
          rw [hexp2, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun y _ ↦ ?_
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun x' _ ↦ ?_
          ring
  linarith

@[simp]
theorem localDensityDerivNum_zero {d : ℕ} {α : (Fin d → ℤ) → ℝ} (hα : Function.Even α)
    (L : ℕ) (x : PeriodicBox d L) (ψ : PeriodicBox d L → ℂ) :
    localDensityDerivNum α L 0 x ψ = 0 := by
  rw [localDensityDerivNum_antisymm hα]
  simp

/-! ### Exponential growth bound for the local particle number density -/

/-- Explicit exponential growth rate `ε̃ = ε ℓ e^{ε ℓ / 2} (2ℓ + 1)^d ‖α‖_∞` of the local
particle number density, independent of the box size `L` and nonlinearity strength `λ`. -/
noncomputable def localGrowthRate (d ℓ : ℕ) (α : (Fin d → ℤ) → ℝ) (ε : ℝ) : ℝ :=
  ε * (ℓ : ℝ) * Real.exp (ε * (ℓ : ℝ) / 2) * ((2 * ℓ + 1) ^ d : ℝ) * hoppingSupNorm ℓ α

theorem localGrowthRate_def (d ℓ : ℕ) (α : (Fin d → ℤ) → ℝ) (ε : ℝ) :
    localGrowthRate d ℓ α ε =
      ε * (ℓ : ℝ) * Real.exp (ε * (ℓ : ℝ) / 2) *
        ((2 * ℓ + 1) ^ d : ℝ) * hoppingSupNorm ℓ α := by
  rfl

theorem localGrowthRate_nonneg {d ℓ : ℕ} {α : (Fin d → ℤ) → ℝ} {ε : ℝ} (hε : 0 ≤ ε) :
    0 ≤ localGrowthRate d ℓ α ε := by
  rw [localGrowthRate_def]
  have hsup : 0 ≤ hoppingSupNorm ℓ α := hoppingSupNorm_nonneg ℓ α
  positivity

/-- Symmetric exponential-weight difference estimate
`|e^{-ε a} - e^{-ε b}| ≤ ε R e^{ε R / 2} e^{-(ε / 2) a} e^{-(ε / 2) b}` when `|a - b| ≤ R`. -/
theorem exp_diff_bound_of_abs_sub_le {ε R a b : ℝ} (hε : 0 ≤ ε) (hR : 0 ≤ R)
    (hab : |a - b| ≤ R) :
    |Real.exp (-ε * a) - Real.exp (-ε * b)| ≤
      ε * R * Real.exp (ε * R / 2) * Real.exp (-(ε / 2) * a) * Real.exp (-(ε / 2) * b) := by
  have helper : ∀ u v : ℝ, v ≤ u → u - v ≤ R →
      |Real.exp (-ε * u) - Real.exp (-ε * v)| ≤
        ε * R * Real.exp (ε * R / 2) * Real.exp (-(ε / 2) * u) * Real.exp (-(ε / 2) * v) := by
    intro u v huv hdiff
    have hle_exp : Real.exp (-ε * u) ≤ Real.exp (-ε * v) :=
      Real.exp_le_exp.mpr (by nlinarith)
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle_exp)]
    have hfactor : Real.exp (-ε * v) - Real.exp (-ε * u) =
        Real.exp (-ε * v) * (1 - Real.exp (-ε * (u - v))) := by
      rw [mul_sub, mul_one, ← Real.exp_add]
      congr 2
      ring
    have h1 : 1 - Real.exp (-ε * (u - v)) ≤ ε * R := by
      have hexp := Real.add_one_le_exp (-ε * (u - v))
      have hmul : ε * (u - v) ≤ ε * R := mul_le_mul_of_nonneg_left hdiff hε
      linarith
    have h2 : Real.exp (-ε * v) ≤
        Real.exp (ε * R / 2) * Real.exp (-(ε / 2) * u) * Real.exp (-(ε / 2) * v) := by
      rw [← Real.exp_add, ← Real.exp_add]
      apply Real.exp_le_exp.mpr
      nlinarith
    rw [hfactor]
    calc Real.exp (-ε * v) * (1 - Real.exp (-ε * (u - v)))
        ≤ Real.exp (-ε * v) * (ε * R) :=
          mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
      _ ≤ (Real.exp (ε * R / 2) * Real.exp (-(ε / 2) * u) * Real.exp (-(ε / 2) * v)) *
            (ε * R) :=
          mul_le_mul_of_nonneg_right h2 (mul_nonneg hε hR)
      _ = ε * R * Real.exp (ε * R / 2) * Real.exp (-(ε / 2) * u) * Real.exp (-(ε / 2) * v) := by
          ring
  rcases le_total b a with hba | hab'
  · exact helper a b hba (abs_le.mp hab).2
  · rw [abs_sub_comm]
    have h := helper b a hab' (by linarith [(abs_le.mp hab).1])
    simpa [mul_assoc, mul_left_comm, mul_comm] using h

private lemma sum_abs_periodicHopping_le {d ℓ : ℕ} {α : (Fin d → ℤ) → ℝ}
    (hα_range : HasInteractionRange ℓ α) (L : ℕ) :
    (∑ z : PeriodicBox d L, |periodicHopping α L z|) ≤
      ((2 * ℓ + 1) ^ d : ℝ) * hoppingSupNorm ℓ α := by
  classical
  let S : Finset (Fin d → ℤ) := Finset.univ.image (torusEmbed (d := d) (L := L))
  have himg : (∑ z : PeriodicBox d L, |periodicHopping α L z|) = ∑ w ∈ S, |α w| := by
    dsimp [S]
    rw [Finset.sum_image fun z _ w _ hzw ↦ torusEmbed_injective d L hzw]
    simp [periodicHopping_apply]
  rw [himg]
  have hsub : ∑ w ∈ S, |α w| = ∑ w ∈ S ∩ latticeBall d 0 ℓ, |α w| := by
    symm
    refine Finset.sum_subset Finset.inter_subset_left fun w hwS hwnot ↦ ?_
    rw [Finset.mem_inter, not_and] at hwnot
    have hw_out : ¬ w ∈ latticeBall d 0 ℓ := hwnot hwS
    rw [mem_latticeBall_iff, zero_sub, latticeInfNorm_neg, not_le] at hw_out
    simp [(hasInteractionRange_iff ℓ α).mp hα_range w hw_out]
  rw [hsub]
  calc ∑ w ∈ S ∩ latticeBall d 0 ℓ, |α w|
      ≤ ∑ w ∈ latticeBall d 0 ℓ, |α w| :=
        Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right fun _ _ _ ↦ abs_nonneg _
    _ ≤ ∑ _w ∈ latticeBall d 0 ℓ, hoppingSupNorm ℓ α :=
        Finset.sum_le_sum fun w _ ↦ abs_apply_le_hoppingSupNorm hα_range w
    _ = ((2 * ℓ + 1) ^ d : ℝ) * hoppingSupNorm ℓ α := by
        simp

/-- Bound on the local density derivative numerator `|M_ε(x, ψ)| ≤ ε̃ N_{ε, x}(ψ)` for all
`ε ≥ 0`, uniform in the periodic box size `L` and nonlinearity parameter `λ`. -/
theorem abs_localDensityDerivNum_le {d ℓ : ℕ} {α : (Fin d → ℤ) → ℝ}
    (hα_even : Function.Even α) (hα_range : HasInteractionRange ℓ α)
    (L : ℕ) {ε : ℝ} (hε : 0 ≤ ε) (x : PeriodicBox d L) (ψ : PeriodicBox d L → ℂ) :
    |localDensityDerivNum α L ε x ψ| ≤
      localGrowthRate d ℓ α ε * localParticleNumber ε x ψ := by
  let K₀ : ℝ := ε * (ℓ : ℝ) * Real.exp (ε * (ℓ : ℝ) / 2)
  have hK₀ : 0 ≤ K₀ := by positivity
  rw [localDensityDerivNum_antisymm hα_even, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  have hterm : ∀ y x' : PeriodicBox d L,
      |(Real.exp (-ε * (torusInfNorm (x - y) : ℝ)) -
          Real.exp (-ε * (torusInfNorm (x - x') : ℝ))) *
        periodicHopping α L (y - x') *
        (I * (ψ y * conj (ψ x') - conj (ψ y) * ψ x')).re| ≤
        K₀ * |periodicHopping α L (y - x')| *
          (Real.exp (-ε * (torusInfNorm (x - y) : ℝ)) * ‖ψ y‖ ^ 2 +
            Real.exp (-ε * (torusInfNorm (x - x') : ℝ)) * ‖ψ x'‖ ^ 2) := by
    intro y x'
    by_cases hdist : torusInfNorm (y - x') ≤ ℓ
    · have ha_le : torusInfNorm (x - y) ≤ torusInfNorm (x - x') + ℓ := by
        have htri := torusInfNorm_add_le (x - x') (x' - y)
        rw [show (x - x') + (x' - y) = x - y by abel, torusInfNorm_sub_comm x' y] at htri
        exact htri.trans (Nat.add_le_add_left hdist _)
      have hb_le : torusInfNorm (x - x') ≤ torusInfNorm (x - y) + ℓ := by
        have htri := torusInfNorm_add_le (x - y) (y - x')
        rw [show (x - y) + (y - x') = x - x' by abel] at htri
        exact htri.trans (Nat.add_le_add_left hdist _)
      have habs_diff : |(torusInfNorm (x - y) : ℝ) - (torusInfNorm (x - x') : ℝ)| ≤ (ℓ : ℝ) := by
        rw [abs_le]
        have ha_cast : (torusInfNorm (x - y) : ℝ) ≤ (torusInfNorm (x - x') : ℝ) + (ℓ : ℝ) := by
          exact_mod_cast ha_le
        have hb_cast : (torusInfNorm (x - x') : ℝ) ≤ (torusInfNorm (x - y) : ℝ) + (ℓ : ℝ) := by
          exact_mod_cast hb_le
        exact ⟨by linarith, by linarith⟩
      have hexp := exp_diff_bound_of_abs_sub_le hε (Nat.cast_nonneg ℓ) habs_diff
      have hj := abs_re_mul_I_sub_conj_le (ψ y) (ψ x')
      rw [abs_mul, abs_mul]
      set uy : ℝ := Real.exp (-(ε / 2) * (torusInfNorm (x - y) : ℝ)) * ‖ψ y‖
      set ux' : ℝ := Real.exp (-(ε / 2) * (torusInfNorm (x - x') : ℝ)) * ‖ψ x'‖
      have hamgm : 2 * uy * ux' ≤ uy ^ 2 + ux' ^ 2 := by nlinarith [sq_nonneg (uy - ux')]
      have huy_sq : uy ^ 2 = Real.exp (-ε * (torusInfNorm (x - y) : ℝ)) * ‖ψ y‖ ^ 2 := by
        dsimp [uy]
        rw [mul_pow, ← Real.exp_nat_mul]
        congr 2
        ring
      have hux'_sq : ux' ^ 2 = Real.exp (-ε * (torusInfNorm (x - x') : ℝ)) * ‖ψ x'‖ ^ 2 := by
        dsimp [ux']
        rw [mul_pow, ← Real.exp_nat_mul]
        congr 2
        ring
      calc |Real.exp (-ε * (torusInfNorm (x - y) : ℝ)) -
              Real.exp (-ε * (torusInfNorm (x - x') : ℝ))| *
            |periodicHopping α L (y - x')| *
            |(I * (ψ y * conj (ψ x') - conj (ψ y) * ψ x')).re|
          ≤ (K₀ * Real.exp (-(ε / 2) * (torusInfNorm (x - y) : ℝ)) *
              Real.exp (-(ε / 2) * (torusInfNorm (x - x') : ℝ))) *
            |periodicHopping α L (y - x')| * (2 * ‖ψ y‖ * ‖ψ x'‖) := by
              refine mul_le_mul (mul_le_mul_of_nonneg_right hexp (abs_nonneg _)) hj
                (abs_nonneg _) ?_
              positivity
        _ = K₀ * |periodicHopping α L (y - x')| * (2 * uy * ux') := by
              dsimp [uy, ux']; ring
        _ ≤ K₀ * |periodicHopping α L (y - x')| * (uy ^ 2 + ux' ^ 2) :=
              mul_le_mul_of_nonneg_left hamgm (mul_nonneg hK₀ (abs_nonneg _))
        _ = K₀ * |periodicHopping α L (y - x')| *
              (Real.exp (-ε * (torusInfNorm (x - y) : ℝ)) * ‖ψ y‖ ^ 2 +
                Real.exp (-ε * (torusInfNorm (x - x') : ℝ)) * ‖ψ x'‖ ^ 2) := by
              rw [huy_sq, hux'_sq]
    · rw [torusInfNorm_def] at hdist
      have hzero : periodicHopping α L (y - x') = 0 := by
        rw [periodicHopping_apply]
        exact (hasInteractionRange_iff ℓ α).mp hα_range (torusEmbed (y - x'))
          (Nat.lt_of_not_ge hdist)
      rw [hzero]
      simp
  have hsum_abs : |∑ y : PeriodicBox d L, ∑ x' : PeriodicBox d L,
      (Real.exp (-ε * (torusInfNorm (x - y) : ℝ)) -
        Real.exp (-ε * (torusInfNorm (x - x') : ℝ))) *
      periodicHopping α L (y - x') *
      (I * (ψ y * conj (ψ x') - conj (ψ y) * ψ x')).re| ≤
      ∑ y : PeriodicBox d L, ∑ x' : PeriodicBox d L,
        K₀ * |periodicHopping α L (y - x')| *
          (Real.exp (-ε * (torusInfNorm (x - y) : ℝ)) * ‖ψ y‖ ^ 2 +
            Real.exp (-ε * (torusInfNorm (x - x') : ℝ)) * ‖ψ x'‖ ^ 2) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun y _ ↦ ?_)
    exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x' _ ↦ hterm y x')
  have hhop_left : ∀ y : PeriodicBox d L,
      (∑ x' : PeriodicBox d L, |periodicHopping α L (y - x')|) ≤
        ((2 * ℓ + 1) ^ d : ℝ) * hoppingSupNorm ℓ α := by
    intro y
    have heq : (∑ x' : PeriodicBox d L, |periodicHopping α L (y - x')|) =
        ∑ z : PeriodicBox d L, |periodicHopping α L z| :=
      Equiv.sum_comp (Equiv.subLeft y) fun z ↦ |periodicHopping α L z|
    rw [heq]
    exact sum_abs_periodicHopping_le hα_range L
  have hhop_right : ∀ x' : PeriodicBox d L,
      (∑ y : PeriodicBox d L, |periodicHopping α L (y - x')|) ≤
        ((2 * ℓ + 1) ^ d : ℝ) * hoppingSupNorm ℓ α := by
    intro x'
    have heq : (∑ y : PeriodicBox d L, |periodicHopping α L (y - x')|) =
        ∑ z : PeriodicBox d L, |periodicHopping α L z| :=
      Equiv.sum_comp (Equiv.subRight x') fun z ↦ |periodicHopping α L z|
    rw [heq]
    exact sum_abs_periodicHopping_le hα_range L
  have hsplit : (∑ y : PeriodicBox d L, ∑ x' : PeriodicBox d L,
      K₀ * |periodicHopping α L (y - x')| *
        (Real.exp (-ε * (torusInfNorm (x - y) : ℝ)) * ‖ψ y‖ ^ 2 +
          Real.exp (-ε * (torusInfNorm (x - x') : ℝ)) * ‖ψ x'‖ ^ 2)) =
      K₀ * (∑ y : PeriodicBox d L, Real.exp (-ε * (torusInfNorm (x - y) : ℝ)) * ‖ψ y‖ ^ 2 *
          ∑ x' : PeriodicBox d L, |periodicHopping α L (y - x')|) +
      K₀ * (∑ x' : PeriodicBox d L, Real.exp (-ε * (torusInfNorm (x - x') : ℝ)) * ‖ψ x'‖ ^ 2 *
          ∑ y : PeriodicBox d L, |periodicHopping α L (y - x')|) := by
    simp_rw [mul_add, Finset.sum_add_distrib]
    congr 1
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x' _ ↦ by ring
    · rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x' _ ↦ ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ ↦ by ring
  have hpart1 : (∑ y : PeriodicBox d L, Real.exp (-ε * (torusInfNorm (x - y) : ℝ)) * ‖ψ y‖ ^ 2 *
      ∑ x' : PeriodicBox d L, |periodicHopping α L (y - x')|) ≤
      localParticleNumber ε x ψ * (((2 * ℓ + 1) ^ d : ℝ) * hoppingSupNorm ℓ α) := by
    rw [localParticleNumber_apply, Finset.sum_mul]
    refine Finset.sum_le_sum fun y _ ↦ mul_le_mul_of_nonneg_left (hhop_left y) ?_
    positivity
  have hpart2 : (∑ x' : PeriodicBox d L,
      Real.exp (-ε * (torusInfNorm (x - x') : ℝ)) * ‖ψ x'‖ ^ 2 *
      ∑ y : PeriodicBox d L, |periodicHopping α L (y - x')|) ≤
      localParticleNumber ε x ψ * (((2 * ℓ + 1) ^ d : ℝ) * hoppingSupNorm ℓ α) := by
    rw [localParticleNumber_apply, Finset.sum_mul]
    refine Finset.sum_le_sum fun x' _ ↦ mul_le_mul_of_nonneg_left (hhop_right x') ?_
    positivity
  have htotal : (∑ y : PeriodicBox d L, ∑ x' : PeriodicBox d L,
      K₀ * |periodicHopping α L (y - x')| *
        (Real.exp (-ε * (torusInfNorm (x - y) : ℝ)) * ‖ψ y‖ ^ 2 +
          Real.exp (-ε * (torusInfNorm (x - x') : ℝ)) * ‖ψ x'‖ ^ 2)) ≤
      2 * localGrowthRate d ℓ α ε * localParticleNumber ε x ψ := by
    rw [hsplit]
    have h1 := mul_le_mul_of_nonneg_left hpart1 hK₀
    have h2 := mul_le_mul_of_nonneg_left hpart2 hK₀
    have hrate : localGrowthRate d ℓ α ε =
        K₀ * (((2 * ℓ + 1) ^ d : ℝ) * hoppingSupNorm ℓ α) := by
      dsimp [K₀]; rw [localGrowthRate_def]; ring
    have hprod :
        K₀ * (localParticleNumber ε x ψ * (((2 * ℓ + 1) ^ d : ℝ) * hoppingSupNorm ℓ α)) =
          localGrowthRate d ℓ α ε * localParticleNumber ε x ψ := by
      rw [hrate]; ring
    linarith [h1, h2, hprod]
  linarith [hsum_abs.trans htotal]

/-- Grönwall differential inequality `f' ≤ K f` on `(0, t)` implying `f(t) ≤ e^{K t} f(0)` for
continuous `f` on `[0, t]`. -/
theorem le_exp_mul_of_deriv_le {f f' : ℝ → ℝ} {K t : ℝ} (ht : 0 ≤ t)
    (hcont : ContinuousOn f (Icc 0 t))
    (hderiv : ∀ s ∈ Ioo 0 t, HasDerivAt f (f' s) s)
    (hbound : ∀ s ∈ Ioo 0 t, f' s ≤ K * f s) :
    f t ≤ Real.exp (K * t) * f 0 := by
  let g : ℝ → ℝ := fun s ↦ Real.exp (-K * s) * f s
  have hg_cont : ContinuousOn g (Icc 0 t) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul hcont
  have hg_hasDeriv : ∀ s ∈ Ioo 0 t,
      HasDerivAt g ((-K * Real.exp (-K * s)) * f s + Real.exp (-K * s) * f' s) s := by
    intro s hs
    have hexp : HasDerivAt (fun τ ↦ Real.exp (-K * τ)) (-K * Real.exp (-K * s)) s := by
      simpa [mul_comm] using (hasDerivAt_id s |>.const_mul (-K)).exp
    exact hexp.mul (hderiv s hs)
  have hg_diff : DifferentiableOn ℝ g (interior (Icc 0 t)) := by
    rw [interior_Icc]
    intro s hs
    exact (hg_hasDeriv s hs).differentiableAt.differentiableWithinAt
  have hg_nonpos : ∀ s ∈ interior (Icc 0 t), deriv g s ≤ 0 := by
    rw [interior_Icc]
    intro s hs
    rw [(hg_hasDeriv s hs).deriv]
    have hexp_pos : 0 < Real.exp (-K * s) := Real.exp_pos _
    nlinarith [hbound s hs]
  have hanti : AntitoneOn g (Icc 0 t) :=
    antitoneOn_of_deriv_nonpos (convex_Icc 0 t) hg_cont hg_diff hg_nonpos
  have hgt : g t ≤ g 0 := hanti (left_mem_Icc.mpr ht) (right_mem_Icc.mpr ht) ht
  have hg0 : g 0 = f 0 := by simp [g]
  rw [hg0] at hgt
  calc f t
      = Real.exp (K * t) * (Real.exp (-K * t) * f t) := by
        rw [← mul_assoc, ← Real.exp_add]
        simp
    _ ≤ Real.exp (K * t) * f 0 :=
        mul_le_mul_of_nonneg_left hgt (Real.exp_pos _).le

/-- Exponential bound on the local particle number density `Q_{ε, x}(ψ_t) ≤ e^{ε̃ t} Q_{ε, x}(ψ_0)`
for any nonnegative localization parameter `ε ≥ 0` and time `t ≥ 0`. -/
theorem control_of_local_particle_number_of_nonneg {d L ℓ : ℕ} {α : (Fin d → ℤ) → ℝ}
    {lam : ℝ} {ψ₀ : PeriodicBox d L → ℂ} {ψ : ℝ → PeriodicBox d L → ℂ}
    (hα_even : Function.Even α) (hα_range : HasInteractionRange ℓ α)
    (hsol : IsFiniteSolution α lam L ψ₀ ψ) {ε : ℝ} (hε : 0 ≤ ε)
    (x : PeriodicBox d L) {t : ℝ} (ht : 0 ≤ t) :
    localParticleDensity ε x (ψ t) ≤
      Real.exp (localGrowthRate d ℓ α ε * t) * localParticleDensity ε x ψ₀ := by
  let f : ℝ → ℝ := fun s ↦ localParticleDensity ε x (ψ s)
  let f' : ℝ → ℝ := fun s ↦
    (localNormalization d L ε)⁻¹ * localDensityDerivNum α L ε x (ψ s)
  have hf_within : ∀ s ∈ Ici (0 : ℝ), HasDerivWithinAt f (f' s) (Ici 0) s :=
    fun s hs ↦ hasDerivWithinAt_localParticleDensity hsol ε x hs
  have hf_cont : ContinuousOn f (Icc 0 t) :=
    fun s hs ↦ (hf_within s (Icc_subset_Ici_self hs)).continuousWithinAt.mono
      Icc_subset_Ici_self
  have hf_deriv : ∀ s ∈ Ioo 0 t, HasDerivAt f (f' s) s :=
    fun s hs ↦ (hf_within s hs.1.le).hasDerivAt (Ici_mem_nhds hs.1)
  have hf_bound : ∀ s ∈ Ioo 0 t, f' s ≤ localGrowthRate d ℓ α ε * f s := by
    intro s _
    dsimp [f, f']
    rw [localParticleDensity_def]
    have hnum := (le_abs_self _).trans
      (abs_localDensityDerivNum_le hα_even hα_range L hε x (ψ s))
    have hinv : 0 ≤ (localNormalization d L ε)⁻¹ :=
      inv_nonneg.mpr (localNormalization_pos d L ε).le
    calc (localNormalization d L ε)⁻¹ * localDensityDerivNum α L ε x (ψ s)
        ≤ (localNormalization d L ε)⁻¹ *
            (localGrowthRate d ℓ α ε * localParticleNumber ε x (ψ s)) :=
          mul_le_mul_of_nonneg_left hnum hinv
      _ = localGrowthRate d ℓ α ε *
            ((localNormalization d L ε)⁻¹ * localParticleNumber ε x (ψ s)) := by ring
  have hle := le_exp_mul_of_deriv_le ht hf_cont hf_deriv hf_bound
  have h0 : ψ 0 = ψ₀ := ((isFiniteSolution_iff α lam L ψ₀ ψ).mp hsol).1
  simpa [f, h0] using hle

/-- Exponential growth control of the local particle number density
`|Q_{ε, x}(ψ_t)| ≤ e^{ε̃ t} |Q_{ε, x}(ψ_0)|` for `ε ∈ (0, 1 / (2ℓ))` and `t ≥ 0`. -/
theorem control_of_local_particle_number {d L ℓ : ℕ} {α : (Fin d → ℤ) → ℝ}
    {lam : ℝ} {ψ₀ : PeriodicBox d L → ℂ} {ψ : ℝ → PeriodicBox d L → ℂ}
    (hα_even : Function.Even α) (hα_range : HasInteractionRange ℓ α)
    (hsol : IsFiniteSolution α lam L ψ₀ ψ)
    {ε : ℝ} (hε : ε ∈ Ioo 0 (1 / (2 * (ℓ : ℝ))))
    (x : PeriodicBox d L) {t : ℝ} (ht : 0 ≤ t) :
    |localParticleDensity ε x (ψ t)| ≤
      Real.exp (localGrowthRate d ℓ α ε * t) * |localParticleDensity ε x ψ₀| := by
  rw [abs_of_nonneg (localParticleDensity_nonneg ε x (ψ t)),
    abs_of_nonneg (localParticleDensity_nonneg ε x ψ₀)]
  exact control_of_local_particle_number_of_nonneg hα_even hα_range hsol hε.1.le x ht

/-- Exponential growth bound `N_{ε, x}(ψ_t) ≤ e^{ε̃ t} N_{ε, x}(ψ_0)` for the unnormalized local
particle number. -/
theorem localParticleNumber_le {d L ℓ : ℕ} {α : (Fin d → ℤ) → ℝ}
    {lam : ℝ} {ψ₀ : PeriodicBox d L → ℂ} {ψ : ℝ → PeriodicBox d L → ℂ}
    (hα_even : Function.Even α) (hα_range : HasInteractionRange ℓ α)
    (hsol : IsFiniteSolution α lam L ψ₀ ψ) {ε : ℝ} (hε : 0 ≤ ε)
    (x : PeriodicBox d L) {t : ℝ} (ht : 0 ≤ t) :
    localParticleNumber ε x (ψ t) ≤
      Real.exp (localGrowthRate d ℓ α ε * t) * localParticleNumber ε x ψ₀ := by
  have hQ := control_of_local_particle_number_of_nonneg hα_even hα_range hsol hε x ht
  have hS : 0 < localNormalization d L ε := localNormalization_pos d L ε
  have hmul := mul_le_mul_of_nonneg_left hQ hS.le
  simp only [localParticleDensity_def] at hmul
  calc localParticleNumber ε x (ψ t)
      = localNormalization d L ε *
          ((localNormalization d L ε)⁻¹ * localParticleNumber ε x (ψ t)) := by
        rw [← mul_assoc, mul_inv_cancel₀ hS.ne', one_mul]
    _ ≤ localNormalization d L ε *
          (Real.exp (localGrowthRate d ℓ α ε * t) *
            ((localNormalization d L ε)⁻¹ * localParticleNumber ε x ψ₀)) := hmul
    _ = Real.exp (localGrowthRate d ℓ α ε * t) * localParticleNumber ε x ψ₀ := by
        rw [mul_left_comm (localNormalization d L ε), ← mul_assoc (localNormalization d L ε),
          mul_inv_cancel₀ hS.ne', one_mul]

/-- Pointwise squared-amplitude bound `|ψ_t(x)|^2 ≤ e^{ε̃ t} N_{ε, x}(ψ_0)`. -/
theorem norm_sq_le_localParticleNumber_init {d L ℓ : ℕ} {α : (Fin d → ℤ) → ℝ}
    {lam : ℝ} {ψ₀ : PeriodicBox d L → ℂ} {ψ : ℝ → PeriodicBox d L → ℂ}
    (hα_even : Function.Even α) (hα_range : HasInteractionRange ℓ α)
    (hsol : IsFiniteSolution α lam L ψ₀ ψ) {ε : ℝ} (hε : 0 ≤ ε)
    (x : PeriodicBox d L) {t : ℝ} (ht : 0 ≤ t) :
    ‖ψ t x‖ ^ 2 ≤ Real.exp (localGrowthRate d ℓ α ε * t) * localParticleNumber ε x ψ₀ :=
  (norm_sq_le_localParticleNumber ε x (ψ t)).trans
    (localParticleNumber_le hα_even hα_range hsol hε x ht)

/-! ### Pointwise and uniform-in-`L` weighted norm propagation -/

/-- Finite-sum `ℓ^1 ↪ ℓ^2` inequality `∑_{i ∈ s} f(i)^2 ≤ (∑_{i ∈ s} f(i))^2` for nonnegative
summands. -/
theorem sum_sq_le_sq_sum_nonneg {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) :
    (∑ i ∈ s, f i ^ 2) ≤ (∑ i ∈ s, f i) ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have ha0 : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
    have hs0 : 0 ≤ ∑ i ∈ s, f i :=
      Finset.sum_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hih := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    nlinarith

/-- Pointwise amplitude bound
`|ψ_t(x)| ≤ e^{ε̃ t} ∑_{y ∈ Λ_L} e^{-(ε / 2) |x - y|_L} |ψ_0(y)|` along a finite periodic DNLS
solution. -/
theorem norm_le_sum_init {d L ℓ : ℕ} {α : (Fin d → ℤ) → ℝ}
    {lam : ℝ} {ψ₀ : PeriodicBox d L → ℂ} {ψ : ℝ → PeriodicBox d L → ℂ}
    (hα_even : Function.Even α) (hα_range : HasInteractionRange ℓ α)
    (hsol : IsFiniteSolution α lam L ψ₀ ψ) {ε : ℝ} (hε : 0 ≤ ε)
    (x : PeriodicBox d L) {t : ℝ} (ht : 0 ≤ t) :
    ‖ψ t x‖ ≤ Real.exp (localGrowthRate d ℓ α ε * t) *
      ∑ y : PeriodicBox d L, Real.exp (-(ε / 2) * (torusInfNorm (x - y) : ℝ)) * ‖ψ₀ y‖ := by
  let g : PeriodicBox d L → ℝ :=
    fun y ↦ Real.exp (-(ε / 2) * (torusInfNorm (x - y) : ℝ)) * ‖ψ₀ y‖
  have hg_nn : ∀ y, 0 ≤ g y := fun y ↦ mul_nonneg (Real.exp_pos _).le (norm_nonneg _)
  have hg_sq : localParticleNumber ε x ψ₀ = ∑ y : PeriodicBox d L, g y ^ 2 := by
    rw [localParticleNumber_apply]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    dsimp [g]
    rw [mul_pow, ← Real.exp_nat_mul]
    congr 2
    ring
  have hsum_nn : 0 ≤ ∑ y : PeriodicBox d L, g y := Finset.sum_nonneg fun y _ ↦ hg_nn y
  have hK : 0 ≤ localGrowthRate d ℓ α ε * t := mul_nonneg (localGrowthRate_nonneg hε) ht
  have hexp_le : Real.exp (localGrowthRate d ℓ α ε * t) ≤
      (Real.exp (localGrowthRate d ℓ α ε * t)) ^ 2 := by
    rw [← Real.exp_nat_mul]
    exact Real.exp_le_exp.mpr (by push_cast; linarith)
  have hsq : ‖ψ t x‖ ^ 2 ≤
      (Real.exp (localGrowthRate d ℓ α ε * t) * ∑ y : PeriodicBox d L, g y) ^ 2 := by
    calc ‖ψ t x‖ ^ 2
        ≤ Real.exp (localGrowthRate d ℓ α ε * t) * localParticleNumber ε x ψ₀ :=
          norm_sq_le_localParticleNumber_init hα_even hα_range hsol hε x ht
      _ = Real.exp (localGrowthRate d ℓ α ε * t) * ∑ y : PeriodicBox d L, g y ^ 2 := by
          rw [hg_sq]
      _ ≤ (Real.exp (localGrowthRate d ℓ α ε * t)) ^ 2 * (∑ y : PeriodicBox d L, g y) ^ 2 :=
          mul_le_mul hexp_le (sum_sq_le_sq_sum_nonneg Finset.univ g fun y _ ↦ hg_nn y)
            (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (by positivity)
      _ = (Real.exp (localGrowthRate d ℓ α ε * t) * ∑ y : PeriodicBox d L, g y) ^ 2 := by
          ring
  have hrhs_nn : 0 ≤ Real.exp (localGrowthRate d ℓ α ε * t) * ∑ y : PeriodicBox d L, g y :=
    mul_nonneg (Real.exp_pos _).le hsum_nn
  rw [sq_le_sq, abs_of_nonneg (norm_nonneg _), abs_of_nonneg hrhs_nn] at hsq
  exact hsq

/-- General weighted pointwise bound on `Λ_L` for positive weights `Φ : ℤ^d → (0, ∞)` and
`L`-truncated initial data. -/
theorem weighted_torus_bound {d L ℓ : ℕ} {α : (Fin d → ℤ) → ℝ} {lam : ℝ}
    {Φ : (Fin d → ℤ) → ℝ} (hΦ : ∀ u, 0 < Φ u)
    {ψ₀ : (Fin d → ℤ) → ℂ} {ψL : ℝ → PeriodicBox d L → ℂ}
    (hα_even : Function.Even α) (hα_range : HasInteractionRange ℓ α)
    (hsol : IsFiniteSolution α lam L (truncPeriodic d L ψ₀) ψL)
    (hψ₀ : ψ₀ ∈ weightedSpace Φ) {ε : ℝ} (hε : 0 ≤ ε)
    {t : ℝ} (ht : 0 ≤ t) (x : PeriodicBox d L) :
    ‖ψL t x‖ * Φ (torusEmbed x) ≤
      Real.exp (localGrowthRate d ℓ α ε * t) *
        (∑ y : PeriodicBox d L,
          Real.exp (-(ε / 2) * (torusInfNorm (x - y) : ℝ)) *
            (Φ (torusEmbed x) / Φ (torusEmbed y))) *
        weightedNorm Φ ψ₀ := by
  have hpt := norm_le_sum_init hα_even hα_range hsol hε x ht
  calc ‖ψL t x‖ * Φ (torusEmbed x)
      ≤ (Real.exp (localGrowthRate d ℓ α ε * t) *
          ∑ y : PeriodicBox d L,
            Real.exp (-(ε / 2) * (torusInfNorm (x - y) : ℝ)) *
              ‖truncPeriodic d L ψ₀ y‖) * Φ (torusEmbed x) :=
        mul_le_mul_of_nonneg_right hpt (hΦ (torusEmbed x)).le
    _ = Real.exp (localGrowthRate d ℓ α ε * t) *
          ∑ y : PeriodicBox d L,
            Real.exp (-(ε / 2) * (torusInfNorm (x - y) : ℝ)) *
              (Φ (torusEmbed x) / Φ (torusEmbed y)) *
              (‖ψ₀ (torusEmbed y)‖ * Φ (torusEmbed y)) := by
        rw [mul_assoc, Finset.sum_mul]
        congr 1
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        have hy_ne : Φ (torusEmbed y) ≠ 0 := (hΦ (torusEmbed y)).ne'
        rw [truncPeriodic_apply]
        field_simp [hy_ne]
    _ ≤ Real.exp (localGrowthRate d ℓ α ε * t) *
          ∑ y : PeriodicBox d L,
            Real.exp (-(ε / 2) * (torusInfNorm (x - y) : ℝ)) *
              (Φ (torusEmbed x) / Φ (torusEmbed y)) * weightedNorm Φ ψ₀ := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun y _ ↦ ?_) (Real.exp_pos _).le
        refine mul_le_mul_of_nonneg_left (mul_weight_le_weightedNorm hψ₀ (torusEmbed y)) ?_
        have hpos_x := (hΦ (torusEmbed x)).le
        have hpos_y := (hΦ (torusEmbed y)).le
        positivity
    _ = Real.exp (localGrowthRate d ℓ α ε * t) *
          (∑ y : PeriodicBox d L,
            Real.exp (-(ε / 2) * (torusInfNorm (x - y) : ℝ)) *
              (Φ (torusEmbed x) / Φ (torusEmbed y))) *
          weightedNorm Φ ψ₀ := by
        rw [← Finset.sum_mul, mul_assoc]

private lemma sum_torusEmbed_le_tsum {d L : ℕ} {g : (Fin d → ℤ) → ℝ}
    (hg_nn : ∀ u, 0 ≤ g u) (hg_sum : Summable g) :
    (∑ w : PeriodicBox d L, g (torusEmbed w)) ≤ ∑' u : Fin d → ℤ, g u := by
  classical
  let S : Finset (Fin d → ℤ) := Finset.univ.image (torusEmbed (d := d) (L := L))
  have himg : (∑ w : PeriodicBox d L, g (torusEmbed w)) = ∑ u ∈ S, g u := by
    dsimp [S]
    rw [Finset.sum_image fun z _ w _ hzw ↦ torusEmbed_injective d L hzw]
  rw [himg]
  exact hg_sum.sum_le_tsum S fun u _ ↦ hg_nn u

/-- `L`-independent propagation constant
`∑_{u ∈ ℤ^d} e^{-((1 / (4ℓ) - q) / 2) |u|_∞}` for the exponentially weighted space `U_q`. -/
noncomputable def expPropConst (d ℓ : ℕ) (q : ℝ) : ℝ :=
  ∑' u : Fin d → ℤ, Real.exp (-((1 / (4 * (ℓ : ℝ)) - q) / 2) * (latticeInfNorm u : ℝ))

theorem expPropConst_def (d ℓ : ℕ) (q : ℝ) :
    expPropConst d ℓ q =
      ∑' u : Fin d → ℤ, Real.exp (-((1 / (4 * (ℓ : ℝ)) - q) / 2) * (latticeInfNorm u : ℝ)) := by
  rfl

theorem expPropConst_nonneg (d ℓ : ℕ) (q : ℝ) : 0 ≤ expPropConst d ℓ q := by
  rw [expPropConst_def]
  exact tsum_nonneg fun _ ↦ (Real.exp_pos _).le

/-- Uniform-in-`L` propagation of the `U_q` norm along periodic-truncation DNLS trajectories for
`q ∈ (0, 1 / (4ℓ))`. -/
theorem expNorm_embedPeriodic_le {d L ℓ : ℕ} {α : (Fin d → ℤ) → ℝ} {lam : ℝ}
    {ψ₀ : (Fin d → ℤ) → ℂ} {ψL : ℝ → PeriodicBox d L → ℂ}
    (hα_even : Function.Even α) (hα_range : HasInteractionRange ℓ α) (hℓ : 0 < ℓ)
    (hsol : IsFiniteSolution α lam L (truncPeriodic d L ψ₀) ψL)
    {q : ℝ} (hq : q ∈ Ioo 0 (1 / (4 * (ℓ : ℝ)))) (hψ₀ : ψ₀ ∈ expSpace d q)
    {t : ℝ} (ht : 0 ≤ t) :
    embedPeriodic d L (ψL t) ∈ expSpace d q ∧
      expNorm d q (embedPeriodic d L (ψL t)) ≤
        expPropConst d ℓ q *
          Real.exp (localGrowthRate d ℓ α (q + 1 / (4 * (ℓ : ℝ))) * t) *
          expNorm d q ψ₀ := by
  have hψ₀_w : ψ₀ ∈ weightedSpace (expWeight d q) := by simpa using hψ₀
  have hnorm_nn : 0 ≤ expNorm d q ψ₀ := by
    rw [expNorm_def]
    exact weightedNorm_nonneg (fun u ↦ (expWeight_pos d q u).le) hψ₀_w
  let ε : ℝ := q + 1 / (4 * (ℓ : ℝ))
  have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := Nat.cast_pos.mpr hℓ
  have hε_nn : 0 ≤ ε := by
    dsimp [ε]
    linarith [hq.1, div_pos one_pos (mul_pos (by norm_num : (0 : ℝ) < 4) hℓ_pos)]
  have ha_pos : 0 < (1 / (4 * (ℓ : ℝ)) - q) / 2 := by linarith [hq.2]
  have hgoal_iff : (embedPeriodic d L (ψL t) ∈ expSpace d q ∧
      expNorm d q (embedPeriodic d L (ψL t)) ≤
        expPropConst d ℓ q * Real.exp (localGrowthRate d ℓ α ε * t) * expNorm d q ψ₀) ↔
      0 ≤ expPropConst d ℓ q * Real.exp (localGrowthRate d ℓ α ε * t) * expNorm d q ψ₀ ∧
        ∀ x : Fin d → ℤ, ‖embedPeriodic d L (ψL t) x‖ * expWeight d q x ≤
          expPropConst d ℓ q * Real.exp (localGrowthRate d ℓ α ε * t) * expNorm d q ψ₀ := by
    rw [expNorm_def]
    exact Iff.trans (and_congr_left' (by simp))
      (mem_weightedSpace_and_weightedNorm_le_iff (fun u ↦ (expWeight_pos d q u).le) _ _)
  rw [hgoal_iff]
  refine ⟨mul_nonneg (mul_nonneg (expPropConst_nonneg d ℓ q) (Real.exp_pos _).le) hnorm_nn,
    fun x ↦ ?_⟩
  let z : PeriodicBox d L := torusProj L x
  have hproj_le : latticeInfNorm (torusEmbed z) ≤ latticeInfNorm x :=
    latticeInfNorm_torusEmbed_torusProj_le x
  have hw_le : expWeight d q x ≤ expWeight d q (torusEmbed z) := by
    simp only [expWeight_apply]
    apply Real.exp_le_exp.mpr
    have hcast : (latticeInfNorm (torusEmbed z) : ℝ) ≤ (latticeInfNorm x : ℝ) := by
      exact_mod_cast hproj_le
    nlinarith [hq.1]
  have htorus := weighted_torus_bound (fun u ↦ expWeight_pos d q u) hα_even hα_range
    hsol hψ₀_w hε_nn ht z
  have hsum_le : (∑ y : PeriodicBox d L,
      Real.exp (-(ε / 2) * (torusInfNorm (z - y) : ℝ)) *
        (expWeight d q (torusEmbed z) / expWeight d q (torusEmbed y))) ≤
      expPropConst d ℓ q := by
    have hpt : ∀ y : PeriodicBox d L,
        Real.exp (-(ε / 2) * (torusInfNorm (z - y) : ℝ)) *
          (expWeight d q (torusEmbed z) / expWeight d q (torusEmbed y)) ≤
        Real.exp (-((1 / (4 * (ℓ : ℝ)) - q) / 2) * (torusInfNorm (z - y) : ℝ)) := by
      intro y
      simp only [expWeight_apply, ← Real.exp_sub, ← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have htri : torusInfNorm y ≤ torusInfNorm z + torusInfNorm (z - y) := by
        have h := torusInfNorm_add_le z (y - z)
        rwa [show z + (y - z) = y by abel, torusInfNorm_sub_comm y z] at h
      have htri_cast : (torusInfNorm y : ℝ) ≤
          (torusInfNorm z : ℝ) + (torusInfNorm (z - y) : ℝ) := by
        exact_mod_cast htri
      rw [← torusInfNorm_def z, ← torusInfNorm_def y]
      dsimp [ε]
      nlinarith [hq.1]
    calc (∑ y : PeriodicBox d L,
          Real.exp (-(ε / 2) * (torusInfNorm (z - y) : ℝ)) *
            (expWeight d q (torusEmbed z) / expWeight d q (torusEmbed y)))
        ≤ ∑ y : PeriodicBox d L,
            Real.exp (-((1 / (4 * (ℓ : ℝ)) - q) / 2) * (torusInfNorm (z - y) : ℝ)) :=
          Finset.sum_le_sum fun y _ ↦ hpt y
      _ = ∑ y : PeriodicBox d L,
            Real.exp (-((1 / (4 * (ℓ : ℝ)) - q) / 2) *
              (latticeInfNorm (torusEmbed (z - y)) : ℝ)) := by
          simp_rw [torusInfNorm_def]
      _ = ∑ w : PeriodicBox d L,
            Real.exp (-((1 / (4 * (ℓ : ℝ)) - q) / 2) * (latticeInfNorm (torusEmbed w) : ℝ)) :=
          Equiv.sum_comp (Equiv.subLeft z) fun w ↦
            Real.exp (-((1 / (4 * (ℓ : ℝ)) - q) / 2) * (latticeInfNorm (torusEmbed w) : ℝ))
      _ ≤ expPropConst d ℓ q := by
          rw [expPropConst_def]
          exact sum_torusEmbed_le_tsum (fun _ ↦ (Real.exp_pos _).le)
            (summable_exp_neg_latticeInfNorm ha_pos)
  calc ‖embedPeriodic d L (ψL t) x‖ * expWeight d q x
      = ‖ψL t z‖ * expWeight d q x := by simp [z]
    _ ≤ ‖ψL t z‖ * expWeight d q (torusEmbed z) :=
        mul_le_mul_of_nonneg_left hw_le (norm_nonneg _)
    _ ≤ Real.exp (localGrowthRate d ℓ α ε * t) *
          (∑ y : PeriodicBox d L,
            Real.exp (-(ε / 2) * (torusInfNorm (z - y) : ℝ)) *
              (expWeight d q (torusEmbed z) / expWeight d q (torusEmbed y))) *
          weightedNorm (expWeight d q) ψ₀ := htorus
    _ ≤ Real.exp (localGrowthRate d ℓ α ε * t) * expPropConst d ℓ q * expNorm d q ψ₀ := by
        rw [← expNorm_def]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hsum_le (Real.exp_pos _).le) hnorm_nn
    _ = expPropConst d ℓ q * Real.exp (localGrowthRate d ℓ α ε * t) * expNorm d q ψ₀ := by
        ring

/-- Power-law weight ratio bound `A^{-p} / B^{-p} ≤ W^{|p|}` for `A, B > 0` satisfying
`B ≤ A W` and `A ≤ B W`. -/
theorem ratio_rpow_le_of_mul_bounds {A B W : ℝ} (hA : 0 < A) (hB : 0 < B)
    (hBA : B ≤ A * W) (hAB : A ≤ B * W) (p : ℝ) :
    A ^ (-p) / B ^ (-p) ≤ W ^ |p| := by
  rcases le_or_gt 0 p with hp | hp
  · rw [abs_of_nonneg hp]
    have hdiv : B / A ≤ W := (div_le_iff₀ hA).mpr (by linarith)
    have hpow : (B / A) ^ p ≤ W ^ p := Real.rpow_le_rpow (div_nonneg hB.le hA.le) hdiv hp
    have heq : A ^ (-p) / B ^ (-p) = (B / A) ^ p := by
      rw [Real.div_rpow hB.le hA.le, Real.rpow_neg hA.le, Real.rpow_neg hB.le,
        div_inv_eq_mul, inv_mul_eq_div]
    exact heq.trans_le hpow
  · rw [abs_of_neg hp]
    have hdiv : A / B ≤ W := (div_le_iff₀ hB).mpr (by linarith)
    have hpow : (A / B) ^ (-p) ≤ W ^ (-p) :=
      Real.rpow_le_rpow (div_nonneg hA.le hB.le) hdiv (by linarith)
    have heq : A ^ (-p) / B ^ (-p) = (A / B) ^ (-p) :=
      (Real.div_rpow hA.le hB.le (-p)).symm
    exact heq.trans_le hpow

/-- `L`-independent propagation constant
`∑_{u ∈ ℤ^d} e^{-(1 / (8ℓ)) |u|_∞} (1 + √d |u|_∞)^{|p|}` for the power-law space `X_p`. -/
noncomputable def powerLawPropConst (d ℓ : ℕ) (p : ℝ) : ℝ :=
  ∑' u : Fin d → ℤ,
    Real.exp (-(1 / (8 * (ℓ : ℝ))) * (latticeInfNorm u : ℝ)) *
      (1 + Real.sqrt d * (latticeInfNorm u : ℝ)) ^ |p|

theorem powerLawPropConst_def (d ℓ : ℕ) (p : ℝ) :
    powerLawPropConst d ℓ p =
      ∑' u : Fin d → ℤ,
        Real.exp (-(1 / (8 * (ℓ : ℝ))) * (latticeInfNorm u : ℝ)) *
          (1 + Real.sqrt d * (latticeInfNorm u : ℝ)) ^ |p| := by
  rfl

theorem powerLawPropConst_nonneg (d ℓ : ℕ) (p : ℝ) : 0 ≤ powerLawPropConst d ℓ p := by
  rw [powerLawPropConst_def]
  exact tsum_nonneg fun _ ↦ mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg (by positivity) _)

/-- Uniform-in-`L` weighted bound on `Λ_L` for arbitrary real power-law exponent `p ∈ ℝ` along
periodic-truncation DNLS trajectories. -/
theorem powerLaw_torus_bound {d L ℓ : ℕ} {α : (Fin d → ℤ) → ℝ} {lam : ℝ}
    {ψ₀ : (Fin d → ℤ) → ℂ} {ψL : ℝ → PeriodicBox d L → ℂ}
    (hα_even : Function.Even α) (hα_range : HasInteractionRange ℓ α) (hℓ : 0 < ℓ)
    (hsol : IsFiniteSolution α lam L (truncPeriodic d L ψ₀) ψL)
    {p : ℝ} (hψ₀ : ψ₀ ∈ powerLawSpace d p)
    {t : ℝ} (ht : 0 ≤ t) (z : PeriodicBox d L) :
    ‖ψL t z‖ * powerLawWeight d p (torusEmbed z) ≤
      powerLawPropConst d ℓ p *
        Real.exp (localGrowthRate d ℓ α (1 / (4 * (ℓ : ℝ))) * t) *
        powerLawNorm d p ψ₀ := by
  have hψ₀_w : ψ₀ ∈ weightedSpace (powerLawWeight d p) := by simpa using hψ₀
  have hnorm_nn : 0 ≤ powerLawNorm d p ψ₀ := by
    rw [powerLawNorm_def]
    exact weightedNorm_nonneg (fun u ↦ (powerLawWeight_pos d p u).le) hψ₀_w
  have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := Nat.cast_pos.mpr hℓ
  let ε : ℝ := 1 / (4 * (ℓ : ℝ))
  have hε_nn : 0 ≤ ε := by positivity
  have ha_pos : 0 < 1 / (8 * (ℓ : ℝ)) := by positivity
  have htorus := weighted_torus_bound (fun u ↦ powerLawWeight_pos d p u) hα_even hα_range
    hsol hψ₀_w hε_nn ht z
  have hsum_le : (∑ y : PeriodicBox d L,
      Real.exp (-(ε / 2) * (torusInfNorm (z - y) : ℝ)) *
        (powerLawWeight d p (torusEmbed z) / powerLawWeight d p (torusEmbed y))) ≤
      powerLawPropConst d ℓ p := by
    have hpt : ∀ y : PeriodicBox d L,
        Real.exp (-(ε / 2) * (torusInfNorm (z - y) : ℝ)) *
          (powerLawWeight d p (torusEmbed z) / powerLawWeight d p (torusEmbed y)) ≤
        Real.exp (-(1 / (8 * (ℓ : ℝ))) * (torusInfNorm (z - y) : ℝ)) *
          (1 + Real.sqrt d * (torusInfNorm (z - y) : ℝ)) ^ |p| := by
      intro y
      have hBA := japaneseBracket_torusEmbed_le_mul z y
      have hAB := japaneseBracket_torusEmbed_le_mul y z
      rw [torusInfNorm_sub_comm y z] at hAB
      have hratio := ratio_rpow_le_of_mul_bounds (japaneseBracket_pos (torusEmbed z))
        (japaneseBracket_pos (torusEmbed y)) hBA hAB p
      have heps : -(ε / 2) = -(1 / (8 * (ℓ : ℝ))) := by dsimp [ε]; ring
      simp only [powerLawWeight_apply]
      rw [heps]
      exact mul_le_mul_of_nonneg_left hratio (Real.exp_pos _).le
    calc (∑ y : PeriodicBox d L,
          Real.exp (-(ε / 2) * (torusInfNorm (z - y) : ℝ)) *
            (powerLawWeight d p (torusEmbed z) / powerLawWeight d p (torusEmbed y)))
        ≤ ∑ y : PeriodicBox d L,
            Real.exp (-(1 / (8 * (ℓ : ℝ))) * (torusInfNorm (z - y) : ℝ)) *
              (1 + Real.sqrt d * (torusInfNorm (z - y) : ℝ)) ^ |p| :=
          Finset.sum_le_sum fun y _ ↦ hpt y
      _ = ∑ y : PeriodicBox d L,
            Real.exp (-(1 / (8 * (ℓ : ℝ))) * (latticeInfNorm (torusEmbed (z - y)) : ℝ)) *
              (1 + Real.sqrt d * (latticeInfNorm (torusEmbed (z - y)) : ℝ)) ^ |p| := by
          simp_rw [torusInfNorm_def]
      _ = ∑ w : PeriodicBox d L,
            Real.exp (-(1 / (8 * (ℓ : ℝ))) * (latticeInfNorm (torusEmbed w) : ℝ)) *
              (1 + Real.sqrt d * (latticeInfNorm (torusEmbed w) : ℝ)) ^ |p| :=
          Equiv.sum_comp (Equiv.subLeft z) fun w ↦
            Real.exp (-(1 / (8 * (ℓ : ℝ))) * (latticeInfNorm (torusEmbed w) : ℝ)) *
              (1 + Real.sqrt d * (latticeInfNorm (torusEmbed w) : ℝ)) ^ |p|
      _ ≤ powerLawPropConst d ℓ p := by
          rw [powerLawPropConst_def]
          exact sum_torusEmbed_le_tsum
            (fun _ ↦ mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg (by positivity) _))
            (summable_exp_neg_mul_rpow_latticeInfNorm ha_pos)
  calc ‖ψL t z‖ * powerLawWeight d p (torusEmbed z)
      ≤ Real.exp (localGrowthRate d ℓ α ε * t) *
          (∑ y : PeriodicBox d L,
            Real.exp (-(ε / 2) * (torusInfNorm (z - y) : ℝ)) *
              (powerLawWeight d p (torusEmbed z) / powerLawWeight d p (torusEmbed y))) *
          weightedNorm (powerLawWeight d p) ψ₀ := htorus
    _ ≤ Real.exp (localGrowthRate d ℓ α ε * t) * powerLawPropConst d ℓ p *
          powerLawNorm d p ψ₀ := by
        rw [← powerLawNorm_def]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hsum_le (Real.exp_pos _).le) hnorm_nn
    _ = powerLawPropConst d ℓ p * Real.exp (localGrowthRate d ℓ α ε * t) *
          powerLawNorm d p ψ₀ := by
        ring

/-- Uniform-in-`L` propagation of the `X_p` norm (`p ≥ 0`) along periodic-truncation DNLS
trajectories. -/
theorem powerLawNorm_embedPeriodic_le {d L ℓ : ℕ} {α : (Fin d → ℤ) → ℝ} {lam : ℝ}
    {ψ₀ : (Fin d → ℤ) → ℂ} {ψL : ℝ → PeriodicBox d L → ℂ}
    (hα_even : Function.Even α) (hα_range : HasInteractionRange ℓ α) (hℓ : 0 < ℓ)
    (hsol : IsFiniteSolution α lam L (truncPeriodic d L ψ₀) ψL)
    {p : ℝ} (hp : 0 ≤ p) (hψ₀ : ψ₀ ∈ powerLawSpace d p)
    {t : ℝ} (ht : 0 ≤ t) :
    embedPeriodic d L (ψL t) ∈ powerLawSpace d p ∧
      powerLawNorm d p (embedPeriodic d L (ψL t)) ≤
        powerLawPropConst d ℓ p *
          Real.exp (localGrowthRate d ℓ α (1 / (4 * (ℓ : ℝ))) * t) *
          powerLawNorm d p ψ₀ := by
  have hψ₀_w : ψ₀ ∈ weightedSpace (powerLawWeight d p) := by simpa using hψ₀
  have hnorm_nn : 0 ≤ powerLawNorm d p ψ₀ := by
    rw [powerLawNorm_def]
    exact weightedNorm_nonneg (fun u ↦ (powerLawWeight_pos d p u).le) hψ₀_w
  let B : ℝ := powerLawPropConst d ℓ p *
    Real.exp (localGrowthRate d ℓ α (1 / (4 * (ℓ : ℝ))) * t) * powerLawNorm d p ψ₀
  have hgoal_iff : (embedPeriodic d L (ψL t) ∈ powerLawSpace d p ∧
      powerLawNorm d p (embedPeriodic d L (ψL t)) ≤ B) ↔
      0 ≤ B ∧ ∀ x : Fin d → ℤ, ‖embedPeriodic d L (ψL t) x‖ * powerLawWeight d p x ≤ B := by
    rw [powerLawNorm_def]
    exact Iff.trans (and_congr_left' (by simp))
      (mem_weightedSpace_and_weightedNorm_le_iff (fun u ↦ (powerLawWeight_pos d p u).le) _ _)
  rw [hgoal_iff]
  refine ⟨mul_nonneg (mul_nonneg (powerLawPropConst_nonneg d ℓ p) (Real.exp_pos _).le) hnorm_nn,
    fun x ↦ ?_⟩
  let z : PeriodicBox d L := torusProj L x
  have hjb : japaneseBracket (torusEmbed z) ≤ japaneseBracket x :=
    japaneseBracket_torusEmbed_torusProj_le x
  have hw : powerLawWeight d p x ≤ powerLawWeight d p (torusEmbed z) := by
    simp only [powerLawWeight_apply]
    exact Real.rpow_le_rpow_of_nonpos (japaneseBracket_pos (torusEmbed z)) hjb (by linarith)
  calc ‖embedPeriodic d L (ψL t) x‖ * powerLawWeight d p x
      = ‖ψL t z‖ * powerLawWeight d p x := by simp [z]
    _ ≤ ‖ψL t z‖ * powerLawWeight d p (torusEmbed z) :=
        mul_le_mul_of_nonneg_left hw (norm_nonneg _)
    _ ≤ B := powerLaw_torus_bound hα_even hα_range hℓ hsol hψ₀ ht z

end Papers.arxiv_2303_06325
