module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jerzy Cioslowski, Oliver M. Brown, Tomasz
   Maciazek, "Natural orbitals and their occupation numbers for free anyons in the magnetic
   gauge", arXiv:2309.14023 (v1), https://arxiv.org/abs/2309.14023v1, DOI:
   https://doi.org/10.1103/PhysRevA.109.023316. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.OrthogonalPolynomials.GenLaguerre
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2309_14023.Wavefunction

import PaperLib.Analysis.OrthogonalPolynomials.Laguerre.Basic
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Integral.PolarCoord

/-!
# Harmonic Oscillator Eigenbasis Expansion and Two-Particle Correlation Coefficient

Formalization of Section 4 (`Numerical Methods`,
Eqs. `\eqref{eq:A_entries}`–`\eqref{eq:matrix_long}`)
and Section 5 (`Consequences of the NO and NA asymptotics for computing anyon correlations`,
Eqs. `\eqref{eq:tau}`–`\eqref{eq:tau_NO}`) from Cioslowski, Brown, and Maciążek, *Natural orbitals
and their occupation numbers for free anyons in the magnetic gauge* (`arXiv:2309.14023v1`).

## Main declarations

* `Papers.arxiv_2309_14023.hoBasisNormConst`, `Papers.arxiv_2309_14023.hoBasisOrbital`,
  `Papers.arxiv_2309_14023.integral_conj_hoBasisOrbital_l0_mul`: `κ`-scaled 2D harmonic
  oscillator eigenbasis (using `Polynomial.genLaguerre`) and `L²(ℂ)` orthonormality in the
  `l = 0` sector.
* `Papers.arxiv_2309_14023.bosonMatrixElement`, `Papers.arxiv_2309_14023.fidelityFunctional`,
  `Papers.arxiv_2309_14023.angularBasisMoment`,
  `Papers.arxiv_2309_14023.bosonMatrixElement_closed_form`,
  `Papers.arxiv_2309_14023.erratum_matrixElement_missing_kappa`: `l = 0` matrix elements of
  `Ψ_B^{(α)}` and their closed-form reduction.
* `Papers.arxiv_2309_14023.correlationCoeff`,
  `Papers.arxiv_2309_14023.correlationCoeff_eq_com_rel`,
  `Papers.arxiv_2309_14023.correlationCoeff_groundStateBosonWavefunction`: correlation
  coefficient `τ = -α / (2 + α)`, special values, and strict monotonicity.
* `Papers.arxiv_2309_14023.sectorOrbital_posMatrixElement_eq_zero_of_sub_ne_one`,
  `Papers.arxiv_2309_14023.erratum_correlationCoeff_no_denominator_vanishes`,
  `Papers.arxiv_2309_14023.correlationCoeff_no_expansion`: angular selection rule
  `|l₁ - l₂| = 1` and natural-orbital expansion of `τ`.

## Formalization Notes

* Eq. `\eqref{eq:matrix_long}` (Eq. (42)): summand omits `κ^{a + b}`
  (`erratum_matrixElement_missing_kappa`).
* Eq. `\eqref{eq:tau_NO}` (Eq. (51)): the printed denominator uses `⟨φ_{n,l} | z | φ_{n,l}⟩ = 0`
  instead of `⟨φ_{n,l} | |z|² | φ_{n,l}⟩` (`erratum_correlationCoeff_no_denominator_vanishes`).
-/

namespace Papers.arxiv_2309_14023

open scoped Real ComplexConjugate ENNReal InnerProductSpace
open MeasureTheory Set

public section

/-! ### Harmonic Oscillator Eigenbasis and Matrix Elements -/

/-- Normalization constant `𝒩_{ml}^{(κ)} = κ √(m! / (π (m + |l|)!))` (Eq. (39)). -/
noncomputable def hoBasisNormConst (κ : ℝ) (m : ℕ) (l : ℤ) : ℝ :=
  κ * Real.sqrt ((m.factorial : ℝ) / (Real.pi * ((m + l.natAbs).factorial : ℝ)))

@[simp]
theorem hoBasisNormConst_apply (κ : ℝ) (m : ℕ) (l : ℤ) :
    hoBasisNormConst κ m l =
      κ * Real.sqrt ((m.factorial : ℝ) / (Real.pi * ((m + l.natAbs).factorial : ℝ))) := by
  unfold hoBasisNormConst; rfl

/-- `κ`-scaled 2D harmonic oscillator eigenstate `φ̃_{ml}^{(κ)}(z)` (Eq. (39)). -/
noncomputable def hoBasisOrbital (κ : ℝ) (m : ℕ) (l : ℤ) (z : ℂ) : ℂ :=
  (hoBasisNormConst κ m l : ℂ) * Complex.exp (Complex.I * Complex.arg z * l) *
    (((κ * ‖z‖) ^ l.natAbs *
      (Polynomial.genLaguerre ℝ (l.natAbs : ℝ) m).eval (κ ^ 2 * ‖z‖ ^ 2) *
      Real.exp (-κ ^ 2 * ‖z‖ ^ 2 / 2) : ℝ) : ℂ)

@[simp]
theorem hoBasisOrbital_apply (κ : ℝ) (m : ℕ) (l : ℤ) (z : ℂ) :
    hoBasisOrbital κ m l z =
      (hoBasisNormConst κ m l : ℂ) * Complex.exp (Complex.I * Complex.arg z * l) *
        (((κ * ‖z‖) ^ l.natAbs *
          (Polynomial.genLaguerre ℝ (l.natAbs : ℝ) m).eval (κ ^ 2 * ‖z‖ ^ 2) *
          Real.exp (-κ ^ 2 * ‖z‖ ^ 2 / 2) : ℝ) : ℂ) := by
  unfold hoBasisOrbital; rfl

/-- Simplification of `hoBasisOrbital` in the `l = 0` angular momentum sector. -/
theorem hoBasisOrbital_zero_angular (κ : ℝ) (m : ℕ) (z : ℂ) :
    hoBasisOrbital κ m 0 z =
      ((hoBasisNormConst κ m 0 *
        (Polynomial.genLaguerre ℝ 0 m).eval (κ ^ 2 * ‖z‖ ^ 2) *
        Real.exp (-κ ^ 2 * ‖z‖ ^ 2 / 2) : ℝ) : ℂ) := by
  simp only [hoBasisOrbital_apply, Int.cast_zero, mul_zero, Complex.exp_zero, mul_one,
    Int.natAbs_zero, Nat.cast_zero, pow_zero, one_mul, Complex.ofReal_mul]; ring

private theorem hoBasisNormConst_l0_mul (κ : ℝ) (m₁ m₂ : ℕ) :
    hoBasisNormConst κ m₁ 0 * hoBasisNormConst κ m₂ 0 = κ ^ 2 / Real.pi := by
  rw [hoBasisNormConst_apply, hoBasisNormConst_apply]
  have hm1 : (m₁.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m₁)
  have hm2 : (m₂.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m₂)
  simp only [Int.natAbs_zero, add_zero, div_mul_cancel_right₀ hm1, div_mul_cancel_right₀ hm2]
  rw [mul_mul_mul_comm, Real.mul_self_sqrt (inv_nonneg.mpr Real.pi_pos.le)]; ring

private theorem norm_polarCoord_symm_unit (θ : ℝ) :
    ‖(Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I‖ = 1 := by
  rw [Complex.ofReal_cos, Complex.ofReal_sin, ← Complex.exp_mul_I, Complex.norm_exp_ofReal_mul_I]

private theorem integral_complex_radial (f : ℝ → ℝ) :
    (∫ z : ℂ, f ‖z‖) = (2 * Real.pi) * ∫ r in Set.Ioi (0 : ℝ), r * f r := by
  rw [← Complex.integral_comp_polarCoord_symm (fun z : ℂ ↦ f ‖z‖), polarCoord_target]
  have hnorm : ∀ p ∈ Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi,
      p.1 • f ‖Complex.polarCoord.symm p‖ = (p.1 * f p.1) * (1 : ℝ) := fun p hp ↦ by
    rw [Complex.polarCoord_symm_apply, smul_eq_mul, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg hp.1.le, norm_polarCoord_symm_unit, mul_one, mul_one]
  rw [setIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo) hnorm,
    Measure.volume_eq_prod, setIntegral_prod_mul (fun r : ℝ ↦ r * f r) (fun _ : ℝ ↦ (1 : ℝ))]
  simp only [integral_const, MeasurableSet.univ, measureReal_restrict_apply, univ_inter,
    Real.volume_real_Ioo, smul_eq_mul, mul_one]
  rw [max_eq_left (by linarith [Real.pi_pos] : (0 : ℝ) ≤ Real.pi - -Real.pi)]; ring

private theorem integral_Ioi_mul_comp_sq {κ : ℝ} (hκ : 0 < κ) (g : ℝ → ℝ) :
    (2 * κ ^ 2) * ∫ r in Set.Ioi (0 : ℝ), r * g (κ ^ 2 * r ^ 2) = ∫ x in Set.Ioi (0 : ℝ), g x := by
  have h1 := MeasureTheory.integral_comp_rpow_Ioi_of_pos (g := fun y ↦ g (κ ^ 2 * y)) zero_lt_two
  have h2 := MeasureTheory.integral_comp_mul_left_Ioi g 0 (sq_pos_of_pos hκ)
  simp only [Real.rpow_two, smul_eq_mul, mul_zero] at h1 h2
  have h1' : (∫ x in Set.Ioi (0 : ℝ), (2 * x) * g (κ ^ 2 * x ^ 2)) =
      ∫ y in Set.Ioi (0 : ℝ), g (κ ^ 2 * y) := by convert h1 using 3 with x; norm_num
  calc (2 * κ ^ 2) * ∫ r in Set.Ioi (0 : ℝ), r * g (κ ^ 2 * r ^ 2)
      = κ ^ 2 * ∫ r in Set.Ioi (0 : ℝ), (2 * r) * g (κ ^ 2 * r ^ 2) := by
          rw [← integral_const_mul, ← integral_const_mul]; congr 1 with r; ring
    _ = κ ^ 2 * ((κ ^ 2)⁻¹ * ∫ x in Set.Ioi (0 : ℝ), g x) := by rw [h1', h2]
    _ = ∫ x in Set.Ioi (0 : ℝ), g x := by field_simp [(sq_pos_of_pos hκ).ne']

/-- Exact `L²(ℂ)` orthonormality of the `l = 0` harmonic oscillator orbitals for all `κ > 0`. -/
theorem integral_conj_hoBasisOrbital_l0_mul {κ : ℝ} (hκ : 0 < κ) (m₁ m₂ : ℕ) :
    (∫ z : ℂ, starRingEnd ℂ (hoBasisOrbital κ m₁ 0 z) * hoBasisOrbital κ m₂ 0 z) =
      if m₁ = m₂ then 1 else 0 := by
  have hpt : ∀ z : ℂ, starRingEnd ℂ (hoBasisOrbital κ m₁ 0 z) * hoBasisOrbital κ m₂ 0 z =
      (((κ ^ 2 / Real.pi) * (Polynomial.genLaguerre ℝ 0 m₁).eval (κ ^ 2 * ‖z‖ ^ 2) *
        (Polynomial.genLaguerre ℝ 0 m₂).eval (κ ^ 2 * ‖z‖ ^ 2) *
        Real.exp (-(κ ^ 2 * ‖z‖ ^ 2)) : ℝ) : ℂ) := fun z ↦ by
    rw [hoBasisOrbital_zero_angular, hoBasisOrbital_zero_angular, Complex.conj_ofReal,
      ← Complex.ofReal_mul]; congr 1
    have hexp : Real.exp (-κ ^ 2 * ‖z‖ ^ 2 / 2) * Real.exp (-κ ^ 2 * ‖z‖ ^ 2 / 2) =
        Real.exp (-(κ ^ 2 * ‖z‖ ^ 2)) := by rw [← Real.exp_add]; congr 1; ring
    linear_combination (Polynomial.genLaguerre ℝ 0 m₁).eval (κ ^ 2 * ‖z‖ ^ 2) *
      (Polynomial.genLaguerre ℝ 0 m₂).eval (κ ^ 2 * ‖z‖ ^ 2) *
      (Real.exp (-κ ^ 2 * ‖z‖ ^ 2 / 2) * Real.exp (-κ ^ 2 * ‖z‖ ^ 2 / 2) *
        hoBasisNormConst_l0_mul κ m₁ m₂ + (κ ^ 2 / Real.pi) * hexp)
  simp_rw [hpt]; rw [integral_complex_ofReal]
  rw [integral_complex_radial (fun r : ℝ ↦ (κ ^ 2 / Real.pi) *
    (Polynomial.genLaguerre ℝ 0 m₁).eval (κ ^ 2 * r ^ 2) *
    (Polynomial.genLaguerre ℝ 0 m₂).eval (κ ^ 2 * r ^ 2) * Real.exp (-(κ ^ 2 * r ^ 2)))]
  have hpull : (2 * Real.pi) * ∫ r in Set.Ioi (0 : ℝ),
      r * ((κ ^ 2 / Real.pi) * (Polynomial.genLaguerre ℝ 0 m₁).eval (κ ^ 2 * r ^ 2) *
        (Polynomial.genLaguerre ℝ 0 m₂).eval (κ ^ 2 * r ^ 2) * Real.exp (-(κ ^ 2 * r ^ 2))) =
      (2 * κ ^ 2) * ∫ r in Set.Ioi (0 : ℝ),
        r * ((Polynomial.genLaguerre ℝ 0 m₁).eval (κ ^ 2 * r ^ 2) *
          (Polynomial.genLaguerre ℝ 0 m₂).eval (κ ^ 2 * r ^ 2) *
          Real.exp (-(κ ^ 2 * r ^ 2))) := by
    rw [← integral_const_mul, ← integral_const_mul]; congr 1 with r; field_simp [Real.pi_ne_zero]
  rw [hpull, integral_Ioi_mul_comp_sq hκ
    (fun x ↦ (Polynomial.genLaguerre ℝ 0 m₁).eval x *
      (Polynomial.genLaguerre ℝ 0 m₂).eval x * Real.exp (-x))]
  have hlag : ∀ x : ℝ, (Polynomial.genLaguerre ℝ 0 m₁).eval x *
      (Polynomial.genLaguerre ℝ 0 m₂).eval x * Real.exp (-x) =
      (Polynomial.genLaguerre ℝ 0 m₁).eval x * (Polynomial.genLaguerre ℝ 0 m₂).eval x *
        (x ^ (0 : ℝ) * Real.exp (-x)) := fun x ↦ by
    rw [Real.rpow_zero, one_mul]
  simp_rw [hlag, Polynomial.integral_genLaguerre_mul (by norm_num : (-1 : ℝ) < 0) m₁ m₂]
  split_ifs with h
  · subst h
    simp only [zero_add, Real.Gamma_nat_eq_factorial]
    rw [div_self (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m₁)), Complex.ofReal_one]
  · rfl

/-- Matrix element `[A^{(α)}(κ)]_{m₁,m₂} = ⟨φ̃_{m₁,0}^{(κ)} φ̃_{m₂,0}^{(κ)} | Ψ_B^{(α)}⟩`. -/
noncomputable def bosonMatrixElement (α κ : ℝ) (m₁ m₂ : ℕ) : ℝ :=
  ∫ p : ℂ × ℂ, (hoBasisOrbital κ m₁ 0 p.1 * hoBasisOrbital κ m₂ 0 p.2 *
    groundStateBosonWavefunction α p.1 p.2).re

@[simp]
theorem bosonMatrixElement_apply (α κ : ℝ) (m₁ m₂ : ℕ) :
    bosonMatrixElement α κ m₁ m₂ =
      ∫ p : ℂ × ℂ, (hoBasisOrbital κ m₁ 0 p.1 * hoBasisOrbital κ m₂ 0 p.2 *
        groundStateBosonWavefunction α p.1 p.2).re := by
  unfold bosonMatrixElement; rfl

/-- Symmetry `[A^{(α)}(κ)]_{m₂,m₁} = [A^{(α)}(κ)]_{m₁,m₂}` under particle exchange. -/
theorem bosonMatrixElement_symm (α κ : ℝ) (m₁ m₂ : ℕ) :
    bosonMatrixElement α κ m₂ m₁ = bosonMatrixElement α κ m₁ m₂ := by
  rw [bosonMatrixElement_apply, bosonMatrixElement_apply, Measure.volume_eq_prod,
    ← MeasureTheory.integral_prod_swap
      (fun p : ℂ × ℂ ↦ (hoBasisOrbital κ m₁ 0 p.1 * hoBasisOrbital κ m₂ 0 p.2 *
        groundStateBosonWavefunction α p.1 p.2).re) (μ := volume) (ν := volume)]
  congr 1 with p; simp only [Prod.fst_swap, Prod.snd_swap, groundStateBosonWavefunction_symm]
  congr 1; ring

/-- Basis truncation fidelity functional `ℱ_M^{(α)}(κ) = ∑_{m₁,m₂=0}^M |[A^{(α)}(κ)]_{m₁,m₂}|²`
(Eq. (44)). -/
noncomputable def fidelityFunctional (α κ : ℝ) (M : ℕ) : ℝ :=
  ∑ m₁ ∈ Finset.range (M + 1), ∑ m₂ ∈ Finset.range (M + 1), (bosonMatrixElement α κ m₁ m₂) ^ 2

@[simp]
theorem fidelityFunctional_apply (α κ : ℝ) (M : ℕ) :
    fidelityFunctional α κ M =
      ∑ m₁ ∈ Finset.range (M + 1), ∑ m₂ ∈ Finset.range (M + 1),
        (bosonMatrixElement α κ m₁ m₂) ^ 2 := by
  unfold fidelityFunctional; rfl

/-- Nonnegativity of the truncation fidelity functional `ℱ_M^{(α)}(κ)`. -/
theorem fidelityFunctional_nonneg (α κ : ℝ) (M : ℕ) : 0 ≤ fidelityFunctional α κ M := by
  rw [fidelityFunctional_apply]
  exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Relative-angle kernel `K_α(ξ) = ∫_0^{2π} (1 - sin(2ξ) cos θ)^{α/2} dθ`. -/
noncomputable def angularKernel (α ξ : ℝ) : ℝ :=
  ∫ θ in (0 : ℝ)..(2 * Real.pi), (1 - Real.sin (2 * ξ) * Real.cos θ) ^ (α / 2)

@[simp]
theorem angularKernel_apply (α ξ : ℝ) :
    angularKernel α ξ =
      ∫ θ in (0 : ℝ)..(2 * Real.pi), (1 - Real.sin (2 * ξ) * Real.cos θ) ^ (α / 2) := by
  unfold angularKernel; rfl

/-- Angular basis moment `𝒥_k = ∫_0^{π/4} sin(2ξ) K(ξ) cos^{2k}(ξ) dξ` (Eq. (43)). -/
noncomputable def angularBasisMoment (K : ℝ → ℝ) (k : ℕ) : ℝ :=
  ∫ ξ in (0 : ℝ)..(Real.pi / 4), Real.sin (2 * ξ) * K ξ * Real.cos ξ ^ (2 * k)

@[simp]
theorem angularBasisMoment_apply (K : ℝ → ℝ) (k : ℕ) :
    angularBasisMoment K k =
      ∫ ξ in (0 : ℝ)..(Real.pi / 4), Real.sin (2 * ξ) * K ξ * Real.cos ξ ^ (2 * k) := by
  unfold angularBasisMoment; rfl

private theorem angularKernel_nonneg (α ξ : ℝ) : 0 ≤ angularKernel α ξ := by
  rw [angularKernel_apply]
  refine intervalIntegral.integral_nonneg (by positivity) fun θ _ ↦ Real.rpow_nonneg ?_ _
  have hs := Real.abs_sin_le_one (2 * ξ); have hc := Real.abs_cos_le_one θ
  rw [abs_le] at hs hc; nlinarith

private theorem angularKernel_symm (α ξ : ℝ) :
    angularKernel α (Real.pi / 2 - ξ) = angularKernel α ξ := by
  rw [angularKernel_apply, angularKernel_apply,
    show 2 * (Real.pi / 2 - ξ) = Real.pi - 2 * ξ by ring, Real.sin_pi_sub]

private theorem measurable_angularKernel (α : ℝ) : Measurable (angularKernel α) := by
  rw [show angularKernel α = fun ξ ↦ ∫ θ in (0 : ℝ)..(2 * Real.pi),
      (1 - Real.sin (2 * ξ) * Real.cos θ) ^ (α / 2) by ext ξ; rw [angularKernel_apply]]
  simp_rw [intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
  exact (MeasureTheory.StronglyMeasurable.integral_prod_right
    (Measurable.pow_const (by measurability) (α / 2)).stronglyMeasurable).measurable

private theorem angular_xi_integral_eq_sum (α : ℝ) (a b : ℕ)
    (hint : IntegrableOn (fun ξ ↦ Real.sin (2 * ξ) * angularKernel α ξ)
      (Set.Ioo (0 : ℝ) (Real.pi / 4))) :
    (∫ ξ in (0 : ℝ)..(Real.pi / 2),
      Real.cos ξ ^ (2 * a + 1) * Real.sin ξ ^ (2 * b + 1) * angularKernel α ξ) =
      (1 / 2 : ℝ) *
        ((∑ j ∈ Finset.range (a + 1), (-1 : ℝ) ^ j * (a.choose j : ℝ) *
            angularBasisMoment (angularKernel α) (b + j)) +
         (∑ j ∈ Finset.range (b + 1), (-1 : ℝ) ^ j * (b.choose j : ℝ) *
            angularBasisMoment (angularKernel α) (a + j))) := by
  have hpi4 : 0 ≤ Real.pi / 4 := by positivity
  have hint_bdd : ∀ (c : ℝ) (p q : ℕ), IntervalIntegrable
      (fun ξ ↦ (c * Real.cos ξ ^ (2 * p) * Real.sin ξ ^ (2 * q)) *
        (Real.sin (2 * ξ) * angularKernel α ξ)) volume 0 (Real.pi / 4) := fun c p q ↦ by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hpi4]
    refine hint.bdd_mul (c := |c|) (by measurability) (Filter.Eventually.of_forall fun ξ ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, abs_pow, mul_assoc]
    have h1 : |Real.cos ξ| ^ (2 * p) * |Real.sin ξ| ^ (2 * q) ≤ 1 :=
      (mul_le_mul (pow_le_one₀ (abs_nonneg _) (Real.abs_cos_le_one ξ))
        (pow_le_one₀ (abs_nonneg _) (Real.abs_sin_le_one ξ)) (by positivity)
        zero_le_one).trans_eq (mul_one _)
    exact (mul_le_mul_of_nonneg_left h1 (abs_nonneg c)).trans_eq (mul_one _)
  have hint_half : ∀ p q : ℕ, IntervalIntegrable
      (fun ξ ↦ Real.cos ξ ^ (2 * p + 1) * Real.sin ξ ^ (2 * q + 1) * angularKernel α ξ)
      volume 0 (Real.pi / 4) := fun p q ↦ by
    convert hint_bdd (1 / 2) p q using 2 with ξ; rw [Real.sin_two_mul, pow_succ, pow_succ]; ring
  have hpi1 : Real.pi / 2 - Real.pi / 4 = Real.pi / 4 := by ring
  have hpi2 : Real.pi / 2 - 0 = Real.pi / 2 := by ring
  have hint_top : IntervalIntegrable
      (fun ξ ↦ Real.cos ξ ^ (2 * a + 1) * Real.sin ξ ^ (2 * b + 1) * angularKernel α ξ)
      volume (Real.pi / 4) (Real.pi / 2) := by
    have hsub := (hint_half b a).comp_sub_left (Real.pi / 2); rw [hpi1, hpi2] at hsub
    exact hsub.symm.congr fun ξ _ ↦ by
      simp only [Real.cos_pi_div_two_sub, Real.sin_pi_div_two_sub, angularKernel_symm]; ring
  have hrefl : (∫ ξ in (Real.pi / 4)..(Real.pi / 2),
      Real.cos ξ ^ (2 * a + 1) * Real.sin ξ ^ (2 * b + 1) * angularKernel α ξ) =
      ∫ ξ in (0 : ℝ)..(Real.pi / 4),
        Real.cos ξ ^ (2 * b + 1) * Real.sin ξ ^ (2 * a + 1) * angularKernel α ξ := by
    have hcomp := intervalIntegral.integral_comp_sub_left
      (fun ξ ↦ Real.cos ξ ^ (2 * a + 1) * Real.sin ξ ^ (2 * b + 1) * angularKernel α ξ)
      (Real.pi / 2) (a := (0 : ℝ)) (b := Real.pi / 4)
    rw [hpi1, hpi2] at hcomp; rw [← hcomp]
    refine intervalIntegral.integral_congr fun ξ _ ↦ ?_
    simp only [Real.cos_pi_div_two_sub, Real.sin_pi_div_two_sub, angularKernel_symm]; ring
  have heval_half : ∀ p q : ℕ, (∫ ξ in (0 : ℝ)..(Real.pi / 4),
      Real.cos ξ ^ (2 * p + 1) * Real.sin ξ ^ (2 * q + 1) * angularKernel α ξ) =
      (1 / 2 : ℝ) * ∑ j ∈ Finset.range (q + 1), (-1 : ℝ) ^ j * (q.choose j : ℝ) *
        angularBasisMoment (angularKernel α) (p + j) := fun p q ↦ by
    have hbin : ∀ ξ : ℝ, Real.cos ξ ^ (2 * p + 1) * Real.sin ξ ^ (2 * q + 1) * angularKernel α ξ =
        ∑ j ∈ Finset.range (q + 1), (((1 / 2 : ℝ) * (-1 : ℝ) ^ j * (q.choose j : ℝ)) *
          Real.cos ξ ^ (2 * (p + j)) * Real.sin ξ ^ (2 * 0)) *
          (Real.sin (2 * ξ) * angularKernel α ξ) := fun ξ ↦ by
      have hpow : (Real.sin ξ ^ 2) ^ q =
          ∑ j ∈ Finset.range (q + 1), (q.choose j : ℝ) * (-Real.cos ξ ^ 2) ^ j := by
        rw [Real.sin_sq, sub_eq_add_neg, add_comm, add_pow]
        exact Finset.sum_congr rfl fun j _ ↦ by rw [one_pow, mul_one, mul_comm]
      calc Real.cos ξ ^ (2 * p + 1) * Real.sin ξ ^ (2 * q + 1) * angularKernel α ξ
          = ((1 / 2 : ℝ) * Real.sin (2 * ξ) * angularKernel α ξ * Real.cos ξ ^ (2 * p)) *
              (Real.sin ξ ^ 2) ^ q := by rw [Real.sin_two_mul, pow_succ, pow_succ, ← pow_mul]; ring
        _ = _ := by
            rw [hpow, Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [neg_eq_neg_one_mul, mul_pow, ← pow_mul, mul_add, pow_add]; ring
    simp_rw [hbin]
    rw [intervalIntegral.integral_of_le hpi4, MeasureTheory.integral_finsetSum _ fun j _ ↦
        (intervalIntegrable_iff_integrableOn_Ioc_of_le hpi4).mp (hint_bdd _ (p + j) 0),
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← intervalIntegral.integral_of_le hpi4, angularBasisMoment_apply,
      ← mul_assoc, ← intervalIntegral.integral_const_mul]; congr 1; ext ξ; ring
  rw [← intervalIntegral.integral_add_adjacent_intervals (hint_half a b) hint_top, hrefl,
    heval_half a b, heval_half b a]; ring

private noncomputable def comRelRotFun (p : ℂ × ℂ) : ℂ × ℂ :=
  ((p.1 + p.2) / (Real.sqrt 2 : ℂ), (p.1 - p.2) / (Real.sqrt 2 : ℂ))

private theorem comRelRotFun_involutive : Function.Involutive comRelRotFun := fun p ↦ by
  have hs : (Real.sqrt 2 : ℂ) ≠ 0 := by exact_mod_cast Real.sqrt_ne_zero'.mpr two_pos
  have hsq : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by exact_mod_cast Real.sq_sqrt zero_le_two
  refine Prod.ext ?_ ?_ <;> dsimp only [comRelRotFun]
  · calc (((p.1 + p.2) / (Real.sqrt 2 : ℂ) + (p.1 - p.2) / (Real.sqrt 2 : ℂ)) / (Real.sqrt 2 : ℂ))
        = (2 * p.1) / ((Real.sqrt 2 : ℂ) ^ 2) := by ring
      _ = p.1 := by rw [hsq]; field_simp [hs]
  · calc (((p.1 + p.2) / (Real.sqrt 2 : ℂ) - (p.1 - p.2) / (Real.sqrt 2 : ℂ)) / (Real.sqrt 2 : ℂ))
        = (2 * p.2) / ((Real.sqrt 2 : ℂ) ^ 2) := by ring
      _ = p.2 := by rw [hsq]; field_simp [hs]

private noncomputable def comRelRotEquiv : (ℂ × ℂ) ≃ᵐ (ℂ × ℂ) :=
  MeasurableEquiv.ofInvolutive comRelRotFun comRelRotFun_involutive
    (by unfold comRelRotFun; measurability)

private noncomputable def bosonMonomialIntegrand (α c : ℝ) (a b : ℕ) (p : ℂ × ℂ) : ℝ :=
  ‖p.1‖ ^ (2 * a) * ‖p.2‖ ^ (2 * b) *
    Real.exp (-c * (‖p.1‖ ^ 2 + ‖p.2‖ ^ 2)) * ‖p.1 - p.2‖ ^ α

private theorem integral_rpow_mul_exp_neg_mul_sq_Ioi' {γ c : ℝ} (hγ : -1 < γ) (hc : 0 < c) :
    ∫ r in Set.Ioi (0 : ℝ), r ^ γ * Real.exp (-c * r ^ 2) =
      (1 / 2 : ℝ) * c ^ (-(γ + 1) / 2) * Real.Gamma ((γ + 1) / 2) := by
  have h := integral_rpow_mul_exp_neg_mul_rpow (p := 2) (q := γ) (b := c) zero_lt_two hγ hc
  simp only [Real.rpow_two] at h; rw [h]; ring

private theorem normSq_sub_polar (z₁ : ℂ) (r₂ θ₂ : ℝ) :
    ‖z₁ - (r₂ : ℂ) * ((Real.cos θ₂ : ℂ) + (Real.sin θ₂ : ℂ) * Complex.I)‖ ^ 2 =
      ‖z₁‖ ^ 2 + r₂ ^ 2 - 2 * ‖z₁‖ * r₂ * Real.cos (θ₂ - Complex.arg z₁) := by
  simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.add_re,
    Complex.add_im, Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_zero, add_zero, zero_mul,
    ← Complex.norm_mul_cos_arg z₁, ← Complex.norm_mul_sin_arg z₁]
  rw [Real.cos_sub θ₂ (Complex.arg z₁)]; linear_combination r₂ ^ 2 * Real.cos_sq_add_sin_sq θ₂

private theorem integral_Ioo_angular_shift (r₁ r₂ α φ : ℝ) :
    (∫ θ in Set.Ioo (-Real.pi) Real.pi,
      (r₁ ^ 2 + r₂ ^ 2 - 2 * r₁ * r₂ * Real.cos (θ - φ)) ^ (α / 2)) =
    ∫ θ in (0 : ℝ)..(2 * Real.pi),
      (r₁ ^ 2 + r₂ ^ 2 - 2 * r₁ * r₂ * Real.cos θ) ^ (α / 2) := by
  rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos]),
    intervalIntegral.integral_comp_sub_right
      (fun u : ℝ ↦ (r₁ ^ 2 + r₂ ^ 2 - 2 * r₁ * r₂ * Real.cos u) ^ (α / 2)) φ]
  have hper : Function.Periodic
      (fun u : ℝ ↦ (r₁ ^ 2 + r₂ ^ 2 - 2 * r₁ * r₂ * Real.cos u) ^ (α / 2)) (2 * Real.pi) :=
    fun u ↦ by simp [Real.cos_add_two_pi]
  rw [← show -Real.pi - φ + 2 * Real.pi = Real.pi - φ by ring,
    hper.intervalIntegral_add_eq (-Real.pi - φ) 0, zero_add]

private theorem lintegral_quadrant_polar (f : ℝ × ℝ → ℝ≥0∞) :
    (∫⁻ q in Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ), f q) =
      ∫⁻ p in Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (0 : ℝ) (Real.pi / 2),
        ENNReal.ofReal p.1 * f (p.1 * Real.cos p.2, p.1 * Real.sin p.2) := by
  let Q : Set (ℝ × ℝ) := Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ)
  have hsub : Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi ∩
      polarCoord.symm ⁻¹' Q = Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (0 : ℝ) (Real.pi / 2) := by
    ext ⟨r, ξ⟩
    simp only [Q, mem_inter_iff, mem_prod, mem_Ioi, mem_Ioo, mem_preimage, polarCoord_symm_apply]
    refine ⟨fun ⟨⟨hr, _, _⟩, hcos, hsin⟩ ↦ ⟨hr, ?_, ?_⟩,
      fun ⟨hr, hξ0, hξ2⟩ ↦ ⟨⟨hr, by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩,
        mul_pos hr (Real.cos_pos_of_mem_Ioo ⟨by linarith, hξ2⟩),
        mul_pos hr (Real.sin_pos_of_mem_Ioo ⟨hξ0, by linarith [Real.pi_pos]⟩)⟩⟩
    · by_contra hle; push Not at hle
      have := Real.sin_nonpos_of_nonpos_of_neg_pi_le hle (by linarith); nlinarith
    · by_contra hge; push Not at hge
      have := Real.cos_nonpos_of_pi_div_two_le_of_le hge (by linarith); nlinarith
  rw [← MeasureTheory.lintegral_indicator (measurableSet_Ioi.prod measurableSet_Ioi),
    ← lintegral_comp_polarCoord_symm (Q.indicator f),
    ← MeasureTheory.lintegral_indicator polarCoord.open_target.measurableSet,
    ← MeasureTheory.lintegral_indicator (measurableSet_Ioi.prod measurableSet_Ioo),
    polarCoord_target]
  congr 1 with p
  by_cases h1 : p ∈ Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (0 : ℝ) (Real.pi / 2)
  · have hp := hsub.symm ▸ h1
    rw [Set.indicator_of_mem h1, Set.indicator_of_mem hp.1, smul_eq_mul,
      Set.indicator_of_mem (Set.mem_preimage.mp hp.2), polarCoord_symm_apply]
  · rw [Set.indicator_of_notMem h1]
    by_cases hp1 : p ∈ Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi
    · have hp2 : (p.1 * Real.cos p.2, p.1 * Real.sin p.2) ∉ Q := fun h ↦ h1 (hsub ▸ ⟨hp1, h⟩)
      rw [Set.indicator_of_mem hp1, smul_eq_mul, polarCoord_symm_apply, Set.indicator_of_notMem hp2,
        mul_zero]
    · rw [Set.indicator_of_notMem hp1]

private theorem lintegral_complex_radial (f : ℝ → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ z : ℂ, f ‖z‖) =
      ENNReal.ofReal (2 * Real.pi) * ∫⁻ r in Set.Ioi (0 : ℝ), ENNReal.ofReal r * f r := by
  rw [← Complex.lintegral_comp_polarCoord_symm (fun z : ℂ ↦ f ‖z‖), polarCoord_target]
  have hnorm : ∀ p ∈ Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi,
      ENNReal.ofReal p.1 • f ‖Complex.polarCoord.symm p‖ = ENNReal.ofReal p.1 * f p.1 :=
    fun p hp ↦ by
      rw [Complex.polarCoord_symm_apply, smul_eq_mul, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg hp.1.le, norm_polarCoord_symm_unit, mul_one]
  rw [setLIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo) hnorm,
    Measure.volume_eq_prod, ← Measure.prod_restrict]
  simpa [lintegral_const, Real.volume_Ioo, ENNReal.ofReal_sub _ (by linarith [Real.pi_pos]),
    mul_comm, sub_neg_eq_add, two_mul, mul_two] using MeasureTheory.lintegral_prod_mul
    (μ := volume.restrict (Set.Ioi (0 : ℝ))) (ν := volume.restrict (Set.Ioo (-Real.pi) Real.pi))
    (ENNReal.measurable_ofReal.mul hf).aemeasurable
    (measurable_const (a := (1 : ℝ≥0∞))).aemeasurable

private theorem lintegral_bosonMonomial_factor {α c : ℝ} (hα : -1 < α) (hc : 0 < c) (a b : ℕ) :
    (∫⁻ p : ℂ × ℂ, ENNReal.ofReal (bosonMonomialIntegrand α c a b p)) =
      ENNReal.ofReal (2 * Real.pi) *
        ENNReal.ofReal ((1 / 2 : ℝ) * c ^ (-((2 : ℝ) + a + b + α / 2)) *
          Real.Gamma ((2 : ℝ) + a + b + α / 2)) *
        ∫⁻ ξ in Set.Ioo (0 : ℝ) (Real.pi / 2),
          ENNReal.ofReal (Real.cos ξ ^ (2 * a + 1) * Real.sin ξ ^ (2 * b + 1) *
            angularKernel α ξ) := by
  let G : ℝ → ℝ → ℝ := fun r₁ r₂ ↦ r₁ ^ (2 * a) * r₂ ^ (2 * b) *
    Real.exp (-c * (r₁ ^ 2 + r₂ ^ 2)) *
    ∫ θ in (0 : ℝ)..(2 * Real.pi), (r₁ ^ 2 + r₂ ^ 2 - 2 * r₁ * r₂ * Real.cos θ) ^ (α / 2)
  have hG_meas : Measurable (Function.uncurry G) := by
    refine (by measurability : Measurable (fun q : ℝ × ℝ ↦
        q.1 ^ (2 * a) * q.2 ^ (2 * b) * Real.exp (-c * (q.1 ^ 2 + q.2 ^ 2)))).mul ?_
    simp_rw [intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
    exact (MeasureTheory.StronglyMeasurable.integral_prod_right
      (Measurable.pow_const (by measurability) (α / 2)).stronglyMeasurable).measurable
  rw [Measure.volume_eq_prod, MeasureTheory.lintegral_prod
    (fun p : ℂ × ℂ ↦ ENNReal.ofReal (bosonMonomialIntegrand α c a b p))
    (by unfold bosonMonomialIntegrand; measurability)]
  have hinner : ∀ z₁ : ℂ, (∫⁻ z₂ : ℂ, ENNReal.ofReal (bosonMonomialIntegrand α c a b (z₁, z₂))) =
      ∫⁻ r₂ in Set.Ioi (0 : ℝ), ENNReal.ofReal (r₂ * G ‖z₁‖ r₂) := fun z₁ ↦ by
    rw [← Complex.lintegral_comp_polarCoord_symm, polarCoord_target]
    have hpol : ∀ q ∈ Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi,
        ENNReal.ofReal q.1 • ENNReal.ofReal (bosonMonomialIntegrand α c a b
          (z₁, Complex.polarCoord.symm q)) =
        ENNReal.ofReal (q.1 * ‖z₁‖ ^ (2 * a) * q.1 ^ (2 * b) *
          Real.exp (-c * (‖z₁‖ ^ 2 + q.1 ^ 2))) *
        ENNReal.ofReal ((‖z₁‖ ^ 2 + q.1 ^ 2 -
          2 * ‖z₁‖ * q.1 * Real.cos (q.2 - Complex.arg z₁)) ^ (α / 2)) := fun q hq ↦ by
      have hnn : 0 ≤ q.1 * ‖z₁‖ ^ (2 * a) * q.1 ^ (2 * b) *
          Real.exp (-c * (‖z₁‖ ^ 2 + q.1 ^ 2)) :=
        mul_nonneg (mul_nonneg (mul_nonneg hq.1.le (pow_nonneg (norm_nonneg _) _))
          (pow_nonneg hq.1.le _)) (Real.exp_nonneg _)
      rw [smul_eq_mul, ← ENNReal.ofReal_mul hq.1.le, ← ENNReal.ofReal_mul hnn]
      congr 1; unfold bosonMonomialIntegrand; rw [Complex.polarCoord_symm_apply]
      have hnq : ‖(q.1 : ℂ) * ((Real.cos q.2 : ℂ) + (Real.sin q.2 : ℂ) * Complex.I)‖ = q.1 := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hq.1.le,
          norm_polarCoord_symm_unit, mul_one]
      have hrpow : ‖z₁ - (q.1 : ℂ) * ((Real.cos q.2 : ℂ) + (Real.sin q.2 : ℂ) * Complex.I)‖ ^ α =
          (‖z₁‖ ^ 2 + q.1 ^ 2 - 2 * ‖z₁‖ * q.1 * Real.cos (q.2 - Complex.arg z₁)) ^ (α / 2) := by
        rw [← normSq_sub_polar, ← Real.rpow_natCast _ 2, ← Real.rpow_mul (norm_nonneg _)]
        congr 1; ring
      rw [hnq, hrpow]; ring
    rw [setLIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo) hpol,
      Measure.volume_eq_prod, ← Measure.prod_restrict,
      MeasureTheory.lintegral_prod _ (by measurability)]
    have hne_ae : ∀ᵐ r₂ ∂volume.restrict (Set.Ioi (0 : ℝ)), r₂ ≠ ‖z₁‖ :=
      ae_restrict_of_ae (ae_iff.mpr (by simp))
    refine MeasureTheory.lintegral_congr_ae ?_
    filter_upwards [hne_ae, ae_restrict_mem measurableSet_Ioi] with r₂ hne hr₂
    rw [lintegral_const_mul _ (by measurability)]
    have hpos_base : ∀ θ : ℝ,
        0 < ‖z₁‖ ^ 2 + r₂ ^ 2 - 2 * ‖z₁‖ * r₂ * Real.cos (θ - Complex.arg z₁) := fun θ ↦ by
      have := sq_pos_of_ne_zero (sub_ne_zero.mpr (Ne.symm hne))
      nlinarith [Real.cos_le_one (θ - Complex.arg z₁), mul_nonneg (norm_nonneg z₁) hr₂.le]
    have hint_θ : IntegrableOn
        (fun θ ↦ (‖z₁‖ ^ 2 + r₂ ^ 2 - 2 * ‖z₁‖ * r₂ * Real.cos (θ - Complex.arg z₁)) ^ (α / 2))
        (Set.Ioo (-Real.pi) Real.pi) := by
      rw [← intervalIntegrable_iff_integrableOn_Ioo_of_le (by linarith [Real.pi_pos])]
      exact Continuous.intervalIntegrable
        (Continuous.rpow_const (by continuity) (fun θ ↦ Or.inl (hpos_base θ).ne')) _ _
    have hnn_r : 0 ≤ r₂ * ‖z₁‖ ^ (2 * a) * r₂ ^ (2 * b) *
        Real.exp (-c * (‖z₁‖ ^ 2 + r₂ ^ 2)) :=
      mul_nonneg (mul_nonneg (mul_nonneg hr₂.le (pow_nonneg (norm_nonneg _) _))
        (pow_nonneg hr₂.le _)) (Real.exp_nonneg _)
    rw [← ofReal_integral_eq_lintegral_ofReal hint_θ
      (Filter.Eventually.of_forall fun θ ↦ Real.rpow_nonneg (hpos_base θ).le _),
      integral_Ioo_angular_shift, ← ENNReal.ofReal_mul hnn_r]
    congr 1; dsimp only [G]; ring
  simp_rw [hinner]
  have hm_rad : Measurable (fun r₁ : ℝ ↦ ∫⁻ r₂ in Set.Ioi (0 : ℝ), ENNReal.ofReal (r₂ * G r₁ r₂)) :=
    Measurable.lintegral_prod_right' (ν := volume.restrict (Set.Ioi (0 : ℝ)))
      (ENNReal.measurable_ofReal.comp (measurable_snd.mul hG_meas))
  rw [lintegral_complex_radial _ hm_rad]
  have hquad_lin : (∫⁻ r₁ in Set.Ioi (0 : ℝ),
      ENNReal.ofReal r₁ * ∫⁻ r₂ in Set.Ioi (0 : ℝ), ENNReal.ofReal (r₂ * G r₁ r₂)) =
      ∫⁻ q in Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ), ENNReal.ofReal (q.1 * q.2 * G q.1 q.2) := by
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict,
      MeasureTheory.lintegral_prod (fun q : ℝ × ℝ ↦ ENNReal.ofReal (q.1 * q.2 * G q.1 q.2))
        (ENNReal.measurable_ofReal.comp
          ((measurable_fst.mul measurable_snd).mul hG_meas)).aemeasurable]
    refine setLIntegral_congr_fun measurableSet_Ioi fun r₁ hr₁ ↦ ?_
    have hm_r2 : Measurable (fun r₂ : ℝ ↦ ENNReal.ofReal (r₂ * G r₁ r₂)) :=
      ENNReal.measurable_ofReal.comp
        (measurable_id.mul (hG_meas.comp (measurable_const.prodMk measurable_id)))
    rw [← lintegral_const_mul _ hm_r2]
    exact setLIntegral_congr_fun measurableSet_Ioi fun r₂ _ ↦ by
      rw [← ENNReal.ofReal_mul hr₁.le]; ring_nf
  rw [hquad_lin, lintegral_quadrant_polar]
  have hpol_eq : ∀ x ∈ Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (0 : ℝ) (Real.pi / 2),
      ENNReal.ofReal x.1 * ENNReal.ofReal ((x.1 * Real.cos x.2) * (x.1 * Real.sin x.2) *
        G (x.1 * Real.cos x.2) (x.1 * Real.sin x.2)) =
      ENNReal.ofReal (x.1 ^ ((2 * a + 2 * b + 3 : ℝ) + α) * Real.exp (-c * x.1 ^ 2)) *
        ENNReal.ofReal (Real.cos x.2 ^ (2 * a + 1) * Real.sin x.2 ^ (2 * b + 1) *
          angularKernel α x.2) := fun x hx ↦ by
    have hr : 0 < x.1 := hx.1
    rw [← ENNReal.ofReal_mul hr.le, ← ENNReal.ofReal_mul (by positivity)]
    congr 1; dsimp only [G]
    have htrig : (x.1 * Real.cos x.2) ^ 2 + (x.1 * Real.sin x.2) ^ 2 = x.1 ^ 2 := by
      linear_combination x.1 ^ 2 * Real.cos_sq_add_sin_sq x.2
    have hcross : 2 * (x.1 * Real.cos x.2) * (x.1 * Real.sin x.2) =
        x.1 ^ 2 * Real.sin (2 * x.2) := by rw [Real.sin_two_mul]; ring
    have hang : (∫ θ in (0 : ℝ)..(2 * Real.pi),
        ((x.1 * Real.cos x.2) ^ 2 + (x.1 * Real.sin x.2) ^ 2 -
          2 * (x.1 * Real.cos x.2) * (x.1 * Real.sin x.2) * Real.cos θ) ^ (α / 2)) =
        x.1 ^ α * angularKernel α x.2 := by
      rw [angularKernel_apply, ← intervalIntegral.integral_const_mul]
      congr 1 with θ; rw [htrig, hcross]
      rw [show x.1 ^ 2 - x.1 ^ 2 * Real.sin (2 * x.2) * Real.cos θ =
          x.1 ^ 2 * (1 - Real.sin (2 * x.2) * Real.cos θ) by ring,
        Real.mul_rpow (sq_nonneg _)
          (by nlinarith [Real.sin_le_one (2 * x.2), Real.cos_le_one θ,
            Real.neg_one_le_sin (2 * x.2), Real.neg_one_le_cos θ]),
        ← Real.rpow_natCast x.1 2, ← Real.rpow_mul hr.le,
        show ((2 : ℕ) : ℝ) * (α / 2) = α by push_cast; ring]
    rw [hang, htrig, Real.rpow_add hr, ← show x.1 ^ (2 * a + 2 * b + 3) =
      x.1 ^ ((2 * a + 2 * b + 3 : ℝ)) by rw [← Real.rpow_natCast]; norm_cast,
      mul_pow, mul_pow, pow_add]; ring
  have hm_f1 : Measurable (fun r : ℝ ↦
      ENNReal.ofReal (r ^ ((2 * a + 2 * b + 3 : ℝ) + α) * Real.exp (-c * r ^ 2))) :=
    ENNReal.measurable_ofReal.comp (by measurability)
  have hm_g1 : Measurable (fun ξ : ℝ ↦ ENNReal.ofReal
      (Real.cos ξ ^ (2 * a + 1) * Real.sin ξ ^ (2 * b + 1) * angularKernel α ξ)) :=
    ENNReal.measurable_ofReal.comp
      ((by measurability : Measurable fun ξ : ℝ ↦
        Real.cos ξ ^ (2 * a + 1) * Real.sin ξ ^ (2 * b + 1)).mul (measurable_angularKernel α))
  rw [setLIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo) hpol_eq,
    Measure.volume_eq_prod, ← Measure.prod_restrict,
    MeasureTheory.lintegral_prod_mul hm_f1.aemeasurable hm_g1.aemeasurable, ← mul_assoc]
  congr 2
  have hexp_gt : -1 < (2 * a + 2 * b + 3 : ℝ) + α := by linarith
  have hgam_pos : 0 < ((2 * a + 2 * b + 3 : ℝ) + α + 1) / 2 := by linarith
  have hrad_int : IntegrableOn (fun r : ℝ ↦ r ^ ((2 * a + 2 * b + 3 : ℝ) + α) *
      Real.exp (-c * r ^ 2)) (Set.Ioi 0) := by
    refine Integrable.of_integral_ne_zero ?_
    rw [integral_rpow_mul_exp_neg_mul_sq_Ioi' hexp_gt hc]
    exact mul_ne_zero (mul_ne_zero (by positivity) (Real.rpow_pos_of_pos hc _).ne')
      (Real.Gamma_pos_of_pos hgam_pos).ne'
  rw [← ofReal_integral_eq_lintegral_ofReal hrad_int
    (ae_restrict_of_forall_mem measurableSet_Ioi fun r hr ↦
      mul_nonneg (Real.rpow_nonneg hr.le _) (Real.exp_nonneg _)),
    integral_rpow_mul_exp_neg_mul_sq_Ioi' hexp_gt hc]
  have he1 : -(2 * (a : ℝ) + 2 * (b : ℝ) + 3 + α + 1) / 2 =
      -((2 : ℝ) + a + b + α / 2) := by ring
  have hg1 : (2 * (a : ℝ) + 2 * (b : ℝ) + 3 + α + 1) / 2 =
      (2 : ℝ) + a + b + α / 2 := by ring
  rw [he1, hg1]

private theorem bosonMatrix_monomial_integrable_and_eval {α c : ℝ} (hα : -1 < α) (hc : 0 < c)
    (a b : ℕ) :
    Integrable (bosonMonomialIntegrand α c a b) ∧
    (∫ p : ℂ × ℂ, bosonMonomialIntegrand α c a b p) =
      (2 * Real.pi) * ((1 / 2 : ℝ) * c ^ (-((2 : ℝ) + a + b + α / 2)) *
        Real.Gamma ((2 : ℝ) + a + b + α / 2)) *
      ((1 / 2 : ℝ) *
        ((∑ j ∈ Finset.range (a + 1), (-1 : ℝ) ^ j * (a.choose j : ℝ) *
            angularBasisMoment (angularKernel α) (b + j)) +
         (∑ j ∈ Finset.range (b + 1), (-1 : ℝ) ^ j * (b.choose j : ℝ) *
            angularBasisMoment (angularKernel α) (a + j)))) := by
  have hs : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr two_pos
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
  have hint_c : ∀ q : ℝ, -2 < q → Integrable (fun x : ℂ ↦ ‖x‖ ^ q * Real.exp (-c * ‖x‖ ^ 2)) :=
    fun q hq ↦ Integrable.of_integral_ne_zero (by
      have h := Complex.integral_rpow_mul_exp_neg_mul_rpow (p := 2) (q := q) (b := c)
        one_le_two hq hc
      simp only [Real.rpow_two] at h; rw [h]
      exact mul_ne_zero (mul_ne_zero (by positivity) (Real.rpow_pos_of_pos hc _).ne')
        (Real.Gamma_pos_of_pos (by linarith)).ne')
  have h00_int : Integrable (bosonMonomialIntegrand α c 0 0) := by
    rw [← (measurePreserving_orthogonalRot : MeasurePreserving comRelRotEquiv volume volume
      ).integrable_comp_emb comRelRotEquiv.measurableEmbedding]
    have hprod : Integrable (fun q : ℂ × ℂ ↦
        (‖q.1‖ ^ (0 : ℝ) * Real.exp (-c * ‖q.1‖ ^ 2)) *
        ((2 : ℝ) ^ (α / 2) * (‖q.2‖ ^ α * Real.exp (-c * ‖q.2‖ ^ 2)))) := by
      rw [Measure.volume_eq_prod]
      exact (hint_c 0 (by norm_num)).mul_prod ((hint_c α (by linarith)).const_mul _)
    refine hprod.congr (Filter.Eventually.of_forall fun q ↦ ?_)
    change _ = bosonMonomialIntegrand α c 0 0 (comRelRotFun q)
    unfold bosonMonomialIntegrand comRelRotFun
    have hquad : ‖(q.1 + q.2) / (Real.sqrt 2 : ℂ)‖ ^ 2 +
        ‖(q.1 - q.2) / (Real.sqrt 2 : ℂ)‖ ^ 2 = ‖q.1‖ ^ 2 + ‖q.2‖ ^ 2 := by
      simp only [norm_div, Complex.norm_real, Real.norm_of_nonneg hs.le, div_pow, hsq]
      have hpar : ‖q.1 + q.2‖ ^ 2 + ‖q.1 - q.2‖ ^ 2 = 2 * (‖q.1‖ ^ 2 + ‖q.2‖ ^ 2) := by
        simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_add, Complex.normSq_sub]; ring
      linarith
    have hdiff : ‖(q.1 + q.2) / (Real.sqrt 2 : ℂ) - (q.1 - q.2) / (Real.sqrt 2 : ℂ)‖ ^ α =
        (2 : ℝ) ^ (α / 2) * ‖q.2‖ ^ α := by
      have hsub : (q.1 + q.2) / (Real.sqrt 2 : ℂ) - (q.1 - q.2) / (Real.sqrt 2 : ℂ) =
          (Real.sqrt 2 : ℂ) * q.2 := by
        have hsne : (Real.sqrt 2 : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
        have hsqc : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by exact_mod_cast hsq
        field_simp [hsne]; linear_combination -q.2 * hsqc
      rw [hsub, norm_mul, Complex.norm_real, Real.norm_of_nonneg hs.le,
        Real.mul_rpow hs.le (norm_nonneg _), Real.sqrt_eq_rpow, ← Real.rpow_mul zero_le_two]
      ring_nf
    have hexp_q : Real.exp (-c * ‖q.1‖ ^ 2) * Real.exp (-c * ‖q.2‖ ^ 2) =
        Real.exp (-c * (‖q.1‖ ^ 2 + ‖q.2‖ ^ 2)) := by rw [← Real.exp_add]; congr 1; ring
    simp only [Nat.mul_zero, pow_zero, one_mul, Real.rpow_zero]
    rw [hquad, hdiff]; linear_combination (2 ^ (α / 2) * ‖q.2‖ ^ α) * hexp_q
  have hlin00 := lintegral_bosonMonomial_factor hα hc 0 0
  rw [← ofReal_integral_eq_lintegral_ofReal h00_int
    (Filter.Eventually.of_forall fun _ ↦ by unfold bosonMonomialIntegrand; positivity)] at hlin00
  have hpre_pos : 0 < (2 * Real.pi) * ((1 / 2 : ℝ) * c ^ (-((2 : ℝ) + 0 + 0 + α / 2)) *
      Real.Gamma ((2 : ℝ) + 0 + 0 + α / 2)) := by
    have := Real.Gamma_pos_of_pos (by linarith : 0 < (2 : ℝ) + 0 + 0 + α / 2); positivity
  have hxi00_fin : (∫⁻ ξ in Set.Ioo (0 : ℝ) (Real.pi / 2),
      ENNReal.ofReal (Real.cos ξ * Real.sin ξ * angularKernel α ξ)) ≠ ⊤ := by
    simp only [Nat.mul_zero, zero_add, pow_one, Nat.cast_zero] at hlin00
    rw [← ENNReal.ofReal_mul (by positivity)] at hlin00
    intro htop
    rw [htop, ENNReal.mul_top (ENNReal.ofReal_eq_zero.not.mpr (not_le.mpr hpre_pos))] at hlin00
    exact ENNReal.ofReal_ne_top hlin00
  have hxi_nn : ∀ (p q : ℕ) (ξ : ℝ), ξ ∈ Set.Ioo (0 : ℝ) (Real.pi / 2) →
      0 ≤ Real.cos ξ ^ (2 * p + 1) * Real.sin ξ ^ (2 * q + 1) * angularKernel α ξ :=
    fun p q ξ hξ ↦ by
      have := Real.cos_pos_of_mem_Ioo ⟨by linarith [hξ.1, Real.pi_pos], hξ.2⟩
      have := Real.sin_pos_of_mem_Ioo ⟨hξ.1, by linarith [hξ.2, Real.pi_pos]⟩
      have := angularKernel_nonneg α ξ; positivity
  have hxi_int : ∀ p q : ℕ, IntegrableOn
      (fun ξ ↦ Real.cos ξ ^ (2 * p + 1) * Real.sin ξ ^ (2 * q + 1) * angularKernel α ξ)
      (Set.Ioo (0 : ℝ) (Real.pi / 2)) := fun p q ↦ by
    refine ⟨((by measurability : Measurable (fun ξ : ℝ ↦ Real.cos ξ ^ (2 * p + 1) *
      Real.sin ξ ^ (2 * q + 1))).mul (measurable_angularKernel α)).aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral, lintegral_congr_ae (ae_restrict_of_forall_mem measurableSet_Ioo
      fun ξ hξ ↦ Real.eNorm_eq_ofReal (hxi_nn p q ξ hξ))]
    refine lt_of_le_of_lt (setLIntegral_mono' measurableSet_Ioo fun ξ hξ ↦
      ENNReal.ofReal_le_ofReal ?_) hxi00_fin.lt_top
    have hc1 : 0 ≤ Real.cos ξ ∧ Real.cos ξ ≤ 1 :=
      ⟨(Real.cos_pos_of_mem_Ioo ⟨by linarith [hξ.1, Real.pi_pos], hξ.2⟩).le, Real.cos_le_one ξ⟩
    have hs1 : 0 ≤ Real.sin ξ ∧ Real.sin ξ ≤ 1 :=
      ⟨(Real.sin_pos_of_mem_Ioo ⟨hξ.1, by linarith [hξ.2, Real.pi_pos]⟩).le, Real.sin_le_one ξ⟩
    exact mul_le_mul_of_nonneg_right (mul_le_mul
      (by simpa using pow_le_pow_of_le_one hc1.1 hc1.2 (by omega : 1 ≤ 2 * p + 1))
      (by simpa using pow_le_pow_of_le_one hs1.1 hs1.2 (by omega : 1 ≤ 2 * q + 1))
      (pow_nonneg hs1.1 _) hc1.1) (angularKernel_nonneg α ξ)
  have hfac := lintegral_bosonMonomial_factor hα hc a b
  have hpre_nn : 0 ≤ (2 * Real.pi) * ((1 / 2 : ℝ) * c ^ (-((2 : ℝ) + a + b + α / 2)) *
      Real.Gamma ((2 : ℝ) + a + b + α / 2)) :=
    mul_nonneg (by positivity) (mul_nonneg (by positivity)
      (Real.Gamma_pos_of_pos (by linarith)).le)
  rw [← ofReal_integral_eq_lintegral_ofReal (hxi_int a b)
      (ae_restrict_of_forall_mem measurableSet_Ioo (hxi_nn a b)),
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hpre_nn] at hfac
  have hint_ab : Integrable (bosonMonomialIntegrand α c a b) := by
    refine ⟨(by unfold bosonMonomialIntegrand; measurability :
      Measurable (bosonMonomialIntegrand α c a b)).aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral, lintegral_congr fun p ↦ Real.eNorm_eq_ofReal
      (by unfold bosonMonomialIntegrand; positivity), hfac]
    exact ENNReal.ofReal_lt_top
  refine ⟨hint_ab, ?_⟩
  have heval := ofReal_integral_eq_lintegral_ofReal hint_ab
    (Filter.Eventually.of_forall fun _ ↦ by unfold bosonMonomialIntegrand; positivity)
  rw [hfac] at heval
  have heq := (ENNReal.ofReal_eq_ofReal_iff
    (integral_nonneg fun _ ↦ by unfold bosonMonomialIntegrand; positivity)
    (mul_nonneg hpre_nn (setIntegral_nonneg measurableSet_Ioo (hxi_nn a b)))).mp heval
  rw [heq, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by positivity)]
  congr 1; refine angular_xi_integral_eq_sum α a b ?_
  have h00_on := hxi_int 0 0; simp only [Nat.mul_zero, zero_add, pow_one] at h00_on
  have h00_mul : IntegrableOn (fun ξ ↦ 2 * (Real.cos ξ * Real.sin ξ * angularKernel α ξ))
      (Set.Ioo (0 : ℝ) (Real.pi / 4)) :=
    (h00_on.mono_set (Ioo_subset_Ioo_right (by linarith [Real.pi_pos]))).const_mul 2
  exact h00_mul.congr_fun (fun ξ _ ↦ by dsimp only; rw [Real.sin_two_mul]; ring) measurableSet_Ioo

/-- Closed-form reduction of `[A^{(α)}(κ)]_{m₁,m₂}` (, corrected with the
`κ^{a + b}` factor from expanding `L_{m₁}^{(0)}(κ² r₁²) L_{m₂}^{(0)}(κ² r₂²)`). -/
theorem bosonMatrixElement_closed_form {α κ : ℝ} (hα : -1 < α) (hκ : 0 < κ) (m₁ m₂ : ℕ) :
    bosonMatrixElement α κ m₁ m₂ =
      normConst α / (2 * κ ^ (α / 2)) *
        ∑ a ∈ Finset.range (m₁ + 1), ∑ b ∈ Finset.range (m₂ + 1),
          (m₁.choose a : ℝ) * (m₂.choose b : ℝ) *
            ((-1 : ℝ) ^ (a + b) / ((a.factorial : ℝ) * (b.factorial : ℝ))) *
            κ ^ (a + b) * (2 * κ / (κ ^ 2 + 1)) ^ ((2 : ℝ) + a + b + α / 2) *
            Real.Gamma ((2 : ℝ) + a + b + α / 2) *
            ((∑ j ∈ Finset.range (a + 1), (-1 : ℝ) ^ j * (a.choose j : ℝ) *
                angularBasisMoment (angularKernel α) (b + j)) +
             (∑ j ∈ Finset.range (b + 1), (-1 : ℝ) ^ j * (b.choose j : ℝ) *
                angularBasisMoment (angularKernel α) (a + j))) := by
  let c : ℝ := (κ ^ 2 + 1) / 2
  have hc : 0 < c := by dsimp only [c]; positivity
  have hlag_expand : ∀ (m : ℕ) (r : ℝ),
      (Polynomial.genLaguerre ℝ 0 m).eval (κ ^ 2 * r ^ 2) =
        ∑ k ∈ Finset.range (m + 1),
          ((m.choose k : ℝ) * (-1 : ℝ) ^ k / (k.factorial : ℝ)) *
            κ ^ (2 * k) * r ^ (2 * k) :=
    fun m r ↦ by
      rw [Polynomial.genLaguerre_def, Polynomial.eval_finsetSum]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
        zero_add, Ring.choose_natCast,
        Nat.choose_symm (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)),
        mul_pow, ← pow_mul, ← pow_mul]
      ring
  have hintegrand : ∀ p : ℂ × ℂ,
      (hoBasisOrbital κ m₁ 0 p.1 * hoBasisOrbital κ m₂ 0 p.2 *
        groundStateBosonWavefunction α p.1 p.2).re =
        ∑ a ∈ Finset.range (m₁ + 1), ∑ b ∈ Finset.range (m₂ + 1),
          ((κ ^ 2 / Real.pi) * normConst α * (m₁.choose a : ℝ) * (m₂.choose b : ℝ) *
            ((-1 : ℝ) ^ (a + b) / ((a.factorial : ℝ) * (b.factorial : ℝ))) *
            κ ^ (2 * a + 2 * b)) * bosonMonomialIntegrand α c a b p := fun p ↦ by
    rw [hoBasisOrbital_zero_angular, hoBasisOrbital_zero_angular,
      groundStateBosonWavefunction_apply]
    simp only [← Complex.ofReal_mul, Complex.ofReal_re]
    have hexp : Real.exp (-κ ^ 2 * ‖p.1‖ ^ 2 / 2) * Real.exp (-κ ^ 2 * ‖p.2‖ ^ 2 / 2) *
        Real.exp (-(‖p.1‖ ^ 2 + ‖p.2‖ ^ 2) / 2) =
        Real.exp (-c * (‖p.1‖ ^ 2 + ‖p.2‖ ^ 2)) := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; dsimp only [c]; ring
    calc hoBasisNormConst κ m₁ 0 *
            (Polynomial.genLaguerre ℝ 0 m₁).eval (κ ^ 2 * ‖p.1‖ ^ 2) *
          Real.exp (-κ ^ 2 * ‖p.1‖ ^ 2 / 2) *
        (hoBasisNormConst κ m₂ 0 *
            (Polynomial.genLaguerre ℝ 0 m₂).eval (κ ^ 2 * ‖p.2‖ ^ 2) *
          Real.exp (-κ ^ 2 * ‖p.2‖ ^ 2 / 2)) *
        (normConst α * ‖p.1 - p.2‖ ^ α * Real.exp (-(‖p.1‖ ^ 2 + ‖p.2‖ ^ 2) / 2))
        = (hoBasisNormConst κ m₁ 0 * hoBasisNormConst κ m₂ 0) * normConst α *
            ((Polynomial.genLaguerre ℝ 0 m₁).eval (κ ^ 2 * ‖p.1‖ ^ 2) *
              (Polynomial.genLaguerre ℝ 0 m₂).eval (κ ^ 2 * ‖p.2‖ ^ 2)) *
            Real.exp (-c * (‖p.1‖ ^ 2 + ‖p.2‖ ^ 2)) * ‖p.1 - p.2‖ ^ α := by rw [← hexp]; ring
      _ = _ := by
          rw [hoBasisNormConst_l0_mul, hlag_expand m₁ ‖p.1‖, hlag_expand m₂ ‖p.2‖,
            Finset.sum_mul_sum, Finset.mul_sum (s := Finset.range (m₁ + 1))]
          simp_rw [Finset.mul_sum (s := Finset.range (m₂ + 1)), Finset.sum_mul]
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          refine Finset.sum_congr rfl fun b _ ↦ ?_
          unfold bosonMonomialIntegrand; rw [pow_add, pow_add]; ring
  rw [bosonMatrixElement_apply]; simp_rw [hintegrand]
  rw [MeasureTheory.integral_finsetSum (G := ℝ) (Finset.range (m₁ + 1)) (fun a _ ↦
    MeasureTheory.integrable_finsetSum (Finset.range (m₂ + 1)) fun b _ ↦
      ((bosonMatrix_monomial_integrable_and_eval hα hc a b).1).const_mul _)]
  simp_rw [MeasureTheory.integral_finsetSum (G := ℝ) (Finset.range (m₂ + 1)) (fun b _ ↦
    ((bosonMatrix_monomial_integrable_and_eval hα hc _ b).1).const_mul _),
    integral_const_mul, fun a b ↦ (bosonMatrix_monomial_integrable_and_eval hα hc a b).2]
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ ↦ ?_
  have hbase : (2 * κ / (κ ^ 2 + 1)) ^ ((2 : ℝ) + a + b + α / 2) =
      κ ^ ((2 : ℝ) + a + b + α / 2) * c ^ (-((2 : ℝ) + a + b + α / 2)) := by
    have hdiv : 2 * κ / (κ ^ 2 + 1) = κ * c⁻¹ := by
      dsimp only [c]; field_simp [show κ ^ 2 + 1 ≠ 0 by positivity]
    rw [hdiv, Real.mul_rpow hκ.le (inv_nonneg.mpr hc.le), Real.inv_rpow hc.le, Real.rpow_neg hc.le]
  have hκ_alg : κ ^ 2 * κ ^ (2 * a + 2 * b) * κ ^ (α / 2) =
      κ ^ ((2 : ℝ) + a + b + α / 2) * κ ^ (a + b) := by
    rw [← Real.rpow_two κ, ← Real.rpow_natCast κ (2 * a + 2 * b),
      ← Real.rpow_natCast κ (a + b), ← Real.rpow_add hκ, ← Real.rpow_add hκ, ← Real.rpow_add hκ]
    congr 1; push_cast; ring
  have hκa_ne : κ ^ (α / 2) ≠ 0 := (Real.rpow_pos_of_pos hκ _).ne'
  rw [hbase]
  set R : ℝ := normConst α * (m₁.choose a : ℝ) * (m₂.choose b : ℝ) *
    ((-1 : ℝ) ^ (a + b) / ((a.factorial : ℝ) * (b.factorial : ℝ))) *
    c ^ (-((2 : ℝ) + a + b + α / 2)) * Real.Gamma ((2 : ℝ) + a + b + α / 2) *
    ((∑ j ∈ Finset.range (a + 1), (-1 : ℝ) ^ j * (a.choose j : ℝ) *
        angularBasisMoment (angularKernel α) (b + j)) +
     (∑ j ∈ Finset.range (b + 1), (-1 : ℝ) ^ j * (b.choose j : ℝ) *
        angularBasisMoment (angularKernel α) (a + j)))
  calc (κ ^ 2 / Real.pi) * normConst α * (m₁.choose a : ℝ) * (m₂.choose b : ℝ) *
        ((-1 : ℝ) ^ (a + b) / ((a.factorial : ℝ) * (b.factorial : ℝ))) *
        κ ^ (2 * a + 2 * b) *
        ((2 * Real.pi) * ((1 / 2 : ℝ) * c ^ (-((2 : ℝ) + a + b + α / 2)) *
          Real.Gamma ((2 : ℝ) + a + b + α / 2)) *
          ((1 / 2 : ℝ) * ((∑ j ∈ Finset.range (a + 1), (-1 : ℝ) ^ j * (a.choose j : ℝ) *
              angularBasisMoment (angularKernel α) (b + j)) +
            (∑ j ∈ Finset.range (b + 1), (-1 : ℝ) ^ j * (b.choose j : ℝ) *
              angularBasisMoment (angularKernel α) (a + j)))))
      = ((κ ^ 2 * κ ^ (2 * a + 2 * b) * κ ^ (α / 2)) / (2 * κ ^ (α / 2))) * R := by
          dsimp only [R]; field_simp [Real.pi_ne_zero, hκa_ne]
    _ = _ := by rw [hκ_alg]; dsimp only [R]; ring

/-- Counterexample verifying the missing `κ^{a + b}` factor in Eq. `\eqref{eq:matrix_long}`
(Eq. (42)): at `α = 0, κ = 2, m₁ = 1, m₂ = 0`, the true matrix element is `-48 / 125`, whereas
the printed formula without `κ^{a + b}` evaluates to `16 / 125`. -/
theorem erratum_matrixElement_missing_kappa :
    bosonMatrixElement 0 2 1 0 = -48 / 125 ∧
      (normConst 0 / (2 * (2 : ℝ) ^ ((0 : ℝ) / 2)) *
        ∑ a ∈ Finset.range 2, ∑ b ∈ Finset.range 1,
          ((1 : ℕ).choose a : ℝ) * ((0 : ℕ).choose b : ℝ) *
            ((-1 : ℝ) ^ (a + b) / ((a.factorial : ℝ) * (b.factorial : ℝ))) *
            (2 * 2 / ((2 : ℝ) ^ 2 + 1)) ^ ((2 : ℝ) + a + b + (0 : ℝ) / 2) *
            Real.Gamma ((2 : ℝ) + a + b + (0 : ℝ) / 2) *
            ((∑ j ∈ Finset.range (a + 1), (-1 : ℝ) ^ j * (a.choose j : ℝ) *
                angularBasisMoment (angularKernel 0) (b + j)) +
             (∑ j ∈ Finset.range (b + 1), (-1 : ℝ) ^ j * (b.choose j : ℝ) *
                angularBasisMoment (angularKernel 0) (a + j)))) = 16 / 125 := by
  have hK0 : ∀ ξ : ℝ, angularKernel 0 ξ = 2 * Real.pi := fun ξ ↦ by simp [angularKernel_apply]
  have hJ0 : angularBasisMoment (angularKernel 0) 0 = Real.pi := by
    simp_rw [angularBasisMoment_apply, hK0, Nat.mul_zero, pow_zero, mul_one,
      show ∀ ξ : ℝ, Real.sin (2 * ξ) * (2 * Real.pi) = (2 * Real.pi) * Real.sin (2 * ξ) by
        intro _; ring, intervalIntegral.integral_const_mul]
    have hd : ∀ ξ ∈ Set.uIcc (0 : ℝ) (Real.pi / 4),
        HasDerivAt (fun t : ℝ ↦ -Real.cos (2 * t) / 2) (Real.sin (2 * ξ)) ξ := fun ξ _ ↦ by
      simpa using (((hasDerivAt_id' ξ).const_mul 2).cos.neg.div_const 2)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      (Continuous.intervalIntegrable (by continuity) _ _),
      show 2 * (Real.pi / 4) = Real.pi / 2 by ring, Real.cos_pi_div_two, mul_zero, Real.cos_zero]
    ring
  have hJ1 : angularBasisMoment (angularKernel 0) 1 = 3 * Real.pi / 4 := by
    simp_rw [angularBasisMoment_apply, hK0,
      show ∀ ξ : ℝ, Real.sin (2 * ξ) * (2 * Real.pi) * Real.cos ξ ^ (2 * 1) =
        (2 * Real.pi) * (Real.sin (2 * ξ) * Real.cos ξ ^ 2) by intro _; ring,
      intervalIntegral.integral_const_mul]
    have hd : ∀ ξ ∈ Set.uIcc (0 : ℝ) (Real.pi / 4),
        HasDerivAt (fun t : ℝ ↦ -Real.cos t ^ 4 / 2) (Real.sin (2 * ξ) * Real.cos ξ ^ 2) ξ :=
      fun ξ _ ↦ by
        convert ((Real.hasDerivAt_cos ξ).pow 4).neg.div_const 2 using 1
        rw [Real.sin_two_mul]; ring
    have hc4 : Real.cos (Real.pi / 4) ^ 4 = 1 / 4 := by
      rw [Real.cos_pi_div_four, div_pow, show (4 : ℕ) = 2 * 2 by norm_num, pow_mul,
        Real.sq_sqrt zero_le_two]; norm_num
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      (Continuous.intervalIntegrable (by continuity) _ _), hc4, Real.cos_zero]; ring
  rw [bosonMatrixElement_closed_form (by norm_num) two_pos]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.choose_zero_right,
    Nat.choose_self, Nat.factorial_zero, Nat.factorial_one, Nat.cast_one, Nat.cast_zero,
    zero_add, add_zero, hJ0, hJ1, show normConst 0 = 1 / Real.pi by simp [normConst_apply]]
  norm_num [Real.rpow_two, show (2 : ℝ) ^ (3 : ℝ) = 8 by norm_num]
  constructor <;> field_simp [Real.pi_ne_zero] <;> ring

/-! ### Two-Particle Correlation Coefficient and Natural-Orbital Expansion -/

/-- Two-particle spatial correlation coefficient `τ = 2 ⟨r₁ r₂ cos θ₁₂⟩ / ⟨r₁² + r₂²⟩`. -/
noncomputable def correlationCoeff (Ψ : ℂ × ℂ → ℂ) : ℝ :=
  (2 * ∫ p : ℂ × ℂ, ‖Ψ p‖ ^ 2 * (p.1 * starRingEnd ℂ p.2).re) /
    (∫ p : ℂ × ℂ, ‖Ψ p‖ ^ 2 * (‖p.1‖ ^ 2 + ‖p.2‖ ^ 2))

@[simp]
theorem correlationCoeff_apply (Ψ : ℂ × ℂ → ℂ) :
    correlationCoeff Ψ =
      (2 * ∫ p : ℂ × ℂ, ‖Ψ p‖ ^ 2 * (p.1 * starRingEnd ℂ p.2).re) /
        (∫ p : ℂ × ℂ, ‖Ψ p‖ ^ 2 * (‖p.1‖ ^ 2 + ‖p.2‖ ^ 2)) := by
  unfold correlationCoeff; rfl

/-- Center-of-mass and relative coordinate representation
`τ = (4 ⟨|Z|²⟩ - ⟨|z|²⟩) / (4 ⟨|Z|²⟩ + ⟨|z|²⟩)`. -/
theorem correlationCoeff_eq_com_rel {Ψ : ℂ × ℂ → ℂ}
    (h1 : Integrable (fun p : ℂ × ℂ ↦ ‖Ψ p‖ ^ 2 * ‖p.1‖ ^ 2))
    (h2 : Integrable (fun p : ℂ × ℂ ↦ ‖Ψ p‖ ^ 2 * ‖p.2‖ ^ 2)) :
    correlationCoeff Ψ =
      (4 * (∫ p : ℂ × ℂ, ‖Ψ p‖ ^ 2 * ‖comCoord p.1 p.2‖ ^ 2) -
        (∫ p : ℂ × ℂ, ‖Ψ p‖ ^ 2 * ‖relCoord p.1 p.2‖ ^ 2)) /
      (4 * (∫ p : ℂ × ℂ, ‖Ψ p‖ ^ 2 * ‖comCoord p.1 p.2‖ ^ 2) +
        (∫ p : ℂ × ℂ, ‖Ψ p‖ ^ 2 * ‖relCoord p.1 p.2‖ ^ 2)) := by
  have hcross : Integrable (fun p : ℂ × ℂ ↦ ‖Ψ p‖ ^ 2 * (p.1 * starRingEnd ℂ p.2).re) := by
    refine ((h1.add h2).div_const 2).mono' ?_ (Filter.Eventually.of_forall fun p ↦ ?_)
    · have hfac : (fun p : ℂ × ℂ ↦ ‖Ψ p‖ ^ 2 * (p.1 * starRingEnd ℂ p.2).re) =
          (fun p : ℂ × ℂ ↦ ‖Ψ p‖ ^ 2 * (‖p.1‖ ^ 2 + ‖p.2‖ ^ 2)) *
          (fun p : ℂ × ℂ ↦ (p.1 * starRingEnd ℂ p.2).re / (‖p.1‖ ^ 2 + ‖p.2‖ ^ 2)) := by
        ext p; dsimp only [Pi.mul_apply]
        by_cases h0 : ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 0
        · simp [norm_eq_zero.mp (by nlinarith [sq_nonneg ‖p.1‖, sq_nonneg ‖p.2‖] : ‖p.1‖ = 0)]
        · field_simp [h0]
      rw [hfac]
      exact ((h1.add h2).aestronglyMeasurable.congr
        (Filter.Eventually.of_forall fun p ↦ by dsimp only [Pi.add_apply]; ring)).mul
        (by measurability : Measurable fun p : ℂ × ℂ ↦
          (p.1 * starRingEnd ℂ p.2).re / (‖p.1‖ ^ 2 + ‖p.2‖ ^ 2)).aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg _)]
      have hre : |(p.1 * starRingEnd ℂ p.2).re| ≤ (‖p.1‖ ^ 2 + ‖p.2‖ ^ 2) / 2 := by
        have h1' := Complex.abs_re_le_norm (p.1 * starRingEnd ℂ p.2)
        rw [norm_mul, Complex.norm_conj] at h1'; nlinarith [sq_nonneg (‖p.1‖ - ‖p.2‖)]
      exact (mul_le_mul_of_nonneg_left hre (sq_nonneg _)).trans_eq
        (by dsimp only [Pi.add_apply]; ring)
  have hZ_id : ∀ z₁ z₂ : ℂ, 4 * ‖comCoord z₁ z₂‖ ^ 2 =
      ‖z₁‖ ^ 2 + ‖z₂‖ ^ 2 + 2 * (z₁ * starRingEnd ℂ z₂).re := fun z₁ z₂ ↦ by
    simp only [comCoord_apply, ← Complex.normSq_eq_norm_sq, Complex.normSq_div,
      Complex.normSq_ofNat, Complex.normSq_add, Complex.mul_re, Complex.conj_re, Complex.conj_im]
    ring
  have hz_id : ∀ z₁ z₂ : ℂ, ‖relCoord z₁ z₂‖ ^ 2 =
      ‖z₁‖ ^ 2 + ‖z₂‖ ^ 2 - 2 * (z₁ * starRingEnd ℂ z₂).re := fun z₁ z₂ ↦ by
    simp only [relCoord_apply, ← Complex.normSq_eq_norm_sq, Complex.normSq_sub, Complex.mul_re,
      Complex.conj_re, Complex.conj_im]
  have hZ_int : Integrable (fun p : ℂ × ℂ ↦ ‖Ψ p‖ ^ 2 * ‖comCoord p.1 p.2‖ ^ 2) :=
    (((h1.add h2).add (hcross.const_mul 2)).div_const 4).congr
      (Filter.Eventually.of_forall fun p ↦ by
        dsimp only [Pi.div_apply, Pi.add_apply]
        linear_combination -(‖Ψ p‖ ^ 2 * hZ_id p.1 p.2) / 4)
  have hz_int : Integrable (fun p : ℂ × ℂ ↦ ‖Ψ p‖ ^ 2 * ‖relCoord p.1 p.2‖ ^ 2) :=
    ((h1.add h2).sub (hcross.const_mul 2)).congr (Filter.Eventually.of_forall fun p ↦ by
      dsimp only [Pi.sub_apply, Pi.add_apply]; linear_combination -(‖Ψ p‖ ^ 2 * hz_id p.1 p.2))
  rw [correlationCoeff_apply, ← integral_const_mul 4, ← integral_sub (hZ_int.const_mul 4) hz_int,
    ← integral_add (hZ_int.const_mul 4) hz_int,
    show (fun p : ℂ × ℂ ↦ 4 * (‖Ψ p‖ ^ 2 * ‖comCoord p.1 p.2‖ ^ 2) -
        ‖Ψ p‖ ^ 2 * ‖relCoord p.1 p.2‖ ^ 2) =
      fun p : ℂ × ℂ ↦ 2 * (2 * (‖Ψ p‖ ^ 2 * (p.1 * starRingEnd ℂ p.2).re)) by
      ext p; linear_combination ‖Ψ p‖ ^ 2 * (hZ_id p.1 p.2 - hz_id p.1 p.2),
    show (fun p : ℂ × ℂ ↦ 4 * (‖Ψ p‖ ^ 2 * ‖comCoord p.1 p.2‖ ^ 2) +
        ‖Ψ p‖ ^ 2 * ‖relCoord p.1 p.2‖ ^ 2) =
      fun p : ℂ × ℂ ↦ 2 * (‖Ψ p‖ ^ 2 * (‖p.1‖ ^ 2 + ‖p.2‖ ^ 2)) by
      ext p; linear_combination ‖Ψ p‖ ^ 2 * (hZ_id p.1 p.2 + hz_id p.1 p.2),
    integral_const_mul 2, integral_const_mul 2, integral_const_mul 2]
  exact (mul_div_mul_left _ _ (two_ne_zero : (2 : ℝ) ≠ 0)).symm

/-- Exact correlation coefficient `τ = -α / (2 + α)` of the two-anyon boson magnetic-gauge
ground state for all `α > -1`. -/
theorem correlationCoeff_groundStateBosonWavefunction {α : ℝ} (hα : -1 < α) :
    correlationCoeff (fun p ↦ groundStateBosonWavefunction α p.1 p.2) = -α / (2 + α) := by
  have hs : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr two_pos
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
  have h2ne : (2 : ℝ) ^ α ≠ 0 := (Real.rpow_pos_of_pos two_pos α).ne'
  have hG : Real.Gamma (α + 1) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hnorm_fac : ∀ p : ℂ × ℂ, ‖groundStateBosonWavefunction α p.1 p.2‖ ^ 2 =
      (normConst α ^ 2 * (2 : ℝ) ^ α) * ((Real.exp (-1 * ‖(comRelRotFun p).1‖ ^ (2 : ℝ))) *
        (‖(comRelRotFun p).2‖ ^ (2 * α) * Real.exp (-1 * ‖(comRelRotFun p).2‖ ^ (2 : ℝ)))) :=
    fun p ↦ by
      rw [groundStateBosonWavefunction_apply, Complex.norm_real, Real.norm_eq_abs, sq_abs]
      have hZ2 : ‖(p.1 + p.2) / (Real.sqrt 2 : ℂ)‖ ^ (2 : ℝ) = ‖p.1 + p.2‖ ^ 2 / 2 := by
        rw [Real.rpow_two, norm_div, Complex.norm_real, Real.norm_of_nonneg hs.le, div_pow, hsq]
      have hz2 : ‖(p.1 - p.2) / (Real.sqrt 2 : ℂ)‖ ^ (2 : ℝ) = ‖p.1 - p.2‖ ^ 2 / 2 := by
        rw [Real.rpow_two, norm_div, Complex.norm_real, Real.norm_of_nonneg hs.le, div_pow, hsq]
      have hzα : ‖p.1 - p.2‖ ^ (2 * α) =
          (2 : ℝ) ^ α * ‖(p.1 - p.2) / (Real.sqrt 2 : ℂ)‖ ^ (2 * α) := by
        rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hs.le,
          Real.div_rpow (norm_nonneg _) hs.le, Real.sqrt_eq_rpow, ← Real.rpow_mul zero_le_two,
          show (1 / 2 : ℝ) * (2 * α) = α by ring]; field_simp [h2ne]
      have hsq_rpow : (‖p.1 - p.2‖ ^ α) ^ 2 = ‖p.1 - p.2‖ ^ (2 * α) := by
        rw [← Real.rpow_two (‖p.1 - p.2‖ ^ α), ← Real.rpow_mul (norm_nonneg _), mul_comm α 2]
      have hexp_split : Real.exp (-(‖p.1‖ ^ 2 + ‖p.2‖ ^ 2) / 2) ^ 2 =
          Real.exp (-1 * (‖p.1 + p.2‖ ^ 2 / 2)) * Real.exp (-1 * (‖p.1 - p.2‖ ^ 2 / 2)) := by
        rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1
        have hpar : ‖p.1 + p.2‖ ^ 2 + ‖p.1 - p.2‖ ^ 2 = 2 * (‖p.1‖ ^ 2 + ‖p.2‖ ^ 2) := by
          simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_add, Complex.normSq_sub]; ring
        linarith
      dsimp only [comRelRotFun]; rw [hZ2, hz2, mul_pow, mul_pow, hsq_rpow, hzα, hexp_split]; ring
  have hrot_eval : ∀ (C e1 e2 : ℝ), -2 < e1 → -2 < e2 →
      (∫ p : ℂ × ℂ, C *
        ((‖(comRelRotFun p).1‖ ^ e1 * Real.exp (-1 * ‖(comRelRotFun p).1‖ ^ (2 : ℝ))) *
         (‖(comRelRotFun p).2‖ ^ e2 * Real.exp (-1 * ‖(comRelRotFun p).2‖ ^ (2 : ℝ))))) =
      C * ((Real.pi * Real.Gamma ((e1 + 2) / 2)) * (Real.pi * Real.Gamma ((e2 + 2) / 2))) :=
    fun C e1 e2 he1 he2 ↦ by
      change (∫ p : ℂ × ℂ, C * ((‖(comRelRotEquiv p).1‖ ^ e1 *
          Real.exp (-1 * ‖(comRelRotEquiv p).1‖ ^ (2 : ℝ))) *
          (‖(comRelRotEquiv p).2‖ ^ e2 * Real.exp (-1 * ‖(comRelRotEquiv p).2‖ ^ (2 : ℝ))))) = _
      rw [(measurePreserving_orthogonalRot : MeasurePreserving comRelRotEquiv volume volume
          ).integral_comp' (fun q : ℂ × ℂ ↦ C * ((‖q.1‖ ^ e1 * Real.exp (-1 * ‖q.1‖ ^ (2 : ℝ))) *
            (‖q.2‖ ^ e2 * Real.exp (-1 * ‖q.2‖ ^ (2 : ℝ))))),
        integral_const_mul, Measure.volume_eq_prod,
        integral_prod_mul (fun z₁ : ℂ ↦ ‖z₁‖ ^ e1 * Real.exp (-1 * ‖z₁‖ ^ (2 : ℝ)))
          (fun z₂ : ℂ ↦ ‖z₂‖ ^ e2 * Real.exp (-1 * ‖z₂‖ ^ (2 : ℝ))),
        Complex.integral_rpow_mul_exp_neg_mul_rpow (by norm_num) he1 one_pos,
        Complex.integral_rpow_mul_exp_neg_mul_rpow (by norm_num) he2 one_pos, Real.one_rpow,
        Real.one_rpow]; ring
  have hZ_sq : (∫ p : ℂ × ℂ, ‖groundStateBosonWavefunction α p.1 p.2‖ ^ 2 *
      ‖comCoord p.1 p.2‖ ^ 2) = 1 / 2 := by
    have hpt : ∀ p : ℂ × ℂ, ‖groundStateBosonWavefunction α p.1 p.2‖ ^ 2 *
        ‖comCoord p.1 p.2‖ ^ 2 = (normConst α ^ 2 * (2 : ℝ) ^ α / 2) *
          ((‖(comRelRotFun p).1‖ ^ (2 : ℝ) * Real.exp (-1 * ‖(comRelRotFun p).1‖ ^ (2 : ℝ))) *
           (‖(comRelRotFun p).2‖ ^ (2 * α) * Real.exp (-1 * ‖(comRelRotFun p).2‖ ^ (2 : ℝ)))) :=
      fun p ↦ by
        have hcom_norm : ‖comCoord p.1 p.2‖ ^ 2 = ‖(comRelRotFun p).1‖ ^ (2 : ℝ) / 2 := by
          dsimp only [comRelRotFun]; rw [comCoord_apply, Real.rpow_two, norm_div, norm_div,
            Complex.norm_real, Real.norm_of_nonneg hs.le, div_pow, div_pow, hsq,
            Complex.norm_ofNat]; ring
        rw [hnorm_fac, hcom_norm]; ring
    have hG2 : Real.Gamma 2 = 1 := by
      rw [show (2 : ℝ) = (1 : ℕ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]; norm_num
    simp_rw [hpt, hrot_eval _ 2 (2 * α) (by norm_num) (by linarith), normConst_sq hα]
    rw [show ((2 : ℝ) + 2) / 2 = 2 by norm_num, hG2,
      show (2 * α + 2) / 2 = α + 1 by ring]; field_simp [Real.pi_ne_zero, h2ne, hG]
  have hz_sq : (∫ p : ℂ × ℂ, ‖groundStateBosonWavefunction α p.1 p.2‖ ^ 2 *
      ‖relCoord p.1 p.2‖ ^ 2) = 2 * (α + 1) := by
    have hpt : ∀ p : ℂ × ℂ, ‖groundStateBosonWavefunction α p.1 p.2‖ ^ 2 *
        ‖relCoord p.1 p.2‖ ^ 2 = (normConst α ^ 2 * (2 : ℝ) ^ α * 2) *
          ((‖(comRelRotFun p).1‖ ^ (0 : ℝ) * Real.exp (-1 * ‖(comRelRotFun p).1‖ ^ (2 : ℝ))) *
           (‖(comRelRotFun p).2‖ ^ (2 * α + 2) * Real.exp (-1 * ‖(comRelRotFun p).2‖ ^ (2 : ℝ)))) :=
      fun p ↦ by
        have hrel_norm : ‖relCoord p.1 p.2‖ ^ 2 = 2 * ‖(comRelRotFun p).2‖ ^ (2 : ℝ) := by
          dsimp only [comRelRotFun]; rw [relCoord_apply, Real.rpow_two, norm_div,
            Complex.norm_real, Real.norm_of_nonneg hs.le, div_pow, hsq]; ring
        have hrp : ‖(comRelRotFun p).2‖ ^ (2 * α) * ‖(comRelRotFun p).2‖ ^ (2 : ℝ) =
            ‖(comRelRotFun p).2‖ ^ (2 * α + 2) := by
          rw [← Real.rpow_add' (norm_nonneg _) (by linarith)]
        rw [hnorm_fac, hrel_norm, Real.rpow_zero, one_mul]
        linear_combination (normConst α ^ 2 * (2 : ℝ) ^ α * 2 *
          Real.exp (-1 * ‖(comRelRotFun p).1‖ ^ (2 : ℝ)) *
          Real.exp (-1 * ‖(comRelRotFun p).2‖ ^ (2 : ℝ))) * hrp
    simp_rw [hpt, hrot_eval _ 0 (2 * α + 2) (by norm_num) (by linarith), normConst_sq hα]
    rw [show ((0 : ℝ) + 2) / 2 = 1 by norm_num,
      show (2 * α + 2 + 2) / 2 = (α + 1) + 1 by ring,
      Real.Gamma_one, Real.Gamma_add_one (by linarith : α + 1 ≠ 0)]
    field_simp [Real.pi_ne_zero, h2ne, hG]
  have h_sum_int : Integrable (fun p : ℂ × ℂ ↦
      ‖groundStateBosonWavefunction α p.1 p.2‖ ^ 2 * (‖p.1‖ ^ 2 + ‖p.2‖ ^ 2)) := by
    rw [show (fun p : ℂ × ℂ ↦ ‖groundStateBosonWavefunction α p.1 p.2‖ ^ 2 *
        (‖p.1‖ ^ 2 + ‖p.2‖ ^ 2)) = fun p : ℂ × ℂ ↦
        2 * (‖groundStateBosonWavefunction α p.1 p.2‖ ^ 2 * ‖comCoord p.1 p.2‖ ^ 2) +
          (‖groundStateBosonWavefunction α p.1 p.2‖ ^ 2 * ‖relCoord p.1 p.2‖ ^ 2) / 2 by
      ext p; linear_combination ‖groundStateBosonWavefunction α p.1 p.2‖ ^ 2 *
        normSq_add_normSq_eq_com_rel p.1 p.2]
    exact ((Integrable.of_integral_ne_zero (by rw [hZ_sq]; norm_num)).const_mul 2).add
      ((Integrable.of_integral_ne_zero (by rw [hz_sq]; linarith)).div_const 2)
  have hmeas_wf : Measurable (fun p : ℂ × ℂ ↦ groundStateBosonWavefunction α p.1 p.2) := by
    simp only [groundStateBosonWavefunction_apply]; measurability
  rw [correlationCoeff_eq_com_rel
      (h_sum_int.mono'
        ((hmeas_wf.norm.pow_const 2).mul
          (continuous_fst.norm.pow 2).measurable).aestronglyMeasurable
        (Filter.Eventually.of_forall fun p ↦ by
          rw [Real.norm_of_nonneg (by positivity)]
          nlinarith [sq_nonneg ‖groundStateBosonWavefunction α p.1 p.2‖, sq_nonneg ‖p.2‖]))
      (h_sum_int.mono'
        ((hmeas_wf.norm.pow_const 2).mul
          (continuous_snd.norm.pow 2).measurable).aestronglyMeasurable
        (Filter.Eventually.of_forall fun p ↦ by
          rw [Real.norm_of_nonneg (by positivity)]
          nlinarith [sq_nonneg ‖groundStateBosonWavefunction α p.1 p.2‖, sq_nonneg ‖p.1‖])),
    hZ_sq, hz_sq]
  have h2a : 2 + α ≠ 0 := by linarith
  calc (4 * (1 / 2) - 2 * (α + 1)) / (4 * (1 / 2) + 2 * (α + 1))
      = (-2 * α) / (2 * (2 + α)) := by ring
    _ = -α / (2 + α) := by field_simp [h2a]

/-- Uncorrelated bosonic limit (`α = 0`): `τ = 0`. -/
theorem correlationCoeff_boson :
    correlationCoeff (fun p ↦ groundStateBosonWavefunction 0 p.1 p.2) = 0 := by
  rw [correlationCoeff_groundStateBosonWavefunction (by norm_num)]; norm_num

/-- Hard-core boson / fermionic statistics limit (`α = 1`): `τ = -1 / 3`. -/
theorem correlationCoeff_hardCore :
    correlationCoeff (fun p ↦ groundStateBosonWavefunction 1 p.1 p.2) = -1 / 3 := by
  rw [correlationCoeff_groundStateBosonWavefunction (by norm_num)]; norm_num

/-- Strict antitonicity of `α ↦ τ(α) = -α / (2 + α)` on `(-1, ∞)`, in particular `[0, 1]`. -/
theorem strictAntiOn_correlationCoeff_groundStateBosonWavefunction :
    StrictAntiOn (fun α : ℝ ↦ correlationCoeff (fun p ↦ groundStateBosonWavefunction α p.1 p.2))
      (Set.Ioi (-1 : ℝ)) := by
  intro α₁ hα₁ α₂ hα₂ hlt; dsimp only
  rw [correlationCoeff_groundStateBosonWavefunction hα₁,
    correlationCoeff_groundStateBosonWavefunction hα₂,
    div_lt_div_iff₀ (by linarith [mem_Ioi.mp hα₂]) (by linarith [mem_Ioi.mp hα₁])]; nlinarith

private theorem integral_Ioo_cexp_int_mul_eq_zero {k : ℤ} (hk : k ≠ 0) :
    (∫ θ in Set.Ioo (-Real.pi) Real.pi, Complex.exp (Complex.I * (θ : ℂ) * (k : ℂ))) = 0 := by
  rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]
  have hkc : (Complex.I * (k : ℂ)) ≠ 0 := mul_ne_zero Complex.I_ne_zero (Int.cast_ne_zero.mpr hk)
  have hderiv : ∀ θ ∈ Set.uIcc (-Real.pi) Real.pi,
      HasDerivAt (fun t : ℝ ↦ Complex.exp (Complex.I * (t : ℂ) * (k : ℂ)) / (Complex.I * (k : ℂ)))
        (Complex.exp (Complex.I * (θ : ℂ) * (k : ℂ))) θ := fun θ _ ↦ by
    have h1 := ((Complex.ofRealCLM.hasDerivAt (x := θ)).const_mul Complex.I).mul_const (k : ℂ)
    simpa [mul_div_cancel_right₀ _ hkc] using (h1.cexp.div_const (Complex.I * (k : ℂ)))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (Continuous.intervalIntegrable (by continuity) _ _),
    show Complex.I * (Real.pi : ℂ) * (k : ℂ) =
      Complex.I * ((-Real.pi : ℝ) : ℂ) * (k : ℂ) + (k : ℂ) * (2 * Real.pi * Complex.I) by
      push_cast; ring,
    Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one, sub_self]

/-- Angular momentum selection rule `⟨φ_{l₁} | z | φ_{l₂}⟩ = 0` whenever `l₁ - l₂ ≠ 1`. -/
theorem sectorOrbital_posMatrixElement_eq_zero_of_sub_ne_one
    {l₁ l₂ : ℤ} (hl : l₁ - l₂ ≠ 1) (ψ₁ ψ₂ : ℝ → ℝ) :
    (∫ z : ℂ, starRingEnd ℂ (sectorOrbital l₁ (fun r ↦ (ψ₁ r : ℂ)) z) * z *
      sectorOrbital l₂ (fun r ↦ (ψ₂ r : ℂ)) z) = 0 := by
  let f : ℂ → ℂ := fun z ↦
    starRingEnd ℂ (sectorOrbital l₁ (fun r ↦ (ψ₁ r : ℂ)) z) * z *
      sectorOrbital l₂ (fun r ↦ (ψ₂ r : ℂ)) z
  change (∫ z : ℂ, f z) = 0
  by_cases hf_int : Integrable f
  · rw [← Complex.integral_comp_polarCoord_symm f, polarCoord_target]
    have hp_int : IntegrableOn (fun q : ℝ × ℝ ↦ q.1 • f (Complex.polarCoord.symm q))
        (Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi) := by
      have h := hf_int.comp_complexPolarCoord_symm; rwa [polarCoord_target] at h
    rw [Measure.volume_eq_prod, MeasureTheory.setIntegral_prod _ hp_int]
    refine setIntegral_eq_zero_of_forall_eq_zero fun r hr ↦ ?_
    have hk : l₂ - l₁ + 1 ≠ 0 := by omega
    have hpt : ∀ θ ∈ Set.Ioo (-Real.pi) Real.pi,
        (r, θ).1 • f (Complex.polarCoord.symm (r, θ)) =
          ((r ^ 2 * ψ₁ r * ψ₂ r * Real.exp (-r ^ 2) : ℝ) : ℂ) *
            Complex.exp (Complex.I * (θ : ℂ) * ((l₂ - l₁ + 1 : ℤ) : ℂ)) := fun θ hθ ↦ by
      have hz : Complex.polarCoord.symm (r, θ) = (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) := by
        rw [Complex.polarCoord_symm_apply, Complex.exp_mul_I, Complex.ofReal_cos,
          Complex.ofReal_sin]
      have hnorm : ‖Complex.polarCoord.symm (r, θ)‖ = r := by
        rw [hz, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le,
          Complex.norm_exp_ofReal_mul_I, mul_one]
      have harg : Complex.arg (Complex.polarCoord.symm (r, θ)) = θ := by
        rw [hz, Complex.arg_real_mul _ hr, Complex.arg_exp_mul_I, toIocMod_eq_self]
        exact ⟨hθ.1, by linarith [hθ.2]⟩
      dsimp only [f]
      rw [sectorOrbital_apply, sectorOrbital_apply, hnorm, harg, hz, Complex.real_smul]
      simp only [map_mul, Complex.conj_ofReal, ← Complex.exp_conj, map_intCast, Complex.conj_I]
      calc (r : ℂ) * (Complex.exp (-Complex.I * (l₁ : ℂ) * (θ : ℂ)) * (ψ₁ r : ℂ) *
            (Real.exp (-r ^ 2 / 2) : ℂ) * ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
            (Complex.exp (Complex.I * (l₂ : ℂ) * (θ : ℂ)) * (ψ₂ r : ℂ) *
              (Real.exp (-r ^ 2 / 2) : ℂ)))
          = ((r : ℂ) ^ 2 * (ψ₁ r : ℂ) * (ψ₂ r : ℂ) *
              ((Real.exp (-r ^ 2 / 2) : ℂ) * (Real.exp (-r ^ 2 / 2) : ℂ))) *
              (Complex.exp (-Complex.I * (l₁ : ℂ) * (θ : ℂ)) *
                Complex.exp ((θ : ℂ) * Complex.I) *
                Complex.exp (Complex.I * (l₂ : ℂ) * (θ : ℂ))) := by ring
        _ = _ := by
            rw [← Complex.exp_add, ← Complex.exp_add,
              show -Complex.I * (l₁ : ℂ) * (θ : ℂ) + (θ : ℂ) * Complex.I +
                Complex.I * (l₂ : ℂ) * (θ : ℂ) =
                Complex.I * (θ : ℂ) * ((l₂ - l₁ + 1 : ℤ) : ℂ) by push_cast; ring,
              ← Complex.ofReal_mul, ← Real.exp_add,
              show -r ^ 2 / 2 + -r ^ 2 / 2 = -r ^ 2 by ring]
            congr 1; push_cast; ring
    rw [setIntegral_congr_fun measurableSet_Ioo hpt, integral_const_mul,
      integral_Ioo_cexp_int_mul_eq_zero hk, mul_zero]
  · exact integral_undef hf_int

/-- Erratum verification for Eq. (51): the printed denominator
`∑_{n,l} (c_{n,l})² ⟨φ_{n,l} | z | φ_{n,l}⟩` vanishes identically (`l - l = 0 ≠ 1`). -/
theorem erratum_correlationCoeff_no_denominator_vanishes (c : ℕ × ℤ → ℝ) (ψ : ℕ × ℤ → ℝ → ℝ) :
    (∑' p : ℕ × ℤ, ((c p) ^ 2 : ℂ) *
      (∫ z : ℂ, starRingEnd ℂ (sectorOrbital p.2 (fun r ↦ (ψ p r : ℂ)) z) * z *
        sectorOrbital p.2 (fun r ↦ (ψ p r : ℂ)) z)) = 0 := by
  have hterm : ∀ p : ℕ × ℤ, ((c p) ^ 2 : ℂ) *
      (∫ z : ℂ, starRingEnd ℂ (sectorOrbital p.2 (fun r ↦ (ψ p r : ℂ)) z) * z *
        sectorOrbital p.2 (fun r ↦ (ψ p r : ℂ)) z) = 0 := fun p ↦ by
    rw [sectorOrbital_posMatrixElement_eq_zero_of_sub_ne_one (by omega) (ψ p) (ψ p), mul_zero]
  simp_rw [hterm, tsum_zero]

/-- Natural-orbital expansion of the two-particle correlation coefficient (
with the corrected denominator `∑_{n,l} (c_{n,l})² ∫ |φ_{n,l}(z)|² |z|² dz`). -/
theorem correlationCoeff_no_expansion {Ψ : ℂ × ℂ → ℂ} {c : ℕ × ℤ → ℝ} {ψ : ℕ × ℤ → ℝ → ℝ}
    (hψ_symm : ∀ n l r, ψ (n, -l) r = ψ (n, l) r)
    (hψ_meas : ∀ p : ℕ × ℤ, Measurable (ψ p))
    (hortho : ∀ p q : ℕ × ℤ,
      (∫ z : ℂ, starRingEnd ℂ (sectorOrbital p.2 (fun r ↦ (ψ p r : ℂ)) z) *
        sectorOrbital q.2 (fun r ↦ (ψ q r : ℂ)) z) = if p = q then 1 else 0)
    (hint : ∀ p : ℕ × ℤ,
      Integrable (fun z : ℂ ↦ ‖sectorOrbital p.2 (fun r ↦ (ψ p r : ℂ)) z‖ ^ 2 * (1 + ‖z‖ ^ 2)))
    (hsumm : Summable (fun p : ℕ × ℤ ↦
      |c p| * (1 + ∫ z : ℂ, ‖sectorOrbital p.2 (fun r ↦ (ψ p r : ℂ)) z‖ ^ 2 *
        (1 + ‖z‖ ^ 2)) ^ 2))
    (hΨ : ∀ p : ℂ × ℂ, Ψ p = ∑' q : ℕ × ℤ,
      (c q : ℂ) * sectorOrbital q.2 (fun r ↦ (ψ q r : ℂ)) p.1 *
        sectorOrbital (-q.2) (fun r ↦ (ψ (q.1, -q.2) r : ℂ)) p.2) :
    correlationCoeff Ψ =
      (∑' pq : (ℕ × ℤ) × (ℕ × ℤ), c pq.1 * c pq.2 *
        ‖∫ z : ℂ, starRingEnd ℂ (sectorOrbital pq.1.2 (fun r ↦ (ψ pq.1 r : ℂ)) z) * z *
          sectorOrbital pq.2.2 (fun r ↦ (ψ pq.2 r : ℂ)) z‖ ^ 2) /
      (∑' p : ℕ × ℤ,
        (c p) ^ 2 * ∫ z : ℂ, ‖sectorOrbital p.2 (fun r ↦ (ψ p r : ℂ)) z‖ ^ 2 * ‖z‖ ^ 2) := by
  let φ : ℕ × ℤ → ℂ → ℂ := fun p ↦ sectorOrbital p.2 (fun r ↦ (ψ p r : ℂ))
  let flip : ℕ × ℤ → ℕ × ℤ := fun p ↦ (p.1, -p.2)
  have hflip_inj : Function.Injective flip := fun ⟨_, _⟩ ⟨_, _⟩ h ↦ by
    simp only [flip, Prod.mk.injEq, neg_inj] at h; exact Prod.ext h.1 h.2
  have hφ_conj : ∀ p z, φ (flip p) z = starRingEnd ℂ (φ p z) := fun ⟨n, l⟩ z ↦ by
    dsimp only [φ, flip]; rw [sectorOrbital_apply, sectorOrbital_apply, hψ_symm]
    simp only [map_mul, Complex.conj_ofReal, ← Complex.exp_conj, map_intCast, Complex.conj_I]
    congr 2; congr 1; push_cast; ring
  have hφ_norm : ∀ p z, ‖φ (flip p) z‖ = ‖φ p z‖ := fun p z ↦ by rw [hφ_conj, Complex.norm_conj]
  have hφ_meas : ∀ p : ℕ × ℤ, Measurable (φ p) := fun p ↦ by
    rw [show φ p = fun z : ℂ ↦ Complex.exp (Complex.I * p.2 * Complex.arg z) * (ψ p ‖z‖ : ℂ) *
        (Real.exp (-‖z‖ ^ 2 / 2) : ℝ) by ext z; dsimp only [φ]; rw [sectorOrbital_apply]]
    exact ((Complex.measurable_exp.comp
      ((measurable_const.mul measurable_const).mul
        (Complex.measurable_ofReal.comp Complex.measurable_arg))).mul
      (Complex.measurable_ofReal.comp ((hψ_meas p).comp continuous_norm.measurable))).mul
      (Complex.measurable_ofReal.comp
        (Real.measurable_exp.comp ((continuous_norm.measurable.pow_const 2).neg.div_const 2)))
  let W : ℕ × ℤ → ℝ := fun p ↦ ∫ z : ℂ, ‖φ p z‖ ^ 2 * (1 + ‖z‖ ^ 2)
  have hW_nonneg : ∀ p, 0 ≤ W p := fun p ↦ integral_nonneg fun _ ↦ by positivity
  have hW_flip : ∀ p, W (flip p) = W p := fun p ↦ by dsimp only [W]; congr 1 with z; rw [hφ_norm]
  have hsc : Summable (fun p : ℕ × ℤ ↦ |c p|) :=
    hsumm.of_nonneg_of_le (fun _ ↦ abs_nonneg _) fun p ↦
      (mul_le_mul_of_nonneg_left (by nlinarith [hW_nonneg p]) (abs_nonneg (c p))).trans_eq'
        (mul_one _)
  have hsW : Summable (fun p : ℕ × ℤ ↦ |c p| * (1 + W p)) :=
    hsumm.of_nonneg_of_le (fun _ ↦ by positivity) fun p ↦
      mul_le_mul_of_nonneg_left (by nlinarith [hW_nonneg p]) (abs_nonneg (c p))
  have h_sum_φ : ∀ p : ℕ × ℤ, (∫ z : ℂ, ‖φ p z‖ ^ 2) = 1 := fun p ↦ by
    have h := hortho p p; simp only [ite_true] at h
    change (∫ z : ℂ, starRingEnd ℂ (φ p z) * φ p z) = 1 at h
    rw [show (fun z : ℂ ↦ starRingEnd ℂ (φ p z) * φ p z) = fun z : ℂ ↦ ((‖φ p z‖ ^ 2 : ℝ) : ℂ) by
      ext z; rw [Complex.conj_mul', Complex.ofReal_pow], integral_complex_ofReal] at h
    exact Complex.ofReal_inj.mp h
  have h_int_φ : ∀ p : ℕ × ℤ, Integrable (fun z : ℂ ↦ ‖φ p z‖ ^ 2) := fun p ↦
    Integrable.of_integral_ne_zero (by rw [h_sum_φ p]; exact one_ne_zero)
  have h_int_φz2 : ∀ p : ℕ × ℤ, Integrable (fun z : ℂ ↦ ‖φ p z‖ ^ 2 * ‖z‖ ^ 2) := fun p ↦
    ((hint p).sub (h_int_φ p)).congr (Filter.Eventually.of_forall fun z ↦ by
      dsimp only [Pi.sub_apply]; ring)
  have h_le_W : ∀ p : ℕ × ℤ, (∫ z : ℂ, ‖φ p z‖ ^ 2 * ‖z‖ ^ 2) ≤ W p := fun p ↦
    integral_mono (h_int_φz2 p) (hint p) fun z ↦ by nlinarith [sq_nonneg ‖φ p z‖]
  let F : ℕ × ℤ → ℂ × ℂ → ℂ := fun q p ↦ (c q : ℂ) * φ q p.1 * φ (flip q) p.2
  let G₁ : ℕ × ℤ → ℂ × ℂ → ℂ := fun q p ↦ p.1 * F q p
  let G₂ : ℕ × ℤ → ℂ × ℂ → ℂ := fun q p ↦ p.2 * F q p
  have hF_meas : ∀ q, Measurable (F q) := fun q ↦
    (measurable_const.mul ((hφ_meas q).comp continuous_fst.measurable)).mul
      ((hφ_meas (flip q)).comp continuous_snd.measurable)
  have hF_sq : ∀ q p, ‖F q p‖ ^ 2 = ((c q) ^ 2 * ‖φ q p.1‖ ^ 2) * ‖φ (flip q) p.2‖ ^ 2 :=
    fun q p ↦ by dsimp only [F]; simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs,
      mul_pow, sq_abs]
  have hLp_norm_sq : ∀ {g : ℂ × ℂ → ℂ} (hg : MemLp g 2 volume),
      ‖hg.toLp g‖ ^ 2 = ∫ p : ℂ × ℂ, ‖g p‖ ^ 2 := fun {g} hg ↦ by
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ) (hg.toLp g), L2.inner_def,
      ← integral_re (L2.integrable_inner (hg.toLp g) (hg.toLp g))]
    refine integral_congr_ae ?_
    filter_upwards [hg.coeFn_toLp] with p hp
    rw [hp, RCLike.inner_apply', Complex.conj_mul', ← Complex.ofReal_pow]
    exact Complex.ofReal_re _
  have hG₁_Lp : ∀ q, MemLp (G₁ q) 2 volume := fun q ↦ by
    have hm : Measurable (G₁ q) := continuous_fst.measurable.mul (hF_meas q)
    rw [memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable]
    simp_rw [show ∀ p, ‖G₁ q p‖ ^ 2 = ((c q) ^ 2 * (‖φ q p.1‖ ^ 2 * ‖p.1‖ ^ 2)) *
      ‖φ (flip q) p.2‖ ^ 2 from fun p ↦ by dsimp only [G₁]; rw [norm_mul, mul_pow, hF_sq]; ring]
    rw [Measure.volume_eq_prod]
    exact ((h_int_φz2 q).const_mul ((c q) ^ 2)).mul_prod (h_int_φ (flip q))
  have hG₂_Lp : ∀ q, MemLp (G₂ q) 2 volume := fun q ↦ by
    have hm : Measurable (G₂ q) := continuous_snd.measurable.mul (hF_meas q)
    rw [memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable]
    simp_rw [show ∀ p, ‖G₂ q p‖ ^ 2 = ((c q) ^ 2 * ‖φ q p.1‖ ^ 2) *
      (‖φ (flip q) p.2‖ ^ 2 * ‖p.2‖ ^ 2) from fun p ↦ by
      dsimp only [G₂]; rw [norm_mul, mul_pow, hF_sq]; ring]
    rw [Measure.volume_eq_prod]
    exact ((h_int_φ q).const_mul ((c q) ^ 2)).mul_prod (h_int_φz2 (flip q))
  have hG₁_norm : ∀ q, ‖(hG₁_Lp q).toLp (G₁ q)‖ ≤ |c q| * (1 + W q) := fun q ↦ by
    rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), hLp_norm_sq (hG₁_Lp q)]
    simp_rw [show ∀ p, ‖G₁ q p‖ ^ 2 = ((c q) ^ 2 * (‖φ q p.1‖ ^ 2 * ‖p.1‖ ^ 2)) *
      ‖φ (flip q) p.2‖ ^ 2 from fun p ↦ by dsimp only [G₁]; rw [norm_mul, mul_pow, hF_sq]; ring]
    rw [Measure.volume_eq_prod, integral_prod_mul (fun z₁ : ℂ ↦ (c q) ^ 2 *
        (‖φ q z₁‖ ^ 2 * ‖z₁‖ ^ 2)) (fun z₂ : ℂ ↦ ‖φ (flip q) z₂‖ ^ 2),
      integral_const_mul, h_sum_φ (flip q), mul_one, ← sq_abs]
    exact (mul_le_mul_of_nonneg_left (by nlinarith [h_le_W q, hW_nonneg q]) (sq_nonneg _)).trans_eq
      (mul_pow _ _ _).symm
  have hG₂_norm : ∀ q, ‖(hG₂_Lp q).toLp (G₂ q)‖ ≤ |c q| * (1 + W q) := fun q ↦ by
    rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), hLp_norm_sq (hG₂_Lp q)]
    simp_rw [show ∀ p, ‖G₂ q p‖ ^ 2 = ((c q) ^ 2 * ‖φ q p.1‖ ^ 2) *
      (‖φ (flip q) p.2‖ ^ 2 * ‖p.2‖ ^ 2) from fun p ↦ by
      dsimp only [G₂]; rw [norm_mul, mul_pow, hF_sq]; ring]
    rw [Measure.volume_eq_prod, integral_prod_mul (fun z₁ : ℂ ↦ (c q) ^ 2 * ‖φ q z₁‖ ^ 2)
        (fun z₂ : ℂ ↦ ‖φ (flip q) z₂‖ ^ 2 * ‖z₂‖ ^ 2),
      integral_const_mul, h_sum_φ q, mul_one, ← sq_abs]
    have hWq : ∫ z : ℂ, ‖φ (flip q) z‖ ^ 2 * ‖z‖ ^ 2 ≤ (1 + W q) ^ 2 := by
      rw [← hW_flip q]; nlinarith [h_le_W (flip q), hW_nonneg (flip q)]
    exact (mul_le_mul_of_nonneg_left hWq (sq_nonneg _)).trans_eq (mul_pow _ _ _).symm
  have hF_ae_sum : ∀ᵐ p : ℂ × ℂ, Summable (fun q ↦ F q p) := by
    have hF_Lp : ∀ q, MemLp (F q) 2 volume := fun q ↦ by
      rw [memLp_two_iff_integrable_sq_norm (hF_meas q).aestronglyMeasurable]
      simp_rw [hF_sq]; rw [Measure.volume_eq_prod]
      exact ((h_int_φ q).const_mul ((c q) ^ 2)).mul_prod (h_int_φ (flip q))
    have hne : ∑' q, eLpNorm (F q) 2 volume ≠ ∞ := by
      have hFn : ∀ q, ‖(hF_Lp q).toLp (F q)‖ = |c q| := fun q ↦ by
        rw [← sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _), hLp_norm_sq (hF_Lp q), sq_abs]
        simp_rw [hF_sq]; rw [Measure.volume_eq_prod,
          integral_prod_mul (fun z₁ : ℂ ↦ (c q) ^ 2 * ‖φ q z₁‖ ^ 2)
            (fun z₂ : ℂ ↦ ‖φ (flip q) z₂‖ ^ 2),
          integral_const_mul, h_sum_φ q, h_sum_φ (flip q)]; ring
      exact ne_of_eq_of_ne
        (tsum_congr fun q ↦ by rw [Lp.eNorm_def, eLpNorm_congr_ae (hF_Lp q).coeFn_toLp])
        (tsum_eNorm_ne_top_iff_summable_norm.mpr (hsc.congr fun q ↦ (hFn q).symm))
    filter_upwards [summable_norm_of_tsum_eLpNorm_ne_top one_le_two hne] with p hp using hp.of_norm
  let v₁ : Lp ℂ 2 volume := ∑' q, (hG₁_Lp q).toLp (G₁ q)
  let v₂ : Lp ℂ 2 volume := ∑' q, (hG₂_Lp q).toLp (G₂ q)
  have hv₁_ae : (v₁ : ℂ × ℂ → ℂ) =ᵐ[volume] fun p ↦ p.1 * Ψ p := by
    filter_upwards [Lp.coeFn_tsum (tsum_eNorm_ne_top_iff_summable_norm.mpr
      (hsW.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hG₁_norm)),
      ae_all_iff.mpr fun q ↦ (hG₁_Lp q).coeFn_toLp, hF_ae_sum] with p hp1 hp2 hFp
    rw [hp1, hΨ p, ← hFp.tsum_mul_left p.1]; exact tsum_congr fun q ↦ by rw [hp2 q]
  have hv₂_ae : (v₂ : ℂ × ℂ → ℂ) =ᵐ[volume] fun p ↦ p.2 * Ψ p := by
    filter_upwards [Lp.coeFn_tsum (tsum_eNorm_ne_top_iff_summable_norm.mpr
      (hsW.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hG₂_norm)),
      ae_all_iff.mpr fun q ↦ (hG₂_Lp q).coeFn_toLp, hF_ae_sum] with p hp1 hp2 hFp
    rw [hp1, hΨ p, ← hFp.tsum_mul_left p.2]; exact tsum_congr fun q ↦ by rw [hp2 q]
  have h_coord_sq : ∀ (v : Lp ℂ 2 volume) (coord : ℂ × ℂ → ℂ),
      ((v : ℂ × ℂ → ℂ) =ᵐ[volume] fun p ↦ coord p * Ψ p) →
      Integrable (fun p : ℂ × ℂ ↦ ‖Ψ p‖ ^ 2 * ‖coord p‖ ^ 2) ∧
        (∫ p : ℂ × ℂ, ‖Ψ p‖ ^ 2 * ‖coord p‖ ^ 2) = (⟪v, v⟫_ℂ).re := fun v coord hvae ↦ by
    refine ⟨((Lp.memLp v).integrable_norm_rpow two_ne_zero ENNReal.ofNat_ne_top).congr ?_, ?_⟩
    · filter_upwards [hvae] with p hp
      simp only [ENNReal.toReal_ofNat, Real.rpow_two, hp, norm_mul]; ring
    · have h2 : (∫ p : ℂ × ℂ, ‖v p‖ ^ 2) = ∫ p : ℂ × ℂ, ‖Ψ p‖ ^ 2 * ‖coord p‖ ^ 2 :=
        integral_congr_ae (by filter_upwards [hvae] with p hp; rw [hp, norm_mul]; ring)
      rw [← h2, ← hLp_norm_sq (Lp.memLp v), Lp.toLp_coeFn, ← inner_self_eq_norm_sq (𝕜 := ℂ) v]
      rfl
  have h_int_cross : (∫ p : ℂ × ℂ, ‖Ψ p‖ ^ 2 * (p.1 * starRingEnd ℂ p.2).re) =
      (⟪v₂, v₁⟫_ℂ).re := by
    rw [L2.inner_def v₂ v₁, ← Complex.reCLM_apply,
      ← Complex.reCLM.integral_comp_comm (L2.integrable_inner v₂ v₁)]
    refine integral_congr_ae ?_
    filter_upwards [hv₁_ae, hv₂_ae] with p hp1 hp2
    rw [Complex.reCLM_apply, RCLike.inner_apply', hp1, hp2, map_mul,
      show starRingEnd ℂ p.2 * starRingEnd ℂ (Ψ p) * (p.1 * Ψ p) =
        (Ψ p * starRingEnd ℂ (Ψ p)) * (p.1 * starRingEnd ℂ p.2) by ring,
      Complex.mul_conj', ← Complex.ofReal_pow, Complex.re_ofReal_mul]
  let M : ℕ × ℤ → ℕ × ℤ → ℂ := fun q₁ q₂ ↦ ∫ z : ℂ, starRingEnd ℂ (φ q₁ z) * z * φ q₂ z
  have h_v21_elem : ∀ q₁ q₂ : ℕ × ℤ,
      ⟪(hG₂_Lp q₁).toLp (G₂ q₁), (hG₁_Lp q₂).toLp (G₁ q₂)⟫_ℂ =
        ((c q₁ * c q₂ * ‖M q₁ q₂‖ ^ 2 : ℝ) : ℂ) := fun q₁ q₂ ↦ by
    rw [L2.inner_def]
    have hae : (fun p : ℂ × ℂ ↦
          ⟪((hG₂_Lp q₁).toLp (G₂ q₁)) p, ((hG₁_Lp q₂).toLp (G₁ q₂)) p⟫_ℂ) =ᵐ[volume]
        fun p : ℂ × ℂ ↦ (((c q₁ * c q₂ : ℝ) : ℂ) * (starRingEnd ℂ (φ q₁ p.1) * p.1 * φ q₂ p.1)) *
          starRingEnd ℂ (starRingEnd ℂ (φ q₁ p.2) * p.2 * φ q₂ p.2) := by
      filter_upwards [(hG₂_Lp q₁).coeFn_toLp, (hG₁_Lp q₂).coeFn_toLp] with p hp1 hp2
      rw [RCLike.inner_apply', hp1, hp2]; dsimp only [G₂, G₁, F]
      simp only [map_mul, Complex.conj_ofReal, hφ_conj]
      rw [starRingEnd_self_apply]; push_cast; ring
    rw [integral_congr_ae hae, Measure.volume_eq_prod,
      integral_prod_mul (fun z₁ : ℂ ↦ ((c q₁ * c q₂ : ℝ) : ℂ) *
          (starRingEnd ℂ (φ q₁ z₁) * z₁ * φ q₂ z₁))
        (fun z₂ : ℂ ↦ starRingEnd ℂ (starRingEnd ℂ (φ q₁ z₂) * z₂ * φ q₂ z₂)),
      integral_const_mul, integral_conj, mul_assoc ((c q₁ * c q₂ : ℝ) : ℂ) (M q₁ q₂),
      Complex.mul_conj', ← Complex.ofReal_pow, ← Complex.ofReal_mul]
  have h_v11_elem : ∀ q₁ q₂ : ℕ × ℤ,
      ⟪(hG₁_Lp q₁).toLp (G₁ q₁), (hG₁_Lp q₂).toLp (G₁ q₂)⟫_ℂ =
        if q₁ = q₂ then (((c q₁) ^ 2 * ∫ z : ℂ, ‖φ q₁ z‖ ^ 2 * ‖z‖ ^ 2 : ℝ) : ℂ) else 0 :=
    fun q₁ q₂ ↦ by
      rw [L2.inner_def]
      have hae : (fun p : ℂ × ℂ ↦
            ⟪((hG₁_Lp q₁).toLp (G₁ q₁)) p, ((hG₁_Lp q₂).toLp (G₁ q₂)) p⟫_ℂ) =ᵐ[volume]
          fun p : ℂ × ℂ ↦ (((c q₁ * c q₂ : ℝ) : ℂ) *
              (starRingEnd ℂ (φ q₁ p.1) * φ q₂ p.1 * ((‖p.1‖ ^ 2 : ℝ) : ℂ))) *
            (starRingEnd ℂ (φ (flip q₁) p.2) * φ (flip q₂) p.2) := by
        filter_upwards [(hG₁_Lp q₁).coeFn_toLp, (hG₁_Lp q₂).coeFn_toLp] with p hp1 hp2
        rw [RCLike.inner_apply', hp1, hp2]; dsimp only [G₁, F]
        simp only [map_mul, Complex.conj_ofReal]
        calc (starRingEnd ℂ p.1 * ((c q₁ : ℂ) * starRingEnd ℂ (φ q₁ p.1) *
                starRingEnd ℂ (φ (flip q₁) p.2))) *
              (p.1 * ((c q₂ : ℂ) * φ q₂ p.1 * φ (flip q₂) p.2))
            = ((c q₁ * c q₂ : ℝ) : ℂ) * (starRingEnd ℂ (φ q₁ p.1) * φ q₂ p.1 *
                (starRingEnd ℂ p.1 * p.1)) *
                (starRingEnd ℂ (φ (flip q₁) p.2) * φ (flip q₂) p.2) := by push_cast; ring
          _ = _ := by rw [Complex.conj_mul', Complex.ofReal_pow]
      rw [integral_congr_ae hae, Measure.volume_eq_prod,
        integral_prod_mul (fun z₁ : ℂ ↦ ((c q₁ * c q₂ : ℝ) : ℂ) *
            (starRingEnd ℂ (φ q₁ z₁) * φ q₂ z₁ * ((‖z₁‖ ^ 2 : ℝ) : ℂ)))
          (fun z₂ : ℂ ↦ starRingEnd ℂ (φ (flip q₁) z₂) * φ (flip q₂) z₂),
        hortho (flip q₁) (flip q₂)]
      simp only [hflip_inj.eq_iff]
      split_ifs with h
      · subst h; rw [mul_one, integral_const_mul,
          show (fun z : ℂ ↦ starRingEnd ℂ (φ q₁ z) * φ q₁ z * ((‖z‖ ^ 2 : ℝ) : ℂ)) =
            fun z : ℂ ↦ ((‖φ q₁ z‖ ^ 2 * ‖z‖ ^ 2 : ℝ) : ℂ) by
            ext z; rw [Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_mul],
          integral_complex_ofReal, ← Complex.ofReal_mul, sq]
      · rw [mul_zero]
  have h_v22_elem : ∀ q₁ q₂ : ℕ × ℤ,
      ⟪(hG₂_Lp q₁).toLp (G₂ q₁), (hG₂_Lp q₂).toLp (G₂ q₂)⟫_ℂ =
        if q₁ = q₂ then (((c q₁) ^ 2 * ∫ z : ℂ, ‖φ q₁ z‖ ^ 2 * ‖z‖ ^ 2 : ℝ) : ℂ) else 0 :=
    fun q₁ q₂ ↦ by
      rw [L2.inner_def]
      have hae : (fun p : ℂ × ℂ ↦
            ⟪((hG₂_Lp q₁).toLp (G₂ q₁)) p, ((hG₂_Lp q₂).toLp (G₂ q₂)) p⟫_ℂ) =ᵐ[volume]
          fun p : ℂ × ℂ ↦ (((c q₁ * c q₂ : ℝ) : ℂ) * (starRingEnd ℂ (φ q₁ p.1) * φ q₂ p.1)) *
            (starRingEnd ℂ (φ (flip q₁) p.2) * φ (flip q₂) p.2 * ((‖p.2‖ ^ 2 : ℝ) : ℂ)) := by
        filter_upwards [(hG₂_Lp q₁).coeFn_toLp, (hG₂_Lp q₂).coeFn_toLp] with p hp1 hp2
        rw [RCLike.inner_apply', hp1, hp2]; dsimp only [G₂, F]
        simp only [map_mul, Complex.conj_ofReal]
        calc (starRingEnd ℂ p.2 * ((c q₁ : ℂ) * starRingEnd ℂ (φ q₁ p.1) *
                starRingEnd ℂ (φ (flip q₁) p.2))) *
              (p.2 * ((c q₂ : ℂ) * φ q₂ p.1 * φ (flip q₂) p.2))
            = ((c q₁ * c q₂ : ℝ) : ℂ) * (starRingEnd ℂ (φ q₁ p.1) * φ q₂ p.1) *
                (starRingEnd ℂ (φ (flip q₁) p.2) * φ (flip q₂) p.2 *
                  (starRingEnd ℂ p.2 * p.2)) := by push_cast; ring
          _ = _ := by rw [Complex.conj_mul', Complex.ofReal_pow]
      rw [integral_congr_ae hae, Measure.volume_eq_prod,
        integral_prod_mul (fun z₁ : ℂ ↦ ((c q₁ * c q₂ : ℝ) : ℂ) *
            (starRingEnd ℂ (φ q₁ z₁) * φ q₂ z₁))
          (fun z₂ : ℂ ↦ starRingEnd ℂ (φ (flip q₁) z₂) * φ (flip q₂) z₂ * ((‖z₂‖ ^ 2 : ℝ) : ℂ)),
        integral_const_mul, hortho q₁ q₂]
      split_ifs with h
      · subst h; rw [mul_one,
          show (fun z : ℂ ↦ starRingEnd ℂ (φ (flip q₁) z) * φ (flip q₁) z *
              ((‖z‖ ^ 2 : ℝ) : ℂ)) = fun z : ℂ ↦ ((‖φ q₁ z‖ ^ 2 * ‖z‖ ^ 2 : ℝ) : ℂ) by
            ext z; rw [Complex.conj_mul', hφ_norm]; push_cast; rfl,
          integral_complex_ofReal, ← Complex.ofReal_mul, sq]
      · rw [mul_zero, zero_mul]
  have h_double_W : Summable (fun pq : (ℕ × ℤ) × (ℕ × ℤ) ↦
      (|c pq.1| * (1 + W pq.1)) * (|c pq.2| * (1 + W pq.2))) :=
    hsW.mul_of_nonneg hsW (fun p ↦ mul_nonneg (abs_nonneg (c p)) (by linarith [hW_nonneg p]))
      (fun p ↦ mul_nonneg (abs_nonneg (c p)) (by linarith [hW_nonneg p]))
  have h_inner_expand : ∀ (u w : ℕ × ℤ → Lp ℂ 2 (volume : Measure (ℂ × ℂ))),
      (∀ q, ‖u q‖ ≤ |c q| * (1 + W q)) → (∀ q, ‖w q‖ ≤ |c q| * (1 + W q)) →
      ⟪∑' q₁, u q₁, ∑' q₂, w q₂⟫_ℂ = ∑' pq : (ℕ × ℤ) × (ℕ × ℤ), ⟪u pq.1, w pq.2⟫_ℂ :=
    fun u w hu hw ↦ by
      have hleft : ⟪∑' q₁, u q₁, ∑' q₂, w q₂⟫_ℂ = ∑' q₁, ⟪u q₁, ∑' q₂, w q₂⟫_ℂ := by
        simpa only [innerSLFlip_apply_apply] using
          (innerSLFlip ℂ (∑' q₂, w q₂)).map_tsum (Summable.of_norm_bounded hsW hu)
      have hright : ∀ q₁, ⟪u q₁, ∑' q₂, w q₂⟫_ℂ = ∑' q₂, ⟪u q₁, w q₂⟫_ℂ := fun q₁ ↦ by
        simpa only [innerSL_apply_apply] using
          (innerSL ℂ (u q₁)).map_tsum (Summable.of_norm_bounded hsW hw)
      have hprod_sum : Summable (fun pq : (ℕ × ℤ) × (ℕ × ℤ) ↦ ⟪u pq.1, w pq.2⟫_ℂ) :=
        Summable.of_norm_bounded h_double_W fun pq ↦
          (norm_inner_le_norm (u pq.1) (w pq.2)).trans
            (mul_le_mul (hu pq.1) (hw pq.2) (norm_nonneg _) (by positivity))
      rw [hleft]; simp_rw [hright]; exact hprod_sum.tsum_prod.symm
  have hdiag_tsum : ∀ g : ℕ × ℤ → ℝ,
      (∑' pq : (ℕ × ℤ) × (ℕ × ℤ), if pq.1 = pq.2 then (g pq.1 : ℂ) else 0) =
        ((∑' p : ℕ × ℤ, g p : ℝ) : ℂ) := fun g ↦ by
    have hinj : Function.Injective (fun p : ℕ × ℤ ↦ (p, p)) := fun _ _ h ↦ (Prod.mk.inj h).1
    have hsup : Function.support
        (fun pq : (ℕ × ℤ) × (ℕ × ℤ) ↦ if pq.1 = pq.2 then (g pq.1 : ℂ) else 0) ⊆
        Set.range (fun p : ℕ × ℤ ↦ (p, p)) := by
      intro ⟨q₁, q₂⟩ hq
      by_cases h : q₁ = q₂
      · exact ⟨q₁, by subst h; rfl⟩
      · simp [h] at hq
    rw [← hinj.tsum_eq hsup]
    simp only [ite_true, Complex.ofReal_tsum]
  have hv21 : (⟪v₂, v₁⟫_ℂ).re =
      ∑' pq : (ℕ × ℤ) × (ℕ × ℤ), c pq.1 * c pq.2 * ‖M pq.1 pq.2‖ ^ 2 := by
    dsimp only [v₂, v₁]
    rw [h_inner_expand (fun q ↦ MemLp.toLp (G₂ q) (hG₂_Lp q))
      (fun q ↦ MemLp.toLp (G₁ q) (hG₁_Lp q)) hG₂_norm hG₁_norm]
    simp_rw [h_v21_elem]
    rw [← Complex.ofReal_tsum, Complex.ofReal_re]
  have hv11 : (⟪v₁, v₁⟫_ℂ).re = ∑' p : ℕ × ℤ, (c p) ^ 2 * ∫ z : ℂ, ‖φ p z‖ ^ 2 * ‖z‖ ^ 2 := by
    dsimp only [v₁]
    rw [h_inner_expand (fun q ↦ MemLp.toLp (G₁ q) (hG₁_Lp q))
      (fun q ↦ MemLp.toLp (G₁ q) (hG₁_Lp q)) hG₁_norm hG₁_norm]
    simp_rw [h_v11_elem]
    exact (congrArg Complex.re
      (hdiag_tsum fun p : ℕ × ℤ ↦ (c p) ^ 2 * ∫ z : ℂ, ‖φ p z‖ ^ 2 * ‖z‖ ^ 2)).trans
      (Complex.ofReal_re _)
  have hv22 : (⟪v₂, v₂⟫_ℂ).re = ∑' p : ℕ × ℤ, (c p) ^ 2 * ∫ z : ℂ, ‖φ p z‖ ^ 2 * ‖z‖ ^ 2 := by
    dsimp only [v₂]
    rw [h_inner_expand (fun q ↦ MemLp.toLp (G₂ q) (hG₂_Lp q))
      (fun q ↦ MemLp.toLp (G₂ q) (hG₂_Lp q)) hG₂_norm hG₂_norm]
    simp_rw [h_v22_elem]
    exact (congrArg Complex.re
      (hdiag_tsum fun p : ℕ × ℤ ↦ (c p) ^ 2 * ∫ z : ℂ, ‖φ p z‖ ^ 2 * ‖z‖ ^ 2)).trans
      (Complex.ofReal_re _)
  obtain ⟨h1_int, h_int_1⟩ := h_coord_sq v₁ Prod.fst hv₁_ae
  obtain ⟨h2_int, h_int_2⟩ := h_coord_sq v₂ Prod.snd hv₂_ae
  rw [correlationCoeff_apply]
  simp_rw [mul_add]
  rw [integral_add h1_int h2_int, h_int_cross, h_int_1, h_int_2,
    hv21, hv11, hv22, ← two_mul]
  exact mul_div_mul_left _ _ (two_ne_zero : (2 : ℝ) ≠ 0)

end

end Papers.arxiv_2309_14023
