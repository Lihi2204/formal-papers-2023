module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luc Haine, "On a generalization of Jacobi's
   elegantissima", arXiv:2305.06717, https://arxiv.org/abs/2305.06717, DOI:
   https://doi.org/10.1016/j.physd.2023.133894. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import TauCeti.Analysis.SpecialFunctions.JacobiElliptic.Pendulum

import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import TauCeti.Analysis.SpecialFunctions.EllipticIntegral.Algebraic
import TauCeti.Analysis.SpecialFunctions.Pow.Real
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Jacobi's Elliptic Functions and the Motions of the Simple Pendulum

Lean formalization (under standard Lean axioms) of Section 2 (together with the complete
elliptic integral formulas from Section 1) of Luc Haine, *"On a generalization of Jacobi's
elegantissima"* (`arXiv:2305.06717`).

We develop the complete real phase portrait of the nonlinear simple pendulum
`m l φ''(t) = -m g sin φ(t)`, equivalently `φ''(t) = -sin φ(t) / R` with `R = l / g`, directly
on genuine `ℝ → ℝ` trajectories via `HasDerivAt`, `deriv`, and `intervalIntegral`:

* **Complete and incomplete algebraic elliptic integrals**: `legendreK k` and its complementary
  partner `legendreK √(1 - k ^ 2)` as improper interval integrals of
  `1 / √((1 - x ^ 2) * (1 - k ^ 2 * x ^ 2))` over `[0, 1]`, together with `IntegrableOn`
  guarantees on `[0, 1]`.
* **Equation of motion, ODE uniqueness, conservation of energy, and inversion integral**:
  the predicate `IsPendulumSolution R φ`, equivalence with Newton's equation
  `m l φ''(t) = -m g sin φ(t)`, global Cauchy uniqueness, mechanical energy
  `pendulumEnergy m g l φ`, conservation of energy along solutions, and the time-inversion
  integral on intervals of positive angular velocity.
* **Equilibria and doubly asymptotic (separatrix) motions**: the constant equilibria `φ ≡ 0` and
  `φ ≡ π`, and the two separatrix trajectories `separatrixPos R` and `separatrixNeg R` solving
  `φ'' = -sin φ / R` with `φ(0) = 0`, hyperbolic-secant angular velocities, separatrix energy
  `2 m g l`, and limits `±π` as `t → ±∞`.
* **Oscillatory motions** (`0 < E < 2 m g l`): `oscillatoryMotion R k` and its period
  `oscillatoryPeriod R k = 4 K(k) √R`, half-angle `sn`/`dn` formulas, Cauchy uniqueness and
  energy classification, quarter-period maximum angle `α = 2 arcsin k`, algebraic elliptic
  integral inversion, and `IsLeast` characterization of the positive period.
* **Complementary motions**: `complementaryMotion R k` starting from rest at `α - π` (obtained
  physically by reversing gravity at maximum excursion) and its least positive period
  `complementaryPeriod R k = 4 K'(k) √R`. The complex imaginary-time relation
  `ϕ(t) = φ(i t + K √R) - π` is established in the companion complex-time module where complex
  Jacobi elliptic functions are introduced.
* **Circulatory motions** (`E > 2 m g l`): `circulatoryMotion R k` and its period
  `circulatoryPeriod R k = 2 k K(k) √R`, strict monotonicity and positive angular velocity,
  half-angle `sn`/`cn` formulas, Cauchy uniqueness and energy classification, unwrapped `2π`
  quasi-periodicity on `ℝ`, exact periodicity on `Real.Angle` and `(sin, cos)`, and `IsLeast`
  characterization of the positive period modulo `2π`.

## Main declarations

* Algebraic elliptic integrals:
  `Pendulum.legendreF_eq_integral_inv_sqrt`, `Pendulum.legendreK_eq_integral_inv_sqrt`,
  `Pendulum.legendreK_compl_eq_integral_inv_sqrt`,
  `Pendulum.legendreK_compl_eq_integral_inv_sqrt_of_sq_le_one`,
  `Pendulum.integrableOn_inv_sqrt_elliptic`, `Pendulum.integrableOn_inv_sqrt_elliptic_compl`.
* Equation of motion, energy, and inversion integral:
  `Pendulum.IsPendulumSolution`, `Pendulum.IsPendulumSolution.of_hasDerivAt`,
  `Pendulum.IsPendulumSolution.contDiff_two`, `Pendulum.eq_of_hasDerivAt_pendulum`,
  `Pendulum.IsPendulumSolution.eq_of_initial_eq`, `Pendulum.newton_pendulum_iff`,
  `Pendulum.pendulumEnergy`, `Pendulum.hasDerivAt_pendulumEnergy`,
  `Pendulum.pendulumEnergy_eq_initial`, `Pendulum.pendulum_inversion_integral`,
  `Pendulum.intervalIntegrable_pendulum_inversion`.
* Equilibria and doubly asymptotic motions:
  `Pendulum.isPendulumSolution_zero`, `Pendulum.isPendulumSolution_pi`,
  `Pendulum.separatrixPos`, `Pendulum.separatrixNeg`,
  `Pendulum.hasDerivAt_separatrixPos`, `Pendulum.hasDerivAt_separatrixNeg`,
  `Pendulum.isPendulumSolution_separatrixPos`, `Pendulum.isPendulumSolution_separatrixNeg`,
  `Pendulum.tendsto_separatrixPos_atTop`, `Pendulum.tendsto_separatrixPos_atBot`,
  `Pendulum.tendsto_separatrixNeg_atTop`, `Pendulum.tendsto_separatrixNeg_atBot`,
  `Pendulum.pendulumEnergy_separatrixPos`, `Pendulum.pendulumEnergy_separatrixNeg`.
* Oscillatory motion:
  `Pendulum.oscillatoryMotion`, `Pendulum.oscillatoryPeriod`,
  `Pendulum.modulus_mem_Ioo_of_maxAngle`, `Pendulum.maxAngle_mem_Ioo_of_modulus`,
  `Pendulum.sin_half_oscillatoryMotion`, `Pendulum.cos_half_oscillatoryMotion`,
  `Pendulum.isPendulumSolution_oscillatoryMotion`, `Pendulum.eq_oscillatoryMotion_of_hasDerivAt`,
  `Pendulum.pendulumEnergy_oscillatoryMotion`, `Pendulum.eq_oscillatoryMotion_of_energy_mem_Ioo`,
  `Pendulum.oscillatoryMotion_quarter_period`, `Pendulum.oscillatoryMotion_neg_quarter_period`,
  `Pendulum.deriv_oscillatoryMotion_quarter_period`, `Pendulum.abs_oscillatoryMotion_le`,
  `Pendulum.integral_inv_sqrt_jacobiSn_oscillatory`,
  `Pendulum.oscillatoryPeriod_div_four_mul_sqrt_eq_integral_iff`,
  `Pendulum.isLeast_oscillatoryPeriod`.
* Complementary motion:
  `Pendulum.complementaryMotion`, `Pendulum.complementaryPeriod`,
  `Pendulum.complementaryMotion_eq_neg_two_mul_arcsin`,
  `Pendulum.isPendulumSolution_complementaryMotion`,
  `Pendulum.eq_complementaryMotion_of_hasDerivAt`,
  `Pendulum.sin_half_complementaryMotion_zero_sq_eq_cos_sq`,
  `Pendulum.sin_half_complementaryMotion_zero_sq`,
  `Pendulum.isLeast_complementaryPeriod`.
* Circulatory motion:
  `Pendulum.circulatoryMotion`, `Pendulum.circulatoryPeriod`,
  `Pendulum.circulatory_energy_gt_iff`, `Pendulum.circulatory_modulus_mem_Ioo_iff`,
  `Pendulum.deriv_circulatoryMotion_pos`, `Pendulum.isPendulumSolution_circulatoryMotion`,
  `Pendulum.eq_circulatoryMotion_of_hasDerivAt`, `Pendulum.pendulumEnergy_circulatoryMotion`,
  `Pendulum.eq_circulatoryMotion_of_two_mul_lt_energy`,
  `Pendulum.sin_half_circulatoryMotion`, `Pendulum.cos_half_circulatoryMotion`,
  `Pendulum.integral_inv_sqrt_sin_half_circulatoryMotion`,
  `Pendulum.circulatoryMotion_add_period`, `Pendulum.circulatoryMotion_add_int_mul_period`,
  `Pendulum.circulatoryMotion_angle_periodic`, `Pendulum.sin_cos_circulatoryMotion_periodic`,
  `Pendulum.isLeast_circulatoryPeriod`.
* Concrete non-degenerate witnesses:
  `Pendulum.benchmark_separatrix_unit`, `Pendulum.benchmark_oscillatory_three_fifths`,
  `Pendulum.benchmark_complementary_three_fifths`, `Pendulum.benchmark_circulatory_three_fifths`.

## Source correspondence

Coverage of `main.tex` (Section 1 complete integrals and Section 2):
* Section 1 (`lines 51–54`):
  `Pendulum.legendreK_eq_integral_inv_sqrt`, `Pendulum.legendreK_compl_eq_integral_inv_sqrt`,
  `Pendulum.legendreK_compl_eq_integral_inv_sqrt_of_sq_le_one`,
  `Pendulum.integrableOn_inv_sqrt_elliptic`, `Pendulum.integrableOn_inv_sqrt_elliptic_compl`.
* Section 2, equation of motion (`lines 70–72`):
  `Pendulum.IsPendulumSolution`, `Pendulum.newton_pendulum_iff`.
* Section 2, equilibria and doubly asymptotic motions (`lines 73–81`):
  `Pendulum.isPendulumSolution_zero`, `Pendulum.isPendulumSolution_pi`,
  `Pendulum.separatrixPos`, `Pendulum.separatrixNeg`,
  `Pendulum.isPendulumSolution_separatrixPos`, `Pendulum.isPendulumSolution_separatrixNeg`,
  `Pendulum.tendsto_separatrixPos_atTop`, `Pendulum.tendsto_separatrixPos_atBot`,
  `Pendulum.tendsto_separatrixNeg_atTop`, `Pendulum.tendsto_separatrixNeg_atBot`.
* Section 2, inversion integral and conservation of energy (`lines 82–89`):
  `Pendulum.pendulumEnergy`, `Pendulum.pendulumEnergy_eq_initial`,
  `Pendulum.pendulum_inversion_integral`, `Pendulum.intervalIntegrable_pendulum_inversion`.
* Section 2, oscillatory motions (`lines 91–116`):
  `Pendulum.oscillatoryMotion`, `Pendulum.oscillatoryPeriod`,
  `Pendulum.modulus_mem_Ioo_of_maxAngle`, `Pendulum.maxAngle_mem_Ioo_of_modulus`,
  `Pendulum.sin_half_oscillatoryMotion`, `Pendulum.cos_half_oscillatoryMotion`,
  `Pendulum.isPendulumSolution_oscillatoryMotion`,
  `Pendulum.eq_oscillatoryMotion_of_energy_mem_Ioo`,
  `Pendulum.integral_inv_sqrt_jacobiSn_oscillatory`,
  `Pendulum.oscillatoryPeriod_div_four_mul_sqrt_eq_integral_iff`,
  `Pendulum.isLeast_oscillatoryPeriod`.
* Section 2, complementary motion (`lines 118–135`):
  `Pendulum.complementaryMotion`, `Pendulum.complementaryPeriod`,
  `Pendulum.complementaryMotion_eq_neg_two_mul_arcsin`,
  `Pendulum.isPendulumSolution_complementaryMotion`,
  `Pendulum.eq_complementaryMotion_of_hasDerivAt`,
  `Pendulum.sin_half_complementaryMotion_zero_sq_eq_cos_sq`,
  `Pendulum.sin_half_complementaryMotion_zero_sq`,
  `Pendulum.isLeast_complementaryPeriod`.
* Section 2, circulatory motions (`lines 137–153`):
  `Pendulum.circulatoryMotion`, `Pendulum.circulatoryPeriod`,
  `Pendulum.circulatory_energy_gt_iff`, `Pendulum.circulatory_modulus_mem_Ioo_iff`,
  `Pendulum.sin_half_circulatoryMotion`, `Pendulum.cos_half_circulatoryMotion`,
  `Pendulum.integral_inv_sqrt_sin_half_circulatoryMotion`,
  `Pendulum.isPendulumSolution_circulatoryMotion`,
  `Pendulum.eq_circulatoryMotion_of_two_mul_lt_energy`,
  `Pendulum.circulatoryMotion_add_period`, `Pendulum.circulatoryMotion_angle_periodic`,
  `Pendulum.isLeast_circulatoryPeriod`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2305_06717

namespace Pendulum

open Filter MeasureTheory Set Topology TauCeti TauCeti.Real

/-! ### 1. Algebraic elliptic integrals on `[0, 1]` -/

private lemma one_div_sqrt_eq_rpow (y : ℝ) : 1 / √y = y ^ (-1 / 2 : ℝ) := by
  rw [one_div, Real.inv_sqrt_eq_rpow]

private lemma compl_modulus_sq_lt_one {k : ℝ} (hk0 : 0 < k) (hk1 : k < 1) :
    √(1 - k ^ 2) ^ 2 < 1 := by
  have h1 : 0 ≤ 1 - k ^ 2 := by nlinarith
  rw [Real.sq_sqrt h1]
  nlinarith

/-- For `|φ| ≤ π / 2`, Legendre's incomplete elliptic integral of the first kind equals the
algebraic interval integral `∫₀^{sin φ} 1 / √((1 - x²)(1 - k² x²)) dx`. -/
theorem legendreF_eq_integral_inv_sqrt {φ : ℝ} (k : ℝ) (hφ : |φ| ≤ Real.pi / 2) :
    legendreF φ k =
      ∫ x in (0 : ℝ)..Real.sin φ, 1 / √((1 - x ^ 2) * (1 - k ^ 2 * x ^ 2)) := by
  rw [legendreF_eq_integral_algebraic k hφ]
  exact intervalIntegral.integral_congr fun x _ ↦ (one_div_sqrt_eq_rpow _).symm

/-- Complete elliptic integral of the first kind in inverse-square-root algebraic form over
`[0, 1]`. -/
theorem legendreK_eq_integral_inv_sqrt (k : ℝ) :
    legendreK k = ∫ x in (0 : ℝ)..1, 1 / √((1 - x ^ 2) * (1 - k ^ 2 * x ^ 2)) := by
  rw [legendreK_eq_integral_algebraic k]
  exact intervalIntegral.integral_congr fun x _ ↦ (one_div_sqrt_eq_rpow _).symm

/-- For `k ^ 2 < 1`, the algebraic elliptic integrand `1 / √((1 - x²)(1 - k² x²))` is integrable
on `[0, 1]`. -/
theorem integrableOn_inv_sqrt_elliptic {k : ℝ} (hk : k ^ 2 < 1) :
    IntegrableOn (fun x ↦ 1 / √((1 - x ^ 2) * (1 - k ^ 2 * x ^ 2))) (Icc 0 1) := by
  have hsub : Icc (0 : ℝ) 1 ⊆ Icc (-1) 1 := Icc_subset_Icc (by norm_num) le_rfl
  exact ((integrableOn_legendreF_algebraic_integrand hk).mono_set hsub).congr_fun
    (fun x _ ↦ (one_div_sqrt_eq_rpow _).symm) measurableSet_Icc

/-- Complementary complete elliptic integral `K'(k) = K(√(1 - k²))` in inverse-square-root
algebraic form over `[0, 1]`. -/
theorem legendreK_compl_eq_integral_inv_sqrt (k : ℝ) :
    legendreK √(1 - k ^ 2) =
      ∫ x in (0 : ℝ)..1, 1 / √((1 - x ^ 2) * (1 - √(1 - k ^ 2) ^ 2 * x ^ 2)) :=
  legendreK_eq_integral_inv_sqrt √(1 - k ^ 2)

/-- For `k ^ 2 ≤ 1`, the complementary complete elliptic integral `K'(k) = K(√(1 - k²))` equals
`∫₀¹ 1 / √((1 - x²)(1 - (1 - k²) x²)) dx`. -/
theorem legendreK_compl_eq_integral_inv_sqrt_of_sq_le_one {k : ℝ} (hk : k ^ 2 ≤ 1) :
    legendreK √(1 - k ^ 2) =
      ∫ x in (0 : ℝ)..1, 1 / √((1 - x ^ 2) * (1 - (1 - k ^ 2) * x ^ 2)) := by
  rw [legendreK_compl_eq_integral_inv_sqrt, Real.sq_sqrt (by linarith)]

/-- For `0 < k < 1`, the complementary algebraic elliptic integrand is integrable on `[0, 1]`. -/
theorem integrableOn_inv_sqrt_elliptic_compl {k : ℝ} (hk0 : 0 < k) (hk1 : k < 1) :
    IntegrableOn (fun x ↦ 1 / √((1 - x ^ 2) * (1 - √(1 - k ^ 2) ^ 2 * x ^ 2))) (Icc 0 1) :=
  integrableOn_inv_sqrt_elliptic (compl_modulus_sq_lt_one hk0 hk1)

/-! ### 2. Equation of motion, conservation of energy, and inversion integral -/

/-- A function `φ : ℝ → ℝ` solves the nonlinear simple pendulum equation with reduced length
parameter `R` if `φ` and `deriv φ` are differentiable on `ℝ` and `φ''(t) = -sin (φ(t)) / R` for
all `t : ℝ`. -/
def IsPendulumSolution (R : ℝ) (φ : ℝ → ℝ) : Prop :=
  Differentiable ℝ φ ∧ Differentiable ℝ (deriv φ) ∧
    ∀ t, deriv (deriv φ) t = -Real.sin (φ t) / R

theorem isPendulumSolution_def (R : ℝ) (φ : ℝ → ℝ) :
    IsPendulumSolution R φ =
      (Differentiable ℝ φ ∧ Differentiable ℝ (deriv φ) ∧
        ∀ t, deriv (deriv φ) t = -Real.sin (φ t) / R) :=
  rfl

@[simp, grind =]
theorem isPendulumSolution_iff {R : ℝ} {φ : ℝ → ℝ} :
    IsPendulumSolution R φ ↔
      Differentiable ℝ φ ∧ Differentiable ℝ (deriv φ) ∧
        ∀ t, deriv (deriv φ) t = -Real.sin (φ t) / R :=
  Iff.rfl

/-- Construct `IsPendulumSolution R φ` from explicit first and second pointwise derivatives. -/
theorem IsPendulumSolution.of_hasDerivAt {R : ℝ} {φ ψ : ℝ → ℝ}
    (hφ : ∀ t, HasDerivAt φ (ψ t) t)
    (hψ : ∀ t, HasDerivAt ψ (-Real.sin (φ t) / R) t) :
    IsPendulumSolution R φ := by
  have hd : deriv φ = ψ := funext fun t ↦ (hφ t).deriv
  refine ⟨fun t ↦ (hφ t).differentiableAt, ?_, ?_⟩
  · rw [hd]
    exact fun t ↦ (hψ t).differentiableAt
  · intro t
    rw [hd]
    exact (hψ t).deriv

theorem IsPendulumSolution.differentiable {R : ℝ} {φ : ℝ → ℝ} (h : IsPendulumSolution R φ) :
    Differentiable ℝ φ :=
  h.1

theorem IsPendulumSolution.differentiable_deriv {R : ℝ} {φ : ℝ → ℝ} (h : IsPendulumSolution R φ) :
    Differentiable ℝ (deriv φ) :=
  h.2.1

theorem IsPendulumSolution.deriv_deriv {R : ℝ} {φ : ℝ → ℝ} (h : IsPendulumSolution R φ) (t : ℝ) :
    deriv (deriv φ) t = -Real.sin (φ t) / R :=
  h.2.2 t

theorem IsPendulumSolution.hasDerivAt_deriv {R : ℝ} {φ : ℝ → ℝ} (h : IsPendulumSolution R φ)
    (t : ℝ) : HasDerivAt (deriv φ) (-Real.sin (φ t) / R) t := by
  simpa only [h.deriv_deriv t] using (h.differentiable_deriv t).hasDerivAt

/-- Every pendulum solution is twice continuously differentiable on `ℝ`. -/
theorem IsPendulumSolution.contDiff_two {R : ℝ} {φ : ℝ → ℝ} (h : IsPendulumSolution R φ) :
    ContDiff ℝ 2 φ := by
  rw [← one_add_one_eq_two, contDiff_succ_iff_deriv]
  refine ⟨h.differentiable, by simp, contDiff_one_iff_deriv.2 ⟨h.differentiable_deriv, ?_⟩⟩
  have hdd : deriv (deriv φ) = fun t ↦ -Real.sin (φ t) / R := funext h.deriv_deriv
  rw [hdd]
  exact ((Real.continuous_sin.comp h.differentiable.continuous).neg).div_const R

/-- Global Cauchy uniqueness for the first-order system `φ' = ψ`, `ψ' = -sin φ / R`. -/
theorem eq_of_hasDerivAt_pendulum {R : ℝ} {φ₁ ψ₁ φ₂ ψ₂ : ℝ → ℝ} {t₀ : ℝ}
    (hφ₁ : ∀ t, HasDerivAt φ₁ (ψ₁ t) t) (hψ₁ : ∀ t, HasDerivAt ψ₁ (-Real.sin (φ₁ t) / R) t)
    (hφ₂ : ∀ t, HasDerivAt φ₂ (ψ₂ t) t) (hψ₂ : ∀ t, HasDerivAt ψ₂ (-Real.sin (φ₂ t) / R) t)
    (h0 : φ₁ t₀ = φ₂ t₀) (hd0 : ψ₁ t₀ = ψ₂ t₀) :
    φ₁ = φ₂ := by
  have hsin : LipschitzWith 1 fun p : ℝ × ℝ ↦ Real.sin p.1 := by
    simpa [Function.comp_def] using
      Real.lipschitzWith_sin.comp (LipschitzWith.prod_fst (α := ℝ) (β := ℝ))
  have hlip2 : LipschitzWith (‖(-R⁻¹ : ℝ)‖₊ * 1) fun p : ℝ × ℝ ↦ -Real.sin p.1 / R := by
    have hmul : (fun p : ℝ × ℝ ↦ -Real.sin p.1 / R) = fun p ↦ (-R⁻¹) * Real.sin p.1 := by
      ext p
      ring
    rw [hmul]
    simpa only [smul_eq_mul, Function.comp_def] using (lipschitzWith_smul (-R⁻¹)).comp hsin
  have h := ODE_solution_unique_univ (v := fun _ p ↦ (p.2, -Real.sin p.1 / R))
    (s := fun _ ↦ univ) (f := fun t ↦ (φ₁ t, ψ₁ t)) (g := fun t ↦ (φ₂ t, ψ₂ t)) (t₀ := t₀)
    (fun _ ↦ (LipschitzWith.prod_snd.prodMk hlip2).lipschitzOnWith)
    (fun t ↦ ⟨(hφ₁ t).prodMk (hψ₁ t), mem_univ _⟩)
    (fun t ↦ ⟨(hφ₂ t).prodMk (hψ₂ t), mem_univ _⟩)
    (Prod.ext h0 hd0)
  exact funext fun t ↦ congr_arg Prod.fst (congr_fun h t)

/-- Two solutions of `IsPendulumSolution R` with matching angle and angular velocity at `t₀`
coincide everywhere on `ℝ`. -/
theorem IsPendulumSolution.eq_of_initial_eq {R : ℝ} {φ₁ φ₂ : ℝ → ℝ} {t₀ : ℝ}
    (h₁ : IsPendulumSolution R φ₁) (h₂ : IsPendulumSolution R φ₂)
    (h0 : φ₁ t₀ = φ₂ t₀) (hd0 : deriv φ₁ t₀ = deriv φ₂ t₀) :
    φ₁ = φ₂ :=
  eq_of_hasDerivAt_pendulum (fun t ↦ (h₁.differentiable t).hasDerivAt) h₁.hasDerivAt_deriv
    (fun t ↦ (h₂.differentiable t).hasDerivAt) h₂.hasDerivAt_deriv h0 hd0

/-- Equivalence between Newton's rotational equation `m l φ''(t) = -m g sin φ(t)` and the reduced
pendulum equation `φ''(t) = -sin φ(t) / R` with `R = l / g`, for nonzero `m`, `l`, and `g`. -/
theorem newton_pendulum_iff {m l g : ℝ} (hm : m ≠ 0) (hl : l ≠ 0) (hg : g ≠ 0)
    (φ : ℝ → ℝ) (t : ℝ) :
    m * l * deriv (deriv φ) t = -m * g * Real.sin (φ t) ↔
      deriv (deriv φ) t = -Real.sin (φ t) / (l / g) := by
  have hR : l / g ≠ 0 := div_ne_zero hl hg
  constructor <;> intro h
  · rw [div_div_eq_mul_div, eq_div_iff hl]
    exact mul_left_cancel₀ hm (by linear_combination h)
  · rw [h, div_div_eq_mul_div]
    field_simp

/-- Mechanical energy `(1 / 2) m l² φ'(t)² + 2 m g l sin²(φ(t) / 2)` of a pendulum of mass `m`,
gravitational acceleration `g`, and length `l` along a trajectory `φ` at time `t`. -/
def pendulumEnergy (m g l : ℝ) (φ : ℝ → ℝ) (t : ℝ) : ℝ :=
  m * l ^ 2 * deriv φ t ^ 2 / 2 + 2 * m * g * l * Real.sin (φ t / 2) ^ 2

theorem pendulumEnergy_def (m g l : ℝ) (φ : ℝ → ℝ) (t : ℝ) :
    pendulumEnergy m g l φ t =
      m * l ^ 2 * deriv φ t ^ 2 / 2 + 2 * m * g * l * Real.sin (φ t / 2) ^ 2 :=
  rfl

/-- The time derivative of the mechanical energy vanishes identically along any solution of the
pendulum equation with `R = l / g`. -/
theorem hasDerivAt_pendulumEnergy (m g l : ℝ) {φ : ℝ → ℝ}
    (hφ : IsPendulumSolution (l / g) φ) (t : ℝ) :
    HasDerivAt (pendulumEnergy m g l φ) 0 t := by
  rcases eq_or_ne l 0 with rfl | hl
  · have hzero : pendulumEnergy m g 0 φ = fun _ ↦ 0 := by
      ext s
      simp [pendulumEnergy_def]
    rw [hzero]
    exact hasDerivAt_const t 0
  · have hd1 : HasDerivAt (fun s ↦ m * l ^ 2 * deriv φ s ^ 2 / 2)
        (m * l ^ 2 * (2 * deriv φ t ^ (2 - 1) * (-Real.sin (φ t) / (l / g))) / 2) t := by
      simpa only [Pi.pow_apply, Nat.cast_ofNat] using
        (((hφ.hasDerivAt_deriv t).pow 2).const_mul (m * l ^ 2)).div_const 2
    have hd2 : HasDerivAt (fun s ↦ 2 * m * g * l * Real.sin (φ s / 2) ^ 2)
        (2 * m * g * l * (2 * Real.sin (φ t / 2) ^ (2 - 1) *
          (Real.cos (φ t / 2) * (deriv φ t / 2)))) t := by
      have hhalf : HasDerivAt (fun s ↦ φ s / 2) (deriv φ t / 2) t :=
        ((hφ.differentiable t).hasDerivAt).div_const 2
      have hsin : HasDerivAt (fun s ↦ Real.sin (φ s / 2))
          (Real.cos (φ t / 2) * (deriv φ t / 2)) t := hhalf.sin
      simpa only [Pi.pow_apply, Nat.cast_ofNat] using
        (hsin.pow 2).const_mul (2 * m * g * l)
    refine (hd1.add hd2).congr_deriv ?_
    have hsin2 : 2 * Real.sin (φ t / 2) * Real.cos (φ t / 2) = Real.sin (φ t) := by
      rw [← Real.sin_two_mul, mul_div_cancel₀ _ two_ne_zero]
    have hcancel : l ^ 2 * (-Real.sin (φ t) * g / l) = -l * g * Real.sin (φ t) := by
      rw [sq, mul_assoc, mul_div_cancel₀ _ hl]
      ring
    norm_num only
    rw [pow_one, pow_one, div_div_eq_mul_div]
    linear_combination m * deriv φ t * hcancel + m * g * l * deriv φ t * hsin2

/-- Conservation of mechanical energy along any solution of `IsPendulumSolution (l / g) φ`. -/
theorem pendulumEnergy_eq_initial (m g l : ℝ) {φ : ℝ → ℝ}
    (hφ : IsPendulumSolution (l / g) φ) (t : ℝ) :
    pendulumEnergy m g l φ t = pendulumEnergy m g l φ 0 := by
  have hd : ∀ s, HasDerivAt (pendulumEnergy m g l φ) 0 s :=
    hasDerivAt_pendulumEnergy m g l hφ
  exact is_const_of_deriv_eq_zero (fun s ↦ (hd s).differentiableAt) (fun s ↦ (hd s).deriv) t 0

/-- Integrability of the pendulum energy-inversion integrand on `[0, φ t]` whenever `deriv φ`
stays positive between `0` and `t`. -/
theorem intervalIntegrable_pendulum_inversion (g : ℝ) {m l t : ℝ} (hm : 0 < m)
    (hl : 0 < l) {φ : ℝ → ℝ} (hφ : IsPendulumSolution (l / g) φ) (hφ0 : φ 0 = 0)
    (hd : ∀ s ∈ uIcc 0 t, 0 < deriv φ s) :
    IntervalIntegrable
      (fun ψ ↦ 1 / √(pendulumEnergy m g l φ 0 - 2 * m * g * l * Real.sin (ψ / 2) ^ 2))
      volume 0 (φ t) := by
  let gFun : ℝ → ℝ :=
    fun ψ ↦ 1 / √(pendulumEnergy m g l φ 0 - 2 * m * g * l * Real.sin (ψ / 2) ^ 2)
  have hiff := intervalIntegral.integrable_comp_mul_deriv_iff_of_deriv_nonneg (a := 0) (b := t)
    (f := φ) (f' := deriv φ) (g := gFun) hφ.differentiable.continuous.continuousOn
    (fun s _ ↦ (hφ.differentiable s).hasDerivAt)
    (fun s hs ↦ (hd s (Ioo_subset_Icc_self hs)).le)
  rw [hφ0] at hiff
  refine hiff.mp ?_
  have hconst : IntervalIntegrable (fun _ : ℝ ↦ (√(m / 2) * l)⁻¹) volume 0 t :=
    intervalIntegrable_const
  refine hconst.congr fun s hs ↦ ?_
  have hs' : s ∈ uIcc 0 t := uIoc_subset_uIcc hs
  have hds : 0 < deriv φ s := hd s hs'
  have hE := pendulumEnergy_eq_initial m g l hφ s
  have hdiff : pendulumEnergy m g l φ 0 - 2 * m * g * l * Real.sin (φ s / 2) ^ 2 =
      (m / 2) * (l * deriv φ s) ^ 2 := by
    rw [← hE, pendulumEnergy_def]
    ring
  simp only [gFun, Function.comp_apply, hdiff]
  rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
  have hm2 : √(m / 2) ≠ 0 := (Real.sqrt_pos.2 (by positivity)).ne'
  field_simp [hm2, hl.ne', hds.ne']

/-- Time-inversion integral for a pendulum trajectory starting at `φ(0) = 0` on any interval
between `0` and `t` where the angular velocity `φ'` remains strictly positive. -/
theorem pendulum_inversion_integral (g : ℝ) {m l t : ℝ} (hm : 0 < m) (hl : 0 < l)
    {φ : ℝ → ℝ} (hφ : IsPendulumSolution (l / g) φ) (hφ0 : φ 0 = 0)
    (hd : ∀ s ∈ uIcc 0 t, 0 < deriv φ s) :
    √(m / 2) * l *
      (∫ ψ in (0 : ℝ)..φ t,
        1 / √(pendulumEnergy m g l φ 0 - 2 * m * g * l * Real.sin (ψ / 2) ^ 2)) = t := by
  let gFun : ℝ → ℝ :=
    fun ψ ↦ 1 / √(pendulumEnergy m g l φ 0 - 2 * m * g * l * Real.sin (ψ / 2) ^ 2)
  have hcov := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg (a := 0) (b := t)
    (f := φ) (f' := deriv φ) (g := gFun) hφ.differentiable.continuous.continuousOn
    (fun s _ ↦ (hφ.differentiable s).hasDerivAt)
    (fun s hs ↦ (hd s (Ioo_subset_Icc_self hs)).le)
  rw [hφ0] at hcov
  change √(m / 2) * l * (∫ ψ in (0 : ℝ)..φ t, gFun ψ) = t
  rw [← hcov, ← intervalIntegral.integral_const_mul]
  have hcongr : ∫ s in (0 : ℝ)..t, √(m / 2) * l * ((gFun ∘ φ) s * deriv φ s) =
      ∫ _ in (0 : ℝ)..t, (1 : ℝ) := by
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    have hds : 0 < deriv φ s := hd s hs
    have hE := pendulumEnergy_eq_initial m g l hφ s
    have hdiff : pendulumEnergy m g l φ 0 - 2 * m * g * l * Real.sin (φ s / 2) ^ 2 =
        (m / 2) * (l * deriv φ s) ^ 2 := by
      rw [← hE, pendulumEnergy_def]
      ring
    simp only [gFun, Function.comp_apply, hdiff]
    rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
    have hm2 : √(m / 2) ≠ 0 := (Real.sqrt_pos.2 (by positivity)).ne'
    field_simp [hm2, hl.ne', hds.ne']
  rw [hcongr]
  simp

/-! ### 3. Constant equilibria and doubly asymptotic (separatrix) motions -/

/-- The downward vertical equilibrium `φ ≡ 0` solves the pendulum equation for every `R`. -/
theorem isPendulumSolution_zero (R : ℝ) : IsPendulumSolution R (fun _ ↦ 0) :=
  IsPendulumSolution.of_hasDerivAt (ψ := fun _ ↦ 0) (fun _ ↦ hasDerivAt_const _ 0)
    (fun _ ↦ by simpa using hasDerivAt_const _ (0 : ℝ))

/-- The upward vertical equilibrium `φ ≡ π` solves the pendulum equation for every `R`. -/
theorem isPendulumSolution_pi (R : ℝ) : IsPendulumSolution R (fun _ ↦ Real.pi) :=
  IsPendulumSolution.of_hasDerivAt (ψ := fun _ ↦ 0) (fun _ ↦ hasDerivAt_const _ Real.pi)
    (fun _ ↦ by simpa using hasDerivAt_const _ (0 : ℝ))

/-- Positive-velocity doubly asymptotic (separatrix) pendulum motion
`φ(t) = 4 arctan(e^{t / √R}) - π` starting at `φ(0) = 0`. -/
def separatrixPos (R t : ℝ) : ℝ :=
  4 * Real.arctan (Real.exp (t / √R)) - Real.pi

/-- Negative-velocity doubly asymptotic (separatrix) pendulum motion
`φ(t) = 4 arctan(e^{-t / √R}) - π` starting at `φ(0) = 0`. -/
def separatrixNeg (R t : ℝ) : ℝ :=
  4 * Real.arctan (Real.exp (-t / √R)) - Real.pi

theorem separatrixPos_def (R t : ℝ) :
    separatrixPos R t = 4 * Real.arctan (Real.exp (t / √R)) - Real.pi :=
  rfl

theorem separatrixNeg_def (R t : ℝ) :
    separatrixNeg R t = 4 * Real.arctan (Real.exp (-t / √R)) - Real.pi :=
  rfl

@[simp, grind =]
theorem separatrixPos_zero (R : ℝ) : separatrixPos R 0 = 0 := by
  rw [separatrixPos_def, zero_div, Real.exp_zero, Real.arctan_one]
  ring

@[simp, grind =]
theorem separatrixNeg_zero (R : ℝ) : separatrixNeg R 0 = 0 := by
  rw [separatrixNeg_def, neg_zero, zero_div, Real.exp_zero, Real.arctan_one]
  ring

theorem separatrixNeg_eq_separatrixPos_neg (R t : ℝ) :
    separatrixNeg R t = separatrixPos R (-t) := by
  rw [separatrixNeg_def, separatrixPos_def, neg_div]

@[simp, grind =]
theorem separatrixPos_neg (R t : ℝ) : separatrixPos R (-t) = -separatrixPos R t := by
  rw [separatrixPos_def, separatrixPos_def, neg_div, Real.exp_neg,
    Real.arctan_inv_of_pos (Real.exp_pos _)]
  ring

theorem separatrixNeg_eq_neg_separatrixPos (R t : ℝ) :
    separatrixNeg R t = -separatrixPos R t := by
  rw [separatrixNeg_eq_separatrixPos_neg, separatrixPos_neg]

private lemma sin_separatrix_aux (u : ℝ) :
    Real.sin (4 * Real.arctan (Real.exp u) - Real.pi) = 2 * Real.sinh u / Real.cosh u ^ 2 := by
  set x := Real.exp u
  have hx : 0 < x := Real.exp_pos u
  have h1x : 0 < 1 + x ^ 2 := by positivity
  have hs2 : Real.sin (2 * Real.arctan x) = 2 * x / (1 + x ^ 2) := by
    rw [Real.sin_two_mul, Real.sin_arctan, Real.cos_arctan]
    calc 2 * (x / √(1 + x ^ 2)) * (1 / √(1 + x ^ 2))
        = 2 * x / (√(1 + x ^ 2) * √(1 + x ^ 2)) := by ring
      _ = 2 * x / (1 + x ^ 2) := by rw [Real.mul_self_sqrt h1x.le]
  have hc2 : Real.cos (2 * Real.arctan x) = (1 - x ^ 2) / (1 + x ^ 2) := by
    rw [Real.cos_two_mul, Real.cos_arctan, div_pow, one_pow, Real.sq_sqrt h1x.le]
    field_simp [h1x.ne']
    ring
  have h4 : 4 * Real.arctan x = 2 * (2 * Real.arctan x) := by ring
  rw [Real.sin_sub_pi, h4, Real.sin_two_mul, hs2, hc2, Real.sinh_eq, Real.cosh_eq,
    Real.exp_neg]
  field_simp [hx.ne', h1x.ne']
  ring

/-- The angular velocity of `separatrixPos R` is `2 / (√R cosh (t / √R))`. -/
theorem hasDerivAt_separatrixPos (R t : ℝ) :
    HasDerivAt (separatrixPos R) (2 / (√R * Real.cosh (t / √R))) t := by
  have hu : HasDerivAt (fun s ↦ s / √R) (1 / √R) t := by
    simpa [div_eq_mul_inv] using (hasDerivAt_id t).div_const √R
  have hexp : HasDerivAt (fun s ↦ Real.exp (s / √R)) (Real.exp (t / √R) * (1 / √R)) t :=
    hu.exp
  have hatan : HasDerivAt (fun s ↦ Real.arctan (Real.exp (s / √R)))
      (1 / (1 + Real.exp (t / √R) ^ 2) * (Real.exp (t / √R) * (1 / √R))) t :=
    (Real.hasDerivAt_arctan _).comp t hexp
  have hmain := (hatan.const_mul 4).sub_const Real.pi
  refine (hmain.congr_of_eventuallyEq (.of_forall (separatrixPos_def R))).congr_deriv ?_
  have hexp_pos : 0 < Real.exp (t / √R) := Real.exp_pos _
  have h1 : 1 + Real.exp (t / √R) ^ 2 ≠ 0 := by positivity
  have hcosh : Real.cosh (t / √R) ≠ 0 := (Real.cosh_pos _).ne'
  rw [Real.cosh_eq, Real.exp_neg]
  field_simp [hexp_pos.ne', h1, hcosh]
  ring

theorem deriv_separatrixPos (R t : ℝ) :
    deriv (separatrixPos R) t = 2 / (√R * Real.cosh (t / √R)) :=
  (hasDerivAt_separatrixPos R t).deriv

/-- The angular velocity of `separatrixNeg R` is `-2 / (√R cosh (t / √R))`. -/
theorem hasDerivAt_separatrixNeg (R t : ℝ) :
    HasDerivAt (separatrixNeg R) (-2 / (√R * Real.cosh (t / √R))) t := by
  have h := (hasDerivAt_separatrixPos R t).neg
  refine (h.congr_of_eventuallyEq
    (.of_forall fun s ↦ separatrixNeg_eq_neg_separatrixPos R s)).congr_deriv ?_
  ring

theorem deriv_separatrixNeg (R t : ℝ) :
    deriv (separatrixNeg R) t = -2 / (√R * Real.cosh (t / √R)) :=
  (hasDerivAt_separatrixNeg R t).deriv

/-- For `0 < R`, the positive-velocity separatrix `separatrixPos R` solves the pendulum equation
`φ''(t) = -sin φ(t) / R`. -/
theorem isPendulumSolution_separatrixPos {R : ℝ} (hR : 0 < R) :
    IsPendulumSolution R (separatrixPos R) := by
  refine IsPendulumSolution.of_hasDerivAt (hasDerivAt_separatrixPos R) fun t ↦ ?_
  have hR0 : √R ≠ 0 := (Real.sqrt_pos.2 hR).ne'
  have hcosh0 : Real.cosh (t / √R) ≠ 0 := (Real.cosh_pos _).ne'
  have hu : HasDerivAt (fun s ↦ s / √R) (1 / √R) t := by
    simpa [div_eq_mul_inv] using (hasDerivAt_id t).div_const √R
  have hcosh : HasDerivAt (fun s ↦ √R * Real.cosh (s / √R))
      (√R * (Real.sinh (t / √R) * (1 / √R))) t :=
    ((Real.hasDerivAt_cosh _).comp t hu).const_mul √R
  have hinv := (hcosh.inv (mul_ne_zero hR0 hcosh0)).const_mul 2
  refine (hinv.congr_of_eventuallyEq (.of_forall fun s ↦ by
    change 2 / (√R * Real.cosh (s / √R)) = 2 * (√R * Real.cosh (s / √R))⁻¹
    rw [div_eq_mul_inv])).congr_deriv ?_
  rw [separatrixPos_def, sin_separatrix_aux]
  field_simp [hR.ne', hR0, hcosh0]
  rw [Real.sq_sqrt hR.le]
  ring

/-- For `0 < R`, the negative-velocity separatrix `separatrixNeg R` solves the pendulum equation
`φ''(t) = -sin φ(t) / R`. -/
theorem isPendulumSolution_separatrixNeg {R : ℝ} (hR : 0 < R) :
    IsPendulumSolution R (separatrixNeg R) := by
  refine IsPendulumSolution.of_hasDerivAt (hasDerivAt_separatrixNeg R) fun t ↦ ?_
  have hpos := (isPendulumSolution_separatrixPos hR).hasDerivAt_deriv t
  rw [funext (deriv_separatrixPos R)] at hpos
  have hneg := hpos.neg
  have hfun : (fun s ↦ -(2 / (√R * Real.cosh (s / √R)))) =
      fun s ↦ -2 / (√R * Real.cosh (s / √R)) := by
    ext s
    ring
  rw [← hfun]
  refine hneg.congr_deriv ?_
  rw [separatrixNeg_eq_neg_separatrixPos, Real.sin_neg]
  ring

/-- As `t → +∞`, `separatrixPos R t` tends to `π` for `0 < R`. -/
theorem tendsto_separatrixPos_atTop {R : ℝ} (hR : 0 < R) :
    Tendsto (separatrixPos R) atTop (𝓝 Real.pi) := by
  have h1 : Tendsto (fun t : ℝ ↦ t / √R) atTop atTop :=
    tendsto_id.atTop_div_const (Real.sqrt_pos.2 hR)
  have h2 : Tendsto (fun t : ℝ ↦ Real.arctan (Real.exp (t / √R))) atTop (𝓝 (Real.pi / 2)) :=
    (Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp
      (Real.tendsto_exp_atTop.comp h1)
  have h3 := (h2.const_mul 4).sub_const Real.pi
  have hpi : 4 * (Real.pi / 2) - Real.pi = Real.pi := by ring
  rw [hpi] at h3
  exact h3.congr fun t ↦ (separatrixPos_def R t).symm

/-- As `t → -∞`, `separatrixPos R t` tends to `-π` for `0 < R`. -/
theorem tendsto_separatrixPos_atBot {R : ℝ} (hR : 0 < R) :
    Tendsto (separatrixPos R) atBot (𝓝 (-Real.pi)) := by
  have h := (tendsto_separatrixPos_atTop hR).neg.comp tendsto_neg_atBot_atTop
  exact h.congr fun t ↦ by simp [Function.comp_apply]

/-- As `t → +∞`, `separatrixNeg R t` tends to `-π` for `0 < R`. -/
theorem tendsto_separatrixNeg_atTop {R : ℝ} (hR : 0 < R) :
    Tendsto (separatrixNeg R) atTop (𝓝 (-Real.pi)) :=
  (tendsto_separatrixPos_atTop hR).neg.congr fun t ↦ (separatrixNeg_eq_neg_separatrixPos R t).symm

/-- As `t → -∞`, `separatrixNeg R t` tends to `π` for `0 < R`. -/
theorem tendsto_separatrixNeg_atBot {R : ℝ} (hR : 0 < R) :
    Tendsto (separatrixNeg R) atBot (𝓝 Real.pi) := by
  simpa using (tendsto_separatrixPos_atBot hR).neg.congr fun t ↦
    (separatrixNeg_eq_neg_separatrixPos R t).symm

/-- The mechanical energy along `separatrixPos (l / g)` equals the critical upright-equilibrium
energy `2 m g l` (`0 < g`, `0 < l`). -/
theorem pendulumEnergy_separatrixPos (m : ℝ) {g l : ℝ} (hg : 0 < g) (hl : 0 < l) (t : ℝ) :
    pendulumEnergy m g l (separatrixPos (l / g)) t = 2 * m * g * l := by
  have hR : 0 < l / g := div_pos hl hg
  rw [pendulumEnergy_eq_initial m g l (isPendulumSolution_separatrixPos hR) t,
    pendulumEnergy_def, separatrixPos_zero, deriv_separatrixPos]
  simp only [zero_div, Real.cosh_zero, mul_one, Real.sin_zero, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow]
  rw [div_pow, Real.sq_sqrt hR.le]
  field_simp [hl.ne', hg.ne']
  ring

/-- The mechanical energy along `separatrixNeg (l / g)` equals `2 m g l` (`0 < g`, `0 < l`). -/
theorem pendulumEnergy_separatrixNeg (m : ℝ) {g l : ℝ} (hg : 0 < g) (hl : 0 < l) (t : ℝ) :
    pendulumEnergy m g l (separatrixNeg (l / g)) t = 2 * m * g * l := by
  have hR : 0 < l / g := div_pos hl hg
  rw [pendulumEnergy_eq_initial m g l (isPendulumSolution_separatrixNeg hR) t,
    pendulumEnergy_def, separatrixNeg_zero, deriv_separatrixNeg]
  simp only [zero_div, Real.cosh_zero, mul_one, Real.sin_zero, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow]
  rw [div_pow, Real.sq_sqrt hR.le]
  field_simp [hl.ne', hg.ne']
  ring

/-! ### 4. Oscillatory motions -/

/-- Oscillatory motion `φ(t) = 2 arcsin(k sn(t / √R, k))` of the simple pendulum starting at
`φ(0) = 0` with positive angular velocity when `0 < k < 1` and `0 < R`. -/
def oscillatoryMotion (R k t : ℝ) : ℝ :=
  2 * Real.arcsin (k * jacobiSn k (t / √R))

/-- Period `T = 4 K(k) √R` of the oscillatory pendulum motion with parameter `R` and modulus `k`. -/
def oscillatoryPeriod (R k : ℝ) : ℝ :=
  4 * legendreK k * √R

theorem oscillatoryMotion_def (R k t : ℝ) :
    oscillatoryMotion R k t = 2 * Real.arcsin (k * jacobiSn k (t / √R)) :=
  rfl

theorem oscillatoryPeriod_def (R k : ℝ) :
    oscillatoryPeriod R k = 4 * legendreK k * √R :=
  rfl

@[simp, grind =]
theorem oscillatoryMotion_zero (R k : ℝ) : oscillatoryMotion R k 0 = 0 := by
  simp [oscillatoryMotion_def]

@[simp, grind =]
theorem oscillatoryMotion_neg (R k t : ℝ) :
    oscillatoryMotion R k (-t) = -oscillatoryMotion R k t := by
  simp [oscillatoryMotion_def, neg_div]

/-- For a maximum oscillation angle `α ∈ (0, π)`, the modulus `k = sin (α / 2)` lies in `(0, 1)`
and satisfies `2 arcsin k = α`. -/
theorem modulus_mem_Ioo_of_maxAngle {α : ℝ} (hα0 : 0 < α) (hαpi : α < Real.pi) :
    Real.sin (α / 2) ∈ Ioo 0 1 ∧ 2 * Real.arcsin (Real.sin (α / 2)) = α := by
  refine ⟨⟨Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith), ?_⟩, ?_⟩
  · rw [← Real.sin_pi_div_two]
    exact Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [Real.pi_pos]) le_rfl (by linarith)
  · rw [Real.arcsin_sin (by linarith) (by linarith)]
    ring

/-- For a modulus `k ∈ (0, 1)`, the maximum oscillation angle `α = 2 arcsin k` lies in `(0, π)`
and satisfies `sin (α / 2) = k`. -/
theorem maxAngle_mem_Ioo_of_modulus {k : ℝ} (hk0 : 0 < k) (hk1 : k < 1) :
    2 * Real.arcsin k ∈ Ioo 0 Real.pi ∧ Real.sin ((2 * Real.arcsin k) / 2) = k := by
  have ha0 : 0 < Real.arcsin k := Real.arcsin_pos.2 hk0
  have ha1 : Real.arcsin k < Real.pi / 2 := Real.arcsin_lt_pi_div_two.2 hk1
  refine ⟨⟨by linarith, by linarith⟩, ?_⟩
  rw [mul_div_cancel_left₀ _ two_ne_zero, Real.sin_arcsin (by linarith) hk1.le]

/-- Half-angle sine formula `sin (φ(t) / 2) = k sn(t / √R, k)` for `|k| ≤ 1`. -/
theorem sin_half_oscillatoryMotion {k : ℝ} (hk : |k| ≤ 1) (R t : ℝ) :
    Real.sin (oscillatoryMotion R k t / 2) = k * jacobiSn k (t / √R) := by
  have hb : |k * jacobiSn k (t / √R)| ≤ 1 := by
    rw [abs_mul, jacobiSn_def]
    exact (mul_le_mul hk (Real.abs_sin_le_one _) (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
  rw [oscillatoryMotion_def, mul_div_cancel_left₀ _ two_ne_zero,
    Real.sin_arcsin (neg_le_of_abs_le hb) (le_of_abs_le hb)]

/-- Half-angle cosine formula `cos (φ(t) / 2) = dn(t / √R, k)`. -/
theorem cos_half_oscillatoryMotion (R k t : ℝ) :
    Real.cos (oscillatoryMotion R k t / 2) = jacobiDn k (t / √R) := by
  rw [oscillatoryMotion_def, mul_div_cancel_left₀ _ two_ne_zero, Real.cos_arcsin, mul_pow,
    ← jacobiDn_def]

/-- First derivative of `oscillatoryMotion R k` for `k ^ 2 < 1`:
`φ'(t) = 2 k cn(t / √R, k) / √R`. -/
theorem hasDerivAt_oscillatoryMotion {k : ℝ} (hk : k ^ 2 < 1) (R t : ℝ) :
    HasDerivAt (oscillatoryMotion R k) (2 * k * jacobiCn k (t / √R) / √R) t := by
  have hu : HasDerivAt (fun s ↦ s / √R) (1 / √R) t := by
    simpa [div_eq_mul_inv] using (hasDerivAt_id t).div_const √R
  have hx := ((hasDerivAt_jacobiSn hk (t / √R)).comp t hu).const_mul k
  have hx2 : (k * jacobiSn k (t / √R)) ^ 2 < 1 := by
    rw [mul_pow]
    linarith [one_sub_sq_mul_jacobiSn_sq_pos hk (t / √R)]
  have h₁ : k * jacobiSn k (t / √R) ≠ -1 := fun h ↦ by
    rw [h] at hx2; norm_num at hx2
  have h₂ : k * jacobiSn k (t / √R) ≠ 1 := fun h ↦ by
    rw [h] at hx2; norm_num at hx2
  refine ((((Real.hasDerivAt_arcsin h₁ h₂).comp t hx).const_mul 2).congr_of_eventuallyEq
    (.of_forall (oscillatoryMotion_def R k))).congr_deriv ?_
  rw [mul_pow, ← jacobiDn_def]
  field_simp [(jacobiDn_pos hk (t / √R)).ne']

theorem deriv_oscillatoryMotion {k : ℝ} (hk : k ^ 2 < 1) (R t : ℝ) :
    deriv (oscillatoryMotion R k) t = 2 * k * jacobiCn k (t / √R) / √R :=
  (hasDerivAt_oscillatoryMotion hk R t).deriv

@[simp, grind =]
theorem deriv_oscillatoryMotion_zero {k : ℝ} (hk : k ^ 2 < 1) (R : ℝ) :
    deriv (oscillatoryMotion R k) 0 = 2 * k / √R := by
  simp [deriv_oscillatoryMotion hk]

/-- Second derivative of `oscillatoryMotion R k` for `0 < R` and `k ^ 2 < 1`. -/
theorem hasDerivAt_deriv_oscillatoryMotion {R k : ℝ} (hR : 0 < R) (hk : k ^ 2 < 1) (t : ℝ) :
    HasDerivAt (deriv (oscillatoryMotion R k)) (-Real.sin (oscillatoryMotion R k t) / R) t := by
  have hk_abs : |k| ≤ 1 := ((sq_lt_one_iff_abs_lt_one k).1 hk).le
  have hu : HasDerivAt (fun s ↦ s / √R) (1 / √R) t := by
    simpa [div_eq_mul_inv] using (hasDerivAt_id t).div_const √R
  rw [funext (deriv_oscillatoryMotion hk R)]
  have hcn := (((hasDerivAt_jacobiCn hk (t / √R)).comp t hu).const_mul (2 * k)).div_const √R
  refine hcn.congr_deriv ?_
  have hsin : Real.sin (oscillatoryMotion R k t) =
      2 * Real.sin (oscillatoryMotion R k t / 2) * Real.cos (oscillatoryMotion R k t / 2) := by
    rw [← Real.sin_two_mul, mul_div_cancel₀ _ two_ne_zero]
  rw [hsin, sin_half_oscillatoryMotion hk_abs, cos_half_oscillatoryMotion]
  have hR0 : √R ≠ 0 := (Real.sqrt_pos.2 hR).ne'
  field_simp [hR.ne', hR0]
  rw [Real.sq_sqrt hR.le]
  ring

/-- For `0 < R` and `k ^ 2 < 1`, `oscillatoryMotion R k` solves the pendulum equation
`φ''(t) = -sin φ(t) / R`. -/
theorem isPendulumSolution_oscillatoryMotion {R k : ℝ} (hR : 0 < R) (hk : k ^ 2 < 1) :
    IsPendulumSolution R (oscillatoryMotion R k) :=
  IsPendulumSolution.of_hasDerivAt (hasDerivAt_oscillatoryMotion hk R) fun t ↦ by
    simpa only [funext (deriv_oscillatoryMotion hk R)] using
      hasDerivAt_deriv_oscillatoryMotion hR hk t

/-- Uniqueness of the oscillatory motion: every solution `(φ, ψ)` of `φ' = ψ`,
`ψ' = -sin φ / R` with `φ(0) = 0` and `ψ(0) = 2 k / √R` equals `oscillatoryMotion R k`. -/
theorem eq_oscillatoryMotion_of_hasDerivAt {R k : ℝ} (hR : 0 < R) (hk : k ^ 2 < 1)
    {φ ψ : ℝ → ℝ} (hφ : ∀ t, HasDerivAt φ (ψ t) t)
    (hψ : ∀ t, HasDerivAt ψ (-Real.sin (φ t) / R) t)
    (hφ0 : φ 0 = 0) (hψ0 : ψ 0 = 2 * k / √R) :
    φ = oscillatoryMotion R k := by
  have hosc := isPendulumSolution_oscillatoryMotion hR hk
  exact eq_of_hasDerivAt_pendulum hφ hψ (fun t ↦ (hosc.differentiable t).hasDerivAt)
    hosc.hasDerivAt_deriv (hφ0.trans (oscillatoryMotion_zero R k).symm)
    (hψ0.trans (deriv_oscillatoryMotion_zero hk R).symm)

/-- Mechanical energy of `oscillatoryMotion (l / g) k`: `E = 2 m g l k²` (`0 < g`, `0 < l`,
`k ^ 2 < 1`). -/
theorem pendulumEnergy_oscillatoryMotion (m : ℝ) {g l k : ℝ} (hg : 0 < g) (hl : 0 < l)
    (hk : k ^ 2 < 1) (t : ℝ) :
    pendulumEnergy m g l (oscillatoryMotion (l / g) k) t = 2 * m * g * l * k ^ 2 := by
  have hR : 0 < l / g := div_pos hl hg
  rw [pendulumEnergy_eq_initial m g l (isPendulumSolution_oscillatoryMotion hR hk) t,
    pendulumEnergy_def, oscillatoryMotion_zero, deriv_oscillatoryMotion_zero hk,
    zero_div, Real.sin_zero]
  rw [div_pow, Real.sq_sqrt hR.le]
  field_simp [hl.ne', hg.ne']
  ring

/-- Energy characterization of oscillatory motions: every solution of `IsPendulumSolution (l / g) φ`
with `φ(0) = 0`, `φ'(0) > 0`, and `0 < E < 2 m g l` equals `oscillatoryMotion (l / g) k` with
modulus `k = √(E / (2 m g l)) ∈ (0, 1)`. -/
theorem eq_oscillatoryMotion_of_energy_mem_Ioo {m g l : ℝ} (hm : 0 < m) (hg : 0 < g) (hl : 0 < l)
    {φ : ℝ → ℝ} (hφ : IsPendulumSolution (l / g) φ) (hφ0 : φ 0 = 0) (hd0 : 0 < deriv φ 0)
    (hE0 : 0 < pendulumEnergy m g l φ 0) (hE2 : pendulumEnergy m g l φ 0 < 2 * m * g * l) :
    let k := √(pendulumEnergy m g l φ 0 / (2 * m * g * l))
    k ∈ Ioo 0 1 ∧ φ = oscillatoryMotion (l / g) k := by
  intro k
  have h2mgl : 0 < 2 * m * g * l := by positivity
  have hk0 : 0 < k := Real.sqrt_pos.2 (div_pos hE0 h2mgl)
  have hk1 : k < 1 := (Real.sqrt_lt' one_pos).2 (by simpa [one_pow] using (div_lt_one h2mgl).2 hE2)
  have hk_sq : k ^ 2 < 1 := by nlinarith
  have hR : 0 < l / g := div_pos hl hg
  refine ⟨⟨hk0, hk1⟩, ?_⟩
  refine hφ.eq_of_initial_eq (isPendulumSolution_oscillatoryMotion hR hk_sq)
    (hφ0.trans (oscillatoryMotion_zero (l / g) k).symm) ?_
  rw [deriv_oscillatoryMotion_zero hk_sq]
  have hE_eval : pendulumEnergy m g l φ 0 = m * l ^ 2 * deriv φ 0 ^ 2 / 2 := by
    rw [pendulumEnergy_def, hφ0, zero_div, Real.sin_zero]
    ring
  have hk_val : k = l * deriv φ 0 / (2 * √(g * l)) := by
    have hquot : pendulumEnergy m g l φ 0 / (2 * m * g * l) =
        (l * deriv φ 0 / (2 * √(g * l))) ^ 2 := by
      rw [hE_eval, div_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
      field_simp [hm.ne', hg.ne', hl.ne']
    rw [show k = √(pendulumEnergy m g l φ 0 / (2 * m * g * l)) from rfl, hquot,
      Real.sqrt_sq (by positivity)]
  rw [hk_val, Real.sqrt_div hl.le, Real.sqrt_mul hg.le l]
  have hsg : √g ≠ 0 := (Real.sqrt_pos.2 hg).ne'
  have hsl : √l ≠ 0 := (Real.sqrt_pos.2 hl).ne'
  field_simp [hsg, hsl]
  rw [Real.sq_sqrt hl.le]

/-- At a quarter period `T / 4 = K(k) √R`, the oscillatory motion reaches its maximum angle
`2 arcsin k` (`0 < R`, `k ^ 2 < 1`). -/
theorem oscillatoryMotion_quarter_period {R k : ℝ} (hR : 0 < R) (hk : k ^ 2 < 1) :
    oscillatoryMotion R k (oscillatoryPeriod R k / 4) = 2 * Real.arcsin k := by
  have hR0 : √R ≠ 0 := (Real.sqrt_pos.2 hR).ne'
  have harg : oscillatoryPeriod R k / 4 / √R = legendreK k := by
    rw [oscillatoryPeriod_def]
    field_simp [hR0]
  rw [oscillatoryMotion_def, harg, jacobiSn_legendreK hk, mul_one]

/-- At `-T / 4`, the oscillatory motion reaches `-2 arcsin k` (`0 < R`, `k ^ 2 < 1`). -/
theorem oscillatoryMotion_neg_quarter_period {R k : ℝ} (hR : 0 < R) (hk : k ^ 2 < 1) :
    oscillatoryMotion R k (-oscillatoryPeriod R k / 4) = -2 * Real.arcsin k := by
  rw [neg_div, oscillatoryMotion_neg, oscillatoryMotion_quarter_period hR hk]
  ring

/-- At the quarter period `T / 4`, the angular velocity of the oscillatory motion vanishes. -/
theorem deriv_oscillatoryMotion_quarter_period {R k : ℝ} (hR : 0 < R) (hk : k ^ 2 < 1) :
    deriv (oscillatoryMotion R k) (oscillatoryPeriod R k / 4) = 0 := by
  have hR0 : √R ≠ 0 := (Real.sqrt_pos.2 hR).ne'
  have harg : oscillatoryPeriod R k / 4 / √R = legendreK k := by
    rw [oscillatoryPeriod_def]
    field_simp [hR0]
  rw [deriv_oscillatoryMotion hk, harg, jacobiCn_legendreK hk, mul_zero, zero_div]

/-- For `0 ≤ k`, `|oscillatoryMotion R k t| ≤ 2 arcsin k` for all `t : ℝ`. -/
theorem abs_oscillatoryMotion_le {k : ℝ} (hk0 : 0 ≤ k) (R t : ℝ) :
    |oscillatoryMotion R k t| ≤ 2 * Real.arcsin k := by
  have habs : |k * jacobiSn k (t / √R)| ≤ k := by
    rw [abs_mul, abs_of_nonneg hk0, jacobiSn_def]
    exact mul_le_of_le_one_right hk0 (Real.abs_sin_le_one _)
  obtain ⟨h1, h2⟩ := abs_le.1 habs
  rw [oscillatoryMotion_def, abs_le]
  refine ⟨?_, ?_⟩
  · have hle := Real.monotone_arcsin h1
    rw [Real.arcsin_neg] at hle
    linarith
  · linarith [Real.monotone_arcsin h2]

/-- Algebraic elliptic integral inversion for the oscillatory substitution `x(t) = sn(t / √R, k)`
on `[-K(k) √R, K(k) √R]`: `∫₀^{sn(t / √R, k)} dx / √((1 - x²)(1 - k² x²)) = t / √R`. -/
theorem integral_inv_sqrt_jacobiSn_oscillatory {R k t : ℝ} (hk : k ^ 2 < 1)
    (ht : |t / √R| ≤ legendreK k) :
    (∫ x in (0 : ℝ)..jacobiSn k (t / √R), 1 / √((1 - x ^ 2) * (1 - k ^ 2 * x ^ 2))) =
      t / √R := by
  have ham : |jacobiAm k (t / √R)| ≤ Real.pi / 2 := by
    obtain ⟨h1, h2⟩ := abs_le.1 ht
    refine abs_le.2 ⟨?_, ?_⟩
    · have hle := (strictMono_jacobiAm k).monotone h1
      rwa [jacobiAm_neg, jacobiAm_legendreK hk] at hle
    · have hle := (strictMono_jacobiAm k).monotone h2
      rwa [jacobiAm_legendreK hk] at hle
  rw [jacobiSn_def, ← legendreF_eq_integral_inv_sqrt k ham, legendreF_jacobiAm hk]

/-- For `0 < R` and `k ^ 2 < 1`, the oscillatory period `4 K(k) √R` is strictly positive. -/
theorem oscillatoryPeriod_pos {R k : ℝ} (hR : 0 < R) (hk : k ^ 2 < 1) :
    0 < oscillatoryPeriod R k := by
  have hK := legendreK_pos hk
  rw [oscillatoryPeriod_def]
  positivity

/-- Integral characterization of the oscillatory period: for `0 < R`,
`T / (4 √R) = ∫₀¹ dx / √((1 - x²)(1 - k² x²))` if and only if `T = 4 K(k) √R`. -/
theorem oscillatoryPeriod_div_four_mul_sqrt_eq_integral_iff {R T : ℝ} (hR : 0 < R) (k : ℝ) :
    T / (4 * √R) = (∫ x in (0 : ℝ)..1, 1 / √((1 - x ^ 2) * (1 - k ^ 2 * x ^ 2))) ↔
      T = 4 * legendreK k * √R := by
  have h4R : 4 * √R ≠ 0 := mul_ne_zero four_ne_zero (Real.sqrt_pos.2 hR).ne'
  rw [← legendreK_eq_integral_inv_sqrt k, div_eq_iff h4R]
  constructor <;> intro h <;> linarith

/-- `oscillatoryMotion R k` is periodic with period `oscillatoryPeriod R k` (`0 < R`,
`k ^ 2 < 1`). -/
theorem oscillatoryMotion_periodic {R k : ℝ} (hR : 0 < R) (hk : k ^ 2 < 1) :
    Function.Periodic (oscillatoryMotion R k) (oscillatoryPeriod R k) := fun t ↦ by
  have hR0 : √R ≠ 0 := (Real.sqrt_pos.2 hR).ne'
  have hshift : (t + oscillatoryPeriod R k) / √R = t / √R + 4 * legendreK k := by
    rw [oscillatoryPeriod_def]
    field_simp [hR0]
  rw [oscillatoryMotion_def, oscillatoryMotion_def, hshift, jacobiSn_periodic hk]

/-- For `0 < R`, `k ≠ 0`, and `k ^ 2 < 1`, `oscillatoryPeriod R k = 4 K(k) √R` is the least
positive period of `oscillatoryMotion R k`. -/
theorem isLeast_oscillatoryPeriod {R k : ℝ} (hR : 0 < R) (hk0 : k ≠ 0) (hk : k ^ 2 < 1) :
    IsLeast {p | 0 < p ∧ Function.Periodic (oscillatoryMotion R k) p}
      (oscillatoryPeriod R k) := by
  have hRpos : 0 < √R := Real.sqrt_pos.2 hR
  have hk_abs : |k| ≤ 1 := ((sq_lt_one_iff_abs_lt_one k).1 hk).le
  refine ⟨⟨oscillatoryPeriod_pos hR hk, oscillatoryMotion_periodic hR hk⟩, fun p ⟨hp, hper⟩ ↦ ?_⟩
  have hsn : Function.Periodic (jacobiSn k) (p / √R) := fun u ↦ by
    have h := congr_arg (fun θ ↦ Real.sin (θ / 2)) (hper (u * √R))
    simp only [sin_half_oscillatoryMotion hk_abs] at h
    have harg1 : (u * √R + p) / √R = u + p / √R := by field_simp [hRpos.ne']
    have harg2 : u * √R / √R = u := by field_simp [hRpos.ne']
    rw [harg1, harg2] at h
    exact mul_left_cancel₀ hk0 h
  have h4K := (isLeast_jacobiSn_period hk).2 ⟨div_pos hp hRpos, hsn⟩
  rw [oscillatoryPeriod_def]
  exact (le_div_iff₀ hRpos).1 h4K

/-! ### 5. Complementary motion -/

private lemma abs_two_mul_arcsin_sub_pi_lt_pi {k : ℝ} (hk0 : 0 < k) (hk1 : k < 1) :
    |2 * Real.arcsin k - Real.pi| < Real.pi := by
  have ha0 : 0 < Real.arcsin k := Real.arcsin_pos.2 hk0
  have ha1 : Real.arcsin k < Real.pi / 2 := Real.arcsin_lt_pi_div_two.2 hk1
  exact abs_lt.2 ⟨by linarith, by linarith⟩

private lemma two_mul_arcsin_sub_pi_ne_zero {k : ℝ} (hk1 : k < 1) :
    2 * Real.arcsin k - Real.pi ≠ 0 := by
  have ha1 : Real.arcsin k < Real.pi / 2 := Real.arcsin_lt_pi_div_two.2 hk1
  linarith

private lemma sin_half_two_mul_arcsin_sub_pi (k : ℝ) :
    Real.sin ((2 * Real.arcsin k - Real.pi) / 2) = -√(1 - k ^ 2) := by
  have hsplit : (2 * Real.arcsin k - Real.pi) / 2 = Real.arcsin k - Real.pi / 2 := by ring
  rw [hsplit, Real.sin_sub_pi_div_two, Real.cos_arcsin]

/-- Complementary pendulum motion `ϕ(t)` solving `ϕ''(t) = -sin ϕ(t) / R` with initial angle
`ϕ(0) = 2 arcsin k - π = α - π` and initial angular velocity `ϕ'(0) = 0`. -/
def complementaryMotion (R k t : ℝ) : ℝ :=
  Real.pendulumAngle (1 / √R) (2 * Real.arcsin k - Real.pi) t

/-- Period `T' = 4 K'(k) √R = 4 K(√(1 - k²)) √R` of the complementary pendulum motion. -/
def complementaryPeriod (R k : ℝ) : ℝ :=
  4 * legendreK √(1 - k ^ 2) * √R

theorem complementaryMotion_def (R k t : ℝ) :
    complementaryMotion R k t = Real.pendulumAngle (1 / √R) (2 * Real.arcsin k - Real.pi) t :=
  rfl

theorem complementaryPeriod_def (R k : ℝ) :
    complementaryPeriod R k = 4 * legendreK √(1 - k ^ 2) * √R :=
  rfl

/-- Explicit Jacobi `sn` representation of the complementary motion in terms of the complementary
modulus `k' = √(1 - k²)` and `K' = K(k')`. -/
theorem complementaryMotion_eq_neg_two_mul_arcsin (R k t : ℝ) :
    complementaryMotion R k t =
      -2 * Real.arcsin (√(1 - k ^ 2) *
        jacobiSn √(1 - k ^ 2) (t / √R + legendreK √(1 - k ^ 2))) := by
  rw [complementaryMotion_def, Real.pendulumAngle_def, sin_half_two_mul_arcsin_sub_pi,
    jacobiSn_neg_modulus, legendreK_neg, one_div_mul_eq_div, neg_mul, Real.arcsin_neg]
  ring

/-- `complementaryPeriod R k` agrees with `Real.pendulumPeriod (1 / √R) (2 * arcsin k - π)`. -/
theorem complementaryPeriod_eq_pendulumPeriod (R k : ℝ) :
    complementaryPeriod R k = Real.pendulumPeriod (1 / √R) (2 * Real.arcsin k - Real.pi) := by
  rw [complementaryPeriod_def, Real.pendulumPeriod_def, sin_half_two_mul_arcsin_sub_pi,
    legendreK_neg, one_div, div_inv_eq_mul]

@[simp, grind =]
theorem complementaryMotion_zero {k : ℝ} (hk0 : 0 < k) (hk1 : k < 1) (R : ℝ) :
    complementaryMotion R k 0 = 2 * Real.arcsin k - Real.pi :=
  Real.pendulumAngle_zero (abs_two_mul_arcsin_sub_pi_lt_pi hk0 hk1) (1 / √R)

@[simp, grind =]
theorem deriv_complementaryMotion_zero {k : ℝ} (hk0 : 0 < k) (hk1 : k < 1) (R : ℝ) :
    deriv (complementaryMotion R k) 0 = 0 :=
  Real.deriv_pendulumAngle_zero (abs_two_mul_arcsin_sub_pi_lt_pi hk0 hk1) (1 / √R)

/-- For `0 < R` and `0 < k < 1`, `complementaryMotion R k` solves the pendulum equation
`ϕ''(t) = -sin ϕ(t) / R`. -/
theorem isPendulumSolution_complementaryMotion {R k : ℝ} (hR : 0 < R) (hk0 : 0 < k)
    (hk1 : k < 1) : IsPendulumSolution R (complementaryMotion R k) := by
  have hθ := abs_two_mul_arcsin_sub_pi_lt_pi hk0 hk1
  refine IsPendulumSolution.of_hasDerivAt
    (fun t ↦ Real.hasDerivAt_pendulumAngle hθ (1 / √R) t) fun t ↦ ?_
  have hd := Real.hasDerivAt_deriv_pendulumAngle hθ (1 / √R) t
  rw [Real.deriv_pendulumAngle hθ (1 / √R)] at hd
  refine hd.congr_deriv ?_
  rw [complementaryMotion_def, div_pow, one_pow, Real.sq_sqrt hR.le]
  ring

/-- Cauchy uniqueness of the complementary motion: every solution `(ϕ, ψ)` of `ϕ' = ψ`,
`ψ' = -sin ϕ / R` with `ϕ(0) = 2 arcsin k - π` and `ψ(0) = 0` equals `complementaryMotion R k`. -/
theorem eq_complementaryMotion_of_hasDerivAt {R k : ℝ} (hR : 0 < R) (hk0 : 0 < k) (hk1 : k < 1)
    {ϕ ψ : ℝ → ℝ} (hϕ : ∀ t, HasDerivAt ϕ (ψ t) t)
    (hψ : ∀ t, HasDerivAt ψ (-Real.sin (ϕ t) / R) t)
    (hϕ0 : ϕ 0 = 2 * Real.arcsin k - Real.pi) (hψ0 : ψ 0 = 0) :
    ϕ = complementaryMotion R k := by
  have hc := isPendulumSolution_complementaryMotion hR hk0 hk1
  exact eq_of_hasDerivAt_pendulum hϕ hψ (fun t ↦ (hc.differentiable t).hasDerivAt)
    hc.hasDerivAt_deriv (hϕ0.trans (complementaryMotion_zero hk0 hk1 R).symm)
    (hψ0.trans (deriv_complementaryMotion_zero hk0 hk1 R).symm)

/-- At `t = 0`, `sin²(ϕ(0) / 2) = cos²(α / 2)` where `α = 2 arcsin k` (`0 < k < 1`). -/
theorem sin_half_complementaryMotion_zero_sq_eq_cos_sq {k : ℝ} (hk0 : 0 < k) (hk1 : k < 1)
    (R : ℝ) :
    Real.sin (complementaryMotion R k 0 / 2) ^ 2 = Real.cos ((2 * Real.arcsin k) / 2) ^ 2 := by
  rw [complementaryMotion_zero hk0 hk1]
  have hsplit : (2 * Real.arcsin k - Real.pi) / 2 =
      (2 * Real.arcsin k) / 2 - Real.pi / 2 := by ring
  rw [hsplit, Real.sin_sub_pi_div_two, neg_sq]

/-- At `t = 0`, `sin²(ϕ(0) / 2) = 1 - k²` (`0 < k < 1`), matching the squared complementary
modulus `k'²`. -/
theorem sin_half_complementaryMotion_zero_sq {k : ℝ} (hk0 : 0 < k) (hk1 : k < 1) (R : ℝ) :
    Real.sin (complementaryMotion R k 0 / 2) ^ 2 = 1 - k ^ 2 := by
  rw [sin_half_complementaryMotion_zero_sq_eq_cos_sq hk0 hk1,
    mul_div_cancel_left₀ _ two_ne_zero, Real.cos_arcsin, Real.sq_sqrt (by nlinarith)]

/-- For `0 < R` and `0 < k < 1`, `complementaryPeriod R k = 4 K'(k) √R` is strictly positive. -/
theorem complementaryPeriod_pos {R k : ℝ} (hR : 0 < R) (hk0 : 0 < k) (hk1 : k < 1) :
    0 < complementaryPeriod R k := by
  rw [complementaryPeriod_eq_pendulumPeriod]
  exact Real.pendulumPeriod_pos (by positivity) (abs_two_mul_arcsin_sub_pi_lt_pi hk0 hk1)

/-- `complementaryMotion R k` is periodic with period `complementaryPeriod R k` (`0 < R`,
`0 < k < 1`). -/
theorem complementaryMotion_periodic {R k : ℝ} (hR : 0 < R) (hk0 : 0 < k) (hk1 : k < 1) :
    Function.Periodic (complementaryMotion R k) (complementaryPeriod R k) := by
  rw [complementaryPeriod_eq_pendulumPeriod]
  exact Real.pendulumAngle_periodic (one_div_ne_zero (Real.sqrt_pos.2 hR).ne')
    (abs_two_mul_arcsin_sub_pi_lt_pi hk0 hk1)

/-- For `0 < R` and `0 < k < 1`, `complementaryPeriod R k = 4 K'(k) √R` is the least positive
period of `complementaryMotion R k`. -/
theorem isLeast_complementaryPeriod {R k : ℝ} (hR : 0 < R) (hk0 : 0 < k) (hk1 : k < 1) :
    IsLeast {p | 0 < p ∧ Function.Periodic (complementaryMotion R k) p}
      (complementaryPeriod R k) := by
  rw [complementaryPeriod_eq_pendulumPeriod]
  exact Real.isLeast_pendulumPeriod (by positivity)
    (abs_two_mul_arcsin_sub_pi_lt_pi hk0 hk1) (two_mul_arcsin_sub_pi_ne_zero hk1)

/-! ### 6. Circulatory motions -/

/-- Circulatory (whirling) pendulum motion `φ(t) = 2 am(t / (k √R), k)` starting at `φ(0) = 0`
with supercritical angular velocity `φ'(0) = 2 / (k √R) > 2 / √R` when `0 < k < 1` and `0 < R`. -/
def circulatoryMotion (R k t : ℝ) : ℝ :=
  2 * jacobiAm k (t / (k * √R))

/-- Period `T = 2 k K(k) √R` of a full `2π` revolution of the circulatory pendulum motion. -/
def circulatoryPeriod (R k : ℝ) : ℝ :=
  2 * k * legendreK k * √R

theorem circulatoryMotion_def (R k t : ℝ) :
    circulatoryMotion R k t = 2 * jacobiAm k (t / (k * √R)) :=
  rfl

theorem circulatoryPeriod_def (R k : ℝ) :
    circulatoryPeriod R k = 2 * k * legendreK k * √R :=
  rfl

@[simp, grind =]
theorem circulatoryMotion_zero (R k : ℝ) : circulatoryMotion R k 0 = 0 := by
  simp [circulatoryMotion_def]

@[simp, grind =]
theorem circulatoryMotion_neg (R k t : ℝ) :
    circulatoryMotion R k (-t) = -circulatoryMotion R k t := by
  simp [circulatoryMotion_def, neg_div]

/-- For `0 < R` and `0 < k`, `circulatoryMotion R k` is strictly increasing on `ℝ`. -/
theorem strictMono_circulatoryMotion {R k : ℝ} (hR : 0 < R) (hk0 : 0 < k) :
    StrictMono (circulatoryMotion R k) := fun t₁ t₂ ht ↦ by
  rw [circulatoryMotion_def, circulatoryMotion_def]
  have hdiv : t₁ / (k * √R) < t₂ / (k * √R) :=
    div_lt_div_of_pos_right ht (mul_pos hk0 (Real.sqrt_pos.2 hR))
  linarith [strictMono_jacobiAm k hdiv]

/-- Equivalence `E > 2 m g l ↔ φ'(0)² / 4 > 1 / R` (`R = l / g`) for a trajectory starting at
`φ(0) = 0` (`0 < m`, `0 < l`). -/
theorem circulatory_energy_gt_iff {m l : ℝ} (hm : 0 < m) (g : ℝ) (hl : 0 < l)
    {φ : ℝ → ℝ} (hφ0 : φ 0 = 0) :
    2 * m * g * l < pendulumEnergy m g l φ 0 ↔ 1 / (l / g) < deriv φ 0 ^ 2 / 4 := by
  rw [pendulumEnergy_def, hφ0, zero_div, Real.sin_zero, one_div_div]
  have hml2 : 0 < 2 * m * l ^ 2 := by positivity
  constructor <;> intro h
  · rw [div_lt_div_iff₀ hl four_pos]
    nlinarith
  · rw [div_lt_div_iff₀ hl four_pos] at h
    nlinarith

/-- For `0 < R` and `0 < v`, the supercritical velocity condition `1 / R < v² / 4` is equivalent
to `2 / (√R v) ∈ (0, 1)`. -/
theorem circulatory_modulus_mem_Ioo_iff {R v : ℝ} (hR : 0 < R) (hv : 0 < v) :
    1 / R < v ^ 2 / 4 ↔ 2 / (√R * v) ∈ Ioo 0 1 := by
  have hRv : 0 < √R * v := mul_pos (Real.sqrt_pos.2 hR) hv
  rw [mem_Ioo]
  refine ⟨fun h ↦ ⟨div_pos two_pos hRv, ?_⟩, fun ⟨_, h1⟩ ↦ ?_⟩
  · rw [div_lt_one hRv]
    have hsq : 4 < (√R * v) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hR.le]
      rw [div_lt_div_iff₀ hR four_pos] at h
      linarith
    nlinarith
  · rw [div_lt_one hRv] at h1
    rw [div_lt_div_iff₀ hR four_pos]
    have hsq : 4 < (√R * v) ^ 2 := by nlinarith
    rw [mul_pow, Real.sq_sqrt hR.le] at hsq
    linarith

/-- Half-angle sine formula `sin (φ(t) / 2) = sn(t / (k √R), k)` for circulatory motion. -/
theorem sin_half_circulatoryMotion (R k t : ℝ) :
    Real.sin (circulatoryMotion R k t / 2) = jacobiSn k (t / (k * √R)) := by
  rw [circulatoryMotion_def, mul_div_cancel_left₀ _ two_ne_zero, jacobiSn_def]

/-- Half-angle cosine formula `cos (φ(t) / 2) = cn(t / (k √R), k)` for circulatory motion. -/
theorem cos_half_circulatoryMotion (R k t : ℝ) :
    Real.cos (circulatoryMotion R k t / 2) = jacobiCn k (t / (k * √R)) := by
  rw [circulatoryMotion_def, mul_div_cancel_left₀ _ two_ne_zero, jacobiCn_def]

/-- Algebraic elliptic integral inversion for the circulatory substitution `x(t) = sin(φ(t) / 2)`
on `|t / (k √R)| ≤ K(k)`. -/
theorem integral_inv_sqrt_sin_half_circulatoryMotion {R k t : ℝ} (hk : k ^ 2 < 1)
    (ht : |t / (k * √R)| ≤ legendreK k) :
    (∫ x in (0 : ℝ)..Real.sin (circulatoryMotion R k t / 2),
      1 / √((1 - x ^ 2) * (1 - k ^ 2 * x ^ 2))) = t / (k * √R) := by
  have ham : |jacobiAm k (t / (k * √R))| ≤ Real.pi / 2 := by
    obtain ⟨h1, h2⟩ := abs_le.1 ht
    refine abs_le.2 ⟨?_, ?_⟩
    · have hle := (strictMono_jacobiAm k).monotone h1
      rwa [jacobiAm_neg, jacobiAm_legendreK hk] at hle
    · have hle := (strictMono_jacobiAm k).monotone h2
      rwa [jacobiAm_legendreK hk] at hle
  rw [sin_half_circulatoryMotion, jacobiSn_def, ← legendreF_eq_integral_inv_sqrt k ham,
    legendreF_jacobiAm hk]

/-- First derivative of `circulatoryMotion R k` for `k ^ 2 < 1`:
`φ'(t) = 2 dn(t / (k √R), k) / (k √R)`. -/
theorem hasDerivAt_circulatoryMotion {k : ℝ} (hk : k ^ 2 < 1) (R t : ℝ) :
    HasDerivAt (circulatoryMotion R k) (2 * jacobiDn k (t / (k * √R)) / (k * √R)) t := by
  have hu : HasDerivAt (fun s ↦ s / (k * √R)) (1 / (k * √R)) t := by
    simpa [div_eq_mul_inv] using (hasDerivAt_id t).div_const (k * √R)
  have ham := ((hasDerivAt_jacobiAm hk (t / (k * √R))).comp t hu).const_mul 2
  refine (ham.congr_of_eventuallyEq (.of_forall (circulatoryMotion_def R k))).congr_deriv ?_
  ring

theorem deriv_circulatoryMotion {k : ℝ} (hk : k ^ 2 < 1) (R t : ℝ) :
    deriv (circulatoryMotion R k) t = 2 * jacobiDn k (t / (k * √R)) / (k * √R) :=
  (hasDerivAt_circulatoryMotion hk R t).deriv

@[simp, grind =]
theorem deriv_circulatoryMotion_zero {k : ℝ} (hk : k ^ 2 < 1) (R : ℝ) :
    deriv (circulatoryMotion R k) 0 = 2 / (k * √R) := by
  simp [deriv_circulatoryMotion hk]

/-- For `0 < R` and `0 < k < 1`, the angular velocity of `circulatoryMotion R k` is strictly
positive for all `t : ℝ`. -/
theorem deriv_circulatoryMotion_pos {R k : ℝ} (hR : 0 < R) (hk0 : 0 < k) (hk1 : k < 1) (t : ℝ) :
    0 < deriv (circulatoryMotion R k) t := by
  have hk : k ^ 2 < 1 := by nlinarith
  have hdn : 0 < jacobiDn k (t / (k * √R)) := jacobiDn_pos hk _
  rw [deriv_circulatoryMotion hk]
  positivity

/-- For `0 < R` and `0 < k < 1`, the initial angular velocity `2 / (k √R)` of
`circulatoryMotion R k` strictly exceeds the separatrix velocity `2 / √R`. -/
theorem two_div_sqrt_lt_deriv_circulatoryMotion_zero {R k : ℝ} (hR : 0 < R) (hk0 : 0 < k)
    (hk1 : k < 1) : 2 / √R < deriv (circulatoryMotion R k) 0 := by
  have hk : k ^ 2 < 1 := by nlinarith
  have hRpos : 0 < √R := Real.sqrt_pos.2 hR
  rw [deriv_circulatoryMotion_zero hk, div_lt_div_iff_of_pos_left two_pos hRpos (mul_pos hk0 hRpos)]
  nlinarith

/-- Second derivative of `circulatoryMotion R k` for `0 < R`, `k ≠ 0`, and `k ^ 2 < 1`. -/
theorem hasDerivAt_deriv_circulatoryMotion {R k : ℝ} (hR : 0 < R) (hk0 : k ≠ 0) (hk : k ^ 2 < 1)
    (t : ℝ) :
    HasDerivAt (deriv (circulatoryMotion R k)) (-Real.sin (circulatoryMotion R k t) / R) t := by
  have hu : HasDerivAt (fun s ↦ s / (k * √R)) (1 / (k * √R)) t := by
    simpa [div_eq_mul_inv] using (hasDerivAt_id t).div_const (k * √R)
  rw [funext (deriv_circulatoryMotion hk R)]
  have hdn :=
    (((hasDerivAt_jacobiDn hk (t / (k * √R))).comp t hu).const_mul 2).div_const (k * √R)
  refine hdn.congr_deriv ?_
  have hsin : Real.sin (circulatoryMotion R k t) =
      2 * jacobiSn k (t / (k * √R)) * jacobiCn k (t / (k * √R)) := by
    rw [circulatoryMotion_def, Real.sin_two_mul, jacobiSn_def, jacobiCn_def]
  rw [hsin]
  have hR0 : √R ≠ 0 := (Real.sqrt_pos.2 hR).ne'
  field_simp [hR.ne', hR0, hk0]
  rw [Real.sq_sqrt hR.le]
  ring

/-- For `0 < R`, `k ≠ 0`, and `k ^ 2 < 1`, `circulatoryMotion R k` solves the pendulum equation
`φ''(t) = -sin φ(t) / R`. -/
theorem isPendulumSolution_circulatoryMotion {R k : ℝ} (hR : 0 < R) (hk0 : k ≠ 0)
    (hk : k ^ 2 < 1) : IsPendulumSolution R (circulatoryMotion R k) :=
  IsPendulumSolution.of_hasDerivAt (hasDerivAt_circulatoryMotion hk R) fun t ↦ by
    simpa only [funext (deriv_circulatoryMotion hk R)] using
      hasDerivAt_deriv_circulatoryMotion hR hk0 hk t

/-- Cauchy uniqueness of the circulatory motion: every solution `(φ, ψ)` of `φ' = ψ`,
`ψ' = -sin φ / R` with `φ(0) = 0` and `ψ(0) = 2 / (k √R)` equals `circulatoryMotion R k`. -/
theorem eq_circulatoryMotion_of_hasDerivAt {R k : ℝ} (hR : 0 < R) (hk0 : k ≠ 0) (hk : k ^ 2 < 1)
    {φ ψ : ℝ → ℝ} (hφ : ∀ t, HasDerivAt φ (ψ t) t)
    (hψ : ∀ t, HasDerivAt ψ (-Real.sin (φ t) / R) t)
    (hφ0 : φ 0 = 0) (hψ0 : ψ 0 = 2 / (k * √R)) :
    φ = circulatoryMotion R k := by
  have hcirc := isPendulumSolution_circulatoryMotion hR hk0 hk
  exact eq_of_hasDerivAt_pendulum hφ hψ (fun t ↦ (hcirc.differentiable t).hasDerivAt)
    hcirc.hasDerivAt_deriv (hφ0.trans (circulatoryMotion_zero R k).symm)
    (hψ0.trans (deriv_circulatoryMotion_zero hk R).symm)

/-- Mechanical energy of `circulatoryMotion (l / g) k`: `E = 2 m g l / k²` (`0 < g`, `0 < l`,
`k ≠ 0`, `k ^ 2 < 1`). -/
theorem pendulumEnergy_circulatoryMotion (m : ℝ) {g l k : ℝ} (hg : 0 < g) (hl : 0 < l)
    (hk0 : k ≠ 0) (hk : k ^ 2 < 1) (t : ℝ) :
    pendulumEnergy m g l (circulatoryMotion (l / g) k) t = 2 * m * g * l / k ^ 2 := by
  have hR : 0 < l / g := div_pos hl hg
  rw [pendulumEnergy_eq_initial m g l (isPendulumSolution_circulatoryMotion hR hk0 hk) t,
    pendulumEnergy_def, circulatoryMotion_zero, deriv_circulatoryMotion_zero hk,
    zero_div, Real.sin_zero]
  rw [div_pow, mul_pow, Real.sq_sqrt hR.le]
  field_simp [hl.ne', hg.ne', hk0]
  ring

/-- Energy characterization of circulatory motions: every solution of `IsPendulumSolution (l / g) φ`
with `φ(0) = 0`, `φ'(0) > 0`, and `E > 2 m g l` equals `circulatoryMotion (l / g) k` with modulus
`k = 2 / (√(l / g) φ'(0)) ∈ (0, 1)`. -/
theorem eq_circulatoryMotion_of_two_mul_lt_energy {m g l : ℝ} (hm : 0 < m) (hg : 0 < g)
    (hl : 0 < l) {φ : ℝ → ℝ} (hφ : IsPendulumSolution (l / g) φ) (hφ0 : φ 0 = 0)
    (hd0 : 0 < deriv φ 0) (hE : 2 * m * g * l < pendulumEnergy m g l φ 0) :
    let k := 2 / (√(l / g) * deriv φ 0)
    k ∈ Ioo 0 1 ∧ φ = circulatoryMotion (l / g) k := by
  intro k
  have hR : 0 < l / g := div_pos hl hg
  have hRpos : 0 < √(l / g) := Real.sqrt_pos.2 hR
  have hv := (circulatory_energy_gt_iff hm g hl hφ0).1 hE
  have hk_mem : k ∈ Ioo 0 1 := (circulatory_modulus_mem_Ioo_iff hR hd0).1 hv
  have hk_sq : k ^ 2 < 1 := by nlinarith [hk_mem.1, hk_mem.2]
  refine ⟨hk_mem, ?_⟩
  refine hφ.eq_of_initial_eq (isPendulumSolution_circulatoryMotion hR hk_mem.1.ne' hk_sq)
    (hφ0.trans (circulatoryMotion_zero (l / g) k).symm) ?_
  rw [deriv_circulatoryMotion_zero hk_sq, show k = 2 / (√(l / g) * deriv φ 0) from rfl]
  field_simp [hRpos.ne', hd0.ne']

/-- Unwrapped integer-period quasi-periodicity of `circulatoryMotion R k`: shifting time by
`n * circulatoryPeriod R k` advances the angle by `2 π n`. -/
theorem circulatoryMotion_add_int_mul_period {R k : ℝ} (hR : 0 < R) (hk0 : k ≠ 0)
    (hk : k ^ 2 < 1) (t : ℝ) (n : ℤ) :
    circulatoryMotion R k (t + n * circulatoryPeriod R k) =
      circulatoryMotion R k t + n * (2 * Real.pi) := by
  have hR0 : √R ≠ 0 := (Real.sqrt_pos.2 hR).ne'
  have hshift : (t + n * circulatoryPeriod R k) / (k * √R) =
      t / (k * √R) + 2 * n * legendreK k := by
    rw [circulatoryPeriod_def]
    field_simp [hk0, hR0]
  rw [circulatoryMotion_def, circulatoryMotion_def, hshift,
    jacobiAm_add_two_mul_int_mul_legendreK hk]
  ring

/-- Shifting time by one circulatory period `T = 2 k K(k) √R` advances `circulatoryMotion R k`
by `2 π`. -/
theorem circulatoryMotion_add_period {R k : ℝ} (hR : 0 < R) (hk0 : k ≠ 0) (hk : k ^ 2 < 1)
    (t : ℝ) :
    circulatoryMotion R k (t + circulatoryPeriod R k) =
      circulatoryMotion R k t + 2 * Real.pi := by
  simpa using circulatoryMotion_add_int_mul_period hR hk0 hk t 1

/-- At half a circulatory period `T / 2 = k K(k) √R`, the circulatory motion reaches angle `π`. -/
theorem circulatoryMotion_half_period {R k : ℝ} (hR : 0 < R) (hk0 : k ≠ 0) (hk : k ^ 2 < 1) :
    circulatoryMotion R k (circulatoryPeriod R k / 2) = Real.pi := by
  have hR0 : √R ≠ 0 := (Real.sqrt_pos.2 hR).ne'
  have harg : circulatoryPeriod R k / 2 / (k * √R) = legendreK k := by
    rw [circulatoryPeriod_def]
    field_simp [hk0, hR0]
  rw [circulatoryMotion_def, harg, jacobiAm_legendreK hk]
  ring

/-- For `0 < R` and `0 < k < 1`, `circulatoryPeriod R k = 2 k K(k) √R` is strictly positive. -/
theorem circulatoryPeriod_pos {R k : ℝ} (hR : 0 < R) (hk0 : 0 < k) (hk1 : k < 1) :
    0 < circulatoryPeriod R k := by
  have hk : k ^ 2 < 1 := by nlinarith
  have hK := legendreK_pos hk
  rw [circulatoryPeriod_def]
  positivity

/-- Modulo `2π` (in `Real.Angle`), `circulatoryMotion R k` is periodic with period
`circulatoryPeriod R k = 2 k K(k) √R`. -/
theorem circulatoryMotion_angle_periodic {R k : ℝ} (hR : 0 < R) (hk0 : k ≠ 0) (hk : k ^ 2 < 1) :
    Function.Periodic (fun t ↦ (circulatoryMotion R k t : Real.Angle))
      (circulatoryPeriod R k) := fun t ↦ by
  dsimp only
  rw [circulatoryMotion_add_period hR hk0 hk, Real.Angle.coe_add, Real.Angle.coe_two_pi, add_zero]

/-- The circular position `(sin φ(t), cos φ(t))` of `circulatoryMotion R k` is periodic with
period `circulatoryPeriod R k`. -/
theorem sin_cos_circulatoryMotion_periodic {R k : ℝ} (hR : 0 < R) (hk0 : k ≠ 0)
    (hk : k ^ 2 < 1) :
    Function.Periodic
      (fun t ↦ (Real.sin (circulatoryMotion R k t), Real.cos (circulatoryMotion R k t)))
      (circulatoryPeriod R k) := fun t ↦ by
  dsimp only
  rw [circulatoryMotion_add_period hR hk0 hk, Real.sin_add_two_pi, Real.cos_add_two_pi]

/-- For `0 < R` and `0 < k < 1`, `circulatoryPeriod R k = 2 k K(k) √R` is the least positive
period of `circulatoryMotion R k` modulo `2π` (`Real.Angle`). -/
theorem isLeast_circulatoryPeriod {R k : ℝ} (hR : 0 < R) (hk0 : 0 < k) (hk1 : k < 1) :
    IsLeast {p | 0 < p ∧ Function.Periodic (fun t ↦ (circulatoryMotion R k t : Real.Angle)) p}
      (circulatoryPeriod R k) := by
  have hk : k ^ 2 < 1 := by nlinarith
  have hkR : 0 < k * √R := mul_pos hk0 (Real.sqrt_pos.2 hR)
  refine ⟨⟨circulatoryPeriod_pos hR hk0 hk1, circulatoryMotion_angle_periodic hR hk0.ne' hk⟩,
    fun p ⟨hp, hper⟩ ↦ ?_⟩
  have hp0 : (circulatoryMotion R k p : Real.Angle) = (0 : ℝ) := by
    have h0 := hper 0
    simpa [circulatoryMotion_zero] using h0
  obtain ⟨n, hn⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 hp0
  rw [sub_zero, circulatoryMotion_def] at hn
  have ham : jacobiAm k (p / (k * √R)) = n * Real.pi := by linarith
  have ham_pos : 0 < jacobiAm k (p / (k * √R)) := by
    simpa using strictMono_jacobiAm k (div_pos hp hkR)
  have hn_pos : (0 : ℝ) < n := by
    rw [ham] at ham_pos
    exact pos_of_mul_pos_left ham_pos Real.pi_pos.le
  have hn1 : (1 : ℝ) ≤ n := by
    have hz : (0 : ℤ) < n := Int.cast_pos.1 hn_pos
    exact_mod_cast (by omega : (1 : ℤ) ≤ n)
  have hpi_le : Real.pi ≤ jacobiAm k (p / (k * √R)) := by
    rw [ham]
    nlinarith [Real.pi_pos]
  have hF := (strictMono_legendreF hk).monotone hpi_le
  have hFpi : legendreF Real.pi k = 2 * legendreK k := by
    simpa using legendreF_int_mul_pi hk 1
  rw [hFpi, legendreF_jacobiAm hk, le_div_iff₀ hkR] at hF
  rw [circulatoryPeriod_def]
  linarith

/-! ### 7. Concrete non-degenerate witnesses -/

/-- Non-degenerate separatrix witness (`m = 1`, `g = 1`, `l = 1`, `R = 1`). -/
theorem benchmark_separatrix_unit :
    IsPendulumSolution 1 (separatrixPos 1) ∧
      IsPendulumSolution 1 (separatrixNeg 1) ∧
      ∀ t, pendulumEnergy 1 1 1 (separatrixPos 1) t = 2 := by
  refine ⟨isPendulumSolution_separatrixPos one_pos, isPendulumSolution_separatrixNeg one_pos, ?_⟩
  intro t
  simpa using pendulumEnergy_separatrixPos 1 one_pos one_pos t

/-- Non-degenerate oscillatory witness (`m = 1`, `g = 1`, `l = 1`, `R = 1`, `k = 3 / 5`). -/
theorem benchmark_oscillatory_three_fifths :
    IsPendulumSolution 1 (oscillatoryMotion 1 (3 / 5)) ∧
      (∀ t, pendulumEnergy 1 1 1 (oscillatoryMotion 1 (3 / 5)) t ∈ Ioo 0 2) ∧
      IsLeast {p | 0 < p ∧ Function.Periodic (oscillatoryMotion 1 (3 / 5)) p}
        (oscillatoryPeriod 1 (3 / 5)) := by
  have hk : (3 / 5 : ℝ) ^ 2 < 1 := by norm_num
  refine ⟨isPendulumSolution_oscillatoryMotion one_pos hk, fun t ↦ ?_,
    isLeast_oscillatoryPeriod one_pos (by norm_num) hk⟩
  have hE := pendulumEnergy_oscillatoryMotion 1 one_pos one_pos hk t
  simp only [div_one] at hE
  rw [hE, mem_Ioo]
  norm_num

/-- Non-degenerate complementary motion witness (`R = 1`, `k = 3 / 5`). -/
theorem benchmark_complementary_three_fifths :
    IsPendulumSolution 1 (complementaryMotion 1 (3 / 5)) ∧
      Real.sin (complementaryMotion 1 (3 / 5) 0 / 2) ^ 2 = 16 / 25 ∧
      IsLeast {p | 0 < p ∧ Function.Periodic (complementaryMotion 1 (3 / 5)) p}
        (complementaryPeriod 1 (3 / 5)) := by
  refine ⟨isPendulumSolution_complementaryMotion one_pos (by norm_num) (by norm_num), ?_,
    isLeast_complementaryPeriod one_pos (by norm_num) (by norm_num)⟩
  rw [sin_half_complementaryMotion_zero_sq (by norm_num) (by norm_num)]
  norm_num

/-- Non-degenerate circulatory motion witness (`m = 1`, `g = 1`, `l = 1`, `R = 1`, `k = 3 / 5`). -/
theorem benchmark_circulatory_three_fifths :
    IsPendulumSolution 1 (circulatoryMotion 1 (3 / 5)) ∧
      (∀ t, 2 < pendulumEnergy 1 1 1 (circulatoryMotion 1 (3 / 5)) t) ∧
      IsLeast
        {p | 0 < p ∧ Function.Periodic (fun t ↦ (circulatoryMotion 1 (3 / 5) t : Real.Angle)) p}
        (circulatoryPeriod 1 (3 / 5)) := by
  have hk : (3 / 5 : ℝ) ^ 2 < 1 := by norm_num
  refine ⟨isPendulumSolution_circulatoryMotion one_pos (by norm_num) hk, fun t ↦ ?_,
    isLeast_circulatoryPeriod one_pos (by norm_num) (by norm_num)⟩
  have hE := pendulumEnergy_circulatoryMotion 1 one_pos one_pos (k := 3 / 5) (by norm_num) hk t
  simp only [div_one] at hE
  rw [hE]
  norm_num

end Pendulum

end Papers.arxiv_2305_06717
