module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rahul Barthwal, T. Raja Sekhar, "On a
   degenerate boundary value problem to relativistic magnetohydrodynamics with a general
   pressure law", arXiv:2306.13974, https://arxiv.org/abs/2306.13974. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Calculus.PlanarPartial
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Basic.Real.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2306_13974.BernoulliBranch
public import Papers.arxiv_2306_13974.CharacteristicFrame
public import Papers.arxiv_2306_13974.RelativisticMHD

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Characteristic Decompositions for Steady Supersonic Relativistic MHD

First-order characteristic system in `(θ, ϖ)`, Riemann-like auxiliary potential `I(ϖ)`, and
second-order characteristic decompositions for `W = ∂̄_+ I` and `Z = ∂̄_- I` for 2D steady
supersonic relativistic magnetohydrodynamics (RMHD), following Barthwal and Raja Sekhar
(`arXiv:2306.13974v1`). Re-exports `CharacteristicFrame` and `BernoulliBranch`.

## Main declarations

* `vel_eq_mach_polar`, `dirDeriv_vel_eq_224`, `charCoeff`, `IsCharSystemSol`,
  `charSystem_of_quasilinear`, `charPotentialI`, `charVarW`, `charVarZ`,
  `hasDerivAt_charPotentialI`, `contDiffOn_charPotentialI`, `dirDeriv_varpi_eq_mul_dirDeriv_I`,
  `charSystem_iff_I_eqs`, `charDecomp_W_eq_230`, `charDecomp_Z_eq_230`, `charDecomp_W_eq_231`,
  `charDecomp_Z_eq_231`, `isCharSystemSol_uniform_witness`.

## Source correspondence

* `main.tex` (`arXiv:2306.13974v1`):
  * Section 2.1 (`\eqref{eq: 2.24}`–`\eqref{eq: 2.31}`, lines 363–434): `vel_eq_mach_polar`,
    `dirDeriv_vel_eq_224`, `charCoeff`, `IsCharSystemSol`, `charSystem_of_quasilinear`,
    `charPotentialI`, `charVarW`, `charVarZ`, `hasDerivAt_charPotentialI`,
    `contDiffOn_charPotentialI`, `dirDeriv_varpi_eq_mul_dirDeriv_I`, `charSystem_iff_I_eqs`,
    `charDecomp_W_eq_230`, `charDecomp_Z_eq_230`, `charDecomp_W_eq_231`, `charDecomp_Z_eq_231`.

## Formalization Notes

None for the characteristic reductions formalized in this module (the upstream continuity-equation
discrepancy between `w` and `c_f` for `κ₀ ≠ 0` is documented in `RelativisticMHD`).
-/

public section

noncomputable section

namespace Papers.arxiv_2306_13974

open Set
open scoped Interval

/-! ### 1. First-Order Characteristic System -/

/-- Polar-Mach velocity representation along a Bernoulli branch with `sin ω = ϖ(ρ)`. -/
theorem vel_eq_mach_polar (eos : EquationOfState) {C ρ θ ω : ℝ}
    (hρ : ρ ∈ Set.Ioo 0 eos.ρMax) (hC : totalEnthalpy eos ρ < C * baryonDensity eos ρ)
    (hω : Real.sin ω = bernoulliVarpi eos C ρ) :
    bernoulliSpeed eos C ρ * Real.cos θ =
      magnetoAcousticSpeed eos ρ * lorentzFactor (magnetoAcousticSpeed eos ρ) /
        lorentzFactor (bernoulliSpeed eos C ρ) * (Real.cos θ / Real.sin ω) ∧
    bernoulliSpeed eos C ρ * Real.sin θ =
      magnetoAcousticSpeed eos ρ * lorentzFactor (magnetoAcousticSpeed eos ρ) /
        lorentzFactor (bernoulliSpeed eos C ρ) * (Real.sin θ / Real.sin ω) := by
  have hq := bernoulliSpeed_mem_Ioo eos hρ hC
  have hγq : lorentzFactor (bernoulliSpeed eos C ρ) ≠ 0 :=
    ne_of_gt (lorentzFactor_pos (by nlinarith [hq.1, hq.2]))
  have hsin : Real.sin ω ≠ 0 := hω ▸ ne_of_gt (bernoulliVarpi_pos eos hρ hC)
  have hq_eq : bernoulliSpeed eos C ρ = magnetoAcousticSpeed eos ρ *
      lorentzFactor (magnetoAcousticSpeed eos ρ) /
        (lorentzFactor (bernoulliSpeed eos C ρ) * Real.sin ω) := by
    rw [hω, bernoulliVarpi_def, bernoulliMach_def, properMach_def, inv_div]
    field_simp [ne_of_gt hq.1, ne_of_gt (magnetoAcousticSpeed_pos eos hρ), hγq,
      ne_of_gt (lorentzFactor_pos (magnetoAcousticSpeed_sq_lt_one eos hρ))]
  exact ⟨by (conv_lhs => rw [hq_eq]); field_simp [hγq, hsin],
    by (conv_lhs => rw [hq_eq]); field_simp [hγq, hsin]⟩

/-- Directional-derivative decomposition of `u = q(ρ) cos θ` and `v = q(ρ) sin θ` along a
Bernoulli branch with `sin ω = ϖ(ρ)`. -/
theorem dirDeriv_vel_eq_224 {eos : EquationOfState} {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω)
    {C : ℝ} {ρ θ ω φ : ℝ × ℝ → ℝ}
    (hρ_cd : ContDiffOn ℝ 1 ρ Ω) (hθ_cd : ContDiffOn ℝ 1 θ Ω) (hω_cd : ContDiffOn ℝ 1 ω Ω)
    (hρ_mem : ∀ q ∈ Ω, ρ q ∈ Set.Ioo 0 eos.ρMax)
    (hC_mem : ∀ q ∈ Ω, totalEnthalpy eos (ρ q) < C * baryonDensity eos (ρ q))
    (hω_mem : ∀ q ∈ Ω, Real.sin (ω q) = bernoulliVarpi eos C (ρ q))
    {p : ℝ × ℝ} (hp : p ∈ Ω) :
    let u := fun q ↦ bernoulliSpeed eos C (ρ q) * Real.cos (θ q)
    let v := fun q ↦ bernoulliSpeed eos C (ρ q) * Real.sin (θ q)
    let w := fun q ↦ magnetoAcousticSpeed eos (ρ q)
    let γw := lorentzFactor (w p); let γ := lorentzFactor (bernoulliSpeed eos C (ρ p))
    dirDeriv φ u p = γw / (γ * Real.sin (ω p) ^ 2) *
        (eosFactorF eos (ρ p) * Real.sin (ω p) * Real.cos (θ p) * dirDeriv φ w p -
          w p * Real.sin (ω p) * Real.sin (θ p) * dirDeriv φ θ p -
          w p * Real.cos (θ p) * Real.cos (ω p) * dirDeriv φ ω p) ∧
    dirDeriv φ v p = γw / (γ * Real.sin (ω p) ^ 2) *
        (eosFactorF eos (ρ p) * Real.sin (ω p) * Real.sin (θ p) * dirDeriv φ w p +
          w p * Real.sin (ω p) * Real.cos (θ p) * dirDeriv φ θ p -
          w p * Real.sin (θ p) * Real.cos (ω p) * dirDeriv φ ω p) := by
  intro u v w γw γ
  set A : ℝ → ℝ := fun s ↦
    magnetoAcousticSpeed eos s * lorentzFactor (magnetoAcousticSpeed eos s) /
      lorentzFactor (bernoulliSpeed eos C s)
  have hq_eq : (fun q ↦ bernoulliSpeed eos C (ρ q)) = fun q ↦
      Real.sqrt (1 - (totalEnthalpy eos (ρ q) / (C * baryonDensity eos (ρ q))) ^ 2) := by
    ext q; rw [bernoulliSpeed_def, bernoulliSpeedSq_def]
  have hq_cd : ContDiffOn ℝ 1 (fun q ↦ bernoulliSpeed eos C (ρ q)) Ω := by
    rw [hq_eq]
    exact (contDiffOn_const.sub ((((contDiffOn_totalEnthalpy eos).of_le (by norm_num)).comp
        hρ_cd hρ_mem |>.div (contDiffOn_const.mul (((contDiffOn_baryonDensity eos).of_le
          (by norm_num)).comp hρ_cd hρ_mem)) fun q hq ↦ ne_of_gt (lt_trans
            (totalEnthalpy_pos eos (hρ_mem q hq)) (hC_mem q hq))).pow 2)).sqrt fun q hq ↦ by
      simp only [Pi.div_apply, Function.comp_apply, ← bernoulliSpeedSq_def]
      exact ne_of_gt (bernoulliSpeedSq_mem_Ioo eos (hρ_mem q hq) (hC_mem q hq)).1
  have hA_cd : ContDiffOn ℝ 1 (fun q ↦ A (ρ q)) Ω :=
    ((((contDiffOn_magnetoAcousticSpeed eos).of_le (by norm_num)).comp hρ_cd hρ_mem).mul
      (((contDiffOn_lorentzFactor_sound eos).of_le (by norm_num)).comp hρ_cd hρ_mem)).div
      ((contDiffOn_lorentzFactor.of_le (by simp)).comp hq_cd fun q hq ↦
        let h := bernoulliSpeed_mem_Ioo eos (hρ_mem q hq) (hC_mem q hq); ⟨by linarith [h.1], h.2⟩)
      fun q hq ↦ let h := bernoulliSpeed_mem_Ioo eos (hρ_mem q hq) (hC_mem q hq)
        ne_of_gt (lorentzFactor_pos (by nlinarith [h.1, h.2]))
  have hsin_ne : ∀ q ∈ Ω, Real.sin (ω q) ≠ 0 := fun q hq ↦
    hω_mem q hq ▸ ne_of_gt (bernoulliVarpi_pos eos (hρ_mem q hq) (hC_mem q hq))
  have hinv_cd : ContDiffOn ℝ 1 (fun q ↦ (Real.sin (ω q))⁻¹) Ω :=
    (Real.contDiff_sin.comp_contDiffOn hω_cd).inv hsin_ne
  have hcosθ : ContDiffOn ℝ 1 (fun q ↦ Real.cos (θ q)) Ω :=
    Real.contDiff_cos.comp_contDiffOn hθ_cd
  have hsinθ : ContDiffOn ℝ 1 (fun q ↦ Real.sin (θ q)) Ω :=
    Real.contDiff_sin.comp_contDiffOn hθ_cd
  have hdw : dirDeriv φ w p = deriv (magnetoAcousticSpeed eos) (ρ p) * dirDeriv φ ρ p :=
    dirDeriv_comp_hasDerivAt hΩ hρ_cd hp
      ((hasDerivAt_magnetoAcousticSpeed eos (hρ_mem p hp)).deriv ▸
        hasDerivAt_magnetoAcousticSpeed eos (hρ_mem p hp))
  have hdA : dirDeriv φ (fun q ↦ A (ρ q)) p = γw / γ * eosFactorF eos (ρ p) * dirDeriv φ w p := by
    rw [dirDeriv_comp_hasDerivAt hΩ hρ_cd hp
      (hasDerivAt_w_mul_gamma_div_gamma eos (hρ_mem p hp) (hC_mem p hp)), hdw]; ring
  have hdinv : dirDeriv φ (fun q ↦ (Real.sin (ω q))⁻¹) p =
      -(Real.cos (ω p) / Real.sin (ω p) ^ 2) * dirDeriv φ ω p :=
    dirDeriv_comp_hasDerivAt hΩ hω_cd hp
      (((Real.hasDerivAt_sin (ω p)).fun_inv (hsin_ne p hp)).congr_deriv (by ring))
  have hγ_ne : γ ≠ 0 := let h := bernoulliSpeed_mem_Ioo eos (hρ_mem p hp) (hC_mem p hp)
    ne_of_gt (lorentzFactor_pos (by nlinarith [h.1, h.2]))
  constructor
  · have hu : EqOn u (fun q ↦ A (ρ q) * (Real.cos (θ q) * (Real.sin (ω q))⁻¹)) Ω := fun q hq ↦ by
      simpa [u, A, div_eq_mul_inv] using
        (vel_eq_mach_polar eos (hρ_mem q hq) (hC_mem q hq) (hω_mem q hq)).1
    rw [dirDeriv_congrOn hΩ hp hu, dirDeriv_mul hΩ hA_cd (hcosθ.mul hinv_cd) hp,
      dirDeriv_mul hΩ hcosθ hinv_cd hp, hdA, hdinv,
      dirDeriv_comp_hasDerivAt hΩ hθ_cd hp (Real.hasDerivAt_cos (θ p))]
    dsimp only [A, w, γw, γ]; field_simp [hsin_ne p hp, hγ_ne]; ring
  · have hv : EqOn v (fun q ↦ A (ρ q) * (Real.sin (θ q) * (Real.sin (ω q))⁻¹)) Ω := fun q hq ↦ by
      simpa [v, A, div_eq_mul_inv] using
        (vel_eq_mach_polar eos (hρ_mem q hq) (hC_mem q hq) (hω_mem q hq)).2
    rw [dirDeriv_congrOn hΩ hp hv, dirDeriv_mul hΩ hA_cd (hsinθ.mul hinv_cd) hp,
      dirDeriv_mul hΩ hsinθ hinv_cd hp, hdA, hdinv,
      dirDeriv_comp_hasDerivAt hΩ hθ_cd hp (Real.hasDerivAt_sin (θ p))]
    dsimp only [A, w, γw, γ]; field_simp [hsin_ne p hp, hγ_ne]; ring

/-- Characteristic coefficient `4 i^2 w^2 √(1 - ϖ^2) / F₁(ρ(ϖ), ϖ)` in the `(θ, ϖ)` system. -/
def charCoeff (eos : EquationOfState) (ρOfVarpi : ℝ → ℝ) (ϖ : ℝ) : ℝ :=
  4 * enthalpy eos (ρOfVarpi ϖ) ^ 2 * magnetoAcousticSpeedSq eos (ρOfVarpi ϖ) *
    Real.sqrt (1 - ϖ ^ 2) / eosF1 eos (ρOfVarpi ϖ) ϖ

theorem charCoeff_def (eos : EquationOfState) (ρOfVarpi : ℝ → ℝ) (ϖ : ℝ) :
    charCoeff eos ρOfVarpi ϖ = 4 * enthalpy eos (ρOfVarpi ϖ) ^ 2 *
      magnetoAcousticSpeedSq eos (ρOfVarpi ϖ) * Real.sqrt (1 - ϖ ^ 2) /
        eosF1 eos (ρOfVarpi ϖ) ϖ := by rfl

/-- Strict positivity of `charCoeff` for `ϖ ∈ (0, 1)` and `ρOfVarpi ϖ ∈ (0, ρMax)`. -/
theorem charCoeff_pos (eos : EquationOfState) (ρOfVarpi : ℝ → ℝ) {ϖ : ℝ}
    (hϖ : ϖ ∈ Set.Ioo (0 : ℝ) 1) (hρ : ρOfVarpi ϖ ∈ Set.Ioo 0 eos.ρMax) :
    0 < charCoeff eos ρOfVarpi ϖ := by
  rw [charCoeff_def]; have := enthalpy_pos eos hρ; have := magnetoAcousticSpeedSq_pos eos hρ
  have := eosF1_pos eos hρ ϖ
  have := Real.sqrt_pos.mpr (show 0 < 1 - ϖ ^ 2 by nlinarith [hϖ.1, hϖ.2])
  positivity

/-- First-order supersonic characteristic system for `(θ, ϖ)` on a planar domain `Ω` with density
branch `ρOfVarpi`. -/
def IsCharSystemSol (eos : EquationOfState) (ρOfVarpi : ℝ → ℝ) (Ω : Set (ℝ × ℝ))
    (θ ϖ : ℝ × ℝ → ℝ) : Prop :=
  ContDiffOn ℝ 1 θ Ω ∧ ContDiffOn ℝ 1 ϖ Ω ∧
    (∀ p ∈ Ω, ϖ p ∈ Set.Ioo 0 1 ∧ ρOfVarpi (ϖ p) ∈ Set.Ioo 0 eos.ρMax) ∧
    (∀ p ∈ Ω, dirDerivPlus θ (fun q ↦ Real.arcsin (ϖ q)) θ p +
      charCoeff eos ρOfVarpi (ϖ p) * dirDerivPlus θ (fun q ↦ Real.arcsin (ϖ q)) ϖ p = 0) ∧
    (∀ p ∈ Ω, dirDerivMinus θ (fun q ↦ Real.arcsin (ϖ q)) θ p -
      charCoeff eos ρOfVarpi (ϖ p) * dirDerivMinus θ (fun q ↦ Real.arcsin (ϖ q)) ϖ p = 0)

@[simp]
theorem isCharSystemSol_iff (eos : EquationOfState) (ρOfVarpi : ℝ → ℝ) (Ω : Set (ℝ × ℝ))
    (θ ϖ : ℝ × ℝ → ℝ) :
    IsCharSystemSol eos ρOfVarpi Ω θ ϖ ↔
      ContDiffOn ℝ 1 θ Ω ∧ ContDiffOn ℝ 1 ϖ Ω ∧
        (∀ p ∈ Ω, ϖ p ∈ Set.Ioo 0 1 ∧ ρOfVarpi (ϖ p) ∈ Set.Ioo 0 eos.ρMax) ∧
        (∀ p ∈ Ω, dirDerivPlus θ (fun q ↦ Real.arcsin (ϖ q)) θ p +
          charCoeff eos ρOfVarpi (ϖ p) * dirDerivPlus θ (fun q ↦ Real.arcsin (ϖ q)) ϖ p = 0) ∧
        (∀ p ∈ Ω, dirDerivMinus θ (fun q ↦ Real.arcsin (ϖ q)) θ p -
          charCoeff eos ρOfVarpi (ϖ p) * dirDerivMinus θ (fun q ↦ Real.arcsin (ϖ q)) ϖ p = 0) :=
  by rfl

private lemma charSystem_sign_aux {eos : EquationOfState} {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω)
    {C : ℝ} {ρ θ ω : ℝ × ℝ → ℝ}
    (hρ_cd : ContDiffOn ℝ 1 ρ Ω) (hθ_cd : ContDiffOn ℝ 1 θ Ω) (hω_cd : ContDiffOn ℝ 1 ω Ω)
    (hρ_mem : ∀ q ∈ Ω, ρ q ∈ Set.Ioo 0 eos.ρMax)
    (hC_mem : ∀ q ∈ Ω, totalEnthalpy eos (ρ q) < C * baryonDensity eos (ρ q))
    (hω_Ioo : ∀ q ∈ Ω, ω q ∈ Set.Ioo 0 (Real.pi / 2))
    (hω_mem : ∀ q ∈ Ω, Real.sin (ω q) = bernoulliVarpi eos C (ρ q))
    {p : ℝ × ℝ} (hp : p ∈ Ω) (s : ℝ) (hs : s ^ 2 = 1)
    (hcomb : Real.cos (θ p - s * ω p) *
        dirDeriv (fun q ↦ θ q + s * ω q) (fun q ↦ bernoulliSpeed eos C (ρ q) * Real.cos (θ q)) p +
      Real.sin (θ p - s * ω p) *
        dirDeriv (fun q ↦ θ q + s * ω q) (fun q ↦ bernoulliSpeed eos C (ρ q) * Real.sin (θ q)) p =
      0) :
    let ϖ := fun q ↦ Real.sin (ω q)
    dirDeriv (fun q ↦ θ q + s * ω q) θ p +
      s * (4 * enthalpy eos (ρ p) ^ 2 * magnetoAcousticSpeedSq eos (ρ p) * Real.cos (ω p) /
        eosF1 eos (ρ p) (ϖ p)) * dirDeriv (fun q ↦ θ q + s * ω q) ϖ p = 0 := by
  intro ϖ; set φ := fun q ↦ θ q + s * ω q; set w := fun q ↦ magnetoAcousticSpeed eos (ρ q)
  have hsin_pos : 0 < Real.sin (ω p) :=
    Real.sin_pos_of_pos_of_lt_pi (hω_Ioo p hp).1 (by linarith [(hω_Ioo p hp).2, Real.pi_pos])
  have hcos_pos : 0 < Real.cos (ω p) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [(hω_Ioo p hp).1, Real.pi_pos], (hω_Ioo p hp).2⟩
  obtain ⟨hdu, hdv⟩ := dirDeriv_vel_eq_224 hΩ hρ_cd hθ_cd hω_cd hρ_mem hC_mem hω_mem (φ := φ) hp
  rw [hdu, hdv] at hcomb
  have htrig1 : Real.cos (θ p - s * ω p) * Real.cos (θ p) +
      Real.sin (θ p - s * ω p) * Real.sin (θ p) = Real.cos (ω p) := by
    rw [← Real.cos_sub, show θ p - s * ω p - θ p = -(s * ω p) by ring, Real.cos_neg]
    rcases sq_eq_one_iff.mp hs with rfl | rfl <;> simp
  have htrig2 : Real.sin (θ p - s * ω p) * Real.cos (θ p) -
      Real.cos (θ p - s * ω p) * Real.sin (θ p) = -(s * Real.sin (ω p)) := by
    rw [← Real.sin_sub, show θ p - s * ω p - θ p = -(s * ω p) by ring, Real.sin_neg]
    rcases sq_eq_one_iff.mp hs with rfl | rfl <;> simp
  have hγw := lorentzFactor_pos (magnetoAcousticSpeed_sq_lt_one eos (hρ_mem p hp))
  have hγ : 0 < lorentzFactor (bernoulliSpeed eos C (ρ p)) :=
    let h := bernoulliSpeed_mem_Ioo eos (hρ_mem p hp) (hC_mem p hp)
    lorentzFactor_pos (by nlinarith [h.1, h.2])
  have hinner : eosFactorF eos (ρ p) * Real.sin (ω p) * Real.cos (ω p) * dirDeriv φ w p -
      s * w p * Real.sin (ω p) ^ 2 * dirDeriv φ θ p -
      w p * Real.cos (ω p) ^ 2 * dirDeriv φ ω p = 0 :=
    (mul_eq_zero.mp (show lorentzFactor (w p) / (lorentzFactor (bernoulliSpeed eos C (ρ p)) *
        Real.sin (ω p) ^ 2) * _ = 0 by
      linear_combination hcomb - (lorentzFactor (w p) /
          (lorentzFactor (bernoulliSpeed eos C (ρ p)) * Real.sin (ω p) ^ 2)) *
        ((eosFactorF eos (ρ p) * Real.sin (ω p) * dirDeriv φ w p -
            w p * Real.cos (ω p) * dirDeriv φ ω p) * htrig1 +
          (w p * Real.sin (ω p) * dirDeriv φ θ p) * htrig2))).resolve_left
      (div_ne_zero (ne_of_gt hγw) (mul_ne_zero (ne_of_gt hγ) (pow_ne_zero 2 (ne_of_gt hsin_pos))))
  have hdϖ : dirDeriv φ ϖ p = deriv (bernoulliVarpi eos C) (ρ p) * dirDeriv φ ρ p := by
    rw [dirDeriv_congrOn hΩ hp hω_mem]
    exact dirDeriv_comp_hasDerivAt hΩ hρ_cd hp
      ((hasDerivAt_bernoulliVarpi eos (hρ_mem p hp) (hC_mem p hp)).deriv ▸
        hasDerivAt_bernoulliVarpi eos (hρ_mem p hp) (hC_mem p hp))
  have hdw0 : dirDeriv φ w p = deriv (magnetoAcousticSpeed eos) (ρ p) * dirDeriv φ ρ p :=
    dirDeriv_comp_hasDerivAt hΩ hρ_cd hp
      ((hasDerivAt_magnetoAcousticSpeed eos (hρ_mem p hp)).deriv ▸
        hasDerivAt_magnetoAcousticSpeed eos (hρ_mem p hp))
  have hF1_ne : eosF1 eos (ρ p) (ϖ p) ≠ 0 := ne_of_gt (eosF1_pos eos (hρ_mem p hp) (ϖ p))
  have hw_ne : w p ≠ 0 := ne_of_gt (magnetoAcousticSpeed_pos eos (hρ_mem p hp))
  have hdw : dirDeriv φ w p = 2 * totalEnthalpy eos (ρ p) * eosWeightD eos (ρ p) *
      lorentzFactor (w p) ^ 2 * w p /
        (Real.sin (ω p) * eosF1 eos (ρ p) (ϖ p)) * dirDeriv φ ϖ p := by
    have hratio := deriv_varpi_wrt_w eos (hρ_mem p hp) (hC_mem p hp)
    rw [← hω_mem p hp] at hratio
    rw [hdw0, hdϖ, (div_eq_iff (ne_of_gt (deriv_magnetoAcousticSpeed_pos eos (hρ_mem p hp)))).mp
      hratio]
    dsimp only [ϖ, w] at hF1_ne hw_ne ⊢
    field_simp [ne_of_gt hsin_pos, hF1_ne, ne_of_gt (totalEnthalpy_pos eos (hρ_mem p hp)),
      ne_of_gt (eosWeightD_pos eos (hρ_mem p hp)), hw_ne, ne_of_gt hγw]
  have hdω : dirDeriv φ ω p = dirDeriv φ ϖ p / Real.cos (ω p) := by
    rw [dirDeriv_comp_hasDerivAt hΩ hω_cd hp (Real.hasDerivAt_sin (ω p))]
    field_simp [ne_of_gt hcos_pos]
  rw [hdw, hdω] at hinner
  have hF1_sub : 2 * totalEnthalpy eos (ρ p) * eosWeightD eos (ρ p) * lorentzFactor (w p) ^ 2 *
        eosFactorF eos (ρ p) - eosF1 eos (ρ p) (ϖ p) =
      -(4 * enthalpy eos (ρ p) ^ 2 * magnetoAcousticSpeedSq eos (ρ p) * Real.sin (ω p) ^ 2) := by
    rw [eosF1_def]; dsimp only [ϖ, w]; ring
  have hkill : s * w p * Real.sin (ω p) ^ 2 *
      (dirDeriv φ θ p + s * (4 * enthalpy eos (ρ p) ^ 2 * magnetoAcousticSpeedSq eos (ρ p) *
        Real.cos (ω p) / eosF1 eos (ρ p) (ϖ p)) * dirDeriv φ ϖ p) = 0 := by
    field_simp [ne_of_gt hcos_pos, ne_of_gt hsin_pos, hF1_ne] at hinner ⊢
    linear_combination -hinner + (w p * Real.cos (ω p) * dirDeriv φ ϖ p) * hF1_sub +
      (4 * enthalpy eos (ρ p) ^ 2 * magnetoAcousticSpeedSq eos (ρ p) * Real.sin (ω p) ^ 2 *
        w p * Real.cos (ω p) * dirDeriv φ ϖ p) * hs
  exact (mul_eq_zero.mp hkill).resolve_left (mul_ne_zero (mul_ne_zero
    (fun h0 ↦ by rw [h0] at hs; norm_num at hs) hw_ne) (pow_ne_zero 2 (ne_of_gt hsin_pos)))

/-- Reduction of the supersonic quasilinear velocity system along a Bernoulli branch to the
first-order characteristic system in `(θ, ϖ)` with `ϖ = sin ω`. -/
theorem charSystem_of_quasilinear {eos : EquationOfState} {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω)
    {C : ℝ} {ρ θ ω : ℝ × ℝ → ℝ}
    (hρ_cd : ContDiffOn ℝ 1 ρ Ω) (hθ_cd : ContDiffOn ℝ 1 θ Ω) (hω_cd : ContDiffOn ℝ 1 ω Ω)
    (hρ_mem : ∀ q ∈ Ω, ρ q ∈ Set.Ioo 0 eos.ρMax)
    (hC_mem : ∀ q ∈ Ω, totalEnthalpy eos (ρ q) < C * baryonDensity eos (ρ q))
    (hω_Ioo : ∀ q ∈ Ω, ω q ∈ Set.Ioo 0 (Real.pi / 2))
    (hω_mem : ∀ q ∈ Ω, Real.sin (ω q) = bernoulliVarpi eos C (ρ q))
    {p : ℝ × ℝ} (hp : p ∈ Ω)
    (hquasi : let u := fun q ↦ bernoulliSpeed eos C (ρ q) * Real.cos (θ q)
      let v := fun q ↦ bernoulliSpeed eos C (ρ q) * Real.sin (θ q)
      let M₁ := machComp (bernoulliSpeed eos C (ρ p)) (magnetoAcousticSpeed eos (ρ p)) (u p)
      let M₂ := machComp (bernoulliSpeed eos C (ρ p)) (magnetoAcousticSpeed eos (ρ p)) (v p)
      (M₁ ^ 2 - 1) * partialFst u p + M₁ * M₂ * (partialFst v p + partialSnd u p) +
        (M₂ ^ 2 - 1) * partialSnd v p = 0 ∧ partialSnd u p - partialFst v p = 0) :
    let ϖ := fun q ↦ Real.sin (ω q)
    dirDerivPlus θ ω θ p +
        (4 * enthalpy eos (ρ p) ^ 2 * magnetoAcousticSpeedSq eos (ρ p) * Real.cos (ω p) /
          eosF1 eos (ρ p) (ϖ p)) * dirDerivPlus θ ω ϖ p = 0 ∧
      dirDerivMinus θ ω θ p -
        (4 * enthalpy eos (ρ p) ^ 2 * magnetoAcousticSpeedSq eos (ρ p) * Real.cos (ω p) /
          eosF1 eos (ρ p) (ϖ p)) * dirDerivMinus θ ω ϖ p = 0 := by
  set M := bernoulliMach eos C (ρ p)
  have hcos_pos : 0 < Real.cos (ω p) := Real.cos_pos_of_mem_Ioo
    ⟨by linarith [(hω_Ioo p hp).1, Real.pi_pos], (hω_Ioo p hp).2⟩
  have hM_gt : 1 < M := by
    have hsin_lt : Real.sin (ω p) < 1 := lt_of_le_of_ne (Real.sin_le_one _) fun h1 ↦ by
      nlinarith [Real.sin_sq_add_cos_sq (ω p)]
    exact (inv_lt_one_iff₀.mp (by rwa [← bernoulliVarpi_def, ← hω_mem p hp])).resolve_left
      (not_le.mpr (bernoulliMach_pos eos (hρ_mem p hp) (hC_mem p hp)))
  have hω_eq : machAngle M = ω p := by
    rw [machAngle_def, ← bernoulliVarpi_def, ← hω_mem p hp]
    exact Real.arcsin_sin (by linarith [(hω_Ioo p hp).1, Real.pi_pos]) (hω_Ioo p hp).2.le
  dsimp only at hquasi; rw [machComp_cos, machComp_sin, ← bernoulliMach_def] at hquasi
  obtain ⟨hplus, hminus⟩ := (quasilinear_iff_normalized_char_eqs hM_gt).mp hquasi
  rw [hω_eq] at hplus hminus
  refine ⟨?_, ?_⟩
  · simpa only [one_mul, dirDerivPlus_def] using
      charSystem_sign_aux hΩ hρ_cd hθ_cd hω_cd hρ_mem hC_mem hω_Ioo hω_mem hp 1 (by norm_num)
        (by simpa only [one_mul, dirDeriv_def] using hplus)
  · simpa only [neg_one_mul, neg_mul, one_mul, ← sub_eq_add_neg, dirDerivMinus_def] using
      charSystem_sign_aux hΩ hρ_cd hθ_cd hω_cd hρ_mem hC_mem hω_Ioo hω_mem hp (-1) (by norm_num)
        (by simpa only [neg_one_mul, ← sub_eq_add_neg, sub_neg_eq_add, dirDeriv_def] using hminus)

/-! ### 2. Riemann-Like Potential and Second-Order Characteristic Decompositions -/

/-- Riemann-like auxiliary potential
`I(ϖ) = ∫ s in ϖ₀..ϖ, 2 i(ρ(s))^2 w(ρ(s))^2 / (s F₁(ρ(s), s))`. -/
def charPotentialI (eos : EquationOfState) (ρOfVarpi : ℝ → ℝ) (ϖ₀ ϖ : ℝ) : ℝ :=
  ∫ s in ϖ₀..ϖ, 2 * enthalpy eos (ρOfVarpi s) ^ 2 * magnetoAcousticSpeedSq eos (ρOfVarpi s) /
    (s * eosF1 eos (ρOfVarpi s) s)
/-- Characteristic variable `W = ∂̄_+ (I ∘ ϖ)`. -/
def charVarW (eos : EquationOfState) (ρOfVarpi : ℝ → ℝ) (ϖ₀ : ℝ) (θ ϖ : ℝ × ℝ → ℝ) :
    ℝ × ℝ → ℝ :=
  dirDerivPlus θ (fun q ↦ Real.arcsin (ϖ q)) (fun q ↦ charPotentialI eos ρOfVarpi ϖ₀ (ϖ q))
/-- Characteristic variable `Z = ∂̄_- (I ∘ ϖ)`. -/
def charVarZ (eos : EquationOfState) (ρOfVarpi : ℝ → ℝ) (ϖ₀ : ℝ) (θ ϖ : ℝ × ℝ → ℝ) :
    ℝ × ℝ → ℝ :=
  dirDerivMinus θ (fun q ↦ Real.arcsin (ϖ q)) (fun q ↦ charPotentialI eos ρOfVarpi ϖ₀ (ϖ q))

theorem charPotentialI_def (eos : EquationOfState) (ρOfVarpi : ℝ → ℝ) (ϖ₀ ϖ : ℝ) :
    charPotentialI eos ρOfVarpi ϖ₀ ϖ = ∫ s in ϖ₀..ϖ,
      2 * enthalpy eos (ρOfVarpi s) ^ 2 * magnetoAcousticSpeedSq eos (ρOfVarpi s) /
        (s * eosF1 eos (ρOfVarpi s) s) := by rfl
theorem charVarW_def (eos : EquationOfState) (ρOfVarpi : ℝ → ℝ) (ϖ₀ : ℝ)
    (θ ϖ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    charVarW eos ρOfVarpi ϖ₀ θ ϖ p = dirDerivPlus θ (fun q ↦ Real.arcsin (ϖ q))
      (fun q ↦ charPotentialI eos ρOfVarpi ϖ₀ (ϖ q)) p := by rfl
theorem charVarZ_def (eos : EquationOfState) (ρOfVarpi : ℝ → ℝ) (ϖ₀ : ℝ)
    (θ ϖ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    charVarZ eos ρOfVarpi ϖ₀ θ ϖ p = dirDerivMinus θ (fun q ↦ Real.arcsin (ϖ q))
      (fun q ↦ charPotentialI eos ρOfVarpi ϖ₀ (ϖ q)) p := by rfl

@[simp] theorem charPotentialI_self (eos : EquationOfState) (ρOfVarpi : ℝ → ℝ) (ϖ₀ : ℝ) :
    charPotentialI eos ρOfVarpi ϖ₀ ϖ₀ = 0 := by simp [charPotentialI_def]

private lemma contDiffOn_charPotentialI_integrand {n : WithTop ℕ∞} (hn : n ≤ 2)
    {eos : EquationOfState} {ρOfVarpi : ℝ → ℝ} {J : Set ℝ} (hJ_pos : ∀ s ∈ J, 0 < s)
    (hρ_cd : ContDiffOn ℝ n ρOfVarpi J) (hρ_mem : ∀ s ∈ J, ρOfVarpi s ∈ Set.Ioo 0 eos.ρMax) :
    ContDiffOn ℝ n (fun s ↦ 2 * enthalpy eos (ρOfVarpi s) ^ 2 *
      magnetoAcousticSpeedSq eos (ρOfVarpi s) / (s * eosF1 eos (ρOfVarpi s) s)) J := by
  have hi := ((contDiffOn_enthalpy eos).of_le (le_trans hn (by norm_num))).comp hρ_cd hρ_mem
  have hw2 := ((contDiffOn_magnetoAcousticSpeedSq eos).of_le (le_trans hn (by norm_num))).comp
    hρ_cd hρ_mem
  have hI := ((contDiffOn_totalEnthalpy eos).of_le (le_trans hn (by norm_num))).comp hρ_cd hρ_mem
  have hγw := ((contDiffOn_lorentzFactor_sound eos).of_le (le_trans hn (by norm_num))).comp
    hρ_cd hρ_mem
  have hF1_eq : (fun s ↦ eosF1 eos (ρOfVarpi s) s) = fun s ↦
      2 * totalEnthalpy eos (ρOfVarpi s) * eosWeightD eos (ρOfVarpi s) *
        lorentzFactor (magnetoAcousticSpeed eos (ρOfVarpi s)) ^ 2 *
          eosFactorF eos (ρOfVarpi s) +
        4 * enthalpy eos (ρOfVarpi s) ^ 2 * magnetoAcousticSpeedSq eos (ρOfVarpi s) * s ^ 2 := by
    ext s; exact eosF1_def eos (ρOfVarpi s) s
  have hF1 : ContDiffOn ℝ n (fun s ↦ eosF1 eos (ρOfVarpi s) s) J := by
    rw [hF1_eq]
    exact ((((contDiffOn_const.mul hI).mul
        (((contDiffOn_eosWeightD eos).of_le hn).comp hρ_cd hρ_mem)).mul (hγw.pow 2)).mul
        (((contDiffOn_eosFactorF eos).of_le hn).comp hρ_cd hρ_mem)).add
      (((contDiffOn_const.mul (hi.pow 2)).mul hw2).mul (contDiffOn_id.pow 2))
  exact ((contDiffOn_const.mul (hi.pow 2)).mul hw2).div (contDiffOn_id.mul hF1) fun s hs ↦
    mul_ne_zero (ne_of_gt (hJ_pos s hs)) (ne_of_gt (eosF1_pos eos (hρ_mem s hs) s))

/-- Derivative of `I(ϖ)`: `I'(ϖ) = 2 i^2 w^2 / (ϖ F₁(ρ(ϖ), ϖ))`. -/
theorem hasDerivAt_charPotentialI {eos : EquationOfState} {ρOfVarpi : ℝ → ℝ} {J : Set ℝ}
    (hJ : IsOpen J) (hJc : Convex ℝ J) (hJ_pos : ∀ s ∈ J, 0 < s)
    (hρ_cont : ContinuousOn ρOfVarpi J) (hρ_mem : ∀ s ∈ J, ρOfVarpi s ∈ Set.Ioo 0 eos.ρMax)
    {ϖ₀ ϖ : ℝ} (hϖ₀ : ϖ₀ ∈ J) (hϖ : ϖ ∈ J) :
    HasDerivAt (charPotentialI eos ρOfVarpi ϖ₀)
      (2 * enthalpy eos (ρOfVarpi ϖ) ^ 2 * magnetoAcousticSpeedSq eos (ρOfVarpi ϖ) /
        (ϖ * eosF1 eos (ρOfVarpi ϖ) ϖ)) ϖ := by
  have hcont := (contDiffOn_charPotentialI_integrand (n := 0) (by norm_num) hJ_pos
    (contDiffOn_zero.mpr hρ_cont) hρ_mem).continuousOn
  exact intervalIntegral.integral_hasDerivAt_right
    (hcont.mono (hJc.ordConnected.uIcc_subset hϖ₀ hϖ)).intervalIntegrable
    (hcont.stronglyMeasurableAtFilter hJ ϖ hϖ) (hcont.continuousAt (hJ.mem_nhds hϖ))

/-- `C²` regularity of `charPotentialI` on an open convex positive interval `J`. -/
theorem contDiffOn_charPotentialI {eos : EquationOfState} {ρOfVarpi : ℝ → ℝ} {J : Set ℝ}
    (hJ : IsOpen J) (hJc : Convex ℝ J) (hJ_pos : ∀ s ∈ J, 0 < s)
    (hρ_cd : ContDiffOn ℝ 1 ρOfVarpi J) (hρ_mem : ∀ s ∈ J, ρOfVarpi s ∈ Set.Ioo 0 eos.ρMax)
    {ϖ₀ : ℝ} (hϖ₀ : ϖ₀ ∈ J) : ContDiffOn ℝ 2 (charPotentialI eos ρOfVarpi ϖ₀) J := by
  rw [show (2 : WithTop ℕ∞) = 1 + 1 by norm_num, contDiffOn_succ_iff_deriv_of_isOpen hJ]
  exact ⟨fun s hs ↦ (hasDerivAt_charPotentialI hJ hJc hJ_pos hρ_cd.continuousOn hρ_mem hϖ₀
      hs).differentiableAt.differentiableWithinAt, fun h ↦ by simp at h,
    (contDiffOn_charPotentialI_integrand (n := 1) (by norm_num) hJ_pos hρ_cd hρ_mem).congr
      fun s hs ↦ (hasDerivAt_charPotentialI hJ hJc hJ_pos hρ_cd.continuousOn hρ_mem hϖ₀ hs).deriv⟩

/-- Directional-derivative relation `∂̄_φ ϖ = (ϖ F₁ / (2 i^2 w^2)) ∂̄_φ (I ∘ ϖ)`. -/
theorem dirDeriv_varpi_eq_mul_dirDeriv_I {eos : EquationOfState} {ρOfVarpi : ℝ → ℝ}
    {Ω : Set (ℝ × ℝ)} {J : Set ℝ} (hΩ : IsOpen Ω) (hJ : IsOpen J) (hJc : Convex ℝ J)
    (hJ_pos : ∀ s ∈ J, 0 < s) (hρ_cont : ContinuousOn ρOfVarpi J)
    (hρ_mem : ∀ s ∈ J, ρOfVarpi s ∈ Set.Ioo 0 eos.ρMax) {ϖ₀ : ℝ} (hϖ₀ : ϖ₀ ∈ J)
    {φ ϖ : ℝ × ℝ → ℝ} (hϖ_cd : ContDiffOn ℝ 1 ϖ Ω) {p : ℝ × ℝ} (hp : p ∈ Ω) (hϖp : ϖ p ∈ J) :
    dirDeriv φ ϖ p = ϖ p * eosF1 eos (ρOfVarpi (ϖ p)) (ϖ p) /
        (2 * enthalpy eos (ρOfVarpi (ϖ p)) ^ 2 * magnetoAcousticSpeedSq eos (ρOfVarpi (ϖ p))) *
      dirDeriv φ (fun q ↦ charPotentialI eos ρOfVarpi ϖ₀ (ϖ q)) p := by
  rw [dirDeriv_comp_hasDerivAt hΩ hϖ_cd hp
    (hasDerivAt_charPotentialI hJ hJc hJ_pos hρ_cont hρ_mem hϖ₀ hϖp)]
  field_simp [ne_of_gt (enthalpy_pos eos (hρ_mem _ hϖp)),
    ne_of_gt (magnetoAcousticSpeedSq_pos eos (hρ_mem _ hϖp)), ne_of_gt (hJ_pos _ hϖp),
    ne_of_gt (eosF1_pos eos (hρ_mem _ hϖp) _)]

/-- Equivalence of the first-order characteristic system in `(θ, ϖ)` with the `I`-potential form
`∂̄_+ θ + sin(2 ω) ∂̄_+ I = 0`, `∂̄_- θ - sin(2 ω) ∂̄_- I = 0`. -/
theorem charSystem_iff_I_eqs {eos : EquationOfState} {ρOfVarpi : ℝ → ℝ}
    {Ω : Set (ℝ × ℝ)} {J : Set ℝ} (hΩ : IsOpen Ω) (hJ : IsOpen J) (hJc : Convex ℝ J)
    (hJ_pos : ∀ s ∈ J, 0 < s) (hρ_cont : ContinuousOn ρOfVarpi J)
    (hρ_mem : ∀ s ∈ J, ρOfVarpi s ∈ Set.Ioo 0 eos.ρMax) {ϖ₀ : ℝ} (hϖ₀ : ϖ₀ ∈ J)
    {θ ϖ : ℝ × ℝ → ℝ} (hθ_cd : ContDiffOn ℝ 1 θ Ω) (hϖ_cd : ContDiffOn ℝ 1 ϖ Ω)
    (hϖ_mem : ∀ p ∈ Ω, ϖ p ∈ Set.Ioo 0 1 ∧ ϖ p ∈ J) :
    IsCharSystemSol eos ρOfVarpi Ω θ ϖ ↔
      (∀ p ∈ Ω, dirDerivPlus θ (fun q ↦ Real.arcsin (ϖ q)) θ p +
        Real.sin (2 * Real.arcsin (ϖ p)) * charVarW eos ρOfVarpi ϖ₀ θ ϖ p = 0) ∧
      (∀ p ∈ Ω, dirDerivMinus θ (fun q ↦ Real.arcsin (ϖ q)) θ p -
        Real.sin (2 * Real.arcsin (ϖ p)) * charVarZ eos ρOfVarpi ϖ₀ θ ϖ p = 0) := by
  have hterm : ∀ (φ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) (hp : p ∈ Ω),
      charCoeff eos ρOfVarpi (ϖ p) * dirDeriv φ ϖ p = Real.sin (2 * Real.arcsin (ϖ p)) *
        dirDeriv φ (fun q ↦ charPotentialI eos ρOfVarpi ϖ₀ (ϖ q)) p := fun φ p hp ↦ by
    have hϖJ := (hϖ_mem p hp).2; have hϖIoo := (hϖ_mem p hp).1
    rw [dirDeriv_varpi_eq_mul_dirDeriv_I hΩ hJ hJc hJ_pos hρ_cont hρ_mem hϖ₀ hϖ_cd hp hϖJ,
      charCoeff_def, Real.sin_two_mul, Real.sin_arcsin (by linarith [hϖIoo.1]) hϖIoo.2.le,
      Real.cos_arcsin]
    field_simp [ne_of_gt (enthalpy_pos eos (hρ_mem _ hϖJ)),
      ne_of_gt (magnetoAcousticSpeedSq_pos eos (hρ_mem _ hϖJ)),
      ne_of_gt (eosF1_pos eos (hρ_mem _ hϖJ) _)]; ring
  rw [isCharSystemSol_iff]
  refine ⟨fun ⟨_, _, _, hp, hm⟩ ↦ ⟨fun p h ↦ ?_, fun p h ↦ ?_⟩,
    fun ⟨hp, hm⟩ ↦ ⟨hθ_cd, hϖ_cd, fun p h ↦ ⟨(hϖ_mem p h).1, hρ_mem _ (hϖ_mem p h).2⟩,
      fun p h ↦ ?_, fun p h ↦ ?_⟩⟩
  · simp only [charVarW_def, dirDerivPlus_def]; rw [← hterm _ p h]
    simpa only [dirDerivPlus_def] using hp p h
  · simp only [charVarZ_def, dirDerivMinus_def]; rw [← hterm _ p h]
    simpa only [dirDerivMinus_def] using hm p h
  · simp only [dirDerivPlus_def]; rw [hterm _ p h]
    simpa only [charVarW_def, dirDerivPlus_def] using hp p h
  · simp only [dirDerivMinus_def]; rw [hterm _ p h]
    simpa only [charVarZ_def, dirDerivMinus_def] using hm p h

private lemma charDecomp_230_to_231 {a b B ω : ℝ} (hc : Real.cos ω ≠ 0) :
    a * (a + b * Real.cos (2 * ω) + (B + Real.sin ω ^ 2) / Real.cos ω ^ 2 *
      (a - b * Real.cos (2 * ω))) =
    a / Real.cos ω ^ 2 * (a + b * Real.cos (2 * ω) ^ 2 + B * (a - b * Real.cos (2 * ω))) := by
  field_simp [hc]
  linear_combination a ^ 2 * Real.cos_sq_add_sin_sq ω -
    a * b * Real.cos (2 * ω) * Real.cos_two_mul' ω

section SecondOrderDecomp

variable {eos : EquationOfState} {ρOfVarpi : ℝ → ℝ} {Ω : Set (ℝ × ℝ)} {J : Set ℝ}
variable (hΩ : IsOpen Ω) (hJ : IsOpen J) (hJc : Convex ℝ J) (hJ_pos : ∀ s ∈ J, 0 < s)
variable (hρ_cd : ContDiffOn ℝ 1 ρOfVarpi J) (hρ_mem : ∀ s ∈ J, ρOfVarpi s ∈ Set.Ioo 0 eos.ρMax)
variable {ϖ₀ : ℝ} (hϖ₀ : ϖ₀ ∈ J) {θ ϖ : ℝ × ℝ → ℝ}
variable (hθ_cd : ContDiffOn ℝ 2 θ Ω) (hϖ_cd : ContDiffOn ℝ 2 ϖ Ω)
variable (hϖ_J : ∀ q ∈ Ω, ϖ q ∈ J) (hsol : IsCharSystemSol eos ρOfVarpi Ω θ ϖ)
variable {p : ℝ × ℝ} (hp : p ∈ Ω)
include hΩ hJ hJc hJ_pos hρ_cd hρ_mem hϖ₀ hθ_cd hϖ_cd hϖ_J hsol hp

private lemma charDecomp_both_230 :
    let ω := fun q ↦ Real.arcsin (ϖ q)
    let W := charVarW eos ρOfVarpi ϖ₀ θ ϖ; let Z := charVarZ eos ρOfVarpi ϖ₀ θ ϖ
    let K := eosF1 eos (ρOfVarpi (ϖ p)) (ϖ p) /
      (4 * enthalpy eos (ρOfVarpi (ϖ p)) ^ 2 * magnetoAcousticSpeedSq eos (ρOfVarpi (ϖ p)))
    dirDerivMinus θ ω W p = W p * (W p + Z p * Real.cos (2 * ω p) +
      K / Real.cos (ω p) ^ 2 * (W p - Z p * Real.cos (2 * ω p))) ∧
    dirDerivPlus θ ω Z p = Z p * (Z p + W p * Real.cos (2 * ω p) +
      K / Real.cos (ω p) ^ 2 * (Z p - W p * Real.cos (2 * ω p))) := by
  intro ω W Z K
  set Ifn : ℝ × ℝ → ℝ := fun q ↦ charPotentialI eos ρOfVarpi ϖ₀ (ϖ q)
  have hθ1 : ContDiffOn ℝ 1 θ Ω := hθ_cd.of_le (by norm_num)
  have hϖ1 : ContDiffOn ℝ 1 ϖ Ω := hϖ_cd.of_le (by norm_num)
  have hω_cd : ContDiffOn ℝ 2 ω Ω := Real.contDiffOn_arcsin.comp hϖ_cd fun q hq ↦ by
    have h := (hsol.2.2.1 q hq).1; simp [ne_of_gt (show (-1 : ℝ) < ϖ q by linarith [h.1]),
      ne_of_lt h.2]
  have hω1 : ContDiffOn ℝ 1 ω Ω := hω_cd.of_le (by norm_num)
  have hIfn_cd : ContDiffOn ℝ 2 Ifn Ω :=
    (contDiffOn_charPotentialI hJ hJc hJ_pos hρ_cd hρ_mem hϖ₀).comp hϖ_cd hϖ_J
  have hW_cd : ContDiffOn ℝ 1 W Ω := contDiffOn_dirDerivPlus hΩ hθ1 hω1 hIfn_cd
  have hZ_cd : ContDiffOn ℝ 1 Z Ω := contDiffOn_dirDerivMinus hΩ hθ1 hω1 hIfn_cd
  have hI_eqs := (charSystem_iff_I_eqs hΩ hJ hJc hJ_pos hρ_cd.continuousOn hρ_mem hϖ₀
    hθ1 hϖ1 (fun q hq ↦ ⟨(hsol.2.2.1 q hq).1, hϖ_J q hq⟩)).mp hsol
  have hϖp := (hsol.2.2.1 p hp).1
  have hsinω : Real.sin (ω p) = ϖ p := Real.sin_arcsin (by linarith [hϖp.1]) hϖp.2.le
  have hcosω : Real.cos (ω p) = Real.sqrt (1 - ϖ p ^ 2) := Real.cos_arcsin (ϖ p)
  have hcosω_ne : Real.cos (ω p) ≠ 0 :=
    hcosω.symm ▸ ne_of_gt (Real.sqrt_pos.mpr (by nlinarith [hϖp.1, hϖp.2]))
  have hsin2_eq := Real.sin_two_mul (ω p)
  have hsin2_ne : Real.sin (2 * ω p) ≠ 0 := by
    rw [hsin2_eq]
    exact mul_ne_zero (mul_ne_zero two_ne_zero (hsinω.symm ▸ ne_of_gt hϖp.1)) hcosω_ne
  have hdω_rel : ∀ φ : ℝ × ℝ → ℝ,
      dirDeriv φ ω p = 2 * K * Real.sin (ω p) / Real.cos (ω p) * dirDeriv φ Ifn p := fun φ ↦ by
    have harc := Real.hasDerivAt_arcsin (by linarith [hϖp.1]) (ne_of_lt hϖp.2)
    rw [dirDeriv_comp_hasDerivAt hΩ hϖ1 hp harc,
      dirDeriv_varpi_eq_mul_dirDeriv_I hΩ hJ hJc hJ_pos hρ_cd.continuousOn hρ_mem hϖ₀ hϖ1 hp
        (hϖ_J p hp), hsinω, hcosω]
    dsimp only [K, Ifn]
    field_simp [ne_of_gt (enthalpy_pos eos (hρ_mem _ (hϖ_J p hp))),
      ne_of_gt (magnetoAcousticSpeedSq_pos eos (hρ_mem _ (hϖ_J p hp))),
      hcosω ▸ hcosω_ne]; ring
  set L := 1 + K / Real.cos (ω p) ^ 2
  have hdα_m : dirDerivMinus θ ω (fun q ↦ θ q + ω q) p = Real.sin (2 * ω p) * (L * Z p) := by
    rw [dirDerivMinus_def, dirDeriv_add hΩ hθ1 hω1 hp, ← dirDerivMinus_def,
      show dirDerivMinus θ ω θ p = Real.sin (2 * ω p) * Z p by linarith [hI_eqs.2 p hp],
      hdω_rel, hsin2_eq]
    dsimp only [L, Z, Ifn]; rw [charVarZ_def, dirDerivMinus_def]; field_simp [hcosω_ne]; ring
  have hdβ_p : dirDerivPlus θ ω (fun q ↦ θ q - ω q) p = -(Real.sin (2 * ω p) * (L * W p)) := by
    rw [dirDerivPlus_def, dirDeriv_sub hΩ hθ1 hω1 hp, ← dirDerivPlus_def,
      show dirDerivPlus θ ω θ p = -(Real.sin (2 * ω p) * W p) by linarith [hI_eqs.1 p hp],
      hdω_rel, hsin2_eq]
    dsimp only [L, W, Ifn]; rw [charVarW_def, dirDerivPlus_def]; field_simp [hcosω_ne]; ring
  have hEqA : dirDerivMinus θ ω W p - dirDerivPlus θ ω Z p = L * (W p ^ 2 - Z p ^ 2) := by
    have hcomm := dirDeriv_commutator hΩ hIfn_cd hθ1 hω1 hp hsin2_ne
    have hW_eq : dirDerivPlus θ ω Ifn p = W p := (charVarW_def _ _ _ _ _ _).symm
    have hZ_eq : dirDerivMinus θ ω Ifn p = Z p := (charVarZ_def _ _ _ _ _ _).symm
    change dirDerivMinus θ ω (dirDerivPlus θ ω Ifn) p -
      dirDerivPlus θ ω (dirDerivMinus θ ω Ifn) p = _
    rw [hcomm, hdα_m, hdβ_p, hW_eq, hZ_eq]
    field_simp [hsin2_ne]; ring
  have hsin2_cd : ContDiffOn ℝ 1 (fun q ↦ Real.sin (2 * ω q)) Ω :=
    Real.contDiff_sin.comp_contDiffOn (contDiffOn_const.mul hω1)
  have hEqθp : EqOn (dirDerivPlus θ ω θ) (fun q ↦ -(Real.sin (2 * ω q) * W q)) Ω :=
    fun q hq ↦ by linarith [hI_eqs.1 q hq]
  have hEqθm : EqOn (dirDerivMinus θ ω θ) (fun q ↦ Real.sin (2 * ω q) * Z q) Ω :=
    fun q hq ↦ by linarith [hI_eqs.2 q hq]
  have hd_sin2 : ∀ φ : ℝ × ℝ → ℝ,
      dirDeriv φ (fun q ↦ Real.sin (2 * ω q)) p = 2 * Real.cos (2 * ω p) * dirDeriv φ ω p :=
    fun φ ↦ dirDeriv_comp_hasDerivAt hΩ hω1 hp
      (((Real.hasDerivAt_sin (2 * ω p)).comp (ω p)
        ((hasDerivAt_id (ω p)).const_mul 2)).congr_deriv (by ring))
  have hEqB : dirDerivMinus θ ω W p + dirDerivPlus θ ω Z p = L * (W p ^ 2 + Z p ^ 2) +
      2 * (1 - K / Real.cos (ω p) ^ 2) * Real.cos (2 * ω p) * (W p * Z p) := by
    have hcomm := dirDeriv_commutator hΩ hθ_cd hθ1 hω1 hp hsin2_ne
    have hlhs : dirDerivMinus θ ω (dirDerivPlus θ ω θ) p -
        dirDerivPlus θ ω (dirDerivMinus θ ω θ) p =
        -(Real.sin (2 * ω p) * (dirDerivMinus θ ω W p + dirDerivPlus θ ω Z p) +
          Real.sin (2 * ω p) *
            (4 * K * Real.cos (2 * ω p) / Real.cos (ω p) ^ 2 * (W p * Z p))) := by
      have hW_eq : dirDeriv (fun q ↦ θ q + ω q) Ifn p = W p := by
        rw [← dirDerivPlus_def, ← charVarW_def]
      have hZ_eq : dirDeriv (fun q ↦ θ q - ω q) Ifn p = Z p := by
        rw [← dirDerivMinus_def, ← charVarZ_def]
      rw [dirDerivMinus_def, dirDeriv_congrOn hΩ hp hEqθp, dirDeriv_neg,
        dirDeriv_mul hΩ hsin2_cd hW_cd hp, hd_sin2, dirDerivPlus_def,
        dirDeriv_congrOn hΩ hp hEqθm, dirDeriv_mul hΩ hsin2_cd hZ_cd hp, hd_sin2,
        hdω_rel, hdω_rel, hW_eq, hZ_eq, ← dirDerivMinus_def, ← dirDerivPlus_def, hsin2_eq]
      field_simp [hcosω_ne]; ring
    have hrhs : ((Real.cos (2 * ω p) * dirDerivMinus θ ω (fun q ↦ θ q + ω q) p -
            dirDerivPlus θ ω (fun q ↦ θ q - ω q) p) * dirDerivPlus θ ω θ p -
          (dirDerivMinus θ ω (fun q ↦ θ q + ω q) p -
            Real.cos (2 * ω p) * dirDerivPlus θ ω (fun q ↦ θ q - ω q) p) *
            dirDerivMinus θ ω θ p) / Real.sin (2 * ω p) =
        -(Real.sin (2 * ω p) * L *
          (W p ^ 2 + Z p ^ 2 + 2 * Real.cos (2 * ω p) * (W p * Z p))) := by
      rw [hdα_m, hdβ_p, hEqθp hp, hEqθm hp]; field_simp [hsin2_ne]; ring
    rw [hlhs, hrhs] at hcomm
    have hL : 2 * L - 4 * K / Real.cos (ω p) ^ 2 = 2 * (1 - K / Real.cos (ω p) ^ 2) := by
      dsimp only [L]; ring
    have hmul : Real.sin (2 * ω p) * (dirDerivMinus θ ω W p + dirDerivPlus θ ω Z p -
        (L * (W p ^ 2 + Z p ^ 2) +
          2 * (1 - K / Real.cos (ω p) ^ 2) * Real.cos (2 * ω p) * (W p * Z p))) = 0 := by
      linear_combination -hcomm - Real.sin (2 * ω p) * Real.cos (2 * ω p) * (W p * Z p) * hL
    linarith [(mul_eq_zero.mp hmul).resolve_left hsin2_ne]
  refine ⟨?_, ?_⟩
  · have hW : dirDerivMinus θ ω W p =
        L * W p ^ 2 + (1 - K / Real.cos (ω p) ^ 2) * Real.cos (2 * ω p) * (W p * Z p) := by
      linear_combination (hEqA + hEqB) / 2
    rw [hW]; dsimp only [L]; ring
  · have hZ : dirDerivPlus θ ω Z p =
        L * Z p ^ 2 + (1 - K / Real.cos (ω p) ^ 2) * Real.cos (2 * ω p) * (W p * Z p) := by
      linear_combination (hEqB - hEqA) / 2
    rw [hZ]; dsimp only [L]; ring

/-- Second-order characteristic decomposition for `W = ∂̄_+ I` in `F₁`-form. -/
theorem charDecomp_W_eq_230 :
    let ω := fun q ↦ Real.arcsin (ϖ q)
    let W := charVarW eos ρOfVarpi ϖ₀ θ ϖ; let Z := charVarZ eos ρOfVarpi ϖ₀ θ ϖ
    dirDerivMinus θ ω W p = W p * (W p + Z p * Real.cos (2 * ω p) +
      eosF1 eos (ρOfVarpi (ϖ p)) (ϖ p) /
        (4 * enthalpy eos (ρOfVarpi (ϖ p)) ^ 2 * magnetoAcousticSpeedSq eos (ρOfVarpi (ϖ p)) *
          Real.cos (ω p) ^ 2) * (W p - Z p * Real.cos (2 * ω p))) := by
  simpa [div_div] using
    (charDecomp_both_230 hΩ hJ hJc hJ_pos hρ_cd hρ_mem hϖ₀ hθ_cd hϖ_cd hϖ_J hsol hp).1

/-- Second-order characteristic decomposition for `Z = ∂̄_- I` in `F₁`-form. -/
theorem charDecomp_Z_eq_230 :
    let ω := fun q ↦ Real.arcsin (ϖ q)
    let W := charVarW eos ρOfVarpi ϖ₀ θ ϖ; let Z := charVarZ eos ρOfVarpi ϖ₀ θ ϖ
    dirDerivPlus θ ω Z p = Z p * (Z p + W p * Real.cos (2 * ω p) +
      eosF1 eos (ρOfVarpi (ϖ p)) (ϖ p) /
        (4 * enthalpy eos (ρOfVarpi (ϖ p)) ^ 2 * magnetoAcousticSpeedSq eos (ρOfVarpi (ϖ p)) *
          Real.cos (ω p) ^ 2) * (Z p - W p * Real.cos (2 * ω p))) := by
  simpa [div_div] using
    (charDecomp_both_230 hΩ hJ hJc hJ_pos hρ_cd hρ_mem hϖ₀ hθ_cd hϖ_cd hϖ_J hsol hp).2

omit hΩ hJ hJc hJ_pos hρ_cd hϖ₀ hθ_cd hϖ_cd in
private lemma charDecomp_231_step {a b : ℝ} :
    let ω := Real.arcsin (ϖ p)
    let K := eosF1 eos (ρOfVarpi (ϖ p)) (ϖ p) /
      (4 * enthalpy eos (ρOfVarpi (ϖ p)) ^ 2 * magnetoAcousticSpeedSq eos (ρOfVarpi (ϖ p)))
    a * (a + b * Real.cos (2 * ω) + K / Real.cos ω ^ 2 * (a - b * Real.cos (2 * ω))) =
      a / Real.cos ω ^ 2 * (a + b * Real.cos (2 * ω) ^ 2 +
        eosCoeffB eos (ρOfVarpi (ϖ p)) * (a - b * Real.cos (2 * ω))) := by
  intro ω K; have hϖp := (hsol.2.2.1 p hp).1
  have hK : K = eosCoeffB eos (ρOfVarpi (ϖ p)) + Real.sin ω ^ 2 := by
    dsimp only [K, ω]
    rw [eosF1_div_eq eos (hρ_mem _ (hϖ_J p hp)),
      Real.sin_arcsin (by linarith [hϖp.1]) hϖp.2.le]
  rw [hK]; exact charDecomp_230_to_231 (by
    rw [Real.cos_arcsin]; exact ne_of_gt (Real.sqrt_pos.mpr (by nlinarith [hϖp.1, hϖp.2])))

/-- Second-order characteristic decomposition for `W = ∂̄_+ I` in `B(ρ)`-form. -/
theorem charDecomp_W_eq_231 :
    let ω := fun q ↦ Real.arcsin (ϖ q)
    let W := charVarW eos ρOfVarpi ϖ₀ θ ϖ; let Z := charVarZ eos ρOfVarpi ϖ₀ θ ϖ
    dirDerivMinus θ ω W p = W p / Real.cos (ω p) ^ 2 *
      (W p + Z p * Real.cos (2 * ω p) ^ 2 +
        eosCoeffB eos (ρOfVarpi (ϖ p)) * (W p - Z p * Real.cos (2 * ω p))) :=
  (charDecomp_both_230 hΩ hJ hJc hJ_pos hρ_cd hρ_mem hϖ₀ hθ_cd hϖ_cd hϖ_J hsol hp).1.trans
    (charDecomp_231_step hρ_mem hϖ_J hsol hp)

/-- Second-order characteristic decomposition for `Z = ∂̄_- I` in `B(ρ)`-form. -/
theorem charDecomp_Z_eq_231 :
    let ω := fun q ↦ Real.arcsin (ϖ q)
    let W := charVarW eos ρOfVarpi ϖ₀ θ ϖ; let Z := charVarZ eos ρOfVarpi ϖ₀ θ ϖ
    dirDerivPlus θ ω Z p = Z p / Real.cos (ω p) ^ 2 *
      (Z p + W p * Real.cos (2 * ω p) ^ 2 +
        eosCoeffB eos (ρOfVarpi (ϖ p)) * (Z p - W p * Real.cos (2 * ω p))) :=
  (charDecomp_both_230 hΩ hJ hJc hJ_pos hρ_cd hρ_mem hϖ₀ hθ_cd hϖ_cd hϖ_J hsol hp).2.trans
    (charDecomp_231_step hρ_mem hϖ_J hsol hp)

end SecondOrderDecomp

/-- Non-vacuity witness: on the magnetized quadratic EOS sonic branch at `ρ_s = 1/2`, there exists
a `C²` sonic branch `ρOfVarpi` and a uniform supersonic state satisfying `IsCharSystemSol`. -/
theorem isCharSystemSol_uniform_witness :
    ∃ η ∈ Set.Ioo (0 : ℝ) 1, ∃ ρOfVarpi : ℝ → ℝ,
      ContDiffOn ℝ 2 ρOfVarpi (Set.Ioo (1 - η) (1 + η)) ∧
      IsCharSystemSol quadraticEOS_magnetized ρOfVarpi
        (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1) (fun _ ↦ 0) (fun _ ↦ 1 - η / 2) := by
  have hρs : (1 / 2 : ℝ) ∈ Set.Ioo 0 quadraticEOS_magnetized.ρMax := by
    rw [quadraticEOS_magnetized_def, quadraticEOS_ρMax]; constructor <;> norm_num
  obtain ⟨η, hη, ρOfVarpi, hcd, -, -, hprop⟩ :=
    exists_sonic_rho_of_varpi quadraticEOS_magnetized hρs
  refine ⟨η, hη, ρOfVarpi, hcd, contDiffOn_const, contDiffOn_const,
    fun _ _ ↦ ⟨⟨by linarith [hη.2], by linarith [hη.1]⟩,
      (hprop _ ⟨by linarith [hη.1], by linarith [hη.1]⟩).1⟩,
    fun _ _ ↦ by simp [dirDerivPlus_def], fun _ _ ↦ by simp [dirDerivMinus_def]⟩

end Papers.arxiv_2306_13974
