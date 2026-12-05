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
public import Papers.arxiv_2306_13974.CharacteristicDecomp
public import Papers.arxiv_2306_13974.CharacteristicFrame
public import Papers.arxiv_2306_13974.RelativisticMHD

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.ContinuousOn
import Mathlib.Topology.Order.Compact

/-!
# Boundary Data and Partial Hodograph Reduction

Sonic and positive-characteristic boundary data for `(W, Z)`, partial hodograph map
`(x, y) ↦ (t, r) = (cos ω, θ)`, Lemma 4.1 (`r = r̄(t)`), and reduction of `(2.31)` to `(4.5)`
(`arXiv:2306.13974v1`).

## Main declarations

* Section 3: `charInvariantQ`, `continuousOn_charCoeff`, `hasDerivAt_charInvariantQ`,
  `charCurve_riemann_invariant`, `charTraceB0`, `charVarW_along_posChar`, `sonicA0`, `sonicA1`,
  `charSystem_stream_normal_eqs`, `sonic_curve_boundary_WZ`, `sonic_curve_boundary_Wt`.
* Section 4.1: `hodographCoeffC1`, `hodographCoeffC2`, `hodographLam`, `hodographBarR`,
  `hodographF_add_sq_eq`, `hodograph_inv_two_t_add_c1`, `hodograph_c2_sub_two_c1`,
  `hasDerivWithinAt_hodographBarR`, `hasDerivAt_hodographBarR`, `continuousOn_hodographBarR`,
  `contDiffOn_hodographBarR`, `le_hodographBarR`, `hodograph_jacobian_eq_43`,
  `dirDeriv_comp_hodograph_eq_44`, `lemma_4_1_posChar_hodograph`,
  `charDecomp_to_hodograph_4_5`, `charInvariantQ_along_barR`.

## Source correspondence & errata

`main.tex` (`arXiv:2306.13974v1`): Sec. 3 (`3.1`–`3.6`) and
Sec. 4.1 (`4.1`–`4.11`, Lemma 4.1). Line 586 omits a factor `2` in `∂̄₀ ϖ|_{BC}` (canceling with
`1 / (2 F(0))` in `(4.9)` to yield `â₁`).
-/

public section

noncomputable section

namespace Papers.arxiv_2306_13974

open Filter MeasureTheory Set Topology
open scoped Interval

/-! ### 1. Section 3: Sonic and Characteristic Boundary Data -/

/-- Characteristic Riemann-invariant integral `Q(ϖ) = ∫ s in ϖ₀..ϖ, charCoeff eos ρOfVarpi s`. -/
def charInvariantQ (eos : EquationOfState) (ρOfVarpi : ℝ → ℝ) (ϖ₀ ϖ : ℝ) : ℝ :=
  ∫ s in ϖ₀..ϖ, charCoeff eos ρOfVarpi s
/-- Boundary trace `b̃₀` of `W` along the positive characteristic `x = ψ(y)` (eq `3.3`). -/
def charTraceB0 (eos : EquationOfState) (ρOfVarpi : ℝ → ℝ) (ψ' ϖt ϖt' : ℝ) : ℝ :=
  2 * enthalpy eos (ρOfVarpi ϖt) ^ 2 * magnetoAcousticSpeedSq eos (ρOfVarpi ϖt) * ϖt' /
    (ϖt * eosF1 eos (ρOfVarpi ϖt) ϖt * Real.sqrt (1 + ψ' ^ 2))
/-- Sonic-curve boundary datum `â₀ = θh' / (2 (φ' sin θh + cos θh))` (eq `3.5`). -/
def sonicA0 (φ' θh θh' : ℝ) : ℝ := θh' / (2 * (φ' * Real.sin θh + Real.cos θh))
/-- Sonic-curve derivative datum `â₁ = â₀ (φ' cos θh - sin θh) / (cos θh + φ' sin θh)` (`4.10`). -/
def sonicA1 (φ' θh θh' : ℝ) : ℝ :=
  sonicA0 φ' θh θh' * (φ' * Real.cos θh - Real.sin θh) / (Real.cos θh + φ' * Real.sin θh)

theorem charInvariantQ_def (eos : EquationOfState) (ρOfVarpi : ℝ → ℝ) (ϖ₀ ϖ : ℝ) :
    charInvariantQ eos ρOfVarpi ϖ₀ ϖ = ∫ s in ϖ₀..ϖ, charCoeff eos ρOfVarpi s := by rfl
theorem charTraceB0_def (eos : EquationOfState) (ρOfVarpi : ℝ → ℝ) (ψ' ϖt ϖt' : ℝ) :
    charTraceB0 eos ρOfVarpi ψ' ϖt ϖt' = 2 * enthalpy eos (ρOfVarpi ϖt) ^ 2 *
      magnetoAcousticSpeedSq eos (ρOfVarpi ϖt) * ϖt' /
        (ϖt * eosF1 eos (ρOfVarpi ϖt) ϖt * Real.sqrt (1 + ψ' ^ 2)) := by rfl
theorem sonicA0_def (φ' θh θh' : ℝ) :
    sonicA0 φ' θh θh' = θh' / (2 * (φ' * Real.sin θh + Real.cos θh)) := by rfl
theorem sonicA1_def (φ' θh θh' : ℝ) :
    sonicA1 φ' θh θh' = sonicA0 φ' θh θh' * (φ' * Real.cos θh - Real.sin θh) /
      (Real.cos θh + φ' * Real.sin θh) := by rfl
@[simp] theorem charInvariantQ_self (eos : EquationOfState) (ρOfVarpi : ℝ → ℝ) (ϖ₀ : ℝ) :
    charInvariantQ eos ρOfVarpi ϖ₀ ϖ₀ = 0 := by simp [charInvariantQ_def]

/-- Continuity of `charCoeff eos ρOfVarpi` on any admissible set `J` (including `ϖ = 1`). -/
theorem continuousOn_charCoeff {eos : EquationOfState} {ρOfVarpi : ℝ → ℝ} {J : Set ℝ}
    (hρ_cont : ContinuousOn ρOfVarpi J) (hρ_mem : ∀ s ∈ J, ρOfVarpi s ∈ Ioo 0 eos.ρMax) :
    ContinuousOn (charCoeff eos ρOfVarpi) J := by
  have hi := (contDiffOn_enthalpy eos).continuousOn.comp hρ_cont hρ_mem
  have hw2 := (contDiffOn_magnetoAcousticSpeedSq eos).continuousOn.comp hρ_cont hρ_mem
  have hF1 : ContinuousOn (fun s ↦ eosF1 eos (ρOfVarpi s) s) J := by
    rw [show (fun s ↦ eosF1 eos (ρOfVarpi s) s) = fun s ↦ 2 * totalEnthalpy eos (ρOfVarpi s) *
        eosWeightD eos (ρOfVarpi s) * lorentzFactor (magnetoAcousticSpeed eos (ρOfVarpi s)) ^ 2 *
          eosFactorF eos (ρOfVarpi s) + 4 * enthalpy eos (ρOfVarpi s) ^ 2 *
          magnetoAcousticSpeedSq eos (ρOfVarpi s) * s ^ 2 by ext s; exact eosF1_def ..]
    exact (((((continuousOn_const.mul ((contDiffOn_totalEnthalpy eos).continuousOn.comp hρ_cont
      hρ_mem)).mul ((contDiffOn_eosWeightD eos).continuousOn.comp hρ_cont hρ_mem)).mul
      (((contDiffOn_lorentzFactor_sound eos).continuousOn.comp hρ_cont hρ_mem).pow 2)).mul
      ((contDiffOn_eosFactorF eos).continuousOn.comp hρ_cont hρ_mem))).add
      (((continuousOn_const.mul (hi.pow 2)).mul hw2).mul (continuousOn_id.pow 2))
  rw [show charCoeff eos ρOfVarpi = fun s ↦ 4 * enthalpy eos (ρOfVarpi s) ^ 2 *
      magnetoAcousticSpeedSq eos (ρOfVarpi s) * Real.sqrt (1 - s ^ 2) /
        eosF1 eos (ρOfVarpi s) s by ext s; exact charCoeff_def ..]
  exact (((continuousOn_const.mul (hi.pow 2)).mul hw2).mul
    (Real.continuous_sqrt.comp (continuous_const.sub (continuous_pow 2))).continuousOn).div hF1
    fun s hs ↦ ne_of_gt (eosF1_pos eos (hρ_mem s hs) s)

/-- Derivative of `charInvariantQ`: `Q'(ϖ) = charCoeff eos ρOfVarpi ϖ` on an open convex `J`. -/
theorem hasDerivAt_charInvariantQ {eos : EquationOfState} {ρOfVarpi : ℝ → ℝ} {J : Set ℝ}
    (hJ : IsOpen J) (hJc : Convex ℝ J) (hρ_cont : ContinuousOn ρOfVarpi J)
    (hρ_mem : ∀ s ∈ J, ρOfVarpi s ∈ Ioo 0 eos.ρMax) {ϖ₀ ϖ : ℝ} (hϖ₀ : ϖ₀ ∈ J) (hϖ : ϖ ∈ J) :
    HasDerivAt (charInvariantQ eos ρOfVarpi ϖ₀) (charCoeff eos ρOfVarpi ϖ) ϖ := by
  have hc := continuousOn_charCoeff hρ_cont hρ_mem
  exact intervalIntegral.integral_hasDerivAt_right
    (hc.mono (hJc.ordConnected.uIcc_subset hϖ₀ hϖ)).intervalIntegrable
    (hc.stronglyMeasurableAtFilter hJ ϖ hϖ) (hc.continuousAt (hJ.mem_nhds hϖ))

section CharCurve

variable {eos : EquationOfState} {ρOfVarpi : ℝ → ℝ} {Ω : Set (ℝ × ℝ)} {J : Set ℝ}
variable (hΩ : IsOpen Ω) (hJ : IsOpen J) (hJc : Convex ℝ J)
variable (hρ_cont : ContinuousOn ρOfVarpi J) (hρ_mem : ∀ s ∈ J, ρOfVarpi s ∈ Ioo 0 eos.ρMax)
variable {ϖ₀ : ℝ} (hϖ₀ : ϖ₀ ∈ J) {θ ϖ : ℝ × ℝ → ℝ} {ψ : ℝ → ℝ} {y ψ' : ℝ}
variable (hp : (ψ y, y) ∈ Ω) (hϖJ : ϖ (ψ y, y) ∈ J) (hψ : HasDerivAt ψ ψ' y)
variable (htan : ψ' * Real.sin (θ (ψ y, y) + Real.arcsin (ϖ (ψ y, y))) =
  Real.cos (θ (ψ y, y) + Real.arcsin (ϖ (ψ y, y))))
include hΩ hJ hJc hρ_cont hρ_mem hϖ₀ hp hϖJ hψ htan

/-- Along a positive characteristic `x = ψ(y)` for a `C¹` solution of `IsCharSystemSol`,
`θ̃'(y) = -charCoeff(ϖ̃(y)) * ϖ̃'(y)` (`3.3a`) and `d/dy [θ̃(y) + Q(ϖ̃(y))] = 0` (`3.2`). -/
theorem charCurve_riemann_invariant (hsol : IsCharSystemSol eos ρOfVarpi Ω θ ϖ)
    (hsin : Real.sin (θ (ψ y, y) + Real.arcsin (ϖ (ψ y, y))) ≠ 0) :
    let θt := fun s ↦ θ (ψ s, s); let ϖt := fun s ↦ ϖ (ψ s, s)
    let ϖt' := ψ' * partialFst ϖ (ψ y, y) + partialSnd ϖ (ψ y, y)
    HasDerivAt ϖt ϖt' y ∧ HasDerivAt θt (-charCoeff eos ρOfVarpi (ϖt y) * ϖt') y ∧
      HasDerivAt (fun s ↦ θt s + charInvariantQ eos ρOfVarpi ϖ₀ (ϖt s)) 0 y := by
  intro θt ϖt ϖt'; obtain ⟨hθ_cd, hϖ_cd, -, hp_eq, -⟩ := (isCharSystemSol_iff ..).mp hsol
  have hθd : HasDerivAt θt (ψ' * partialFst θ (ψ y, y) + partialSnd θ (ψ y, y)) y := by
    simpa [θt, smul_eq_mul] using hasDerivAt_comp_curve hΩ hθ_cd hp hψ (hasDerivAt_id y)
  have hϖd : HasDerivAt ϖt ϖt' y := by
    simpa [ϖt, ϖt', smul_eq_mul] using hasDerivAt_comp_curve hΩ hϖ_cd hp hψ (hasDerivAt_id y)
  have hrel : ψ' * partialFst θ (ψ y, y) + partialSnd θ (ψ y, y) =
      -charCoeff eos ρOfVarpi (ϖt y) * ϖt' := by
    have heq := hp_eq (ψ y, y) hp; simp only [dirDerivPlus_def, dirDeriv_def] at heq
    linarith [(mul_eq_zero.mp (show Real.sin (θ (ψ y, y) + Real.arcsin (ϖ (ψ y, y))) *
      (ψ' * partialFst θ (ψ y, y) + partialSnd θ (ψ y, y) +
        charCoeff eos ρOfVarpi (ϖt y) * ϖt') = 0 by
      dsimp only [ϖt, ϖt']; linear_combination heq + (partialFst θ (ψ y, y) +
        charCoeff eos ρOfVarpi (ϖ (ψ y, y)) * partialFst ϖ (ψ y, y)) * htan)).resolve_left hsin]
  have hθd' := hrel ▸ hθd
  have hQd : HasDerivAt (fun s ↦ charInvariantQ eos ρOfVarpi ϖ₀ (ϖt s))
      (charCoeff eos ρOfVarpi (ϖt y) * ϖt') y := by
    simpa [Function.comp_def] using
      (hasDerivAt_charInvariantQ hJ hJc hρ_cont hρ_mem hϖ₀ hϖJ).comp y hϖd
  exact ⟨hϖd, hθd', (hθd'.fun_add hQd).congr_deriv (by ring)⟩

/-- Along a positive characteristic `x = ψ(y)` with `sin(θ + ω) > 0`, `charVarW = charTraceB0`. -/
theorem charVarW_along_posChar (hJ_pos : ∀ s ∈ J, 0 < s) (hϖ_cd : ContDiffOn ℝ 1 ϖ Ω)
    {ϖt' : ℝ} (hϖt : HasDerivAt (fun s ↦ ϖ (ψ s, s)) ϖt' y)
    (hsin : 0 < Real.sin (θ (ψ y, y) + Real.arcsin (ϖ (ψ y, y)))) :
    charVarW eos ρOfVarpi ϖ₀ θ ϖ (ψ y, y) = charTraceB0 eos ρOfVarpi ψ' (ϖ (ψ y, y)) ϖt' := by
  set α := θ (ψ y, y) + Real.arcsin (ϖ (ψ y, y))
  have hϖt_eq := hϖt.unique (by
    simpa [smul_eq_mul] using hasDerivAt_comp_curve hΩ hϖ_cd hp hψ (hasDerivAt_id y))
  have hsqrt : Real.sqrt (1 + ψ' ^ 2) = (Real.sin α)⁻¹ := by
    rw [eq_div_of_mul_eq hsin.ne' htan, show 1 + (Real.cos α / Real.sin α) ^ 2 = (Real.sin α)⁻¹ ^ 2
      by field_simp [hsin.ne']; linarith [Real.sin_sq_add_cos_sq α],
      Real.sqrt_sq (inv_nonneg.mpr hsin.le)]
  have hdp : dirDerivPlus θ (fun q ↦ Real.arcsin (ϖ q)) ϖ (ψ y, y) =
      ϖt' / Real.sqrt (1 + ψ' ^ 2) := by
    rw [dirDerivPlus_def, dirDeriv_def, hsqrt, div_inv_eq_mul, hϖt_eq]
    linear_combination -partialFst ϖ (ψ y, y) * htan
  rw [charVarW_def, dirDerivPlus_def, dirDeriv_comp_hasDerivAt hΩ hϖ_cd hp
    (hasDerivAt_charPotentialI hJ hJc hJ_pos hρ_cont hρ_mem hϖ₀ hϖJ),
    ← dirDerivPlus_def, hdp, charTraceB0_def]; ring

end CharCurve

/-- Streamline-normal form of `IsCharSystemSol`: `∂̄₀ θ + (4 i² w² ϖ / F₁) ∂̄_⊥ ϖ = 0` and
`ϖ ∂̄_⊥ θ + (4 i² w² (1 - ϖ²) / F₁) ∂̄₀ ϖ = 0`. -/
theorem charSystem_stream_normal_eqs {eos : EquationOfState} {ρOfVarpi : ℝ → ℝ}
    {Ω : Set (ℝ × ℝ)} {θ ϖ : ℝ × ℝ → ℝ} (hsol : IsCharSystemSol eos ρOfVarpi Ω θ ϖ)
    {p : ℝ × ℝ} (hp : p ∈ Ω) :
    dirDerivStream θ θ p + 4 * enthalpy eos (ρOfVarpi (ϖ p)) ^ 2 *
        magnetoAcousticSpeedSq eos (ρOfVarpi (ϖ p)) * ϖ p / eosF1 eos (ρOfVarpi (ϖ p)) (ϖ p) *
        dirDerivNormal θ ϖ p = 0 ∧
      ϖ p * dirDerivNormal θ θ p + 4 * enthalpy eos (ρOfVarpi (ϖ p)) ^ 2 *
        magnetoAcousticSpeedSq eos (ρOfVarpi (ϖ p)) * (1 - ϖ p ^ 2) /
          eosF1 eos (ρOfVarpi (ϖ p)) (ϖ p) * dirDerivStream θ ϖ p = 0 := by
  obtain ⟨-, -, hmem, hp1a, hp2a⟩ := (isCharSystemSol_iff ..).mp hsol
  have hϖ := (hmem p hp).1; set ω := fun q ↦ Real.arcsin (ϖ q)
  have hsin : Real.sin (ω p) = ϖ p := Real.sin_arcsin (by linarith [hϖ.1]) hϖ.2.le
  have hcos : Real.cos (ω p) = Real.sqrt (1 - ϖ p ^ 2) := Real.cos_arcsin (ϖ p)
  have hsq : 0 < 1 - ϖ p ^ 2 := by nlinarith [hϖ.1, hϖ.2]
  have hadd := dirDerivPlus_add_dirDerivMinus θ ω θ p; rw [hcos] at hadd
  have hsub := dirDerivPlus_sub_dirDerivMinus θ ω ϖ p; rw [hsin] at hsub
  have hsubθ := dirDerivPlus_sub_dirDerivMinus θ ω θ p; rw [hsin] at hsubθ
  have haddϖ := dirDerivPlus_add_dirDerivMinus θ ω ϖ p; rw [hcos] at haddϖ
  have hp1 := hp1a p hp; have hp2 := hp2a p hp; rw [charCoeff_def] at hp1 hp2
  set c := 4 * enthalpy eos (ρOfVarpi (ϖ p)) ^ 2 *
    magnetoAcousticSpeedSq eos (ρOfVarpi (ϖ p)) / eosF1 eos (ρOfVarpi (ϖ p)) (ϖ p)
  refine ⟨(mul_eq_zero.mp (show 2 * Real.sqrt (1 - ϖ p ^ 2) * _ = 0 by
    linear_combination hp1 + hp2 - hadd - (c * Real.sqrt (1 - ϖ p ^ 2)) * hsub)).resolve_left
    (mul_ne_zero two_ne_zero (ne_of_gt (Real.sqrt_pos.mpr hsq))), ?_⟩
  have h2 : 2 * (ϖ p * dirDerivNormal θ θ p + 4 * enthalpy eos (ρOfVarpi (ϖ p)) ^ 2 *
      magnetoAcousticSpeedSq eos (ρOfVarpi (ϖ p)) * (1 - ϖ p ^ 2) /
        eosF1 eos (ρOfVarpi (ϖ p)) (ϖ p) * dirDerivStream θ ϖ p) = 0 := by
    linear_combination hp1 - hp2 - hsubθ - (c * Real.sqrt (1 - ϖ p ^ 2)) * haddϖ -
      (2 * c * dirDerivStream θ ϖ p) * Real.sq_sqrt hsq.le
  linarith

section SonicBoundary

variable {eos : EquationOfState} {ρOfVarpi : ℝ → ℝ} {Ω : Set (ℝ × ℝ)} {J : Set ℝ}
variable (hΩ : IsOpen Ω) (hJ : IsOpen J) (hJc : Convex ℝ J) (hJ_pos : ∀ s ∈ J, 0 < s)
variable (hρ_cont : ContinuousOn ρOfVarpi J) (hρ_mem : ∀ s ∈ J, ρOfVarpi s ∈ Ioo 0 eos.ρMax)
variable {ϖ₀ : ℝ} (hϖ₀ : ϖ₀ ∈ J) (h1J : (1 : ℝ) ∈ J) {θ ϖ : ℝ × ℝ → ℝ}
variable (hθ_cd : ContDiffOn ℝ 1 θ Ω) (hϖ_cd : ContDiffOn ℝ 1 ϖ Ω) {φ : ℝ → ℝ} {x φ' θh' : ℝ}
variable (hp : (x, φ x) ∈ Ω) (hφ : HasDerivAt φ φ' x)
variable (hθh : HasDerivAt (fun s ↦ θ (s, φ s)) θh' x)
variable (hϖ1 : ϖ (x, φ x) = 1) (hnorm : dirDerivNormal θ θ (x, φ x) = 0)
variable (hstream : dirDerivStream θ θ (x, φ x) + 4 * enthalpy eos (ρOfVarpi 1) ^ 2 *
  magnetoAcousticSpeedSq eos (ρOfVarpi 1) / eosF1 eos (ρOfVarpi 1) 1 *
    dirDerivNormal θ ϖ (x, φ x) = 0)
variable (hden : Real.cos (θ (x, φ x)) + φ' * Real.sin (θ (x, φ x)) ≠ 0)
include hΩ hJ hJc hJ_pos hρ_cont hρ_mem hϖ₀ h1J hθ_cd hϖ_cd hp hφ hθh hϖ1 hnorm hstream hden

/-- Sonic-curve boundary values of `θ_x`, `θ_y`, `∂̄₀ θ`, `W`, and `Z` along `y = φ(x)` (`3.5`). -/
theorem sonic_curve_boundary_WZ :
    let θh := θ (x, φ x)
    partialFst θ (x, φ x) = θh' * Real.cos θh / (Real.cos θh + φ' * Real.sin θh) ∧
      partialSnd θ (x, φ x) = θh' * Real.sin θh / (Real.cos θh + φ' * Real.sin θh) ∧
      dirDerivStream θ θ (x, φ x) = θh' / (Real.cos θh + φ' * Real.sin θh) ∧
      charVarW eos ρOfVarpi ϖ₀ θ ϖ (x, φ x) = -sonicA0 φ' θh θh' ∧
      charVarZ eos ρOfVarpi ϖ₀ θ ϖ (x, φ x) = sonicA0 φ' θh θh' := by
  intro θh
  have hden1 : Real.cos θh + φ' * Real.sin θh ≠ 0 := hden
  have hden2 : φ' * Real.sin θh + Real.cos θh ≠ 0 := by rwa [add_comm]
  have hch : partialFst θ (x, φ x) + φ' * partialSnd θ (x, φ x) = θh' := by
    linarith [hθh.unique (by simpa [smul_eq_mul] using hasDerivAt_comp_graph hΩ hθ_cd hp hφ)]
  rw [dirDerivNormal_eq] at hnorm
  have hθx : partialFst θ (x, φ x) = θh' * Real.cos θh / (Real.cos θh + φ' * Real.sin θh) := by
    rw [eq_div_iff hden1]; linear_combination Real.cos θh * hch - φ' * hnorm
  have hθy : partialSnd θ (x, φ x) = θh' * Real.sin θh / (Real.cos θh + φ' * Real.sin θh) := by
    rw [eq_div_iff hden1]; linear_combination Real.sin θh * hch + hnorm
  have hd0 : dirDerivStream θ θ (x, φ x) = θh' / (Real.cos θh + φ' * Real.sin θh) := by
    rw [dirDerivStream_def, dirDeriv_def, hθx, hθy]; change Real.cos θh * _ + Real.sin θh * _ = _
    field_simp [hden1]; linear_combination θh' * Real.cos_sq_add_sin_sq θh
  have hIn : dirDerivNormal θ (fun q ↦ charPotentialI eos ρOfVarpi ϖ₀ (ϖ q)) (x, φ x) =
      -sonicA0 φ' θh θh' := by
    rw [dirDerivNormal_def, dirDeriv_comp_hasDerivAt hΩ hϖ_cd hp
      (hasDerivAt_charPotentialI hJ hJc hJ_pos hρ_cont hρ_mem hϖ₀ (hϖ1.symm ▸ h1J)),
      ← dirDerivNormal_def, hϖ1, one_mul, sonicA0_def]
    have h2 : 2 * (2 * enthalpy eos (ρOfVarpi 1) ^ 2 * magnetoAcousticSpeedSq eos (ρOfVarpi 1) /
        eosF1 eos (ρOfVarpi 1) 1 * dirDerivNormal θ ϖ (x, φ x)) = -dirDerivStream θ θ (x, φ x) := by
      linear_combination hstream
    rw [hd0] at h2; field_simp [hden1, hden2] at h2 ⊢; rw [add_comm (φ' * Real.sin θh)]; exact h2
  refine ⟨hθx, hθy, hd0, ?_, ?_⟩
  · rw [charVarW_def, dirDerivPlus_def, dirDeriv_def, hϖ1, Real.arcsin_one]
    simpa [dirDerivNormal_def, dirDeriv_def] using hIn
  · rw [charVarZ_def, dirDerivMinus_def, dirDeriv_def, hϖ1, Real.arcsin_one,
      Real.cos_sub_pi_div_two, Real.sin_sub_pi_div_two]; rw [dirDerivNormal_eq] at hIn; linarith

/-- Sonic-curve boundary values of `ϖ_x`, `ϖ_y`, `∂̄₀ ϖ`, and `∂̄₀ (I ∘ ϖ) = â₁` (`4.9`–`4.10`). -/
theorem sonic_curve_boundary_Wt (hϖd : HasDerivAt (fun s ↦ ϖ (s, φ s)) 0 x) :
    let θh := θ (x, φ x); let F0 := eosHodographF eos (ρOfVarpi 1) 0
    partialFst ϖ (x, φ x) = 2 * sonicA0 φ' θh θh' * F0 * φ' / (Real.cos θh + φ' * Real.sin θh) ∧
      partialSnd ϖ (x, φ x) = -2 * sonicA0 φ' θh θh' * F0 / (Real.cos θh + φ' * Real.sin θh) ∧
      dirDerivStream θ ϖ (x, φ x) = 2 * sonicA0 φ' θh θh' * F0 *
        (φ' * Real.cos θh - Real.sin θh) / (Real.cos θh + φ' * Real.sin θh) ∧
      dirDerivStream θ (fun q ↦ charPotentialI eos ρOfVarpi ϖ₀ (ϖ q)) (x, φ x) =
        sonicA1 φ' θh θh' := by
  intro θh F0
  have hden1 : Real.cos θh + φ' * Real.sin θh ≠ 0 := hden
  have hden2 : φ' * Real.sin θh + Real.cos θh ≠ 0 := by rwa [add_comm]
  have hd0θ := (sonic_curve_boundary_WZ hΩ hJ hJc hJ_pos hρ_cont hρ_mem hϖ₀ h1J
    hθ_cd hϖ_cd hp hφ hθh hϖ1 hnorm hstream hden).2.2.1
  have hρ1 := hρ_mem 1 h1J; have hi_ne := ne_of_gt (enthalpy_pos eos hρ1)
  have hw_ne := ne_of_gt (magnetoAcousticSpeedSq_pos eos hρ1)
  have hF1_ne := ne_of_gt (eosF1_pos eos hρ1 1)
  have hF0_ne : F0 ≠ 0 := ne_of_gt (zero_lt_one.trans (one_lt_eosHodographF_at_zero eos hρ1))
  have hF0_mul : 4 * enthalpy eos (ρOfVarpi 1) ^ 2 * magnetoAcousticSpeedSq eos (ρOfVarpi 1) * F0 =
      eosF1 eos (ρOfVarpi 1) 1 := by
    have h := eosF1_div_eq eos hρ1 1
    dsimp only [F0]; rw [eosHodographF_at_zero]
    field_simp [hi_ne, hw_ne] at h ⊢; linarith
  have hnormϖ : -Real.sin θh * partialFst ϖ (x, φ x) + Real.cos θh * partialSnd ϖ (x, φ x) =
      -2 * F0 * sonicA0 φ' θh θh' := by
    rw [← dirDerivNormal_eq]
    rw [show dirDerivStream θ θ (x, φ x) = 2 * sonicA0 φ' θh θh' by
      rw [hd0θ, sonicA0_def]; field_simp [hden1, hden2]; ring] at hstream
    have h1 : eosF1 eos (ρOfVarpi 1) 1 * (2 * sonicA0 φ' θh θh') +
        4 * enthalpy eos (ρOfVarpi 1) ^ 2 * magnetoAcousticSpeedSq eos (ρOfVarpi 1) *
          dirDerivNormal θ ϖ (x, φ x) = 0 := by
      field_simp [hF1_ne] at hstream; linarith
    linarith [(mul_eq_zero.mp (show 4 * enthalpy eos (ρOfVarpi 1) ^ 2 *
      magnetoAcousticSpeedSq eos (ρOfVarpi 1) * (dirDerivNormal θ ϖ (x, φ x) +
        2 * F0 * sonicA0 φ' θh θh') = 0 by
      linear_combination h1 + 2 * sonicA0 φ' θh θh' * hF0_mul)).resolve_left (by positivity)]
  have hchϖ : partialFst ϖ (x, φ x) + φ' * partialSnd ϖ (x, φ x) = 0 := by
    linarith [hϖd.unique (by simpa [smul_eq_mul] using hasDerivAt_comp_graph hΩ hϖ_cd hp hφ)]
  have hϖx : partialFst ϖ (x, φ x) =
      2 * sonicA0 φ' θh θh' * F0 * φ' / (Real.cos θh + φ' * Real.sin θh) := by
    rw [eq_div_iff hden1]; linear_combination Real.cos θh * hchϖ - φ' * hnormϖ
  have hϖy : partialSnd ϖ (x, φ x) =
      -2 * sonicA0 φ' θh θh' * F0 / (Real.cos θh + φ' * Real.sin θh) := by
    rw [eq_div_iff hden1]; linear_combination Real.sin θh * hchϖ + hnormϖ
  have hd0ϖ : dirDerivStream θ ϖ (x, φ x) = 2 * sonicA0 φ' θh θh' * F0 *
      (φ' * Real.cos θh - Real.sin θh) / (Real.cos θh + φ' * Real.sin θh) := by
    rw [dirDerivStream_def, dirDeriv_def, hϖx, hϖy]; change Real.cos θh * _ + Real.sin θh * _ = _
    field_simp [hden1]; ring
  refine ⟨hϖx, hϖy, hd0ϖ, ?_⟩
  rw [dirDerivStream_def, dirDeriv_comp_hasDerivAt hΩ hϖ_cd hp
    (hasDerivAt_charPotentialI hJ hJc hJ_pos hρ_cont hρ_mem hϖ₀ (hϖ1.symm ▸ h1J)),
    ← dirDerivStream_def, hϖ1, one_mul, hd0ϖ, sonicA1_def, ← hF0_mul]
  field_simp [hi_ne, hw_ne, hden1, hF0_ne]; ring

end SonicBoundary

/-! ### 2. Section 4.1: Partial Hodograph Transformation and Lemma 4.1 -/

/-- Hodograph linear-system coefficient `c₁(t) = (B(ρ(t)) + 2 - t²) / (2 F(t))`. -/
def hodographCoeffC1 (eos : EquationOfState) (ρOfT : ℝ → ℝ) (t : ℝ) : ℝ :=
  (eosCoeffB eos (ρOfT t) + 2 - t ^ 2) / (2 * eosHodographF eos (ρOfT t) t)
/-- Hodograph linear-system coefficient `c₂(t) = (B(ρ(t)) + 2 (1 - t²)) / F(t)`. -/
def hodographCoeffC2 (eos : EquationOfState) (ρOfT : ℝ → ℝ) (t : ℝ) : ℝ :=
  (eosCoeffB eos (ρOfT t) + 2 * (1 - t ^ 2)) / eosHodographF eos (ρOfT t) t
/-- Positive characteristic speed `λ(t) = 2 t² √(1 - t²) / F(t)` in `(t, χ)`. -/
def hodographLam (eos : EquationOfState) (ρOfT : ℝ → ℝ) (t : ℝ) : ℝ :=
  2 * t ^ 2 * Real.sqrt (1 - t ^ 2) / eosHodographF eos (ρOfT t) t
/-- Positive characteristic curve `r̄(t) = r₂ + ∫ s in 0..t, s² √(1 - s²) / F(s)` (eq `4.7`). -/
def hodographBarR (eos : EquationOfState) (ρOfT : ℝ → ℝ) (r₂ t : ℝ) : ℝ :=
  r₂ + ∫ s in (0 : ℝ)..t, s ^ 2 * Real.sqrt (1 - s ^ 2) / eosHodographF eos (ρOfT s) s

theorem hodographCoeffC1_def (eos : EquationOfState) (ρOfT : ℝ → ℝ) (t : ℝ) :
    hodographCoeffC1 eos ρOfT t =
      (eosCoeffB eos (ρOfT t) + 2 - t ^ 2) / (2 * eosHodographF eos (ρOfT t) t) := by rfl
theorem hodographCoeffC2_def (eos : EquationOfState) (ρOfT : ℝ → ℝ) (t : ℝ) :
    hodographCoeffC2 eos ρOfT t =
      (eosCoeffB eos (ρOfT t) + 2 * (1 - t ^ 2)) / eosHodographF eos (ρOfT t) t := by rfl
theorem hodographLam_def (eos : EquationOfState) (ρOfT : ℝ → ℝ) (t : ℝ) :
    hodographLam eos ρOfT t =
      2 * t ^ 2 * Real.sqrt (1 - t ^ 2) / eosHodographF eos (ρOfT t) t := by rfl
theorem hodographBarR_def (eos : EquationOfState) (ρOfT : ℝ → ℝ) (r₂ t : ℝ) :
    hodographBarR eos ρOfT r₂ t = r₂ +
      ∫ s in (0 : ℝ)..t, s ^ 2 * Real.sqrt (1 - s ^ 2) / eosHodographF eos (ρOfT s) s := by rfl
@[simp] theorem hodographBarR_zero (eos : EquationOfState) (ρOfT : ℝ → ℝ) (r₂ : ℝ) :
    hodographBarR eos ρOfT r₂ 0 = r₂ := by simp [hodographBarR_def]

/-- Algebraic identity `F(ρ, t) + t² (B(ρ) + 2 - t²) = B(ρ) + 1`. -/
theorem hodographF_add_sq_eq (eos : EquationOfState) (ρ t : ℝ) :
    eosHodographF eos ρ t + t ^ 2 * (eosCoeffB eos ρ + 2 - t ^ 2) = eosCoeffB eos ρ + 1 := by
  rw [eosHodographF_def]; ring

/-- Linearization identity `1 / (2 t) + c₁(t) t = (B(ρ(t)) + 1) / (2 F(t) t)`. -/
theorem hodograph_inv_two_t_add_c1 (eos : EquationOfState) (ρOfT : ℝ → ℝ) {t : ℝ}
    (ht : t ≠ 0) (hF : eosHodographF eos (ρOfT t) t ≠ 0) :
    1 / (2 * t) + hodographCoeffC1 eos ρOfT t * t =
      (eosCoeffB eos (ρOfT t) + 1) / (2 * eosHodographF eos (ρOfT t) t * t) := by
  rw [hodographCoeffC1_def]; field_simp [ht, hF]
  linear_combination hodographF_add_sq_eq eos (ρOfT t) t

/-- Homogenization identity `c₂(t) - 2 c₁(t) = -t² / F(t)`. -/
theorem hodograph_c2_sub_two_c1 (eos : EquationOfState) (ρOfT : ℝ → ℝ) {t : ℝ}
    (hF : eosHodographF eos (ρOfT t) t ≠ 0) :
    hodographCoeffC2 eos ρOfT t - 2 * hodographCoeffC1 eos ρOfT t =
      -t ^ 2 / eosHodographF eos (ρOfT t) t := by
  rw [hodographCoeffC2_def, hodographCoeffC1_def]; field_simp [hF]; ring

section BarR

variable {eos : EquationOfState} {ρOfT : ℝ → ℝ} {r₂ δ : ℝ}
variable (hδ1 : δ < 1) (hρ_cont : ContinuousOn ρOfT (Icc 0 δ))
variable (hρ_mem : ∀ s ∈ Icc 0 δ, ρOfT s ∈ Ioo 0 eos.ρMax)
include hδ1 hρ_cont hρ_mem

private lemma continuousOn_hodographBarR_integrand :
    ContinuousOn (fun s ↦ s ^ 2 * Real.sqrt (1 - s ^ 2) / eosHodographF eos (ρOfT s) s)
      (Icc 0 δ) := by
  have hF : ContinuousOn (fun s ↦ eosHodographF eos (ρOfT s) s) (Icc 0 δ) := by
    rw [show (fun s ↦ eosHodographF eos (ρOfT s) s) = fun s ↦ (1 - s ^ 2) *
        (eosCoeffB eos (ρOfT s) + (1 - s ^ 2)) by ext s; exact eosHodographF_def ..]
    exact (continuousOn_const.sub (continuousOn_id.pow 2)).mul
      (((contDiffOn_eosCoeffB eos).continuousOn.comp hρ_cont hρ_mem).add
        (continuousOn_const.sub (continuousOn_id.pow 2)))
  exact ((continuousOn_id.pow 2).mul
    (Real.continuous_sqrt.comp (continuous_const.sub (continuous_pow 2))).continuousOn).div hF
    fun s hs ↦ ne_of_gt (eosHodographF_pos eos (hρ_mem s hs) (by nlinarith [hs.1, hs.2, hδ1]))

/-- Derivative of `hodographBarR` within `[0, δ]`. -/
theorem hasDerivWithinAt_hodographBarR {t : ℝ} (ht : t ∈ Icc 0 δ) :
    HasDerivWithinAt (hodographBarR eos ρOfT r₂)
      (t ^ 2 * Real.sqrt (1 - t ^ 2) / eosHodographF eos (ρOfT t) t) (Icc 0 δ) t := by
  have hc := continuousOn_hodographBarR_integrand hδ1 hρ_cont hρ_mem
  have : Fact (t ∈ Icc 0 δ) := ⟨ht⟩
  rw [show hodographBarR eos ρOfT r₂ = fun u ↦ r₂ + ∫ s in (0 : ℝ)..u,
      s ^ 2 * Real.sqrt (1 - s ^ 2) / eosHodographF eos (ρOfT s) s by
    ext u; exact hodographBarR_def ..]
  exact (intervalIntegral.integral_hasDerivWithinAt_right
    (hc.mono ((convex_Icc 0 δ).ordConnected.uIcc_subset
      ⟨le_rfl, ht.1.trans ht.2⟩ ht)).intervalIntegrable
    (hc.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc t) (hc t ht)).const_add r₂

/-- Interior derivative of `hodographBarR` on `(0, δ)`. -/
theorem hasDerivAt_hodographBarR {t : ℝ} (ht : t ∈ Ioo 0 δ) :
    HasDerivAt (hodographBarR eos ρOfT r₂)
      (t ^ 2 * Real.sqrt (1 - t ^ 2) / eosHodographF eos (ρOfT t) t) t :=
  (hasDerivWithinAt_hodographBarR hδ1 hρ_cont hρ_mem ⟨ht.1.le, ht.2.le⟩).hasDerivAt
    (Icc_mem_nhds ht.1 ht.2)

/-- Continuity of `hodographBarR` on `[0, δ]`. -/
theorem continuousOn_hodographBarR : ContinuousOn (hodographBarR eos ρOfT r₂) (Icc 0 δ) :=
  fun _ ht ↦ (hasDerivWithinAt_hodographBarR hδ1 hρ_cont hρ_mem ht).continuousWithinAt

/-- `C¹` smoothness of `hodographBarR` on `(0, δ)`. -/
theorem contDiffOn_hodographBarR : ContDiffOn ℝ 1 (hodographBarR eos ρOfT r₂) (Ioo 0 δ) := by
  rw [show (1 : WithTop ℕ∞) = 0 + 1 by norm_num, contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo]
  refine ⟨fun s hs ↦
      (hasDerivAt_hodographBarR hδ1 hρ_cont hρ_mem hs).differentiableAt.differentiableWithinAt,
    fun h ↦ by simp at h, contDiffOn_zero.mpr <|
      ((continuousOn_hodographBarR_integrand hδ1 hρ_cont hρ_mem).mono Ioo_subset_Icc_self).congr
        fun s hs ↦ (hasDerivAt_hodographBarR (r₂ := r₂) hδ1 hρ_cont hρ_mem hs).deriv⟩

omit hρ_cont in
/-- Lower bound `r₂ ≤ hodographBarR eos ρOfT r₂ t` on `[0, δ]`. -/
theorem le_hodographBarR {t : ℝ} (ht : t ∈ Icc 0 δ) : r₂ ≤ hodographBarR eos ρOfT r₂ t := by
  rw [hodographBarR_def]
  have hnn : 0 ≤ ∫ s in (0 : ℝ)..t, s ^ 2 * Real.sqrt (1 - s ^ 2) / eosHodographF eos (ρOfT s) s :=
    intervalIntegral.integral_nonneg ht.1 fun s hs ↦
      div_nonneg (mul_nonneg (sq_nonneg _) (Real.sqrt_nonneg _))
        (eosHodographF_pos eos (hρ_mem s ⟨hs.1, hs.2.trans ht.2⟩)
          (by nlinarith [hs.1, hs.2, ht.2, hδ1])).le
  linarith

end BarR

section HodographTransform

variable {eos : EquationOfState} {ρOfVarpi : ℝ → ℝ} {Ω : Set (ℝ × ℝ)} {Jset : Set ℝ}
variable (hΩ : IsOpen Ω) (hJ : IsOpen Jset) (hJc : Convex ℝ Jset) (hJ_pos : ∀ s ∈ Jset, 0 < s)
variable (hρ_cont : ContinuousOn ρOfVarpi Jset) (hρ_mem : ∀ s ∈ Jset, ρOfVarpi s ∈ Ioo 0 eos.ρMax)
variable {ϖ₀ : ℝ} (hϖ₀ : ϖ₀ ∈ Jset) {θ ϖ : ℝ × ℝ → ℝ}
variable (hsol : IsCharSystemSol eos ρOfVarpi Ω θ ϖ) (hϖ_J : ∀ q ∈ Ω, ϖ q ∈ Jset)
include hΩ hJ hJc hJ_pos hρ_cont hρ_mem hϖ₀ hsol hϖ_J

private lemma dirDeriv_theta_hodograph {p : ℝ × ℝ} (hp : p ∈ Ω) :
    let ω := fun q ↦ Real.arcsin (ϖ q); let t := Real.sqrt (1 - ϖ p ^ 2)
    Real.sin (2 * ω p) = 2 * Real.sqrt (1 - t ^ 2) * t ∧
      dirDerivPlus θ ω θ p = -(2 * Real.sqrt (1 - t ^ 2) * t * charVarW eos ρOfVarpi ϖ₀ θ ϖ p) ∧
      dirDerivMinus θ ω θ p = 2 * Real.sqrt (1 - t ^ 2) * t * charVarZ eos ρOfVarpi ϖ₀ θ ϖ p := by
  intro ω t; obtain ⟨hθ_cd, hϖ_cd, hmem, -, -⟩ := (isCharSystemSol_iff ..).mp hsol
  have hϖp := (hmem p hp).1
  have hI := (charSystem_iff_I_eqs hΩ hJ hJc hJ_pos hρ_cont hρ_mem hϖ₀
    hθ_cd hϖ_cd (fun q hq ↦ ⟨(hmem q hq).1, hϖ_J q hq⟩)).mp hsol
  have hsin2 : Real.sin (2 * ω p) = 2 * Real.sqrt (1 - t ^ 2) * t := by
    rw [Real.sin_two_mul, Real.sin_arcsin (by linarith [hϖp.1]) hϖp.2.le, Real.cos_arcsin,
      show 1 - t ^ 2 = ϖ p ^ 2 by
        dsimp only [t]; rw [Real.sq_sqrt (by nlinarith [hϖp.1, hϖp.2])]; ring,
      Real.sqrt_sq hϖp.1.le]
  exact ⟨hsin2, by rw [← hsin2]; linarith [hI.1 p hp], by rw [← hsin2]; linarith [hI.2 p hp]⟩

/-- Partial hodograph directional derivatives of `t = √(1 - ϖ²)` and the Jacobian determinant
`J = (1 - t²) F₁ / (i² w² t) W Z = (4 F / t) W Z` (eqs `4.3`–`4.4`). -/
theorem hodograph_jacobian_eq_43 {p : ℝ × ℝ} (hp : p ∈ Ω) :
    let ω := fun q ↦ Real.arcsin (ϖ q); let t := fun q ↦ Real.sqrt (1 - ϖ q ^ 2)
    let W := charVarW eos ρOfVarpi ϖ₀ θ ϖ; let Z := charVarZ eos ρOfVarpi ϖ₀ θ ϖ
    let ρ := ρOfVarpi (ϖ p); let F := eosHodographF eos ρ (t p)
    dirDerivPlus θ ω t p = -(2 * F / t p) * W p ∧ dirDerivMinus θ ω t p = -(2 * F / t p) * Z p ∧
      partialFst t p * partialSnd θ p - partialSnd t p * partialFst θ p =
        (1 - t p ^ 2) * eosF1 eos ρ (ϖ p) /
          (enthalpy eos ρ ^ 2 * magnetoAcousticSpeedSq eos ρ * t p) * W p * Z p ∧
      partialFst t p * partialSnd θ p - partialSnd t p * partialFst θ p =
        4 * F / t p * W p * Z p := by
  intro ω t W Z ρ F; obtain ⟨-, hϖ_cd, hmem, -, -⟩ := (isCharSystemSol_iff ..).mp hsol
  have hϖp := (hmem p hp).1; have hρp := hρ_mem _ (hϖ_J p hp)
  have htp_pos : 0 < t p := Real.sqrt_pos.mpr (by nlinarith [hϖp.1, hϖp.2])
  have h1mt : 1 - t p ^ 2 = ϖ p ^ 2 := by
    have := Real.sq_sqrt (show 0 ≤ 1 - ϖ p ^ 2 by nlinarith [hϖp.1, hϖp.2])
    dsimp only [t]; linarith
  have hF_eq : F = ϖ p ^ 2 * eosF1 eos ρ (ϖ p) /
      (4 * enthalpy eos ρ ^ 2 * magnetoAcousticSpeedSq eos ρ) := by
    dsimp only [F]
    rw [eosHodographF_eq_div eos hρp (by nlinarith [hϖp.1, hϖp.2]), h1mt, Real.sqrt_sq hϖp.1.le]
  have hd_t : ∀ φ : ℝ × ℝ → ℝ, dirDeriv φ t p = -(2 * F / t p) *
      dirDeriv φ (fun q ↦ charPotentialI eos ρOfVarpi ϖ₀ (ϖ q)) p := fun φ ↦ by
    have hsqd : HasDerivAt (fun s : ℝ ↦ Real.sqrt (1 - s ^ 2)) (-ϖ p / t p) (ϖ p) :=
      (((hasDerivAt_const (ϖ p) (1 : ℝ)).fun_sub (hasDerivAt_pow 2 (ϖ p))).sqrt
        (by nlinarith [hϖp.1, hϖp.2])).congr_deriv
        (by dsimp only [t]; field_simp [htp_pos.ne']; ring)
    rw [dirDeriv_comp_hasDerivAt hΩ hϖ_cd hp hsqd, dirDeriv_varpi_eq_mul_dirDeriv_I hΩ hJ hJc
      hJ_pos hρ_cont hρ_mem hϖ₀ hϖ_cd hp (hϖ_J p hp), hF_eq]
    dsimp only [ρ]; field_simp [htp_pos.ne', ne_of_gt (enthalpy_pos eos hρp),
      ne_of_gt (magnetoAcousticSpeedSq_pos eos hρp)]; ring
  have hdtp : dirDerivPlus θ ω t p = -(2 * F / t p) * W p := by
    dsimp only [W]; rw [dirDerivPlus_def, charVarW_def, dirDerivPlus_def]; exact hd_t _
  have hdtm : dirDerivMinus θ ω t p = -(2 * F / t p) * Z p := by
    dsimp only [Z]; rw [dirDerivMinus_def, charVarZ_def, dirDerivMinus_def]; exact hd_t _
  obtain ⟨hsin2, hdθp, hdθm⟩ :=
    dirDeriv_theta_hodograph hΩ hJ hJc hJ_pos hρ_cont hρ_mem hϖ₀ hsol hϖ_J hp
  have hsin2_ne : Real.sin (2 * ω p) ≠ 0 := by
    rw [hsin2, h1mt, Real.sqrt_sq hϖp.1.le]
    exact mul_ne_zero (mul_ne_zero two_ne_zero hϖp.1.ne') htp_pos.ne'
  have hdet : dirDerivPlus θ ω t p * dirDerivMinus θ ω θ p -
      dirDerivMinus θ ω t p * dirDerivPlus θ ω θ p =
      -Real.sin (2 * ω p) *
        (partialFst t p * partialSnd θ p - partialSnd t p * partialFst θ p) := by
    have ht : Real.cos (θ p + ω p) * Real.sin (θ p - ω p) -
        Real.sin (θ p + ω p) * Real.cos (θ p - ω p) = -Real.sin (2 * ω p) := by
      have := Real.sin_sub (θ p - ω p) (θ p + ω p)
      rw [show θ p - ω p - (θ p + ω p) = -(2 * ω p) by ring, Real.sin_neg] at this; linarith
    simp only [dirDerivPlus_def, dirDerivMinus_def, dirDeriv_def]
    linear_combination (partialFst t p * partialSnd θ p - partialSnd t p * partialFst θ p) * ht
  have hJ4F : partialFst t p * partialSnd θ p - partialSnd t p * partialFst θ p =
      4 * F / t p * W p * Z p := by
    rw [hdtp, hdtm, hdθp, hdθm, ← hsin2] at hdet
    dsimp only [ω, W, Z] at hdet ⊢
    linarith [(mul_eq_zero.mp (show Real.sin (2 * Real.arcsin (ϖ p)) *
      (partialFst t p * partialSnd θ p - partialSnd t p * partialFst θ p -
        4 * F / t p * charVarW eos ρOfVarpi ϖ₀ θ ϖ p * charVarZ eos ρOfVarpi ϖ₀ θ ϖ p) = 0 by
      linear_combination hdet)).resolve_left hsin2_ne]
  refine ⟨hdtp, hdtm, hJ4F.trans ?_, hJ4F⟩
  rw [hF_eq, h1mt]; field_simp [htp_pos.ne', ne_of_gt (enthalpy_pos eos hρp),
    ne_of_gt (magnetoAcousticSpeedSq_pos eos hρp)]

/-- Chain-rule transformation of `∂̄_+` and `∂̄_-` into `(t, r)` coordinates for `C¹` `g(t, r)`. -/
theorem dirDeriv_comp_hodograph_eq_44 {U : Set (ℝ × ℝ)} (hU : IsOpen U) {g : ℝ × ℝ → ℝ}
    (hg : ContDiffOn ℝ 1 g U) {p : ℝ × ℝ} (hp : p ∈ Ω)
    (hgp : (Real.sqrt (1 - ϖ p ^ 2), θ p) ∈ U) :
    let ω := fun q ↦ Real.arcsin (ϖ q); let t := fun q ↦ Real.sqrt (1 - ϖ q ^ 2)
    let W := charVarW eos ρOfVarpi ϖ₀ θ ϖ; let Z := charVarZ eos ρOfVarpi ϖ₀ θ ϖ
    let F := eosHodographF eos (ρOfVarpi (ϖ p)) (t p)
    dirDerivPlus θ ω (fun q ↦ g (t q, θ q)) p = -(2 * F / t p) * W p * partialFst g (t p, θ p) -
        2 * Real.sqrt (1 - t p ^ 2) * t p * W p * partialSnd g (t p, θ p) ∧
      dirDerivMinus θ ω (fun q ↦ g (t q, θ q)) p = -(2 * F / t p) * Z p * partialFst g (t p, θ p) +
        2 * Real.sqrt (1 - t p ^ 2) * t p * Z p * partialSnd g (t p, θ p) := by
  intro ω t W Z F; obtain ⟨hθ_cd, hϖ_cd, hmem, -, -⟩ := (isCharSystemSol_iff ..).mp hsol
  have ht_cd : ContDiffOn ℝ 1 t Ω := (contDiffOn_const.sub (hϖ_cd.pow 2)).sqrt fun q hq ↦
    ne_of_gt (by nlinarith [(hmem q hq).1.1, (hmem q hq).1.2])
  have hchain : ∀ φ : ℝ × ℝ → ℝ, dirDeriv φ (fun q ↦ g (t q, θ q)) p =
      partialFst g (t p, θ p) * dirDeriv φ t p + partialSnd g (t p, θ p) * dirDeriv φ θ p := by
    intro φ
    have hfst := (hasDerivAt_comp_curve hU hg hgp
      (ht_cd.differentiableAt_fst hΩ le_rfl hp).hasDerivAt
      (hθ_cd.differentiableAt_fst hΩ le_rfl hp).hasDerivAt).deriv
    have hsnd := (hasDerivAt_comp_curve hU hg hgp
      (ht_cd.differentiableAt_snd hΩ le_rfl hp).hasDerivAt
      (hθ_cd.differentiableAt_snd hΩ le_rfl hp).hasDerivAt).deriv
    simp only [smul_eq_mul, ← partialFst_def, ← partialSnd_def] at hfst hsnd
    rw [dirDeriv_def, dirDeriv_def, dirDeriv_def, partialFst_def, partialSnd_def, hfst, hsnd]; ring
  obtain ⟨hdtp, hdtm, -, -⟩ :=
    hodograph_jacobian_eq_43 hΩ hJ hJc hJ_pos hρ_cont hρ_mem hϖ₀ hsol hϖ_J hp
  obtain ⟨-, hdθp, hdθm⟩ :=
    dirDeriv_theta_hodograph hΩ hJ hJc hJ_pos hρ_cont hρ_mem hϖ₀ hsol hϖ_J hp
  exact ⟨by rw [dirDerivPlus_def, hchain, ← dirDerivPlus_def, ← dirDerivPlus_def, hdtp, hdθp]; ring,
    by rw [dirDerivMinus_def, hchain, ← dirDerivMinus_def, ← dirDerivMinus_def, hdtm, hdθm]; ring⟩

/-- **Lemma 4.1 (`main.tex`, eq `4.7`)**: Under the partial hodograph inverse-Jacobian relations,
a curve `r = r(t)` with `r(0) = r₂` mapped onto a positive characteristic
`x(t, r(t)) = ψ(y(t, r(t)))` satisfies `r'(t) = t² √(1 - t²) / F(t)` on `(0, δ)` and
`r(t) = hodographBarR eos ρOfT r₂ t`. -/
theorem lemma_4_1_posChar_hodograph {ρOfT : ℝ → ℝ} {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    {r₂ δ : ℝ} (hδ1 : δ < 1) (hρt_cont : ContinuousOn ρOfT (Icc 0 δ))
    (hρt_mem : ∀ s ∈ Icc 0 δ, ρOfT s ∈ Ioo 0 eos.ρMax)
    {xMap yMap : ℝ × ℝ → ℝ} {r ψ : ℝ → ℝ} (hx_cd : ContDiffOn ℝ 1 xMap U)
    (hy_cd : ContDiffOn ℝ 1 yMap U) (hr_cont : ContinuousOn r (Icc 0 δ)) (hr0 : r 0 = r₂)
    (hr_diff : ∀ s ∈ Ioo 0 δ, DifferentiableAt ℝ r s) (hmem_U : ∀ s ∈ Ioo 0 δ, (s, r s) ∈ U)
    (hmem_Ω : ∀ s ∈ Ioo 0 δ, (xMap (s, r s), yMap (s, r s)) ∈ Ω)
    (ht_eq : ∀ s ∈ Ioo 0 δ, Real.sqrt (1 - ϖ (xMap (s, r s), yMap (s, r s)) ^ 2) = s)
    (hρ_match : ∀ s ∈ Ioo 0 δ, ρOfVarpi (ϖ (xMap (s, r s), yMap (s, r s))) = ρOfT s)
    (hW_ne : ∀ s ∈ Ioo 0 δ, charVarW eos ρOfVarpi ϖ₀ θ ϖ (xMap (s, r s), yMap (s, r s)) ≠ 0)
    (hinv_jac : ∀ s ∈ Ioo 0 δ,
      let q := (xMap (s, r s), yMap (s, r s)); let tMap := fun u ↦ Real.sqrt (1 - ϖ u ^ 2)
      let Jv := partialFst tMap q * partialSnd θ q - partialSnd tMap q * partialFst θ q
      Jv ≠ 0 ∧ partialFst xMap (s, r s) = partialSnd θ q / Jv ∧
        partialSnd xMap (s, r s) = -partialSnd tMap q / Jv ∧
        partialFst yMap (s, r s) = -partialFst θ q / Jv ∧
        partialSnd yMap (s, r s) = partialFst tMap q / Jv)
    (hcurve : ∀ s ∈ Ioo 0 δ, xMap (s, r s) = ψ (yMap (s, r s)))
    (hψ_tan : ∀ s ∈ Ioo 0 δ, ∃ ψ' : ℝ, HasDerivAt ψ ψ' (yMap (s, r s)) ∧
      let q := (xMap (s, r s), yMap (s, r s))
      ψ' * Real.sin (θ q + Real.arcsin (ϖ q)) = Real.cos (θ q + Real.arcsin (ϖ q))) :
    (∀ s ∈ Ioo 0 δ, HasDerivAt r
      (s ^ 2 * Real.sqrt (1 - s ^ 2) / eosHodographF eos (ρOfT s) s) s) ∧
      ∀ s ∈ Icc 0 δ, r s = hodographBarR eos ρOfT r₂ s := by
  have hderiv : ∀ s ∈ Ioo 0 δ, HasDerivAt r
      (s ^ 2 * Real.sqrt (1 - s ^ 2) / eosHodographF eos (ρOfT s) s) s := fun s hs ↦ by
    set q := (xMap (s, r s), yMap (s, r s)); set tMap := fun u ↦ Real.sqrt (1 - ϖ u ^ 2)
    set ω := fun u ↦ Real.arcsin (ϖ u)
    set Jv := partialFst tMap q * partialSnd θ q - partialSnd tMap q * partialFst θ q
    obtain ⟨hJne, hxt, hxr, hyt, hyr⟩ := hinv_jac s hs; obtain ⟨ψ', hψd, htan⟩ := hψ_tan s hs
    have hJne' : Jv ≠ 0 := hJne
    have hxd := hasDerivAt_comp_graph_real hU hx_cd (hmem_U s hs) (hr_diff s hs).hasDerivAt
    have hyd := hasDerivAt_comp_graph_real hU hy_cd (hmem_U s hs) (hr_diff s hs).hasDerivAt
    have hev : (fun u ↦ xMap (u, r u)) =ᶠ[𝓝 s] fun u ↦ ψ (yMap (u, r u)) :=
      Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hs) hcurve
    have heq_d := (hxd.congr_of_eventuallyEq hev.symm).unique (hψd.comp s hyd)
    have hsin_eq : Real.sin (θ q + ω q) * (partialSnd θ q / Jv + -partialSnd tMap q / Jv *
        deriv r s) = Real.cos (θ q + ω q) * (-partialFst θ q / Jv +
        partialFst tMap q / Jv * deriv r s) := by
      rw [← hxt, ← hxr, ← hyt, ← hyr, heq_d]
      linear_combination (partialFst yMap (s, r s) + partialSnd yMap (s, r s) * deriv r s) * htan
    have hmul : dirDerivPlus θ ω tMap q * deriv r s = dirDerivPlus θ ω θ q := by
      simp only [dirDerivPlus_def, dirDeriv_def]; field_simp [hJne'] at hsin_eq; linarith
    obtain ⟨hdtp, -, -, -⟩ := hodograph_jacobian_eq_43 hΩ hJ hJc hJ_pos hρ_cont hρ_mem hϖ₀
      hsol hϖ_J (hmem_Ω s hs)
    obtain ⟨-, hdθp, -⟩ := dirDeriv_theta_hodograph hΩ hJ hJc hJ_pos hρ_cont hρ_mem hϖ₀
      hsol hϖ_J (hmem_Ω s hs)
    have hF_pos := eosHodographF_pos eos (hρt_mem s ⟨hs.1.le, hs.2.le⟩) (t := s)
      (by have := hs.2.trans hδ1; nlinarith [hs.1])
    rw [hdtp, hdθp] at hmul; dsimp only at hmul; rw [ht_eq s hs, hρ_match s hs] at hmul
    have hreq : deriv r s = s ^ 2 * Real.sqrt (1 - s ^ 2) / eosHodographF eos (ρOfT s) s := by
      apply mul_left_cancel₀ (mul_ne_zero (neg_ne_zero.mpr (div_ne_zero
        (mul_ne_zero two_ne_zero hF_pos.ne') hs.1.ne')) (hW_ne s hs))
      rw [hmul]; field_simp [hs.1.ne', hF_pos.ne']
    exact hreq ▸ (hr_diff s hs).hasDerivAt
  refine ⟨hderiv, fun s hs ↦ ?_⟩
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hs.1
    (hr_cont.mono (Icc_subset_Icc_right hs.2))
    (fun u hu ↦ hderiv u ⟨hu.1, hu.2.trans_le hs.2⟩)
    (((continuousOn_hodographBarR_integrand hδ1 hρt_cont hρt_mem).mono
      (Icc_subset_Icc_right hs.2)).intervalIntegrable_of_Icc hs.1)
  rw [hodographBarR_def]; linarith [hr0, hftc]

/-- Reduction of the second-order characteristic decompositions `(2.31)` to the semi-linear
hodograph system `(4.5)` when `(W, Z)` factor through `(t, r) = (√(1 - ϖ²), θ)`. -/
theorem charDecomp_to_hodograph_4_5 {ρOfT : ℝ → ℝ} {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    (hρ_cd : ContDiffOn ℝ 1 ρOfVarpi Jset)
    (hθ_cd : ContDiffOn ℝ 2 θ Ω) (hϖ_cd : ContDiffOn ℝ 2 ϖ Ω)
    {Wh Zh : ℝ × ℝ → ℝ} (hWh : ContDiffOn ℝ 1 Wh U) (hZh : ContDiffOn ℝ 1 Zh U)
    (hW_eq : ∀ q ∈ Ω, charVarW eos ρOfVarpi ϖ₀ θ ϖ q = Wh (Real.sqrt (1 - ϖ q ^ 2), θ q))
    (hZ_eq : ∀ q ∈ Ω, charVarZ eos ρOfVarpi ϖ₀ θ ϖ q = Zh (Real.sqrt (1 - ϖ q ^ 2), θ q))
    {p : ℝ × ℝ} (hp : p ∈ Ω) (hgp : (Real.sqrt (1 - ϖ p ^ 2), θ p) ∈ U)
    (hWh_ne : Wh (Real.sqrt (1 - ϖ p ^ 2), θ p) ≠ 0)
    (hZh_ne : Zh (Real.sqrt (1 - ϖ p ^ 2), θ p) ≠ 0)
    (hρ_match : ρOfT (Real.sqrt (1 - ϖ p ^ 2)) = ρOfVarpi (ϖ p)) :
    let q := (Real.sqrt (1 - ϖ p ^ 2), θ p)
    let F := eosHodographF eos (ρOfT q.1) q.1; let B := eosCoeffB eos (ρOfT q.1)
    partialFst Wh q - (q.1 ^ 2 * Real.sqrt (1 - q.1 ^ 2) / F) * partialSnd Wh q =
        -(1 + B) * Wh q / (2 * Zh q * F) * ((Wh q + Zh q) / q.1) +
          (B + 2 * (1 - q.1 ^ 2)) * Wh q * q.1 / F ∧
      partialFst Zh q + (q.1 ^ 2 * Real.sqrt (1 - q.1 ^ 2) / F) * partialSnd Zh q =
        -(1 + B) * Zh q / (2 * Wh q * F) * ((Wh q + Zh q) / q.1) +
          (B + 2 * (1 - q.1 ^ 2)) * Zh q * q.1 / F := by
  intro q F B; obtain ⟨-, -, hmem, -, -⟩ := (isCharSystemSol_iff ..).mp hsol
  have hϖp := (hmem p hp).1; have hρp := hρ_mem _ (hϖ_J p hp)
  have hq1_pos : 0 < q.1 := Real.sqrt_pos.mpr (by nlinarith [hϖp.1, hϖp.2])
  have hq1_sq : q.1 ^ 2 < 1 := by
    have := Real.sq_sqrt (show 0 ≤ 1 - ϖ p ^ 2 by nlinarith [hϖp.1, hϖp.2])
    dsimp only [q]; nlinarith [hϖp.1]
  have hF_ne : F ≠ 0 := by
    dsimp only [F]; rw [hρ_match]; exact (eosHodographF_pos eos hρp hq1_sq).ne'
  have hWh_ne' : Wh q ≠ 0 := hWh_ne
  have hZh_ne' : Zh q ≠ 0 := hZh_ne
  have h231W := charDecomp_W_eq_231 hΩ hJ hJc hJ_pos hρ_cd hρ_mem hϖ₀ hθ_cd hϖ_cd hϖ_J hsol hp
  have h231Z := charDecomp_Z_eq_231 hΩ hJ hJc hJ_pos hρ_cd hρ_mem hϖ₀ hθ_cd hϖ_cd hϖ_J hsol hp
  have h44W := (dirDeriv_comp_hodograph_eq_44 hΩ hJ hJc hJ_pos hρ_cont hρ_mem hϖ₀ hsol hϖ_J
    hU hWh hp hgp).2
  have h44Z := (dirDeriv_comp_hodograph_eq_44 hΩ hJ hJc hJ_pos hρ_cont hρ_mem hϖ₀ hsol hϖ_J
    hU hZh hp hgp).1
  dsimp only at h231W h231Z
  rw [dirDerivMinus_def, dirDeriv_congrOn hΩ hp hW_eq, ← dirDerivMinus_def, h44W,
    hW_eq p hp, hZ_eq p hp, Real.cos_two_mul, Real.cos_arcsin] at h231W
  rw [dirDerivPlus_def, dirDeriv_congrOn hΩ hp hZ_eq, ← dirDerivPlus_def, h44Z,
    hW_eq p hp, hZ_eq p hp, Real.cos_two_mul, Real.cos_arcsin] at h231Z
  rw [← hρ_match] at h231W h231Z
  change -(2 * F / q.1) * Zh q * partialFst Wh q +
      2 * Real.sqrt (1 - q.1 ^ 2) * q.1 * Zh q * partialSnd Wh q = Wh q / q.1 ^ 2 *
      (Wh q + Zh q * (2 * q.1 ^ 2 - 1) ^ 2 + B * (Wh q - Zh q * (2 * q.1 ^ 2 - 1))) at h231W
  change -(2 * F / q.1) * Wh q * partialFst Zh q -
      2 * Real.sqrt (1 - q.1 ^ 2) * q.1 * Wh q * partialSnd Zh q = Zh q / q.1 ^ 2 *
      (Zh q + Wh q * (2 * q.1 ^ 2 - 1) ^ 2 + B * (Zh q - Wh q * (2 * q.1 ^ 2 - 1))) at h231Z
  exact ⟨by field_simp [hq1_pos.ne', hF_ne, hZh_ne'] at h231W ⊢; linear_combination -h231W,
    by field_simp [hq1_pos.ne', hF_ne, hWh_ne'] at h231Z ⊢; linear_combination -h231Z⟩

end HodographTransform

/-- Compatibility between `hodographBarR` and `charInvariantQ`: along `r = r̄(t)`,
`r̄(t) + Q(√(1 - t²)) = r₂ + Q(1)`. -/
theorem charInvariantQ_along_barR {eos : EquationOfState} {ρOfVarpi ρOfT : ℝ → ℝ}
    {J : Set ℝ} (hJ : IsOpen J) (hJc : Convex ℝ J)
    (hρv_cont : ContinuousOn ρOfVarpi J) (hρv_mem : ∀ s ∈ J, ρOfVarpi s ∈ Ioo 0 eos.ρMax)
    {ϖ₀ r₂ δ : ℝ} (hϖ₀ : ϖ₀ ∈ J) (hδ1 : δ < 1)
    (hρt_cont : ContinuousOn ρOfT (Icc 0 δ))
    (hρt_mem : ∀ s ∈ Icc 0 δ, ρOfT s ∈ Ioo 0 eos.ρMax)
    (hsq_mem : ∀ s ∈ Icc 0 δ, Real.sqrt (1 - s ^ 2) ∈ J)
    (hρ_match : ∀ s ∈ Icc 0 δ, ρOfT s = ρOfVarpi (Real.sqrt (1 - s ^ 2)))
    {t : ℝ} (ht : t ∈ Icc 0 δ) :
    hodographBarR eos ρOfT r₂ t + charInvariantQ eos ρOfVarpi ϖ₀ (Real.sqrt (1 - t ^ 2)) =
      r₂ + charInvariantQ eos ρOfVarpi ϖ₀ 1 := by
  let g : ℝ → ℝ := fun s ↦
    hodographBarR eos ρOfT r₂ s + charInvariantQ eos ρOfVarpi ϖ₀ (Real.sqrt (1 - s ^ 2))
  have hQ_cont : ContinuousOn (charInvariantQ eos ρOfVarpi ϖ₀) J := fun x hx ↦
    (hasDerivAt_charInvariantQ hJ hJc hρv_cont hρv_mem hϖ₀ hx).continuousAt.continuousWithinAt
  have hg_cont : ContinuousOn g (Icc 0 t) :=
    ((continuousOn_hodographBarR (r₂ := r₂) hδ1 hρt_cont hρt_mem).mono
      (Icc_subset_Icc_right ht.2)).add
      (hQ_cont.comp
        (Real.continuous_sqrt.comp (continuous_const.sub (continuous_pow 2))).continuousOn
        fun s hs ↦ hsq_mem s ⟨hs.1, hs.2.trans ht.2⟩)
  have hg_deriv : ∀ s ∈ Ioo 0 t, HasDerivAt g 0 s := fun s hs ↦ by
    have hsδ : s ∈ Ioo 0 δ := ⟨hs.1, hs.2.trans_le ht.2⟩
    have hs1 : s < 1 := hsδ.2.trans hδ1; have h1ms : 0 < 1 - s ^ 2 := by nlinarith [hsδ.1, hs1]
    have hsq_d : HasDerivAt (fun u : ℝ ↦ Real.sqrt (1 - u ^ 2)) (-s / Real.sqrt (1 - s ^ 2)) s :=
      (((hasDerivAt_const s (1 : ℝ)).fun_sub (hasDerivAt_pow 2 s)).sqrt h1ms.ne').congr_deriv
        (by field_simp [ne_of_gt (Real.sqrt_pos.mpr h1ms)]; ring)
    have hQc : HasDerivAt (fun u ↦ charInvariantQ eos ρOfVarpi ϖ₀ (Real.sqrt (1 - u ^ 2)))
        (charCoeff eos ρOfVarpi (Real.sqrt (1 - s ^ 2)) * (-s / Real.sqrt (1 - s ^ 2))) s := by
      simpa [Function.comp_def] using (hasDerivAt_charInvariantQ hJ hJc hρv_cont hρv_mem hϖ₀
        (hsq_mem s ⟨hsδ.1.le, hsδ.2.le⟩)).comp s hsq_d
    refine ((hasDerivAt_hodographBarR (r₂ := r₂) hδ1 hρt_cont hρt_mem hsδ).fun_add
      hQc).congr_deriv ?_
    have hρs := hρt_mem s ⟨hsδ.1.le, hsδ.2.le⟩
    rw [charCoeff_def, ← hρ_match s ⟨hsδ.1.le, hsδ.2.le⟩, Real.sq_sqrt h1ms.le,
      show 1 - (1 - s ^ 2) = s ^ 2 by ring, Real.sqrt_sq hs.1.le,
      eosHodographF_eq_div eos hρs (by nlinarith [hsδ.1, hs1])]
    field_simp [ne_of_gt (Real.sqrt_pos.mpr h1ms), ne_of_gt (eosF1_pos eos hρs _),
      ne_of_gt (enthalpy_pos eos hρs), ne_of_gt (magnetoAcousticSpeedSq_pos eos hρs), h1ms.ne']
    rw [Real.sq_sqrt h1ms.le]; ring
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1 hg_cont hg_deriv
    intervalIntegrable_const
  simp only [intervalIntegral.integral_zero, g, hodographBarR_zero, zero_pow two_ne_zero, sub_zero,
    Real.sqrt_one] at hftc
  linarith

end Papers.arxiv_2306_13974
