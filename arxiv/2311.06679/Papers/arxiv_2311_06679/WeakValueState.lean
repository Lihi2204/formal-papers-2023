module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jing Yang, "Theory of Compression Channels
   for Postselected Quantum Metrology", arXiv:2311.06679 (v3), https://arxiv.org/abs/2311.06679,
   DOI: https://doi.org/10.1103/PhysRevLett.132.250802. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.LocallyCompactQuantumGroups.HilbertTensor.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2311_06679.Defs
public import TauCeti.Analysis.SpecialFunctions.Hermite.Function.Lp
public import TauCeti.Analysis.SpecialFunctions.Hermite.Function.Orthonormal
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Weak-Value Amplification Spin–Meter State on `ℂ² ⊗ L²(ℝ)`

Formalizes the von Neumann weak-value amplification (WVA) spin-1/2 and continuous-variable
Hermite–Gaussian meter states on the completed Hilbert tensor product
`HilbertTensor ℂ (EuclideanSpace ℂ (Fin 2)) (Lp ℂ 2 volume)`, including `L²`-differentiability of
shifted Gaussian wavepackets and the exact pre-postselection QFI `I(ρ_x) = σ⁻²`.

## Main declarations

- Spin-1/2 basis and projectors: `spinZero`, `spinOne`, `spinKet`, `spinProj`, `inner_spinKet`,
  `spinProj_add_orthogonal`.
- Continuous-variable Hermite–Gaussian meter: `meterHermiteFun`, `meterHermite`,
  `orthonormal_meterHermite`, `meterMomentumExpectation_zero`, `shiftedMeterGaussian`,
  `shiftedMeterDeriv`, `hasDerivAt_shiftedMeterGaussian`.
- WVA entangled state: `wvaState`, `wvaStateDeriv`, `hasDerivAt_wvaState`, `pureQFI_wvaState`,
  `wvaState_zero`, `wvaStateDeriv_zero`, `normOrthDeriv_wvaState_zero`, `orthProj_wvaState_zero`.

## Source correspondence

Formalizes `LCC-main-v3.tex` (`L393-L408`, `L793-L826`).
-/

public section

noncomputable section

namespace Papers.arxiv_2311_06679

open Complex InnerProductSpace MeasureTheory Polynomial
open scoped ComplexOrder NNReal ENNReal

section SpinStates

/-- Computational basis ket `|0⟩` in `EuclideanSpace ℂ (Fin 2)`. -/
def spinZero : EuclideanSpace ℂ (Fin 2) :=
  EuclideanSpace.single 0 1

/-- Definitional expansion of `spinZero`. -/
theorem spinZero_def : spinZero = EuclideanSpace.single 0 (1 : ℂ) := by rfl

/-- Computational basis ket `|1⟩` in `EuclideanSpace ℂ (Fin 2)`. -/
def spinOne : EuclideanSpace ℂ (Fin 2) :=
  EuclideanSpace.single 1 1

/-- Definitional expansion of `spinOne`. -/
theorem spinOne_def : spinOne = EuclideanSpace.single 1 (1 : ℂ) := by rfl

theorem inner_spinZero_self : ⟪spinZero, spinZero⟫_ℂ = 1 := by
  rw [spinZero_def, EuclideanSpace.inner_single_left]
  simp

theorem inner_spinOne_self : ⟪spinOne, spinOne⟫_ℂ = 1 := by
  rw [spinOne_def, EuclideanSpace.inner_single_left]
  simp

@[simp]
theorem inner_spinZero_spinOne : ⟪spinZero, spinOne⟫_ℂ = 0 := by
  rw [spinZero_def, spinOne_def, EuclideanSpace.inner_single_left]
  simp

@[simp]
theorem inner_spinOne_spinZero : ⟪spinOne, spinZero⟫_ℂ = 0 := by
  rw [spinOne_def, spinZero_def, EuclideanSpace.inner_single_left]
  simp

private lemma norm_eq_of_inner_self {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {v : H} {r : ℝ} (hr : 0 ≤ r)
    (hv : ⟪v, v⟫_ℂ = ((r ^ 2 : ℝ) : ℂ)) : ‖v‖ = r := by
  have h2 : ‖v‖ ^ 2 = r ^ 2 := by
    have hre := congrArg Complex.re hv
    rw [inner_self_eq_norm_sq_to_K] at hre
    norm_cast at hre
  rw [← Real.sqrt_sq (norm_nonneg v), h2, Real.sqrt_sq hr]

private lemma norm_eq_one_of_inner_self {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {v : H} (hv : ⟪v, v⟫_ℂ = 1) : ‖v‖ = 1 :=
  norm_eq_of_inner_self zero_le_one (by simpa using hv)

@[simp]
theorem norm_spinZero : ‖spinZero‖ = 1 :=
  norm_eq_one_of_inner_self inner_spinZero_self

@[simp]
theorem norm_spinOne : ‖spinOne‖ = 1 :=
  norm_eq_one_of_inner_self inner_spinOne_self

/-- Spin-1/2 state `|φ_θ⟩ = cos(θ/2)|0⟩ + sin(θ/2)|1⟩` on `EuclideanSpace ℂ (Fin 2)`. -/
def spinKet (θ : ℝ) : EuclideanSpace ℂ (Fin 2) :=
  (Real.cos (θ / 2) : ℂ) • spinZero + (Real.sin (θ / 2) : ℂ) • spinOne

/-- Definitional expansion of `spinKet`. -/
theorem spinKet_def (θ : ℝ) :
    spinKet θ = (Real.cos (θ / 2) : ℂ) • spinZero + (Real.sin (θ / 2) : ℂ) • spinOne := by
  rfl

/-- Inner product `⟨φ_{θ₁} | φ_{θ₂}⟩ = cos((θ₁ - θ₂)/2)`. -/
theorem inner_spinKet (θ₁ θ₂ : ℝ) :
    ⟪spinKet θ₁, spinKet θ₂⟫_ℂ = (Real.cos ((θ₁ - θ₂) / 2) : ℂ) := by
  rw [spinKet_def, spinKet_def]
  simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
    inner_spinZero_self, inner_spinOne_self, inner_spinZero_spinOne, inner_spinOne_spinZero,
    Complex.conj_ofReal, mul_one, mul_zero, add_zero, zero_add]
  have hsub : (θ₁ - θ₂) / 2 = θ₁ / 2 - θ₂ / 2 := by ring
  rw [hsub, Real.cos_sub]
  push_cast
  ring

@[simp]
theorem norm_spinKet (θ : ℝ) : ‖spinKet θ‖ = 1 := by
  refine norm_eq_one_of_inner_self ?_
  rw [inner_spinKet, sub_self, zero_div, Real.cos_zero, Complex.ofReal_one]

/-- Rank-one spin projector `Π_θ = |φ_θ⟩⟨φ_θ|`. -/
def spinProj (θ : ℝ) :
    EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
  pureDensity (spinKet θ)

/-- Definitional expansion of `spinProj`. -/
theorem spinProj_def (θ : ℝ) : spinProj θ = pureDensity (spinKet θ) := by rfl

@[simp]
theorem spinProj_apply (θ : ℝ) (v : EuclideanSpace ℂ (Fin 2)) :
    spinProj θ v = ⟪spinKet θ, v⟫_ℂ • spinKet θ := by
  rw [spinProj_def, pureDensity_apply]

theorem spinProj_nonneg (θ : ℝ) : 0 ≤ spinProj θ := by
  rw [spinProj_def]
  exact pureDensity_nonneg _

theorem spinProj_isPositive (θ : ℝ) : (spinProj θ).IsPositive := by
  rw [spinProj_def]
  exact pureDensity_isPositive _

/-- Orthogonal spin projectors `Π_θ` and `Π_{θ - π}` form a resolution of the identity. -/
theorem spinProj_add_orthogonal (θ : ℝ) : spinProj θ + spinProj (θ - Real.pi) = 1 := by
  have hket : spinKet (θ - Real.pi) =
      (Real.sin (θ / 2) : ℂ) • spinZero - (Real.cos (θ / 2) : ℂ) • spinOne := by
    have harg : (θ - Real.pi) / 2 = θ / 2 - Real.pi / 2 := by ring
    rw [spinKet_def, harg, Real.cos_sub_pi_div_two, Real.sin_sub_pi_div_two]
    push_cast
    rw [sub_eq_add_neg, neg_smul]
  have hc : (Real.cos (θ / 2) : ℂ) ^ 2 + (Real.sin (θ / 2) : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.cos_sq_add_sin_sq (θ / 2)
  have h0 : (spinProj θ + spinProj (θ - Real.pi)) spinZero = spinZero := by
    rw [add_apply, spinProj_apply, spinProj_apply]
    have hi1 : ⟪spinKet θ, spinZero⟫_ℂ = (Real.cos (θ / 2) : ℂ) := by
      rw [spinKet_def]
      simp only [inner_add_left, inner_smul_left, inner_spinZero_self, inner_spinOne_spinZero,
        Complex.conj_ofReal, mul_one, mul_zero, add_zero]
    have hi2 : ⟪spinKet (θ - Real.pi), spinZero⟫_ℂ = (Real.sin (θ / 2) : ℂ) := by
      rw [hket]
      simp only [inner_sub_left, inner_smul_left, inner_spinZero_self, inner_spinOne_spinZero,
        Complex.conj_ofReal, mul_one, mul_zero, sub_zero]
    rw [hi1, hi2, spinKet_def, hket]
    calc
      (Real.cos (θ / 2) : ℂ) •
            ((Real.cos (θ / 2) : ℂ) • spinZero + (Real.sin (θ / 2) : ℂ) • spinOne) +
          (Real.sin (θ / 2) : ℂ) •
            ((Real.sin (θ / 2) : ℂ) • spinZero - (Real.cos (θ / 2) : ℂ) • spinOne)
        = ((Real.cos (θ / 2) : ℂ) ^ 2 + (Real.sin (θ / 2) : ℂ) ^ 2) • spinZero := by
            module
      _ = spinZero := by rw [hc, one_smul]
  have h1 : (spinProj θ + spinProj (θ - Real.pi)) spinOne = spinOne := by
    rw [add_apply, spinProj_apply, spinProj_apply]
    have hi1 : ⟪spinKet θ, spinOne⟫_ℂ = (Real.sin (θ / 2) : ℂ) := by
      rw [spinKet_def]
      simp only [inner_add_left, inner_smul_left, inner_spinZero_spinOne, inner_spinOne_self,
        Complex.conj_ofReal, mul_one, mul_zero, zero_add]
    have hi2 : ⟪spinKet (θ - Real.pi), spinOne⟫_ℂ = -(Real.cos (θ / 2) : ℂ) := by
      rw [hket]
      simp only [inner_sub_left, inner_smul_left, inner_spinZero_spinOne, inner_spinOne_self,
        Complex.conj_ofReal, mul_one, mul_zero, zero_sub]
    rw [hi1, hi2, spinKet_def, hket]
    calc
      (Real.sin (θ / 2) : ℂ) •
            ((Real.cos (θ / 2) : ℂ) • spinZero + (Real.sin (θ / 2) : ℂ) • spinOne) +
          (-(Real.cos (θ / 2) : ℂ)) •
            ((Real.sin (θ / 2) : ℂ) • spinZero - (Real.cos (θ / 2) : ℂ) • spinOne)
        = ((Real.cos (θ / 2) : ℂ) ^ 2 + (Real.sin (θ / 2) : ℂ) ^ 2) • spinOne := by
            module
      _ = spinOne := by rw [hc, one_smul]
  ext1 v
  have hv : v = v 0 • spinZero + v 1 • spinOne := by
    ext i
    fin_cases i <;> simp [spinZero_def, spinOne_def]
  nth_rw 1 [hv]
  rw [map_add, map_smul, map_smul, h0, h1, one_apply_eq_self, ← hv]

end SpinStates

section MeterHermite

/-- Normalized `n`-th order Hermite–Gaussian meter wave function of width `σ`. -/
def meterHermiteFun (σ : ℝ) (n : ℕ) (u : ℝ) : ℝ :=
  (Real.sqrt 2 * σ) ^ (-(1 / 2 : ℝ)) * TauCeti.hermiteFunction n (u / (Real.sqrt 2 * σ))

/-- Definitional expansion of `meterHermiteFun`. -/
theorem meterHermiteFun_def (σ : ℝ) (n : ℕ) (u : ℝ) :
    meterHermiteFun σ n u =
      (Real.sqrt 2 * σ) ^ (-(1 / 2 : ℝ)) *
        TauCeti.hermiteFunction n (u / (Real.sqrt 2 * σ)) := by
  rfl

theorem continuous_meterHermiteFun (σ : ℝ) (n : ℕ) : Continuous (meterHermiteFun σ n) := by
  have h : meterHermiteFun σ n = fun u ↦
      (Real.sqrt 2 * σ) ^ (-(1 / 2 : ℝ)) *
        TauCeti.hermiteFunction n (u / (Real.sqrt 2 * σ)) := by
    funext u
    exact meterHermiteFun_def σ n u
  rw [h]
  exact continuous_const.mul
    ((TauCeti.continuous_hermiteFunction n).comp (continuous_id.div_const _))

/-- Explicit Gaussian form `φ₀(u) = (2πσ²)^(-1/4) exp(-u²/(4σ²))` for `0 < σ`. -/
theorem meterHermiteFun_zero {σ : ℝ} (hσ : 0 < σ) (u : ℝ) :
    meterHermiteFun σ 0 u =
      (2 * Real.pi * σ ^ 2) ^ (-(1 / 4 : ℝ)) * Real.exp (-u ^ 2 / (4 * σ ^ 2)) := by
  rw [meterHermiteFun_def, TauCeti.hermiteFunction_zero]
  have h1 : (u / (Real.sqrt 2 * σ)) ^ 2 / 2 = u ^ 2 / (4 * σ ^ 2) := by
    rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    ring
  have hpre : (Real.sqrt 2 * σ) ^ (-(1 / 2 : ℝ)) / Real.sqrt (Real.sqrt Real.pi) =
      (2 * Real.pi * σ ^ 2) ^ (-(1 / 4 : ℝ)) := by
    simp_rw [Real.sqrt_eq_rpow]
    rw [← Real.rpow_mul Real.pi_pos.le, div_eq_mul_inv, ← Real.rpow_neg Real.pi_pos.le]
    have hpow1 : (2 ^ (1 / 2 : ℝ) * σ) ^ (-(1 / 2 : ℝ)) =
        ((2 ^ (1 / 2 : ℝ) * σ) ^ (2 : ℝ)) ^ (-(1 / 4 : ℝ)) := by
      rw [← Real.rpow_mul (by positivity)]
      norm_num
    have hsq : (2 ^ (1 / 2 : ℝ) * σ) ^ (2 : ℝ) = 2 * σ ^ 2 := by
      rw [Real.rpow_two, mul_pow, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      norm_num
    rw [hpow1, hsq]
    have hnorm : (1 / 2 : ℝ) * (1 / 2) = (1 / 4 : ℝ) := by norm_num
    rw [hnorm]
    have hmul : (2 * σ ^ 2) ^ (-(1 / 4 : ℝ)) * Real.pi ^ (-(1 / 4 : ℝ)) =
        ((2 * σ ^ 2) * Real.pi) ^ (-(1 / 4 : ℝ)) :=
      (Real.mul_rpow (by positivity) Real.pi_pos.le).symm
    rw [hmul]
    congr 1
    ring
  rw [h1, neg_div, mul_div_assoc', ← hpre]
  ring

/-- First-order Hermite–Gaussian identity `φ₁(u) = (u / σ) φ₀(u)`. -/
theorem meterHermiteFun_one (σ : ℝ) (u : ℝ) :
    meterHermiteFun σ 1 u = (u / σ) * meterHermiteFun σ 0 u := by
  rw [meterHermiteFun_def, TauCeti.hermiteFunction_one, meterHermiteFun_def]
  by_cases hσ : σ = 0
  · subst hσ
    simp
  · have hs2 : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr zero_lt_two
    have hc : Real.sqrt 2 * (u / (Real.sqrt 2 * σ)) = u / σ := by
      field_simp
    rw [mul_assoc, ← mul_assoc (Real.sqrt 2) _ _, hc]
    ring

/-- Pointwise orthonormality of the width-`σ` Hermite–Gaussian functions. -/
theorem integral_meterHermiteFun_mul {σ : ℝ} (hσ : 0 < σ) (m n : ℕ) :
    ∫ u : ℝ, meterHermiteFun σ m u * meterHermiteFun σ n u = if m = n then 1 else 0 := by
  have ha : 0 < Real.sqrt 2 * σ := by positivity
  have hpt : ∀ u : ℝ, meterHermiteFun σ m u * meterHermiteFun σ n u =
      (Real.sqrt 2 * σ)⁻¹ *
        (TauCeti.hermiteFunction m (u / (Real.sqrt 2 * σ)) *
          TauCeti.hermiteFunction n (u / (Real.sqrt 2 * σ))) := by
    intro u
    rw [meterHermiteFun_def, meterHermiteFun_def]
    have hsq : (Real.sqrt 2 * σ) ^ (-(1 / 2 : ℝ)) * (Real.sqrt 2 * σ) ^ (-(1 / 2 : ℝ)) =
        (Real.sqrt 2 * σ)⁻¹ := by
      rw [← Real.rpow_add ha]
      norm_num [Real.rpow_neg_one]
    linear_combination
      (TauCeti.hermiteFunction m (u / (Real.sqrt 2 * σ)) *
        TauCeti.hermiteFunction n (u / (Real.sqrt 2 * σ))) * hsq
  simp only [hpt, integral_const_mul]
  have hcov :
      (∫ u : ℝ,
        TauCeti.hermiteFunction m (u / (Real.sqrt 2 * σ)) *
          TauCeti.hermiteFunction n (u / (Real.sqrt 2 * σ))) =
        (Real.sqrt 2 * σ) *
          ∫ y : ℝ, TauCeti.hermiteFunction m y * TauCeti.hermiteFunction n y := by
    have hc := Measure.integral_comp_div
      (fun y : ℝ ↦ TauCeti.hermiteFunction m y * TauCeti.hermiteFunction n y) (Real.sqrt 2 * σ)
    simpa [smul_eq_mul, abs_of_pos ha] using hc
  rw [hcov, TauCeti.integral_hermiteFunction_mul_hermiteFunction m n,
    ← mul_assoc, inv_mul_cancel₀ ha.ne', one_mul]

/-- `L²` membership of the complexified width-`σ` Hermite–Gaussian function for all `σ : ℝ`. -/
theorem memLp_two_meterHermiteFun (σ : ℝ) (n : ℕ) :
    MemLp (fun u : ℝ ↦ ((meterHermiteFun σ n u : ℝ) : ℂ)) 2 volume := by
  suffices hreal : MemLp (meterHermiteFun σ n) 2 volume by
    exact hreal.ofReal (K := ℂ)
  rw [memLp_two_iff_integrable_sq (continuous_meterHermiteFun σ n).aestronglyMeasurable]
  by_cases hσ : σ = 0
  · subst hσ
    have hzero : (fun u : ℝ ↦ meterHermiteFun 0 n u ^ 2) = fun _ ↦ 0 := by
      funext u
      rw [meterHermiteFun_def, mul_zero, Real.zero_rpow (by norm_num), zero_mul, sq_eq_zero_iff]
    rw [hzero]
    exact integrable_zero ℝ ℝ volume
  · have hne : Real.sqrt 2 * σ ≠ 0 := mul_ne_zero (Real.sqrt_ne_zero'.mpr zero_lt_two) hσ
    have hint : Integrable (fun u : ℝ ↦ TauCeti.hermiteFunction n (u / (Real.sqrt 2 * σ)) ^ 2)
        volume :=
      (TauCeti.memLp_two_hermiteFunction n).integrable_sq.comp_div hne
    have hfun : (fun u : ℝ ↦ meterHermiteFun σ n u ^ 2) =
        fun u ↦ ((Real.sqrt 2 * σ) ^ (-(1 / 2 : ℝ))) ^ 2 *
          TauCeti.hermiteFunction n (u / (Real.sqrt 2 * σ)) ^ 2 := by
      funext u
      rw [meterHermiteFun_def, mul_pow]
    rw [hfun]
    exact hint.const_mul _

/-- Normalized `n`-th order Hermite–Gaussian meter mode in `Lp ℂ 2 volume`. -/
def meterHermite (σ : ℝ) (n : ℕ) : Lp ℂ 2 (volume : Measure ℝ) :=
  (memLp_two_meterHermiteFun σ n).toLp _

/-- Definitional expansion of `meterHermite`. -/
theorem meterHermite_def (σ : ℝ) (n : ℕ) :
    meterHermite σ n = (memLp_two_meterHermiteFun σ n).toLp _ := by
  rfl

theorem coeFn_meterHermite (σ : ℝ) (n : ℕ) :
    ⇑(meterHermite σ n) =ᵐ[volume] fun u : ℝ ↦ ((meterHermiteFun σ n u : ℝ) : ℂ) := by
  rw [meterHermite_def]
  exact MemLp.coeFn_toLp _

private lemma integral_complex_ofReal (f : ℝ → ℝ) :
    ∫ u : ℝ, ((f u : ℝ) : ℂ) = ((∫ u : ℝ, f u : ℝ) : ℂ) := by
  simpa [Complex.coe_algebraMap, RCLike.algebraMap_eq_ofReal] using
    (integral_ofReal (𝕜 := ℂ) (f := f))

theorem inner_meterHermite {σ : ℝ} (hσ : 0 < σ) (m n : ℕ) :
    ⟪meterHermite σ m, meterHermite σ n⟫_ℂ = if m = n then 1 else 0 := by
  calc
    ⟪meterHermite σ m, meterHermite σ n⟫_ℂ
      = ∫ u : ℝ, ((meterHermiteFun σ m u * meterHermiteFun σ n u : ℝ) : ℂ) := by
        rw [MeasureTheory.L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards [coeFn_meterHermite σ m, coeFn_meterHermite σ n] with u hm hn
        rw [hm, hn]
        simp [mul_comm]
    _ = if m = n then 1 else 0 := by
        rw [integral_complex_ofReal, integral_meterHermiteFun_mul hσ m n]
        split_ifs <;> simp

/-- Orthonormality of the meter Hermite–Gaussian modes `{|φₙ⟩}` in `Lp ℂ 2 volume`. -/
theorem orthonormal_meterHermite {σ : ℝ} (hσ : 0 < σ) : Orthonormal ℂ (meterHermite σ) :=
  orthonormal_iff_ite.mpr (inner_meterHermite hσ)

@[simp]
theorem norm_meterHermite {σ : ℝ} (hσ : 0 < σ) (n : ℕ) : ‖meterHermite σ n‖ = 1 :=
  (orthonormal_meterHermite hσ).norm_eq_one n

/-- Vanishing momentum expectation `⟨φ₀ | P_u | φ₀⟩ = 0` via `(u / σ) φ₀(u)² = φ₁(u) φ₀(u)`. -/
theorem meterMomentumExpectation_zero {σ : ℝ} (hσ : 0 < σ) :
    ∫ u : ℝ, (u / σ) * (meterHermiteFun σ 0 u) ^ 2 = 0 := by
  have hpt : (fun u : ℝ ↦ (u / σ) * (meterHermiteFun σ 0 u) ^ 2) =
      fun u ↦ meterHermiteFun σ 1 u * meterHermiteFun σ 0 u := by
    funext u
    rw [meterHermiteFun_one, pow_two, mul_assoc]
  rw [hpt, integral_meterHermiteFun_mul hσ 1 0]
  simp

end MeterHermite

section ShiftedMeter

/-- Shifted zeroth Hermite–Gaussian wave function `u ↦ φ₀(u - x)`. -/
def shiftedMeterFun (σ x u : ℝ) : ℝ :=
  meterHermiteFun σ 0 (u - x)

/-- Definitional expansion of `shiftedMeterFun`. -/
theorem shiftedMeterFun_def (σ x u : ℝ) :
    shiftedMeterFun σ x u = meterHermiteFun σ 0 (u - x) := by rfl

/-- Pointwise `x`-derivative `u ↦ ((u - x) / (2σ²)) φ₀(u - x)` of `shiftedMeterFun`. -/
def shiftedMeterDerivFun (σ x u : ℝ) : ℝ :=
  ((u - x) / (2 * σ ^ 2)) * meterHermiteFun σ 0 (u - x)

/-- Definitional expansion of `shiftedMeterDerivFun`. -/
theorem shiftedMeterDerivFun_def (σ x u : ℝ) :
    shiftedMeterDerivFun σ x u = ((u - x) / (2 * σ ^ 2)) * meterHermiteFun σ 0 (u - x) := by
  rfl

theorem shiftedMeterDerivFun_eq_mul_meterHermiteFun_one (σ x u : ℝ) :
    shiftedMeterDerivFun σ x u = (2 * σ)⁻¹ * meterHermiteFun σ 1 (u - x) := by
  rw [shiftedMeterDerivFun_def, meterHermiteFun_one]
  by_cases hσ : σ = 0
  · subst hσ; simp
  · field_simp

theorem memLp_two_shiftedMeterFun (σ x : ℝ) :
    MemLp (fun u : ℝ ↦ ((shiftedMeterFun σ x u : ℝ) : ℂ)) 2 volume :=
  (memLp_two_meterHermiteFun σ 0).comp_measurePreserving (measurePreserving_sub_right volume x)

theorem memLp_two_shiftedMeterDerivFun (σ x : ℝ) :
    MemLp (fun u : ℝ ↦ ((shiftedMeterDerivFun σ x u : ℝ) : ℂ)) 2 volume := by
  have h1 : MemLp (fun u : ℝ ↦ ((meterHermiteFun σ 1 (u - x) : ℝ) : ℂ)) 2 volume :=
    (memLp_two_meterHermiteFun σ 1).comp_measurePreserving (measurePreserving_sub_right volume x)
  have hfun : (fun u : ℝ ↦ ((shiftedMeterDerivFun σ x u : ℝ) : ℂ)) =
      fun u ↦ (((2 * σ)⁻¹ : ℝ) : ℂ) • ((meterHermiteFun σ 1 (u - x) : ℝ) : ℂ) := by
    funext u
    rw [shiftedMeterDerivFun_eq_mul_meterHermiteFun_one, Complex.ofReal_mul, smul_eq_mul]
  rw [hfun]
  exact h1.const_smul (((2 * σ)⁻¹ : ℝ) : ℂ)

/-- Shifted Gaussian meter wavepacket `|φ₀(· - x)⟩` in `Lp ℂ 2 volume`. -/
def shiftedMeterGaussian (σ x : ℝ) : Lp ℂ 2 (volume : Measure ℝ) :=
  (memLp_two_shiftedMeterFun σ x).toLp _

/-- Definitional expansion of `shiftedMeterGaussian`. -/
theorem shiftedMeterGaussian_def (σ x : ℝ) :
    shiftedMeterGaussian σ x = (memLp_two_shiftedMeterFun σ x).toLp _ := by rfl

theorem coeFn_shiftedMeterGaussian (σ x : ℝ) :
    ⇑(shiftedMeterGaussian σ x) =ᵐ[volume] fun u : ℝ ↦ ((shiftedMeterFun σ x u : ℝ) : ℂ) := by
  rw [shiftedMeterGaussian_def]
  exact MemLp.coeFn_toLp _

/-- `L²`-derivative `|∂_x φ₀(· - x)⟩` of `shiftedMeterGaussian` with respect to `x`. -/
def shiftedMeterDeriv (σ x : ℝ) : Lp ℂ 2 (volume : Measure ℝ) :=
  (memLp_two_shiftedMeterDerivFun σ x).toLp _

/-- Definitional expansion of `shiftedMeterDeriv`. -/
theorem shiftedMeterDeriv_def (σ x : ℝ) :
    shiftedMeterDeriv σ x = (memLp_two_shiftedMeterDerivFun σ x).toLp _ := by rfl

theorem coeFn_shiftedMeterDeriv (σ x : ℝ) :
    ⇑(shiftedMeterDeriv σ x) =ᵐ[volume] fun u : ℝ ↦ ((shiftedMeterDerivFun σ x u : ℝ) : ℂ) := by
  rw [shiftedMeterDeriv_def]
  exact MemLp.coeFn_toLp _

@[simp]
theorem shiftedMeterGaussian_zero (σ : ℝ) : shiftedMeterGaussian σ 0 = meterHermite σ 0 := by
  apply MeasureTheory.Lp.ext
  filter_upwards [coeFn_shiftedMeterGaussian σ 0, coeFn_meterHermite σ 0] with u h1 h2
  rw [h1, h2, shiftedMeterFun_def, sub_zero]

theorem shiftedMeterDeriv_zero (σ : ℝ) :
    shiftedMeterDeriv σ 0 = ((2 * σ : ℂ)⁻¹) • meterHermite σ 1 := by
  apply MeasureTheory.Lp.ext
  filter_upwards [coeFn_shiftedMeterDeriv σ 0,
    MeasureTheory.Lp.coeFn_smul ((2 * σ : ℂ)⁻¹) (meterHermite σ 1),
    coeFn_meterHermite σ 1] with u h1 hsmul h2
  rw [h1, hsmul]
  simp only [Pi.smul_apply, smul_eq_mul, h2, shiftedMeterDerivFun_eq_mul_meterHermiteFun_one,
    sub_zero]
  push_cast
  rfl

private lemma inner_shiftedMeter_aux {σ : ℝ} (hσ : 0 < σ) (x : ℝ)
    {f g : Lp ℂ 2 (volume : Measure ℝ)} {m n : ℕ} {cf cg : ℝ}
    (hf : ⇑f =ᵐ[volume] fun u : ℝ ↦ ((cf * meterHermiteFun σ m (u - x) : ℝ) : ℂ))
    (hg : ⇑g =ᵐ[volume] fun u : ℝ ↦ ((cg * meterHermiteFun σ n (u - x) : ℝ) : ℂ)) :
    ⟪f, g⟫_ℂ = ((cf * cg : ℝ) : ℂ) * (if m = n then 1 else 0) := by
  rw [MeasureTheory.L2.inner_def]
  have hint :
      ∫ u : ℝ, ⟪f u, g u⟫_ℂ =
        ∫ u : ℝ, (((cf * cg) * (meterHermiteFun σ m (u - x) *
          meterHermiteFun σ n (u - x)) : ℝ) : ℂ) := by
    refine integral_congr_ae ?_
    filter_upwards [hf, hg] with u hfu hgu
    rw [hfu, hgu]
    simp only [RCLike.inner_apply, Complex.conj_ofReal]
    push_cast
    ring
  rw [hint, integral_complex_ofReal, integral_const_mul]
  have hsub :
      (∫ u : ℝ, meterHermiteFun σ m (u - x) * meterHermiteFun σ n (u - x)) =
        ∫ y : ℝ, meterHermiteFun σ m y * meterHermiteFun σ n y := by
    simp_rw [sub_eq_add_neg]
    exact (measurePreserving_add_right volume (-x)).integral_comp'
      (f := MeasurableEquiv.addRight (-x))
      (fun y ↦ meterHermiteFun σ m y * meterHermiteFun σ n y)
  rw [hsub, integral_meterHermiteFun_mul hσ m n]
  push_cast
  split_ifs <;> simp

theorem inner_shiftedMeterGaussian_self {σ : ℝ} (hσ : 0 < σ) (x : ℝ) :
    ⟪shiftedMeterGaussian σ x, shiftedMeterGaussian σ x⟫_ℂ = 1 := by
  have hf : ⇑(shiftedMeterGaussian σ x) =ᵐ[volume]
      fun u : ℝ ↦ ((1 * meterHermiteFun σ 0 (u - x) : ℝ) : ℂ) := by
    filter_upwards [coeFn_shiftedMeterGaussian σ x] with u hu
    rw [hu, shiftedMeterFun_def, one_mul]
  simpa using inner_shiftedMeter_aux hσ x hf hf

@[simp]
theorem norm_shiftedMeterGaussian {σ : ℝ} (hσ : 0 < σ) (x : ℝ) :
    ‖shiftedMeterGaussian σ x‖ = 1 :=
  norm_eq_one_of_inner_self (inner_shiftedMeterGaussian_self hσ x)

@[simp]
theorem inner_shiftedMeterGaussian_deriv {σ : ℝ} (hσ : 0 < σ) (x : ℝ) :
    ⟪shiftedMeterGaussian σ x, shiftedMeterDeriv σ x⟫_ℂ = 0 := by
  have hf : ⇑(shiftedMeterGaussian σ x) =ᵐ[volume]
      fun u : ℝ ↦ ((1 * meterHermiteFun σ 0 (u - x) : ℝ) : ℂ) := by
    filter_upwards [coeFn_shiftedMeterGaussian σ x] with u hu
    rw [hu, shiftedMeterFun_def, one_mul]
  have hg : ⇑(shiftedMeterDeriv σ x) =ᵐ[volume]
      fun u : ℝ ↦ (((2 * σ)⁻¹ * meterHermiteFun σ 1 (u - x) : ℝ) : ℂ) := by
    filter_upwards [coeFn_shiftedMeterDeriv σ x] with u hu
    rw [hu, shiftedMeterDerivFun_eq_mul_meterHermiteFun_one]
  simpa using inner_shiftedMeter_aux hσ x hf hg

theorem inner_shiftedMeterDeriv_self {σ : ℝ} (hσ : 0 < σ) (x : ℝ) :
    ⟪shiftedMeterDeriv σ x, shiftedMeterDeriv σ x⟫_ℂ = (((2 * σ)⁻¹ ^ 2 : ℝ) : ℂ) := by
  have hg : ⇑(shiftedMeterDeriv σ x) =ᵐ[volume]
      fun u : ℝ ↦ (((2 * σ)⁻¹ * meterHermiteFun σ 1 (u - x) : ℝ) : ℂ) := by
    filter_upwards [coeFn_shiftedMeterDeriv σ x] with u hu
    rw [hu, shiftedMeterDerivFun_eq_mul_meterHermiteFun_one]
  simpa [pow_two] using inner_shiftedMeter_aux hσ x hg hg

@[simp]
theorem norm_shiftedMeterDeriv {σ : ℝ} (hσ : 0 < σ) (x : ℝ) :
    ‖shiftedMeterDeriv σ x‖ = (2 * σ)⁻¹ :=
  norm_eq_of_inner_self (by positivity) (inner_shiftedMeterDeriv_self hσ x)

/-- `L²`-differentiability of `x ↦ |φ₀(· - x)⟩` with derivative `shiftedMeterDeriv σ x`. -/
theorem hasDerivAt_shiftedMeterGaussian {σ : ℝ} (hσ : 0 < σ) (x : ℝ) :
    HasDerivAt (shiftedMeterGaussian σ) (shiftedMeterDeriv σ x) x := by
  let c₀ : ℝ := (2 * Real.pi * σ ^ 2) ^ (-(1 / 4 : ℝ))
  let a : ℝ := (4 * σ ^ 2)⁻¹
  have hc₀ : 0 < c₀ := by positivity
  have ha : 0 < a := by positivity
  let φ₀ : ℝ → ℝ := fun y ↦ c₀ * Real.exp (-a * y ^ 2)
  let ψ : ℝ → ℝ := fun y ↦ c₀ * (2 * a * y * Real.exp (-a * y ^ 2))
  let ψ' : ℝ → ℝ := fun y ↦ c₀ * (2 * a - 4 * a ^ 2 * y ^ 2) * Real.exp (-a * y ^ 2)
  have hφ₀_eq : ∀ y : ℝ, meterHermiteFun σ 0 y = φ₀ y := by
    intro y
    rw [meterHermiteFun_zero hσ y]
    dsimp only [φ₀, c₀, a]
    congr 2
    ring
  have hψ_eq : ∀ y : ℝ, (y / (2 * σ ^ 2)) * meterHermiteFun σ 0 y = ψ y := by
    intro y
    rw [hφ₀_eq y]
    dsimp only [ψ, φ₀, a]
    field_simp
    ring
  have hderiv_φ₀ : ∀ y : ℝ, HasDerivAt φ₀ (-ψ y) y := by
    intro y
    have hsq : HasDerivAt (fun z : ℝ ↦ -a * z ^ 2) (-2 * a * y) y := by
      refine ((hasDerivAt_pow 2 y).const_mul (-a)).congr_deriv ?_
      simp [pow_one]
      ring
    refine (hsq.exp.const_mul c₀).congr_deriv ?_
    dsimp only [ψ]
    ring
  have hderiv_ψ : ∀ y : ℝ, HasDerivAt ψ (ψ' y) y := by
    intro y
    have hsq : HasDerivAt (fun z : ℝ ↦ -a * z ^ 2) (-2 * a * y) y := by
      refine ((hasDerivAt_pow 2 y).const_mul (-a)).congr_deriv ?_
      simp [pow_one]
      ring
    have hlin : HasDerivAt (fun z : ℝ ↦ 2 * a * z) (2 * a) y :=
      ((hasDerivAt_id y).const_mul (2 * a)).congr_deriv (by ring)
    have hprod := (hlin.mul hsq.exp).const_mul c₀
    exact hprod.congr_deriv (by dsimp only [ψ']; ring)
  have hderiv_ψ_sub : ∀ w s : ℝ, HasDerivAt (fun r ↦ ψ (w - r)) (-ψ' (w - s)) s := by
    intro w s
    have hsub : HasDerivAt (fun r : ℝ ↦ w - r) (-1) s :=
      ((hasDerivAt_id s).const_sub w).congr_deriv (by ring)
    exact ((hderiv_ψ (w - s)).comp s hsub).congr_deriv (by ring)
  let A : ℝ := 8 * a ^ 2 * c₀ * Real.exp a
  let B : ℝ := (2 * a + 8 * a ^ 2) * c₀ * Real.exp a
  let M : ℝ → ℝ := fun w ↦ (A * w ^ 2 + B) * Real.exp (-(a / 2) * w ^ 2)
  have hM_nonneg : ∀ w : ℝ, 0 ≤ M w := fun w ↦ by dsimp only [M]; positivity
  have hψ'_bound : ∀ w : ℝ, ∀ s ∈ Set.Icc (-1 : ℝ) 1, ‖-ψ' (w - s)‖ ≤ M w := by
    intro w s hs
    have hs_sq : s ^ 2 ≤ 1 := by nlinarith [hs.1, hs.2]
    have hws_sq : (w - s) ^ 2 ≤ 2 * w ^ 2 + 2 := by nlinarith [sq_nonneg (w + s), hs_sq]
    have hpoly : |2 * a - 4 * a ^ 2 * (w - s) ^ 2| ≤ 8 * a ^ 2 * w ^ 2 + (2 * a + 8 * a ^ 2) := by
      have h1 : |2 * a - 4 * a ^ 2 * (w - s) ^ 2| ≤ 2 * a + 4 * a ^ 2 * (w - s) ^ 2 := by
        calc
          |2 * a - 4 * a ^ 2 * (w - s) ^ 2|
              ≤ |2 * a| + |4 * a ^ 2 * (w - s) ^ 2| := abs_sub _ _
          _ = 2 * a + 4 * a ^ 2 * (w - s) ^ 2 := by
                rw [abs_of_pos (by positivity), abs_of_nonneg (by positivity)]
      nlinarith
    have hexp_arg : -a * (w - s) ^ 2 ≤ a - a / 2 * w ^ 2 := by
      have hquad : 0 ≤ (w - 2 * s) ^ 2 := sq_nonneg _
      have hlower : w ^ 2 / 2 - 1 ≤ (w - s) ^ 2 := by linarith
      nlinarith
    have hexp : Real.exp (-a * (w - s) ^ 2) ≤ Real.exp a * Real.exp (-(a / 2) * w ^ 2) := by
      calc
        Real.exp (-a * (w - s) ^ 2) ≤ Real.exp (a + -(a / 2) * w ^ 2) := by
          refine Real.exp_le_exp.mpr ?_
          linarith
        _ = Real.exp a * Real.exp (-(a / 2) * w ^ 2) := Real.exp_add _ _
    rw [norm_neg, Real.norm_eq_abs]
    dsimp only [ψ']
    rw [abs_mul, abs_mul, abs_of_pos hc₀, abs_of_pos (Real.exp_pos _)]
    calc
      c₀ * |2 * a - 4 * a ^ 2 * (w - s) ^ 2| * Real.exp (-a * (w - s) ^ 2)
          ≤ c₀ * (8 * a ^ 2 * w ^ 2 + (2 * a + 8 * a ^ 2)) *
              (Real.exp a * Real.exp (-(a / 2) * w ^ 2)) := by
            gcongr
      _ = M w := by dsimp only [M, A, B]; ring
  let R : ℝ → ℝ → ℝ := fun w t ↦ φ₀ (w - t) - φ₀ w - t * ψ w
  have hR_bound : ∀ w h : ℝ, |h| ≤ 1 → |R w h| ≤ h ^ 2 * M w := by
    intro w h hh
    have hψ_mvt : ∀ t ∈ Set.Icc (-|h|) |h|, |ψ (w - t) - ψ w| ≤ M w * |h| := by
      intro t ht
      have ht_icc : t ∈ Set.Icc (-1 : ℝ) 1 :=
        ⟨by linarith [ht.1, hh], by linarith [ht.2, hh]⟩
      have hmvt := (convex_Icc (-1 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
        (fun s _ ↦ (hderiv_ψ_sub w s).hasDerivWithinAt) (hψ'_bound w)
        (⟨by norm_num, by norm_num⟩ : (0 : ℝ) ∈ Set.Icc (-1 : ℝ) 1) ht_icc
      rw [sub_zero, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs] at hmvt
      have hth : |t| ≤ |h| := abs_le.mpr ht
      calc
        |ψ (w - t) - ψ w| ≤ M w * |t| := hmvt
        _ ≤ M w * |h| := mul_le_mul_of_nonneg_left hth (hM_nonneg w)
    have hR_deriv : ∀ t : ℝ, HasDerivAt (R w) (ψ (w - t) - ψ w) t := by
      intro t
      have hsub : HasDerivAt (fun r : ℝ ↦ w - r) (-1) t :=
        ((hasDerivAt_id t).const_sub w).congr_deriv (by ring)
      have h1 := ((hderiv_φ₀ (w - t)).comp t hsub).sub_const (φ₀ w)
      have h2 := (hasDerivAt_id t).mul_const (ψ w)
      exact (h1.sub h2).congr_deriv (by ring)
    have hmvt2 := (convex_Icc (-|h|) |h|).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun t _ ↦ (hR_deriv t).hasDerivWithinAt) (fun t ht ↦ by
        simpa [Real.norm_eq_abs] using hψ_mvt t ht)
      (⟨by linarith [abs_nonneg h], abs_nonneg h⟩ : (0 : ℝ) ∈ Set.Icc (-|h|) |h|)
      ⟨neg_abs_le h, le_abs_self h⟩
    have hR0 : R w 0 = 0 := by dsimp only [R]; simp
    rw [hR0, sub_zero, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs] at hmvt2
    calc
      |R w h| ≤ (M w * |h|) * |h| := hmvt2
      _ = h ^ 2 * M w := by rw [mul_assoc, abs_mul_abs_self]; ring
  have hM_cont : Continuous M :=
    ((continuous_const.mul (continuous_pow 2)).add continuous_const).mul
      (Real.continuous_exp.comp (continuous_const.mul (continuous_pow 2)))
  have hM_lp : MemLp M 2 volume := by
    rw [memLp_two_iff_integrable_sq hM_cont.aestronglyMeasurable]
    let v : ℝ≥0 := ⟨2 * σ ^ 2, by positivity⟩
    have hv_coe : (v : ℝ) = 2 * σ ^ 2 := rfl
    have hv : v ≠ 0 := by
      rw [← NNReal.coe_ne_zero, hv_coe]
      positivity
    have hint := TauCeti.integrable_eval_mul_gaussianEnvelope 0
      ((Polynomial.C A * Polynomial.X ^ 2 + Polynomial.C B) ^ 2) hv
    have hfun : (fun w : ℝ ↦ M w ^ 2) = fun w ↦
        ((Polynomial.C A * Polynomial.X ^ 2 + Polynomial.C B) ^ 2).eval w *
          Real.exp (-(w - 0) ^ 2 / (2 * (v : ℝ))) := by
      funext w
      have hexp : Real.exp (-(a / 2) * w ^ 2) ^ 2 =
          Real.exp (-(w - 0) ^ 2 / (2 * (v : ℝ))) := by
        rw [pow_two, ← Real.exp_add]
        congr 1
        rw [hv_coe]
        dsimp only [a]
        ring
      dsimp only [M]
      rw [mul_pow, hexp]
      simp [Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_X]
    rw [hfun]
    exact hint
  have hbound : ∀ h : ℝ, |h| ≤ 1 →
      ‖shiftedMeterGaussian σ (x + h) - shiftedMeterGaussian σ x -
        h • shiftedMeterDeriv σ x‖ ≤ (eLpNorm M 2 volume).toReal * |h| ^ 2 := by
    intro h hh
    let Δ := shiftedMeterGaussian σ (x + h) - shiftedMeterGaussian σ x -
      h • shiftedMeterDeriv σ x
    have hae : ∀ᵐ u ∂volume, ‖Δ u‖ ≤ h ^ 2 * M (u - x) := by
      filter_upwards [MeasureTheory.Lp.coeFn_sub
          (shiftedMeterGaussian σ (x + h) - shiftedMeterGaussian σ x)
          (h • shiftedMeterDeriv σ x),
        MeasureTheory.Lp.coeFn_sub (shiftedMeterGaussian σ (x + h)) (shiftedMeterGaussian σ x),
        MeasureTheory.Lp.coeFn_smul h (shiftedMeterDeriv σ x),
        coeFn_shiftedMeterGaussian σ (x + h),
        coeFn_shiftedMeterGaussian σ x,
        coeFn_shiftedMeterDeriv σ x] with u hΔ hsub hsm h1 h2 h3
      have hval : Δ u = ((R (u - x) h : ℝ) : ℂ) := by
        rw [hΔ, Pi.sub_apply, hsub, Pi.sub_apply, hsm, Pi.smul_apply, h1, h2, h3,
          Complex.real_smul, shiftedMeterFun_def, shiftedMeterFun_def, shiftedMeterDerivFun_def,
          hψ_eq, hφ₀_eq, hφ₀_eq]
        have harg : u - (x + h) = (u - x) - h := by ring
        rw [harg, ← Complex.ofReal_mul, ← Complex.ofReal_sub, ← Complex.ofReal_sub]
      rw [hval, Complex.norm_real, Real.norm_eq_abs]
      exact hR_bound (u - x) h hh
    have hel : eLpNorm Δ 2 volume ≤ eLpNorm (fun u ↦ (h ^ 2) • M (u - x)) 2 volume :=
      MeasureTheory.eLpNorm_mono_ae_real (MeasureTheory.Lp.aestronglyMeasurable Δ) hae
    have hrhs : eLpNorm (fun u ↦ (h ^ 2) • M (u - x)) 2 volume =
        ‖h ^ 2‖ₑ * eLpNorm M 2 volume := by
      have hc : eLpNorm (fun u ↦ (h ^ 2) • M (u - x)) 2 volume =
          ‖h ^ 2‖ₑ * eLpNorm (fun u ↦ M (u - x)) 2 volume :=
        MeasureTheory.eLpNorm_const_smul (h ^ 2) (fun u ↦ M (u - x)) 2 volume
      rw [hc]
      congr 1
      exact MeasureTheory.eLpNorm_comp_measurePreserving hM_lp.aestronglyMeasurable
        (measurePreserving_sub_right volume x)
    rw [hrhs] at hel
    have htop : ‖h ^ 2‖ₑ * eLpNorm M 2 volume ≠ ⊤ :=
      ENNReal.mul_ne_top eNorm_ne_top hM_lp.eLpNorm_ne_top
    have hnorm := ENNReal.toReal_mono htop hel
    rw [← MeasureTheory.Lp.norm_def, ENNReal.toReal_mul] at hnorm
    simpa [toReal_eNorm', Real.norm_eq_abs, abs_pow, mul_comm] using hnorm
  rw [hasDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro c hc
  set C := (eLpNorm M 2 volume).toReal
  have hC : 0 ≤ C := ENNReal.toReal_nonneg
  set δ : ℝ := min 1 (c / (C + 1))
  have hδ : 0 < δ := lt_min zero_lt_one (div_pos hc (by positivity))
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδ] with h hh
  rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hh
  have hh1 : |h| ≤ 1 := (lt_of_lt_of_le hh (min_le_left _ _)).le
  have hhc : |h| ≤ c / (C + 1) := (lt_of_lt_of_le hh (min_le_right _ _)).le
  calc
    ‖shiftedMeterGaussian σ (x + h) - shiftedMeterGaussian σ x -
        h • shiftedMeterDeriv σ x‖ ≤ C * |h| ^ 2 := hbound h hh1
    _ = (C * |h|) * |h| := by ring
    _ ≤ ((C + 1) * (c / (C + 1))) * |h| := by
        gcongr
        · linarith
    _ = c * ‖h‖ := by
        rw [mul_div_cancel₀ _ (by positivity), Real.norm_eq_abs]

end ShiftedMeter

section WVAState

/-- Parameter-dependent entangled spin–meter WVA state
`|ψ_x⟩ = cos(θ/2)|0⟩ ⊗ |φ₀(· - x)⟩ + sin(θ/2)|1⟩ ⊗ |φ₀(· + x)⟩`. -/
def wvaState (σ θ x : ℝ) :
    HilbertTensor ℂ (EuclideanSpace ℂ (Fin 2)) (Lp ℂ 2 (volume : Measure ℝ)) :=
  (Real.cos (θ / 2) : ℂ) • HilbertTensor.tmul ℂ spinZero (shiftedMeterGaussian σ x) +
    (Real.sin (θ / 2) : ℂ) • HilbertTensor.tmul ℂ spinOne (shiftedMeterGaussian σ (-x))

/-- Definitional expansion of `wvaState`. -/
theorem wvaState_def (σ θ x : ℝ) :
    wvaState σ θ x =
      (Real.cos (θ / 2) : ℂ) • HilbertTensor.tmul ℂ spinZero (shiftedMeterGaussian σ x) +
        (Real.sin (θ / 2) : ℂ) • HilbertTensor.tmul ℂ spinOne (shiftedMeterGaussian σ (-x)) := by
  rfl

/-- Parameter derivative `|∂_x ψ_x⟩` of `wvaState σ θ x`. -/
def wvaStateDeriv (σ θ x : ℝ) :
    HilbertTensor ℂ (EuclideanSpace ℂ (Fin 2)) (Lp ℂ 2 (volume : Measure ℝ)) :=
  (Real.cos (θ / 2) : ℂ) • HilbertTensor.tmul ℂ spinZero (shiftedMeterDeriv σ x) -
    (Real.sin (θ / 2) : ℂ) • HilbertTensor.tmul ℂ spinOne (shiftedMeterDeriv σ (-x))

/-- Definitional expansion of `wvaStateDeriv`. -/
theorem wvaStateDeriv_def (σ θ x : ℝ) :
    wvaStateDeriv σ θ x =
      (Real.cos (θ / 2) : ℂ) • HilbertTensor.tmul ℂ spinZero (shiftedMeterDeriv σ x) -
        (Real.sin (θ / 2) : ℂ) • HilbertTensor.tmul ℂ spinOne (shiftedMeterDeriv σ (-x)) := by
  rfl

private lemma hasDerivAt_const_complex_smul {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {f : ℝ → E} {f' : E} {x : ℝ} (c : ℂ) (hf : HasDerivAt f f' x) :
    HasDerivAt (fun t ↦ c • f t) (c • f') x := by
  let L : E →L[ℝ] E := (c • ContinuousLinearMap.id ℂ E).restrictScalars ℝ
  exact L.hasFDerivAt.comp_hasDerivAt x hf

/-- Exact Hilbert-tensor differentiability of the WVA spin–meter state `x ↦ |ψ_x⟩`. -/
theorem hasDerivAt_wvaState {σ : ℝ} (hσ : 0 < σ) (θ x : ℝ) :
    HasDerivAt (wvaState σ θ) (wvaStateDeriv σ θ x) x := by
  let L0 := (HilbertTensor.tmulRight ℂ spinZero :
    Lp ℂ 2 (volume : Measure ℝ) →L[ℂ]
      HilbertTensor ℂ (EuclideanSpace ℂ (Fin 2)) (Lp ℂ 2 volume)).restrictScalars ℝ
  let L1 := (HilbertTensor.tmulRight ℂ spinOne :
    Lp ℂ 2 (volume : Measure ℝ) →L[ℂ]
      HilbertTensor ℂ (EuclideanSpace ℂ (Fin 2)) (Lp ℂ 2 volume)).restrictScalars ℝ
  have h0 : HasDerivAt (fun t ↦ HilbertTensor.tmul ℂ spinZero (shiftedMeterGaussian σ t))
      (HilbertTensor.tmul ℂ spinZero (shiftedMeterDeriv σ x)) x := by
    refine ((L0.hasFDerivAt.comp_hasDerivAt x
      (hasDerivAt_shiftedMeterGaussian hσ x)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun t ↦ ?_)).congr_deriv ?_
    · exact (HilbertTensor.tmulRight_apply spinZero _).symm
    · exact HilbertTensor.tmulRight_apply spinZero _
  have hneg : HasDerivAt (fun t ↦ shiftedMeterGaussian σ (-t)) (-shiftedMeterDeriv σ (-x)) x :=
    ((hasDerivAt_shiftedMeterGaussian hσ (-x)).scomp x (hasDerivAt_neg x)).congr_deriv
      (by simp)
  have h1 : HasDerivAt (fun t ↦ HilbertTensor.tmul ℂ spinOne (shiftedMeterGaussian σ (-t)))
      (-HilbertTensor.tmul ℂ spinOne (shiftedMeterDeriv σ (-x))) x := by
    refine ((L1.hasFDerivAt.comp_hasDerivAt x hneg).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun t ↦ ?_)).congr_deriv ?_
    · exact (HilbertTensor.tmulRight_apply spinOne _).symm
    · rw [map_neg]
      exact congrArg Neg.neg
        (HilbertTensor.tmulRight_apply (𝕜 := ℂ) spinOne (shiftedMeterDeriv σ (-x)))
  have hsum := (hasDerivAt_const_complex_smul (Real.cos (θ / 2) : ℂ) h0).add
    (hasDerivAt_const_complex_smul (Real.sin (θ / 2) : ℂ) h1)
  refine hsum.congr_deriv ?_
  rw [wvaStateDeriv_def, smul_neg, sub_eq_add_neg]

theorem inner_wvaState_self {σ : ℝ} (hσ : 0 < σ) (θ x : ℝ) :
    ⟪wvaState σ θ x, wvaState σ θ x⟫_ℂ = 1 := by
  rw [wvaState_def]
  simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
    HilbertTensor.inner_tmul, inner_spinZero_self, inner_spinOne_self, inner_spinZero_spinOne,
    inner_spinOne_spinZero, inner_shiftedMeterGaussian_self hσ, Complex.conj_ofReal, mul_one,
    zero_mul, mul_zero, add_zero, zero_add]
  have hc : (Real.cos (θ / 2) : ℂ) ^ 2 + (Real.sin (θ / 2) : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.cos_sq_add_sin_sq (θ / 2)
  linear_combination hc

@[simp]
theorem norm_wvaState {σ : ℝ} (hσ : 0 < σ) (θ x : ℝ) : ‖wvaState σ θ x‖ = 1 :=
  norm_eq_one_of_inner_self (inner_wvaState_self hσ θ x)

@[simp]
theorem inner_wvaState_deriv {σ : ℝ} (hσ : 0 < σ) (θ x : ℝ) :
    ⟪wvaState σ θ x, wvaStateDeriv σ θ x⟫_ℂ = 0 := by
  rw [wvaState_def, wvaStateDeriv_def]
  simp only [inner_add_left, inner_sub_right, inner_smul_left, inner_smul_right,
    HilbertTensor.inner_tmul, inner_spinZero_self, inner_spinOne_self, inner_spinZero_spinOne,
    inner_spinOne_spinZero, inner_shiftedMeterGaussian_deriv hσ, zero_mul, mul_zero,
    sub_zero, add_zero]

@[simp]
theorem orthDeriv_wvaState {σ : ℝ} (hσ : 0 < σ) (θ x : ℝ) :
    orthDeriv (wvaState σ θ x) (wvaStateDeriv σ θ x) = wvaStateDeriv σ θ x := by
  rw [orthDeriv_def, inner_wvaState_deriv hσ, zero_smul, sub_zero]

@[simp]
theorem norm_wvaStateDeriv {σ : ℝ} (hσ : 0 < σ) (θ x : ℝ) :
    ‖wvaStateDeriv σ θ x‖ = (2 * σ)⁻¹ := by
  refine norm_eq_of_inner_self (by positivity) ?_
  rw [wvaStateDeriv_def]
  simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
    HilbertTensor.inner_tmul, inner_spinZero_self, inner_spinOne_self, inner_spinZero_spinOne,
    inner_spinOne_spinZero, inner_shiftedMeterDeriv_self hσ, Complex.conj_ofReal, one_mul,
    zero_mul]
  have hc : (Real.cos (θ / 2) : ℂ) ^ 2 + (Real.sin (θ / 2) : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.cos_sq_add_sin_sq (θ / 2)
  have h2σ : (((2 * σ)⁻¹ ^ 2 : ℝ) : ℂ) = ((2 * σ : ℂ)⁻¹) ^ 2 := by
    simp only [Complex.ofReal_pow, Complex.ofReal_inv, Complex.ofReal_mul, Complex.ofReal_ofNat]
  rw [h2σ]
  linear_combination (((2 * σ : ℂ)⁻¹) ^ 2) * hc

/-- Exact QFI of the WVA spin–meter state: `I(ρ_x) = σ⁻²` for every `x : ℝ` and `0 < σ`. -/
@[simp]
theorem pureQFI_wvaState {σ : ℝ} (hσ : 0 < σ) (θ x : ℝ) :
    pureQFI (wvaState σ θ x) (wvaStateDeriv σ θ x) = σ⁻¹ ^ 2 := by
  rw [pureQFI_def, fubiniStudyMetric_def, orthDeriv_wvaState hσ, norm_wvaStateDeriv hσ]
  field_simp
  ring

theorem pureQFI_wvaState_pos {σ : ℝ} (hσ : 0 < σ) (θ x : ℝ) :
    0 < pureQFI (wvaState σ θ x) (wvaStateDeriv σ θ x) := by
  rw [pureQFI_wvaState hσ]
  positivity

@[simp]
theorem wvaState_zero (σ θ : ℝ) :
    wvaState σ θ 0 = HilbertTensor.tmul ℂ (spinKet θ) (meterHermite σ 0) := by
  rw [wvaState_def, neg_zero, shiftedMeterGaussian_zero, spinKet_def, HilbertTensor.add_tmul,
    HilbertTensor.smul_tmul', HilbertTensor.smul_tmul']

@[simp]
theorem wvaStateDeriv_zero (σ θ : ℝ) :
    wvaStateDeriv σ θ 0 =
      ((2 * σ : ℂ)⁻¹) • HilbertTensor.tmul ℂ (spinKet (-θ)) (meterHermite σ 1) := by
  rw [wvaStateDeriv_def, neg_zero, shiftedMeterDeriv_zero, spinKet_def]
  have hneg : -θ / 2 = -(θ / 2) := by ring
  rw [hneg, Real.cos_neg, Real.sin_neg]
  push_cast
  rw [HilbertTensor.tmul_smul, HilbertTensor.tmul_smul, HilbertTensor.add_tmul,
    HilbertTensor.smul_tmul', HilbertTensor.smul_tmul', neg_smul, ← sub_eq_add_neg, smul_sub,
    smul_smul, smul_smul, mul_comm _ ((2 * σ : ℂ)⁻¹), mul_comm _ ((2 * σ : ℂ)⁻¹), ← smul_smul,
    ← smul_smul]

theorem normOrthDeriv_wvaState_zero {σ : ℝ} (hσ : 0 < σ) (θ : ℝ) :
    normOrthDeriv (wvaState σ θ 0) (wvaStateDeriv σ θ 0) =
      HilbertTensor.tmul ℂ (spinKet (-θ)) (meterHermite σ 1) := by
  rw [normOrthDeriv_def, orthDeriv_wvaState hσ, norm_wvaStateDeriv hσ, wvaStateDeriv_zero,
    smul_smul]
  have h2σ : (2 * σ : ℂ) ≠ 0 := by exact_mod_cast (mul_pos two_pos hσ).ne'
  push_cast
  rw [inv_inv, mul_inv_cancel₀ h2σ, one_smul]

theorem pureDensity_tmul {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] (u : E) (v : F) :
    pureDensity (HilbertTensor.tmul ℂ u v) =
      HilbertTensor.mapL (pureDensity u) (pureDensity v) := by
  refine HilbertTensor.hom_ext fun x y ↦ ?_
  rw [pureDensity_apply, HilbertTensor.inner_tmul, HilbertTensor.mapL_tmul, pureDensity_apply,
    pureDensity_apply, HilbertTensor.smul_tmul', HilbertTensor.tmul_smul, smul_smul]

theorem orthProj_wvaState_zero {σ : ℝ} (hσ : 0 < σ) (θ : ℝ) :
    orthProj (wvaState σ θ 0) (wvaStateDeriv σ θ 0) =
      HilbertTensor.mapL (spinProj (-θ)) (pureDensity (meterHermite σ 1)) := by
  rw [orthProj_def, normOrthDeriv_wvaState_zero hσ, pureDensity_tmul, spinProj_def]

end WVAState

end Papers.arxiv_2311_06679
